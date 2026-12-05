module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan-Dat Khuu, Trung-Hieu Huynh, Hoang-Hung
   Vo, "Liouville--Type Results for Infinity Elliptic Equations Involving Gradient and
   Hardy--Hénon Nonlinearities", arXiv:2511.16116, https://arxiv.org/abs/2511.16116. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2511_16116.DeadCoreSymmetry
public import Papers.arxiv_2511_16116.Defs
public import Papers.arxiv_2511_16116.LiouvilleHardyHenon
public import Papers.arxiv_2511_16116.RadialParameters
public import Papers.arxiv_2511_16116.RegularityComparison

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Hardy–Hénon Liouville Theorems (Theorems 7 & 11, Corollaries 8–13)

Section 5 (`\label{sec: 5}`, lines 1861–2020) and Table 1 (lines 810–836) of Khuu–Huynh–Vo
(`arXiv:2511.16116v1`) under standard Lean axioms:
`liouville_potential_subsol` (Cor. 9), `liouville_potential` (Thm. 7),
`theorem7_sharpness_punctured` & `theorem7_sharpness` (Cor. 8),
`const_isFracInftySupersolOn_potential` & `const_isFracInftySupersolOn_combined` (Cors. 10, 12),
`liouville_combined_subsol` (Cor. 13), `liouville_combined` (Thm. 11), Erratum 4 disproofs,
and oscillatory-weight non-vacuity witnesses (`witness_theorem7_R2`, `witness_theorem11_R3`).
-/

public section
noncomputable section
open Bornology Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient

namespace Papers.arxiv_2511_16116

/-! ### Section 1: Strict-Forcing `γ = 0` Annular Engine and Explicit `-1 < α < 0` Barrier -/

section StrictForcingHelpers

private lemma isFracInftySubsolOn_sub_const_of_mono {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {β M : ℝ} {F : E → ℝ → E → ℝ}
    {u : E → ℝ} (hM : 0 ≤ M) (hu : IsFracInftySubsolOn Ω β F u)
    (hmono : ∀ x ∈ Ω, ∀ p : E, Monotone (fun r ↦ F x r p)) :
    IsFracInftySubsolOn Ω β F (fun x ↦ u x - M) := by
  rw [isFracInftySubsolOn_iff] at hu ⊢
  refine ⟨by simpa only [sub_eq_add_neg] using hu.1.add continuousOn_const.upperSemicontinuousOn,
    fun x₀ hx₀ φ hφ ht ↦ ?_⟩
  rw [TauCeti.PDE.strictTouchesFromAboveOn_iff] at ht
  have hg : ∇ (fun y ↦ φ y + M) = ∇ φ := funext fun _ ↦ by simp [gradient, fderiv_add_const]
  have hjet := hu.2 x₀ hx₀ (fun y ↦ φ y + M) (hφ.add contDiffAt_const)
    (TauCeti.PDE.strictTouchesFromAboveOn_iff.mpr
      ⟨ht.1, by linarith [ht.2.1], ht.2.2.mono fun y hy hne ↦ by linarith [hy hne]⟩)
  rw [congrFun hg x₀, show TauCeti.hessianOperator (fun y ↦ φ y + M) x₀ =
    TauCeti.hessianOperator φ x₀ by rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hg]]
    at hjet
  exact (hmono x₀ hx₀ (∇ φ x₀) (by linarith)).trans hjet

private lemma frontier_annulus_subset' {E : Type*} [NormedAddCommGroup E] {x₀ : E} {ρ₁ R : ℝ} :
    frontier (ball x₀ R \ closedBall x₀ ρ₁) ⊆ sphere x₀ R ∪ sphere x₀ ρ₁ := fun _ hx ↦ by
  have hR := mem_closedBall_iff_norm.mp <| closure_minimal
    (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall hx.1
  have hlo := not_lt.mp <| mem_ball_iff_norm.not.mp <| closure_minimal
    (show ball x₀ R \ closedBall x₀ ρ₁ ⊆ (ball x₀ ρ₁)ᶜ from
      fun _ hy hb ↦ hy.2 (ball_subset_closedBall hb)) isOpen_ball.isClosed_compl hx.1
  rw [frontier, (isOpen_ball.sdiff isClosed_closedBall).interior_eq] at hx
  rcases hR.eq_or_lt with h | h <;> [exact Or.inl (mem_sphere_iff_norm.mpr h);
    rcases hlo.eq_or_lt with h' | h' <;> [exact Or.inr (mem_sphere_iff_norm.mpr h'.symm);
      exact absurd ⟨mem_ball_iff_norm.mpr h,
        fun hb ↦ (mem_closedBall_iff_norm.mp hb).not_gt h'⟩ hx.2]]

private lemma subsol_univ_zero_and_ann {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {kind : HamiltonianKind} {β c m lam γ α ρ a₁ : ℝ} {x₀ : E}
    {weight u : E → ℝ} (hc : IsProperModelCoeff kind c) (hgrad : kind = .gradPower → 0 ≤ c)
    (hlam : 0 ≤ lam) (ha₁ : 0 ≤ a₁)
    (hweight : ∀ x : E, a₁ * shiftedHardyHenonWeight x₀ ρ α x ≤ weight x)
    (hu_sub : IsFracInftySubsolOn Set.univ β
      (fun x r p ↦ c * modelHamiltonian kind m r p + lam * weight x * (max r 0) ^ γ) u) :
    IsFracInftySubsolOn Set.univ β (fun _ _ _ ↦ 0) u ∧
      IsFracInftySubsolOn {x : E | ρ < ‖x - x₀‖} β (fun x r p ↦
        c * modelHamiltonian kind m r p + (lam * a₁) * (‖x - x₀‖ - ρ) ^ α * (max r 0) ^ γ) u :=
  have hU_open : IsOpen {x : E | ρ < ‖x - x₀‖} :=
    isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
  ⟨hu_sub.mono_forcing fun x _ p ↦ add_nonneg (nonneg_mul_modelHamiltonian hc hgrad m (u x) p)
      (mul_nonneg (mul_nonneg hlam ((mul_nonneg ha₁ (shiftedHardyHenonWeight_nonneg x₀ ρ α x)).trans
        (hweight x))) (Real.rpow_nonneg (le_max_right _ 0) γ)),
    (hu_sub.mono hU_open (subset_univ _)).mono_forcing fun x hx _ ↦ by
      rw [show (‖x - x₀‖ - ρ) ^ α = shiftedHardyHenonWeight x₀ ρ α x by
        rw [shiftedHardyHenonWeight_def, max_eq_left (sub_pos.mpr hx).le], mul_assoc lam a₁]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hweight x) hlam) (Real.rpow_nonneg (le_max_right _ 0) γ))⟩

/-- Strict-forcing annular elimination engine for `γ = 0` (`lam₂ < lam₁`). -/
private lemma eq_zero_of_annular_deadCore_barrier_strictForcing {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {kind : HamiltonianKind} {β c m lam₁ lam₂ α ρ : ℝ} {x₀ : E} {u : E → ℝ}
    (hc : IsProperModelCoeff kind c) (hgrad : kind = .gradPower → 0 ≤ c) (hβ0 : 0 ≤ β)
    (hβ2 : β ≤ 2) (hm0 : 0 ≤ m) (hm_lt : m < 3 - β) (hlam₂ : 0 < lam₂) (hlam₁₂ : lam₂ < lam₁)
    (hρ : 0 < ρ) (hu_nn : ∀ x : E, 0 ≤ u x)
    (hu_sub0 : IsFracInftySubsolOn Set.univ β (fun _ _ _ ↦ 0) u)
    (hu_ann : IsFracInftySubsolOn {x : E | ρ < ‖x - x₀‖} β
      (fun x r p ↦ c * modelHamiltonian kind m r p + lam₁ * (‖x - x₀‖ - ρ) ^ α) u)
    (hbarrier : ∀ ρ₁ : ℝ, ρ < ρ₁ → ∃ ρ_R R : ℝ, ∃ V_R : E → ℝ,
      ρ₁ + 1 < ρ_R ∧ ρ_R < R ∧ ContinuousOn V_R (closedBall x₀ R) ∧
      (∀ x ∈ closedBall x₀ R, 0 ≤ V_R x) ∧ (∀ x ∈ closedBall x₀ ρ_R, V_R x = 0) ∧
      (∀ x ∈ sphere x₀ R, u x ≤ V_R x) ∧
      IsFracInftySupersolOn (ball x₀ R \ closedBall x₀ ρ₁) β
        (fun x r p ↦ c * modelHamiltonian kind m r p + lam₂ * (‖x - x₀‖ - ρ) ^ α) V_R) :
    ∀ x : E, u x = 0 := fun _ ↦ False.elim <| by
  have hu_cont := continuous_of_nonneg_fracInftySubsolOn_zero hβ0 hβ2 hu_nn hu_sub0
  set ρ₁ : ℝ := ρ + 1; have hρ_lt_ρ₁ : ρ < ρ₁ := by dsimp [ρ₁]; linarith
  obtain ⟨ρ_R, R, V_R, hρ₁_lt_ρR, hρR_lt_R, hVR_cont, _, hVR_zero, hVR_sph, hVR_sup⟩ :=
    hbarrier ρ₁ hρ_lt_ρ₁
  set ρ₂ : ℝ := (ρ₁ + ρ_R) / 2; obtain ⟨e, he⟩ := sphere_zero_one_nonempty (E := E)
  obtain ⟨y₁, hy₁_sph, hy₁_max⟩ := (isCompact_sphere x₀ ρ₁).exists_isMaxOn ⟨x₀ + ρ₁ • e, by
    simp [mem_sphere_iff_norm, norm_smul, abs_of_pos (hρ.trans hρ_lt_ρ₁),
      mem_sphere_zero_iff_norm.mp he]⟩ hu_cont.continuousOn
  set M₁ : ℝ := u y₁
  have hmp : ∀ r, (∀ w ∈ sphere x₀ r, u w ≤ M₁) → ∀ z ∈ ball x₀ r, u z ≤ M₁ := fun r hr z hz ↦
    le_sup_frontier_of_fracInftySubsolOn_zero isOpen_ball isBounded_ball
      hu_cont.continuousOn.upperSemicontinuousOn (hu_sub0.mono isOpen_ball (subset_univ _))
      (fun w hw ↦ hr w (frontier_ball_subset_sphere hw)) z (subset_closure hz)
  have hu_le_M₁_cb : ∀ z ∈ closedBall x₀ ρ₁, u z ≤ M₁ := fun z hz ↦ (mem_closedBall_iff_norm.mp
    hz).eq_or_lt.elim (fun h ↦ isMaxOn_iff.mp hy₁_max z (mem_sphere_iff_norm.mpr h))
    (fun h ↦ hmp ρ₁ (isMaxOn_iff.mp hy₁_max) z (mem_ball_iff_norm.mpr h))
  set Ω_ann : Set E := ball x₀ R \ closedBall x₀ ρ₁
  have hΩ_open : IsOpen Ω_ann := isOpen_ball.sdiff isClosed_closedBall
  have hΩ_sub_U : Ω_ann ⊆ {x : E | ρ < ‖x - x₀‖} := fun _ hz ↦
    hρ_lt_ρ₁.trans (not_le.mp (mem_closedBall_iff_norm.not.mp hz.2))
  have hh_cont : ∀ l : ℝ, ContinuousOn (fun z : E ↦ l * (‖z - x₀‖ - ρ) ^ α) Ω_ann := fun l _ hz ↦
    (continuousAt_const.mul (((continuous_norm.comp (continuous_id.sub continuous_const)).sub
      continuous_const).continuousAt.rpow continuousAt_const
      (Or.inl (sub_pos.mpr (hΩ_sub_U hz)).ne'))).continuousWithinAt
  have hsub := isFracInftySubsolOn_sub_const_of_mono (hu_nn y₁) (hu_ann.mono hΩ_open hΩ_sub_U)
    fun _ _ p _ _ hr ↦ add_le_add (monotone_mul_modelHamiltonian hc m p hr) le_rfl
  have hcomp := comparison_of_strict_forcing hΩ_open (isBounded_ball.subset sdiff_subset) hc hβ0 hβ2
    hm0 hm_lt zero_lt_one (f := fun _ _ ↦ (0 : ℝ)) (u := fun z ↦ u z - M₁) (v := V_R)
    continuousOn_const (fun _ _ ↦ monotone_const) (hh_cont lam₁) (hh_cont lam₂)
    (fun z hz ↦ mul_lt_mul_of_pos_right hlam₁₂ (Real.rpow_pos_of_pos (sub_pos.mpr (hΩ_sub_U hz)) α))
    (hu_cont.continuousOn.sub continuousOn_const).upperSemicontinuousOn
    (hVR_cont.mono (closure_minimal (sdiff_subset.trans ball_subset_closedBall)
      isClosed_closedBall)).lowerSemicontinuousOn
    (by simpa only [mul_zero, add_zero] using hsub)
    (by simpa only [mul_zero, add_zero] using hVR_sup) fun z hz ↦ by
      rcases frontier_annulus_subset' hz with hzR | hzρ₁
      · linarith [hVR_sph z hzR, hu_nn y₁]
      · linarith [hu_le_M₁_cb z (sphere_subset_closedBall hzρ₁), hVR_zero z
          (mem_closedBall_iff_norm.mpr ((mem_sphere_iff_norm.mp hzρ₁).trans_le (by linarith)))]
  have hu_le_M₁_ball₂ : ∀ z ∈ ball x₀ ρ₂, u z ≤ M₁ := hmp ρ₂ fun w hw ↦ by
    have hwn := mem_sphere_iff_norm.mp hw
    linarith [hcomp w (subset_closure ⟨mem_ball_iff_norm.mpr (by rw [hwn]; dsimp [ρ₂]; linarith),
      fun hcb ↦ (mem_closedBall_iff_norm.mp hcb).not_gt (by rw [hwn]; dsimp [ρ₂]; linarith)⟩),
      hVR_zero w (mem_closedBall_iff_norm.mpr (by rw [hwn]; dsimp [ρ₂]; linarith))]
  set η : ℝ := lam₁ * (ρ₁ - ρ) ^ α / 4; set φ : E → ℝ := fun x ↦ M₁ + η * ‖x - y₁‖ ^ 2
  have hη : 0 < η := by have := hlam₂.trans hlam₁₂; have := sub_pos.mpr hρ_lt_ρ₁; positivity
  have hφ_cd : ContDiff ℝ ⊤ φ := (show φ = fun x ↦ M₁ + η * ⟪x - y₁, x - y₁⟫_ℝ from
    funext fun _ ↦ by simp [φ]) ▸ contDiff_const.add (contDiff_const.mul
      ((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)))
  have hgrad_all : ∇ φ = fun x : E ↦ (2 * η) • (x - y₁) := funext fun x ↦ by
    rw [show ∇ φ x = ∇ (η • fun z ↦ ‖z - y₁‖ ^ 2) x from by
      simp only [φ, gradient, fderiv_const_add]; rfl, TauCeti.gradient_const_smul,
      TauCeti.gradient_norm_sq_sub, show (starRingEnd ℝ) η = η from rfl, smul_smul, mul_comm η 2]
  have hgrad_y₁ : ∇ φ y₁ = 0 := by simp [hgrad_all]
  have hφ_jet : fracInftyUpperJet β (∇ φ y₁) (TauCeti.hessianOperator φ y₁) ≤ 2 * η := by
    rw [hgrad_y₁, show TauCeti.hessianOperator φ y₁ = (2 * η) • ContinuousLinearMap.id ℝ E by
      rw [← TauCeti.fderiv_gradient, hgrad_all]
      exact (((hasFDerivAt_id y₁).sub_const y₁).const_smul (2 * η)).fderiv]
    rcases eq_or_ne β 2 with rfl | hβ <;> [simp;
      (rw [fracInftyUpperJet_eq_fracInftyJet_of_ne hβ, fracInftyJet_zero_left]; positivity)]
  have hy₁_norm : ‖y₁ - x₀‖ = ρ₁ := mem_sphere_iff_norm.mp hy₁_sph
  have htouch : TauCeti.PDE.StrictTouchesFromAboveOn {x : E | ρ < ‖x - x₀‖} u φ y₁ := by
    refine TauCeti.PDE.strictTouchesFromAboveOn_iff.mpr ⟨by simp [hy₁_norm, hρ_lt_ρ₁],
      by simp [φ, M₁], ?_⟩
    filter_upwards [nhdsWithin_le_nhds ((isOpen_ball (x := x₀) (ε := ρ₂)).mem_nhds
      (mem_ball_iff_norm.mpr (by rw [hy₁_norm]; dsimp [ρ₂]; linarith)))] with z hz hne
    dsimp only [φ]; linarith [hu_le_M₁_ball₂ z hz,
      mul_pos hη (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))]
  have hjet := ((isFracInftySubsolOn_iff.mp hu_ann).2 y₁ (by simp [hy₁_norm, hρ_lt_ρ₁])
    _ (hφ_cd.contDiffAt.of_le (by simp)) htouch).trans hφ_jet
  rw [hgrad_y₁, hy₁_norm] at hjet; dsimp [η] at hjet
  linarith [nonneg_mul_modelHamiltonian hc hgrad m (u y₁) (0 : E),
    mul_pos (hlam₂.trans hlam₁₂) (Real.rpow_pos_of_pos (sub_pos.mpr hρ_lt_ρ₁) α)]

end StrictForcingHelpers

section ZeroGammaNegAlphaBarrier

private def zeroGammaIntegrand (B lam' β α τ : ℝ) : ℝ :=
  (max ((3 - β) * lam' / (α + 1) * ((max (τ + B) (B / 2)) ^ (α + 1) - B ^ (α + 1))) 0) ^
    (1 / (3 - β))

private def zeroGammaProfile (B lam' β α s : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..s, zeroGammaIntegrand B lam' β α τ

private lemma zeroGammaIntegrand_continuous {B lam' β α : ℝ} (hB : 0 < B) (hβ3 : 0 < 3 - β) :
    Continuous (zeroGammaIntegrand B lam' β α) :=
  ((continuous_const.mul ((((continuous_id.add continuous_const).max continuous_const).rpow_const
    fun _ ↦ Or.inl ((half_pos hB).trans_le (le_max_right _ _)).ne').sub
      continuous_const)).max continuous_const).rpow_const fun _ ↦ Or.inr (one_div_pos.mpr hβ3).le

private lemma zeroGammaProfile_props {B lam' β α : ℝ} (hB : 0 < B) (hlam' : 0 < lam')
    (hβ3 : 0 < 3 - β) (hα1 : 0 < α + 1) (hα : α < 0) :
    let g := zeroGammaProfile B lam' β α
    Continuous g ∧ g 0 = 0 ∧ (∀ s : ℝ, 0 ≤ s → 0 ≤ g s) ∧
      (∀ s : ℝ, 0 ≤ s → g s ≤ ((3 - β) * lam' / (α + 1)) ^ (1 / (3 - β)) *
        s ^ (1 + (α + 1) / (3 - β))) ∧
      (∀ s : ℝ, 0 < s → ContDiffAt ℝ 2 g s ∧ 0 < deriv g s ∧
        (deriv g s) ^ (2 - β) * iteratedDeriv 2 g s = lam' * (s + B) ^ α) := by
  intro g; have hcont_d := zeroGammaIntegrand_continuous (lam' := lam') (α := α) hB hβ3
  have hd_g : ∀ s : ℝ, HasDerivAt g (zeroGammaIntegrand B lam' β α s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hcont_d.intervalIntegrable 0 s)
      (hcont_d.stronglyMeasurableAtFilter volume (𝓝 s)) hcont_d.continuousAt
  have hderiv_g : deriv g = zeroGammaIntegrand B lam' β α := funext fun s ↦ (hd_g s).deriv
  refine ⟨continuous_iff_continuousAt.mpr fun s ↦ (hd_g s).continuousAt,
    intervalIntegral.integral_same, fun s hs ↦ intervalIntegral.integral_nonneg hs
      fun _ _ ↦ Real.rpow_nonneg (le_max_right _ 0) _, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rcases hs.eq_or_lt with rfl | hs_pos
    · rw [show g 0 = 0 from intervalIntegral.integral_same,
        Real.zero_rpow (by positivity : 1 + (α + 1) / (3 - β) ≠ 0), mul_zero]
    · set C₁ : ℝ := ((3 - β) * lam' / (α + 1)) ^ (1 / (3 - β))
      have hint := intervalIntegral.integral_mono_on hs_pos.le (hcont_d.intervalIntegrable 0 s)
        (intervalIntegrable_const (μ := volume)) fun τ hτ ↦ by
          have hsub : (max (τ + B) (B / 2)) ^ (α + 1) - B ^ (α + 1) ≤ s ^ (α + 1) := by
            rw [max_eq_left (by linarith [hτ.1] : B / 2 ≤ τ + B)]
            exact (sub_le_iff_le_add.mpr (Real.rpow_add_le_add_rpow hτ.1 hB.le hα1.le
              (by linarith))).trans (Real.rpow_le_rpow hτ.1 hτ.2 hα1.le)
          exact (Real.rpow_le_rpow (le_max_right _ 0) (max_le (mul_le_mul_of_nonneg_left hsub
            (by positivity)) (by positivity)) (one_div_pos.mpr hβ3).le).trans_eq <| by
              rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hs_pos.le _),
                ← Real.rpow_mul hs_pos.le, mul_one_div]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
      calc g s ≤ s * (C₁ * s ^ ((α + 1) / (3 - β))) := hint
        _ = C₁ * s ^ (1 + (α + 1) / (3 - β)) := by rw [Real.rpow_add hs_pos, Real.rpow_one]; ring
  · set k : ℝ → ℝ := fun τ ↦ (3 - β) * lam' / (α + 1) * ((τ + B) ^ (α + 1) - B ^ (α + 1))
    have hk_pos : ∀ τ ∈ Ioi (0 : ℝ), 0 < k τ := fun τ hτ ↦ mul_pos (by positivity) <|
      sub_pos.mpr (Real.rpow_lt_rpow hB.le (by linarith [mem_Ioi.mp hτ]) hα1)
    have hd_eq : EqOn (zeroGammaIntegrand B lam' β α) (fun τ ↦ k τ ^ (1 / (3 - β))) (Ioi 0) :=
      fun τ hτ ↦ by dsimp [zeroGammaIntegrand, k]; rw [max_eq_left
        (by linarith [mem_Ioi.mp hτ] : B / 2 ≤ τ + B), max_eq_left (hk_pos τ hτ).le]
    have hg_cd2 : ContDiffOn ℝ 2 g (Ioi 0) := by
      rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun τ _ ↦ (hd_g τ).differentiableAt.differentiableWithinAt, fun hω ↦ by simp at hω,
        hderiv_g ▸ ContDiffOn.congr (fun τ hτ ↦ ((contDiffAt_const.mul
          (((contDiffAt_id.add contDiffAt_const).rpow_const_of_ne (by linarith [mem_Ioi.mp hτ] :
            τ + B ≠ 0)).sub contDiffAt_const)).rpow_const_of_ne
          (hk_pos τ hτ).ne').contDiffWithinAt) hd_eq⟩
    have hk_d : HasDerivAt k ((3 - β) * lam' * (s + B) ^ α) s :=
      (((((Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl (by linarith : s + B ≠ 0))).comp s
        ((hasDerivAt_id s).add_const B)).sub_const (B ^ (α + 1))).const_mul ((3 - β) * lam' /
        (α + 1)))).congr_deriv (show ((3 - β) * lam' / (α + 1)) * ((α + 1) * (s + B) ^
          (α + 1 - 1) * 1) = (3 - β) * lam' * (s + B) ^ α by
            rw [add_sub_cancel_right, mul_one]; field_simp [hα1.ne'])
    have hd2_s := ((Real.hasDerivAt_rpow_const (p := 1 / (3 - β)) (Or.inl (hk_pos s hs).ne')).comp
      s hk_d).congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioi 0, Ioi_mem_nhds hs, hd_eq⟩)
    refine ⟨hg_cd2.contDiffAt (isOpen_Ioi.mem_nhds hs),
      by rw [hderiv_g, hd_eq hs]; exact Real.rpow_pos_of_pos (hk_pos s hs) _, ?_⟩
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_g, hd2_s.deriv, hd_eq hs,
      ← Real.rpow_mul (hk_pos s hs).le, one_div_mul_eq_div,
      show k s ^ ((2 - β) / (3 - β)) * (1 / (3 - β) * k s ^ (1 / (3 - β) - 1) * ((3 - β) *
        lam' * (s + B) ^ α)) = (k s ^ ((2 - β) / (3 - β)) * k s ^ (1 / (3 - β) - 1)) *
        (1 / (3 - β) * (3 - β)) * (lam' * (s + B) ^ α) by ring, ← Real.rpow_add (hk_pos s hs),
      show (2 - β) / (3 - β) + (1 / (3 - β) - 1) = 0 by field_simp [hβ3.ne']; ring,
      Real.rpow_zero, one_div_mul_cancel hβ3.ne', one_mul, one_mul]

private lemma zeroGammaProfile_lower_bound {B lam' β α δ r S : ℝ} (hB : 0 < B) (hlam' : 0 < lam')
    (hβ3 : 0 < 3 - β) (hα1 : 0 < α + 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr : 0 < r)
    (hrS : r ≤ S) (hBr : B ≤ δ * r) :
    (1 - δ ^ (α + 1)) ^ (1 / (3 - β)) * potentialCoeff lam' 0 β α *
        (S ^ potentialExp β 0 α - r ^ potentialExp β 0 α) ≤
      zeroGammaProfile B lam' β α S := by
  set ν := potentialExp β 0 α; set θ' := potentialCoeff lam' 0 β α
  have hν0 : 0 < ν := zero_lt_one.trans
    (one_lt_potentialExp (β := β) (γ := 0) (α := α) (by linarith : β + 0 < 3) (by linarith))
  have hθ' : 0 < θ' := potentialCoeff_pos hlam' (β := β) (γ := 0) (α := α)
    (by linarith : β + 0 < 3) (by linarith)
  have hν_sub : ν - 1 = (α + 1) / (3 - β) := by
    dsimp [ν]; rw [potentialExp_def]; field_simp [hβ3.ne']; ring
  have hcoeff_id : (3 - β) * lam' / (α + 1) = (θ' * ν) ^ (3 - β) := by
    have hcb := potentialCoeff_balance (lam := lam') (γ := 0) (β := β) (α := α)
      hlam' (by linarith) (by linarith)
    change θ' ^ (3 - β) * ν ^ (3 - β) * (ν - 1) = lam' * θ' ^ (0 : ℝ) at hcb
    rw [Real.rpow_zero, mul_one, hν_sub] at hcb
    rw [← hcb, Real.mul_rpow hθ'.le hν0.le]
    field_simp [hα1.ne', hβ3.ne']
  have h1δ_pos : 0 < 1 - δ ^ (α + 1) := sub_pos.mpr (Real.rpow_lt_one hδ0.le hδ1 hα1)
  set C_K : ℝ := (1 - δ ^ (α + 1)) ^ (1 / (3 - β)) * θ' * ν
  have hcont_d := zeroGammaIntegrand_continuous (lam' := lam') (α := α) hB hβ3
  have hcont_p : ContinuousOn (fun τ : ℝ ↦ C_K * τ ^ (ν - 1)) (Icc r S) :=
    continuousOn_const.mul fun τ hτ ↦ (continuousAt_id.rpow continuousAt_const
      (Or.inl (hr.trans_le hτ.1).ne')).continuousWithinAt
  have hmono_rs : C_K * (S ^ ν - r ^ ν) / ν ≤ ∫ τ in r..S, zeroGammaIntegrand B lam' β α τ := by
    have hint_eq : ∫ τ in r..S, C_K * τ ^ (ν - 1) = C_K * (S ^ ν - r ^ ν) / ν := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ ↦ by
        rw [uIcc_of_le hrS] at hτ
        exact (((Real.hasDerivAt_rpow_const (p := ν)
          (Or.inl (hr.trans_le hτ.1).ne')).const_mul C_K).div_const ν).congr_deriv
          (by field_simp [hν0.ne']))
        (hcont_p.intervalIntegrable_of_Icc hrS)]
      ring
    rw [← hint_eq]
    refine intervalIntegral.integral_mono_on hrS (hcont_p.intervalIntegrable_of_Icc hrS)
      (hcont_d.intervalIntegrable r S) fun τ hτ ↦ ?_
    have hτ_pos : 0 < τ := hr.trans_le hτ.1
    have hsub : (1 - δ ^ (α + 1)) * τ ^ (α + 1) ≤
        (max (τ + B) (B / 2)) ^ (α + 1) - B ^ (α + 1) := by
      have hB_le : B ^ (α + 1) ≤ δ ^ (α + 1) * τ ^ (α + 1) := (Real.mul_rpow hδ0.le hτ_pos.le) ▸
        Real.rpow_le_rpow hB.le (hBr.trans (mul_le_mul_of_nonneg_left hτ.1 hδ0.le)) hα1.le
      rw [max_eq_left (by linarith : B / 2 ≤ τ + B)]
      linarith [Real.rpow_le_rpow hτ_pos.le (by linarith : τ ≤ τ + B) hα1.le]
    have hlhs_pow : (C_K * τ ^ (ν - 1)) ^ (3 - β) =
        (1 - δ ^ (α + 1)) * (θ' * ν) ^ (3 - β) * τ ^ (α + 1) := by
      dsimp [C_K]; rw [mul_assoc _ θ' ν, Real.mul_rpow (by positivity)
        (Real.rpow_nonneg hτ_pos.le _), Real.mul_rpow (Real.rpow_nonneg h1δ_pos.le _)
        (mul_pos hθ' hν0).le, one_div, Real.rpow_inv_rpow h1δ_pos.le hβ3.ne',
        ← Real.rpow_mul hτ_pos.le, hν_sub, div_mul_cancel₀ _ hβ3.ne']
    have hk_ge : (1 - δ ^ (α + 1)) * (θ' * ν) ^ (3 - β) * τ ^ (α + 1) ≤
        (3 - β) * lam' / (α + 1) * ((max (τ + B) (B / 2)) ^ (α + 1) - B ^ (α + 1)) := by
      rw [hcoeff_id]
      nlinarith [mul_le_mul_of_nonneg_left hsub (Real.rpow_nonneg (mul_pos hθ' hν0).le (3 - β))]
    calc C_K * τ ^ (ν - 1) = ((C_K * τ ^ (ν - 1)) ^ (3 - β)) ^ (1 / (3 - β)) := by
          rw [one_div, Real.rpow_rpow_inv (by positivity) hβ3.ne']
      _ ≤ zeroGammaIntegrand B lam' β α τ := Real.rpow_le_rpow (by positivity)
          (by rw [hlhs_pow]; exact hk_ge.trans (le_max_left _ 0)) (one_div_pos.mpr hβ3).le
  have h0r_nn : 0 ≤ ∫ τ in (0 : ℝ)..r, zeroGammaIntegrand B lam' β α τ :=
    intervalIntegral.integral_nonneg hr.le fun _ _ ↦ Real.rpow_nonneg (le_max_right _ 0) _
  rw [show (1 - δ ^ (α + 1)) ^ (1 / (3 - β)) * θ' * (S ^ ν - r ^ ν) = C_K * (S ^ ν - r ^ ν) / ν by
    dsimp [C_K]; field_simp [hν0.ne']]
  change _ ≤ ∫ τ in (0 : ℝ)..S, zeroGammaIntegrand B lam' β α τ
  linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont_d.intervalIntegrable 0 r) (hcont_d.intervalIntegrable r S)]

private lemma radial_zeroGamma_neg_barrier_exists {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] {β lam' α ρ : ℝ} {x₀ : E} {u : E → ℝ}
    (hβ2 : β ≤ 2) (hlam' : 0 < lam') (hα1 : 0 < α + 1) (hα : α < 0) (hρ : 0 < ρ)
    (hlim : Filter.limsup (fun x : E ↦ ((u x / ‖x‖ ^ potentialExp β 0 α : ℝ) : EReal))
      (Bornology.cobounded E) < (potentialCoeff lam' 0 β α : EReal)) :
    ∀ ρ₁ : ℝ, ρ < ρ₁ → ∃ ρ_R R : ℝ, ∃ V_R : E → ℝ,
      ρ₁ + 1 < ρ_R ∧ ρ_R < R ∧ ContinuousOn V_R (closedBall x₀ R) ∧
      (∀ x ∈ closedBall x₀ R, 0 ≤ V_R x) ∧ (∀ x ∈ closedBall x₀ ρ_R, V_R x = 0) ∧
      (∀ x ∈ sphere x₀ R, u x ≤ V_R x) ∧
      IsFracInftySupersolOn (ball x₀ R \ closedBall x₀ ρ₁) β
        (fun x _ _ ↦ lam' * (‖x - x₀‖ - ρ) ^ α) V_R := by
  set ν := potentialExp β 0 α; set θ' := potentialCoeff lam' 0 β α; have hβ3 : 0 < 3 - β := by
    linarith
  have hν0 : 0 < ν := zero_lt_one.trans
    (one_lt_potentialExp (β := β) (γ := 0) (α := α) (by linarith : β + 0 < 3) (by linarith))
  have hθ' : 0 < θ' := potentialCoeff_pos hlam' (β := β) (γ := 0) (α := α)
    (by linarith : β + 0 < 3) (by linarith)
  obtain ⟨Φ, hΦ, hsph⟩ := exists_factor_sphere_le_of_limsup_lt x₀ hθ' hν0 hlim
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hsph
  set f_lim : ℝ → ℝ := fun δ ↦
    (1 - (max δ 0) ^ (α + 1)) ^ (1 / (3 - β)) * ((1 - δ ^ 2) ^ ν - (max δ 0) ^ ν)
  have hf_cont : ContinuousAt f_lim 0 :=
    ((continuousAt_const.sub ((continuousAt_id.max continuousAt_const).rpow_const
      (Or.inr hα1.le))).rpow_const (Or.inl (by simp [Real.zero_rpow hα1.ne']))).mul
      (((continuousAt_const.sub (continuousAt_id.pow 2)).rpow_const (Or.inl (by norm_num))).sub
        ((continuousAt_id.max continuousAt_const).rpow_const (Or.inr hν0.le)))
  have hf_0 : f_lim 0 = 1 := by simp [f_lim, Real.zero_rpow hα1.ne', Real.zero_rpow hν0.ne']
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.mp
    ((Metric.tendsto_nhds.mp (hf_0 ▸ hf_cont.tendsto)) (1 - Φ) (sub_pos.mpr hΦ.2))
  set δ : ℝ := min (δ₁ / 2) (1 / 8); set η : ℝ := δ ^ 2
  have hδ0 : 0 < δ := lt_min (half_pos hδ₁) (by norm_num)
  have hδ_lt : δ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have hη0 : 0 < η := sq_pos_of_pos hδ0; have hη_lt : η < 1 / 16 := by dsimp [η]; nlinarith
  have hΦ_lt : Φ < f_lim δ := by
    have hlt := hball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₁)))
    change dist (f_lim δ) 1 < 1 - Φ at hlt; rw [Real.dist_eq] at hlt; linarith [(abs_lt.mp hlt).1]
  intro ρ₁ hρ₁; set R : ℝ := max (max R₀ 1) ((ρ₁ + 2) / η); set ρ_R : ℝ := η * R
  set S : ℝ := (1 - η) * R; set B : ℝ := ρ_R - ρ
  have hR_pos : 0 < R := (zero_lt_one.trans_le (le_max_right R₀ 1)).trans_le (le_max_left _ _)
  have hρ₁_lt_ρR : ρ₁ + 1 < ρ_R := by
    have := (div_le_iff₀ hη0).mp (le_max_right (max R₀ 1) ((ρ₁ + 2) / η)); linarith
  have hρ_lt_ρR : ρ < ρ_R := by linarith [hρ.trans hρ₁]
  obtain ⟨hg_cont, hg0, hg_nn, hg_bound, hg_ode⟩ :=
    zeroGammaProfile_props (sub_pos.mpr hρ_lt_ρR) hlam' hβ3 hα1 hα
  set V_R : E → ℝ := fun x ↦
    if ‖x - x₀‖ ≤ ρ_R then 0 else zeroGammaProfile B lam' β α (‖x - x₀‖ - ρ_R)
  obtain ⟨hV_cont, hV_sup⟩ := isFracInftySupersolOn_radialDeadCore (E := E) (x₀ := x₀) (β := β)
    (ρ₀ := ρ_R) (R := R) (F := fun x _ _ ↦ lam' * shiftedHardyHenonWeight x₀ ρ α x)
    (hρ.trans hρ_lt_ρR) (by dsimp [ρ_R]; nlinarith) hg_cont.continuousOn hg0
    ⟨1, one_pos, ((3 - β) * lam' / (α + 1)) ^ (1 / (3 - β)), Real.rpow_pos_of_pos
      (div_pos (mul_pos hβ3 hlam') hα1) _, 1 + (α + 1) / (3 - β), by linarith [div_pos hα1 hβ3],
      fun s hs ↦ ⟨hg_nn s hs.1, hg_bound s hs.1⟩⟩ (fun s hs ↦ ⟨(hg_ode s hs.1).1,
        (hg_ode s hs.1).2.1⟩) (fun x _ _ ↦ mul_nonneg hlam'.le
        (shiftedHardyHenonWeight_nonneg x₀ ρ α x)) fun x _ hgt ↦ by
      rw [shiftedHardyHenonWeight_def, max_eq_left (sub_pos.mpr (hρ_lt_ρR.trans hgt)).le,
        (hg_ode _ (sub_pos.mpr hgt)).2.2,
        show ‖x - x₀‖ - ρ_R + B = ‖x - x₀‖ - ρ by dsimp [B]; ring]
  refine ⟨ρ_R, R, V_R, hρ₁_lt_ρR, by dsimp [ρ_R]; nlinarith, hV_cont, fun x _ ↦ by
      dsimp only [V_R]; split_ifs; exacts [le_rfl, hg_nn _ (sub_pos.mpr (not_le.mp ‹_›)).le],
    fun x hx ↦ by dsimp only [V_R]; simp [mem_closedBall_iff_norm.mp hx], fun x hx ↦ ?_,
    (hV_sup.mono (isOpen_ball.sdiff isClosed_closedBall) sdiff_subset).mono_forcing fun x hx _ ↦ by
      simp [shiftedHardyHenonWeight_def,
        max_eq_left (sub_pos.mpr (hρ₁.trans (not_le.mp (mem_closedBall_iff_norm.not.mp hx.2)))).le]⟩
  have hx_norm := mem_sphere_iff_norm.mp hx
  have hnot : ¬ ‖x - x₀‖ ≤ ρ_R := not_le.mpr (by rw [hx_norm]; dsimp [ρ_R]; nlinarith)
  have hdiff : S ^ ν - (δ * R) ^ ν = ((1 - δ ^ 2) ^ ν - δ ^ ν) * R ^ ν := by
    dsimp [S, η]; rw [Real.mul_rpow (by linarith) hR_pos.le, Real.mul_rpow hδ0.le hR_pos.le]; ring
  dsimp only [V_R]; rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, hx_norm,
    show R - ρ_R = S by dsimp [S, ρ_R]; ring]
  calc u x ≤ Φ * θ' * R ^ ν := hR₀ R ((le_max_left R₀ 1).trans (le_max_left _ _)) x hx
    _ ≤ f_lim δ * θ' * R ^ ν := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hΦ_lt.le hθ'.le) (Real.rpow_nonneg hR_pos.le ν)
    _ = (1 - δ ^ (α + 1)) ^ (1 / (3 - β)) * θ' * (S ^ ν - (δ * R) ^ ν) := by
        simp [f_lim, max_eq_left hδ0.le, hdiff]; ring
    _ ≤ zeroGammaProfile B lam' β α S := zeroGammaProfile_lower_bound (S := S)
        (sub_pos.mpr hρ_lt_ρR) hlam' hβ3 hα1 hδ0 (by linarith) (mul_pos hδ0 hR_pos)
        (by dsimp [S, η]; nlinarith) (by dsimp [B, ρ_R, η]; linarith)

end ZeroGammaNegAlphaBarrier

/-! ### Section 2: Pure Potential Liouville Theorems (Theorem 7, Corollaries 9 & 10) -/

section PotentialLiouville

private lemma grad_hess_const_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c₀ : ℝ) (x : E) :
    ∇ (fun _ : E ↦ c₀) x = 0 ∧ TauCeti.hessianOperator (fun _ : E ↦ c₀) x = 0 :=
  have hg : ∇ (fun _ : E ↦ c₀) = fun _ ↦ (0 : E) := funext fun _ ↦ by simp [gradient]
  ⟨congrFun hg x, by rw [← TauCeti.fderiv_gradient, hg, fderiv_const_apply]⟩

private lemma isFracInftySupersolOn_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (β c₀ : ℝ) {F : E → ℝ → E → ℝ}
    (hF : ∀ x : E, 0 ≤ F x c₀ 0) : IsFracInftySupersolOn Set.univ β F (fun _ : E ↦ c₀) :=
  isFracInftySupersolOn_of_contDiffOn isOpen_univ contDiff_const.contDiffOn fun x _ ↦ by
    obtain ⟨hg, hh⟩ := grad_hess_const_zero c₀ x
    rw [hg, hh, show fracInftyLowerJet β (0 : E) (0 : E →L[ℝ] E) = 0 by
      rcases eq_or_ne β 2 with rfl | hβ <;> simp [*]]; exact hF x

private lemma isFracInftySolOn_const_zero_rhs {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (β c₀ : ℝ) {F : E → ℝ → E → ℝ}
    (hF : ∀ x : E, F x c₀ 0 = 0) : IsFracInftySolOn Set.univ β F (fun _ : E ↦ c₀) :=
  isFracInftySolOn_iff.mpr ⟨isFracInftySubsolOn_of_contDiffOn isOpen_univ contDiff_const.contDiffOn
    fun x _ ↦ by
      obtain ⟨hg, hh⟩ := grad_hess_const_zero c₀ x
      rw [hg, hh, show fracInftyUpperJet β (0 : E) (0 : E →L[ℝ] E) = 0 by
        rcases eq_or_ne β 2 with rfl | hβ <;> simp [*], hF x],
    isFracInftySupersolOn_const β c₀ fun x ↦ (hF x).ge⟩

private lemma const_limsup_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (c₀ p θ : ℝ) (hp : 0 < p) (hθ : 0 < θ) :
    Filter.limsup (fun x : E ↦ ((c₀ / ‖x‖ ^ p : ℝ) : EReal)) (Bornology.cobounded E) <
      (θ : EReal) := by
  rw [limsup_const_div_norm_rpow c₀ hp]; exact EReal.coe_lt_coe_iff.mpr hθ

private lemma exists_strict_lt_potentialCoeff_zero {β α Λ_lam b : ℝ} (hβ2 : β ≤ 2)
    (hα1 : -1 < α) (hΛ_lam : 0 < Λ_lam) (hb : b < potentialCoeff Λ_lam 0 β α) :
    ∃ lam' : ℝ, 0 < lam' ∧ lam' < Λ_lam ∧ b < potentialCoeff lam' 0 β α := by
  have hD : 0 < (4 - β + α) ^ (3 - β) * (1 + α + 0) :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith)
  have hcont : ContinuousAt (fun t : ℝ ↦ potentialCoeff t 0 β α) Λ_lam := by
    simp_rw [potentialCoeff_def]
    exact ((continuousAt_id.mul continuousAt_const).div_const _).rpow continuousAt_const
      (Or.inl (div_pos (mul_pos hΛ_lam (Real.rpow_pos_of_pos (by linarith) _)) hD).ne')
  obtain ⟨lam', hgt, hmem⟩ := (((hcont.tendsto.eventually (Ioi_mem_nhds hb)).filter_mono
    nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hΛ_lam)).exists
  exact ⟨lam', hmem.1, hmem.2, hgt⟩

/-- **Corollary 9 (Subsolution extension of Theorem 7)**: nonnegative entire subsolutions of
$\Delta_\infty^\beta u \ge \lambda \mathcal{W}(x) (u^+)^\gamma$ with
$a_1 (|x - x_0| - \rho)_+^\alpha \le \mathcal{W}(x)$ ($a_1 > 0$) and strict growth below
$\theta(\lambda a_1, \gamma, \beta, \alpha)$ vanish identically on `E`. -/
theorem liouville_potential_subsol {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {β lam γ α ρ a₁ : ℝ} {x₀ : E} {weight u : E → ℝ}
    (hρ : 0 < ρ) (hlam : 0 < lam) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hγ0 : 0 ≤ γ)
    (hβγ : β + γ < 3) (hαγ : -1 - γ < α) (ha₁ : 0 < a₁)
    (hweight : ∀ x : E, a₁ * shiftedHardyHenonWeight x₀ ρ α x ≤ weight x)
    (hu_nn : ∀ x : E, 0 ≤ u x)
    (hu_sub : IsFracInftySubsolOn Set.univ β (fun x r _ ↦ lam * weight x * (max r 0) ^ γ) u)
    (hlim : Filter.limsup (fun x : E ↦ ((u x / ‖x‖ ^ potentialExp β γ α : ℝ) : EReal))
      (Bornology.cobounded E) < (potentialCoeff (lam * a₁) γ β α : EReal)) :
    ∀ x : E, u x = 0 := by
  have hαγ' : -1 < α + γ := by linarith
  have hc0 := isProperModelCoeff_gradPower 0; have hΛ : 0 < lam * a₁ := mul_pos hlam ha₁
  obtain ⟨hu_sub0, hu_ann⟩ := subsol_univ_zero_and_ann (m := 0) hc0 (fun _ ↦ le_rfl) hlam.le
    ha₁.le hweight (by simpa only [zero_mul, zero_add] using hu_sub)
  rcases hγ0.eq_or_lt with rfl | hγ_pos
  · obtain ⟨b, hb_lt, hb_ev⟩ := limsup_div_norm_rpow_lt_iff.mp hlim
    obtain ⟨lam', hlam'_pos, hlam'_lt, hb_lt'⟩ :=
      exists_strict_lt_potentialCoeff_zero hβ2 (by linarith : -1 < α) hΛ hb_lt
    have hlim' := limsup_div_norm_rpow_lt_iff.mpr ⟨b, hb_lt', hb_ev⟩
    refine eq_zero_of_annular_deadCore_barrier_strictForcing hc0 (fun _ ↦ le_rfl) hβ0 hβ2 le_rfl
      (by linarith) hlam'_pos hlam'_lt hρ hu_nn hu_sub0
      (by simpa only [zero_mul, zero_add, Real.rpow_zero, mul_one] using hu_ann) fun ρ₁ hρ₁ ↦ ?_
    rcases le_or_gt 0 α with hα0 | hα_neg
    · simpa only [Real.rpow_zero, mul_one] using radial_deadCore_barrier_exists hc0
        (fun _ ↦ le_rfl) (potentialCoeff_pos hlam'_pos hβγ hαγ') (one_lt_potentialExp hβγ hαγ')
        hlam'_pos hρ hlim' (fun x _ ρ_R hρ_le hgt ↦ radial_deadCore_potential_le hc0
          (fun _ ↦ le_rfl) hlam'_pos hβγ hαγ' hα0 hρ_le hgt) ρ₁ hρ₁
    · simpa only [zero_mul, zero_add] using radial_zeroGamma_neg_barrier_exists (x₀ := x₀) hβ2
        hlam'_pos (by linarith) hα_neg hρ hlim' ρ₁ hρ₁
  · refine eq_zero_of_annular_deadCore_barrier hc0 (fun _ ↦ le_rfl) hβ0 hβ2 le_rfl (by linarith)
      hΛ hγ_pos hρ hu_nn hu_sub0 (by simpa only [zero_mul, zero_add] using hu_ann) ?_
    rcases le_or_gt 0 α with hα0 | hα_neg
    · exact radial_deadCore_barrier_exists hc0 (fun _ ↦ le_rfl) (potentialCoeff_pos hΛ hβγ hαγ')
        (one_lt_potentialExp hβγ hαγ') hΛ hρ hlim fun x _ ρ_R hρ_le hgt ↦
          radial_deadCore_potential_le hc0 (fun _ ↦ le_rfl) hΛ hβγ hαγ' hα0 hρ_le hgt
    · exact radial_iterate_barrier_exists_neg hc0 (fun _ ↦ le_rfl) hΛ hγ_pos hβγ hαγ' hα_neg
        hρ hlim

/-- **Theorem 7 (Liouville-type result I, `\label{theo: Liouville-type result I}`)**: nonnegative
entire solutions of $\Delta_\infty^\beta u = \lambda \mathcal{W}(x) (u^+)^\gamma$ with
$a_1 (|x - x_0| - \rho)_+^\alpha \le \mathcal{W}(x)$ ($a_1 > 0$) and strict growth below
$\theta(\lambda a_1, \gamma, \beta, \alpha)$ vanish identically on `E`. -/
theorem liouville_potential {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {β lam γ α ρ a₁ : ℝ} {x₀ : E} {weight u : E → ℝ}
    (hρ : 0 < ρ) (hlam : 0 < lam) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hγ0 : 0 ≤ γ)
    (hβγ : β + γ < 3) (hαγ : -1 - γ < α) (ha₁ : 0 < a₁)
    (hweight : ∀ x : E, a₁ * shiftedHardyHenonWeight x₀ ρ α x ≤ weight x)
    (hu_nn : ∀ x : E, 0 ≤ u x)
    (hu_sol : IsFracInftySolOn Set.univ β (fun x r _ ↦ lam * weight x * (max r 0) ^ γ) u)
    (hlim : Filter.limsup (fun x : E ↦ ((u x / ‖x‖ ^ potentialExp β γ α : ℝ) : EReal))
      (Bornology.cobounded E) < (potentialCoeff (lam * a₁) γ β α : EReal)) :
    ∀ x : E, u x = 0 :=
  liouville_potential_subsol hρ hlam hβ0 hβ2 hγ0 hβγ hαγ ha₁ hweight hu_nn
    (isFracInftySolOn_iff.mp hu_sol).1 hlim

/-- **Corollary 10**: every positive constant `c₀ > 0` is an entire viscosity supersolution of
$\Delta_\infty^\beta u \le \lambda \mathcal{W}(x) (u^+)^\gamma$ ($\mathcal{W} \ge 0$) with
asymptotic ratio $0 < \theta(\lambda, \gamma, \beta, \alpha)$. -/
theorem const_isFracInftySupersolOn_potential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] {β lam γ α : ℝ} {weight : E → ℝ}
    (c₀ : ℝ) (hc₀ : 0 < c₀) (hlam : 0 < lam) (hβγ : β + γ < 3) (hαγ : -1 - γ < α)
    (hweight : ∀ x : E, 0 ≤ weight x) :
    IsFracInftySupersolOn Set.univ β
        (fun x r _ ↦ lam * weight x * (max r 0) ^ γ) (fun _ : E ↦ c₀) ∧
      Filter.limsup (fun x : E ↦ ((c₀ / ‖x‖ ^ potentialExp β γ α : ℝ) : EReal))
        (Bornology.cobounded E) < (potentialCoeff lam γ β α : EReal) :=
  ⟨isFracInftySupersolOn_const β c₀ fun x ↦ by
      rw [max_eq_left hc₀.le]; have := hweight x; positivity,
    const_limsup_lt c₀ (potentialExp β γ α) (potentialCoeff lam γ β α)
      (potentialExp_pos hβγ (by linarith)) (potentialCoeff_pos hlam hβγ (by linarith))⟩

end PotentialLiouville

/-! ### Section 3: Sharpness of Theorem 7 (Corollary 8) -/

section SharpnessCorollary8

private lemma tendsto_smul_nhdsGT_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : Tendsto (fun t : ℝ ↦ t • v) (𝓝[>] 0) (𝓝 0) := by
  simpa only [zero_smul, id_eq] using
    (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).smul_const v

private lemma tendsto_const_mul_rpow_nhdsGT_zero (C : ℝ) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun t : ℝ ↦ C * t ^ q) (𝓝[>] 0) (𝓝 0) := by
  simpa [Real.zero_rpow hq.ne'] using
    ((Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto.mono_left
      nhdsWithin_le_nhds).const_mul C

/-- **Corollary 8 (Punctured sharpness for all `-1 - γ < α`)**:
$h(x) = \theta(\lambda, \gamma, \beta, \alpha) |x|^p$ with $|x|^\alpha$ solves the equation on
$E \setminus \{0\}$ attaining equality in Theorem 7's asymptotic ratio. -/
theorem theorem7_sharpness_punctured {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {β lam γ α : ℝ} (hlam : 0 < lam) (hβγ : β + γ < 3)
    (hαγ : -1 - γ < α) :
    let h : E → ℝ := fun x ↦ potentialCoeff lam γ β α * ‖x‖ ^ potentialExp β γ α
    let weight : E → ℝ := fun x ↦ ‖x‖ ^ α
    IsFracInftySolOn {x : E | x ≠ 0} β (fun x r _ ↦ lam * weight x * (max r 0) ^ γ) h ∧
      Filter.limsup (fun x : E ↦ ((h x / ‖x‖ ^ potentialExp β γ α : ℝ) : EReal))
        (Bornology.cobounded E) = (potentialCoeff lam γ β α : EReal) := by
  intro h weight; have hαγ' : -1 < α + γ := by linarith
  set p := potentialExp β γ α; set θ := potentialCoeff lam γ β α; set prof := powerProfile θ p
  have hp0 := potentialExp_pos hβγ hαγ'; have hθ0 := potentialCoeff_pos hlam hβγ hαγ'
  have h_eq : h = fun x : E ↦ prof ‖x - 0‖ := funext fun x ↦ by
    dsimp only [h, prof, p, θ]; rw [powerProfile_def, sub_zero]
  have hcd_all : ∀ x ∈ {y : E | y ≠ 0}, ContDiffAt ℝ 2 h x ∧ fracInftyJet β (∇ h x)
      (TauCeti.hessianOperator h x) = lam * weight x * (max (h x) 0) ^ γ ∧ ∇ h x ≠ 0 :=
    fun x hx ↦ by
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hdp : 0 < deriv prof ‖x - 0‖ := by simpa using powerProfile_deriv_pos hθ0 hp0 hx_pos
      obtain ⟨hcd, -, hgn, hlap⟩ := radial_gradient_and_fracInftyLaplacian (x₀ := 0) hx
        (by simpa using powerProfile_contDiffAt θ p hx_pos) (Or.inr hdp.ne')
      rw [← h_eq] at hcd; rw [← h_eq, abs_of_pos hdp, sub_zero] at hgn hlap
      refine ⟨hcd, ?_, norm_pos_iff.mp (hgn.symm ▸ by simpa using hdp)⟩
      rw [fracInftyJet_def, ← TauCeti.PDE.infinityLaplacian_def, hlap,
        mul_comm ((deriv prof ‖x‖) ^ (2 - β)), potentialProfile_ode hlam hβγ hαγ' hx_pos,
        show powerProfile (potentialCoeff lam γ β α) (potentialExp β γ α) ‖x‖ = h x by
          simp [h, powerProfile_def],
        max_eq_left (mul_nonneg hθ0.le (Real.rpow_nonneg hx_pos.le p))]
  have hne : NeBot (Bornology.cobounded E) := NormedSpace.cobounded_neBot ℝ E
  refine ⟨isFracInftySolOn_of_contDiffOn isOpen_ne (fun x hx ↦ (hcd_all x hx).1.contDiffWithinAt)
    (fun x hx ↦ by rw [fracInftyUpperJet_eq_fracInftyJet_of_ne_zero β (hcd_all x hx).2.2,
      (hcd_all x hx).2.1]) (fun x hx ↦ by rw [fracInftyLowerJet_eq_fracInftyJet_of_ne_zero β
        (hcd_all x hx).2.2, (hcd_all x hx).2.1]), ?_⟩
  rw [Filter.limsup_congr (show (fun x : E ↦ ((h x / ‖x‖ ^ p : ℝ) : EReal)) =ᶠ[cobounded E]
      fun _ ↦ (θ : EReal) from (tendsto_norm_cobounded_atTop.eventually
        (eventually_ge_atTop (1 : ℝ))).mono fun x hx1 ↦ by dsimp only [h]; rw
          [mul_div_cancel_right₀ θ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx1) p).ne']),
    Filter.limsup_const]

/-- **Corollary 8 (Global sharpness for `0 ≤ α`)**: for `0 ≤ α` and `0 ≤ β ≤ 2`,
$h(x) = \theta(\lambda, \gamma, \beta, \alpha) |x|^p$ with $|x|^\alpha$ is an entire solution on
`Set.univ` attaining equality in Theorem 7's asymptotic ratio. -/
theorem theorem7_sharpness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {β lam γ α : ℝ} (hlam : 0 < lam) (_hβ0 : 0 ≤ β)
    (hβ2 : β ≤ 2) (hγ0 : 0 ≤ γ) (hβγ : β + γ < 3) (hα0 : 0 ≤ α) :
    let h : E → ℝ := fun x ↦ potentialCoeff lam γ β α * ‖x‖ ^ potentialExp β γ α
    let weight : E → ℝ := fun x ↦ ‖x‖ ^ α
    IsFracInftySolOn Set.univ β (fun x r _ ↦ lam * weight x * (max r 0) ^ γ) h ∧
      Filter.limsup (fun x : E ↦ ((h x / ‖x‖ ^ potentialExp β γ α : ℝ) : EReal))
        (Bornology.cobounded E) = (potentialCoeff lam γ β α : EReal) := by
  intro h weight; have hαγ' : -1 < α + γ := by linarith
  obtain ⟨hpunct, hlim⟩ := theorem7_sharpness_punctured (E := E) hlam hβγ (by linarith)
  set p := potentialExp β γ α; set θ := potentialCoeff lam γ β α
  have hp1 := one_lt_potentialExp hβγ hαγ'; have hθ0 := potentialCoeff_pos hlam hβγ hαγ'
  have hh0 : h 0 = 0 := by
    dsimp only [h]; rw [norm_zero, Real.zero_rpow (zero_lt_one.trans hp1).ne', mul_zero]
  have hh_smul : ∀ (v : E) {t : ℝ}, 0 ≤ t → h (t • v) = θ * ‖v‖ ^ p * t ^ p := fun v t ht0 ↦ by
    dsimp only [h, p, θ]; rw [norm_smul, Real.norm_of_nonneg ht0,
      Real.mul_rpow ht0 (norm_nonneg v)]; ring
  have hquad_case : α = 0 → γ = 0 → β = 2 → ContDiffAt ℝ 2 h 0 ∧
      TauCeti.hessianOperator h 0 = lam • ContinuousLinearMap.id ℝ E := by
    rintro rfl rfl rfl
    have hfn : h = fun z : E ↦ lam / 2 * ‖z‖ ^ 2 + 0 := funext fun z ↦ by
      dsimp only [h, p, θ]; rw [potentialExp_def, potentialCoeff_def]; norm_num
    have hcd : ContDiff ℝ ⊤ h := (show h = fun y : E ↦ (lam / 2) * ⟪y, y⟫_ℝ from
      funext fun y ↦ by simp [hfn]) ▸ contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)
    exact ⟨hcd.contDiffAt.of_le (by simp), by rw [← TauCeti.fderiv_gradient, show ∇ h = fun y : E ↦
      lam • y from funext fun y ↦ by rw [hfn, TauCeti.gradient_mul_norm_sq_add]]; exact
      ((hasFDerivAt_id (0 : E)).const_smul lam).fderiv⟩
  have hRHS0_eq : α = 0 → γ = 0 → lam * weight 0 * (max (h 0) 0) ^ γ = lam := fun hα hγ ↦ by
    simp [weight, hh0, hα, hγ]
  have hRHS0_zero : ¬ (α = 0 ∧ γ = 0) → lam * weight 0 * (max (h 0) 0) ^ γ = 0 := fun hne ↦ by
    rw [hh0, max_self]; by_cases hα : α = 0
    · simp [weight, Real.zero_rpow (fun h ↦ hne ⟨hα, h⟩)]
    · simp [weight, Real.zero_rpow hα]
  obtain ⟨e, he_sph⟩ := sphere_zero_one_nonempty (E := E)
  have he1 : ‖e‖ = 1 := mem_sphere_zero_iff_norm.mp he_sph
  have h_cont : Continuous h :=
    continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr (zero_lt_one.trans hp1).le)
  refine ⟨isFracInftySolOn_iff.mpr
    ⟨isFracInftySubsolOn_iff.mpr ⟨h_cont.continuousOn.upperSemicontinuousOn, ?_⟩,
     isFracInftySupersolOn_iff.mpr ⟨h_cont.continuousOn.lowerSemicontinuousOn, ?_⟩⟩, hlim⟩
  · intro x₀ _ φ hφ ht; by_cases hx₀ : x₀ = 0
    · subst hx₀
      have ht_nb := TauCeti.PDE.strictTouchesFromAboveOn_iff.mp ht; rw [nhdsWithin_univ] at ht_nb
      have hmin : IsLocalMin φ 0 := ht_nb.2.2.mono fun y hy ↦ by
        by_cases hy0 : y = 0; · simp [hy0]
        · linarith [ht_nb.2.1.symm.trans hh0,
            mul_nonneg hθ0.le (Real.rpow_nonneg (norm_nonneg y) p), hy hy0]
      have hgrad0 : ∇ φ 0 = 0 := by simp [gradient, hmin.fderiv_eq_zero]
      have hmem := TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn hφ ht.touchesFromAboveOn
      rw [TauCeti.PDE.mem_upperSemijet_iff, nhdsWithin_univ] at hmem
      have hray : ∀ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
          θ * t ^ p ≤ ((1 / 2 : ℝ) * ⟪e, TauCeti.hessianOperator φ 0 e⟫_ℝ + ε) * t ^ 2 :=
        fun ε hε ↦ by
          filter_upwards [(tendsto_smul_nhdsGT_zero e).eventually (hmem.2.2 ε hε),
            self_mem_nhdsWithin] with t ht_q (ht0 : 0 < t)
          simp only [hh0, hgrad0, sub_zero, inner_zero_left, zero_add, map_smul, he1, mul_one,
            real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos ht0] at ht_q
          rw [hh_smul e ht0.le, he1, Real.one_rpow, mul_one, real_inner_comm] at ht_q; linarith
      rw [hgrad0]; by_cases hαγ0 : α = 0 ∧ γ = 0
      · rcases eq_or_lt_of_le hβ2 with rfl | hβ_lt
        · obtain ⟨hh_cd, hh_hess⟩ := hquad_case hαγ0.1 hαγ0.2 rfl
          obtain ⟨-, hhess_le⟩ :=
            TauCeti.PDE.eq_gradient_and_le_hessianOperator_of_mem_upperSemijet isOpen_univ hh_cd
              (TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn hφ ht.touchesFromAboveOn)
          rw [hRHS0_eq hαγ0.1 hαγ0.2, fracInftyUpperJet_two_zero, ← maxRayleigh_smul_id (E := E)
            lam, ← hh_hess]
          exact maxRayleigh_mono fun v ↦ by simpa [real_inner_comm] using hhess_le v
        · exfalso; have hp_lt2 : p < 2 := by dsimp [p]; rw [potentialExp_def, hαγ0.1, hαγ0.2,
            add_zero, sub_zero, div_lt_iff₀ (by linarith)]; linarith
          set C := (1 / 2 : ℝ) * ⟪e, TauCeti.hessianOperator φ 0 e⟫_ℝ + 1
          have h_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, θ ≤ C * t ^ (2 - p) := by
            filter_upwards [hray 1 one_pos, self_mem_nhdsWithin] with t ht_q (ht0 : 0 < t)
            rw [show t ^ 2 = t ^ (2 - p) * t ^ p by
              rw [← show t ^ (2 : ℝ) = t ^ 2 by norm_cast, ← Real.rpow_add ht0]; congr 1; ring]
              at ht_q
            exact le_of_mul_le_mul_right (by dsimp [C]; linarith) (Real.rpow_pos_of_pos ht0 p)
          linarith [le_of_tendsto_of_tendsto tendsto_const_nhds
            (tendsto_const_mul_rpow_nhdsGT_zero C (sub_pos.mpr hp_lt2)) h_ev]
      · rw [hRHS0_zero hαγ0]; rcases eq_or_lt_of_le hβ2 with rfl | hβ_lt
        · rw [fracInftyUpperJet_two_zero]
          refine le_trans (le_of_forall_pos_le_add fun ε hε ↦ ?_)
            (inner_le_maxRayleigh_of_mem_sphere _ he_sph)
          obtain ⟨t, ht_q, (ht0 : 0 < t)⟩ :=
            ((hray (ε / 2) (half_pos hε)).and self_mem_nhdsWithin).exists
          linarith [nonneg_of_mul_nonneg_left
            ((mul_nonneg hθ0.le (Real.rpow_nonneg ht0.le p)).trans ht_q) (sq_pos_of_pos ht0)]
        · rw [fracInftyUpperJet_eq_fracInftyJet_of_ne hβ_lt.ne, fracInftyJet_zero_left]
    · have ht' := TauCeti.PDE.strictTouchesFromAboveOn_iff.mp ht
      exact (isFracInftySubsolOn_iff.mp ((isFracInftySolOn_iff.mp hpunct).1.mono isOpen_ne
        Subset.rfl)).2 x₀ hx₀ φ hφ (TauCeti.PDE.strictTouchesFromAboveOn_iff.mpr
          ⟨hx₀, ht'.2.1, ht'.2.2.filter_mono (nhdsWithin_mono x₀ (subset_univ _))⟩)
  · intro x₀ _ φ hφ ht; by_cases hx₀ : x₀ = 0
    · subst hx₀
      have hmem := TauCeti.PDE.mem_lowerSemijet_of_touchesFromBelowOn hφ ht.touchesFromBelowOn
      rw [TauCeti.PDE.mem_lowerSemijet_iff, nhdsWithin_univ] at hmem
      have hray_lo : ∀ (v : E) {ε : ℝ}, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0,
          ⟪∇ φ 0, v⟫_ℝ + t * ((1 / 2 : ℝ) * ⟪TauCeti.hessianOperator φ 0 v, v⟫_ℝ -
            ε * ‖v‖ ^ 2) ≤ θ * ‖v‖ ^ p * t ^ (p - 1) := fun v ε hε ↦ by
        filter_upwards [(tendsto_smul_nhdsGT_zero v).eventually (hmem.2.2 ε hε),
          self_mem_nhdsWithin] with t ht_q (ht0 : 0 < t)
        have htp : t ^ p = t ^ (p - 1) * t := by
          conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add ht0, Real.rpow_one]
        simp only [hh0, sub_zero, real_inner_smul_right, map_smul, real_inner_smul_left,
          norm_smul, Real.norm_eq_abs, abs_of_pos ht0, mul_pow] at ht_q
        rw [hh_smul v ht0.le, htp] at ht_q; exact le_of_mul_le_mul_right (by linarith) ht0
      have hgrad0 : ∇ φ 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp <| le_antisymm (by
        rw [← real_inner_self_eq_norm_sq]
        have hlim_lhs : Tendsto (fun t : ℝ ↦ ⟪∇ φ 0, ∇ φ 0⟫_ℝ + t * ((1 / 2 : ℝ) *
            ⟪TauCeti.hessianOperator φ 0 (∇ φ 0), ∇ φ 0⟫_ℝ - 1 * ‖∇ φ 0‖ ^ 2)) (𝓝[>] 0)
            (𝓝 ⟪∇ φ 0, ∇ φ 0⟫_ℝ) := by
          simpa using tendsto_const_nhds.add ((tendsto_id.mono_left
            (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul_const _)
        exact le_of_tendsto_of_tendsto hlim_lhs (tendsto_const_mul_rpow_nhdsGT_zero
          (θ * ‖∇ φ 0‖ ^ p) (sub_pos.mpr hp1)) (hray_lo (∇ φ 0) one_pos)) (sq_nonneg _))
      rw [hgrad0]; rcases eq_or_lt_of_le hβ2 with rfl | hβ_lt
      · by_cases hαγ0 : α = 0 ∧ γ = 0
        · obtain ⟨hh_cd, hh_hess⟩ := hquad_case hαγ0.1 hαγ0.2 rfl
          obtain ⟨-, hhess_le⟩ :=
            TauCeti.PDE.eq_gradient_and_hessianOperator_le_of_mem_lowerSemijet isOpen_univ hh_cd
              (TauCeti.PDE.mem_lowerSemijet_of_touchesFromBelowOn hφ ht.touchesFromBelowOn)
          rw [hRHS0_eq hαγ0.1 hαγ0.2, fracInftyLowerJet_two_zero, ← minRayleigh_smul_id (E := E)
            lam, ← hh_hess]
          exact minRayleigh_mono fun v ↦ by simpa [real_inner_comm] using hhess_le v
        · rw [hRHS0_zero hαγ0, fracInftyLowerJet_two_zero]
          refine (minRayleigh_le_inner_of_mem_sphere _ he_sph).trans
            (le_of_forall_pos_le_add fun ε hε ↦ ?_)
          have hp_gt2 : 2 < p := by
            have : 0 < α + 2 * γ := by by_contra h; exact hαγ0 ⟨by linarith, by linarith⟩
            dsimp [p]; rw [potentialExp_def, lt_div_iff₀ (by linarith)]; linarith
          have h_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
              (1 / 2 : ℝ) * ⟪e, TauCeti.hessianOperator φ 0 e⟫_ℝ - ε / 2 ≤ θ * t ^ (p - 2) := by
            filter_upwards [hray_lo e (half_pos hε), self_mem_nhdsWithin] with
              t ht_q (ht0 : 0 < t)
            have htp : t ^ (p - 1) = t ^ (p - 2) * t := by
              conv_lhs => rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add ht0, Real.rpow_one]
            rw [hgrad0, inner_zero_left, zero_add, he1, Real.one_rpow, one_pow, mul_one, htp,
              real_inner_comm] at ht_q
            exact le_of_mul_le_mul_right (by linarith) ht0
          linarith [le_of_tendsto_of_tendsto tendsto_const_nhds
            (tendsto_const_mul_rpow_nhdsGT_zero θ (sub_pos.mpr hp_gt2)) h_ev]
      · rw [fracInftyLowerJet_eq_fracInftyJet_of_ne hβ_lt.ne, fracInftyJet_zero_left]
        exact mul_nonneg (mul_nonneg hlam.le (Real.rpow_nonneg (norm_nonneg _) α))
          (Real.rpow_nonneg (le_max_right _ 0) γ)
    · have ht' := TauCeti.PDE.strictTouchesFromBelowOn_iff.mp ht
      exact (isFracInftySupersolOn_iff.mp ((isFracInftySolOn_iff.mp hpunct).2.mono isOpen_ne
        Subset.rfl)).2 x₀ hx₀ φ hφ (TauCeti.PDE.strictTouchesFromBelowOn_iff.mpr
          ⟨hx₀, ht'.2.1, ht'.2.2.filter_mono (nhdsWithin_mono x₀ (subset_univ _))⟩)

end SharpnessCorollary8

/-! ### Section 4: Combined Hardy–Hénon Liouville Theorems (Theorem 11, Corollaries 12 & 13) -/

section CombinedLiouville

/-- **Corollary 12**: any positive constant `c₀ > 0` is an entire viscosity supersolution of
$\Delta_\infty^\beta u \le c H(u, \nabla u) + \lambda \mathcal{W}(x) (u^+)^\gamma$
($\mathcal{W} \ge 0$) with ratio $0 < \tau(|c|, \lambda, \beta, m, q, \gamma, \alpha)$. -/
theorem const_isFracInftySupersolOn_combined {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] {kind : HamiltonianKind}
    {β c m q lam γ α : ℝ} {weight : E → ℝ} (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hc : IsActiveModelCoeff kind c q) (hq : 0 ≤ q) (hmqβ : m + q + β < 3) (hlam : 0 < lam)
    (hβγ : β + γ < 3) (hαγ : -1 - γ < α) (hweight : ∀ x : E, 0 ≤ weight x) :
    IsFracInftySupersolOn Set.univ β (fun x r p ↦
        c * modelHamiltonian kind m r p + lam * weight x * (max r 0) ^ γ) (fun _ : E ↦ c₀) ∧
      Filter.limsup (fun x : E ↦ ((c₀ / ‖x‖ ^ combinedExp β m q γ α : ℝ) : EReal))
        (Bornology.cobounded E) < (combinedCoeff |c| lam β m q γ α : EReal) :=
  ⟨isFracInftySupersolOn_const β c₀ fun x ↦ by
      rw [max_eq_left hc₀.le]
      exact add_nonneg (nonneg_mul_modelHamiltonian (hc.isProperModelCoeff hq)
        hc.gradPower_nonneg m c₀ 0) (by have := hweight x; positivity),
    const_limsup_lt c₀ (combinedExp β m q γ α) (combinedCoeff |c| lam β m q γ α)
      (combinedExp_pos hq hmqβ hβγ (by linarith))
      (combinedCoeff_pos hc.abs_coeff_pos hlam hq hmqβ hβγ (by linarith))⟩

/-- **Corollary 13 (Subsolution extension of Theorem 11)**: nonnegative entire subsolutions of
$\Delta_\infty^\beta u \ge c H(u, \nabla u) + \lambda \mathcal{W}(x) (u^+)^\gamma$ with
$a_1 (|x - x_0| - \rho)_+^\alpha \le \mathcal{W}(x)$ ($a_1 > 0$) and strict growth below
$\tau(|c|, \lambda a_1, \beta, m, q, \gamma, \alpha)$ vanish identically. -/
theorem liouville_combined_subsol {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {kind : HamiltonianKind}
    {β c m q lam γ α ρ a₁ : ℝ} {x₀ : E} {weight u : E → ℝ}
    (hc : IsActiveModelCoeff kind c q) (hm0 : 0 ≤ m) (hq : 0 ≤ q) (hmqβ : m + q + β < 3)
    (hρ : 0 < ρ) (hlam : 0 < lam) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hγ0 : 0 ≤ γ)
    (hβγ : β + γ < 3) (hαγ : -1 - γ < α) (ha₁ : 0 < a₁)
    (hweight : ∀ x : E, a₁ * shiftedHardyHenonWeight x₀ ρ α x ≤ weight x)
    (hu_nn : ∀ x : E, 0 ≤ u x) (hu_sub : IsFracInftySubsolOn Set.univ β
      (fun x r p ↦ c * modelHamiltonian kind m r p + lam * weight x * (max r 0) ^ γ) u)
    (hlim : Filter.limsup (fun x : E ↦ ((u x / ‖x‖ ^ combinedExp β m q γ α : ℝ) : EReal))
      (Bornology.cobounded E) < (combinedCoeff |c| (lam * a₁) β m q γ α : EReal)) :
    ∀ x : E, u x = 0 := by
  have hc_p := hc.isProperModelCoeff hq; have hΛ : 0 < lam * a₁ := mul_pos hlam ha₁
  by_cases hlt : gradExp β m q < potentialExp β γ α
  · have hlim' : Filter.limsup (fun x : E ↦ ((u x / ‖x‖ ^ gradExp β m q : ℝ) : EReal))
        (Bornology.cobounded E) < (gradCoeff |c| β m q : EReal) := by
      simpa [combinedExp_def, min_eq_left hlt.le, combinedCoeff_def,
        ite_eq_left_iff.mpr fun h ↦ absurd hlt h] using hlim
    obtain ⟨hu_sub0, hu_ann⟩ :=
      subsol_univ_zero_and_ann hc_p hc.gradPower_nonneg hlam.le ha₁.le hweight hu_sub
    have hgc := gradCoeff_pos hc.abs_coeff_pos hq hmqβ; have hge := one_lt_gradExp hq hmqβ
    rcases hγ0.eq_or_lt with rfl | hγ_pos
    · set lam' := (lam * a₁) / 2; have hlam'_pos : 0 < lam' := half_pos hΛ
      refine eq_zero_of_annular_deadCore_barrier_strictForcing hc_p hc.gradPower_nonneg hβ0 hβ2
        hm0 (by linarith) hlam'_pos (half_lt_self hΛ) hρ hu_nn hu_sub0
        (by simpa only [Real.rpow_zero, mul_one] using hu_ann) fun ρ₁ hρ₁ ↦ ?_
      simpa only [Real.rpow_zero, mul_one] using radial_deadCore_barrier_exists hc_p
        hc.gradPower_nonneg hgc hge hlam'_pos hρ hlim' (fun x _ ρ_R hρ_le hgt ↦
          radial_deadCore_grad_le (γ := 0) (α := α) hc hq hmqβ hlam'_pos hρ hρ_le hgt) ρ₁ hρ₁
    · exact eq_zero_of_annular_deadCore_barrier hc_p hc.gradPower_nonneg hβ0 hβ2 hm0 (by linarith)
        hΛ hγ_pos hρ hu_nn hu_sub0 hu_ann (radial_deadCore_barrier_exists hc_p hc.gradPower_nonneg
          hgc hge hΛ hρ hlim' fun x _ ρ_R hρ_le hgt ↦ radial_deadCore_grad_le (γ := γ) (α := α)
            hc hq hmqβ hΛ hρ hρ_le hgt)
  · exact liouville_potential_subsol hρ hlam hβ0 hβ2 hγ0 hβγ hαγ ha₁ hweight hu_nn
      (hu_sub.mono_forcing fun x _ p ↦
        le_add_of_nonneg_left (nonneg_mul_modelHamiltonian hc_p hc.gradPower_nonneg m (u x) p))
      (by simpa [combinedExp_def, min_eq_right (not_lt.mp hlt), combinedCoeff_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h hlt] using hlim)

/-- **Theorem 11 (Liouville-type result II, `\label{theo: Liouville-type result II}`)**:
nonnegative entire solutions of $\Delta_\infty^\beta u = c H(u, \nabla u) + \lambda \mathcal{W}(x)
(u^+)^\gamma$ with $a_1 (|x - x_0| - \rho)_+^\alpha \le \mathcal{W}(x)$ ($a_1 > 0$) and strict
growth below $\tau(|c|, \lambda a_1, \beta, m, q, \gamma, \alpha)$ vanish identically. -/
theorem liouville_combined {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {kind : HamiltonianKind}
    {β c m q lam γ α ρ a₁ : ℝ} {x₀ : E} {weight u : E → ℝ}
    (hc : IsActiveModelCoeff kind c q) (hm0 : 0 ≤ m) (hq : 0 ≤ q) (hmqβ : m + q + β < 3)
    (hρ : 0 < ρ) (hlam : 0 < lam) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hγ0 : 0 ≤ γ)
    (hβγ : β + γ < 3) (hαγ : -1 - γ < α) (ha₁ : 0 < a₁)
    (hweight : ∀ x : E, a₁ * shiftedHardyHenonWeight x₀ ρ α x ≤ weight x)
    (hu_nn : ∀ x : E, 0 ≤ u x) (hu_sol : IsFracInftySolOn Set.univ β
      (fun x r p ↦ c * modelHamiltonian kind m r p + lam * weight x * (max r 0) ^ γ) u)
    (hlim : Filter.limsup (fun x : E ↦ ((u x / ‖x‖ ^ combinedExp β m q γ α : ℝ) : EReal))
      (Bornology.cobounded E) < (combinedCoeff |c| (lam * a₁) β m q γ α : EReal)) :
    ∀ x : E, u x = 0 :=
  liouville_combined_subsol hc hm0 hq hmqβ hρ hlam hβ0 hβ2 hγ0 hβγ hαγ ha₁ hweight hu_nn
    (isFracInftySolOn_iff.mp hu_sol).1 hlim

end CombinedLiouville

/-! ### Section 5: Formalization Note 4 Disproofs and Non-Vacuity Witnesses -/

section FormalizationNotesAndWitnesses

private lemma osc_weight_le {E : Type*} [NormedAddCommGroup E] (x : E) :
    1 * shiftedHardyHenonWeight 0 1 1 x ≤
      (1 + (Real.sin ‖x‖) ^ 2) * shiftedHardyHenonWeight 0 1 1 x :=
  mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (Real.sin ‖x‖)])
    (shiftedHardyHenonWeight_nonneg 0 1 1 x)

/-- **Formalization Note 4 disproof (Theorem 7)**: upper-bound weight $\mathcal{W}(x) \le C
(|x - x_0| - \rho)_+^\alpha$ does not force $u \equiv 0$, witnessed on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem liouville_potential_fails_of_upper_bound_weight :
    let E := EuclideanSpace ℝ (Fin 2); let weight : E → ℝ := fun _ ↦ 0; let u : E → ℝ := fun _ ↦ 1
    (∀ x : E, 0 ≤ weight x) ∧ (∀ x : E, weight x ≤ 1 * shiftedHardyHenonWeight 0 1 1 x) ∧
      (∀ x : E, 0 ≤ u x) ∧
      IsFracInftySolOn Set.univ 1 (fun x r _ ↦ 1 * weight x * (max r 0) ^ (1 : ℝ)) u ∧
      Filter.limsup (fun x : E ↦ ((u x / ‖x‖ ^ potentialExp 1 1 1 : ℝ) : EReal))
        (Bornology.cobounded E) < (potentialCoeff (1 * 1) 1 1 1 : EReal) ∧ u 0 ≠ 0 :=
  ⟨fun _ ↦ le_rfl, fun x ↦ by simpa using shiftedHardyHenonWeight_nonneg 0 1 1 x,
    fun _ ↦ zero_le_one, isFracInftySolOn_const_zero_rhs 1 1 fun _ ↦ by simp,
    const_limsup_lt 1 (potentialExp 1 1 1) (potentialCoeff (1 * 1) 1 1 1)
      (potentialExp_pos (by norm_num) (by norm_num))
      (potentialCoeff_pos (by norm_num) (by norm_num) (by norm_num)), one_ne_zero⟩

/-- **Formalization Note 4 disproof (Theorem 11)**: upper-bound weight fails likewise for the
combined equation on `EuclideanSpace ℝ (Fin 2)` with `.gradPower` (`c = 1, m = 1, q = 0`). -/
theorem liouville_combined_fails_of_upper_bound_weight :
    let E := EuclideanSpace ℝ (Fin 2); let weight : E → ℝ := fun _ ↦ 0; let u : E → ℝ := fun _ ↦ 1
    (∀ x : E, 0 ≤ weight x) ∧ (∀ x : E, weight x ≤ 1 * shiftedHardyHenonWeight 0 1 1 x) ∧
      (∀ x : E, 0 ≤ u x) ∧ IsFracInftySolOn Set.univ 1 (fun x r p ↦
        1 * modelHamiltonian .gradPower 1 r p + 1 * weight x * (max r 0) ^ (1 : ℝ)) u ∧
      Filter.limsup (fun x : E ↦ ((u x / ‖x‖ ^ combinedExp 1 1 0 1 1 : ℝ) : EReal))
        (Bornology.cobounded E) < (combinedCoeff |1| (1 * 1) 1 1 0 1 1 : EReal) ∧ u 0 ≠ 0 :=
  ⟨fun _ ↦ le_rfl, fun x ↦ by simpa using shiftedHardyHenonWeight_nonneg 0 1 1 x,
    fun _ ↦ zero_le_one,
    isFracInftySolOn_const_zero_rhs 1 1 fun _ ↦ by simp [gradPowerHamiltonian_def],
    const_limsup_lt 1 (combinedExp 1 1 0 1 1) (combinedCoeff |1| (1 * 1) 1 1 0 1 1)
      (combinedExp_pos le_rfl (by norm_num) (by norm_num) (by norm_num))
      (combinedCoeff_pos (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
        (by norm_num)), one_ne_zero⟩

/-- Non-vacuity witness for `liouville_potential` on `EuclideanSpace ℝ (Fin 2)` with oscillatory
weight `(1 + (Real.sin ‖x‖) ^ 2) * shiftedHardyHenonWeight 0 1 1 x`. -/
theorem witness_theorem7_R2 :
    let E := EuclideanSpace ℝ (Fin 2)
    let weight : E → ℝ := fun x ↦ (1 + (Real.sin ‖x‖) ^ 2) * shiftedHardyHenonWeight 0 1 1 x
    let u : E → ℝ := fun _ ↦ 0
    (∀ x : E, 1 * shiftedHardyHenonWeight 0 1 1 x ≤ weight x) ∧ (∀ x : E, 0 ≤ u x) ∧
      IsFracInftySolOn Set.univ 1 (fun x r _ ↦ 1 * weight x * (max r 0) ^ (1 : ℝ)) u ∧
      Filter.limsup (fun x : E ↦ ((u x / ‖x‖ ^ potentialExp 1 1 1 : ℝ) : EReal))
        (Bornology.cobounded E) < (potentialCoeff (1 * 1) 1 1 1 : EReal) ∧
      (∀ x : E, u x = 0) :=
  let hsol := isFracInftySolOn_const_zero_rhs (E := EuclideanSpace ℝ (Fin 2)) 1 0 fun _ ↦ by simp
  let hlim := const_limsup_lt (E := EuclideanSpace ℝ (Fin 2)) 0 (potentialExp 1 1 1)
    (potentialCoeff (1 * 1) 1 1 1) (potentialExp_pos (by norm_num) (by norm_num))
    (potentialCoeff_pos (by norm_num) (by norm_num) (by norm_num))
  ⟨osc_weight_le, fun _ ↦ le_rfl, hsol, hlim, liouville_potential one_pos one_pos zero_le_one
    (by norm_num) zero_le_one (by norm_num) (by norm_num) one_pos osc_weight_le (fun _ ↦ le_rfl)
    hsol hlim⟩

/-- Non-vacuity witness for `liouville_combined` on `EuclideanSpace ℝ (Fin 3)` with
`.posValueGrad (1 / 2)` and oscillatory weight
`(1 + (Real.sin ‖x‖) ^ 2) * shiftedHardyHenonWeight 0 1 1 x`. -/
theorem witness_theorem11_R3 :
    let E := EuclideanSpace ℝ (Fin 3)
    let weight : E → ℝ := fun x ↦ (1 + (Real.sin ‖x‖) ^ 2) * shiftedHardyHenonWeight 0 1 1 x
    let u : E → ℝ := fun _ ↦ 0
    (∀ x : E, 1 * shiftedHardyHenonWeight 0 1 1 x ≤ weight x) ∧ (∀ x : E, 0 ≤ u x) ∧
      IsFracInftySolOn Set.univ 1 (fun x r p ↦ 1 * modelHamiltonian (.posValueGrad (1 / 2))
        (1 / 2) r p + 1 * weight x * (max r 0) ^ (1 : ℝ)) u ∧
      Filter.limsup (fun x : E ↦ ((u x / ‖x‖ ^ combinedExp 1 (1 / 2) (1 / 2) 1 1 : ℝ) : EReal))
        (Bornology.cobounded E) < (combinedCoeff |1| (1 * 1) 1 (1 / 2) (1 / 2) 1 1 : EReal) ∧
      (∀ x : E, u x = 0) :=
  let hsol := isFracInftySolOn_const_zero_rhs (E := EuclideanSpace ℝ (Fin 3)) 1 0 fun _ ↦ by simp
  let hlim := const_limsup_lt (E := EuclideanSpace ℝ (Fin 3)) 0
    (combinedExp 1 (1 / 2) (1 / 2) 1 1) (combinedCoeff |1| (1 * 1) 1 (1 / 2) (1 / 2) 1 1)
    (combinedExp_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (combinedCoeff_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
  ⟨osc_weight_le, fun _ ↦ le_rfl, hsol, hlim, liouville_combined
    (isActiveModelCoeff_posValueGrad (1 / 2) 1 (1 / 2) |>.mpr ⟨rfl, one_pos⟩) (by norm_num)
    (by norm_num) (by norm_num) one_pos one_pos zero_le_one (by norm_num) zero_le_one
    (by norm_num) (by norm_num) one_pos osc_weight_le (fun _ ↦ le_rfl) hsol hlim⟩

end FormalizationNotesAndWitnesses

end Papers.arxiv_2511_16116
