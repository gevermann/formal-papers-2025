module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Chen, Tejas Kotwal, Govind Menon,
   "Entropic Regularization in the Deep Linear Network", arXiv:2512.06137 (v1),
   https://arxiv.org/abs/2512.06137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06137.InfiniteDepthHessian

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Infinite-Depth Chamber Equilibria, Minimizers, and Local Convergence Rates

Sharp infinite-depth equilibrium uniqueness, global minimization of `F_β^∞` on `svChamber d`
for all `2 ≤ d` (without any `(2, 2)` exception), and local chamber relaxation rates
`ρ_1^∞ < ρ_⊥^∞ < 0` (`arXiv:2512.06137v1`, Remark 1.4 applied to Theorem 1.2, Theorem 1.3,
and Sections 6.2–6.4).

## Main declarations

* `Papers.«arxiv-2512.06137».strictAntiOn_rInf_left`,
  `Papers.«arxiv-2512.06137».rInf_sub_rInf_neg`,
  `Papers.«arxiv-2512.06137».IsBalanceInfSolution`,
  `Papers.«arxiv-2512.06137».existsUnique_balanceInf_solution`,
  `Papers.«arxiv-2512.06137».freeEnergyInfChamber`,
  `Papers.«arxiv-2512.06137».chamberFlowInfRHS`,
  `Papers.«arxiv-2512.06137».chamberFlowInfVec`,
  `Papers.«arxiv-2512.06137».equilibrium_and_minimizer_freeEnergyInfChamber`: infinite-depth
  balance equation, chamber gradient flow, and unique isotropic equilibrium/minimizer (`2 ≤ d`).
* `Papers.«arxiv-2512.06137».euclThetaOneEntropyInf`,
  `Papers.«arxiv-2512.06137».euclThetaPerpEntropyInf`,
  `Papers.«arxiv-2512.06137».rhoOneInf`, `Papers.«arxiv-2512.06137».rhoPerpInf`,
  `Papers.«arxiv-2512.06137».hasFDerivAt_chamberFlowInfVec_vecDiag`,
  `Papers.«arxiv-2512.06137».rhoOneInf_lt_rhoPerpInf`: infinite-depth chamber linearization and
  strict rate-limiting hierarchy `ρ_1^∞ < ρ_⊥^∞ < 0`.

## Source correspondence

* Remark 1.4 (`chen_kotwal_menon-v2.tex`, lines 296–309) applied to:
  - Theorem 1.2 (`\label{thm:isotropic}`), Lemmas 6.1–6.3: `strictAntiOn_rInf_left`,
    `rInf_sub_rInf_neg`, `existsUnique_balanceInf_solution`,
    `equilibrium_and_minimizer_freeEnergyInfChamber`.
  - Theorem 1.3 (`\label{thm:local-rates}`), Section 6.4 (Lemmas 6.5–6.6, Remarks 6.7–6.8):
    `euclThetaOneEntropyInf`, `euclThetaPerpEntropyInf`, `rhoOneInf`, `rhoPerpInf`,
    `hasFDerivAt_chamberFlowInfVec_vecDiag`, `rhoOneInf_lt_rhoPerpInf`.

## Formalization notes

None in this module (the Remark 1.4 counterexample to `thm:concavity-gap2` is proved in
`InfiniteDepthGeometry.lean`).
-/

public section
noncomputable section

namespace Papers.arxiv_2512_06137

open Filter Matrix Topology
open scoped BigOperators ContDiff

/-! ### 1. Infinite-Depth Equilibria (`2 ≤ d`) -/

/-- Monotonicity of `rInf (·, b)` on `(0, ∞)` for any `b > 0` (Lemma 6.1 counterpart). -/
theorem strictAntiOn_rInf_left {b : ℝ} (hb : 0 < b) :
    StrictAntiOn (fun a : ℝ ↦ rInf a b) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ fun a ha ↦ ?_
  · exact continuousOn_rInf.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hx ↦ ⟨hx, hb⟩
  · rw [interior_Ioi] at ha
    have ha_pos : 0 < a := Set.mem_Ioi.mp ha
    have hda : HasDerivAt (fun x : ℝ ↦ rInf x b) (qInf a b) a := by
      have hpair : HasDerivAt (fun x : ℝ ↦ (x, b)) (1, 0) a :=
        (hasDerivAt_id a).prodMk (hasDerivAt_const a b)
      have hc := (hasFDerivAt_rInf ha_pos hb).comp_hasDerivAt a hpair
      simpa [Function.comp_def] using hc
    rw [hda.deriv]
    exact qInf_neg ha_pos hb

/-- Strict skewness inequality `rInf a b - rInf b a < 0` for `0 < b < a` (Lemma 6.2
counterpart). -/
theorem rInf_sub_rInf_neg {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    rInf a b - rInf b a < 0 := by
  have ha : 0 < a := hb.trans hba
  have hab : a ≠ b := hba.ne'
  rw [rInf_of_ne hab, rInf_of_ne hab.symm]
  set t := Real.log (a / b)
  have ht_pos : 0 < t := Real.log_pos ((one_lt_div hb).mpr hba)
  have hexp_t : Real.exp t = a / b := Real.exp_log (div_pos ha hb)
  have hexp_neg : Real.exp (-t) = b / a := by rw [Real.exp_neg, hexp_t, inv_div]
  have hsinh_gt : t < Real.sinh t := sinh_gt_self_of_pos ht_pos
  have hdiff_gt : 1 < a / b := (one_lt_div hb).mpr hba
  have hsub_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have ha2b2 : a ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦
    hab ((sq_eq_sq₀ ha.le hb.le).mp h)
  have hlog_sq : Real.log (a ^ 2) - Real.log (b ^ 2) = 2 * t := by
    rw [Real.log_pow, Real.log_pow, show t = Real.log (a / b) from rfl,
      Real.log_div ha.ne' hb.ne']; push_cast; ring
  have hlog_ba : Real.log (b ^ 2) - Real.log (a ^ 2) = -(2 * t) := by linarith
  have hrew : (a / (a ^ 2 - b ^ 2) - a⁻¹ / (Real.log (a ^ 2) - Real.log (b ^ 2))) -
        (b / (b ^ 2 - a ^ 2) - b⁻¹ / (Real.log (b ^ 2) - Real.log (a ^ 2))) =
      (t - Real.sinh t) / (b * t * (a / b - 1)) := by
    rw [hlog_sq, hlog_ba, Real.sinh_eq, hexp_t, hexp_neg,
      show b ^ 2 - a ^ 2 = -(a ^ 2 - b ^ 2) by ring]
    field_simp [ha.ne', hb.ne', ht_pos.ne', ha2b2, hsub_ne]
    ring
  rw [hrew]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hsinh_gt)
    (mul_pos (mul_pos hb ht_pos) (sub_pos.mpr hdiff_gt))

/-- Nonpositivity `rInf a b - rInf b a ≤ 0` for `0 < b ≤ a`. -/
theorem rInf_sub_rInf_nonpos {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    rInf a b - rInf b a ≤ 0 := by
  rcases eq_or_lt_of_le hba with rfl | hlt
  · simp
  · exact (rInf_sub_rInf_neg hb hlt).le

/-- Infinite-depth scalar balance equation `g'(d f(σ)) f'(σ) = β⁻¹ ((d - 1) / (2 σ))`. -/
noncomputable def IsBalanceInfSolution (E : SpectralEnergy) (d : ℕ) (β σ : ℝ) : Prop :=
  deriv E.g ((d : ℝ) * E.f σ) * deriv E.f σ = β⁻¹ * (((d : ℝ) - 1) / (2 * σ))

@[simp]
theorem isBalanceInfSolution_iff (E : SpectralEnergy) (d : ℕ) (β σ : ℝ) :
    IsBalanceInfSolution E d β σ ↔
      deriv E.g ((d : ℝ) * E.f σ) * deriv E.f σ = β⁻¹ * (((d : ℝ) - 1) / (2 * σ)) := by rfl

private lemma monotoneOn_eval_const_mul_f_inf {E : SpectralEnergy} {d : ℕ} (hd : 1 ≤ d)
    (hg_conv : ConvexOn ℝ Set.univ E.g) (hg_diff : Differentiable ℝ E.g)
    (hf_diff : DifferentiableOn ℝ E.f (Set.Ioi 0)) :
    MonotoneOn (fun σ : ℝ ↦ deriv E.g ((d : ℝ) * E.f σ) * deriv E.f σ) (Set.Ioi 0) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdf_conv : ConvexOn ℝ (Set.Ioi 0) (fun σ : ℝ ↦ (d : ℝ) * E.f σ) :=
    E.f_convex.smul (Nat.cast_nonneg d)
  have hcomp_conv : ConvexOn ℝ (Set.Ioi 0) (fun σ : ℝ ↦ E.g ((d : ℝ) * E.f σ)) :=
    ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦
      (E.g_mono (hdf_conv.2 hx hy ha hb hab)).trans
        (hg_conv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)⟩
  have hf_diffAt : ∀ σ ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ E.f σ := fun σ hσ ↦
    (hf_diff σ hσ).differentiableAt (isOpen_Ioi.mem_nhds hσ)
  have hcomp_diff : ∀ σ ∈ Set.Ioi (0 : ℝ),
      DifferentiableAt ℝ (fun τ : ℝ ↦ E.g ((d : ℝ) * E.f τ)) σ := fun σ hσ ↦
    (hg_diff _).comp σ ((hf_diffAt σ hσ).const_mul (d : ℝ))
  have hmono := hcomp_conv.monotoneOn_deriv hcomp_diff
  intro x hx y hy hxy
  have hdx : deriv (fun τ : ℝ ↦ E.g ((d : ℝ) * E.f τ)) x =
      (d : ℝ) * (deriv E.g ((d : ℝ) * E.f x) * deriv E.f x) := by
    have hd1 := ((hg_diff ((d : ℝ) * E.f x)).hasDerivAt.comp x
      ((hf_diffAt x hx).hasDerivAt.const_mul (d : ℝ))).deriv
    change deriv (fun τ : ℝ ↦ E.g ((d : ℝ) * E.f τ)) x = _ at hd1
    rw [hd1]; ring
  have hdy : deriv (fun τ : ℝ ↦ E.g ((d : ℝ) * E.f τ)) y =
      (d : ℝ) * (deriv E.g ((d : ℝ) * E.f y) * deriv E.f y) := by
    have hd1 := ((hg_diff ((d : ℝ) * E.f y)).hasDerivAt.comp y
      ((hf_diffAt y hy).hasDerivAt.const_mul (d : ℝ))).deriv
    change deriv (fun τ : ℝ ↦ E.g ((d : ℝ) * E.f τ)) y = _ at hd1
    rw [hd1]; ring
  have hineq := hmono hx hy hxy
  rw [hdx, hdy] at hineq
  exact (mul_le_mul_iff_right₀ hd_pos).mp hineq

/-- Unique positive solution of `IsBalanceInfSolution E d β` for `2 ≤ d`, `0 < β`, under
convexity and `C¹` regularity of `g` and `f` plus a positive derivative witness. -/
theorem existsUnique_balanceInf_solution {E : SpectralEnergy} {d : ℕ} (hd : 2 ≤ d)
    {β : ℝ} (hβ : 0 < β) (hg_conv : ConvexOn ℝ Set.univ E.g)
    (hg_diff : Differentiable ℝ E.g) (hg_cont : Continuous (deriv E.g))
    (hf_diff : DifferentiableOn ℝ E.f (Set.Ioi 0))
    (hf_cont : ContinuousOn (deriv E.f) (Set.Ioi 0))
    (hpos_witness : ∃ σ₁ : ℝ, 0 < σ₁ ∧ 0 < deriv E.g ((d : ℝ) * E.f σ₁) * deriv E.f σ₁) :
    ∃! σStar : ℝ, 0 < σStar ∧ IsBalanceInfSolution E d β σStar := by
  let c : ℝ := β⁻¹ * (((d : ℝ) - 1) / 2)
  have hc : 0 < c := by
    have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact mul_pos (inv_pos.mpr hβ) (by linarith)
  let L : ℝ → ℝ := fun σ ↦ deriv E.g ((d : ℝ) * E.f σ) * deriv E.f σ
  let R : ℝ → ℝ := fun σ ↦ c / σ
  have hR_eq : ∀ σ : ℝ, R σ = β⁻¹ * (((d : ℝ) - 1) / (2 * σ)) := fun σ ↦ by
    dsimp only [R, c]; ring
  have hL_mono : MonotoneOn L (Set.Ioi 0) :=
    monotoneOn_eval_const_mul_f_inf (by omega) hg_conv hg_diff hf_diff
  have hR_anti : StrictAntiOn R (Set.Ioi 0) := fun x hx y hy hxy ↦
    div_lt_div_of_pos_left hc hx hxy
  have hdiff_smono : StrictMonoOn (fun σ ↦ L σ - R σ) (Set.Ioi 0) := fun x hx y hy hxy ↦ by
    linarith [hL_mono hx hy hxy.le, hR_anti hx hy hxy]
  have hL_cont : ContinuousOn L (Set.Ioi 0) :=
    (hg_cont.comp_continuousOn (continuousOn_const.mul hf_diff.continuousOn)).mul hf_cont
  have hR_cont : ContinuousOn R (Set.Ioi 0) :=
    continuousOn_const.div continuousOn_id fun σ hσ ↦ ne_of_gt hσ
  rcases hpos_witness with ⟨σ₁, hσ₁_pos, hL₁⟩
  have hL₁_pos : 0 < L σ₁ := hL₁
  have hL₁_ne : L σ₁ ≠ 0 := hL₁_pos.ne'
  let a : ℝ := min σ₁ (c / (2 * L σ₁))
  let b : ℝ := max σ₁ (2 * c / L σ₁)
  have ha_pos : 0 < a := lt_min hσ₁_pos (by positivity)
  have ha_le : a ≤ σ₁ := min_le_left _ _
  have hb_ge : σ₁ ≤ b := le_max_left _ _
  have ha_lt_R : L a < R a := by
    have ha_le2 : a ≤ c / (2 * L σ₁) := min_le_right _ _
    have hLa : L a ≤ L σ₁ := hL_mono ha_pos hσ₁_pos ha_le
    have hRa : 2 * L σ₁ ≤ R a := by
      dsimp only [R]; rw [le_div_iff₀ ha_pos]
      have hmul := mul_le_mul_of_nonneg_left ha_le2 (by positivity : 0 ≤ 2 * L σ₁)
      have hsimp : 2 * L σ₁ * (c / (2 * L σ₁)) = c := mul_div_cancel₀ c (by positivity)
      linarith
    linarith
  have hRb_lt : R b < L b := by
    have hb_ge2 : 2 * c / L σ₁ ≤ b := le_max_right _ _
    have hb_pos : 0 < b := hσ₁_pos.trans_le hb_ge
    have hLb : L σ₁ ≤ L b := hL_mono hσ₁_pos hb_pos hb_ge
    have hRb : R b ≤ L σ₁ / 2 := by
      dsimp only [R]; rw [div_le_iff₀ hb_pos]
      have hmul := mul_le_mul_of_nonneg_left hb_ge2 (by positivity : 0 ≤ L σ₁ / 2)
      have hsimp : L σ₁ / 2 * (2 * c / L σ₁) = c := by field_simp [hL₁_ne]
      linarith
    linarith
  obtain ⟨σStar, hσStar_mem, hσStar_zero⟩ := intermediate_value_Icc (ha_le.trans hb_ge)
    ((hL_cont.sub hR_cont).mono fun _ h ↦ lt_of_lt_of_le ha_pos h.1)
    ⟨sub_nonpos.mpr ha_lt_R.le, sub_nonneg.mpr hRb_lt.le⟩
  dsimp only [Pi.sub_apply] at hσStar_zero
  have hσStar_pos : 0 < σStar := lt_of_lt_of_le ha_pos hσStar_mem.1
  have hσStar_sol : IsBalanceInfSolution E d β σStar := by
    rw [isBalanceInfSolution_iff, ← hR_eq]; exact sub_eq_zero.mp hσStar_zero
  refine ⟨σStar, ⟨hσStar_pos, hσStar_sol⟩, fun τ ⟨hτ_pos, hτ_sol⟩ ↦ ?_⟩
  rw [isBalanceInfSolution_iff, ← hR_eq] at hτ_sol
  have hτ_zero : L τ - R τ = 0 := sub_eq_zero.mpr hτ_sol
  rcases lt_trichotomy τ σStar with hlt | rfl | hgt
  · linarith [hdiff_smono hτ_pos hσStar_pos hlt]
  · rfl
  · linarith [hdiff_smono hσStar_pos hτ_pos hgt]

/-- Canonical positive solution `σ_⋆^∞` of `IsBalanceInfSolution E d β` when it exists. -/
noncomputable def balanceInfSigma (E : SpectralEnergy) (d : ℕ) (β : ℝ) : ℝ :=
  Classical.epsilon fun σStar : ℝ ↦ 0 < σStar ∧ IsBalanceInfSolution E d β σStar

theorem balanceInfSigma_def (E : SpectralEnergy) (d : ℕ) (β : ℝ) :
    balanceInfSigma E d β =
      Classical.epsilon fun σStar : ℝ ↦ 0 < σStar ∧ IsBalanceInfSolution E d β σStar := by rfl

theorem balanceInfSigma_spec {E : SpectralEnergy} {d : ℕ} {β : ℝ}
    (h : ∃ σStar : ℝ, 0 < σStar ∧ IsBalanceInfSolution E d β σStar) :
    0 < balanceInfSigma E d β ∧ IsBalanceInfSolution E d β (balanceInfSigma E d β) :=
  Classical.epsilon_spec h

theorem eq_balanceInfSigma_of_existsUnique {E : SpectralEnergy} {d : ℕ} {β : ℝ}
    (hu : ∃! σStar : ℝ, 0 < σStar ∧ IsBalanceInfSolution E d β σStar)
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ_sol : IsBalanceInfSolution E d β σ) :
    σ = balanceInfSigma E d β := by
  obtain ⟨σ₀, hσ₀, huniq⟩ := hu
  exact (huniq σ ⟨hσ_pos, hσ_sol⟩).trans
    (huniq (balanceInfSigma E d β) (balanceInfSigma_spec ⟨σ₀, hσ₀⟩)).symm

/-- Infinite-depth free energy `F_β^∞(σ) = E(σ) - β⁻¹ S_∞(σ)` on singular-value coordinates. -/
noncomputable def freeEnergyInfChamber (E : SpectralEnergy) (d : ℕ) (β : ℝ) (σ : Fin d → ℝ) :
    ℝ :=
  E.evalChamber σ - β⁻¹ * dlnEntropyInfChamber d σ

theorem freeEnergyInfChamber_def (E : SpectralEnergy) (d : ℕ) (β : ℝ) (σ : Fin d → ℝ) :
    freeEnergyInfChamber E d β σ = E.evalChamber σ - β⁻¹ * dlnEntropyInfChamber d σ := by rfl

/-- Fréchet derivative of `freeEnergyInfChamber E d β` on `{σ : Fin d → ℝ | ∀ i, 0 < σ i}`. -/
theorem hasFDerivAt_freeEnergyInfChamber {E : SpectralEnergy} {d : ℕ} (β : ℝ) {σ : Fin d → ℝ}
    (hpos : ∀ i, 0 < σ i) (hg : DifferentiableAt ℝ E.g (∑ k : Fin d, E.f (σ k)))
    (hf : ∀ k : Fin d, DifferentiableAt ℝ E.f (σ k)) :
    HasFDerivAt (freeEnergyInfChamber E d β)
      (∑ i : Fin d,
        (deriv E.g (∑ m : Fin d, E.f (σ m)) * deriv E.f (σ i) -
          β⁻¹ * ∑ k ∈ Finset.univ.erase i, rInf (σ i) (σ k)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) σ := by
  have hF := ((hasFDerivAt_evalChamber hg hf).sub
    ((hasFDerivAt_dlnEntropyInfChamber hpos).const_smul β⁻¹)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ freeEnergyInfChamber_def E d β τ)
  convert hF using 1
  ext v
  simp only [sub_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib, sub_mul, mul_assoc]

/-- Coordinate partial derivative `∂_{σ_i} F_β^∞(σ)`. -/
theorem partial_freeEnergyInfChamber_eq {E : SpectralEnergy} {d : ℕ} (β : ℝ) {σ : Fin d → ℝ}
    (hpos : ∀ i, 0 < σ i) (hg : DifferentiableAt ℝ E.g (∑ k : Fin d, E.f (σ k)))
    (hf : ∀ k : Fin d, DifferentiableAt ℝ E.f (σ k)) (i : Fin d) :
    fderiv ℝ (freeEnergyInfChamber E d β) σ (Pi.single i 1) =
      deriv E.g (∑ m : Fin d, E.f (σ m)) * deriv E.f (σ i) -
        β⁻¹ * ∑ k ∈ Finset.univ.erase i, rInf (σ i) (σ k) := by
  rw [(hasFDerivAt_freeEnergyInfChamber β hpos hg hf).fderiv]
  simp [Pi.single_apply, Finset.sum_ite_eq']

/-- `i`-th coordinate of the infinite-depth chamber gradient flow `-σ_i^2 ∂_{σ_i} F_β^∞(σ)`. -/
noncomputable def chamberFlowInfRHS (E : SpectralEnergy) (d : ℕ) (β : ℝ) (σ : Fin d → ℝ)
    (i : Fin d) : ℝ :=
  -(σ i ^ 2) * fderiv ℝ (freeEnergyInfChamber E d β) σ (Pi.single i 1)

@[simp]
theorem chamberFlowInfRHS_apply (E : SpectralEnergy) (d : ℕ) (β : ℝ) (σ : Fin d → ℝ)
    (i : Fin d) :
    chamberFlowInfRHS E d β σ i =
      -(σ i ^ 2) * fderiv ℝ (freeEnergyInfChamber E d β) σ (Pi.single i 1) := by rfl

/-- Vector-valued infinite-depth chamber gradient flow right-hand side. -/
noncomputable def chamberFlowInfVec (E : SpectralEnergy) (d : ℕ) (β : ℝ) (σ : Fin d → ℝ) :
    Fin d → ℝ :=
  fun i ↦ chamberFlowInfRHS E d β σ i

@[simp]
theorem chamberFlowInfVec_apply (E : SpectralEnergy) (d : ℕ) (β : ℝ) (σ : Fin d → ℝ) (i : Fin d) :
    chamberFlowInfVec E d β σ i = chamberFlowInfRHS E d β σ i := by rfl

theorem chamberFlowInfRHS_eq_zero_iff_partial_eq_zero {E : SpectralEnergy} {d : ℕ} (β : ℝ)
    {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i) (i : Fin d) :
    chamberFlowInfRHS E d β σ i = 0 ↔
      fderiv ℝ (freeEnergyInfChamber E d β) σ (Pi.single i 1) = 0 := by
  rw [chamberFlowInfRHS_apply]
  exact mul_eq_zero_iff_left (neg_ne_zero.mpr (sq_pos_of_pos (hpos i)).ne')

theorem chamberFlowInfRHS_eq_zero_iff_fderiv_eq_zero {E : SpectralEnergy} {d : ℕ} (β : ℝ)
    {σ : Fin d → ℝ} (hσ : σ ∈ svChamber d) :
    (∀ i : Fin d, chamberFlowInfRHS E d β σ i = 0) ↔
      fderiv ℝ (freeEnergyInfChamber E d β) σ = 0 := by
  have hpos := (mem_svChamber_iff.mp hσ).2
  constructor
  · intro hzero
    ext v
    have hv : v = ∑ i : Fin d, v i • Pi.single i (1 : ℝ) := by ext k; simp [Pi.single_apply]
    rw [hv, map_sum, zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, (chamberFlowInfRHS_eq_zero_iff_partial_eq_zero β hpos i).mp (hzero i), smul_zero]
  · intro hf0 i
    exact (chamberFlowInfRHS_eq_zero_iff_partial_eq_zero β hpos i).mpr (by rw [hf0]; simp)

/-- Convexity of `freeEnergyInfChamber E d β` on `svChamber d` for `0 < β` and convex `E.g`. -/
theorem convexOn_freeEnergyInfChamber {E : SpectralEnergy} (d : ℕ) {β : ℝ} (hβ : 0 < β)
    (hg_conv : ConvexOn ℝ Set.univ E.g) :
    ConvexOn ℝ (svChamber d) (freeEnergyInfChamber E d β) := by
  have hE : ConvexOn ℝ (svChamber d) E.evalChamber :=
    (convexOn_evalChamber hg_conv).subset (fun _ h ↦ (mem_svChamber_iff.mp h).2)
      (convex_svChamber d)
  have hS : ConcaveOn ℝ (svChamber d) (fun σ ↦ β⁻¹ * dlnEntropyInfChamber d σ) :=
    (concaveOn_dlnEntropyInfChamber d).smul (inv_pos.mpr hβ).le
  exact (hE.sub hS).congr fun _ _ ↦ (freeEnergyInfChamber_def E d β _).symm

/-- Strict convexity of `freeEnergyInfChamber E d β` on `svChamber d` for ALL `2 ≤ d`, `0 < β`,
and convex `E.g` (without any `(2, 2)` exception). -/
theorem strictConvexOn_freeEnergyInfChamber {E : SpectralEnergy} {d : ℕ} (hd : 2 ≤ d)
    {β : ℝ} (hβ : 0 < β) (hg_conv : ConvexOn ℝ Set.univ E.g) :
    StrictConvexOn ℝ (svChamber d) (freeEnergyInfChamber E d β) := by
  have hE : ConvexOn ℝ (svChamber d) E.evalChamber :=
    (convexOn_evalChamber hg_conv).subset (fun _ h ↦ (mem_svChamber_iff.mp h).2)
      (convex_svChamber d)
  have hS_raw := strictConcaveOn_dlnEntropyInfChamber hd
  have hS : StrictConcaveOn ℝ (svChamber d) (fun σ ↦ β⁻¹ * dlnEntropyInfChamber d σ) := by
    refine ⟨hS_raw.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hmul := mul_lt_mul_of_pos_left (hS_raw.2 hx hy hxy ha hb hab) (inv_pos.mpr hβ)
    simpa [smul_eq_mul, mul_add, mul_left_comm, mul_assoc] using hmul
  exact (hE.sub_strictConcaveOn hS).congr fun _ _ ↦ (freeEnergyInfChamber_def E d β _).symm

private lemma isMinOn_freeEnergyInfChamber_of_fderiv_eq_zero {E : SpectralEnergy} {d : ℕ}
    {β : ℝ} (hβ : 0 < β) (hg_conv : ConvexOn ℝ Set.univ E.g)
    (hg_diff : Differentiable ℝ E.g) (hf_diff : DifferentiableOn ℝ E.f (Set.Ioi 0))
    {σ : Fin d → ℝ} (hσ : σ ∈ svChamber d)
    (hf0 : fderiv ℝ (freeEnergyInfChamber E d β) σ = 0) :
    IsMinOn (freeEnergyInfChamber E d β) (svChamber d) σ := by
  let F := freeEnergyInfChamber E d β
  have hconv : ConvexOn ℝ (svChamber d) F := convexOn_freeEnergyInfChamber d hβ hg_conv
  have hpos : ∀ i, 0 < σ i := (mem_svChamber_iff.mp hσ).2
  have hf_at : DifferentiableAt ℝ F σ :=
    (hasFDerivAt_freeEnergyInfChamber β hpos (hg_diff _) fun k ↦
      (hf_diff _ (hpos k)).differentiableAt (isOpen_Ioi.mem_nhds (hpos k))).differentiableAt
  have hF_fderiv : HasFDerivAt F 0 σ := hf0 ▸ hf_at.hasFDerivAt
  intro τ hτ
  change F σ ≤ F τ
  let γ : ℝ → Fin d → ℝ := fun t ↦ σ + t • (τ - σ)
  have hγ : HasDerivAt γ (τ - σ) 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ σ + t • (τ - σ)) ((0 : Fin d → ℝ) + (1 : ℝ) • (τ - σ)) 0 :=
      (hasDerivAt_const (0 : ℝ) σ).add ((hasDerivAt_id (0 : ℝ)).smul_const (τ - σ))
    exact h0.congr_deriv (by simp)
  have hγ0 : γ 0 = σ := by simp [γ]
  have hcomp : HasDerivAt (fun t : ℝ ↦ F (γ t)) 0 0 := by
    simpa [Function.comp_def] using (hγ0 ▸ hF_fderiv).comp_hasDerivAt 0 hγ
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (F (γ t) - F σ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [γ, smul_eq_mul] using hcomp.tendsto_slope_zero_right
  have hIoo_mem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, zero_lt_one, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (F (γ t) - F σ) ≤ F τ - F σ := by
    refine Filter.eventually_of_mem hIoo_mem fun t ht ↦ ?_
    have hγ_eq : γ t = (1 - t) • σ + t • τ := by ext i; simp [γ]; ring
    have hle := hconv.2 hσ hτ (by linarith [ht.2] : 0 ≤ 1 - t) ht.1.le (by ring)
    rw [← hγ_eq, smul_eq_mul, smul_eq_mul] at hle
    have hsub : F (γ t) - F σ ≤ t * (F τ - F σ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (inv_pos.mpr ht.1).le
    rwa [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul] at hmul
  linarith [le_of_tendsto htend hle_ev]

/-- **Theorem 1.2 infinite-depth counterpart** (`\label{thm:isotropic}`, Remark 1.4): for all
`2 ≤ d`, `0 < β`, convex `C¹` `g`, `C¹` `f`, and positive witness
`∃ σ₁ > 0, 0 < g'(d f(σ₁)) f'(σ₁)`, `freeEnergyInfChamber E d β` has a unique equilibrium and
unique global minimizer on `svChamber d`, namely `vecDiag d (balanceInfSigma E d β)` (without any
`(2, 2)` degeneracy). -/
theorem equilibrium_and_minimizer_freeEnergyInfChamber {E : SpectralEnergy} {d : ℕ} (hd : 2 ≤ d)
    {β : ℝ} (hβ : 0 < β) (hg_conv : ConvexOn ℝ Set.univ E.g) (hg_diff : Differentiable ℝ E.g)
    (hg_cont : Continuous (deriv E.g)) (hf_diff : DifferentiableOn ℝ E.f (Set.Ioi 0))
    (hf_cont : ContinuousOn (deriv E.f) (Set.Ioi 0))
    (hpos_witness : ∃ σ₁ : ℝ, 0 < σ₁ ∧ 0 < deriv E.g ((d : ℝ) * E.f σ₁) * deriv E.f σ₁) :
    let σStar := balanceInfSigma E d β
    vecDiag d σStar ∈ svChamber d ∧
      (∀ σ ∈ svChamber d, (∀ i : Fin d, chamberFlowInfRHS E d β σ i = 0) ↔
        σ = vecDiag d σStar) ∧
      IsMinOn (freeEnergyInfChamber E d β) (svChamber d) (vecDiag d σStar) ∧
      {σ ∈ svChamber d | IsMinOn (freeEnergyInfChamber E d β) (svChamber d) σ} =
        {vecDiag d σStar} := by
  dsimp only
  set σStar := balanceInfSigma E d β
  have hu := existsUnique_balanceInf_solution hd hβ hg_conv hg_diff hg_cont hf_diff hf_cont
    hpos_witness
  obtain ⟨hσStar_pos, hσStar_sol⟩ := balanceInfSigma_spec hu.exists
  have hvec_mem : vecDiag d σStar ∈ svChamber d := vecDiag_mem_svChamber hσStar_pos
  have hf_diffAt : ∀ σ ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ E.f σ := fun σ hσ ↦
    (hf_diff σ hσ).differentiableAt (isOpen_Ioi.mem_nhds hσ)
  have hfoc_vec : ∀ i : Fin d, chamberFlowInfRHS E d β (vecDiag d σStar) i = 0 := fun i ↦ by
    have hvec_pos : ∀ j : Fin d, 0 < vecDiag d σStar j := fun _ ↦ by simpa using hσStar_pos
    rw [chamberFlowInfRHS_eq_zero_iff_partial_eq_zero β hvec_pos i,
      partial_freeEnergyInfChamber_eq β hvec_pos (hg_diff _) (fun j ↦ hf_diffAt _ (hvec_pos j))]
    simp only [vecDiag_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ i), Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_one, rInf_self]
    rw [(isBalanceInfSolution_iff E d β σStar).mp hσStar_sol]
    field_simp [hβ.ne', hσStar_pos.ne']; ring
  have hchar : ∀ σ ∈ svChamber d,
      (∀ i : Fin d, chamberFlowInfRHS E d β σ i = 0) ↔ σ = vecDiag d σStar := by
    intro σ hσ
    constructor
    · intro hzero
      have hpos : ∀ i, 0 < σ i := (mem_svChamber_iff.mp hσ).2
      have hfoc : ∀ i : Fin d,
          deriv E.g (∑ m : Fin d, E.f (σ m)) * deriv E.f (σ i) =
            β⁻¹ * ∑ k ∈ Finset.univ.erase i, rInf (σ i) (σ k) := fun i ↦ by
        have hp := (chamberFlowInfRHS_eq_zero_iff_partial_eq_zero β hpos i).mp (hzero i)
        rw [partial_freeEnergyInfChamber_eq β hpos (hg_diff _)
          (fun k ↦ hf_diffAt _ (hpos k))] at hp
        exact sub_eq_zero.mp hp
      have hlt_contra : ∀ i j : Fin d, σ j < σ i → False := fun i j hji ↦ by
        have hij : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hji
        have hsum_i : ∑ k ∈ Finset.univ.erase i, rInf (σ i) (σ k) =
            rInf (σ i) (σ j) + ∑ k ∈ (Finset.univ.erase i).erase j, rInf (σ i) (σ k) :=
          (Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)).symm
        have hsum_j : ∑ k ∈ Finset.univ.erase j, rInf (σ j) (σ k) =
            rInf (σ j) (σ i) + ∑ k ∈ (Finset.univ.erase i).erase j, rInf (σ j) (σ k) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩),
            Finset.erase_right_comm]
        have hdiff_eq :
            deriv E.g (∑ m : Fin d, E.f (σ m)) * (deriv E.f (σ i) - deriv E.f (σ j)) =
              β⁻¹ * ((rInf (σ i) (σ j) - rInf (σ j) (σ i)) +
                ∑ k ∈ (Finset.univ.erase i).erase j, (rInf (σ i) (σ k) - rInf (σ j) (σ k))) := by
          have hi := hfoc i; have hj := hfoc j
          rw [hsum_i] at hi; rw [hsum_j] at hj
          rw [mul_sub, hi, hj, ← mul_sub, ← sub_add_sub_comm, ← Finset.sum_sub_distrib]
        have hLHS_nonneg :
            0 ≤ deriv E.g (∑ m : Fin d, E.f (σ m)) * (deriv E.f (σ i) - deriv E.f (σ j)) :=
          mul_nonneg E.g_mono.deriv_nonneg
            (sub_nonneg.mpr ((E.f_convex.monotoneOn_deriv hf_diffAt) (hpos j) (hpos i) hji.le))
        have hskew_neg := rInf_sub_rInf_neg (hpos j) hji
        have hsum_nonpos :
            ∑ k ∈ (Finset.univ.erase i).erase j, (rInf (σ i) (σ k) - rInf (σ j) (σ k)) ≤ 0 :=
          Finset.sum_nonpos fun k _ ↦
            (sub_neg.mpr (strictAntiOn_rInf_left (hpos k) (hpos j) (hpos i) hji)).le
        have hRHS_neg :=
          mul_neg_of_pos_of_neg (inv_pos.mpr hβ) (add_neg_of_neg_of_nonpos hskew_neg hsum_nonpos)
        linarith
      have hconst : ∀ i j : Fin d, σ i = σ j := fun i j ↦ by
        rcases lt_trichotomy (σ i) (σ j) with h | h | h
        · exact False.elim (hlt_contra j i h)
        · exact h
        · exact False.elim (hlt_contra i j h)
      let i₀ : Fin d := ⟨0, by omega⟩
      let s : ℝ := σ i₀
      have hs_eq : σ = vecDiag d s := by ext k; rw [vecDiag_apply]; exact hconst k i₀
      have hs_sol : IsBalanceInfSolution E d β s := by
        have h0 := hfoc i₀
        rw [hs_eq] at h0
        simp only [vecDiag_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, rInf_self] at h0
        rw [isBalanceInfSolution_iff, h0]
        field_simp [hβ.ne', (hpos i₀).ne']
      rw [hs_eq, eq_balanceInfSigma_of_existsUnique hu (by simpa [s] using hpos i₀) hs_sol]
    · rintro rfl; exact hfoc_vec
  have hmin : IsMinOn (freeEnergyInfChamber E d β) (svChamber d) (vecDiag d σStar) :=
    isMinOn_freeEnergyInfChamber_of_fderiv_eq_zero hβ hg_conv hg_diff hf_diff hvec_mem
      ((chamberFlowInfRHS_eq_zero_iff_fderiv_eq_zero β hvec_mem).mp hfoc_vec)
  have hF_sconv := strictConvexOn_freeEnergyInfChamber hd hβ hg_conv
  refine ⟨hvec_mem, hchar, hmin, ?_⟩
  ext σ
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun ⟨hσ_mem, hσ_min⟩ ↦ hF_sconv.eq_of_isMinOn hσ_min hmin hσ_mem hvec_mem,
    fun h ↦ h ▸ ⟨hvec_mem, hmin⟩⟩

/-- Infinite-depth Schatten-`p` equilibrium scale `((d - 1) / (2 β))^{1/p}`. -/
noncomputable def schattenEquilibriumInfScale (d : ℕ) (p β : ℝ) : ℝ :=
  (((d : ℝ) - 1) / (2 * β)) ^ ((1 : ℝ) / p)

theorem schattenEquilibriumInfScale_def (d : ℕ) (p β : ℝ) :
    schattenEquilibriumInfScale d p β = (((d : ℝ) - 1) / (2 * β)) ^ ((1 : ℝ) / p) := by rfl

theorem schattenEquilibriumInfScale_pos {d : ℕ} (hd : 2 ≤ d) (p : ℝ) {β : ℝ} (hβ : 0 < β) :
    0 < schattenEquilibriumInfScale d p β := by
  have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact Real.rpow_pos_of_pos (div_pos (by linarith) (by positivity)) _

theorem schattenEquilibriumInfScale_isBalanceInfSolution {d : ℕ} (hd : 2 ≤ d)
    {p : ℝ} (hp : 1 ≤ p) {β : ℝ} (hβ : 0 < β) :
    IsBalanceInfSolution (schattenEnergy p hp) d β (schattenEquilibriumInfScale d p β) := by
  set σStar := schattenEquilibriumInfScale d p β
  have hσ_pos := schattenEquilibriumInfScale_pos hd p hβ
  have hp0 : p ≠ 0 := by linarith
  have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set C : ℝ := ((d : ℝ) - 1) / (2 * β)
  have hC_pos : 0 < C := div_pos (by linarith) (by positivity)
  have hderiv_g : deriv (schattenEnergy p hp).g ((d : ℝ) * (schattenEnergy p hp).f σStar) = 1 := by
    rw [schattenEnergy_g, deriv_id]
  have hderiv_f : deriv (schattenEnergy p hp).f σStar = σStar ^ (p - 1) := by
    have hd0 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hσ_pos.ne')).const_mul (1 / p)
    have hd1 : HasDerivAt (schattenEnergy p hp).f (σStar ^ (p - 1)) σStar := by
      refine (hd0.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ schattenEnergy_f p hp y)).congr_deriv ?_
      dsimp only [σStar]; field_simp [hp0]
    exact hd1.deriv
  have hmul : σStar ^ (p - 1) * σStar = C := by
    calc σStar ^ (p - 1) * σStar
        = σStar ^ p := by rw [← Real.rpow_add_one hσ_pos.ne', sub_add_cancel]
      _ = (C ^ (1 / p)) ^ p := rfl
      _ = C := by rw [← Real.rpow_mul hC_pos.le, one_div_mul_cancel hp0, Real.rpow_one]
  rw [isBalanceInfSolution_iff, hderiv_g, hderiv_f, one_mul, (eq_div_iff hσ_pos.ne').mpr hmul]
  dsimp only [C, σStar]; field_simp [hσ_pos.ne', hβ.ne']

theorem balanceInfSigma_schattenEnergy {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p)
    {β : ℝ} (hβ : 0 < β) :
    balanceInfSigma (schattenEnergy p hp) d β = schattenEquilibriumInfScale d p β := by
  have hp0 : p ≠ 0 := by linarith
  have hf_hasDeriv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (schattenEnergy p hp).f (x ^ (p - 1)) x := fun x hx ↦ by
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    have hd0 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx_pos.ne')).const_mul (1 / p)
    refine (hd0.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ schattenEnergy_f p hp y)).congr_deriv ?_
    field_simp [hp0]
  have hf_cont : ContinuousOn (deriv (schattenEnergy p hp).f) (Set.Ioi 0) :=
    (ContinuousOn.rpow continuousOn_id continuousOn_const
      fun x hx ↦ Or.inl (Set.mem_Ioi.mp hx).ne').congr fun x hx ↦ (hf_hasDeriv x hx).deriv
  have hpos_witness : ∃ σ₁ : ℝ, 0 < σ₁ ∧
      0 < deriv (schattenEnergy p hp).g ((d : ℝ) * (schattenEnergy p hp).f σ₁) *
        deriv (schattenEnergy p hp).f σ₁ :=
    ⟨1, zero_lt_one, by
      rw [schattenEnergy_g, deriv_id, one_mul, (hf_hasDeriv 1 zero_lt_one).deriv, Real.one_rpow]
      exact zero_lt_one⟩
  have hu := existsUnique_balanceInf_solution hd hβ
    (by rw [schattenEnergy_g]; exact convexOn_id convex_univ)
    (by rw [schattenEnergy_g]; exact differentiable_id)
    (by have : deriv (schattenEnergy p hp).g = fun _ ↦ 1 := by ext; rw [schattenEnergy_g, deriv_id]
        rw [this]; exact continuous_const)
    (fun x hx ↦ (hf_hasDeriv x hx).differentiableAt.differentiableWithinAt) hf_cont hpos_witness
  exact (eq_balanceInfSigma_of_existsUnique hu (schattenEquilibriumInfScale_pos hd p hβ)
    (schattenEquilibriumInfScale_isBalanceInfSolution hd hp hβ)).symm

/-! ### 2. Infinite-Depth Local Convergence Rates (`2 ≤ d`) -/

private lemma mulVec_ones_of_const_entries_inf {d : ℕ} (hd : 1 ≤ d)
    {M : Matrix (Fin d) (Fin d) ℝ} {a b : ℝ}
    (hdiag : ∀ i : Fin d, M i i = a) (hoff : ∀ i j : Fin d, i ≠ j → M i j = b) :
    M *ᵥ vecDiag d 1 = (a + ((d : ℝ) - 1) * b) • vecDiag d 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, vecDiag_apply, mul_one, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i]
  have hsum : ∑ j ∈ Finset.univ.erase i, M i j = ((d : ℝ) - 1) * b := by
    rw [Finset.sum_congr rfl fun j hj ↦ hoff i j (Finset.mem_erase.mp hj).1.symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]
  rw [hsum]

private lemma mulVec_of_sum_eq_zero_of_const_entries_inf {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} {a b : ℝ}
    (hdiag : ∀ i : Fin d, M i i = a) (hoff : ∀ i j : Fin d, i ≠ j → M i j = b)
    {w : Fin d → ℝ} (hw : ∑ i : Fin d, w i = 0) :
    M *ᵥ w = (a - b) • w := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i]
  have hw_erase : ∑ j ∈ Finset.univ.erase i, w j = -w i := by
    have hsplit := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i); linarith
  have hsum : ∑ j ∈ Finset.univ.erase i, M i j * w j = -b * w i := by
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hoff i j (Finset.mem_erase.mp hj).1.symm],
      ← Finset.mul_sum, hw_erase]; ring
  rw [hsum]; ring

/-- Infinite-depth Euclidean Hessian eigenvalue `θ_1(S_∞) = -(d - 1) / (2 s^2)` along `span {1}`.
-/
def euclThetaOneEntropyInf (d : ℕ) (s : ℝ) : ℝ :=
  -((d : ℝ) - 1) / (2 * s ^ 2)

theorem euclThetaOneEntropyInf_def (d : ℕ) (s : ℝ) :
    euclThetaOneEntropyInf d s = -((d : ℝ) - 1) / (2 * s ^ 2) := by rfl

/-- Infinite-depth Euclidean Hessian eigenvalue `θ_⊥(S_∞) = -(2 d - 3) / (6 s^2)` on
`{w | ∑ i, w i = 0}`. -/
def euclThetaPerpEntropyInf (d : ℕ) (s : ℝ) : ℝ :=
  -(2 * (d : ℝ) - 3) / (6 * s ^ 2)

theorem euclThetaPerpEntropyInf_def (d : ℕ) (s : ℝ) :
    euclThetaPerpEntropyInf d s = -(2 * (d : ℝ) - 3) / (6 * s ^ 2) := by rfl

theorem entropyInfEuclideanHessian_vecDiag_entries {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s)
    (i j : Fin d) :
    entropyInfEuclideanHessian d (vecDiag d s) i j =
      if i = j then ((d : ℝ) - 1) * -(1 / (3 * s ^ 2)) else -(1 / (6 * s ^ 2)) := by
  split_ifs with hij
  · subst hij; exact entropyInfEuclideanHessian_vecDiag_diag hd hs i
  · exact entropyInfEuclideanHessian_vecDiag_offDiag hs hij

theorem entropyInfEuclideanHessian_vecDiag_mulVec_ones {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) :
    entropyInfEuclideanHessian d (vecDiag d s) *ᵥ vecDiag d 1 =
      euclThetaOneEntropyInf d s • vecDiag d 1 := by
  have h := mulVec_ones_of_const_entries_inf hd
    (fun i ↦ entropyInfEuclideanHessian_vecDiag_diag hd hs i)
    (fun i j hij ↦ entropyInfEuclideanHessian_vecDiag_offDiag hs hij)
  rwa [show ((d : ℝ) - 1) * -(1 / (3 * s ^ 2)) + ((d : ℝ) - 1) * -(1 / (6 * s ^ 2)) =
      euclThetaOneEntropyInf d s by rw [euclThetaOneEntropyInf_def]; ring] at h

theorem entropyInfEuclideanHessian_vecDiag_mulVec_of_sum_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {s : ℝ} (hs : 0 < s) {w : Fin d → ℝ} (hw : ∑ i : Fin d, w i = 0) :
    entropyInfEuclideanHessian d (vecDiag d s) *ᵥ w =
      euclThetaPerpEntropyInf d s • w := by
  have h := mulVec_of_sum_eq_zero_of_const_entries_inf
    (fun i ↦ entropyInfEuclideanHessian_vecDiag_diag hd hs i)
    (fun i j hij ↦ entropyInfEuclideanHessian_vecDiag_offDiag hs hij) hw
  rwa [show ((d : ℝ) - 1) * -(1 / (3 * s ^ 2)) - -(1 / (6 * s ^ 2)) =
      euclThetaPerpEntropyInf d s by rw [euclThetaPerpEntropyInf_def]; ring] at h

/-- Radial rate `ρ_1^∞ = -s^2 (θ_1(E) - β⁻¹ θ_1(S_∞))` of the infinite-depth chamber flow. -/
noncomputable def rhoOneInf (E : SpectralEnergy) (d : ℕ) (β s : ℝ) : ℝ :=
  -s ^ 2 * (thetaOneEnergy E d s - β⁻¹ * euclThetaOneEntropyInf d s)

theorem rhoOneInf_def (E : SpectralEnergy) (d : ℕ) (β s : ℝ) :
    rhoOneInf E d β s = -s ^ 2 * (thetaOneEnergy E d s - β⁻¹ * euclThetaOneEntropyInf d s) := by rfl

/-- Anisotropy-damping rate `ρ_⊥^∞ = -s^2 (θ_⊥(E) - β⁻¹ θ_⊥(S_∞))` of the infinite-depth chamber
flow. -/
noncomputable def rhoPerpInf (E : SpectralEnergy) (d : ℕ) (β s : ℝ) : ℝ :=
  -s ^ 2 * (thetaPerpEnergy E d s - β⁻¹ * euclThetaPerpEntropyInf d s)

theorem rhoPerpInf_def (E : SpectralEnergy) (d : ℕ) (β s : ℝ) :
    rhoPerpInf E d β s = -s ^ 2 * (thetaPerpEnergy E d s - β⁻¹ * euclThetaPerpEntropyInf d s) := by
  rfl

/-- **Theorem 1.3 infinite-depth counterpart** (`\label{thm:local-rates}`, Remark 1.4):
linearization of `chamberFlowInfVec E d β` at any positive equilibrium `vecDiag d s` (`1 ≤ d`,
`0 < β`, `C²` `E`). -/
theorem hasFDerivAt_chamberFlowInfVec_vecDiag {E : SpectralEnergy} {d : ℕ} (hd : 1 ≤ d)
    {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (hsol : IsBalanceInfSolution E d β s)
    (hg_c2 : ContDiff ℝ 2 E.g) (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0)) :
    HasFDerivAt (chamberFlowInfVec E d β)
      ((-(s ^ 2) •
        (spectralEnergyHessian E d (vecDiag d s) -
          β⁻¹ • entropyInfEuclideanHessian d (vecDiag d s))).mulVecLin.toContinuousLinearMap)
      (vecDiag d s) := by
  let U : Set (Fin d → ℝ) := {τ | ∀ i, 0 < τ i}
  have hU_open : IsOpen U := by
    rw [show U = ⋂ i : Fin d, {τ : Fin d → ℝ | 0 < τ i} by ext; simp [U]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  have hpos_vec : ∀ i : Fin d, 0 < vecDiag d s i := fun _ ↦ by simpa using hs
  have hg_diff : Differentiable ℝ E.g := hg_c2.differentiable (by norm_num)
  have hf_diffAt : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ E.f x := fun x hx ↦
    (hf_c2.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by norm_num)
  have hfderiv_F_eq : ∀ τ ∈ U, fderiv ℝ (freeEnergyInfChamber E d β) τ =
      fderiv ℝ E.evalChamber τ - β⁻¹ • fderiv ℝ (dlnEntropyInfChamber d) τ := fun τ hτ ↦ by
    have hE := hasFDerivAt_evalChamber (hg_diff _) fun k ↦ hf_diffAt _ (hτ k)
    have hS := (hasFDerivAt_dlnEntropyInfChamber hτ).const_smul β⁻¹
    have hF := (hE.sub hS).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ freeEnergyInfChamber_def E d β y)
    rw [hF.fderiv, hE.fderiv, ← hS.fderiv]
    congr 1
    exact fderiv_const_smul (hasFDerivAt_dlnEntropyInfChamber hτ).differentiableAt β⁻¹
  let H_F : Matrix (Fin d) (Fin d) ℝ :=
    spectralEnergyHessian E d (vecDiag d s) - β⁻¹ • entropyInfEuclideanHessian d (vecDiag d s)
  let J : Matrix (Fin d) (Fin d) ℝ := -(s ^ 2) • H_F
  have hE2 := hasFDerivAt_fderiv_evalChamber hg_c2 hf_c2 hpos_vec
  have hS2 := hasFDerivAt_fderiv_dlnEntropyInfChamber hpos_vec
  have hF2 : HasFDerivAt (fderiv ℝ (freeEnergyInfChamber E d β))
      (fderiv ℝ (fderiv ℝ E.evalChamber) (vecDiag d s) -
        β⁻¹ • fderiv ℝ (fderiv ℝ (dlnEntropyInfChamber d)) (vecDiag d s)) (vecDiag d s) := by
    have hsub := hE2.sub (hS2.const_smul β⁻¹)
    rw [← hE2.fderiv, ← hS2.fderiv] at hsub
    exact hsub.congr_of_eventuallyEq (Filter.eventually_of_mem (hU_open.mem_nhds hpos_vec)
      hfderiv_F_eq)
  have hHerm_E := isHermitian_spectralEnergyHessian hg_c2 hf_c2 hpos_vec
  have hHerm_S := isHermitian_entropyInfEuclideanHessian hpos_vec
  have hcoord : ∀ i : Fin d, HasFDerivAt (fun τ : Fin d → ℝ ↦ chamberFlowInfRHS E d β τ i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
        J.mulVecLin.toContinuousLinearMap) (vecDiag d s) := by
    intro i
    have hα_diff : DifferentiableAt ℝ (fun τ : Fin d → ℝ ↦ -(τ i ^ 2)) (vecDiag d s) :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).differentiableAt.pow
        2).neg)
    have hg_zero : fderiv ℝ (freeEnergyInfChamber E d β) (vecDiag d s) (Pi.single i 1) = 0 := by
      rw [partial_freeEnergyInfChamber_eq β hpos_vec (hg_diff _)
        (fun k ↦ hf_diffAt _ (hpos_vec k)) i]
      simp only [vecDiag_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i), Nat.cast_sub hd,
        Nat.cast_one, rInf_self]
      rw [(isBalanceInfSolution_iff E d β s).mp hsol]
      field_simp [hβ.ne', hs.ne']; ring
    have hg_fderiv : HasFDerivAt
        (fun τ : Fin d → ℝ ↦ fderiv ℝ (freeEnergyInfChamber E d β) τ (Pi.single i 1))
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
          H_F.mulVecLin.toContinuousLinearMap) (vecDiag d s) := by
      have hev := (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).hasFDerivAt.comp
        (vecDiag d s) hF2
      refine hev.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        H_F, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rw [fderiv_fderiv_evalChamber_apply, fderiv_fderiv_dlnEntropyInfChamber_apply]
      have hE_sum : (∑ a : Fin d, ∑ b : Fin d,
          spectralEnergyHessian E d (vecDiag d s) a b * v a *
            (Pi.single i (1 : ℝ) : Fin d → ℝ) b) =
          ∑ a : Fin d, spectralEnergyHessian E d (vecDiag d s) i a * v a := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same, mul_one]
          have hsym := congrFun (congrFun hHerm_E.eq a) i
          simp only [Matrix.conjTranspose_apply, star_trivial] at hsym
          rw [hsym]
        · intro b _ hbi; simp [Pi.single_eq_of_ne hbi]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      have hS_sum : (∑ a : Fin d, ∑ b : Fin d,
          entropyInfEuclideanHessian d (vecDiag d s) a b * v a *
            (Pi.single i (1 : ℝ) : Fin d → ℝ) b) =
          ∑ a : Fin d, entropyInfEuclideanHessian d (vecDiag d s) i a * v a := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same, mul_one]
          have hsym := congrFun (congrFun hHerm_S.eq a) i
          simp only [Matrix.conjTranspose_apply, star_trivial] at hsym
          rw [hsym]
        · intro b _ hbi; simp [Pi.single_eq_of_ne hbi]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      rw [hE_sum, hS_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    refine ((hα_diff.hasFDerivAt.mul hg_fderiv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ chamberFlowInfRHS_apply E d β τ i)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, vecDiag_apply, hg_zero,
      zero_smul, add_zero, smul_eq_mul, J, Matrix.smul_mulVec, Pi.smul_apply]
  exact ((hasFDerivAt_pi.mpr hcoord).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ funext (chamberFlowInfVec_apply E d β τ))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by
      ext i
      simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply, J, H_F])

theorem linearizedChamberFlowInf_mulVec_ones {E : SpectralEnergy} {d : ℕ} (hd : 1 ≤ d)
    (β s : ℝ) (hs : 0 < s) (hg_c2 : ContDiff ℝ 2 E.g)
    (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0)) :
    (-(s ^ 2) •
      (spectralEnergyHessian E d (vecDiag d s) -
        β⁻¹ • entropyInfEuclideanHessian d (vecDiag d s))) *ᵥ vecDiag d 1 =
      rhoOneInf E d β s • vecDiag d 1 := by
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    spectralEnergyHessian_vecDiag_mulVec_ones hd hg_c2 hf_c2 hs,
    entropyInfEuclideanHessian_vecDiag_mulVec_ones hd hs, smul_smul, ← sub_smul, smul_smul,
    ← rhoOneInf_def]

theorem linearizedChamberFlowInf_mulVec_of_sum_eq_zero {E : SpectralEnergy} {d : ℕ} (hd : 1 ≤ d)
    (β s : ℝ) (hs : 0 < s) (hg_c2 : ContDiff ℝ 2 E.g)
    (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0)) {w : Fin d → ℝ} (hw : ∑ i : Fin d, w i = 0) :
    (-(s ^ 2) •
      (spectralEnergyHessian E d (vecDiag d s) -
        β⁻¹ • entropyInfEuclideanHessian d (vecDiag d s))) *ᵥ w =
      rhoPerpInf E d β s • w := by
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    spectralEnergyHessian_vecDiag_mulVec_of_sum_eq_zero hg_c2 hf_c2 hs hw,
    entropyInfEuclideanHessian_vecDiag_mulVec_of_sum_eq_zero hd hs hw, smul_smul, ← sub_smul,
    smul_smul, ← rhoPerpInf_def]

theorem rhoOneInf_eq_explicit (E : SpectralEnergy) (d : ℕ) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) :
    rhoOneInf E d β s = -s ^ 2 * thetaOneEnergy E d s - (((d : ℝ) - 1) / (2 * β)) := by
  rw [rhoOneInf_def, euclThetaOneEntropyInf_def]
  field_simp [hβ.ne', hs.ne']
  ring

theorem rhoPerpInf_eq_explicit (E : SpectralEnergy) (d : ℕ) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) :
    rhoPerpInf E d β s =
      -s ^ 2 * thetaPerpEnergy E d s - ((2 * (d : ℝ) - 3) / (6 * β)) := by
  rw [rhoPerpInf_def, euclThetaPerpEntropyInf_def]
  field_simp [hβ.ne', hs.ne']
  ring

theorem euclThetaOneEntropyInf_lt_euclThetaPerpEntropyInf {d : ℕ} (hd : 2 ≤ d)
    {s : ℝ} (hs : 0 < s) :
    euclThetaOneEntropyInf d s < euclThetaPerpEntropyInf d s := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff : euclThetaPerpEntropyInf d s - euclThetaOneEntropyInf d s =
      (d : ℝ) / (6 * s ^ 2) := by
    rw [euclThetaPerpEntropyInf_def, euclThetaOneEntropyInf_def]
    field_simp [hs.ne']; ring
  have h1 : 0 < (d : ℝ) / (6 * s ^ 2) := by positivity
  rw [← hdiff] at h1
  linarith

private lemma euclThetaPerpEntropyInf_neg {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) :
    euclThetaPerpEntropyInf d s < 0 := by
  rw [euclThetaPerpEntropyInf_def]
  have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

theorem rhoOneInf_lt_rhoPerpInf {E : SpectralEnergy} {d : ℕ} (hd : 2 ≤ d)
    {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    (hg2 : 0 ≤ iteratedDeriv 2 E.g ((d : ℝ) * E.f s))
    (hperp : 0 ≤ thetaPerpEnergy E d s) :
    rhoOneInf E d β s < rhoPerpInf E d β s ∧ rhoPerpInf E d β s < 0 := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have hE_le := thetaPerpEnergy_le_thetaOneEnergy hg2
  have hS_lt := euclThetaOneEntropyInf_lt_euclThetaPerpEntropyInf hd hs
  have hgap : thetaPerpEnergy E d s - β⁻¹ * euclThetaPerpEntropyInf d s <
      thetaOneEnergy E d s - β⁻¹ * euclThetaOneEntropyInf d s := by
    have h1 := mul_lt_mul_of_pos_left hS_lt (inv_pos.mpr hβ)
    linarith
  have hlt : rhoOneInf E d β s < rhoPerpInf E d β s := by
    rw [rhoOneInf_def, rhoPerpInf_def]
    nlinarith
  have hperp_pos : 0 < thetaPerpEnergy E d s - β⁻¹ * euclThetaPerpEntropyInf d s := by
    have h2 := mul_neg_of_pos_of_neg (inv_pos.mpr hβ) (euclThetaPerpEntropyInf_neg hd hs)
    linarith
  have hneg : rhoPerpInf E d β s < 0 := by
    rw [rhoPerpInf_def]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs2) hperp_pos
  exact ⟨hlt, hneg⟩

private lemma iteratedDeriv_two_nonneg_of_convexOn_inf {φ : ℝ → ℝ} {S : Set ℝ}
    (hconv : ConvexOn ℝ S φ) (hS : IsOpen S) {x : ℝ} (hx : x ∈ S)
    (hφ : ContDiffAt ℝ 2 φ x) (hdiff : ∀ y ∈ S, DifferentiableAt ℝ φ y) :
    0 ≤ iteratedDeriv 2 φ x := by
  have hmono : MonotoneOn (deriv φ) S := hconv.monotoneOn_deriv hdiff
  have hf1 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hderiv_diff : DifferentiableAt ℝ (deriv φ) x :=
    (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp x
      hf1.hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).differentiableAt
  have hd : HasDerivAt (deriv φ) (iteratedDeriv 2 φ x) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hasDerivAt_deriv_iff.mpr hderiv_diff
  have htend := hd.tendsto_slope_zero_right
  have hnhds : {t : ℝ | x + t ∈ S} ∈ 𝓝 (0 : ℝ) :=
    (continuousAt_const.add continuousAt_id).preimage_mem_nhds (by simpa using hS.mem_nhds hx)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t⁻¹ • (deriv φ (x + t) - deriv φ x) := by
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with t hxt ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    rw [smul_eq_mul]
    exact mul_nonneg (inv_pos.mpr ht_pos).le (sub_nonneg.mpr (hmono hx hxt (by linarith)))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend hev

/-- `C²` version of `rhoOneInf_lt_rhoPerpInf` for `2 ≤ d` (`ρ_1^∞ < ρ_⊥^∞ < 0`). -/
theorem rhoOneInf_lt_rhoPerpInf_of_contDiff {E : SpectralEnergy} {d : ℕ} (hd : 2 ≤ d)
    {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (hg_conv : ConvexOn ℝ Set.univ E.g)
    (hg_c2 : ContDiff ℝ 2 E.g) (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0)) :
    rhoOneInf E d β s < rhoPerpInf E d β s ∧ rhoPerpInf E d β s < 0 := by
  have hg_diff := hg_c2.differentiable (by norm_num)
  have hf_diff : ∀ y ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ E.f y := fun y hy ↦
    (hf_c2.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num)
  have hg2 := iteratedDeriv_two_nonneg_of_convexOn_inf hg_conv isOpen_univ
    (Set.mem_univ ((d : ℝ) * E.f s)) (hg_c2.contDiffAt (x := (d : ℝ) * E.f s))
    fun y _ ↦ hg_diff y
  have hf2 := iteratedDeriv_two_nonneg_of_convexOn_inf E.f_convex isOpen_Ioi hs
    (hf_c2.contDiffAt (x := s) (isOpen_Ioi.mem_nhds hs)) hf_diff
  have hperp : 0 ≤ thetaPerpEnergy E d s := by
    rw [thetaPerpEnergy_def, h1Energy_def, h2Energy_def]
    linarith [mul_nonneg (E.g_mono.deriv_nonneg (x := (d : ℝ) * E.f s)) hf2]
  exact rhoOneInf_lt_rhoPerpInf hd hβ hs hg2 hperp

end Papers.arxiv_2512_06137
