module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rod Halburd, Risto Korhonen, Yan Liu,
   Techheang Meng, "On the extension of analytic solutions of first-order difference equations",
   arXiv:2502.03955, https://arxiv.org/abs/2502.03955, DOI:
   https://doi.org/10.1016/j.jmaa.2025.130336. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2502_03955.AutonomousHighModel
public import Papers.arxiv_2502_03955.StripBanach
public import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Autonomous Difference Equations with Parabolic Multiplicity $m \ge 2$

Formalizes the repaired high-multiplicity ($m \ge 2$) case of Theorem 2.1 in
`HalburdKLM.tex` (`\label{th2.1}` and Section 3) under standard Lean axioms.

Given a rational function $R \in \mathbb{C}(X)$ with a parabolic fixed point
$\gamma \in \mathbb{C}$ satisfying $R(\gamma) = \gamma$, $R'(\gamma) = 1$,
$R^{(j)}(\gamma) = 0$ for $2 \le j \le m$, and $R^{(m+1)}(\gamma) \neq 0$ ($m \ge 2$), the
$m$-th root substitution
$$y(z) - \gamma = \omega c_1 \tilde{y}(z)^{-1/m}, \qquad
  c_1^m = -\frac{(m+1)!}{m R^{(m+1)}(\gamma)}, \qquad \omega^m = 1,$$
reduces $y(z+1) = R(y(z))$ to $\tilde{y}(z+1) = \tilde{y}(z) + 1 + s(z) H_\omega(s(z))$ with
$H_\omega$ holomorphic at $0$. Using the Taylor elimination coefficients `parabolicBeta` and
`parabolicBetaLog` from `AutonomousHighModel`, a Banach contraction on the weighted analytic
space $\|W(z)\| \le \|z\|^{-1/m + \delta}$ ($\delta \in (0, 1/m)$) yields exactly $m$ global
meromorphic solutions in `TauCeti.RiemannSurface.MeromorphicFunction ℂ`.

## Main declarations

- `th2_1_m_ge_two`: existence, distinctness, per-branch uniqueness, and exhaustiveness of the
  exact $m$ global meromorphic solutions for parabolic multiplicity $m \ge 2$.
- `th2_1_m_ge_two_example_cubic`: concrete non-vacuity instantiation on $R(X) = X + X^3$ at
  $\gamma = 0$ ($m = 2$).
-/

public section

namespace Papers.arxiv_2502_03955

open Asymptotics Complex Filter Metric Set TauCeti.RiemannSurface Topology ValueDistribution
open scoped BoundedContinuousFunction Manifold OnePoint

section BanachContraction

private lemma eq_const_of_pow_eq_one_on_isPreconnected {U : Set ℂ} (hU : IsPreconnected U)
    {m : ℕ} (hm : 0 < m) {q : ℂ → ℂ} (hq_cont : ContinuousOn q U)
    (hq_pow : ∀ z ∈ U, q z ^ m = 1) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    q z₀ ∈ rootsM m ∧ ∀ z ∈ U, q z = q z₀ := by
  refine ⟨(mem_rootsM_iff hm).mpr (hq_pow z₀ hz₀), fun z hz ↦ ?_⟩
  by_contra hne
  let ζ := q z₀; let V₁ : Set ℂ := (((rootsM m).erase ζ : Finset ℂ) : Set ℂ)ᶜ
  have hsub : q '' U ⊆ V₁ ∪ ({ζ} : Set ℂ)ᶜ := by
    rintro w ⟨x, _, rfl⟩; exact if hx : q x = ζ then Or.inl (by simp [V₁, hx]) else Or.inr hx
  obtain ⟨_, ⟨x, hx, rfl⟩, hx1, hx2⟩ := (hU.image q hq_cont) V₁ ({ζ} : Set ℂ)ᶜ
    ((rootsM m).erase ζ).finite_toSet.isClosed.isOpen_compl isClosed_singleton.isOpen_compl hsub
    ⟨ζ, ⟨z₀, hz₀, rfl⟩, by simp [V₁]⟩ ⟨q z, ⟨z, hz, rfl⟩, hne⟩
  exact hx1 (Finset.mem_coe.mpr
    (Finset.mem_erase.mpr ⟨hx2, (mem_rootsM_iff hm).mpr (hq_pow x hx)⟩))

private lemma analyticAt_leftPow_of_neg_mem_slitPlane {u : ℂ} (hu : -u ∈ Complex.slitPlane)
    (s : ℂ) : AnalyticAt ℂ (fun w ↦ leftPow w s) u := by
  rw [show (fun w ↦ leftPow w s) = fun w ↦ Complex.exp (s * (Complex.log (-w) + I * Real.pi)) from
    funext fun w ↦ by rw [leftPow_def, leftLog_def]]
  exact (analyticAt_const.mul
    (((analyticAt_clog hu).comp analyticAt_id.neg).add analyticAt_const)).cexp

private lemma summable_shift_norm_rpow (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδm : δ < 1 / (m : ℝ)) :
    let E₀ : ℝ := 1 + 1 / (m : ℝ) - δ / 2
    Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ E₀) ∧
    ∃ S₀ ≥ (0 : ℝ), ∀ {z : ℂ}, z.re < 0 → 1 ≤ ‖z‖ →
      Summable (fun n : ℕ ↦ ‖z - (n + 1 : ℕ)‖ ^ (-E₀)) ∧
      (∀ n : ℕ, ‖z - (n + 1 : ℕ)‖ ^ (-E₀) ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ E₀) ∧
      ∑' n : ℕ, ‖z - (n + 1 : ℕ)‖ ^ (-E₀) ≤ S₀ * ‖z‖ ^ (-(1 / (m : ℝ)) + 3 * δ / 4) := by
  intro E₀
  have hE₀_pos : 0 < E₀ := by dsimp [E₀]; linarith
  have hE₀_gt1 : 1 < E₀ := by dsimp [E₀]; linarith
  have hsum_unif := (Real.summable_one_div_nat_rpow.mpr hE₀_gt1).comp_injective Nat.succ_injective
  have hsum_q :=
    (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + δ / 4)).comp_injective
      Nat.succ_injective
  refine ⟨hsum_unif, ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ (1 + δ / 4),
    tsum_nonneg fun _ ↦ by positivity, fun {z} hz hz1 ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz1
  have hunif_le : ∀ n : ℕ, ‖z - (n + 1 : ℕ)‖ ^ (-E₀) ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ E₀ := fun n ↦ by
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hg := norm_sub_nat_ge_geom hz (n + 1) (by omega) le_rfl zero_le_one (zero_add 1)
    rw [Real.rpow_zero, one_mul, Real.rpow_one] at hg
    have hle := Real.rpow_le_rpow_of_nonpos hn_pos hg (neg_nonpos.mpr hE₀_pos.le)
    rwa [Real.rpow_neg hn_pos.le, ← one_div] at hle
  have hsum_z := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hunif_le hsum_unif
  let p : ℝ := (1 / (m : ℝ) - 3 * δ / 4) / E₀; let q : ℝ := (1 + δ / 4) / E₀
  have hterm : ∀ n : ℕ, ‖z - (n + 1 : ℕ)‖ ^ (-E₀) ≤
      ‖z‖ ^ (-(1 / (m : ℝ)) + 3 * δ / 4) * (1 / ((n + 1 : ℕ) : ℝ) ^ (1 + δ / 4)) := fun n ↦ by
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hle := Real.rpow_le_rpow_of_nonpos
      (mul_pos (Real.rpow_pos_of_pos hz_pos p) (Real.rpow_pos_of_pos hn_pos q))
      (norm_sub_nat_ge_geom hz (n + 1) (by omega) (div_pos (by linarith) hE₀_pos).le
        (div_pos (by linarith) hE₀_pos).le (by
          dsimp [p, q]; rw [← add_div, div_eq_one_iff_eq hE₀_pos.ne']; dsimp [E₀]; ring))
      (neg_nonpos.mpr hE₀_pos.le)
    rwa [Real.mul_rpow (Real.rpow_nonneg hz_pos.le p) (Real.rpow_nonneg hn_pos.le q),
      ← Real.rpow_mul hz_pos.le, ← Real.rpow_mul hn_pos.le,
      show p * -E₀ = -(1 / (m : ℝ)) + 3 * δ / 4 by dsimp [p]; field_simp [hE₀_pos.ne']; ring,
      show q * -E₀ = -(1 + δ / 4) by dsimp [q]; field_simp [hE₀_pos.ne'],
      Real.rpow_neg hn_pos.le, ← one_div] at hle
  have htsum := Summable.tsum_le_tsum hterm hsum_z (hsum_q.mul_left _)
  rw [tsum_mul_left] at htsum; exact ⟨hsum_z, hunif_le, htsum.trans_eq (mul_comm _ _)⟩

private noncomputable def branchStepError (R : RatFunc ℂ) (γ : ℂ) (m : ℕ) (α ω z w : ℂ) : ℂ :=
  let β := parabolicBeta R γ m ω; let β_log := parabolicBetaLog R γ m ω
  let s := leftPow (parabolicModelPoly m α β β_log z + w) (-(1 : ℂ) / m)
  s * branchH R γ m ω s -
    (parabolicModelPoly m α β β_log (z + 1) - parabolicModelPoly m α β β_log z - 1)

private lemma analyticAt_parabolicModelPoly (m : ℕ) (α : ℂ) (β : Fin (m - 1) → ℂ) (β_log : ℂ)
    {z : ℂ} (hz : z.re < 0) : AnalyticAt ℂ (parabolicModelPoly m α β β_log) z := by
  rw [show parabolicModelPoly m α β β_log = fun z ↦ z + α +
      (∑ r : Fin (m - 1), β r * leftPow z (((m - (r.1 + 1) : ℕ) : ℂ) / m)) +
      β_log * leftLog z from funext fun w ↦ parabolicModelPoly_apply m α β β_log w]
  exact ((analyticAt_id.add analyticAt_const).add
    ((Finset.univ : Finset (Fin (m - 1))).analyticAt_fun_sum fun _ _ ↦
      analyticAt_const.mul (analyticAt_leftPow hz _))).add
    (analyticAt_const.mul (analyticAt_leftLog hz))

private def BranchDomainUniq (R : RatFunc ℂ) (γ : ℂ) (m : ℕ) (α : ℂ) (δ ρ_ω : ℝ) (ω : ℂ)
    (W : ℂ → ℂ) : Prop :=
  ∀ U : Set ℂ, IsOpen U → U ⊆ negHalfPlane ρ_ω → (∀ z ∈ U, z - 1 ∈ U) →
    (∀ F : ℂ → ℂ, AnalyticOnNhd ℂ F U →
      (∀ z ∈ U, ‖F z‖ ≤ ‖z‖ ^ (-(1 / (m : ℝ)) + δ)) →
      ∀ z ∈ U, Summable (fun n : ℕ ↦
        branchStepError R γ m α ω (z - (n + 1 : ℕ)) (F (z - (n + 1 : ℕ))))) ∧
    (∀ W' : ℂ → ℂ, AnalyticOnNhd ℂ W' U →
      (∀ z ∈ U, ‖W' z‖ ≤ ‖z‖ ^ (-(1 / (m : ℝ)) + δ)) →
      (∀ z ∈ U, W' z = ∑' n : ℕ,
        branchStepError R γ m α ω (z - (n + 1 : ℕ)) (W' (z - (n + 1 : ℕ)))) →
      ∀ z ∈ U, W' z = W z)

private lemma exists_banach_fixedPoint {R : RatFunc ℂ} {γ : ℂ} {m : ℕ} (hm : 2 ≤ m)
    (hden : R.denom.eval γ ≠ 0) (hfix : R.eval (RingHom.id ℂ) γ = γ)
    (hderiv : deriv (evalRatFunc R) γ = 1)
    (α : ℂ) {δ : ℝ} (hδ0 : 0 < δ) (hδm : δ < 1 / (m : ℝ)) (ω : ℂ) :
    let β := parabolicBeta R γ m ω; let β_log := parabolicBetaLog R γ m ω
    let P := parabolicModelPoly m α β β_log
    ∃ ρ_ω ≥ (4 : ℝ), ∃ C_η ≥ (0 : ℝ),
      (∀ {z w : ℂ}, z.re < -ρ_ω → ‖w‖ ≤ 2 →
        ‖modelRatio m α β β_log z w - 1‖ ≤ C_η * ‖z‖ ^ (-(1 / (m : ℝ))) ∧
        0 < (modelRatio m α β β_log z w).re ∧ -(P z + w) ∈ Complex.slitPlane ∧ P z + w ≠ 0 ∧
        leftPow (P z + w) (-(1 : ℂ) / m) =
          leftPow z (-(1 : ℂ) / m) * (modelRatio m α β β_log z w) ^ (-(1 : ℂ) / m) ∧
        (ratShiftPolyDen R γ).eval
          (ω * parabolicScale R γ m * leftPow (P z + w) (-(1 : ℂ) / m)) ≠ 0 ∧
        branchQ R γ m ω (leftPow (P z + w) (-(1 : ℂ) / m)) ≠ 0 ∧
        R.denom.eval (γ + ω * parabolicScale R γ m * leftPow (P z + w) (-(1 : ℂ) / m)) ≠ 0) ∧
      ∃ W : ℂ → ℂ, AnalyticOnNhd ℂ W (negHalfPlane ρ_ω) ∧
        (∀ z ∈ negHalfPlane ρ_ω, ‖W z‖ ≤ ‖z‖ ^ (-(1 / (m : ℝ)) + δ)) ∧
        (∀ z ∈ negHalfPlane ρ_ω, Summable (fun n : ℕ ↦
            branchStepError R γ m α ω (z - (n + 1 : ℕ)) (W (z - (n + 1 : ℕ)))) ∧
          W z = ∑' n : ℕ,
            branchStepError R γ m α ω (z - (n + 1 : ℕ)) (W (z - (n + 1 : ℕ)))) ∧
        BranchDomainUniq R γ m α δ ρ_ω ω W := by
  intro β β_log P; have hm0 : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have h1m_pos : (0 : ℝ) < 1 / m := by positivity
  let E₀ : ℝ := 1 + 1 / (m : ℝ) - δ / 2
  obtain ⟨ρ₁, hρ₁, C_η, hCη_nn, C_diff, _, L_lip, hLlip_nn, hbounds⟩ :=
    exists_modelRatio_bounds hm hden hfix hderiv α hδ0 hδm ω β β_log
  obtain ⟨C_hol, hChol_ev⟩ := isBigO_iff.mp (branchHolError_isBigO hm hden hfix hderiv ω)
  obtain ⟨r_hol, hr_hol, hhol_ball⟩ := Metric.eventually_nhds_iff.mp hChol_ev
  obtain ⟨hsum_unif, S₀, _, hseries⟩ := summable_shift_norm_rpow m hδ0 hδm
  let C_tot : ℝ := C_diff + max C_hol 0 + 1; have hCtot_nn : 0 ≤ C_tot := by positivity
  obtain ⟨R_hol, _, hb_hol⟩ := exists_ge_rpow_neg_le h1m_pos (half_pos hr_hol) 1
  obtain ⟨R_self, _, hb_self⟩ :=
    exists_ge_rpow_neg_le (by positivity : 0 < δ / 4) zero_lt_one (C_tot * S₀)
  obtain ⟨R_lip, _, hb_lip⟩ := exists_ge_rpow_neg_le
    (by linarith : 0 < 1 / (m : ℝ) - 3 * δ / 4) (by norm_num : (0 : ℝ) < 1 / 2) (L_lip * S₀)
  let ρ_ω := max ρ₁ (max R_hol (max R_self R_lip)); have hρ_ge1 : ρ₁ ≤ ρ_ω := le_max_left _ _
  have hstep_bd : ∀ {z w : ℂ}, z.re < -ρ_ω → ‖w‖ ≤ 2 →
      ‖branchStepError R γ m α ω z w‖ ≤ C_tot * ‖z‖ ^ (-E₀) := fun {z w} hz hw ↦ by
    have hz_neg : z.re < 0 := by linarith
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz_neg
    have hz_gt := norm_gt_of_mem_negHalfPlane (by positivity) (mem_negHalfPlane_iff.mpr hz)
    have hz1 : 1 ≤ ‖z‖ := by linarith
    have hz_pos : 0 < ‖z‖ := by positivity
    have hdiff_bd := ((hbounds (lt_of_lt_of_le hz (neg_le_neg hρ_ge1))).1 hw).2.2.2.2.2.2.2.2.2
    have hshift := parabolicModelPoly_shift hm0 α β β_log (by linarith)
    have hdecomp : branchStepError R γ m α ω z w =
        (leftPow (P z + w) (-(1 : ℂ) / m) * branchH R γ m ω (leftPow (P z + w) (-(1 : ℂ) / m)) -
          holModelPhi R γ m ω β (leftPow z (-(1 : ℂ) / m))) +
        branchHolError R γ m ω (leftPow z (-(1 : ℂ) / m)) := by
      dsimp [branchStepError]
      rw [branchHolError_apply, holModelErr_apply, holModelPhi_apply]
      linear_combination -hshift
    have hT_norm : ‖leftPow z (-(1 : ℂ) / m)‖ = ‖z‖ ^ (-(1 / (m : ℝ))) :=
      norm_leftPow_neg_inv_nat hz0 m
    have hT_lt_hol : dist (leftPow z (-(1 : ℂ) / m)) 0 < r_hol := by
      rw [dist_zero_right, hT_norm]
      linarith [hb_hol ‖z‖ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hz_gt.le),
        half_lt_self hr_hol]
    have hhol_le : ‖branchHolError R γ m ω (leftPow z (-(1 : ℂ) / m))‖ ≤
        max C_hol 0 * ‖z‖ ^ (-E₀) := by
      have h1 := hhol_ball hT_lt_hol
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), hT_norm,
        ← Real.rpow_natCast _ (m + 1), ← Real.rpow_mul hz_pos.le] at h1
      have hexp : -(1 / (m : ℝ)) * ((m + 1 : ℕ) : ℝ) ≤ -E₀ := by
        push_cast; rw [show -(1 / (m : ℝ)) * ((m : ℝ) + 1) = -1 - 1 / m by
          field_simp [hm_pos.ne']; ring]; dsimp [E₀]; linarith
      exact (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz1 hexp) (le_max_right _ _))
    rw [hdecomp]
    have hadd := norm_add_le
      (leftPow (P z + w) (-(1 : ℂ) / m) * branchH R γ m ω (leftPow (P z + w) (-(1 : ℂ) / m)) -
        holModelPhi R γ m ω β (leftPow z (-(1 : ℂ) / m)))
      (branchHolError R γ m ω (leftPow z (-(1 : ℂ) / m)))
    dsimp [C_tot]; nlinarith [Real.rpow_nonneg hz_pos.le (-E₀)]
  have hdom : ∀ U : Set ℂ, IsOpen U → U ⊆ negHalfPlane ρ_ω → (∀ z ∈ U, z - 1 ∈ U) →
      ∃ W : ℂ → ℂ, AnalyticOnNhd ℂ W U ∧ (∀ z ∈ U, ‖W z‖ ≤ ‖z‖ ^ (-(1 / (m : ℝ)) + δ)) ∧
        (∀ z ∈ U, Summable (fun n : ℕ ↦
            branchStepError R γ m α ω (z - (n + 1 : ℕ)) (W (z - (n + 1 : ℕ)))) ∧
          W z = ∑' n : ℕ,
            branchStepError R γ m α ω (z - (n + 1 : ℕ)) (W (z - (n + 1 : ℕ)))) ∧
        (∀ F : ℂ → ℂ, AnalyticOnNhd ℂ F U →
          (∀ z ∈ U, ‖F z‖ ≤ ‖z‖ ^ (-(1 / (m : ℝ)) + δ)) →
          ∀ z ∈ U, Summable (fun n : ℕ ↦
            branchStepError R γ m α ω (z - (n + 1 : ℕ)) (F (z - (n + 1 : ℕ))))) ∧
        (∀ W' : ℂ → ℂ, AnalyticOnNhd ℂ W' U →
          (∀ z ∈ U, ‖W' z‖ ≤ ‖z‖ ^ (-(1 / (m : ℝ)) + δ)) →
          (∀ z ∈ U, W' z = ∑' n : ℕ,
            branchStepError R γ m α ω (z - (n + 1 : ℕ)) (W' (z - (n + 1 : ℕ)))) →
          ∀ z ∈ U, W' z = W z) := fun U hU_open hU_sub hU_shift ↦ by
    have hshift_nat : ∀ {z : ℂ}, z ∈ U → ∀ n : ℕ, z - (n + 1 : ℕ) ∈ U := fun {z} hz n ↦ by
      induction n with
      | zero => simpa using hU_shift z hz
      | succ n ih =>
        rw [show ((n + 1 + 1 : ℕ) : ℂ) = ((n + 1 : ℕ) : ℂ) + 1 by push_cast; ring, ← sub_sub]
        exact hU_shift _ ih
    have hw_le1 : ∀ {z : ℂ}, z ∈ U → ‖z‖ ^ (-(1 / (m : ℝ)) + δ) ≤ 1 := fun {z} hz ↦ by
      have := norm_gt_of_mem_negHalfPlane (by positivity) (hU_sub hz)
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    let S_ball : Set (U →ᵇ ℂ) := {f : U →ᵇ ℂ |
      AnalyticOnNhd ℂ (extendZero U f) U ∧ ∀ z : U, ‖f z - 0‖ ≤ ‖z.1‖ ^ (-(1 / (m : ℝ)) + δ)}
    have hS_comp : CompleteSpace S_ball := (isComplete_analytic_weighted_ball hU_open (fun _ ↦ 0)
      (fun z : U ↦ ‖z.1‖ ^ (-(1 / (m : ℝ)) + δ))).completeSpace_coe
    have hS_ne : Nonempty S_ball := ⟨⟨0, fun z₀ hz₀ ↦ (analyticAt_const (v := (0 : ℂ))).congr
      (Filter.eventually_of_mem (hU_open.mem_nhds hz₀) fun z hz ↦ by simp [extendZero_apply hz]),
      fun z ↦ by simpa using Real.rpow_nonneg (norm_nonneg z.1) _⟩⟩
    have mkBcf : ∀ (F : ℂ → ℂ), AnalyticOnNhd ℂ F U →
        (∀ z ∈ U, ‖F z‖ ≤ ‖z‖ ^ (-(1 / (m : ℝ)) + δ)) →
        {g : S_ball // ∀ z : U, g.1 z = F z.1} := fun F hF_an hF_bd ↦ by
      let bcf := BoundedContinuousFunction.ofNormedAddCommGroup (fun z : U ↦ F z.1)
        (hF_an.continuousOn.comp_continuous continuous_subtype_val Subtype.prop) 1
        fun z ↦ (hF_bd z.1 z.2).trans (hw_le1 z.2)
      refine ⟨⟨bcf, fun z₀ hz₀ ↦ (hF_an z₀ hz₀).congr ?_, fun z ↦ ?_⟩, fun z ↦ ?_⟩
      · filter_upwards [hU_open.mem_nhds hz₀] with z hz
        simp [extendZero_apply hz, bcf, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      · simpa [bcf, BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hF_bd z.1 z.2
      · simp [bcf, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    have hraw_props : ∀ {F : ℂ → ℂ}, AnalyticOnNhd ℂ F U →
        (∀ z ∈ U, ‖F z‖ ≤ ‖z‖ ^ (-(1 / (m : ℝ)) + δ)) →
        AnalyticOnNhd ℂ (fun z ↦ ∑' n : ℕ,
          branchStepError R γ m α ω (z - (n + 1 : ℕ)) (F (z - (n + 1 : ℕ)))) U ∧
        ∀ z ∈ U, Summable (fun n : ℕ ↦
            branchStepError R γ m α ω (z - (n + 1 : ℕ)) (F (z - (n + 1 : ℕ)))) ∧
          ‖∑' n : ℕ, branchStepError R γ m α ω (z - (n + 1 : ℕ))
            (F (z - (n + 1 : ℕ)))‖ ≤ ‖z‖ ^ (-(1 / (m : ℝ)) + δ) := fun {F} hF_an hF_bd ↦ by
      let g : ℕ → ℂ → ℂ := fun n z ↦
        branchStepError R γ m α ω (z - (n + 1 : ℕ)) (F (z - (n + 1 : ℕ)))
      have hg_an : ∀ n : ℕ, AnalyticOnNhd ℂ (g n) U := fun n z₀ hz₀ ↦ by
        let w₀ := z₀ - (n + 1 : ℕ); have hw₀U : w₀ ∈ U := hshift_nat hz₀ n
        have hw₀_re : w₀.re < -ρ_ω := mem_negHalfPlane_iff.mp (hU_sub hw₀U)
        obtain ⟨_, _, hslit, _, _, _, _, _, hH_at, _⟩ :=
          (hbounds (lt_of_lt_of_le hw₀_re (neg_le_neg hρ_ge1))).1
            (by linarith [hF_bd w₀ hw₀U, hw_le1 hw₀U])
        have htr : AnalyticAt ℂ (fun z : ℂ ↦ z - (n + 1 : ℕ)) z₀ :=
          analyticAt_id.sub analyticAt_const
        have hP_w₀ := analyticAt_parabolicModelPoly m α β β_log (z := w₀) (by linarith)
        have hP_w1 := analyticAt_parabolicModelPoly m α β β_log (z := w₀ + 1)
          (by simp only [Complex.add_re, Complex.one_re]; linarith)
        have hs_an := (analyticAt_leftPow_of_neg_mem_slitPlane hslit (-(1 : ℂ) / m)).comp_of_eq
          ((hP_w₀.comp_of_eq htr rfl).add ((hF_an w₀ hw₀U).comp_of_eq htr rfl)) rfl
        exact (hs_an.mul (hH_at.comp_of_eq hs_an rfl)).sub
          (((hP_w1.comp_of_eq (htr.add analyticAt_const) rfl).sub
            (hP_w₀.comp_of_eq htr rfl)).sub analyticAt_const)
      have hg_unif : ∀ n : ℕ, ∀ z ∈ U, ‖g n z‖ ≤ C_tot * (1 / ((n + 1 : ℕ) : ℝ) ^ E₀) :=
        fun n z hz ↦ by
          have hwU := hshift_nat hz n; have hz_re := mem_negHalfPlane_iff.mp (hU_sub hz)
          have hz_gt := norm_gt_of_mem_negHalfPlane (by positivity) (hU_sub hz)
          obtain ⟨_, hunif_n, _⟩ := hseries (by linarith) (by linarith)
          exact (hstep_bd (mem_negHalfPlane_iff.mp (hU_sub hwU))
            (by linarith [hF_bd _ hwU, hw_le1 hwU])).trans
            (mul_le_mul_of_nonneg_left (hunif_n n) hCtot_nn)
      have htsum_an : AnalyticOnNhd ℂ (fun z ↦ ∑' n : ℕ, g n z) U :=
        (TendstoUniformlyOn.differentiableOn
          (tendstoUniformlyOn_tsum_nat (hsum_unif.mul_left C_tot) hg_unif)
          (Eventually.of_forall fun _ ↦
            DifferentiableOn.fun_sum fun n _ ↦ (hg_an n).differentiableOn)
          hU_open).analyticOnNhd hU_open
      refine ⟨htsum_an, fun z hz ↦ ?_⟩
      have hz_re := mem_negHalfPlane_iff.mp (hU_sub hz)
      have hz_gt := norm_gt_of_mem_negHalfPlane (by positivity) (hU_sub hz)
      have hz_pos : 0 < ‖z‖ := by linarith
      obtain ⟨hsum_z, _, htsum_le⟩ := hseries (by linarith) (by linarith)
      have hnorm_le : ∀ n : ℕ, ‖g n z‖ ≤ C_tot * ‖z - (n + 1 : ℕ)‖ ^ (-E₀) := fun n ↦
        hstep_bd (mem_negHalfPlane_iff.mp (hU_sub (hshift_nat hz n)))
          (by linarith [hF_bd _ (hshift_nat hz n), hw_le1 (hshift_nat hz n)])
      have hsum_g := Summable.of_norm_bounded (hsum_z.mul_left C_tot) hnorm_le
      refine ⟨hsum_g, ?_⟩
      have h1 : ‖∑' n : ℕ, g n z‖ ≤ C_tot * (S₀ * ‖z‖ ^ (-(1 / (m : ℝ)) + 3 * δ / 4)) :=
        (norm_tsum_le_tsum_norm hsum_g.norm).trans
          ((Summable.tsum_le_tsum hnorm_le hsum_g.norm (hsum_z.mul_left C_tot)).trans
            (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left htsum_le hCtot_nn))
      have h2 : C_tot * (S₀ * ‖z‖ ^ (-(1 / (m : ℝ)) + 3 * δ / 4)) =
          (C_tot * S₀ * ‖z‖ ^ (-(δ / 4))) * ‖z‖ ^ (-(1 / (m : ℝ)) + δ) := by
        rw [show C_tot * (S₀ * ‖z‖ ^ (-(1 / (m : ℝ)) + 3 * δ / 4)) =
          (C_tot * S₀) * ‖z‖ ^ (-(1 / (m : ℝ)) + 3 * δ / 4) by ring,
          mul_assoc (C_tot * S₀), ← Real.rpow_add hz_pos]; congr 2; ring
      exact (h1.trans_eq h2).trans (mul_le_of_le_one_left (Real.rpow_nonneg hz_pos.le _)
        (hb_self ‖z‖ (le_trans (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))) hz_gt.le)))
    have hF_ext_bd : ∀ (f : S_ball), ∀ z ∈ U, ‖extendZero U f.1 z‖ ≤ ‖z‖ ^ (-(1 / (m : ℝ)) + δ) :=
      fun f z hz ↦ by simpa [extendZero_apply hz] using f.2.2 ⟨z, hz⟩
    let T_pack : ∀ f : S_ball, {g : S_ball // ∀ z : U, g.1 z = ∑' n : ℕ,
        branchStepError R γ m α ω (z.1 - (n + 1 : ℕ)) (extendZero U f.1 (z.1 - (n + 1 : ℕ)))} :=
      fun f ↦ mkBcf _ (hraw_props f.2.1 (hF_ext_bd f)).1 fun z hz ↦
        ((hraw_props f.2.1 (hF_ext_bd f)).2 z hz).2
    have hT_contr : ContractingWith (1 / 2) (fun f ↦ (T_pack f).1) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ ?_⟩
      change dist (T_pack f₁).1.1 (T_pack f₂).1.1 ≤ ((1 / 2 : NNReal) : ℝ) * dist f₁.1 f₂.1
      refine BoundedContinuousFunction.dist_le (by positivity) |>.mpr fun z ↦ ?_
      rw [dist_eq_norm, (T_pack f₁).2 z, (T_pack f₂).2 z]
      have hs₁ := ((hraw_props f₁.2.1 (hF_ext_bd f₁)).2 z.1 z.2).1
      have hs₂ := ((hraw_props f₂.2.1 (hF_ext_bd f₂)).2 z.1 z.2).1
      have hz_re := mem_negHalfPlane_iff.mp (hU_sub z.2)
      have hz_gt := norm_gt_of_mem_negHalfPlane (by positivity) (hU_sub z.2)
      obtain ⟨hsum_z, _, htsum_le⟩ := hseries (by linarith) (by linarith)
      have hterm_lip : ∀ n : ℕ,
          ‖branchStepError R γ m α ω (z.1 - (n + 1 : ℕ)) (extendZero U f₁.1 (z.1 - (n + 1 : ℕ))) -
            branchStepError R γ m α ω (z.1 - (n + 1 : ℕ))
              (extendZero U f₂.1 (z.1 - (n + 1 : ℕ)))‖ ≤
          (L_lip * dist f₁.1 f₂.1) * ‖z.1 - (n + 1 : ℕ)‖ ^ (-E₀) := fun n ↦ by
        have hwU := hshift_nat z.2 n
        have hw1_le2 : ‖extendZero U f₁.1 (z.1 - (n + 1 : ℕ))‖ ≤ 2 :=
          (hF_ext_bd f₁ _ hwU).trans ((hw_le1 hwU).trans (by norm_num))
        have hw2_le2 : ‖extendZero U f₂.1 (z.1 - (n + 1 : ℕ))‖ ≤ 2 :=
          (hF_ext_bd f₂ _ hwU).trans ((hw_le1 hwU).trans (by norm_num))
        have hdist_pt : ‖extendZero U f₁.1 (z.1 - (n + 1 : ℕ)) -
            extendZero U f₂.1 (z.1 - (n + 1 : ℕ))‖ ≤ dist f₁.1 f₂.1 := by
          rw [extendZero_apply hwU, extendZero_apply hwU, ← dist_eq_norm]
          exact BoundedContinuousFunction.dist_coe_le_dist (⟨z.1 - (n + 1 : ℕ), hwU⟩ : U)
        have hdiff := (hbounds (lt_of_lt_of_le (mem_negHalfPlane_iff.mp (hU_sub hwU))
          (neg_le_neg hρ_ge1))).2 hw1_le2 hw2_le2
        rw [branchStepError, branchStepError, sub_sub_sub_cancel_right]
        exact (hdiff.trans (mul_le_mul_of_nonneg_left hdist_pt
          (mul_nonneg hLlip_nn (Real.rpow_nonneg (norm_nonneg _) _)))).trans_eq (by ring)
      rw [← hs₁.tsum_sub hs₂]; have hsum_diff := hs₁.sub hs₂
      have h1 : ‖∑' n : ℕ, _‖ ≤ (L_lip * dist f₁.1 f₂.1) *
          (S₀ * ‖z.1‖ ^ (-(1 / (m : ℝ)) + 3 * δ / 4)) :=
        (norm_tsum_le_tsum_norm hsum_diff.norm).trans
          ((Summable.tsum_le_tsum hterm_lip hsum_diff.norm (hsum_z.mul_left _)).trans (by
            rw [tsum_mul_left]
            exact mul_le_mul_of_nonneg_left htsum_le (mul_nonneg hLlip_nn dist_nonneg)))
      have h2 : L_lip * S₀ * ‖z.1‖ ^ (-(1 / (m : ℝ)) + 3 * δ / 4) ≤ 1 / 2 := by
        have hb := hb_lip ‖z.1‖ (le_trans (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))) hz_gt.le)
        rwa [show -(1 / (m : ℝ) - 3 * δ / 4) = -(1 / (m : ℝ)) + 3 * δ / 4 by ring] at hb
      rw [show ((1 / 2 : NNReal) : ℝ) = 1 / 2 by norm_num]
      exact h1.trans (by nlinarith [dist_nonneg (x := f₁.1) (y := f₂.1)])
    obtain ⟨f_fix, hf_fix, hf_uniq⟩ := th3_1 hT_contr
    refine ⟨extendZero U f_fix.1, f_fix.2.1, hF_ext_bd f_fix, fun z hz ↦
      ⟨((hraw_props f_fix.2.1 (hF_ext_bd f_fix)).2 z hz).1, ?_⟩,
      fun F hF_an hF_bd z hz ↦ ((hraw_props hF_an hF_bd).2 z hz).1, ?_⟩
    · have heq := congrArg (fun g : S_ball ↦ g.1 ⟨z, hz⟩) hf_fix
      rw [extendZero_apply hz, ← heq, (T_pack f_fix).2 ⟨z, hz⟩]
    · intro W' hW'_an hW'_bd hW'_eq
      have hW'_fix : (T_pack (mkBcf W' hW'_an hW'_bd).1).1 = (mkBcf W' hW'_an hW'_bd).1 :=
        Subtype.ext (BoundedContinuousFunction.ext fun z ↦ by
          rw [(T_pack _).2 z, (mkBcf W' hW'_an hW'_bd).2 z, hW'_eq z.1 z.2]; congr 1; funext n
          rw [extendZero_apply (hshift_nat z.2 n),
            (mkBcf W' hW'_an hW'_bd).2 ⟨z.1 - (n + 1 : ℕ), hshift_nat z.2 n⟩])
      exact fun z hz ↦ by
        rw [← (mkBcf W' hW'_an hW'_bd).2 ⟨z, hz⟩, hf_uniq _ hW'_fix, extendZero_apply hz]
  obtain ⟨W, hW_an, hW_bd, hW_fix, _, _⟩ :=
    hdom (negHalfPlane ρ_ω) (isOpen_negHalfPlane ρ_ω) Subset.rfl fun _ hz ↦ by
      simpa using sub_nat_mem_negHalfPlane hz 1
  refine ⟨ρ_ω, le_trans hρ₁ hρ_ge1, C_η, hCη_nn, fun {z w} hz hw ↦ ?_, W, hW_an, hW_bd, hW_fix,
      fun U hUo hUs hUsh ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, _, _⟩ :=
      (hbounds (lt_of_lt_of_le hz (neg_le_neg hρ_ge1))).1 hw
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  · obtain ⟨W_U, _, _, _, hWU_sum, hWU_uniq⟩ := hdom U hUo hUs hUsh
    exact ⟨hWU_sum, fun W' hW'_an hW'_bd hW'_eq z hz ↦
      (hWU_uniq W' hW'_an hW'_bd hW'_eq z hz).trans
        (hWU_uniq W (hW_an.mono hUs) (fun w hw ↦ hW_bd w (hUs hw))
          (fun w hw ↦ (hW_fix w (hUs hw)).2) z hz).symm⟩

end BanachContraction

section MainTheorem

private lemma tendsto_cpow_of_norm_sub_one_le {m : ℕ} (hm : 0 < m) {g : ℝ → ℂ} {R₀ C : ℝ}
    (hg : ∀ t : ℝ, R₀ ≤ t → ‖g t - 1‖ ≤ C * t ^ (-(1 / (m : ℝ)))) :
    Tendsto (fun t : ℝ ↦ (g t) ^ (-(1 : ℂ) / m)) atTop (𝓝 1) := by
  have h1m : 0 < 1 / (m : ℝ) := by positivity
  have ht_g : Tendsto g atTop (𝓝 1) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ge_atTop R₀ |>.mono fun t ht ↦ hg t ht)
      (by simpa only [mul_zero] using (tendsto_rpow_neg_atTop h1m).const_mul C))
  simpa only [Function.comp_def, Complex.one_cpow] using
    (analyticOnNhd_cpow_neg_inv m 1 (mem_ball_self (by norm_num))).continuousAt.tendsto.comp ht_g

private def BranchSolSpec (R : RatFunc ℂ) (γ : ℂ) (m : ℕ) (α : ℂ) (δ ρ_ω C_η : ℝ)
    (ωc : ℂ) (y : MeromorphicFunction ℂ) (W : ℂ → ℂ) : Prop :=
  let β := parabolicBeta R γ m ωc; let β_log := parabolicBetaLog R γ m ωc
  let P := parabolicModelPoly m α β β_log; let c₁ := parabolicScale R γ m
  4 ≤ ρ_ω ∧ 0 ≤ C_η ∧ (∀ z : ℂ, y (z + 1) = MeromorphicFunction.ratFuncEquiv R (y z)) ∧
  AnalyticOnNhd ℂ W (negHalfPlane ρ_ω) ∧
  (∀ z ∈ negHalfPlane ρ_ω, ‖W z‖ ≤ ‖z‖ ^ (-(1 / (m : ℝ)) + δ)) ∧
  (∀ z ∈ negHalfPlane (ρ_ω + 1),
    ‖modelRatio m α β β_log z (W z) - 1‖ ≤ C_η * ‖z‖ ^ (-(1 / (m : ℝ))) ∧
    y z = ((γ + ωc * c₁ * leftPow (P z + W z) (-(1 : ℂ) / m) : ℂ) : OnePoint ℂ) ∧
    y z ≠ ∞ ∧ y.finitePart z ≠ γ ∧
    -((Nat.factorial (m + 1) : ℂ) / ((m : ℂ) * iteratedDeriv (m + 1) (evalRatFunc R) γ)) /
      (y.finitePart z - γ) ^ m = P z + W z) ∧
  BranchDomainUniq R γ m α δ ρ_ω ωc W

private lemma negReal_mem_negHalfPlane {ρ t : ℝ} (ht : ρ < t) : (-(t : ℂ)) ∈ negHalfPlane ρ := by
  rw [mem_negHalfPlane_iff]; simp only [neg_re, ofReal_re, neg_lt_neg_iff]; exact ht

private lemma negReal_mem_negStrip {ρ σ t : ℝ} (ht : ρ < t) (hσ : 0 < σ) :
    (-(t : ℂ)) ∈ negStrip ρ σ := by
  rw [mem_negStrip_iff]
  simp only [neg_re, ofReal_re, neg_lt_neg_iff, neg_im, ofReal_im, neg_zero, abs_zero]
  exact ⟨ht, hσ⟩

private lemma add_one_mem_negHalfPlane {ρ : ℝ} {z : ℂ} (hz : z ∈ negHalfPlane (ρ + 1)) :
    z + 1 ∈ negHalfPlane ρ := by
  rw [mem_negHalfPlane_iff] at hz ⊢; simp only [Complex.add_re, Complex.one_re]; linarith

private lemma add_one_mem_negStrip {ρ σ : ℝ} {z : ℂ} (hz : z ∈ negStrip (ρ + 1) σ) :
    z + 1 ∈ negStrip ρ σ := by
  rw [mem_negStrip_iff] at hz ⊢
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
  exact ⟨by linarith [hz.1], hz.2⟩

private lemma exists_branch_meromorphic_solution {R : RatFunc ℂ} {γ : ℂ} {m : ℕ} (hm : 2 ≤ m)
    (hden : R.denom.eval γ ≠ 0) (hfix : R.eval (RingHom.id ℂ) γ = γ)
    (hderiv : deriv (evalRatFunc R) γ = 1)
    (hzero : ∀ j ∈ Finset.Icc 2 m, iteratedDeriv j (evalRatFunc R) γ = 0)
    (hne : iteratedDeriv (m + 1) (evalRatFunc R) γ ≠ 0) (α : ℂ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδm : δ < 1 / (m : ℝ)) {ω : ℂ} (hω : ω ^ m = 1) :
    ∃ ρ_ω C_η : ℝ, ∃ y : MeromorphicFunction ℂ, ∃ W : ℂ → ℂ,
      BranchSolSpec R γ m α δ ρ_ω C_η ω y W := by
  have hm0 : m ≠ 0 := by omega
  have hm_pos : 0 < m := by omega
  have h1m_pos : (0 : ℝ) < 1 / m := by positivity
  let β := parabolicBeta R γ m ω; let β_log := parabolicBetaLog R γ m ω
  let P := parabolicModelPoly m α β β_log; let c₁ := parabolicScale R γ m
  obtain ⟨ρ_ω, hρ_ω, C_η, hCη_nn, hpt, W, hW_an, hW_bd, hW_fix, huniq⟩ :=
    exists_banach_fixedPoint hm hden hfix hderiv α hδ0 hδm ω
  have hW_step : ∀ {z : ℂ}, z ∈ negHalfPlane (ρ_ω + 1) →
      W (z + 1) - W z = branchStepError R γ m α ω z (W z) := fun {z} hz ↦ by
    have hz_hp := negHalfPlane_mono (by linarith : ρ_ω ≤ ρ_ω + 1) hz
    have heq := (hW_fix (z + 1) (add_one_mem_negHalfPlane hz)).2.trans
      (hW_fix (z + 1) (add_one_mem_negHalfPlane hz)).1.tsum_eq_zero_add
    have hshift : (∑' n : ℕ, branchStepError R γ m α ω
        (z + 1 - (n + 1 + 1 : ℕ)) (W (z + 1 - (n + 1 + 1 : ℕ)))) =
        ∑' n : ℕ, branchStepError R γ m α ω (z - (n + 1 : ℕ)) (W (z - (n + 1 : ℕ))) :=
      tsum_congr fun n ↦ by
        rw [show z + 1 - ((n + 1 + 1 : ℕ) : ℂ) = z - ((n + 1 : ℕ) : ℂ) by push_cast; ring]
    rw [show z + 1 - ((0 + 1 : ℕ) : ℂ) = z by simp, hshift, ← (hW_fix z hz_hp).2] at heq
    linear_combination heq
  let s : ℂ → ℂ := fun z ↦ leftPow (P z + W z) (-(1 : ℂ) / m)
  let y₀ : ℂ → ℂ := fun z ↦ γ + ω * c₁ * s z
  have hs_props : ∀ {z : ℂ}, z ∈ negHalfPlane ρ_ω →
      ‖modelRatio m α β β_log z (W z) - 1‖ ≤ C_η * ‖z‖ ^ (-(1 / (m : ℝ))) ∧
      0 < (modelRatio m α β β_log z (W z)).re ∧ -(P z + W z) ∈ Complex.slitPlane ∧
      P z + W z ≠ 0 ∧
      s z = leftPow z (-(1 : ℂ) / m) * (modelRatio m α β β_log z (W z)) ^ (-(1 : ℂ) / m) ∧
      (ratShiftPolyDen R γ).eval (ω * c₁ * s z) ≠ 0 ∧ branchQ R γ m ω (s z) ≠ 0 ∧
      R.denom.eval (γ + ω * c₁ * s z) ≠ 0 := fun {z} hz ↦ by
    have hz_gt := norm_gt_of_mem_negHalfPlane (by linarith) hz
    have hw1 : ‖W z‖ ≤ 1 := (hW_bd z hz).trans
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
    exact hpt (mem_negHalfPlane_iff.mp hz) (by linarith)
  have hs_an : AnalyticOnNhd ℂ s (negHalfPlane ρ_ω) := fun z hz ↦ by
    have hz_re := mem_negHalfPlane_iff.mp hz
    exact (analyticAt_leftPow_of_neg_mem_slitPlane (hs_props hz).2.2.1 (-(1 : ℂ) / m)).comp_of_eq
      ((analyticAt_parabolicModelPoly m α β β_log (by linarith)).add (hW_an z hz)) rfl
  have hy₀_an : AnalyticOnNhd ℂ y₀ (negHalfPlane (ρ_ω + 1)) := fun z hz ↦
    analyticAt_const.add (analyticAt_const.mul (hs_an z (negHalfPlane_mono (by linarith) hz)))
  have hs_pow_m : ∀ {z : ℂ}, z ∈ negHalfPlane ρ_ω → s z ^ m = (P z + W z)⁻¹ := fun {z} hz ↦
    leftPow_neg_inv_nat_pow (hs_props hz).2.2.2.1 hm0
  have hs_ne0 : ∀ {z : ℂ}, z ∈ negHalfPlane ρ_ω → s z ≠ 0 := fun {z} hz h0 ↦ by
    have := hs_pow_m hz; rw [h0, zero_pow hm0] at this
    exact inv_ne_zero (hs_props hz).2.2.2.1 this.symm
  let q_ratio : ℂ → ℂ := fun z ↦ (ratQuotShift R γ (ω * c₁ * s z) * s z) / s (z + 1)
  have hq_cont : ContinuousOn q_ratio (negHalfPlane (ρ_ω + 1)) := fun z hz ↦ by
    have hz_hp := negHalfPlane_mono (by linarith : ρ_ω ≤ ρ_ω + 1) hz
    have hz1_hp := add_one_mem_negHalfPlane hz
    have hQ_at : AnalyticAt ℂ (fun w ↦ ratQuotShift R γ (ω * c₁ * s w)) z := by
      have hfn : (fun w ↦ ratQuotShift R γ (ω * c₁ * s w)) =
          fun w ↦ (ratShiftPolyNum R γ).divX.eval (ω * c₁ * s w) /
            (ratShiftPolyDen R γ).eval (ω * c₁ * s w) := funext fun w ↦ ratQuotShift_apply _ _ _
      rw [hfn]
      exact ((((ratShiftPolyNum R γ).divX.differentiable.analyticAt _).comp_of_eq
        (analyticAt_const.mul (hs_an z hz_hp)) rfl)).div
        ((((ratShiftPolyDen R γ).differentiable.analyticAt _).comp_of_eq
          (analyticAt_const.mul (hs_an z hz_hp)) rfl)) (hs_props hz_hp).2.2.2.2.2.1
    have hs1_at : AnalyticAt ℂ (fun w ↦ s (w + 1)) z :=
      (hs_an (z + 1) hz1_hp).comp_of_eq (analyticAt_id.add analyticAt_const) rfl
    exact ((hQ_at.continuousAt.mul (hs_an z hz_hp).continuousAt).div
      hs1_at.continuousAt (hs_ne0 hz1_hp)).continuousWithinAt
  have hq_pow : ∀ z ∈ negHalfPlane (ρ_ω + 1), q_ratio z ^ m = 1 := fun z hz ↦ by
    have hz_hp := negHalfPlane_mono (by linarith : ρ_ω ≤ ρ_ω + 1) hz
    have hz1_hp := add_one_mem_negHalfPlane hz
    have hstep := hW_step hz; dsimp [branchStepError] at hstep
    have hPW_ne : P z + W z ≠ 0 := (hs_props hz_hp).2.2.2.1
    have h1_mul : (P z + W z) * s z ^ m = 1 := by rw [hs_pow_m hz_hp, mul_inv_cancel₀ hPW_ne]
    have hinv_m : (P z + W z) * (branchQ R γ m ω (s z) ^ m)⁻¹ = P (z + 1) + W (z + 1) := by
      rw [branchQ_inv_pow_eq_add_mul_branchH hm hden hfix hderiv hzero hne hω (s z),
        mul_add, mul_add, mul_one, h1_mul, show (P z + W z) * (s z ^ (m + 1) *
          branchH R γ m ω (s z)) = s z * branchH R γ m ω (s z) from by
          rw [pow_succ]; linear_combination (s z * branchH R γ m ω (s z)) * h1_mul]
      dsimp [P, s] at hstep ⊢; linear_combination -hstep
    have hnum_eq : (P (z + 1) + W (z + 1)) * branchQ R γ m ω (s z) ^ m = P z + W z := by
      rw [← hinv_m, mul_assoc, inv_mul_cancel₀ (pow_ne_zero m (hs_props hz_hp).2.2.2.2.2.2.1),
        mul_one]
    have hq_rew : q_ratio z ^ m = (branchQ R γ m ω (s z) ^ m * s z ^ m) / s (z + 1) ^ m := by
      dsimp [q_ratio]; rw [branchQ_apply, div_pow, mul_pow]
    rw [hq_rew, hs_pow_m hz1_hp, div_inv_eq_mul, hs_pow_m hz_hp,
      show (branchQ R γ m ω (s z) ^ m * (P z + W z)⁻¹) * (P (z + 1) + W (z + 1)) =
        ((P (z + 1) + W (z + 1)) * branchQ R γ m ω (s z) ^ m) * (P z + W z)⁻¹ by ring,
      hnum_eq, mul_inv_cancel₀ hPW_ne]
  have hbase_mem : (-(ρ_ω + 2 : ℝ) : ℂ) ∈ negHalfPlane (ρ_ω + 1) :=
    negReal_mem_negHalfPlane (by linarith)
  obtain ⟨_, hq_const⟩ := eq_const_of_pow_eq_one_on_isPreconnected
    (isPreconnected_negHalfPlane (ρ_ω + 1)) hm_pos hq_cont hq_pow hbase_mem
  have hq_lim : Tendsto (fun t : ℝ ↦ q_ratio (-(t : ℂ))) atTop (𝓝 1) := by
    have ht_inv : Tendsto (fun t : ℝ ↦ (-(t : ℂ))⁻¹) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_inv_atTop_zero.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        simp [Real.norm_of_nonneg ht.le]))
    have ht_lp : Tendsto (fun t : ℝ ↦ leftPow (-(t : ℂ)) (-(1 : ℂ) / m) /
        leftPow (-(t : ℂ) + 1) (-(1 : ℂ) / m)) atTop (𝓝 1) := by
      have h1 : ∀ᶠ t : ℝ in atTop,
          leftPow (-(t : ℂ)) (-(1 : ℂ) / m) / leftPow (-(t : ℂ) + 1) (-(1 : ℂ) / m) =
            ((1 + (-(t : ℂ))⁻¹) ^ (-(1 : ℂ) / m))⁻¹ := by
        filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
        rw [leftPow_add_one (by simp; linarith), div_mul_eq_div_div,
          div_self (leftPow_ne_zero _ _), one_div]
      have hcont : ContinuousAt (fun u : ℂ ↦ ((1 + u) ^ (-(1 : ℂ) / m))⁻¹) 0 :=
        ((analyticOnNhd_cpow_neg_inv m 1 (mem_ball_self (by norm_num))).comp_of_eq
          (analyticAt_const.add analyticAt_id) (add_zero 1)).continuousAt.inv₀ (by simp)
      exact Tendsto.congr' (EventuallyEq.symm h1)
        (by simpa [Function.comp_def] using hcont.tendsto.comp ht_inv)
    have hη_t : Tendsto (fun t : ℝ ↦ (modelRatio m α β β_log (-(t : ℂ))
        (W (-(t : ℂ)))) ^ (-(1 : ℂ) / m)) atTop (𝓝 1) :=
      tendsto_cpow_of_norm_sub_one_le hm_pos (R₀ := ρ_ω + 1) (C := C_η) fun t ht ↦ by
        have h1 := (hs_props (negReal_mem_negHalfPlane (by linarith))).1
        rwa [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith [hρ_ω])] at h1
    have hη1_t : Tendsto (fun t : ℝ ↦ (modelRatio m α β β_log (-(t : ℂ) + 1)
        (W (-(t : ℂ) + 1))) ^ (-(1 : ℂ) / m)) atTop (𝓝 1) :=
      tendsto_cpow_of_norm_sub_one_le hm_pos (R₀ := ρ_ω + 2) (C := C_η * 2 ^ (1 / (m : ℝ)))
        fun t ht ↦ by
          have h1 := (hs_props (z := -(t : ℂ) + 1) (by
            rw [mem_negHalfPlane_iff]; simp; linarith)).1
          have hnt : ‖-(t : ℂ) + 1‖ = t - 1 := by
            rw [show -(t : ℂ) + 1 = -(((t - 1 : ℝ) : ℂ)) by push_cast; ring, norm_neg,
              Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          have hpow := Real.rpow_le_rpow_of_nonpos (by linarith : (0 : ℝ) < t / 2)
            (by linarith : t / 2 ≤ t - 1) (neg_nonpos.mpr h1m_pos.le)
          have hsplit : (t / 2) ^ (-(1 / (m : ℝ))) =
              2 ^ (1 / (m : ℝ)) * t ^ (-(1 / (m : ℝ))) := by
            rw [div_eq_mul_inv, Real.mul_rpow (by linarith) (by positivity),
              Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
          rw [hnt] at h1; exact h1.trans ((mul_le_mul_of_nonneg_left (hpow.trans_eq hsplit)
            hCη_nn).trans_eq (by ring))
    have ht_s_ratio : Tendsto (fun t : ℝ ↦ s (-(t : ℂ)) / s (-(t : ℂ) + 1)) atTop (𝓝 1) := by
      have hev : ∀ᶠ t : ℝ in atTop, s (-(t : ℂ)) / s (-(t : ℂ) + 1) =
          (leftPow (-(t : ℂ)) (-(1 : ℂ) / m) / leftPow (-(t : ℂ) + 1) (-(1 : ℂ) / m)) *
          ((modelRatio m α β β_log (-(t : ℂ)) (W (-(t : ℂ)))) ^ (-(1 : ℂ) / m) /
            (modelRatio m α β β_log (-(t : ℂ) + 1) (W (-(t : ℂ) + 1))) ^ (-(1 : ℂ) / m)) := by
        filter_upwards [eventually_ge_atTop (ρ_ω + 2)] with t ht
        rw [(hs_props (negReal_mem_negHalfPlane (by linarith))).2.2.2.2.1,
          (hs_props (by rw [mem_negHalfPlane_iff]; simp; linarith)).2.2.2.2.1]; ring
      exact Tendsto.congr' (EventuallyEq.symm hev)
        (by simpa using ht_lp.mul (hη_t.div hη1_t one_ne_zero))
    have ht_s0 : Tendsto (fun t : ℝ ↦ s (-(t : ℂ))) atTop (𝓝 0) := by
      have hlp_0 : Tendsto (fun t : ℝ ↦ leftPow (-(t : ℂ)) (-(1 : ℂ) / m)) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mpr ((tendsto_rpow_neg_atTop h1m_pos).congr' (by
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
          rw [sub_zero, norm_leftPow_neg_inv_nat (by simp; linarith) m, norm_neg,
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]))
      have hev : ∀ᶠ t : ℝ in atTop, s (-(t : ℂ)) = leftPow (-(t : ℂ)) (-(1 : ℂ) / m) *
          (modelRatio m α β β_log (-(t : ℂ)) (W (-(t : ℂ)))) ^ (-(1 : ℂ) / m) := by
        filter_upwards [eventually_ge_atTop (ρ_ω + 1)] with t ht
        exact (hs_props (negReal_mem_negHalfPlane (by linarith))).2.2.2.2.1
      exact Tendsto.congr' (EventuallyEq.symm hev) (by simpa using hlp_0.mul hη_t)
    have hQ_t : Tendsto (fun t : ℝ ↦ branchQ R γ m ω (s (-(t : ℂ)))) atTop (𝓝 1) := by
      have hQ0 : branchQ R γ m ω 0 = 1 := branchQ_eval_zero hden hfix hderiv ω
      have hQ_an0 : AnalyticAt ℂ (branchQ R γ m ω) 0 := by
        have hfn : branchQ R γ m ω = fun u ↦ ratQuotShift R γ (ω * c₁ * u) :=
          funext fun u ↦ branchQ_apply R γ m ω u
        rw [hfn]; exact (analyticAt_ratQuotShift hden).comp_of_eq
          (analyticAt_const.mul analyticAt_id) (mul_zero _)
      simpa only [Function.comp_def, hQ0] using hQ_an0.continuousAt.tendsto.comp ht_s0
    have hev_q : ∀ t : ℝ, q_ratio (-(t : ℂ)) =
        branchQ R γ m ω (s (-(t : ℂ))) * (s (-(t : ℂ)) / s (-(t : ℂ) + 1)) := fun t ↦ by
      dsimp [q_ratio]; rw [branchQ_apply]; ring
    simpa only [hev_q, mul_one] using hQ_t.mul ht_s_ratio
  have hq_one : q_ratio (-(ρ_ω + 2 : ℝ) : ℂ) = 1 := by
    have hconst_ev : ∀ᶠ t : ℝ in atTop, q_ratio (-(ρ_ω + 2 : ℝ) : ℂ) = q_ratio (-(t : ℂ)) :=
      (eventually_ge_atTop (ρ_ω + 2)).mono fun t ht ↦
        (hq_const (-(t : ℂ)) (negReal_mem_negHalfPlane (by linarith))).symm
    exact (tendsto_nhds_unique hq_lim (tendsto_const_nhds.congr' hconst_ev)).symm
  have hy₀_eq : ∀ z ∈ negHalfPlane (ρ_ω + 1),
      (y₀ (z + 1) : OnePoint ℂ) = MeromorphicFunction.ratFuncEquiv R (y₀ z : OnePoint ℂ) :=
    fun z hz ↦ by
      have hz_hp := negHalfPlane_mono (by linarith : ρ_ω ≤ ρ_ω + 1) hz
      rw [MeromorphicFunction.ratFuncEquiv_apply_coe R (hs_props hz_hp).2.2.2.2.2.2.2]
      simp only [RatFunc.eval, Polynomial.eval₂_id, ← ValueDistribution.evalRatFunc_def]
      congr 1
      have hstep := div_eq_one_iff_eq (hs_ne0 (add_one_mem_negHalfPlane hz)) |>.mp
        ((hq_const z hz).trans hq_one)
      have hmul := mul_ratQuotShift_eq_evalRatFunc hden hfix (hs_props hz_hp).2.2.2.2.2.1
      change ratQuotShift R γ (ω * c₁ * s z) * s z = s (z + 1) at hstep
      dsimp only [y₀]; rw [← hstep]; linear_combination hmul
  obtain ⟨y, hy_half, hy_eq⟩ :=
    exists_meromorphicFunction_autonomous_of_halfPlane R (ρ_ω + 1) hy₀_an hy₀_eq
  refine ⟨ρ_ω, C_η, y, W, hρ_ω, hCη_nn, hy_eq, hW_an, hW_bd, fun z hz ↦ ?_, huniq⟩
  have hz_hp := negHalfPlane_mono (by linarith : ρ_ω ≤ ρ_ω + 1) hz
  have hyz : y z = (y₀ z : OnePoint ℂ) := hy_half z hz
  have hfp : y.finitePart z = y₀ z := MeromorphicFunction.finitePart_of_eq_coe hyz
  have hne_γ : y.finitePart z ≠ γ := by
    rw [hfp]; intro h; have : ω * c₁ * s z = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with hωc | hs0
    · rcases mul_eq_zero.mp hωc with rfl | hc0
      · simp [hm0] at hω
      · exact parabolicScale_ne_zero R γ m hc0
    · exact hs_ne0 hz_hp hs0
  have hpow_eq : -((Nat.factorial (m + 1) : ℂ) /
      ((m : ℂ) * iteratedDeriv (m + 1) (evalRatFunc R) γ)) / (y.finitePart z - γ) ^ m =
      P z + W z := by
    have hc0 : parabolicScale R γ m ^ m ≠ 0 := pow_ne_zero m (parabolicScale_ne_zero R γ m)
    have hPW0 : P z + W z ≠ 0 := (hs_props hz_hp).2.2.2.1
    rw [hfp, ← parabolicScale_pow hm_pos hne]; dsimp only [y₀]
    rw [add_sub_cancel_left, mul_pow, mul_pow, hω, one_mul, hs_pow_m hz_hp]
    change parabolicScale R γ m ^ m / (parabolicScale R γ m ^ m * (P z + W z)⁻¹) = P z + W z
    field_simp [hc0, hPW0]
  exact ⟨(hs_props hz_hp).1, hyz, hyz ▸ OnePoint.coe_ne_infty _, hne_γ, hpow_eq⟩

private lemma taylor_elim_uniqueness {R : RatFunc ℂ} {γ : ℂ} {m : ℕ} (hm : 2 ≤ m)
    (hden : R.denom.eval γ ≠ 0) (hfix : R.eval (RingHom.id ℂ) γ = γ)
    (hderiv : deriv (evalRatFunc R) γ = 1) (ω : ℂ)
    {β' : Fin (m - 1) → ℂ} {β_log' : ℂ} {ρ_B σ : ℝ} (hρ_B : 1 ≤ ρ_B) (hσ : 0 < σ)
    {W' : ℂ → ℂ} {C' E₀ : ℝ} (hE₀ : 1 < E₀) (hW'_bd : ∀ z ∈ negStrip ρ_B σ, ‖W' z‖ ≤ 1)
    (hstep_err : ∀ {z : ℂ}, z ∈ negStrip (ρ_B + 1) σ →
      ‖(W' (z + 1) - W' z) - holModelErr R γ m ω β' β_log' (leftPow z (-(1 : ℂ) / m))‖ ≤
        C' * ‖z‖ ^ (-E₀)) :
    β' = parabolicBeta R γ m ω ∧ β_log' = parabolicBetaLog R γ m ω := by
  have hm0 : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  let Ψ : ℂ → ℂ := holModelErr R γ m ω β' β_log'
  have hΨ_an : AnalyticAt ℂ Ψ 0 := by
    have hfn : Ψ = fun T ↦ holModelPhi R γ m ω β' T - (∑ r : Fin (m - 1), β' r * T ^ (r.1 + 1) *
        powShiftSlope (((m - (r.1 + 1) : ℕ) : ℂ) / m) (T ^ m)) -
        β_log' * Complex.log (1 + T ^ m) := funext fun T ↦ holModelErr_apply R γ m ω β' β_log' T
    have hlog_an : AnalyticAt ℂ (fun T : ℂ ↦ Complex.log (1 + T ^ m)) 0 :=
      (analyticAt_clog (by
        rw [zero_pow hm0, add_zero]; exact Complex.one_mem_slitPlane)).comp_of_eq
        (analyticAt_const.add (analyticAt_id.pow m)) rfl
    have hsum_an : AnalyticAt ℂ (fun T : ℂ ↦ ∑ r : Fin (m - 1), β' r * T ^ (r.1 + 1) *
        powShiftSlope (((m - (r.1 + 1) : ℕ) : ℂ) / m) (T ^ m)) 0 :=
      (Finset.univ : Finset (Fin (m - 1))).analyticAt_fun_sum fun r _ ↦
        (analyticAt_const.mul (analyticAt_id.pow (r.1 + 1))).mul
          ((analyticOnNhd_powShiftSlope _ 0 (mem_ball_self zero_lt_one)).comp_of_eq
            (analyticAt_id.pow m) (by simp [zero_pow hm0]))
    rw [hfn]; exact ((analyticAt_holModelPhi (m := m) hden hfix hderiv ω β').sub hsum_an).sub
      (analyticAt_const.mul hlog_an)
  have hΨ_zero : ∀ d ≤ m, iteratedDeriv d Ψ 0 = 0 := fun d hd ↦ by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      by_cases hd0 : iteratedDeriv d Ψ 0 = 0
      · exact hd0
      · exfalso
        let a : ℂ := iteratedDeriv d Ψ 0 / d.factorial
        have ha_ne : a ≠ 0 := div_ne_zero hd0 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
        have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
        obtain ⟨C_tail, hC_tail⟩ := isBigO_iff.mp
          (analyticAt_sub_term_isBigO hΨ_an fun i hij ↦ ih i hij (hij.le.trans hd))
        obtain ⟨r_tail, hr_tail, hball_tail⟩ := Metric.eventually_nhds_iff.mp hC_tail
        let K_r : ℝ := (1 / r_tail) ^ m; let K_c : ℝ := (2 * max C_tail 0 / ‖a‖ + 1) ^ m
        let M : ℕ := Nat.floor (max (ρ_B + 2) (K_r + K_c + 1)) + 1
        have hM_cast : max (ρ_B + 2) (K_r + K_c + 1) < (M : ℝ) := by
          simpa [M, Nat.cast_add, Nat.cast_one] using
            Nat.lt_floor_add_one (max (ρ_B + 2) (K_r + K_c + 1))
        have hKr_nn : 0 ≤ K_r := by positivity
        have hKc_nn : 0 ≤ K_c := by positivity
        have hM_r : K_r < M := lt_of_le_of_lt (le_trans (by linarith) (le_max_right _ _)) hM_cast
        have hM_c : K_c < M := lt_of_le_of_lt (le_trans (by linarith) (le_max_right _ _)) hM_cast
        let f : ℕ → ℂ := fun k ↦ W' (-(((M + k : ℕ) : ℝ) : ℂ))
        let z_pt : ℕ → ℂ := fun k ↦ -(((M + 1 + k : ℕ) : ℝ) : ℂ)
        let Tk : ℕ → ℂ := fun k ↦ leftPow (z_pt k) (-(1 : ℂ) / m)
        have hM_ge : ρ_B + 2 < M := lt_of_le_of_lt (le_max_left _ _) hM_cast
        have hz_mem_base : ∀ k : ℕ, -(((M + k : ℕ) : ℝ) : ℂ) ∈ negStrip ρ_B σ := fun k ↦
          negReal_mem_negStrip (by push_cast; linarith [show (0 : ℝ) ≤ k by positivity]) hσ
        have hz_mem_step : ∀ k : ℕ, z_pt k ∈ negStrip (ρ_B + 1) σ := fun k ↦
          negReal_mem_negStrip (by push_cast; linarith [show (0 : ℝ) ≤ k by positivity]) hσ
        have hz_next : ∀ k : ℕ, z_pt k + 1 = -(((M + k : ℕ) : ℝ) : ℂ) := fun k ↦ by
          dsimp [z_pt]; push_cast; ring
        have hz_norm : ∀ k : ℕ, ‖z_pt k‖ = (M + 1 + k : ℕ) := fun k ↦ by
          rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hTk_norm : ∀ k : ℕ, ‖Tk k‖ = ((M + 1 + k : ℕ) : ℝ) ^ (-(1 / (m : ℝ))) := fun k ↦ by
          rw [← hz_norm k]; exact norm_leftPow_neg_inv_nat (fun h ↦ by
            have := hz_norm k; rw [h, norm_zero] at this
            linarith [show (0 : ℝ) < ((M + 1 + k : ℕ) : ℝ) by positivity]) m
        have hTk_lt : ∀ k : ℕ, dist (Tk k) 0 < r_tail := fun k ↦ by
          rw [dist_zero_right, hTk_norm]
          have hpos : (0 : ℝ) < (M + 1 + k : ℕ) := by positivity
          have hle : (1 / r_tail) ^ (m : ℝ) < (M + 1 + k : ℕ) := by
            rw [Real.rpow_natCast]; exact lt_of_lt_of_le hM_r (by push_cast; linarith)
          have h1 := Real.rpow_lt_rpow (by positivity) hle (by positivity : (0 : ℝ) < 1 / m)
          rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0),
            Real.rpow_one] at h1
          rw [Real.rpow_neg hpos.le]
          exact inv_lt_of_inv_lt₀ hr_tail (by simpa only [one_div] using h1)
        have hTk_tail : ∀ k : ℕ,
            ‖Ψ (Tk k) - a * (Tk k) ^ d‖ ≤ (‖a‖ / 2) * ‖Tk k‖ ^ d := fun k ↦ by
          have hb := hball_tail (hTk_lt k)
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), pow_succ'] at hb
          have hpos : (0 : ℝ) < (M + 1 + k : ℕ) := by positivity
          have hle : (2 * max C_tail 0 / ‖a‖ + 1) ^ (m : ℝ) < (M + 1 + k : ℕ) := by
            rw [Real.rpow_natCast]; exact lt_of_lt_of_le hM_c (by push_cast; linarith)
          have h1 := Real.rpow_lt_rpow (by positivity) hle (by positivity : (0 : ℝ) < 1 / m)
          rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0),
            Real.rpow_one] at h1
          have hTk_bd : max C_tail 0 * ‖Tk k‖ ≤ ‖a‖ / 2 := by
            rw [hTk_norm, Real.rpow_neg hpos.le, ← one_div]
            have hinv : 1 / ((M + 1 + k : ℕ) : ℝ) ^ (1 / (m : ℝ)) ≤
                ‖a‖ / (2 * max C_tail 0 + ‖a‖) := by
              rw [one_div_le (by positivity) (by positivity), one_div, inv_div, add_div,
                div_self ha_pos.ne']; exact h1.le
            refine (mul_le_mul_of_nonneg_left hinv (le_max_right C_tail 0)).trans ?_
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
            nlinarith [le_max_right C_tail 0]
          exact hb.trans ((mul_le_mul_of_nonneg_right (le_max_left C_tail 0)
            (by positivity)).trans (by
              rw [show max C_tail 0 * (‖Tk k‖ * ‖Tk k‖ ^ d) =
                (max C_tail 0 * ‖Tk k‖) * ‖Tk k‖ ^ d by ring]
              exact mul_le_mul_of_nonneg_right hTk_bd (pow_nonneg (norm_nonneg _) _)))
        let u₀ : ℂ := Complex.exp ((-(Real.pi / (m : ℝ)) : ℝ) * Complex.I)
        have hTk_polar : ∀ k : ℕ, Tk k = ((‖Tk k‖ : ℝ) : ℂ) * u₀ := fun k ↦ by
          have hpos : (0 : ℝ) < (M + 1 + k : ℕ) := by positivity
          change leftPow (-(((M + 1 + k : ℕ) : ℝ) : ℂ)) (-(1 : ℂ) / m) = _
          rw [leftPow_def, leftLog_def, neg_neg, ← Complex.ofReal_log hpos.le,
            show (-(1 : ℂ) / m) * ((Real.log ((M + 1 + k : ℕ) : ℝ) : ℂ) + Complex.I * Real.pi) =
              ((-(1 / (m : ℝ)) * Real.log ((M + 1 + k : ℕ) : ℝ) : ℝ) : ℂ) +
              (((-(Real.pi / (m : ℝ)) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
            Complex.exp_add, ← Complex.ofReal_exp, mul_comm (-(1 / (m : ℝ))),
            ← Real.rpow_def_of_pos hpos, ← hTk_norm k]
        have hsum_err : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ E₀) :=
          (Real.summable_one_div_nat_rpow.mpr hE₀).comp_injective Nat.succ_injective
        let B_err : ℝ := max C' 0 * ∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) ^ E₀
        have hcontra : ∀ N : ℕ,
            ∑ k ∈ Finset.range N, ‖Tk k‖ ^ d ≤ 2 * (2 + B_err) / ‖a‖ := fun N ↦ by
          have hnorm_main : ‖∑ k ∈ Finset.range N, a * Tk k ^ d‖ =
              ‖a‖ * ∑ k ∈ Finset.range N, ‖Tk k‖ ^ d := by
            have hrew : ∑ k ∈ Finset.range N, a * Tk k ^ d =
                (a * u₀ ^ d) * (((∑ k ∈ Finset.range N, ‖Tk k‖ ^ d : ℝ) : ℂ)) := by
              rw [Complex.ofReal_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hterm_eq : Tk k ^ d = ((‖Tk k‖ ^ d : ℝ) : ℂ) * u₀ ^ d :=
                (congrArg (· ^ d) (hTk_polar k)).trans (by rw [mul_pow, Complex.ofReal_pow])
              rw [hterm_eq]; ring
            rw [hrew, norm_mul, norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow,
              mul_one, Complex.norm_real,
              Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)]
          have htel : ‖∑ k ∈ Finset.range N, (W' (z_pt k + 1) - W' (z_pt k))‖ ≤ 2 := by
            rw [show ∑ k ∈ Finset.range N, (W' (z_pt k + 1) - W' (z_pt k)) = f 0 - f N by
              rw [← Finset.sum_range_sub' f N]
              exact Finset.sum_congr rfl fun k _ ↦ by
                dsimp [f]; rw [hz_next k, show M + (k + 1) = M + 1 + k by omega]; rfl]
            linarith [norm_sub_le (f 0) (f N), hW'_bd _ (hz_mem_base 0), hW'_bd _ (hz_mem_base N)]
          have hstep_sum : ‖∑ k ∈ Finset.range N,
              ((W' (z_pt k + 1) - W' (z_pt k)) - Ψ (Tk k))‖ ≤ B_err := by
            refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans (by
              rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
                (hsum_err.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity)
                (le_max_right C' 0)))
            have hle := (hstep_err (hz_mem_step k)).trans
              (mul_le_mul_of_nonneg_right (le_max_left C' 0) (Real.rpow_nonneg (norm_nonneg _) _))
            rw [hz_norm k] at hle
            have hrpow : ((M + 1 + k : ℕ) : ℝ) ^ (-E₀) ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ E₀ := by
              have h := Real.rpow_le_rpow_of_nonpos (z := -E₀)
                (by positivity : (0 : ℝ) < (k + 1 : ℕ))
                (by push_cast; linarith : ((k + 1 : ℕ) : ℝ) ≤ (M + 1 + k : ℕ)) (by linarith)
              rwa [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (k + 1 : ℕ)), ← one_div] at h
            exact hle.trans (mul_le_mul_of_nonneg_left hrpow (le_max_right C' 0))
          have htail_sum : ‖∑ k ∈ Finset.range N, (Ψ (Tk k) - a * Tk k ^ d)‖ ≤
              (‖a‖ / 2) * ∑ k ∈ Finset.range N, ‖Tk k‖ ^ d :=
            (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hTk_tail k).trans_eq
              (Finset.mul_sum _ _ _).symm)
          have hsplit : ∑ k ∈ Finset.range N, a * Tk k ^ d =
              (∑ k ∈ Finset.range N, (W' (z_pt k + 1) - W' (z_pt k))) -
              (∑ k ∈ Finset.range N, ((W' (z_pt k + 1) - W' (z_pt k)) - Ψ (Tk k))) -
              (∑ k ∈ Finset.range N, (Ψ (Tk k) - a * Tk k ^ d)) := by
            simp only [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          have htri : ‖∑ k ∈ Finset.range N, a * Tk k ^ d‖ ≤
              2 + B_err + (‖a‖ / 2) * ∑ k ∈ Finset.range N, ‖Tk k‖ ^ d := by
            rw [hsplit]
            have hns := (norm_sub_le
              ((∑ k ∈ Finset.range N, (W' (z_pt k + 1) - W' (z_pt k))) -
                ∑ k ∈ Finset.range N, ((W' (z_pt k + 1) - W' (z_pt k)) - Ψ (Tk k)))
              (∑ k ∈ Finset.range N, (Ψ (Tk k) - a * Tk k ^ d))).trans
              (add_le_add (norm_sub_le _ _) le_rfl)
            linarith
          rw [hnorm_main] at htri; rw [le_div_iff₀ ha_pos]; linarith
        have hharm_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, 1 / ((k + (M + 1) : ℕ) : ℝ) ≤
            2 * (2 + B_err) / ‖a‖ := fun N ↦ (Finset.sum_le_sum fun k _ ↦ by
          have hpos : (0 : ℝ) < (M + 1 + k : ℕ) := by positivity
          have hr1 := Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (by omega : 1 ≤ M + 1 + k) : (1 : ℝ) ≤ (M + 1 + k : ℕ))
            (by rw [neg_div, neg_le_neg_iff, div_le_one hm_pos]; exact_mod_cast hd :
              (-1 : ℝ) ≤ -(d : ℝ) / m)
          rw [Real.rpow_neg_one, ← one_div] at hr1
          have hrpow_eq : ((M + 1 + k : ℕ) : ℝ) ^ (-(d : ℝ) / m) = ‖Tk k‖ ^ d := by
            rw [hTk_norm k, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; congr 2; ring
          rwa [show k + (M + 1) = M + 1 + k by omega, ← hrpow_eq]).trans (hcontra N)
        exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (M + 1)).mp (by
          simpa [Nat.cast_add] using summable_of_sum_range_le (fun _ ↦ by positivity) hharm_le))
  let P_β : ℂ → ℂ := fun T ↦ ∑ r : Fin (m - 1),
    β' r * (((m - (r.1 + 1) : ℕ) : ℂ) / m) * T ^ (r.1 + 1)
  have hΨ_O : (fun T : ℂ ↦ Ψ T - (holModelPhi R γ m ω β' T - P_β T - β_log' * T ^ m)) =O[𝓝 0]
      fun T ↦ ‖T‖ ^ (m + 1) := by
    refine (holModelErr_tail_isBigO hm β' β_log').neg_left.congr_left fun T ↦ ?_
    have hsum_sub : (∑ r : Fin (m - 1), β' r * T ^ (r.1 + 1) *
        powShiftSlope (((m - (r.1 + 1) : ℕ) : ℂ) / m) (T ^ m)) - P_β T =
        ∑ r : Fin (m - 1), β' r * (T ^ (r.1 + 1) *
          powShiftSlope (((m - (r.1 + 1) : ℕ) : ℂ) / m) (T ^ m) -
          (((m - (r.1 + 1) : ℕ) : ℂ) / m) * T ^ (r.1 + 1)) := by
      dsimp [P_β]; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp [Ψ]; rw [holModelErr_apply]; linear_combination hsum_sub
  have hP_an : AnalyticAt ℂ P_β 0 :=
    (Finset.univ : Finset (Fin (m - 1))).analyticAt_fun_sum fun r _ ↦
      analyticAt_const.mul (analyticAt_id.pow (r.1 + 1))
  have hM_an : AnalyticAt ℂ (fun T : ℂ ↦ holModelPhi R γ m ω β' T - P_β T - β_log' * T ^ m) 0 :=
    ((analyticAt_holModelPhi (m := m) hden hfix hderiv ω β').sub hP_an).sub
      (analyticAt_const.mul (analyticAt_id.pow m))
  have hderiv_zero : ∀ j ≤ m, iteratedDeriv j (holModelPhi R γ m ω β') 0 =
      iteratedDeriv j P_β 0 + β_log' * iteratedDeriv j (fun T : ℂ ↦ T ^ m) 0 := fun j hj ↦ by
    have hPhi_an := analyticAt_holModelPhi (m := m) hden hfix hderiv ω β'
    have hcdm : AnalyticAt ℂ (fun T : ℂ ↦ T ^ m) 0 := analyticAt_id.pow m
    have heq := iteratedDeriv_eq_of_sub_isBigO hΨ_an hM_an hΨ_O j (Nat.lt_succ_of_le hj)
    have hsub1 := iteratedDeriv_fun_sub (f := fun T ↦ holModelPhi R γ m ω β' T - P_β T)
      (g := fun T : ℂ ↦ β_log' * T ^ m)
      (hPhi_an.sub hP_an).contDiffAt (analyticAt_const.mul hcdm).contDiffAt (x := 0) (n := j)
    have hsub2 := iteratedDeriv_fun_sub hPhi_an.contDiffAt hP_an.contDiffAt (x := 0) (n := j)
    have hmul := iteratedDeriv_const_mul β_log' hcdm.contDiffAt (x := 0) (n := j)
    rw [hΨ_zero j hj, hsub1, hsub2, hmul] at heq; linear_combination -heq
  have hP_deriv : ∀ j : ℕ, iteratedDeriv j P_β 0 = ∑ r : Fin (m - 1),
      β' r * (((m - (r.1 + 1) : ℕ) : ℂ) / m) * (iteratedDeriv j (fun T : ℂ ↦ T ^ (r.1 + 1)) 0) :=
    fun j ↦ by
      rw [iteratedDeriv_fun_sum fun r _ ↦
        (analyticAt_const.mul (analyticAt_id.pow (r.1 + 1))).contDiffAt]
      exact Finset.sum_congr rfl fun r _ ↦
        iteratedDeriv_const_mul (β' r * (((m - (r.1 + 1) : ℕ) : ℂ) / m))
          (analyticAt_id.pow (r.1 + 1)).contDiffAt
  have hpow0 : ∀ a j : ℕ, a ≠ j → iteratedDeriv j (fun T : ℂ ↦ T ^ a) 0 = 0 := fun a j hne ↦ by
    rw [iteratedDeriv_pow]; rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [Nat.descFactorial_of_lt hlt]
    · simp [zero_pow (by omega : a - j ≠ 0)]
  have hβ_prefix : ∀ k : ℕ, k ≤ m - 1 → ∀ r : Fin (m - 1), r.1 < k →
      β' r = parabolicBeta R γ m ω r := fun k hk ↦ by
    induction k with
    | zero => intro r hr; omega
    | succ k ih =>
      intro r hr
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr_lt | hr_eq
      · exact ih (by omega) r hr_lt
      · have hphi_eq := iteratedDeriv_eq_of_sub_isBigO
          (analyticAt_holModelPhi (m := m) hden hfix hderiv ω β')
          (analyticAt_holModelPhi (m := m) hden hfix hderiv ω (parabolicBeta R γ m ω))
          (holModelPhi_sub_isBigO hden hfix hderiv ω fun j hj ↦ ih (by omega) j hj)
          (r.1 + 1) (by omega)
        have hd_m := hderiv_zero (r.1 + 1) (by omega)
        rw [hphi_eq, hpow0 m (r.1 + 1) (by omega), mul_zero, add_zero, hP_deriv,
          Finset.sum_eq_single r
            (fun j _ hjn ↦ by
              rw [hpow0 (j.1 + 1) (r.1 + 1) (fun h ↦ hjn (Fin.ext (by omega))), mul_zero])
            (fun h ↦ absurd (Finset.mem_univ _) h),
          iteratedDeriv_pow, Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self] at hd_m
        have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
        have hnum : ((m - (r.1 + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := r.2; omega)
        have hfac : ((r.1 + 1).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hPhi_val : iteratedDeriv (r.1 + 1) (holModelPhi R γ m ω (parabolicBeta R γ m ω)) 0 =
            ((r.1 + 1).factorial : ℂ) *
              ((((m - (r.1 + 1) : ℕ) : ℂ) / m) * parabolicBeta R γ m ω r) := by
          rw [parabolicBeta_eq_holModelPhi_deriv hm hden hfix hderiv ω r]; field_simp [hfac]
        rw [hPhi_val] at hd_m
        exact mul_left_cancel₀ (mul_ne_zero hfac (div_ne_zero hnum hmC))
          (by linear_combination -hd_m :
            ((r.1 + 1).factorial : ℂ) * (((m - (r.1 + 1) : ℕ) : ℂ) / m) * β' r =
            ((r.1 + 1).factorial : ℂ) * (((m - (r.1 + 1) : ℕ) : ℂ) / m) *
              parabolicBeta R γ m ω r)
  have hβ_eq : β' = parabolicBeta R γ m ω := funext fun r ↦ hβ_prefix (m - 1) le_rfl r r.2
  refine ⟨hβ_eq, ?_⟩
  have hdm := hderiv_zero m le_rfl
  rw [hβ_eq, hP_deriv, Finset.sum_eq_zero fun r _ ↦ by
    rw [hpow0 (r.1 + 1) m (by have := r.2; omega), mul_zero], zero_add,
    iteratedDeriv_pow, Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self] at hdm
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [show iteratedDeriv m (holModelPhi R γ m ω (parabolicBeta R γ m ω)) 0 =
      (m.factorial : ℂ) * parabolicBetaLog R γ m ω by
      rw [parabolicBetaLog_def, mul_div_cancel₀ _ hfac]] at hdm
  exact mul_left_cancel₀ hfac (by linear_combination -hdm)

/-- Repaired high-multiplicity parabolic fixed-point theorem: for a rational function
$R \in \mathbb{C}(X)$ with a finite fixed point $\gamma$ satisfying $R'(\gamma) = 1$,
$R^{(j)}(\gamma) = 0$ for $2 \le j \le m$, and $R^{(m+1)}(\gamma) \neq 0$ ($m \ge 2$), together
with $\alpha \in \mathbb{C}$, $\delta \in (0, 1/m)$, and $\sigma > 0$, there exist $\rho > 0$
and exactly $m$ global meromorphic solutions $y$ of $y(z+1) = R(y(z))$, indexed by the $m$-th
roots of unity $\omega^m = 1$, each with fractional-power and logarithmic asymptotic expansion
$$-\frac{(m+1)!}{m R^{(m+1)}(\gamma)} \cdot \frac{1}{(y(z) - \gamma)^m}
  = z + \alpha + \sum_{r=0}^{m-2} \beta_r(\omega)\, z^{(m-(r+1))/m}
    + \beta_{\log}(\omega)\log z + W(z)$$
with $\|W(z)\| \le \|z\|^{-1/m + \delta}$ on the half-plane `negHalfPlane ρ` and unique
exhaustiveness on any left half-strip `negStrip ρ' σ`. -/
theorem th2_1_m_ge_two {R : RatFunc ℂ} {γ : ℂ} {m : ℕ} (hm : 2 ≤ m)
    (hden : R.denom.eval γ ≠ 0) (hfix : R.eval (RingHom.id ℂ) γ = γ)
    (hderiv : deriv (ValueDistribution.evalRatFunc R) γ = 1)
    (hzero : ∀ j ∈ Finset.Icc 2 m, iteratedDeriv j (ValueDistribution.evalRatFunc R) γ = 0)
    (hne : iteratedDeriv (m + 1) (ValueDistribution.evalRatFunc R) γ ≠ 0)
    (α : ℂ) {δ : ℝ} (hδ0 : 0 < δ) (hδm : δ < 1 / (m : ℝ)) {σ : ℝ} (hσ : 0 < σ) :
    ∃ ρ > (0 : ℝ), ∃ S : Finset (TauCeti.RiemannSurface.MeromorphicFunction ℂ),
      S.card = m ∧
      (∀ y ∈ S,
        (∀ z : ℂ, y (z + 1) =
          TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (y z)) ∧
        ∃ ω : ℂ, ω ^ m = 1 ∧ ∃ W : ℂ → ℂ, AnalyticOnNhd ℂ W (negHalfPlane ρ) ∧
          ∀ z ∈ negHalfPlane ρ,
            ‖W z‖ ≤ ‖z‖ ^ (-(1 / (m : ℝ)) + δ) ∧ y z ≠ ∞ ∧ y.finitePart z ≠ γ ∧
            -((Nat.factorial (m + 1) : ℂ) /
                ((m : ℂ) * iteratedDeriv (m + 1) (ValueDistribution.evalRatFunc R) γ)) /
                (y.finitePart z - γ) ^ m =
              parabolicModelPoly m α (parabolicBeta R γ m ω) (parabolicBetaLog R γ m ω) z +
                W z ∧
            ∃ u₀ : ℂ, u₀ = leftPow (parabolicModelPoly m α (parabolicBeta R γ m ω)
              (parabolicBetaLog R γ m ω) z + W z) (-(1 : ℂ) / m) ∧
              y z = ((γ + ω * parabolicScale R γ m * u₀ : ℂ) : OnePoint ℂ)) ∧
      (∀ y : TauCeti.RiemannSurface.MeromorphicFunction ℂ,
        y ∈ S ↔
        (∀ z : ℂ, y (z + 1) =
          TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (y z)) ∧
        ∃ ρ' ≥ ρ, ∃ β : Fin (m - 1) → ℂ, ∃ β_log : ℂ,
          ∃ W : ℂ → ℂ, ContinuousOn W (negStrip ρ' σ) ∧
            ∀ z ∈ negStrip ρ' σ,
              ‖W z‖ ≤ ‖z‖ ^ (-(1 / (m : ℝ)) + δ) ∧ y z ≠ ∞ ∧ y.finitePart z ≠ γ ∧
              -((Nat.factorial (m + 1) : ℂ) /
                  ((m : ℂ) * iteratedDeriv (m + 1) (ValueDistribution.evalRatFunc R) γ)) /
                  (y.finitePart z - γ) ^ m =
                parabolicModelPoly m α β β_log z + W z) := by
  classical
  have hm0 : m ≠ 0 := by omega
  have hm_pos : 0 < m := by omega
  have h1m_pos : (0 : ℝ) < 1 / m := by positivity
  let c₁ := parabolicScale R γ m
  have hc₁ : c₁ ≠ 0 := parabolicScale_ne_zero R γ m
  have hbranch_raw : ∀ ω : ℂ, ∃ (ρ_ω C_η : ℝ) (y : MeromorphicFunction ℂ) (W : ℂ → ℂ),
      ω ^ m = 1 → BranchSolSpec R γ m α δ ρ_ω C_η ω y W := fun ω ↦ by
    by_cases hω : ω ^ m = 1
    · obtain ⟨ρ_ω, C_η, y, W, hsp⟩ :=
        exists_branch_meromorphic_solution hm hden hfix hderiv hzero hne α hδ0 hδm hω
      exact ⟨ρ_ω, C_η, y, W, fun _ ↦ hsp⟩
    · exact ⟨4, 0, 0, fun _ ↦ 0, fun h ↦ absurd h hω⟩
  choose ρ_fn C_fn y_fn W_fn h_spec using hbranch_raw
  have hrm_ne : (rootsM m).Nonempty := ⟨1, (mem_rootsM_iff hm_pos).mpr (one_pow m)⟩
  let ρ : ℝ := (rootsM m).sup' hrm_ne ρ_fn + 1
  have hρ_le : ∀ {ω : ℂ}, ω ^ m = 1 → ρ_fn ω + 1 ≤ ρ := fun {ω} hω ↦
    add_le_add_left (Finset.le_sup' ρ_fn ((mem_rootsM_iff hm_pos).mpr hω)) 1
  have hρ_ge5 : 5 ≤ ρ := by linarith [hρ_le (one_pow m), (h_spec 1 (one_pow m)).1]
  have h_inj : Set.InjOn y_fn ↑(rootsM m) := fun ω₁ hω₁ ω₂ hω₂ heq ↦ by
    have hω₁' := mem_rootsM_pow hm_pos hω₁; have hω₂' := mem_rootsM_pow hm_pos hω₂
    have hlim_ratio : ∀ (ω : ℂ) (hω : ω ^ m = 1),
        Tendsto (fun t : ℝ ↦ ((y_fn ω).finitePart (-(t : ℂ)) - γ) /
          (c₁ * leftPow (-(t : ℂ)) (-(1 : ℂ) / m))) atTop (𝓝 ω) := fun ω hω ↦ by
      have hsp := h_spec ω hω
      have hη_t : Tendsto (fun t : ℝ ↦ (modelRatio m α (parabolicBeta R γ m ω)
          (parabolicBetaLog R γ m ω) (-(t : ℂ)) (W_fn ω (-(t : ℂ)))) ^ (-(1 : ℂ) / m))
          atTop (𝓝 1) :=
        tendsto_cpow_of_norm_sub_one_le hm_pos (R₀ := ρ_fn ω + 2) (C := C_fn ω) fun t ht ↦ by
          have h1 := (hsp.2.2.2.2.2.1 (-(t : ℂ)) (negReal_mem_negHalfPlane (by linarith))).1
          rwa [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith [hsp.1])] at h1
      obtain ⟨R₂, _, hb₂⟩ :=
        exists_ge_rpow_neg_le h1m_pos (by norm_num : (0 : ℝ) < 1 / 2) (C_fn ω)
      let R₁ := max (ρ_fn ω + 2) R₂
      have hev : ∀ᶠ t : ℝ in atTop,
          ((y_fn ω).finitePart (-(t : ℂ)) - γ) / (c₁ * leftPow (-(t : ℂ)) (-(1 : ℂ) / m)) =
            ω * (modelRatio m α (parabolicBeta R γ m ω)
              (parabolicBetaLog R γ m ω) (-(t : ℂ)) (W_fn ω (-(t : ℂ)))) ^ (-(1 : ℂ) / m) := by
        filter_upwards [eventually_ge_atTop (max R₁ 1)] with t ht
        have hmem1 := negReal_mem_negHalfPlane
          (by linarith [le_max_left (ρ_fn ω + 2) R₂, le_max_left R₁ 1] : ρ_fn ω + 1 < t)
        have hfp : (y_fn ω).finitePart (-(t : ℂ)) = γ + ω * c₁ *
            leftPow (parabolicModelPoly m α (parabolicBeta R γ m ω)
              (parabolicBetaLog R γ m ω) (-(t : ℂ)) + W_fn ω (-(t : ℂ))) (-(1 : ℂ) / m) :=
          MeromorphicFunction.finitePart_of_eq_coe (hsp.2.2.2.2.2.1 (-(t : ℂ)) hmem1).2.1
        have hzt_re : (-(t : ℂ)).re < 0 := by simp; linarith [le_max_right R₁ 1]
        have hzt0 : (-(t : ℂ)) ≠ 0 := by intro h; simp [h] at hzt_re
        have hη_re : 0 < (modelRatio m α (parabolicBeta R γ m ω) (parabolicBetaLog R γ m ω)
            (-(t : ℂ)) (W_fn ω (-(t : ℂ)))).re := by
          have hnt : ‖(-(t : ℂ))‖ = t := by
            rw [norm_neg, Complex.norm_real,
              Real.norm_of_nonneg (by linarith [le_max_right R₁ 1])]
          have hsub1 := (hsp.2.2.2.2.2.1 (-(t : ℂ)) hmem1).1; rw [hnt] at hsub1
          have hbR₁ := hb₂ t (le_trans (le_max_right _ _) (le_trans (le_max_left R₁ 1) ht))
          have habs := (Complex.abs_re_le_norm (modelRatio m α (parabolicBeta R γ m ω)
            (parabolicBetaLog R γ m ω) (-(t : ℂ)) (W_fn ω (-(t : ℂ))) - 1)).trans
            (hsub1.trans hbR₁)
          rw [Complex.sub_re, Complex.one_re] at habs; linarith [(abs_le.mp habs).1]
        rw [hfp, add_sub_cancel_left, ← mul_modelRatio_eq hm0 α _ _ hzt0 (W_fn ω (-(t : ℂ))),
          leftPow_mul_of_re_neg_re_pos hzt_re hη_re]
        rw [show ω * c₁ * (leftPow (-(t : ℂ)) (-(1 : ℂ) / m) *
              modelRatio m α (parabolicBeta R γ m ω) (parabolicBetaLog R γ m ω)
                (-(t : ℂ)) (W_fn ω (-(t : ℂ))) ^ (-(1 : ℂ) / m)) =
            (c₁ * leftPow (-(t : ℂ)) (-(1 : ℂ) / m)) *
              (ω * modelRatio m α (parabolicBeta R γ m ω) (parabolicBetaLog R γ m ω)
                (-(t : ℂ)) (W_fn ω (-(t : ℂ))) ^ (-(1 : ℂ) / m)) by ring]
        exact mul_div_cancel_left₀ _ (mul_ne_zero hc₁ (leftPow_ne_zero _ _))
      exact Tendsto.congr' (EventuallyEq.symm hev) (by simpa using hη_t.const_mul ω)
    exact tendsto_nhds_unique (hlim_ratio ω₁ hω₁') (heq ▸ hlim_ratio ω₂ hω₂')
  let S : Finset (MeromorphicFunction ℂ) := (rootsM m).image y_fn
  refine ⟨ρ, by linarith, S, (Finset.card_image_of_injOn h_inj).trans (card_rootsM hm_pos),
    fun y hyS ↦ ?_, fun y ↦ ?_⟩
  · rw [Finset.mem_image] at hyS; obtain ⟨ω, hω, rfl⟩ := hyS
    have hω' := mem_rootsM_pow hm_pos hω; have hsp := h_spec ω hω'
    have hsub : negHalfPlane ρ ⊆ negHalfPlane (ρ_fn ω + 1) := negHalfPlane_mono (hρ_le hω')
    have hsub0 : negHalfPlane ρ ⊆ negHalfPlane (ρ_fn ω) :=
      hsub.trans (negHalfPlane_mono (by linarith))
    refine ⟨hsp.2.2.1, ω, hω', W_fn ω, hsp.2.2.2.1.mono hsub0, fun z hz ↦ ?_⟩
    have hhh := hsp.2.2.2.2.2.1 z (hsub hz)
    exact ⟨hsp.2.2.2.2.1 z (hsub0 hz), hhh.2.2.1, hhh.2.2.2.1, hhh.2.2.2.2, _, rfl, hhh.2.1⟩
  · constructor
    · intro hyS; rw [Finset.mem_image] at hyS; obtain ⟨ω, hω, rfl⟩ := hyS
      have hω' := mem_rootsM_pow hm_pos hω; have hsp := h_spec ω hω'
      have hsub : negStrip ρ σ ⊆ negHalfPlane (ρ_fn ω + 1) :=
        negStrip_subset_negHalfPlane.trans (negHalfPlane_mono (hρ_le hω'))
      have hsub0 : negStrip ρ σ ⊆ negHalfPlane (ρ_fn ω) :=
        hsub.trans (negHalfPlane_mono (by linarith))
      refine ⟨hsp.2.2.1, ρ, le_rfl, parabolicBeta R γ m ω, parabolicBetaLog R γ m ω,
        W_fn ω, (hsp.2.2.2.1.mono hsub0).continuousOn, fun z hz ↦ ?_⟩
      have hhh := hsp.2.2.2.2.2.1 z (hsub hz)
      exact ⟨hsp.2.2.2.2.1 z (hsub0 hz), hhh.2.2.1, hhh.2.2.2.1, hhh.2.2.2.2⟩
    · rintro ⟨hy_eq, ρ', hρ', β', β_log', W', _, hW'⟩
      let P' := parabolicModelPoly m α β' β_log'
      let s' : ℂ → ℂ := fun z ↦ leftPow (P' z + W' z) (-(1 : ℂ) / m)
      have hy_anOn : AnalyticOnNhd ℂ y.finitePart (negStrip ρ' σ) :=
        DifferentiableOn.analyticOnNhd
          (fun z hz ↦ (mdifferentiableAt_iff_differentiableAt.mp
            (y.mdifferentiableAt_finitePart (hW' z hz).2.1)).differentiableWithinAt)
          (isOpen_negStrip ρ' σ)
      have hW'_an_p : AnalyticOnNhd ℂ W' (negStrip ρ' σ) := fun z₀ hz₀ ↦ by
        have hz_re : z₀.re < 0 := by rw [mem_negStrip_iff] at hz₀; linarith [hρ', hρ_ge5]
        have hdiv_an : AnalyticAt ℂ (fun z ↦ -((Nat.factorial (m + 1) : ℂ) /
            ((m : ℂ) * iteratedDeriv (m + 1) (evalRatFunc R) γ)) /
            (y.finitePart z - γ) ^ m - parabolicModelPoly m α β' β_log' z) z₀ :=
          (analyticAt_const.div (((hy_anOn z₀ hz₀).sub analyticAt_const).pow m)
            (pow_ne_zero m (sub_ne_zero.mpr (hW' z₀ hz₀).2.2.1))).sub
            (analyticAt_parabolicModelPoly m α β' β_log' hz_re)
        exact hdiv_an.congr (Filter.eventually_of_mem ((isOpen_negStrip ρ' σ).mem_nhds hz₀)
          fun z hz ↦ by linear_combination (hW' z hz).2.2.2)
      obtain ⟨ρ_bd0, hρ_bd0_ge4, _, _, _, _, _, _, hbounds0⟩ :=
        exists_modelRatio_bounds hm hden hfix hderiv α hδ0 hδm (1 : ℂ) β' β_log'
      let ρ_B0 : ℝ := max ρ' (ρ_bd0 + 1)
      have hρ_B0_ge : ρ' ≤ ρ_B0 := le_max_left _ _
      have hρ_B0_bd : ρ_bd0 + 1 ≤ ρ_B0 := le_max_right _ _
      let U₀ : Set ℂ := negStrip ρ_B0 σ
      have hW'_bd0 : ∀ z ∈ U₀, ‖W' z‖ ≤ 1 := fun z hz ↦ by
        have hgt := norm_gt_of_mem_negHalfPlane (by linarith : 0 ≤ ρ_B0)
          (negStrip_subset_negHalfPlane hz)
        exact (hW' z (negStrip_mono hρ_B0_ge le_rfl hz)).1.trans
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
      have hpt0 : ∀ z ∈ U₀, -(P' z + W' z) ∈ Complex.slitPlane ∧ P' z + W' z ≠ 0 :=
        fun z hz ↦ by
          have hz_re : z.re < -ρ_bd0 := by rw [mem_negStrip_iff] at hz; linarith [hz.1]
          have hp := (hbounds0 hz_re).1 (by linarith [hW'_bd0 z hz])
          exact ⟨hp.2.2.1, hp.2.2.2.1⟩
      have hs'_an0 : AnalyticOnNhd ℂ s' U₀ := fun z hz ↦ by
        have hz_re : z.re < 0 := by rw [mem_negStrip_iff] at hz; linarith [hρ_bd0_ge4, hρ_B0_bd]
        exact (analyticAt_leftPow_of_neg_mem_slitPlane (hpt0 z hz).1
          (-(1 : ℂ) / m)).comp_of_eq
          ((analyticAt_parabolicModelPoly m α β' β_log' hz_re).add
            (hW'_an_p z (negStrip_mono hρ_B0_ge le_rfl hz))) rfl
      let q : ℂ → ℂ := fun z ↦ (y.finitePart z - γ) / (c₁ * s' z)
      have hq_cont : ContinuousOn q U₀ := fun z hz ↦
        (((hy_anOn z (negStrip_mono hρ_B0_ge le_rfl hz)).continuousAt.sub
          continuousAt_const).div
          (continuousAt_const.mul (hs'_an0 z hz).continuousAt)
          (mul_ne_zero hc₁ (leftPow_ne_zero _ _))).continuousWithinAt
      have hq_pow : ∀ z ∈ U₀, q z ^ m = 1 := fun z hz ↦ by
        have hmem_p := negStrip_mono hρ_B0_ge le_rfl hz
        have hPW_ne : P' z + W' z ≠ 0 := (hpt0 z hz).2
        have hs'_pow : s' z ^ m = (P' z + W' z)⁻¹ := leftPow_neg_inv_nat_pow hPW_ne hm0
        have hrel := (hW' z hmem_p).2.2.2
        rw [← parabolicScale_pow hm_pos hne] at hrel
        have hyγ_m : (y.finitePart z - γ) ^ m ≠ 0 :=
          pow_ne_zero m (sub_ne_zero.mpr (hW' z hmem_p).2.2.1)
        have hmul : (y.finitePart z - γ) ^ m * (P' z + W' z) = c₁ ^ m :=
          (mul_comm _ _).trans ((div_eq_iff hyγ_m).mp hrel).symm
        dsimp [q]
        rw [div_pow, mul_pow, hs'_pow, div_eq_one_iff_eq
          (mul_ne_zero (pow_ne_zero m hc₁) (inv_ne_zero hPW_ne))]
        exact (eq_mul_inv_iff_mul_eq₀ hPW_ne).mpr hmul
      obtain ⟨z₀, hz₀⟩ := nonempty_negStrip (ρ := ρ_B0) hσ
      obtain ⟨hω_mem, hq_const⟩ := eq_const_of_pow_eq_one_on_isPreconnected
        (isPreconnected_negStrip ρ_B0 σ) hm_pos hq_cont hq_pow hz₀
      obtain ⟨ω, hω, hq_const'⟩ : ∃ ω : ℂ, ω ^ m = 1 ∧ ∀ z ∈ U₀, q z = ω :=
        ⟨q z₀, mem_rootsM_pow hm_pos hω_mem, hq_const⟩
      have hsp := h_spec ω hω
      obtain ⟨ρ_bd, hρ_bd_ge4, _, _, C_diff', _, _, _, hbounds'⟩ :=
        exists_modelRatio_bounds hm hden hfix hderiv α hδ0 hδm ω β' β_log'
      let ρ_B : ℝ := max (max ρ_B0 (ρ_fn ω + 1)) (ρ_bd + 2)
      have hρ_B_0 : ρ_B0 ≤ ρ_B := le_trans (le_max_left _ _) (le_max_left _ _)
      have hρ_B_ge : ρ' ≤ ρ_B := le_trans hρ_B0_ge hρ_B_0
      have hρ_B_ω : ρ_fn ω + 1 ≤ ρ_B := le_trans (le_max_right _ _) (le_max_left _ _)
      have hρ_B_bd : ρ_bd + 2 ≤ ρ_B := le_max_right _ _
      have hW'_an : AnalyticOnNhd ℂ W' (negStrip ρ_B σ) :=
        hW'_an_p.mono (negStrip_mono hρ_B_ge le_rfl)
      have hW'_bd1 : ∀ z ∈ negStrip ρ_B σ, ‖W' z‖ ≤ 1 := fun z hz ↦
        hW'_bd0 z (negStrip_mono hρ_B_0 le_rfl hz)
      have hy_s' : ∀ z ∈ negStrip ρ_B σ, y.finitePart z = γ + ω * c₁ * s' z := fun z hz ↦ by
        have hqz : (y.finitePart z - γ) / (c₁ * s' z) = ω :=
          hq_const' z (negStrip_mono hρ_B_0 le_rfl hz)
        have hden0 : c₁ * s' z ≠ 0 := mul_ne_zero hc₁ (leftPow_ne_zero _ _)
        exact sub_eq_zero.mp (by linear_combination (div_eq_iff hden0).mp hqz)
      have hstep_W' : ∀ z ∈ negStrip (ρ_B + 1) σ,
          W' (z + 1) - W' z = s' z * branchH R γ m ω (s' z) - (P' (z + 1) - P' z - 1) :=
        fun z hz ↦ by
          have hz_B : z ∈ negStrip ρ_B σ := negStrip_mono (by linarith) le_rfl hz
          have hz1_B := add_one_mem_negStrip hz
          have hz_re : z.re < -ρ_bd := by rw [mem_negStrip_iff] at hz; linarith [hz.1]
          have hz_pt := (hbounds' hz_re).1 (by linarith [hW'_bd1 z hz_B])
          have hmem_p := negStrip_mono hρ_B_ge le_rfl hz_B
          have hmem1_p := negStrip_mono hρ_B_ge le_rfl hz1_B
          have hy_step := hy_eq z
          rw [(MeromorphicFunction.coe_finitePart (hW' (z + 1) hmem1_p).2.1).symm,
            (MeromorphicFunction.coe_finitePart (hW' z hmem_p).2.1).symm, hy_s' z hz_B,
            MeromorphicFunction.ratFuncEquiv_apply_coe R hz_pt.2.2.2.2.2.2.2.1] at hy_step
          have heval_eq : y.finitePart (z + 1) - γ = evalRatFunc R (γ + ω * c₁ * s' z) - γ := by
            have h1 := OnePoint.coe_injective hy_step
            simp only [RatFunc.eval, Polynomial.eval₂_id,
              ← ValueDistribution.evalRatFunc_def] at h1
            linear_combination h1
          have hy_next : y.finitePart (z + 1) - γ = ω * c₁ * s' z * branchQ R γ m ω (s' z) := by
            rw [branchQ_apply, mul_ratQuotShift_eq_evalRatFunc hden hfix hz_pt.2.2.2.2.2.1,
              heval_eq]
          have hPW_next : P' (z + 1) + W' (z + 1) =
              -((Nat.factorial (m + 1) : ℂ) /
                ((m : ℂ) * iteratedDeriv (m + 1) (evalRatFunc R) γ)) /
                (y.finitePart (z + 1) - γ) ^ m := (hW' (z + 1) hmem1_p).2.2.2.symm
          have hs_pow : s' z ^ m = (P' z + W' z)⁻¹ := leftPow_neg_inv_nat_pow hz_pt.2.2.2.1 hm0
          have hPW_ne : P' z + W' z ≠ 0 := hz_pt.2.2.2.1
          have hPW_eq : P' (z + 1) + W' (z + 1) =
              (P' z + W' z) * (branchQ R γ m ω (s' z) ^ m)⁻¹ := by
            rw [hPW_next, hy_next, mul_pow, mul_pow, mul_pow, hω, one_mul,
              parabolicScale_pow hm_pos hne, hs_pow, ← parabolicScale_pow hm_pos hne]
            have hQ0 : branchQ R γ m ω (s' z) ≠ 0 := hz_pt.2.2.2.2.2.2.1
            have hc0 : parabolicScale R γ m ^ m ≠ 0 := pow_ne_zero m hc₁
            change parabolicScale R γ m ^ m /
              (parabolicScale R γ m ^ m * (P' z + W' z)⁻¹ * branchQ R γ m ω (s' z) ^ m) = _
            field_simp [hc0, hPW_ne, hQ0]
          rw [branchQ_inv_pow_eq_add_mul_branchH hm hden hfix hderiv hzero hne hω (s' z),
            mul_add, mul_add, mul_one, show (P' z + W' z) * s' z ^ m = 1 by
              rw [hs_pow, mul_inv_cancel₀ hPW_ne],
            show (P' z + W' z) * (s' z ^ (m + 1) * branchH R γ m ω (s' z)) =
              s' z * branchH R γ m ω (s' z) by
              rw [pow_succ, show (P' z + W' z) * ((s' z ^ m * s' z) * branchH R γ m ω (s' z)) =
                ((P' z + W' z) * s' z ^ m) * (s' z * branchH R γ m ω (s' z)) by ring,
                hs_pow, mul_inv_cancel₀ hPW_ne, one_mul]] at hPW_eq
          linear_combination hPW_eq
      have hE₀_gt1 : (1 : ℝ) < 1 + 1 / (m : ℝ) - δ / 2 := by linarith
      obtain ⟨C_hol, hChol_ev⟩ := isBigO_iff.mp (branchHolError_isBigO hm hden hfix hderiv ω)
      obtain ⟨r_hol, hr_hol, _⟩ := Metric.eventually_nhds_iff.mp hChol_ev
      obtain ⟨R_hol, hR_hol_ge4, _⟩ := exists_ge_rpow_neg_le h1m_pos (half_pos hr_hol) 1
      let ρ_T : ℝ := max ρ_B R_hol
      have hstep_err : ∀ {z : ℂ}, z ∈ negStrip (ρ_T + 1) σ →
          ‖(W' (z + 1) - W' z) - holModelErr R γ m ω β' β_log' (leftPow z (-(1 : ℂ) / m))‖ ≤
            C_diff' * ‖z‖ ^ (-(1 + 1 / (m : ℝ) - δ / 2)) := fun {z} hz ↦ by
        have hz_B1 : z ∈ negStrip (ρ_B + 1) σ :=
          negStrip_mono (by linarith [le_max_left ρ_B R_hol]) le_rfl hz
        have hz_B : z ∈ negStrip ρ_B σ := negStrip_mono (by linarith) le_rfl hz_B1
        have hz_re : z.re < -ρ_bd := by rw [mem_negStrip_iff] at hz_B; linarith [hz_B.1]
        have hdiff_bd := ((hbounds' hz_re).1 (by linarith [hW'_bd1 z hz_B])).2.2.2.2.2.2.2.2.2
        have hshift := parabolicModelPoly_shift hm0 α β' β_log' (by linarith [hsp.1])
        rw [hstep_W' z hz_B1, show s' z * branchH R γ m ω (s' z) - (P' (z + 1) - P' z - 1) -
            holModelErr R γ m ω β' β_log' (leftPow z (-(1 : ℂ) / m)) =
            s' z * branchH R γ m ω (s' z) -
              holModelPhi R γ m ω β' (leftPow z (-(1 : ℂ) / m)) by
          dsimp [P']; rw [holModelErr_apply, holModelPhi_apply]; linear_combination -hshift]
        exact hdiff_bd
      obtain ⟨hβ_eq, hblog_eq⟩ := taylor_elim_uniqueness hm hden hfix hderiv ω
        (by linarith [hR_hol_ge4, le_max_right ρ_B R_hol] : 1 ≤ ρ_T) hσ hE₀_gt1
        (fun z hz ↦ hW'_bd1 z (negStrip_mono (le_max_left _ _) le_rfl hz)) hstep_err
      subst hβ_eq; subst hblog_eq
      let U : Set ℂ := negStrip ρ_B σ
      have hU_open : IsOpen U := isOpen_negStrip ρ_B σ
      have hU_sub : U ⊆ negHalfPlane (ρ_fn ω) :=
        negStrip_subset_negHalfPlane.trans (negHalfPlane_mono (by linarith))
      have hU_shift : ∀ z ∈ U, z - 1 ∈ U := fun z hz ↦ by
        simpa only [Nat.cast_one] using sub_nat_mem_negStrip hz 1
      have hW'_tel : ∀ z ∈ U, W' z = ∑' n : ℕ,
          branchStepError R γ m α ω (z - (n + 1 : ℕ)) (W' (z - (n + 1 : ℕ))) := fun z hz ↦ by
        have hstep_b : ∀ k : ℕ, W' z - W' (z - (k : ℕ)) = ∑ n ∈ Finset.range k,
            branchStepError R γ m α ω (z - (n + 1 : ℕ)) (W' (z - (n + 1 : ℕ))) := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih =>
            have hzk : z - (k + 1 : ℕ) ∈ negStrip (ρ_B + 1) σ := by
              rw [mem_negStrip_iff] at hz ⊢
              simp only [Complex.sub_re, Complex.natCast_re, Complex.sub_im, Complex.natCast_im,
                sub_zero]
              exact ⟨by push_cast; linarith [hz.1, show (0 : ℝ) ≤ k by positivity], hz.2⟩
            rw [Finset.sum_range_succ, ← ih, ← show W' (z - (k : ℂ)) -
                W' (z - ((k + 1 : ℕ) : ℂ)) = branchStepError R γ m α ω
                (z - (k + 1 : ℕ)) (W' (z - (k + 1 : ℕ))) by
              rw [← show z - ((k + 1 : ℕ) : ℂ) + 1 = z - (k : ℂ) by push_cast; ring]
              exact hstep_W' (z - (k + 1 : ℕ)) hzk]; ring
        have ht_W' : Tendsto (fun k : ℕ ↦ W' (z - (k : ℕ))) atTop (𝓝 0) := by
          refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
            (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
              simpa only [Function.comp_def, show -(1 / (m : ℝ) - δ) = -(1 / (m : ℝ)) + δ by ring]
                using (tendsto_rpow_neg_atTop (by linarith : 0 < 1 / (m : ℝ) - δ)).comp
                  tendsto_natCast_atTop_atTop))
          filter_upwards [eventually_ge_atTop 1] with k hk
          have hbd := (hW' (z - (k : ℕ))
            (negStrip_mono hρ_B_ge le_rfl (sub_nat_mem_negStrip hz k))).1
          have hnorm_ge : (k : ℝ) ≤ ‖z - (k : ℕ)‖ := by
            have hz_neg : z.re < 0 := by rw [mem_negStrip_iff] at hz; linarith [hsp.1]
            exact (show (k : ℝ) ≤ |z.re - k| by rw [abs_of_neg (by linarith)]; linarith).trans
              (by simpa [Complex.sub_re, Complex.natCast_re] using
                Complex.abs_re_le_norm (z - (k : ℕ)))
          rw [sub_zero]; exact hbd.trans
            (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hk) hnorm_ge (by linarith))
        have ht_diff : Tendsto (fun k : ℕ ↦ W' z - W' (z - (k : ℕ))) atTop (𝓝 (W' z)) := by
          simpa using tendsto_const_nhds.sub ht_W'
        exact tendsto_nhds_unique (ht_diff.congr' (Eventually.of_forall hstep_b))
          ((hsp.2.2.2.2.2.2 U hU_open hU_sub hU_shift).1 W' hW'_an
            (fun w hw ↦ (hW' w (negStrip_mono hρ_B_ge le_rfl hw)).1) z hz).hasSum.tendsto_sum_nat
      have hW'_eq_W := (hsp.2.2.2.2.2.2 U hU_open hU_sub hU_shift).2 W' hW'_an
        (fun z hz ↦ (hW' z (negStrip_mono hρ_B_ge le_rfl hz)).1) hW'_tel
      have hy_eq_on : ∀ z ∈ U, y z = y_fn ω z := fun z hz ↦ by
        rw [(MeromorphicFunction.coe_finitePart
          (hW' z (negStrip_mono hρ_B_ge le_rfl hz)).2.1).symm, hy_s' z hz,
          (hsp.2.2.2.2.2.1 z (negStrip_subset_negHalfPlane.trans
            (negHalfPlane_mono hρ_B_ω) hz)).2.1]
        congr 2; dsimp [s']; rw [hW'_eq_W z hz]
      rw [meromorphicFunction_eq_of_eqOn_open hU_open (nonempty_negStrip hσ) hy_eq_on]
      exact Finset.mem_image_of_mem y_fn ((mem_rootsM_iff hm_pos).mpr hω)

end MainTheorem

section NonVacuity

/-- Concrete non-vacuity check on $R(X) = X + X^3$ at the parabolic fixed point $\gamma = 0$
of multiplicity $m = 2$, confirming the hypotheses of `th2_1_m_ge_two` hold and yield exactly
two global meromorphic solutions. -/
theorem th2_1_m_ge_two_example_cubic :
    let R : RatFunc ℂ := RatFunc.X + RatFunc.X ^ 3
    R.denom.eval 0 ≠ 0 ∧
    R.eval (RingHom.id ℂ) 0 = 0 ∧
    deriv (ValueDistribution.evalRatFunc R) 0 = 1 ∧
    (∀ j ∈ Finset.Icc 2 2, iteratedDeriv j (ValueDistribution.evalRatFunc R) 0 = 0) ∧
    iteratedDeriv 3 (ValueDistribution.evalRatFunc R) 0 ≠ 0 ∧
    ∃ ρ > (0 : ℝ), ∃ S : Finset (TauCeti.RiemannSurface.MeromorphicFunction ℂ),
      S.card = 2 ∧
      ∀ y ∈ S, ∀ z : ℂ, y (z + 1) =
        TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (y z) := by
  let R : RatFunc ℂ := RatFunc.X + RatFunc.X ^ 3
  have hR_alg : R = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X + Polynomial.X ^ 3) := by
    simp [R, map_add, map_pow]
  have hnum : R.num = Polynomial.X + Polynomial.X ^ 3 := by rw [hR_alg, RatFunc.num_algebraMap]
  have hden_poly : R.denom = 1 := by rw [hR_alg, RatFunc.denom_algebraMap]
  have hden : R.denom.eval 0 ≠ 0 := by simp [hden_poly]
  have heval_fun : ValueDistribution.evalRatFunc R = fun z : ℂ ↦ z + z ^ 3 := funext fun z ↦ by
    simp [ValueDistribution.evalRatFunc_def, hnum, hden_poly]
  have hfix : R.eval (RingHom.id ℂ) 0 = 0 := by simp [RatFunc.eval, hnum, hden_poly]
  have hderiv_fun : deriv (ValueDistribution.evalRatFunc R) = fun z : ℂ ↦ 1 + 3 * z ^ 2 :=
    funext fun z ↦ by
      rw [heval_fun]
      exact ((hasDerivAt_id z).fun_add (hasDerivAt_pow 3 z)).deriv.trans (by ring)
  have hderiv : deriv (ValueDistribution.evalRatFunc R) 0 = 1 := by rw [hderiv_fun]; simp
  have hderiv2_fun : iteratedDeriv 2 (ValueDistribution.evalRatFunc R) = fun z : ℂ ↦ 6 * z := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hderiv_fun]
    ext z; exact ((hasDerivAt_const z (1 : ℂ)).fun_add
      ((hasDerivAt_pow 2 z).const_mul 3)).deriv.trans (by ring)
  have hzero : ∀ j ∈ Finset.Icc 2 2, iteratedDeriv j (ValueDistribution.evalRatFunc R) 0 = 0 := by
    intro j hj; have hj2 : j = 2 := by have := Finset.mem_Icc.mp hj; omega
    subst hj2; rw [hderiv2_fun]; simp
  have hne : iteratedDeriv 3 (ValueDistribution.evalRatFunc R) 0 ≠ 0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hderiv2_fun]
    simp
  obtain ⟨ρ, hρ, S, hcard, hS, _⟩ := th2_1_m_ge_two (m := 2) le_rfl hden hfix hderiv hzero hne
    0 (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) (by norm_num : (0 : ℝ) < 1)
  exact ⟨hden, hfix, hderiv, hzero, hne, ρ, hρ, S, hcard, fun y hy ↦ (hS y hy).1⟩

end NonVacuity

end Papers.arxiv_2502_03955
