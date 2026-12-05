module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongjin Wu, Ulrik Brandes, "Global
   synchronization beyond dense graphs: the case of threshold graphs", arXiv:2511.12646,
   https://arxiv.org/abs/2511.12646. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12646.CenterStableNull
public import Papers.arxiv_2511_12646.KuramotoStability

import PaperLib.Optimization.VariationalAnalysis.AnalyticKL
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Morse.GradientFlow

/-!
# Łojasiewicz Gradient-Flow Convergence and Second-Order Global Synchronization

This module completes the dynamical bridge from second-order stationarity to almost-everywhere
global synchronization in Section 1 of Wu–Brandes (`01_introduction.tex:106-122`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Global Gradient-Flow Convergence (`tendsto_equilibrium_of_isKuramotoSolution`)**: Every
   global solution `γ : ℝ → EuclideanSpace ℝ V` of the homogeneous Kuramoto ODE on a finite simple
   graph `G` converges as `t → ∞` to an equilibrium `θstar`. The proof extracts a sequence of
   times `t_seq n ∈ [n, n + 1]` where `kuramotoRHS G (γ (t_seq n)) → 0`, translates `γ (t_seq n)`
   by `2πℤ^V` into a compact ball `[0, 2π]^V` to obtain an accumulation equilibrium `φstar`,
   applies the real-analytic Łojasiewicz gradient inequality
   (`VariationalAnalysis.exists_lojasiewicz_gradient_ineq_of_analyticAt`) around `φstar`, traps a
   `2πℤ^V`-shifted tail of `γ` inside a small ball around `φstar`, and deduces finite trajectory
   length (Cauchyness) and convergence.
2. **Second-Order Global Sync Implies Almost-Everywhere Global Sync
   (`isGloballySynchronizing_of_isSecondOrderGloballySynchronizing`)**: Combining
   `tendsto_equilibrium_of_isKuramotoSolution` with strict-saddle center-stable nullity
   (`volume_setOf_exists_tendsto_strictSaddle_eq_zero`), every second-order globally synchronizing
   graph is globally synchronizing.

## Main declarations

- `Papers.arxiv_2511_12646.tendsto_equilibrium_of_isKuramotoSolution`
- `Papers.arxiv_2511_12646.isGloballySynchronizing_of_isSecondOrderGloballySynchronizing`

## Source correspondence

- `01_introduction.tex`: Łojasiewicz gradient-flow convergence and center-stable avoidance
  argument showing that second-order global synchronization implies global synchronization
  (`01_introduction.tex:106-122`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2511_12646

open MeasureTheory Filter Metric Set
open scoped NNReal Topology

/-! ### Periodicity Shifts, Time Translation, and Stationary Trajectories -/

section FlowHelpers

variable {V : Type*} [Fintype V]

private noncomputable def shiftVec (k : V → ℤ) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun i ↦ 2 * Real.pi * (k i : ℝ)

private lemma isKuramotoSolution_shift_time {G : SimpleGraph V} {θ₀ : EuclideanSpace ℝ V}
    {γ : ℝ → EuclideanSpace ℝ V} (hsol : IsKuramotoSolution G θ₀ γ) (t₀ : ℝ) :
    IsKuramotoSolution G (γ t₀) (fun s ↦ γ (s + t₀)) := by
  rw [isKuramotoSolution_iff]
  refine ⟨by simp, fun s ↦ ?_⟩
  exact (((isKuramotoSolution_iff.mp hsol).2 (s + t₀)).scomp s
    ((hasDerivAt_id s).add_const t₀)).congr_deriv (one_smul ℝ _)

private lemma isKuramotoSolution_shift_add_two_pi_int {G : SimpleGraph V}
    {θ₀ : EuclideanSpace ℝ V} {γ : ℝ → EuclideanSpace ℝ V}
    (hsol : IsKuramotoSolution G θ₀ γ) (t₀ : ℝ) (k : V → ℤ) :
    IsKuramotoSolution G (γ t₀ + shiftVec k) (fun s ↦ γ (s + t₀) + shiftVec k) := by
  rw [isKuramotoSolution_iff]
  refine ⟨by simp, fun s ↦ ?_⟩
  have hshift := isKuramotoSolution_shift_time hsol t₀
  have hbase := ((isKuramotoSolution_iff.mp hshift).2 s).add_const (shiftVec k)
  simpa only [shiftVec, kuramotoRHS_add_two_pi_int] using hbase

private lemma eq_initial_of_isKuramotoSolution_of_rhs_eq_zero {G : SimpleGraph V}
    {θ₀ : EuclideanSpace ℝ V} {γ : ℝ → EuclideanSpace ℝ V}
    (hsol : IsKuramotoSolution G θ₀ γ) {s₀ : ℝ} (hrhs : kuramotoRHS G (γ s₀) = 0) (t : ℝ) :
    γ t = θ₀ := by
  let γ_shift : ℝ → EuclideanSpace ℝ V := fun u ↦ γ (u + s₀)
  have hshift_deriv : ∀ u : ℝ, HasDerivAt γ_shift (kuramotoRHS G (γ_shift u)) u :=
    (isKuramotoSolution_iff.mp (isKuramotoSolution_shift_time hsol s₀)).2
  have hshift_eq :=
    ODE.eq_globalSolution (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) hshift_deriv
  have hconst_deriv :
      ∀ u : ℝ, HasDerivAt (fun _ : ℝ ↦ γ s₀) (kuramotoRHS G (γ s₀)) u := fun u ↦ by
    rw [hrhs]
    exact hasDerivAt_const u (γ s₀)
  have hconst_eq :=
    ODE.eq_globalSolution (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) hconst_deriv
  have hall : ∀ u : ℝ, γ (u + s₀) = γ s₀ := fun u ↦ by
    have h1 := congrFun hshift_eq u
    have h2 := congrFun hconst_eq u
    dsimp only [γ_shift] at h1
    rw [zero_add] at h1
    exact h1.trans h2.symm
  have h0 : γ 0 = γ s₀ := by simpa using hall (-s₀)
  have ht : γ t = γ s₀ := by simpa using hall (t - s₀)
  rw [ht, ← h0, (isKuramotoSolution_iff.mp hsol).1]

end FlowHelpers

/-! ### Energy Descent, Asymptotic Stationarity, and Periodicity Reduction -/

section DescentAndCompactness

variable {V : Type*} [Fintype V]

private lemma antitone_kuramotoEnergy_comp {G : SimpleGraph V} {θ₀ : EuclideanSpace ℝ V}
    {γ : ℝ → EuclideanSpace ℝ V} (hsol : IsKuramotoSolution G θ₀ γ) :
    Antitone (kuramotoEnergy G ∘ γ) := by
  have hcurve : IsIntegralCurve γ (fun _ y ↦ -gradient (kuramotoEnergy G) y) := fun t ↦ by
    simpa [gradient_kuramotoEnergy_eq_neg_kuramotoRHS] using (isKuramotoSolution_iff.mp hsol).2 t
  exact hcurve.antitone_comp_neg_gradient fun t ↦
    (hasGradientAt_kuramotoEnergy G (γ t)).differentiableAt

private lemma exists_time_seq_kuramotoRHS_tendsto_zero {G : SimpleGraph V}
    {θ₀ : EuclideanSpace ℝ V} {γ : ℝ → EuclideanSpace ℝ V}
    (hsol : IsKuramotoSolution G θ₀ γ) :
    ∃ t_seq : ℕ → ℝ,
      (∀ n : ℕ, t_seq n ∈ Icc (n : ℝ) (n + 1 : ℝ)) ∧
        Tendsto (fun n : ℕ ↦ kuramotoRHS G (γ (t_seq n))) atTop (nhds 0) := by
  have hcurve : IsIntegralCurve γ (fun _ y ↦ -gradient (kuramotoEnergy G) y) := fun t ↦ by
    simpa [gradient_kuramotoEnergy_eq_neg_kuramotoRHS] using (isKuramotoSolution_iff.mp hsol).2 t
  have hdiff_E : ∀ t : ℝ, DifferentiableAt ℝ (kuramotoEnergy G) (γ t) := fun t ↦
    (hasGradientAt_kuramotoEnergy G (γ t)).differentiableAt
  have hanti : Antitone (kuramotoEnergy G ∘ γ) := antitone_kuramotoEnergy_comp hsol
  have hg_cont : Continuous (fun t : ℝ ↦ ‖kuramotoRHS G (γ t)‖ ^ 2) :=
    ((lipschitzWith_kuramotoRHS G).continuous.comp (continuous_iff_continuousAt.mpr fun t ↦
      ((isKuramotoSolution_iff.mp hsol).2 t).continuousAt)).norm.pow 2
  have hmin_ex : ∀ n : ℕ, ∃ t ∈ Icc (n : ℝ) (n + 1 : ℝ),
      IsMinOn (fun t : ℝ ↦ ‖kuramotoRHS G (γ t)‖ ^ 2) (Icc (n : ℝ) (n + 1 : ℝ)) t :=
    fun n ↦ isCompact_Icc.exists_isMinOn ⟨(n : ℝ), by simp⟩ hg_cont.continuousOn
  choose t_seq ht_mem ht_min using hmin_ex
  have hE_conv : Tendsto (fun n : ℕ ↦ kuramotoEnergy G (γ n) - kuramotoEnergy G (γ (n + 1)))
      atTop (nhds 0) := by
    have htend := tendsto_atTop_ciInf (fun m n hmn ↦ hanti (Nat.cast_le.mpr hmn))
      ⟨0, fun _ ⟨n, hn⟩ ↦ hn ▸ kuramotoEnergy_nonneg G (γ n)⟩
    simpa using htend.sub ((tendsto_add_atTop_iff_nat 1).mpr htend)
  have hsq_tend : Tendsto (fun n : ℕ ↦ ‖kuramotoRHS G (γ (t_seq n))‖ ^ 2) atTop (nhds 0) := by
    refine squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ ?_) hE_conv
    have him := intervalIntegral.integral_mono_on (by linarith : (n : ℝ) ≤ n + 1)
      (intervalIntegrable_const (μ := volume)) (hg_cont.intervalIntegrable _ _)
      fun t ht ↦ ht_min n ht
    have hgrad_int := hcurve.integral_norm_gradient_sq_eq_sub (a := (n : ℝ)) (b := (n + 1 : ℝ))
      hdiff_E
    simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul,
      gradient_kuramotoEnergy_eq_neg_kuramotoRHS, norm_neg] at him hgrad_int
    linarith
  have hnorm_tend : Tendsto (fun n : ℕ ↦ ‖kuramotoRHS G (γ (t_seq n))‖) atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  exact ⟨t_seq, ht_mem, tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend⟩

private lemma exists_int_shift_mem_closedBall (x : EuclideanSpace ℝ V) :
    ∃ k : V → ℤ,
      x + shiftVec k ∈ closedBall (0 : EuclideanSpace ℝ V)
        (2 * Real.pi * Real.sqrt (Fintype.card V) + 1) := by
  let k : V → ℤ := fun i ↦ -Int.floor (x i / (2 * Real.pi))
  refine ⟨k, mem_closedBall_zero_iff.mpr ?_⟩
  have hp : 0 < 2 * Real.pi := by positivity
  have hcoord : ∀ i : V, |(x + shiftVec k) i| ≤ 2 * Real.pi := fun i ↦ by
    have hval :
        (x + shiftVec k) i = x i - (2 * Real.pi) * (Int.floor (x i / (2 * Real.pi)) : ℝ) := by
      simp [shiftVec, k]; ring
    have hle : (Int.floor (x i / (2 * Real.pi)) : ℝ) * (2 * Real.pi) ≤ x i :=
      (le_div_iff₀ hp).mp (Int.floor_le (x i / (2 * Real.pi)))
    have hlt : x i < ((Int.floor (x i / (2 * Real.pi)) : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x i / (2 * Real.pi)))
    rw [hval, abs_of_nonneg (by linarith)]
    linarith
  have hsq : ‖x + shiftVec k‖ ^ 2 ≤ (2 * Real.pi * Real.sqrt (Fintype.card V)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : V, ((x + shiftVec k) i) ^ 2
        ≤ ∑ _i : V, (2 * Real.pi) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hi := hcoord i
          rw [abs_le] at hi
          nlinarith
      _ = (Fintype.card V : ℝ) * (2 * Real.pi) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (2 * Real.pi * Real.sqrt (Fintype.card V)) ^ 2 := by
          rw [mul_pow (2 * Real.pi) (Real.sqrt (Fintype.card V)) 2,
            Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
  have hle_sqrt : ‖x + shiftVec k‖ ≤ 2 * Real.pi * Real.sqrt (Fintype.card V) :=
    le_of_sq_le_sq hsq (by positivity)
  linarith

end DescentAndCompactness

/-! ### Łojasiewicz Profile Bound and Local Trapping -/

section LojasiewiczTrapping

variable {V : Type*} [Fintype V]

private lemma norm_sub_le_lojasiewicz_profile_of_trajectory {G : SimpleGraph V}
    {φstar η₀ : EuclideanSpace ℝ V} {r μ β : ℝ} (hμ : 0 < μ) (hβ : β ∈ Ioc (1 : ℝ) 2)
    (hloj : ∀ x ∈ ball φstar r,
      μ * |kuramotoEnergy G x - kuramotoEnergy G φstar| ≤ ‖gradient (kuramotoEnergy G) x‖ ^ β)
    {η : ℝ → EuclideanSpace ℝ V} (hsol : IsKuramotoSolution G η₀ η)
    (hge : ∀ s : ℝ, kuramotoEnergy G φstar ≤ kuramotoEnergy G (η s))
    {T : ℝ} (hT : 0 ≤ T) (hstay : ∀ s ∈ Icc 0 T, η s ∈ ball φstar r) :
    let α : ℝ := β⁻¹
    let c : ℝ := μ ^ α
    ‖η T - η₀‖ ≤ ((1 - α) * c)⁻¹ *
      (kuramotoEnergy G η₀ - kuramotoEnergy G φstar) ^ (1 - α) := by
  intro α c
  have hβ_pos : 0 < β := lt_trans zero_lt_one hβ.1
  have hα_pos : 0 < α := inv_pos.mpr hβ_pos
  have hα_lt : α < 1 := inv_lt_one_of_one_lt₀ hβ.1
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hμ α
  have h0_eq : η 0 = η₀ := (isKuramotoSolution_iff.mp hsol).1
  have hdiff0_nn : 0 ≤ kuramotoEnergy G η₀ - kuramotoEnergy G φstar :=
    sub_nonneg.mpr (h0_eq ▸ hge 0)
  have hcurve : IsIntegralCurve η (fun _ y ↦ -gradient (kuramotoEnergy G) y) := fun s ↦ by
    simpa [gradient_kuramotoEnergy_eq_neg_kuramotoRHS] using (isKuramotoSolution_iff.mp hsol).2 s
  by_cases hex_eq : ∃ s₀ ∈ Icc 0 T, kuramotoEnergy G (η s₀) = kuramotoEnergy G φstar
  · obtain ⟨s₀, _, hs₀_eq⟩ := hex_eq
    have hanti := antitone_kuramotoEnergy_comp hsol
    have hconst_after : ∀ u : ℝ, s₀ < u → kuramotoEnergy G (η u) = kuramotoEnergy G φstar :=
      fun u hu ↦ le_antisymm ((hanti hu.le).trans_eq hs₀_eq) (hge u)
    have hev : ∀ᶠ u in nhds (s₀ + 1), kuramotoEnergy G (η u) = kuramotoEnergy G φstar :=
      Filter.Eventually.mono (Ioi_mem_nhds (lt_add_one s₀)) hconst_after
    have hgrad0 : gradient (kuramotoEnergy G) (η (s₀ + 1)) = 0 :=
      hcurve.gradient_eq_zero_of_eventually_const_value hev
    have hrhs0 : kuramotoRHS G (η (s₀ + 1)) = 0 := by
      rwa [gradient_kuramotoEnergy_eq_neg_kuramotoRHS, neg_eq_zero] at hgrad0
    rw [eq_initial_of_isKuramotoSolution_of_rhs_eq_zero hsol hrhs0 T, sub_self, norm_zero]
    positivity
  · push Not at hex_eq
    let g : ℝ → ℝ := fun s ↦ kuramotoEnergy G (η s) - kuramotoEnergy G φstar
    have hg_pos : ∀ s ∈ Icc 0 T, 0 < g s := fun s hs ↦
      lt_of_le_of_ne (sub_nonneg.mpr (hge s)) (Ne.symm (sub_ne_zero.mpr (hex_eq s hs)))
    have hη_cont : Continuous η :=
      continuous_iff_continuousAt.mpr fun s ↦ ((isKuramotoSolution_iff.mp hsol).2 s).continuousAt
    have hg_cont : Continuous g :=
      ((contDiff_kuramotoEnergy G).continuous.comp hη_cont).sub continuous_const
    let ψ : ℝ → ℝ := fun s ↦ (g s) ^ (1 - α)
    let ψ' : ℝ → ℝ := fun s ↦ (1 - α) * (g s) ^ (-α) * (-‖kuramotoRHS G (η s)‖ ^ 2)
    have hψ_deriv : ∀ s ∈ uIcc 0 T, HasDerivAt ψ (ψ' s) s := by
      rw [uIcc_of_le hT]
      intro s hs
      have hgd : HasDerivAt g (-‖kuramotoRHS G (η s)‖ ^ 2) s := by
        have hd := hcurve.hasDerivAt_comp_neg_gradient
          ((hasGradientAt_kuramotoEnergy G (η s)).differentiableAt)
        rw [gradient_kuramotoEnergy_eq_neg_kuramotoRHS, norm_neg] at hd
        simpa [g, Function.comp_def] using hd.sub_const (kuramotoEnergy G φstar)
      have hrp := (Real.hasDerivAt_rpow_const (p := 1 - α)
        (Or.inl (hg_pos s hs).ne')).comp s hgd
      have hexp : (1 - α) - 1 = -α := by ring
      rw [hexp] at hrp
      exact hrp
    have hψ'_cont : ContinuousOn ψ' (Icc 0 T) := by
      refine ((continuousOn_const.mul
        (hg_cont.continuousOn.rpow_const fun s hs ↦ Or.inl (hg_pos s hs).ne')).mul ?_)
      exact (((lipschitzWith_kuramotoRHS G).continuous.comp hη_cont).norm.pow 2).neg.continuousOn
    have hψ_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv
      (hψ'_cont.intervalIntegrable_of_Icc hT)
    have hloj_rpow : ∀ s ∈ Icc 0 T, c * (g s) ^ α ≤ ‖kuramotoRHS G (η s)‖ := fun s hs ↦ by
      have h1 := hloj (η s) (hstay s hs)
      rw [abs_of_pos (hg_pos s hs), gradient_kuramotoEnergy_eq_neg_kuramotoRHS, norm_neg] at h1
      have hpow := Real.rpow_le_rpow
        (mul_nonneg hμ.le (hg_pos s hs).le) h1 hα_pos.le
      rwa [Real.mul_rpow hμ.le (hg_pos s hs).le, ← Real.rpow_mul (norm_nonneg _),
        mul_inv_cancel₀ hβ_pos.ne', Real.rpow_one] at hpow
    have hpointwise : ∀ s ∈ Icc 0 T, ψ' s ≤ -((1 - α) * c * ‖kuramotoRHS G (η s)‖) := by
      intro s hs
      have hgs_pos := hg_pos s hs
      have hinv : (g s) ^ α * (g s) ^ (-α) = 1 := by
        rw [← Real.rpow_add hgs_pos, add_neg_cancel, Real.rpow_zero]
      have hmul1 : c ≤ ‖kuramotoRHS G (η s)‖ * (g s) ^ (-α) := by
        have h := mul_le_mul_of_nonneg_right (hloj_rpow s hs)
          (Real.rpow_nonneg hgs_pos.le (-α))
        rwa [mul_assoc, hinv, mul_one] at h
      have hmul2 : (1 - α) * c * ‖kuramotoRHS G (η s)‖ ≤
          (1 - α) * (g s) ^ (-α) * ‖kuramotoRHS G (η s)‖ ^ 2 := by
        have h := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hmul1 (norm_nonneg (kuramotoRHS G (η s)))) h1α_pos.le
        linarith [show (1 - α) * (‖kuramotoRHS G (η s)‖ * (g s) ^ (-α) * ‖kuramotoRHS G (η s)‖) =
          (1 - α) * (g s) ^ (-α) * ‖kuramotoRHS G (η s)‖ ^ 2 by ring,
          show (1 - α) * (c * ‖kuramotoRHS G (η s)‖) =
            (1 - α) * c * ‖kuramotoRHS G (η s)‖ by ring]
      dsimp only [ψ']
      linarith
    have hrhs_cont : Continuous (fun s ↦ kuramotoRHS G (η s)) :=
      (lipschitzWith_kuramotoRHS G).continuous.comp hη_cont
    have hint_mono := intervalIntegral.integral_mono_on hT
      (hψ'_cont.intervalIntegrable_of_Icc hT)
      ((hrhs_cont.norm.const_mul ((1 - α) * c)).neg.intervalIntegrable (μ := volume) 0 T)
      hpointwise
    simp only [Pi.neg_apply] at hint_mono
    rw [hψ_ftc, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul] at hint_mono
    have hη_ftc : ∫ s in (0 : ℝ)..T, kuramotoRHS G (η s) = η T - η₀ := by
      have hd : ∀ s ∈ uIcc 0 T, HasDerivAt η (kuramotoRHS G (η s)) s :=
        fun s _ ↦ (isKuramotoSolution_iff.mp hsol).2 s
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hrhs_cont.intervalIntegrable _ _), h0_eq]
    have hnorm_int : ‖η T - η₀‖ ≤ ∫ s in (0 : ℝ)..T, ‖kuramotoRHS G (η s)‖ := by
      rw [← hη_ftc]
      exact intervalIntegral.norm_integral_le_integral_norm hT
    have hψT_nn : 0 ≤ ψ T := Real.rpow_nonneg (hg_pos T ⟨hT, le_rfl⟩).le (1 - α)
    have hψ0_eq : ψ 0 = (kuramotoEnergy G η₀ - kuramotoEnergy G φstar) ^ (1 - α) := by
      dsimp only [ψ, g]
      rw [h0_eq]
    have hprod_pos : 0 < (1 - α) * c := mul_pos h1α_pos hc_pos
    have hmul_le : (1 - α) * c * ‖η T - η₀‖ ≤
        (kuramotoEnergy G η₀ - kuramotoEnergy G φstar) ^ (1 - α) := by
      have h1 : (1 - α) * c * ‖η T - η₀‖ ≤
          (1 - α) * c * ∫ s in (0 : ℝ)..T, ‖kuramotoRHS G (η s)‖ :=
        mul_le_mul_of_nonneg_left hnorm_int hprod_pos.le
      linarith
    calc ‖η T - η₀‖
        = ((1 - α) * c)⁻¹ * ((1 - α) * c * ‖η T - η₀‖) := by
          rw [inv_mul_cancel_left₀ hprod_pos.ne']
      _ ≤ ((1 - α) * c)⁻¹ * (kuramotoEnergy G η₀ - kuramotoEnergy G φstar) ^ (1 - α) :=
          mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hprod_pos.le)

private lemma norm_sub_lt_of_lojasiewicz_trap {G : SimpleGraph V}
    {φstar η₀ : EuclideanSpace ℝ V} {r μ β : ℝ} (hr : 0 < r) (hμ : 0 < μ)
    (hβ : β ∈ Ioc (1 : ℝ) 2)
    (hloj : ∀ x ∈ ball φstar r,
      μ * |kuramotoEnergy G x - kuramotoEnergy G φstar| ≤ ‖gradient (kuramotoEnergy G) x‖ ^ β)
    {η : ℝ → EuclideanSpace ℝ V} (hsol : IsKuramotoSolution G η₀ η)
    (hge : ∀ s : ℝ, kuramotoEnergy G φstar ≤ kuramotoEnergy G (η s))
    (hη₀_dist : ‖η₀ - φstar‖ < r / 3)
    (hC_bound : ((1 - β⁻¹) * μ ^ β⁻¹)⁻¹ *
      (kuramotoEnergy G η₀ - kuramotoEnergy G φstar) ^ (1 - β⁻¹) < r / 3)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖η t - φstar‖ < 2 * r / 3 := by
  by_contra hge_dist
  push Not at hge_dist
  have hη_norm_cont : Continuous (fun s ↦ ‖η s - φstar‖) :=
    ((continuous_iff_continuousAt.mpr fun s ↦
      ((isKuramotoSolution_iff.mp hsol).2 s).continuousAt).sub continuous_const).norm
  let S : Set ℝ := Icc 0 t ∩ {s : ℝ | 2 * r / 3 ≤ ‖η s - φstar‖}
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hη_norm_cont)
  have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hge_dist⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  let T : ℝ := sInf S
  have hT_mem : T ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have h0_not_mem : (0 : ℝ) ∉ S := by
    rintro ⟨_, h0_ge⟩
    change 2 * r / 3 ≤ ‖η 0 - φstar‖ at h0_ge
    rw [(isKuramotoSolution_iff.mp hsol).1] at h0_ge
    linarith
  have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1.1 fun h0 ↦ h0_not_mem (h0 ▸ hT_mem)
  have hbefore : ∀ s ∈ Ico 0 T, ‖η s - φstar‖ < 2 * r / 3 := by
    intro s hs
    by_contra hs_ge
    push Not at hs_ge
    have hs_mem : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hT_mem.1.2⟩, hs_ge⟩
    exact not_le_of_gt hs.2 (csInf_le hS_bdd hs_mem)
  have hT_le : ‖η T - φstar‖ ≤ 2 * r / 3 := by
    have htend_seq : Tendsto (fun n : ℕ ↦ T - T / ((n : ℝ) + 2)) atTop (nhds T) := by
      have hdiv : Tendsto (fun n : ℕ ↦ T / ((n : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub hdiv
    refine le_of_tendsto ((hη_norm_cont.tendsto T).comp htend_seq)
      (Filter.Eventually.of_forall fun n ↦ (hbefore _ ⟨?_, ?_⟩).le)
    · have h1 : T / ((n : ℝ) + 2) ≤ T :=
        div_le_self hT_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    · have h2 : 0 < T / ((n : ℝ) + 2) :=
        div_pos hT_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
  have hstay_r : ∀ s ∈ Icc 0 T, η s ∈ ball φstar r := by
    intro s hs
    rw [mem_ball_iff_norm]
    rcases eq_or_lt_of_le hs.2 with rfl | hlt_T
    · linarith
    · linarith [hbefore s ⟨hs.1, hlt_T⟩]
  have hdisp :=
    norm_sub_le_lojasiewicz_profile_of_trajectory hμ hβ hloj hsol hge hT_pos.le hstay_r
  dsimp only at hdisp
  have htri : ‖η T - φstar‖ ≤ ‖η T - η₀‖ + ‖η₀ - φstar‖ := by
    simpa using norm_sub_le_norm_sub_add_norm_sub (η T) η₀ φstar
  have hT_ge : 2 * r / 3 ≤ ‖η T - φstar‖ := hT_mem.2
  linarith

end LojasiewiczTrapping

/-! ### Global Convergence and Second-Order Global Synchronization -/

section MainTheorems

/-- Every global solution of the homogeneous Kuramoto ODE on a finite simple graph `G` converges
as `t → ∞` to an equilibrium of `G`. -/
theorem tendsto_equilibrium_of_isKuramotoSolution {V : Type*} [Fintype V] (G : SimpleGraph V)
    {θ₀ : EuclideanSpace ℝ V} {γ : ℝ → EuclideanSpace ℝ V}
    (hsol : IsKuramotoSolution G θ₀ γ) :
    ∃ θstar : EuclideanSpace ℝ V, IsEquilibrium G θstar ∧ Tendsto γ atTop (nhds θstar) := by
  by_cases hV : IsEmpty V
  · refine ⟨0, (isEquilibrium_iff_kuramotoRHS_eq_zero G 0).mpr (Subsingleton.elim _ _), ?_⟩
    have hγ0 : γ = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
    rw [hγ0]
    exact tendsto_const_nhds
  · obtain ⟨t_seq, ht_mem, hrhs_tend⟩ := exists_time_seq_kuramotoRHS_tendsto_zero hsol
    choose k_seq hk_ball using fun n ↦ exists_int_shift_mem_closedBall (γ (t_seq n))
    let φ_seq : ℕ → EuclideanSpace ℝ V := fun n ↦ γ (t_seq n) + shiftVec (k_seq n)
    let R : ℝ := 2 * Real.pi * Real.sqrt (Fintype.card V) + 1
    obtain ⟨φstar, _, sub, hsub_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ V) R).tendsto_subseq hk_ball
    have ht_sub_atTop : Tendsto (fun m : ℕ ↦ t_seq (sub m)) atTop atTop :=
      tendsto_atTop_mono (fun m ↦ (ht_mem (sub m)).1)
        (tendsto_natCast_atTop_atTop.comp hsub_mono.tendsto_atTop)
    have hE_sub_lim : Tendsto (fun m : ℕ ↦ kuramotoEnergy G (γ (t_seq (sub m))))
        atTop (nhds (kuramotoEnergy G φstar)) :=
      (((contDiff_kuramotoEnergy G).continuous.tendsto φstar).comp hφ_lim).congr fun m ↦
        kuramotoEnergy_add_two_pi_int G (γ (t_seq (sub m))) (k_seq (sub m))
    have hanti := antitone_kuramotoEnergy_comp hsol
    have hE_ge : ∀ t : ℝ, kuramotoEnergy G φstar ≤ kuramotoEnergy G (γ t) := fun t ↦
      le_of_tendsto hE_sub_lim ((ht_sub_atTop.eventually_ge_atTop t).mono fun m hm ↦ hanti hm)
    have hE_tend : Tendsto (fun t : ℝ ↦ kuramotoEnergy G (γ t))
        atTop (nhds (kuramotoEnergy G φstar)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hE_sub_lim ε hε
      refine ⟨t_seq (sub M), fun t ht ↦ ?_⟩
      have h1 : kuramotoEnergy G φstar ≤ kuramotoEnergy G (γ t) := hE_ge t
      have h2 : kuramotoEnergy G (γ t) ≤ kuramotoEnergy G (γ (t_seq (sub M))) := hanti ht
      have h3 := hM M le_rfl
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hE_ge _))] at h3
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]
      linarith
    obtain ⟨U, hU, μ, hμ, β, hβ, hloj⟩ :=
      VariationalAnalysis.exists_lojasiewicz_gradient_ineq_of_analyticAt
        (analyticOnNhd_kuramotoEnergy G φstar (mem_univ φstar))
    obtain ⟨r, hr_pos, hball_loj⟩ := Metric.mem_nhds_iff.mp hU
    have hloj_ball : ∀ x ∈ ball φstar r,
        μ * |kuramotoEnergy G x - kuramotoEnergy G φstar| ≤ ‖gradient (kuramotoEnergy G) x‖ ^ β :=
      fun x hx ↦ hloj x (hball_loj hx)
    have hα_lt : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ.1
    have h1α_pos : 0 < 1 - β⁻¹ := sub_pos.mpr hα_lt
    let C : ℝ := ((1 - β⁻¹) * μ ^ β⁻¹)⁻¹
    have hE_φ_tend :
        Tendsto (fun m : ℕ ↦ kuramotoEnergy G (φ_seq (sub m)) - kuramotoEnergy G φstar)
          atTop (nhds 0) := by
      have hsub := hE_sub_lim.sub (tendsto_const_nhds (x := kuramotoEnergy G φstar))
      rw [sub_self] at hsub
      refine hsub.congr fun m ↦ ?_
      dsimp only [φ_seq]
      rw [shiftVec, kuramotoEnergy_add_two_pi_int]
    have hC_tend : Tendsto
        (fun m : ℕ ↦ C * (kuramotoEnergy G (φ_seq (sub m)) - kuramotoEnergy G φstar) ^ (1 - β⁻¹))
        atTop (nhds 0) := by
      have hcont : Continuous (fun u : ℝ ↦ C * u ^ (1 - β⁻¹)) :=
        continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr h1α_pos.le)
      have hcomp := (hcont.tendsto 0).comp hE_φ_tend
      rw [Real.zero_rpow h1α_pos.ne', mul_zero] at hcomp
      exact hcomp
    have hev_m : ∀ᶠ m : ℕ in atTop,
        ‖φ_seq (sub m) - φstar‖ < r / 3 ∧
          C * (kuramotoEnergy G (φ_seq (sub m)) - kuramotoEnergy G φstar) ^ (1 - β⁻¹) < r / 3 :=
      (hφ_lim.eventually (Metric.ball_mem_nhds φstar (by positivity : 0 < r / 3))).and
        (hC_tend.eventually (Iio_mem_nhds (by positivity : 0 < r / 3)))
    obtain ⟨m, hm_dist, hm_C⟩ := hev_m.exists
    let t₀ : ℝ := t_seq (sub m)
    let k₀ : V → ℤ := k_seq (sub m)
    let η : ℝ → EuclideanSpace ℝ V := fun s ↦ γ (s + t₀) + shiftVec k₀
    have hη_sol : IsKuramotoSolution G (φ_seq (sub m)) η :=
      isKuramotoSolution_shift_add_two_pi_int hsol t₀ k₀
    have hη_ge : ∀ s : ℝ, kuramotoEnergy G φstar ≤ kuramotoEnergy G (η s) := fun s ↦ by
      dsimp only [η]
      rw [shiftVec, kuramotoEnergy_add_two_pi_int]
      exact hE_ge (s + t₀)
    have hη_trap : ∀ s : ℝ, 0 ≤ s → η s ∈ ball φstar r := fun s hs ↦ by
      rw [mem_ball_iff_norm]
      exact (norm_sub_lt_of_lojasiewicz_trap hr_pos hμ hβ hloj_ball hη_sol hη_ge hm_dist
        hm_C hs).trans (by linarith)
    have hη_cauchy_bound : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
        ‖η t₂ - η t₁‖ ≤ C * (kuramotoEnergy G (η t₁) - kuramotoEnergy G φstar) ^ (1 - β⁻¹) := by
      intro t₁ t₂ ht₁ ht₁₂
      let η₁ : ℝ → EuclideanSpace ℝ V := fun u ↦ η (u + t₁)
      have hη₁_sol : IsKuramotoSolution G (η t₁) η₁ := isKuramotoSolution_shift_time hη_sol t₁
      have hη₁_ge : ∀ u : ℝ, kuramotoEnergy G φstar ≤ kuramotoEnergy G (η₁ u) :=
        fun u ↦ hη_ge (u + t₁)
      have hη₁_stay : ∀ u ∈ Icc 0 (t₂ - t₁), η₁ u ∈ ball φstar r :=
        fun u hu ↦ hη_trap (u + t₁) (by linarith [hu.1])
      have hprof := norm_sub_le_lojasiewicz_profile_of_trajectory hμ hβ hloj_ball hη₁_sol hη₁_ge
        (sub_nonneg.mpr ht₁₂) hη₁_stay
      dsimp only [C]
      dsimp only at hprof
      simpa only [η₁, sub_add_cancel] using hprof
    have hE_η_tend : Tendsto (fun t : ℝ ↦ kuramotoEnergy G (η t) - kuramotoEnergy G φstar)
        atTop (nhds 0) := by
      have hshift : Tendsto (fun t : ℝ ↦ kuramotoEnergy G (γ (t + t₀)))
          atTop (nhds (kuramotoEnergy G φstar)) :=
        hE_tend.comp (tendsto_atTop_add_const_right atTop t₀ tendsto_id)
      have hsub := hshift.sub (tendsto_const_nhds (x := kuramotoEnergy G φstar))
      rw [sub_self] at hsub
      refine hsub.congr fun t ↦ ?_
      dsimp only [η]
      rw [shiftVec, kuramotoEnergy_add_two_pi_int]
    have hC_η_tend : Tendsto
        (fun t : ℝ ↦ C * (kuramotoEnergy G (η t) - kuramotoEnergy G φstar) ^ (1 - β⁻¹))
        atTop (nhds 0) := by
      have hcont : Continuous (fun u : ℝ ↦ C * u ^ (1 - β⁻¹)) :=
        continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr h1α_pos.le)
      have hcomp := (hcont.tendsto 0).comp hE_η_tend
      rw [Real.zero_rpow h1α_pos.ne', mul_zero] at hcomp
      exact hcomp
    have hη_cauchy : CauchySeq η := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hC_η_tend.eventually (Iio_mem_nhds hε))
      refine ⟨max N₀ 0, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
      have ht₁_0 : 0 ≤ t₁ := (le_max_right N₀ 0).trans ht₁
      have ht₂_0 : 0 ≤ t₂ := (le_max_right N₀ 0).trans ht₂
      have ht₁_N : N₀ ≤ t₁ := (le_max_left N₀ 0).trans ht₁
      have ht₂_N : N₀ ≤ t₂ := (le_max_left N₀ 0).trans ht₂
      rcases le_total t₁ t₂ with hle | hle
      · rw [dist_comm, dist_eq_norm]
        exact (hη_cauchy_bound t₁ t₂ ht₁_0 hle).trans_lt (hN₀ t₁ ht₁_N)
      · rw [dist_eq_norm]
        exact (hη_cauchy_bound t₂ t₁ ht₂_0 hle).trans_lt (hN₀ t₂ ht₂_N)
    obtain ⟨η_lim, hη_lim⟩ := cauchySeq_tendsto_of_complete hη_cauchy
    let θstar : EuclideanSpace ℝ V := η_lim - shiftVec k₀
    have hγ_lim : Tendsto γ atTop (nhds θstar) := by
      have hsub : Tendsto (fun s : ℝ ↦ γ (s + t₀)) atTop (nhds θstar) := by
        simpa [η, θstar] using hη_lim.sub_const (shiftVec k₀)
      have hshift_back : Tendsto (fun t : ℝ ↦ t - t₀) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
      exact (hsub.comp hshift_back).congr fun t ↦ by dsimp; rw [sub_add_cancel]
    have hrhs_θstar : kuramotoRHS G θstar = 0 := by
      have ht_atTop : Tendsto t_seq atTop atTop :=
        tendsto_atTop_mono (fun n ↦ (ht_mem n).1) tendsto_natCast_atTop_atTop
      have hcont := ((lipschitzWith_kuramotoRHS G).continuous.tendsto θstar).comp
        (hγ_lim.comp ht_atTop)
      exact tendsto_nhds_unique hcont hrhs_tend
    exact ⟨θstar, (isEquilibrium_iff_kuramotoRHS_eq_zero G θstar).mpr hrhs_θstar, hγ_lim⟩

/-- Every second-order globally synchronizing graph is globally synchronizing
(`01_introduction.tex:106-122`). -/
theorem isGloballySynchronizing_of_isSecondOrderGloballySynchronizing
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : IsSecondOrderGloballySynchronizing G) :
    IsGloballySynchronizing G := by
  rw [isGloballySynchronizing_def]
  refine measure_mono_null (fun θ₀ hθ₀ ↦ ?_) (volume_setOf_exists_tendsto_strictSaddle_eq_zero G)
  let γ : ℝ → EuclideanSpace ℝ V :=
    ODE.globalSolution (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) θ₀
  have hsol_γ : IsKuramotoSolution G θ₀ γ :=
    isKuramotoSolution_iff.mpr
      ⟨ODE.globalSolution_zero _ _ _, ODE.hasDerivAt_globalSolution _ _ _⟩
  obtain ⟨θstar, heq, htend⟩ := tendsto_equilibrium_of_isKuramotoSolution G hsol_γ
  refine ⟨θstar, heq, fun hsosp ↦ ?_, htend⟩
  have hsync : IsFullySynchronized θstar :=
    (isSecondOrderGloballySynchronizing_iff.mp h) θstar hsosp
  rw [isFullySynchronized_iff] at hsync
  rw [mem_ofPred_eq] at hθ₀
  push Not at hθ₀
  obtain ⟨θ, hθ_sol, i, j, hnot_tend⟩ := hθ₀
  have hθ_eq : θ = γ := by
    have hderiv := (isKuramotoSolution_iff.mp hθ_sol).2
    have heq0 := ODE.eq_globalSolution (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) hderiv
    rwa [(isKuramotoSolution_iff.mp hθ_sol).1] at heq0
  have hdiff_tend : Tendsto (fun t ↦ θ t i - θ t j) atTop (nhds (θstar i - θstar j)) := by
    have hi := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto θstar).comp
      (hθ_eq ▸ htend)
    have hj := ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.tendsto θstar).comp
      (hθ_eq ▸ htend)
    exact hi.sub hj
  have hang_tend : Tendsto (fun t ↦ ((θ t i - θ t j : ℝ) : Real.Angle))
      atTop (nhds ((θstar i - θstar j : ℝ) : Real.Angle)) :=
    (Real.Angle.continuous_coe.tendsto _).comp hdiff_tend
  have hzero : ((θstar i - θstar j : ℝ) : Real.Angle) = 0 := by
    rw [Real.Angle.coe_sub, hsync i j, sub_self]
  rw [hzero] at hang_tend
  exact hnot_tend hang_tend

end MainTheorems

end Papers.arxiv_2511_12646
