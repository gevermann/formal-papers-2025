module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urs Frauenfelder, "Periodic orbits in
   time-dependent planar Stark-Zeeman systems", arXiv:2503.09209v1,
   https://arxiv.org/abs/2503.09209v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09209.Collisions
public import Papers.arxiv_2503_09209.CriticalPoints

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-!
# Converse Levi-Civita Regularization and Bijection of Collisional Periodic Orbits

This module proves the converse Sundman–Levi-Civita blow-up reconstruction, the converse
ODE-to-delay regularization theorem across collisions, the periodicity/antiperiodicity dichotomy,
uniqueness up to the covering involution $I(z) = -z$, and parity disjointness between untwisted
and twisted blown-up critical points for Urs Frauenfelder, *Periodic orbits in time-dependent
planar Stark-Zeeman systems* (`arXiv:2503.09209v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_09209.invNormReparamLift_isolated_zeros_spec`,
  `Papers.arxiv_2503_09209.hasDerivAt_invNormReparamInvLift_of_sq_eq`,
  `Papers.arxiv_2503_09209.converse_blownUpCurve_reconstruction`: isolated-zeros inverse-norm
  reparametrization properties and converse reconstruction of `reparamLift z`, `reparamInvLift z`,
  and `blownUpCurve z` from a smooth Sundman square-root lift.
* `Papers.arxiv_2503_09209.satisfiesDelayEq_of_isCollisionalPeriodicOrbit`: converse
  ODE-to-delay theorem showing that every smooth Sundman square-root lift of a collisional
  periodic orbit solves `SatisfiesDelayEq`.
* `Papers.arxiv_2503_09209.eq_or_eq_neg_of_sq_eq_of_deriv_ne_zero`,
  `Papers.arxiv_2503_09209.periodic_or_antiperiodic_of_sq_periodic`,
  `Papers.arxiv_2503_09209.eq_or_eq_neg_of_blownUpCurve_eq`: sign uniqueness for curves with
  equal squares and transverse zeros, periodicity/antiperiodicity dichotomy, and uniqueness up to
  sign for delay solutions with equal blow-up.
* `Papers.arxiv_2503_09209.eq_or_eq_neg_blownUpFreeLoop_of_collisionalBlowUp_eq`,
  `Papers.arxiv_2503_09209.eq_or_eq_neg_blownUpTwistedLoop_of_twistedCollisionalBlowUp_eq`,
  `Papers.arxiv_2503_09209.collisionalBlowUp_ne_twistedCollisionalBlowUp`,
  `Papers.arxiv_2503_09209.exists_blownUpLoop_of_isCollisionalPeriodicOrbit`,
  `Papers.arxiv_2503_09209.isCollisionalPeriodicOrbit_iff_exists_blownUpLoop`,
  `Papers.arxiv_2503_09209.isCollisionalPeriodicOrbit_iff_exists_criticalPointBlownUpAction`:
  bijection modulo $z \mapsto -z$ and even/odd winding parity disjointness.

## Source correspondence

* Section 6 and Section 7 (`\label{correspondence}`, Theorem `\label{main}`):
  converse regularization from `IsCollisionalPeriodicOrbit` to `SatisfiesDelayEq` and critical
  points of the blown-up action functional $\mathcal{F}$ on
  $\mathfrak{L^*Z}_0 \sqcup \mathfrak{L^*_-Z}_0$ modulo $I(z) = -z$.

## Formalization Notes

None.
-/

public section

open Complex ComplexConjugate Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Interval Manifold

namespace Papers.arxiv_2503_09209

local instance instFactZeroLtOneConverse : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ### 1. Isolated-Zeros Inverse-Norm Reparametrization and Converse Blow-Up Reconstruction -/

private lemma injOn_coe_unitAddCircle_Ico (k : ℝ) :
    Set.InjOn ((↑) : ℝ → UnitAddCircle) (Ico k (k + 1)) := by
  intro a ha b hb hab
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hab)
  simp only [zsmul_eq_mul, mul_one] at hm
  have hm_lt : (m : ℝ) < 1 := by linarith [ha.1, hb.2]
  have hm_gt : (-1 : ℝ) < m := by linarith [ha.2, hb.1]
  have hm0 : m = 0 := by
    have h1 : m < 1 := by exact_mod_cast hm_lt
    have h2 : -1 < m := by exact_mod_cast hm_gt
    omega
  rw [hm0, Int.cast_zero] at hm
  linarith

private lemma finite_zeros_Icc_of_circle_finite {q : UnitAddCircle → ℂ}
    (hfin : {t : UnitAddCircle | q t = 0}.Finite) (a b : ℝ) :
    (Icc a b ∩ {s : ℝ | q (s : UnitAddCircle) = 0}).Finite := by
  let S : Finset ℤ := Finset.Icc ⌊a⌋ ⌈b⌉
  have hcov : Icc a b ∩ {s : ℝ | q (s : UnitAddCircle) = 0} ⊆
      ⋃ k ∈ S, (Ico (k : ℝ) ((k : ℝ) + 1) ∩ {s : ℝ | q (s : UnitAddCircle) = 0}) := by
    rintro s ⟨⟨ha, hb⟩, hqs⟩
    refine mem_iUnion₂.mpr ⟨⌊s⌋, Finset.mem_Icc.mpr ⟨Int.floor_mono ha,
      (Int.floor_le_ceil s).trans (Int.ceil_mono hb)⟩,
      ⟨Int.floor_le s, Int.lt_floor_add_one s⟩, hqs⟩
  refine (S.finite_toSet.biUnion fun k _ ↦ ?_).subset hcov
  exact Set.Finite.of_finite_image
    (hfin.subset (image_subset_iff.mpr fun _ hs ↦ hs.2))
    ((injOn_coe_unitAddCircle_Ico (k : ℝ)).mono inter_subset_left)

private lemma exists_mem_Ioo_ne_zero_of_circle_finite {q : UnitAddCircle → ℂ}
    (hfin : {t : UnitAddCircle | q t = 0}.Finite) {a b : ℝ} (hab : a < b) :
    ∃ s ∈ Ioo a b, q (s : UnitAddCircle) ≠ 0 := by
  have hZ_fin : (Ioo a b ∩ {s : ℝ | q (s : UnitAddCircle) = 0}).Finite :=
    (finite_zeros_Icc_of_circle_finite hfin a b).subset
      (inter_subset_inter_left _ Ioo_subset_Icc_self)
  obtain ⟨s, hs⟩ := ((Set.Ioo_infinite hab).sdiff hZ_fin).nonempty
  exact ⟨s, hs.1, fun h0 ↦ hs.2 ⟨hs.1, h0⟩⟩

private lemma integral_inv_norm_pos_of_lt {q : UnitAddCircle → ℂ}
    (hq_cont : Continuous q) (hq_fin : {t : UnitAddCircle | q t = 0}.Finite)
    (hint : ∀ x y : ℝ, IntervalIntegrable (fun s : ℝ ↦ (‖q (s : UnitAddCircle)‖)⁻¹) volume x y)
    {a b : ℝ} (hab : a < b) :
    0 < ∫ s in a..b, (‖q (s : UnitAddCircle)‖)⁻¹ := by
  set qL : ℝ → ℂ := fun s ↦ q (s : UnitAddCircle)
  let w : ℝ → ℝ := fun s ↦ (‖qL s‖)⁻¹
  have hqL_cont : Continuous qL := hq_cont.comp continuous_quotient_mk'
  obtain ⟨s₀, hs₀_mem, hs₀_ne⟩ := exists_mem_Ioo_ne_zero_of_circle_finite hq_fin hab
  have hc_pos : 0 < ‖qL s₀‖ := norm_pos_iff.mpr hs₀_ne
  have hopen : IsOpen {s : ℝ | ‖qL s₀‖ / 2 < ‖qL s‖} := isOpen_lt continuous_const hqL_cont.norm
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen s₀ (by dsimp; linarith)
  let a₁ : ℝ := max a (s₀ - δ / 2)
  let b₁ : ℝ := min b (s₀ + δ / 2)
  have ha₁_lt : a₁ < s₀ := max_lt hs₀_mem.1 (by linarith)
  have hs₀_lt : s₀ < b₁ := lt_min hs₀_mem.2 (by linarith)
  have hw_contOn : ContinuousOn w (Icc a₁ b₁) := by
    refine hqL_cont.continuousOn.norm.inv₀ fun s hs ↦ ?_
    have hs_ball : s ∈ Metric.ball s₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2, le_max_right a (s₀ - δ / 2),
        min_le_right b (s₀ + δ / 2)]
    linarith [show ‖qL s₀‖ / 2 < ‖qL s‖ from hball hs_ball]
  have hmid_pos : 0 < ∫ s in a₁..b₁, w s :=
    intervalIntegral.integral_pos (ha₁_lt.trans hs₀_lt) hw_contOn
      (fun s _ ↦ inv_nonneg.mpr (norm_nonneg _))
      ⟨s₀, ⟨ha₁_lt.le, hs₀_lt.le⟩, inv_pos.mpr hc_pos⟩
  have hleft_nn : 0 ≤ ∫ s in a..a₁, w s :=
    intervalIntegral.integral_nonneg (le_max_left _ _) fun s _ ↦ inv_nonneg.mpr (norm_nonneg _)
  have hright_nn : 0 ≤ ∫ s in b₁..b, w s :=
    intervalIntegral.integral_nonneg (min_le_left _ _) fun s _ ↦ inv_nonneg.mpr (norm_nonneg _)
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals (hint a a₁) (hint a₁ b₁)
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals (hint a b₁) (hint b₁ b)
  change 0 < ∫ s in a..b, w s
  linarith

/-- Monotonicity, surjectivity, continuity, and shift properties of `invNormReparamLift` and
`invNormReparamInvLift` for a continuous circle loop $q : S^1 \to \mathbb{C}$ with finitely many
zeros and integrable inverse norm. -/
theorem invNormReparamLift_isolated_zeros_spec {q : UnitAddCircle → ℂ}
    (hq_cont : Continuous q) (hq_fin : {t : UnitAddCircle | q t = 0}.Finite)
    (hq_int : IntervalIntegrable (fun s : ℝ ↦ (‖q (s : UnitAddCircle)‖)⁻¹) volume 0 1) :
    let qL : ℝ → ℂ := fun s ↦ q (s : UnitAddCircle)
    (0 < ∫ s in (0 : ℝ)..1, (‖qL s‖)⁻¹) ∧
      (∀ a b : ℝ, IntervalIntegrable (fun s : ℝ ↦ (‖qL s‖)⁻¹) volume a b) ∧
      Continuous (invNormReparamLift qL) ∧
      StrictMono (invNormReparamLift qL) ∧
      Surjective (invNormReparamLift qL) ∧
      (∀ t : ℝ, invNormReparamLift qL (t + 1) = invNormReparamLift qL t + 1) ∧
      StrictMono (invNormReparamInvLift qL) ∧
      Continuous (invNormReparamInvLift qL) ∧
      (∀ t : ℝ, invNormReparamInvLift qL (invNormReparamLift qL t) = t) ∧
      (∀ τ : ℝ, invNormReparamLift qL (invNormReparamInvLift qL τ) = τ) ∧
      invNormReparamInvLift qL 0 = 0 ∧
      invNormReparamInvLift qL 1 = 1 ∧
      (∀ τ : ℝ, invNormReparamInvLift qL (τ + 1) = invNormReparamInvLift qL τ + 1) := by
  intro qL
  let w : ℝ → ℝ := fun s ↦ (‖qL s‖)⁻¹
  have hper_w : Periodic w 1 := fun s ↦ by
    change (‖q (((s + 1 : ℝ) : UnitAddCircle))‖)⁻¹ = (‖q (s : UnitAddCircle)‖)⁻¹
    rw [AddCircle.coe_add_period]
  have h01 : IntervalIntegrable w volume 0 (0 + 1) := by rwa [zero_add]
  have hint_all : ∀ a b : ℝ, IntervalIntegrable w volume a b := fun a b ↦
    hper_w.intervalIntegrable one_ne_zero h01 a b
  have hD_pos : 0 < ∫ s in (0 : ℝ)..1, w s :=
    integral_inv_norm_pos_of_lt hq_cont hq_fin hint_all zero_lt_one
  have hF_cont : Continuous (invNormReparamLift qL) := by
    rw [funext (invNormReparamLift_def qL)]
    exact (intervalIntegral.continuous_primitive hint_all 0).div_const _
  have hF_mono : StrictMono (invNormReparamLift qL) := fun a b hab ↦ by
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hint_all 0 a) (hint_all a b)
    have hpos_ab := integral_inv_norm_pos_of_lt hq_cont hq_fin hint_all hab
    have hdiff : invNormReparamLift qL b - invNormReparamLift qL a =
        (∫ s in a..b, w s) / ∫ s in (0 : ℝ)..1, w s := by
      rw [invNormReparamLift_def, invNormReparamLift_def, ← sub_div, ← hadj, add_sub_cancel_left]
    linarith [div_pos hpos_ab hD_pos]
  have hF0 : invNormReparamLift qL 0 = 0 := by simp [invNormReparamLift_def]
  have hF_shift : ∀ t : ℝ, invNormReparamLift qL (t + 1) = invNormReparamLift qL t + 1 := by
    intro t
    have hadj :=
      intervalIntegral.integral_add_adjacent_intervals (hint_all 0 t) (hint_all t (t + 1))
    have ht1 : (∫ s in t..(t + 1), w s) = ∫ s in (0 : ℝ)..1, w s := by
      simpa [zero_add] using hper_w.intervalIntegral_add_eq t 0
    rw [invNormReparamLift_def, invNormReparamLift_def, ← hadj, ht1, add_div, div_self hD_pos.ne']
  have hF_int : ∀ k : ℤ, invNormReparamLift qL k = k := fun k ↦ by
    simpa [hF0] using AddCircle.lift_add_int_mul (T := 1) hF_shift 0 k
  have hF_surj : Surjective (invNormReparamLift qL) := fun y ↦ by
    let k : ℤ := ⌊y⌋
    have hy_mem : y ∈ Icc (invNormReparamLift qL (k : ℝ))
        (invNormReparamLift qL ((k + 1 : ℤ) : ℝ)) := by
      rw [hF_int k, hF_int (k + 1)]; push_cast
      exact ⟨Int.floor_le y, (Int.lt_floor_add_one y).le⟩
    obtain ⟨t, _, hFt⟩ :=
      intermediate_value_Icc (by push_cast; linarith) hF_cont.continuousOn hy_mem
    exact ⟨t, hFt⟩
  let iso := StrictMono.orderIsoOfSurjective (invNormReparamLift qL) hF_mono hF_surj
  have hS_eq : invNormReparamInvLift qL = ⇑iso.symm := by
    rw [invNormReparamInvLift_def]
    split_ifs with h
    · rfl
    · exact (h ⟨hF_mono, hF_surj⟩).elim
  have hS_mono : StrictMono (invNormReparamInvLift qL) := hS_eq ▸ iso.symm.strictMono
  have hS_cont : Continuous (invNormReparamInvLift qL) := hS_eq ▸ iso.toHomeomorph.symm.continuous
  have hleft : ∀ t : ℝ, invNormReparamInvLift qL (invNormReparamLift qL t) = t := fun t ↦ by
    rw [hS_eq]; exact StrictMono.orderIsoOfSurjective_symm_apply_self _ hF_mono hF_surj t
  have hright : ∀ τ : ℝ, invNormReparamLift qL (invNormReparamInvLift qL τ) = τ := fun τ ↦ by
    rw [hS_eq]; exact iso.apply_symm_apply τ
  have hS0 : invNormReparamInvLift qL 0 = 0 := by simpa [hF0] using hleft 0
  have hS1 : invNormReparamInvLift qL 1 = 1 := by
    have hF1 : invNormReparamLift qL 1 = 1 := by simpa [hF0] using hF_shift 0
    simpa [hF1] using hleft 1
  have hS_shift : ∀ τ : ℝ, invNormReparamInvLift qL (τ + 1) = invNormReparamInvLift qL τ + 1 :=
    fun τ ↦ hF_mono.injective (by rw [hright, hF_shift, hright])
  exact ⟨hD_pos, hint_all, hF_cont, hF_mono, hF_surj, hF_shift, hS_mono, hS_cont, hleft, hright,
    hS0, hS1, hS_shift⟩

private lemma sub_le_mul_invNormReparamLift_sub {q : UnitAddCircle → ℂ}
    (hq_fin : {t : UnitAddCircle | q t = 0}.Finite)
    (hint : ∀ x y : ℝ, IntervalIntegrable (fun s : ℝ ↦ (‖q (s : UnitAddCircle)‖)⁻¹) volume x y)
    {D ε : ℝ} (hD_pos : 0 < D) (hε_pos : 0 < ε)
    (hD_eq : D = ∫ s in (0 : ℝ)..1, (‖q (s : UnitAddCircle)‖)⁻¹)
    {a b : ℝ} (hab : a < b)
    (hbd : ∀ s ∈ Icc a b, ‖q (s : UnitAddCircle)‖ ≤ ε / D) :
    b - a ≤ ε * (invNormReparamLift (fun s ↦ q (s : UnitAddCircle)) b -
      invNormReparamLift (fun s ↦ q (s : UnitAddCircle)) a) := by
  set qL : ℝ → ℂ := fun s ↦ q (s : UnitAddCircle)
  let w : ℝ → ℝ := fun s ↦ (‖qL s‖)⁻¹
  have hnull : volume (Icc a b ∩ {s : ℝ | qL s = 0}) = 0 :=
    (finite_zeros_Icc_of_circle_finite hq_fin a b).countable.measure_zero volume
  have hae : (fun _ : ℝ ↦ D / ε) ≤ᵐ[volume.restrict (Icc a b)] w := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs_not hs_Icc
    have hs_ne : qL s ≠ 0 := fun h0 ↦ hs_not ⟨hs_Icc, h0⟩
    exact (le_inv_comm₀ (div_pos hD_pos hε_pos) (norm_pos_iff.mpr hs_ne)).mpr
      (by simpa [inv_div] using hbd s hs_Icc)
  have hint_le := intervalIntegral.integral_mono_ae_restrict hab.le
    intervalIntegrable_const (hint a b) hae
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hadj := intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a b)
  have hF_diff : invNormReparamLift qL b - invNormReparamLift qL a =
      (∫ s in a..b, w s) / D := by
    rw [invNormReparamLift_def, invNormReparamLift_def, ← hD_eq, ← sub_div, ← hadj,
      add_sub_cancel_left]
  rw [hF_diff]
  have h1 : (b - a) * (D / ε) * (ε / D) ≤ (∫ s in a..b, w s) * (ε / D) :=
    mul_le_mul_of_nonneg_right hint_le (div_pos hε_pos hD_pos).le
  have h2 : (b - a) * (D / ε) * (ε / D) = b - a := by field_simp [hD_pos.ne', hε_pos.ne']
  have h3 : (∫ s in a..b, w s) * (ε / D) = ε * ((∫ s in a..b, w s) / D) := by ring
  linarith

/-- Derivative formula $\frac{d}{d\sigma}\tau_q^{-1}(\sigma) =
\left(\int_0^1 |q(s)|^{-1}\,ds\right) |z(\sigma)|^2$ for all $\sigma \in \mathbb{R}$ (including
collision times where $z(\sigma) = 0$) along any smooth Sundman lift $z(\tau)^2 =
q(\tau_q^{-1}(\tau))$. -/
theorem hasDerivAt_invNormReparamInvLift_of_sq_eq {q : UnitAddCircle → ℂ}
    (hq_cont : Continuous q) (hq_fin : {t : UnitAddCircle | q t = 0}.Finite)
    (hq_int : IntervalIntegrable (fun s : ℝ ↦ (‖q (s : UnitAddCircle)‖)⁻¹) volume 0 1)
    {z : ℝ → ℂ}
    (hsq : ∀ τ : ℝ, (z τ) ^ 2 =
      q (invNormReparamInvLift (fun s : ℝ ↦ q (s : UnitAddCircle)) τ : UnitAddCircle))
    (σ : ℝ) :
    HasDerivAt (invNormReparamInvLift (fun s ↦ q (s : UnitAddCircle)))
      ((∫ s in (0 : ℝ)..1, (‖q (s : UnitAddCircle)‖)⁻¹) * ‖z σ‖ ^ 2) σ := by
  set qL : ℝ → ℂ := fun s ↦ q (s : UnitAddCircle)
  let D : ℝ := ∫ s in (0 : ℝ)..1, (‖qL s‖)⁻¹
  obtain ⟨hD_pos, hint_all, _, _, _, _, hS_mono, hS_cont, _, hright, _, _, _⟩ :=
    invNormReparamLift_isolated_zeros_spec hq_cont hq_fin hq_int
  have hqL_cont : Continuous qL := hq_cont.comp continuous_quotient_mk'
  by_cases hz0 : z σ = 0
  · rw [hz0, norm_zero, zero_pow two_ne_zero, mul_zero, hasDerivAt_iff_tendsto_slope,
      Metric.tendsto_nhds]
    intro ε hε
    have hε' : 0 < ε / 2 := half_pos hε
    set t₀ := invNormReparamInvLift qL σ
    have hqt₀ : qL t₀ = 0 := by
      have h := hsq σ; rw [hz0, zero_pow two_ne_zero] at h; exact h.symm
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_lt hqL_cont.norm continuous_const) t₀
      (by dsimp; rw [hqt₀, norm_zero]; exact div_pos hε' hD_pos)
    have hev_S : ∀ᶠ τ in 𝓝[≠] σ, invNormReparamInvLift qL τ ∈ Metric.ball t₀ δ :=
      hS_cont.continuousAt.continuousWithinAt.tendsto (Metric.ball_mem_nhds t₀ hδ_pos)
    filter_upwards [hev_S, eventually_mem_nhdsWithin] with τ hτ_ball hτ_ne
    rw [slope_def_field, Real.dist_eq, sub_zero]
    set t := invNormReparamInvLift qL τ
    rcases lt_trichotomy σ τ with hlt | rfl | hgt
    · have htt₀ : t₀ < t := hS_mono hlt
      have hbd : ∀ s ∈ Icc t₀ t, ‖qL s‖ ≤ (ε / 2) / D := fun s hs ↦ (hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ_ball ⊢
        constructor <;> linarith [hs.1, hs.2, hτ_ball.1, hτ_ball.2])).le
      have hle := sub_le_mul_invNormReparamLift_sub hq_fin hint_all hD_pos hε' rfl htt₀ hbd
      rw [hright τ, hright σ] at hle
      have hpos_sub : 0 < τ - σ := sub_pos.mpr hlt
      have hdiv_le : (t - t₀) / (τ - σ) ≤ ε / 2 := (div_le_iff₀ hpos_sub).mpr (by linarith)
      rw [abs_of_pos (div_pos (sub_pos.mpr htt₀) hpos_sub)]
      linarith
    · exact (hτ_ne rfl).elim
    · have htt₀ : t < t₀ := hS_mono hgt
      have hbd : ∀ s ∈ Icc t t₀, ‖qL s‖ ≤ (ε / 2) / D := fun s hs ↦ (hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ_ball ⊢
        constructor <;> linarith [hs.1, hs.2, hτ_ball.1, hτ_ball.2])).le
      have hle := sub_le_mul_invNormReparamLift_sub hq_fin hint_all hD_pos hε' rfl htt₀ hbd
      rw [hright σ, hright τ] at hle
      have hpos_sub : 0 < σ - τ := sub_pos.mpr hgt
      have hdiv_le : (t₀ - t) / (σ - τ) ≤ ε / 2 := (div_le_iff₀ hpos_sub).mpr (by linarith)
      have heq_neg : (t - t₀) / (τ - σ) = (t₀ - t) / (σ - τ) := by
        field_simp [hpos_sub.ne', (sub_neg.mpr hgt).ne]; ring
      rw [heq_neg, abs_of_pos (div_pos (sub_pos.mpr htt₀) hpos_sub)]
      linarith
  · set t₀ := invNormReparamInvLift qL σ
    have hqt₀ : qL t₀ ≠ 0 := by
      have h := hsq σ; intro h0; apply pow_ne_zero 2 hz0; rw [h]; exact h0
    have hw_meas : StronglyMeasurableAtFilter (fun s : ℝ ↦ (‖qL s‖)⁻¹) (𝓝 t₀) :=
      hqL_cont.norm.measurable.inv.stronglyMeasurable.stronglyMeasurableAtFilter
    have hw_contAt : ContinuousAt (fun s : ℝ ↦ (‖qL s‖)⁻¹) t₀ :=
      hqL_cont.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr hqt₀)
    have hF_deriv : HasDerivAt (invNormReparamLift qL) ((‖qL t₀‖)⁻¹ / D) t₀ := by
      rw [funext (invNormReparamLift_def qL)]
      exact (intervalIntegral.integral_hasDerivAt_right (hint_all 0 t₀) hw_meas hw_contAt).div_const
        D
    have hf'_ne : (‖qL t₀‖)⁻¹ / D ≠ 0 :=
      div_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hqt₀)) hD_pos.ne'
    have hinv_d := HasDerivAt.of_local_left_inverse hS_cont.continuousAt hF_deriv hf'_ne
      (Filter.Eventually.of_forall hright)
    refine hinv_d.congr_deriv ?_
    have hnorm_eq : ‖qL t₀‖ = ‖z σ‖ ^ 2 := by
      change ‖q (t₀ : UnitAddCircle)‖ = ‖z σ‖ ^ 2
      rw [← hsq σ, norm_pow]
    rw [hnorm_eq, inv_div, div_inv_eq_mul]

/-- **Converse blow-up reconstruction**: given a continuous circle loop $q : S^1 \to \mathbb{C}$
with finitely many zeros, integrable $|q|^{-1}$, and a smooth curve $z : \mathbb{R} \to \mathbb{C}$
satisfying $z(\tau)^2 = q(\tau_q^{-1}(\tau))$, $z$ has positive $L^2$ norm squared equal to
$\left(\int_0^1 |q(s)|^{-1}\,ds\right)^{-1}$, $1$-periodic norm, finitely many zeros in $[0, 1]$,
and satisfies `reparamLift z = invNormReparamInvLift qL`,
`reparamInvLift z = invNormReparamLift qL`, and `blownUpCurve z = qL`. -/
theorem converse_blownUpCurve_reconstruction {q : UnitAddCircle → ℂ}
    (hq_cont : Continuous q) (hq_fin : {t : UnitAddCircle | q t = 0}.Finite)
    (hq_int : IntervalIntegrable (fun s : ℝ ↦ (‖q (s : UnitAddCircle)‖)⁻¹) volume 0 1)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hsq : ∀ τ : ℝ, (z τ) ^ 2 =
      q (invNormReparamInvLift (fun s : ℝ ↦ q (s : UnitAddCircle)) τ : UnitAddCircle)) :
    let qL : ℝ → ℂ := fun s ↦ q (s : UnitAddCircle)
    0 < normSqIntegral z ∧
      normSqIntegral z = (∫ s in (0 : ℝ)..1, (‖qL s‖)⁻¹)⁻¹ ∧
      (∀ τ : ℝ, ‖z (τ + 1)‖ = ‖z τ‖) ∧
      (Icc (0 : ℝ) 1 ∩ {τ : ℝ | z τ = 0}).Finite ∧
      reparamLift z = invNormReparamInvLift qL ∧
      reparamInvLift z = invNormReparamLift qL ∧
      blownUpCurve z = qL := by
  intro qL
  let D : ℝ := ∫ s in (0 : ℝ)..1, (‖qL s‖)⁻¹
  obtain ⟨hD_pos, _, _, _, _, _, hS_mono, _, hleft, _, hS0, hS1, hS_shift⟩ :=
    invNormReparamLift_isolated_zeros_spec hq_cont hq_fin hq_int
  have hS_deriv : ∀ σ : ℝ, HasDerivAt (invNormReparamInvLift qL) (D * ‖z σ‖ ^ 2) σ :=
    hasDerivAt_invNormReparamInvLift_of_sq_eq hq_cont hq_fin hq_int hsq
  have hS_int : ∀ τ : ℝ, D * (∫ σ in (0 : ℝ)..τ, ‖z σ‖ ^ 2) = invNormReparamInvLift qL τ := by
    intro τ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun σ _ ↦ hS_deriv σ)
      ((continuous_const.mul (hz.continuous.norm.pow 2)).intervalIntegrable 0 τ)
    rw [intervalIntegral.integral_const_mul, hS0, sub_zero] at hftc
    exact hftc
  have hD_mul_norm : D * normSqIntegral z = 1 := by
    rw [normSqIntegral_def, hS_int 1, hS1]
  have hnorm_eq : normSqIntegral z = D⁻¹ := eq_inv_of_mul_eq_one_right hD_mul_norm
  have hpos : 0 < normSqIntegral z := hnorm_eq ▸ inv_pos.mpr hD_pos
  have hrep : reparamLift z = invNormReparamInvLift qL := by
    ext τ
    rw [reparamLift_def, hnorm_eq, div_inv_eq_mul, mul_comm, hS_int τ]
  have hper : ∀ τ : ℝ, ‖z (τ + 1)‖ = ‖z τ‖ := fun τ ↦ by
    have h1 := congrArg norm (hsq (τ + 1))
    have h2 := congrArg norm (hsq τ)
    rw [norm_pow, hS_shift τ, AddCircle.coe_add_period, ← h2, norm_pow] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
  have hfin_z : (Icc (0 : ℝ) 1 ∩ {τ : ℝ | z τ = 0}).Finite := by
    have himg_sub : invNormReparamInvLift qL '' (Icc (0 : ℝ) 1 ∩ {τ : ℝ | z τ = 0}) ⊆
        Icc (0 : ℝ) 1 ∩ {s : ℝ | q (s : UnitAddCircle) = 0} := by
      rintro s ⟨τ, ⟨⟨h0, h1⟩, hzτ⟩, rfl⟩
      refine ⟨⟨hS0 ▸ hS_mono.monotone h0, hS1 ▸ hS_mono.monotone h1⟩, ?_⟩
      have h := hsq τ
      rw [hzτ, zero_pow two_ne_zero] at h
      exact h.symm
    exact Set.Finite.of_finite_image
      ((finite_zeros_Icc_of_circle_finite hq_fin 0 1).subset himg_sub)
      (hS_mono.injective.injOn)
  have hinv : reparamInvLift z = invNormReparamLift qL := by
    ext t
    have h1 := reparamInvLift_reparamLift hz hper hpos hfin_z (invNormReparamLift qL t)
    rwa [hrep, hleft t] at h1
  have hcurve : blownUpCurve z = qL := by
    ext t
    rw [blownUpCurve_apply, hinv, hsq (invNormReparamLift qL t), hleft t]
  exact ⟨hpos, hnorm_eq, hper, hfin_z, hrep, hinv, hcurve⟩

/-! ### 2. Converse ODE-to-Delay Regularization Theorem -/

private lemma contDiff_norm_sq_curve_local {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun s ↦ ‖f s‖ ^ 2) := by
  have heq : (fun s ↦ ‖f s‖ ^ 2) = fun s ↦ (f s).re ^ 2 + (f s).im ^ 2 := by
    ext s; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [heq]
  exact ((Complex.reCLM.contDiff.comp hf).pow 2).add ((Complex.imCLM.contDiff.comp hf).pow 2)

private lemma hasDerivAt_norm_sq_curve_local {f : ℝ → ℂ} {f' : ℂ} {τ : ℝ}
    (hf : HasDerivAt f f' τ) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (f τ * conj f').re) τ := by
  have heq : (fun s ↦ ‖f s‖ ^ 2) = fun s ↦ (f s).re * (f s).re + (f s).im * (f s).im := by
    ext s; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [heq]
  have hre : HasDerivAt (fun s ↦ (f s).re) f'.re τ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hf
  have him : HasDerivAt (fun s ↦ (f s).im) f'.im τ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ hf
  refine ((hre.mul hre).add (him.mul him)).congr_deriv ?_
  simp only [mul_re, conj_re, conj_im]; ring

private lemma deriv_deriv_norm_sq_at_zero {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) {τ₀ : ℝ}
    (hz0 : z τ₀ = 0) :
    deriv (deriv (fun s ↦ ‖z s‖ ^ 2)) τ₀ = 2 * ‖deriv z τ₀‖ ^ 2 := by
  have hdz_cd : ContDiff ℝ ∞ (deriv z) := (contDiff_infty_iff_deriv.mp hz).2
  have hd1 : deriv (fun s ↦ ‖z s‖ ^ 2) = fun s ↦ 2 * (z s * conj (deriv z s)).re :=
    funext fun s ↦ (hasDerivAt_norm_sq_curve_local
      (hz.differentiable (by simp) s).hasDerivAt).deriv
  rw [hd1]
  have hz_d : HasDerivAt z (deriv z τ₀) τ₀ := (hz.differentiable (by simp) τ₀).hasDerivAt
  have hdz_d : HasDerivAt (deriv z) (deriv (deriv z) τ₀) τ₀ :=
    (hdz_cd.differentiable (by simp) τ₀).hasDerivAt
  have hconj_d : HasDerivAt (fun s ↦ conj (deriv z s)) (conj (deriv (deriv z) τ₀)) τ₀ :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ₀ hdz_d
  have hprod_d : HasDerivAt (fun s ↦ 2 * (z s * conj (deriv z s)).re)
      (2 * (deriv z τ₀ * conj (deriv z τ₀) + z τ₀ * conj (deriv (deriv z) τ₀)).re) τ₀ :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ₀ (hz_d.mul hconj_d)).const_mul 2
  rw [hprod_d.deriv, hz0, zero_mul, add_zero, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

private lemma timeDerivElectric_eq_fderiv {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    (s : ℝ) {q : ℂ} (hq : q ∈ Q₀) :
    timeDerivElectric E s q = fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (q, s) (0, 1) := by
  have hElift := (isSmoothElectricPotential_iff_contDiffOn hQ₀ E).mp hE
  have hd_pair : DifferentiableAt ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (q, s) :=
    (hElift.contDiffAt ((hQ₀.prod isOpen_univ).mem_nhds ⟨hq, trivial⟩)).differentiableAt (by simp)
  rw [timeDerivElectric_def]
  exact (hd_pair.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s q).prodMk (hasDerivAt_id s))).deriv

private lemma fderiv_electricPotentialAt_eq {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    (s : ℝ) {q : ℂ} (hq : q ∈ Q₀) (v : ℂ) :
    fderiv ℝ (electricPotentialAt E (s : UnitAddCircle)) q v =
      fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (q, s) (v, 0) := by
  have hElift := (isSmoothElectricPotential_iff_contDiffOn hQ₀ E).mp hE
  have hd_pair : DifferentiableAt ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (q, s) :=
    (hElift.contDiffAt ((hQ₀.prod isOpen_univ).mem_nhds ⟨hq, trivial⟩)).differentiableAt (by simp)
  rw [show electricPotentialAt E (s : UnitAddCircle) =
      (fun p : ℂ × ℝ ↦ E p.1 p.2) ∘ (fun x : ℂ ↦ (x, s)) from
    funext fun x ↦ electricPotentialAt_apply E (s : UnitAddCircle) x]
  exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v)
    (HasFDerivAt.comp (f := fun x : ℂ ↦ (x, s)) q hd_pair.hasFDerivAt
      ((hasFDerivAt_id q).prodMk (hasFDerivAt_const s q))).fderiv

private lemma continuous_timeDerivElectric_comp {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {γ : ℝ → ℂ} {θ : ℝ → ℝ} (hγ : Continuous γ) (hθ : Continuous θ) (hm : ∀ s, γ s ∈ Q₀) :
    Continuous (fun s : ℝ ↦ timeDerivElectric E (θ s) (γ s)) := by
  have hElift := (isSmoothElectricPotential_iff_contDiffOn hQ₀ E).mp hE
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2)) (Q₀ ×ˢ univ) :=
    hElift.fderiv_of_isOpen (hQ₀.prod isOpen_univ) (by simp)
  rw [show (fun s : ℝ ↦ timeDerivElectric E (θ s) (γ s)) =
      fun s : ℝ ↦ fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (γ s, θ s) (0, 1) from
    funext fun s ↦ timeDerivElectric_eq_fderiv hQ₀ hE (θ s) (hm s)]
  exact (hfd_cd.continuousOn.comp_continuous (hγ.prodMk hθ)
    fun s ↦ ⟨hm s, trivial⟩).clm_apply continuous_const

private lemma contDiff_regularizedFirstIntegral {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) :
    ContDiff ℝ ∞ (regularizedFirstIntegral E z) := by
  have hdz_cd : ContDiff ℝ ∞ (deriv z) := (contDiff_infty_iff_deriv.mp hz).2
  have hElift := (isSmoothElectricPotential_iff_contDiffOn hQ₀ E).mp hE
  have hpair_cd : ContDiff ℝ ∞ (fun τ : ℝ ↦ ((z τ) ^ 2, reparamLift z τ)) :=
    (hz.pow 2).prodMk (contDiff_reparamLift hz)
  have hE_cd : ContDiff ℝ ∞ (fun τ : ℝ ↦ E ((z τ) ^ 2) (reparamLift z τ : UnitAddCircle)) :=
    hElift.comp_contDiff hpair_cd fun τ ↦ ⟨hm τ, trivial⟩
  have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2)) (Q₀ ×ˢ univ) :=
    hElift.fderiv_of_isOpen (hQ₀.prod isOpen_univ) le_rfl
  have hg_cd : ContDiff ℝ ∞ (fun σ : ℝ ↦
      timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2) := by
    have h1 : ContDiff ℝ ∞ (fun σ : ℝ ↦ timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2)) := by
      rw [show (fun σ : ℝ ↦ timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2)) =
        fun σ : ℝ ↦ fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) ((z σ) ^ 2, reparamLift z σ) (0, 1) from
          funext fun σ ↦ timeDerivElectric_eq_fderiv hQ₀ hE _ (hm σ)]
      exact (hfd_cd.comp_contDiff hpair_cd fun σ ↦ ⟨hm σ, trivial⟩).clm_apply contDiff_const
    exact h1.mul (contDiff_norm_sq_curve_local hz)
  have hup_cd : ContDiff ℝ ∞ (fun τ : ℝ ↦
      ∫ σ in τ..1, timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2) := by
    let g_td := fun σ : ℝ ↦ timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2
    have hd : deriv (fun τ ↦ ∫ σ in (1 : ℝ)..τ, g_td σ) = g_td :=
      funext fun τ ↦ (hg_cd.continuous.integral_hasStrictDerivAt 1 τ).hasDerivAt.deriv
    have h1 : ContDiff ℝ ∞ (fun τ ↦ -∫ σ in (1 : ℝ)..τ, g_td σ) :=
      (contDiff_infty_iff_deriv.mpr
        ⟨fun τ ↦ (hg_cd.continuous.integral_hasStrictDerivAt 1 τ).hasDerivAt.differentiableAt,
          hd ▸ hg_cd⟩).neg
    rwa [show (fun τ ↦ ∫ σ in τ..1, g_td σ) = fun τ ↦ -∫ σ in (1 : ℝ)..τ, g_td σ from
      funext fun τ ↦ intervalIntegral.integral_symm 1 τ]
  rw [funext (regularizedFirstIntegral_def E z)]
  exact ((contDiff_const.mul (contDiff_norm_sq_curve_local hdz_cd)).sub
    (contDiff_const.mul (contDiff_norm_sq_curve_local hz))).add
    ((hE_cd.add (contDiff_const.mul hup_cd)).mul (contDiff_norm_sq_curve_local hz))

private lemma continuous_delayEqRHS_of_continuousOn_B {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) :
    Continuous (delayEqRHS B E z) := by
  have hdz_cd : ContDiff ℝ ∞ (deriv z) := (contDiff_infty_iff_deriv.mp hz).2
  have hElift := (isSmoothElectricPotential_iff_contDiffOn hQ₀ E).mp hE
  have hpair_cont : Continuous (fun τ : ℝ ↦ ((z τ) ^ 2, reparamLift z τ)) :=
    (hz.continuous.pow 2).prodMk (contDiff_reparamLift hz).continuous
  have hE_cont : Continuous (fun τ : ℝ ↦ E ((z τ) ^ 2) (reparamLift z τ : UnitAddCircle)) :=
    hElift.continuousOn.comp_continuous hpair_cont fun τ ↦ ⟨hm τ, trivial⟩
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2)) (Q₀ ×ˢ univ) :=
    hElift.fderiv_of_isOpen (hQ₀.prod isOpen_univ) (by simp)
  have hpt_cont : Continuous fun τ : ℝ ↦
      fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) ((z τ) ^ 2, reparamLift z τ) :=
    hfd_cd.continuousOn.comp_continuous hpair_cont fun τ ↦ ⟨hm τ, trivial⟩
  have htd_cont : Continuous (fun σ : ℝ ↦
      timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2) :=
    (continuous_timeDerivElectric_comp hQ₀ hE (hz.continuous.pow 2)
      (contDiff_reparamLift hz).continuous hm).mul (hz.continuous.norm.pow 2)
  have hup_cont : Continuous (fun τ : ℝ ↦
      ∫ σ in τ..1, timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2) := by
    rw [show (fun τ : ℝ ↦
        ∫ σ in τ..1, timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2) =
      fun τ ↦ -∫ σ in (1 : ℝ)..τ,
        timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2 from
      funext fun τ ↦ intervalIntegral.integral_symm 1 τ]
    exact (intervalIntegral.differentiable_integral_of_continuous (a := 1) htd_cont).continuous.neg
  have hgrad_cont : Continuous (fun τ : ℝ ↦
      complexGrad (electricPotentialAt E (reparamLift z τ : UnitAddCircle)) ((z τ) ^ 2)) := by
    have heq : (fun τ : ℝ ↦
        complexGrad (electricPotentialAt E (reparamLift z τ : UnitAddCircle)) ((z τ) ^ 2)) =
      fun τ : ℝ ↦
        (fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) ((z τ) ^ 2, reparamLift z τ) (1, 0) : ℂ) +
          I * (fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) ((z τ) ^ 2, reparamLift z τ) (I, 0) : ℂ) :=
      funext fun τ ↦ by
        rw [complexGrad_def, fderiv_electricPotentialAt_eq hQ₀ hE _ (hm τ) 1,
          fderiv_electricPotentialAt_eq hQ₀ hE _ (hm τ) I]
    rw [heq]
    exact (Complex.continuous_ofReal.comp (hpt_cont.clm_apply continuous_const)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (hpt_cont.clm_apply continuous_const)))
  have he1 : Continuous (epsilonField1 E z) := by
    rw [funext (epsilonField1_def E z)]
    exact (Complex.continuous_ofReal.comp (continuous_const.mul hup_cont)).mul hz.continuous
  have he2 : Continuous (epsilonField2 E z) := by
    rw [funext (epsilonField2_def E z)]
    exact ((Complex.continuous_ofReal.comp (hz.continuous.norm.pow 2)).mul hgrad_cont).mul
      (Complex.continuous_conj.comp hz.continuous)
  have he3 : Continuous (epsilonField3 E z) := by
    rw [funext (epsilonField3_def E z)]
    exact (Complex.continuous_ofReal.comp hE_cont).mul hz.continuous
  have heps : Continuous (epsilonField E z) := by
    rw [funext (epsilonField_def E z)]; exact (he1.add he2).add he3
  have hB_cont : Continuous (fun τ ↦ B ((z τ) ^ 2)) :=
    hB.comp_continuous (hz.continuous.pow 2) hm
  rw [funext (delayEqRHS_def B E z)]
  exact ((heps.neg.div_const _).sub
    (((Complex.continuous_ofReal.comp
      (((hz.continuous.norm.pow 2).mul hB_cont).div_const _)).mul continuous_const).mul
      hdz_cd.continuous)).add (continuous_const.mul hz.continuous)

private lemma hasDerivAt_unregFirstIntegral_zero {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {q : UnitAddCircle → ℂ} (hq_cont : Continuous q) (hq_mem : ∀ t : UnitAddCircle, q t ∈ Q₀)
    (hq_cd : ContDiffOn ℝ ∞ (fun s : ℝ ↦ q (s : UnitAddCircle))
      {s : ℝ | q (s : UnitAddCircle) ≠ 0})
    (hq_ode : ∀ t : ℝ, q (t : UnitAddCircle) ≠ 0 →
      deriv (deriv (fun s : ℝ ↦ q (s : UnitAddCircle))) t +
        (B (q (t : UnitAddCircle)) : ℂ) * Complex.I *
          deriv (fun s : ℝ ↦ q (s : UnitAddCircle)) t +
        q (t : UnitAddCircle) / (‖q (t : UnitAddCircle)‖ : ℂ) ^ 3 +
        complexGrad (electricPotentialAt E (t : UnitAddCircle)) (q (t : UnitAddCircle)) = 0)
    {s : ℝ} (hqs : q (s : UnitAddCircle) ≠ 0) :
    let qL : ℝ → ℂ := fun u ↦ q (u : UnitAddCircle)
    HasDerivAt (fun u : ℝ ↦
      (‖deriv qL u‖ ^ 2 / 2 + E (qL u) (u : UnitAddCircle) +
        ∫ v in u..(1 : ℝ), timeDerivElectric E v (qL v)) - (‖qL u‖)⁻¹) 0 s := by
  intro qL
  have hqL_cont : Continuous qL := hq_cont.comp continuous_quotient_mk'
  have hq_open : IsOpen {u : ℝ | qL u ≠ 0} := isOpen_ne.preimage hqL_cont
  have hq_at : ContDiffAt ℝ ∞ qL s := (hq_cd s hqs).contDiffAt (hq_open.mem_nhds hqs)
  have hdq : HasDerivAt qL (deriv qL s) s := (hq_at.differentiableAt (by simp)).hasDerivAt
  have hddq : HasDerivAt (deriv qL) (deriv (deriv qL) s) s :=
    ((hq_at.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt
  have hkin : HasDerivAt (fun u : ℝ ↦ ‖deriv qL u‖ ^ 2 / 2)
      ((deriv qL s * conj (deriv (deriv qL) s)).re) s :=
    ((hasDerivAt_norm_sq_curve_local hddq).div_const 2).congr_deriv (by ring)
  have hElift := (isSmoothElectricPotential_iff_contDiffOn hQ₀ E).mp hE
  have helec : HasDerivAt (fun u : ℝ ↦ E (qL u) (u : UnitAddCircle))
      ((deriv qL s * conj (complexGrad (electricPotentialAt E (s : UnitAddCircle)) (qL s))).re +
        timeDerivElectric E s (qL s)) s := by
    have hd_pair : DifferentiableAt ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (qL s, s) :=
      (hElift.contDiffAt ((hQ₀.prod isOpen_univ).mem_nhds
        ⟨hq_mem (s : UnitAddCircle), trivial⟩)).differentiableAt (by simp)
    have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ ↦ (qL u, u)) s hd_pair.hasFDerivAt
      (hdq.prodMk (hasDerivAt_id s))
    have hpart_q := fderiv_electricPotentialAt_eq hQ₀ hE s (hq_mem (s : UnitAddCircle)) (deriv qL s)
    have hpart_t := timeDerivElectric_eq_fderiv hQ₀ hE s (hq_mem (s : UnitAddCircle))
    refine hcomp.congr_deriv ?_
    have hdec : (deriv qL s, (1 : ℝ)) = (deriv qL s, (0 : ℝ)) + ((0 : ℂ), (1 : ℝ)) := by
      ext <;> simp
    rw [hdec, map_add, ← hpart_q, ← hpart_t, re_mul_conj_complexGrad]
  have htd_cont := continuous_timeDerivElectric_comp hQ₀ hE hqL_cont continuous_id
    fun u ↦ hq_mem (u : UnitAddCircle)
  have hint_d : HasDerivAt (fun u : ℝ ↦ ∫ v in u..(1 : ℝ), timeDerivElectric E v (qL v))
      (-timeDerivElectric E s (qL s)) s := by
    rw [show (fun u : ℝ ↦ ∫ v in u..(1 : ℝ), timeDerivElectric E v (qL v)) =
      fun u : ℝ ↦ -∫ v in (1 : ℝ)..u, timeDerivElectric E v (qL v) from
        funext fun u ↦ intervalIntegral.integral_symm 1 u]
    exact (htd_cont.integral_hasStrictDerivAt 1 s).hasDerivAt.neg
  have hinv_d : HasDerivAt (fun u : ℝ ↦ (‖qL u‖)⁻¹)
      (-(deriv qL s * conj (qL s / (‖qL s‖ : ℂ) ^ 3)).re) s := by
    refine ((hasFDerivAt_inv_norm hqs).comp_hasDerivAt s hdq).congr_deriv ?_
    have hdiv : qL s / (‖qL s‖ : ℂ) ^ 3 = (((‖qL s‖ ^ 3)⁻¹ : ℝ) : ℂ) * qL s := by
      push_cast; ring
    rw [hdiv]
    simp only [smul_apply, innerSL_apply_apply, Complex.inner, smul_eq_mul,
      map_mul, conj_ofReal, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im]
    ring
  refine (((hkin.add helec).add hint_d).sub hinv_d).congr_deriv ?_
  have hs_ode := hq_ode s hqs
  change deriv (deriv qL) s + (B (qL s) : ℂ) * I * deriv qL s +
      qL s / (‖qL s‖ : ℂ) ^ 3 +
      complexGrad (electricPotentialAt E (s : UnitAddCircle)) (qL s) = 0 at hs_ode
  have hsum : deriv (deriv qL) s +
      complexGrad (electricPotentialAt E (s : UnitAddCircle)) (qL s) +
      qL s / (‖qL s‖ : ℂ) ^ 3 = -((B (qL s) : ℂ) * I * deriv qL s) := by
    linear_combination hs_ode
  have halg :
      ((deriv qL s * conj (deriv (deriv qL) s)).re +
          ((deriv qL s *
              conj (complexGrad (electricPotentialAt E (s : UnitAddCircle)) (qL s))).re +
            timeDerivElectric E s (qL s)) +
          -timeDerivElectric E s (qL s)) -
        -(deriv qL s * conj (qL s / (‖qL s‖ : ℂ) ^ 3)).re =
        (deriv qL s *
          conj (deriv (deriv qL) s +
            complexGrad (electricPotentialAt E (s : UnitAddCircle)) (qL s) +
            qL s / (‖qL s‖ : ℂ) ^ 3)).re := by
    simp only [map_add, mul_add, add_re]; ring
  rw [halg, hsum, map_neg, mul_neg, neg_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma regularizedFirstIntegral_sub_one_eq_of_ne_zero {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hper : ∀ τ, ‖z (τ + 1)‖ = ‖z τ‖)
    (hpos : 0 < normSqIntegral z) (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite)
    (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) {τ : ℝ} (hzτ : z τ ≠ 0) :
    let qL := blownUpCurve z
    regularizedFirstIntegral E z τ - 1 =
      ‖z τ‖ ^ 2 *
        (((‖deriv qL (reparamLift z τ)‖ ^ 2 / 2 +
            E (qL (reparamLift z τ)) (reparamLift z τ : UnitAddCircle) +
            ∫ u in (reparamLift z τ)..(1 : ℝ), timeDerivElectric E u (qL u)) -
          (‖qL (reparamLift z τ)‖)⁻¹) -
        (loopElectricMean E qL + loopElectricMoment E qL +
          normSqIntegral (deriv qL) / 2 - ∫ s in (0 : ℝ)..1, (‖qL s‖)⁻¹)) := by
  intro qL
  set t := reparamLift z τ
  have hinv_t : reparamInvLift z t = τ := reparamInvLift_reparamLift hz hper hpos hfin τ
  have hne_t : z (reparamInvLift z t) ≠ 0 := by rwa [hinv_t]
  have hdq : ‖deriv qL t‖ ^ 2 = 4 * normSqIntegral z ^ 2 * ‖deriv z τ‖ ^ 2 / ‖z τ‖ ^ 2 := by
    rw [deriv_blownUpCurve hz hper hpos hfin hne_t, hinv_t, norm_div, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hpos.le, Complex.norm_conj]
    ring
  have hkin_pt : 2 * normSqIntegral z ^ 2 * ‖deriv z τ‖ ^ 2 =
      ‖z τ‖ ^ 2 * (‖deriv qL t‖ ^ 2 / 2) := by
    have hnorm_ne : ‖z τ‖ ≠ 0 := norm_ne_zero_iff.mpr hzτ
    rw [hdq]; field_simp [hnorm_ne]; ring
  have hkin_int : normSqIntegral (deriv qL) =
      4 * normSqIntegral z * normSqIntegral (deriv z) := by
    rw [normSqIntegral_def, (integral_norm_deriv_blownUpCurve_sq hz hper hpos hfin).2,
      ← normSqIntegral_def]
  have hcoul_int : (∫ s in (0 : ℝ)..1, (‖qL s‖)⁻¹) = (normSqIntegral z)⁻¹ :=
    (integral_inv_norm_blownUpCurve hz hper hpos hfin).2
  have hmean : loopElectricMean E qL = electricPart E z :=
    loopElectricMean_blownUpCurve hz hper hpos hfin E
  have hmom : loopElectricMoment E qL = electricAuxPart E z :=
    loopElectricMoment_blownUpCurve hz hper hpos hfin E
  have hconst_eq :
      2 * normSqIntegral z ^ 2 *
        (normSqIntegral (deriv z) / normSqIntegral z +
          (electricPart E z + electricAuxPart E z) / (2 * normSqIntegral z ^ 2) -
          1 / (2 * normSqIntegral z ^ 3)) =
      loopElectricMean E qL + loopElectricMoment E qL +
        normSqIntegral (deriv qL) / 2 - ∫ s in (0 : ℝ)..1, (‖qL s‖)⁻¹ := by
    rw [hmean, hmom, hkin_int, hcoul_int]; field_simp [hpos.ne']; ring
  have he1 := epsilonField1_reparamInvLift_div hQ₀ hE hz hper hpos hfin hm hne_t
  rw [hinv_t, epsilonField1_def, mul_div_cancel_right₀ _ hzτ] at he1
  have he1_re : (normSqIntegral z)⁻¹ *
      (∫ σ in τ..1, timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2) =
      ∫ u in t..1, timeDerivElectric E u (qL u) := Complex.ofReal_injective he1
  have hqL_t : qL t = (z τ) ^ 2 := by dsimp [qL]; rw [blownUpCurve_apply, hinv_t]
  have h1_eq : (1 : ℝ) = ‖z τ‖ ^ 2 * (‖qL t‖)⁻¹ := by
    rw [hqL_t, norm_pow, mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hzτ))]
  rw [regularizedFirstIntegral_def, hkin_pt, hconst_eq, he1_re, ← hqL_t]
  linear_combination -h1_eq

private lemma exists_radius_zero_singleton_of_finite {z : ℝ → ℂ} {τ₀ : ℝ}
    (hfin : (Icc (τ₀ - 1) (τ₀ + 1) ∩ {τ : ℝ | z τ = 0}).Finite) :
    ∃ δ > (0 : ℝ), ∀ τ ∈ Ioo (τ₀ - δ) (τ₀ + δ), z τ = 0 → τ = τ₀ := by
  let S : Set ℝ := (Icc (τ₀ - 1) (τ₀ + 1) ∩ {τ : ℝ | z τ = 0}) \ {τ₀}
  have hS_closed : IsClosed S := (hfin.subset sdiff_subset).isClosed
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hS_closed.isOpen_compl τ₀ fun h ↦ h.2 rfl
  let δ : ℝ := min r (1 / 2)
  refine ⟨δ, lt_min hr_pos (by norm_num), fun τ hτ hzτ ↦ ?_⟩
  by_contra hne
  have hδ_le1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_ler : δ ≤ r := min_le_left _ _
  exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hτ.1],
    by linarith [hτ.2]⟩) ⟨⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hzτ⟩, hne⟩

/-- **Converse ODE-to-delay regularization theorem**: for every collisional periodic solution
`IsCollisionalPeriodicOrbit Q₀ B E q` on an open set `Q₀` with continuous `B` and smooth electric
potential `E`, any smooth Sundman square-root lift `z` (`z(τ)^2 = q(τ_q⁻¹(τ))`) satisfies the
regularized second-order delay equation `SatisfiesDelayEq B E z` on all of `ℝ`. -/
theorem satisfiesDelayEq_of_isCollisionalPeriodicOrbit {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) {q : UnitAddCircle → ℂ}
    (hq : IsCollisionalPeriodicOrbit Q₀ B E q)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hsq : ∀ τ : ℝ, (z τ) ^ 2 =
      q (invNormReparamInvLift (fun s : ℝ ↦ q (s : UnitAddCircle)) τ : UnitAddCircle)) :
    SatisfiesDelayEq B E z := by
  obtain ⟨hq_cont, hq_mem, hq_fin, hq_cd, hq_ode, hq_asymp, hq_int, _⟩ := hq
  obtain ⟨hpos, _, hper, hfin_z, hrep0, _, hcurve0⟩ :=
    converse_blownUpCurve_reconstruction hq_cont hq_fin hq_int hz hsq
  obtain ⟨_, _, _, _, _, _, hS_mono, _, _, _, _, _, _⟩ :=
    invNormReparamLift_isolated_zeros_spec hq_cont hq_fin hq_int
  set qL : ℝ → ℂ := fun s ↦ q (s : UnitAddCircle)
  have hrep : reparamLift z = invNormReparamInvLift qL := hrep0
  have hcurve : blownUpCurve z = qL := hcurve0
  have hm : ∀ τ : ℝ, (z τ) ^ 2 ∈ Q₀ := fun τ ↦ by rw [hsq τ]; exact hq_mem _
  have hfin_any : ∀ a b : ℝ, (Icc a b ∩ {τ : ℝ | z τ = 0}).Finite := fun a b ↦ by
    have himg : invNormReparamInvLift qL '' (Icc a b ∩ {τ : ℝ | z τ = 0}) ⊆
        Icc (invNormReparamInvLift qL a) (invNormReparamInvLift qL b) ∩
          {s : ℝ | q (s : UnitAddCircle) = 0} := by
      rintro s ⟨τ, ⟨⟨ha, hb⟩, hzτ⟩, rfl⟩
      refine ⟨⟨hS_mono.monotone ha, hS_mono.monotone hb⟩, ?_⟩
      have h := hsq τ; rw [hzτ, zero_pow two_ne_zero] at h; exact h.symm
    exact Set.Finite.of_finite_image
      ((finite_zeros_Icc_of_circle_finite hq_fin _ _).subset himg) hS_mono.injective.injOn
  have hdz_ne : ∀ τ₀ : ℝ, z τ₀ = 0 → deriv z τ₀ ≠ 0 := by
    intro τ₀ hz0
    obtain ⟨δ, hδ_pos, hiso⟩ := exists_radius_zero_singleton_of_finite (hfin_any _ _)
    set t₀ := reparamLift z τ₀
    have hqt₀ : q (t₀ : UnitAddCircle) = 0 := by
      have h := hsq τ₀; rw [← hrep, hz0, zero_pow two_ne_zero] at h; exact h.symm
    have hrep_mono : StrictMono (reparamLift z) := hrep.symm ▸ hS_mono
    have htend_t : Tendsto (reparamLift z) (𝓝[≠] τ₀) (𝓝[≠] t₀) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(contDiff_reparamLift hz).continuous.continuousAt.continuousWithinAt,
          eventually_mem_nhdsWithin.mono fun τ hne ↦ hrep_mono.injective.ne hne⟩
    have htend_1 : Tendsto (fun τ : ℝ ↦ ‖qL (reparamLift z τ)‖ *
        (‖deriv qL (reparamLift z τ)‖ ^ 2 / 2)) (𝓝[≠] τ₀) (𝓝 1) :=
      (hq_asymp t₀ hqt₀).comp htend_t
    have hev_ne : ∀ᶠ τ in 𝓝[≠] τ₀, z τ ≠ 0 := by
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith : τ₀ - δ < τ₀)
        (by linarith : τ₀ < τ₀ + δ)), eventually_mem_nhdsWithin] with τ hτ_Ioo hτ_ne hzτ
      exact hτ_ne (hiso τ hτ_Ioo hzτ)
    have hev_eq : (fun τ : ℝ ↦ ‖qL (reparamLift z τ)‖ *
        (‖deriv qL (reparamLift z τ)‖ ^ 2 / 2)) =ᶠ[𝓝[≠] τ₀]
        fun τ : ℝ ↦ 2 * normSqIntegral z ^ 2 * ‖deriv z τ‖ ^ 2 := by
      refine hev_ne.mono fun τ hzτ ↦ ?_
      have hinv_τ := reparamInvLift_reparamLift hz hper hpos hfin_z τ
      have hne_inv : z (reparamInvLift z (reparamLift z τ)) ≠ 0 := by rwa [hinv_τ]
      dsimp only
      rw [← hcurve, deriv_blownUpCurve hz hper hpos hfin_z hne_inv, blownUpCurve_apply, hinv_τ,
        norm_pow, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, Complex.norm_conj]
      have hnorm_ne : ‖z τ‖ ≠ 0 := norm_ne_zero_iff.mpr hzτ
      field_simp [hnorm_ne]
    have hdz_cont : Continuous (deriv z) := (contDiff_infty_iff_deriv.mp hz).2.continuous
    have htend_2 : Tendsto (fun τ : ℝ ↦ 2 * normSqIntegral z ^ 2 * ‖deriv z τ‖ ^ 2)
        (𝓝[≠] τ₀) (𝓝 (2 * normSqIntegral z ^ 2 * ‖deriv z τ₀‖ ^ 2)) :=
      tendsto_const_nhds.mul ((hdz_cont.continuousAt.continuousWithinAt.tendsto).norm.pow 2)
    have hval : 2 * normSqIntegral z ^ 2 * ‖deriv z τ₀‖ ^ 2 = 1 :=
      tendsto_nhds_unique htend_2 (htend_1.congr' hev_eq)
    intro hd0; rw [hd0, norm_zero] at hval; norm_num at hval
  let Φ : ℝ → ℝ := fun s ↦
    (‖deriv qL s‖ ^ 2 / 2 + E (qL s) (s : UnitAddCircle) +
      ∫ u in s..(1 : ℝ), timeDerivElectric E u (qL u)) - (‖qL s‖)⁻¹
  let C : ℝ := loopElectricMean E qL + loopElectricMoment E qL +
    normSqIntegral (deriv qL) / 2 - ∫ s in (0 : ℝ)..1, (‖qL s‖)⁻¹
  have hΦ_deriv : ∀ s : ℝ, qL s ≠ 0 → HasDerivAt Φ 0 s := fun s hqs ↦
    hasDerivAt_unregFirstIntegral_zero hQ₀ hE hq_cont hq_mem hq_cd hq_ode hqs
  have hH_eq : ∀ τ : ℝ, z τ ≠ 0 → regularizedFirstIntegral E z τ - 1 =
      ‖z τ‖ ^ 2 * (Φ (reparamLift z τ) - C) := fun τ hzτ ↦ by
    simpa only [Φ, C, hcurve] using
      regularizedFirstIntegral_sub_one_eq_of_ne_zero hQ₀ hE hz hper hpos hfin_z hm hzτ
  have hH_cd : ContDiff ℝ ∞ (regularizedFirstIntegral E z) :=
    contDiff_regularizedFirstIntegral hQ₀ hE hz hm
  have hddH_cont : Continuous (deriv (deriv (regularizedFirstIntegral E z))) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hH_cd).2).2.continuous
  have hN_cd : ContDiff ℝ ∞ (fun s ↦ ‖z s‖ ^ 2) := contDiff_norm_sq_curve_local hz
  have hddN_cont : Continuous (deriv (deriv (fun s ↦ ‖z s‖ ^ 2))) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hN_cd).2).2.continuous
  let ψ : ℝ → ℝ := fun τ ↦
    if z τ = 0 then deriv (deriv (regularizedFirstIntegral E z)) τ / (2 * ‖deriv z τ‖ ^ 2)
    else Φ (reparamLift z τ) - C
  have hconst_Ioo : ∀ {a b : ℝ}, (∀ u ∈ Ioo a b, z u ≠ 0) →
      ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, Φ (reparamLift z u) - C = Φ (reparamLift z v) - C := by
    intro a b hne_ab u hu v hv
    have hd0 : ∀ x ∈ Ioo a b, HasDerivAt (fun y ↦ Φ (reparamLift z y) - C) 0 x := by
      intro x hx
      have hqx : qL (reparamLift z x) ≠ 0 := by
        rw [← hcurve, blownUpCurve_apply, reparamInvLift_reparamLift hz hper hpos hfin_z]
        exact pow_ne_zero 2 (hne_ab x hx)
      exact ((hΦ_deriv _ hqx).comp x (hasDerivAt_reparamLift hz.continuous x) |>.sub_const
        C).congr_deriv (by simp)
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx ↦ (hd0 x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hd0 x hx).deriv) hu hv
  have hψ_loc : ∀ τ₀ : ℝ, ∀ᶠ τ in 𝓝 τ₀, ψ τ = ψ τ₀ := by
    intro τ₀
    by_cases hz0 : z τ₀ = 0
    · obtain ⟨δ, hδ_pos, hiso⟩ := exists_radius_zero_singleton_of_finite (hfin_any _ _)
      have hψ0 : ψ τ₀ =
          deriv (deriv (regularizedFirstIntegral E z)) τ₀ / (2 * ‖deriv z τ₀‖ ^ 2) := by
        simp [ψ, hz0]
      have h2dz_ne : 2 * ‖deriv z τ₀‖ ^ 2 ≠ 0 :=
        mul_ne_zero two_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hdz_ne τ₀ hz0)))
      have h_side : ∀ {a b : ℝ}, (hne_ab : ∀ u ∈ Ioo a b, z u ≠ 0) →
          (hnhd : ∃ l : Filter ℝ, l.NeBot ∧ l ≤ 𝓝 τ₀ ∧ Ioo a b ∈ l) →
          ∀ τ ∈ Ioo a b, Φ (reparamLift z τ) - C = ψ τ₀ := by
        intro a b hne_ab ⟨l, hl_ne, hl_le, hmem_l⟩ τ hτ
        have : l.NeBot := hl_ne
        let d := Φ (reparamLift z τ) - C
        have hd_on : ∀ u ∈ Ioo a b, Φ (reparamLift z u) - C = d := fun u hu ↦
          hconst_Ioo hne_ab u hu τ hτ
        have hev_H : deriv (deriv (regularizedFirstIntegral E z)) =ᶠ[l]
            fun u ↦ d * deriv (deriv (fun s ↦ ‖z s‖ ^ 2)) u := by
          refine (Filter.eventually_of_mem hmem_l fun u hu ↦ isOpen_Ioo.mem_nhds hu).mono
            fun u hu_nhds ↦ ?_
          have heq1 : regularizedFirstIntegral E z =ᶠ[𝓝 u] fun s ↦ 1 + d * ‖z s‖ ^ 2 := by
            filter_upwards [hu_nhds] with s hs
            have := hH_eq s (hne_ab s hs); rw [hd_on s hs] at this; linarith
          rw [heq1.deriv.deriv_eq, show deriv (fun s : ℝ ↦ 1 + d * ‖z s‖ ^ 2) =
            fun s ↦ d * deriv (fun v ↦ ‖z v‖ ^ 2) s from funext fun s ↦ by
              rw [deriv_const_add, deriv_const_mul _ (hN_cd.differentiable (by simp) s)],
            deriv_const_mul _ ((contDiff_infty_iff_deriv.mp hN_cd).2.differentiable (by simp) u)]
        have ht1 := hddH_cont.continuousAt.tendsto.mono_left hl_le
        have ht2 :=
          (tendsto_const_nhds (x := d)).mul (hddN_cont.continuousAt.tendsto.mono_left hl_le)
        have heq_lim :
            deriv (deriv (regularizedFirstIntegral E z)) τ₀ = d * (2 * ‖deriv z τ₀‖ ^ 2) := by
          rw [← deriv_deriv_norm_sq_at_zero hz hz0]
          exact tendsto_nhds_unique ht1 (ht2.congr' hev_H.symm)
        rw [hψ0, heq_lim, mul_div_cancel_right₀ d h2dz_ne]
      have hleft_side := h_side (a := τ₀ - δ) (b := τ₀)
        (fun u hu hz_u ↦ hu.2.ne (hiso u ⟨hu.1, by linarith [hu.2]⟩ hz_u))
        ⟨𝓝[<] τ₀, inferInstance, nhdsWithin_le_nhds, Ioo_mem_nhdsLT (by linarith)⟩
      have hright_side := h_side (a := τ₀) (b := τ₀ + δ)
        (fun u hu hz_u ↦ hu.1.ne' (hiso u ⟨by linarith [hu.1], hu.2⟩ hz_u))
        ⟨𝓝[>] τ₀, inferInstance, nhdsWithin_le_nhds, Ioo_mem_nhdsGT (by linarith)⟩
      filter_upwards [Ioo_mem_nhds (by linarith : τ₀ - δ < τ₀) (by linarith : τ₀ < τ₀ + δ)]
        with τ hτ
      rcases lt_trichotomy τ τ₀ with hlt | rfl | hgt
      · have hzτ : z τ ≠ 0 := fun h0 ↦ hlt.ne (hiso τ hτ h0)
        simp only [ψ, hzτ, ↓reduceIte]; exact hleft_side τ ⟨hτ.1, hlt⟩
      · rfl
      · have hzτ : z τ ≠ 0 := fun h0 ↦ hgt.ne' (hiso τ hτ h0)
        simp only [ψ, hzτ, ↓reduceIte]; exact hright_side τ ⟨hgt, hτ.2⟩
    · obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_ne.preimage hz.continuous) τ₀ hz0
      have hne_Ioo : ∀ u ∈ Ioo (τ₀ - δ) (τ₀ + δ), z u ≠ 0 := fun u hu ↦
        hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1],
          by linarith [hu.2]⟩)
      filter_upwards [Ioo_mem_nhds (by linarith : τ₀ - δ < τ₀) (by linarith : τ₀ < τ₀ + δ)]
        with τ hτ
      have hzτ : z τ ≠ 0 := hne_Ioo τ hτ
      simp only [ψ, hzτ, hz0, ↓reduceIte]
      exact hconst_Ioo hne_Ioo τ hτ τ₀ ⟨by linarith, by linarith⟩
  have hψ_clopen : IsClopen {τ : ℝ | ψ τ = ψ 0} := by
    refine ⟨?_, isOpen_iff_mem_nhds.mpr fun τ hτ ↦ (hψ_loc τ).mono fun u hu ↦ hu.trans hτ⟩
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    exact fun τ hτ ↦ (hψ_loc τ).mono fun u hu h0 ↦ hτ (hu.symm.trans h0)
  have hψ_univ : {τ : ℝ | ψ τ = ψ 0} = univ :=
    (isClopen_iff.mp hψ_clopen).resolve_left (nonempty_iff_ne_empty.mp ⟨0, rfl⟩)
  let d : ℝ := ψ 0
  have hΦ_eq_d : ∀ s : ℝ, qL s ≠ 0 → Φ s - C = d := by
    intro s hqs
    set τ := reparamInvLift z s
    have hrt : reparamLift z τ = s := reparamLift_reparamInvLift hz hper hpos hfin_z s
    have hzτ : z τ ≠ 0 := fun h0 ↦ hqs
      (by rw [← hcurve, blownUpCurve_apply, h0, zero_pow two_ne_zero])
    have hψτ : ψ τ = d := by
      have h : τ ∈ {u : ℝ | ψ u = ψ 0} := hψ_univ ▸ mem_univ τ
      exact h
    simp only [ψ, hzτ, ↓reduceIte, hrt] at hψτ
    exact hψτ
  have hd_zero : d = 0 := by
    have hqL_cont : Continuous qL := hq_cont.comp continuous_quotient_mk'
    have hElift := (isSmoothElectricPotential_iff_contDiffOn hQ₀ E).mp hE
    have hE_cont : Continuous (fun s : ℝ ↦ E (qL s) (s : UnitAddCircle)) :=
      hElift.continuousOn.comp_continuous (hqL_cont.prodMk continuous_id)
        fun s ↦ ⟨hq_mem (s : UnitAddCircle), trivial⟩
    have htd_cont := continuous_timeDerivElectric_comp hQ₀ hE hqL_cont continuous_id
      fun u ↦ hq_mem (u : UnitAddCircle)
    let V : ℝ → ℝ := fun s ↦ ∫ u in s..(1 : ℝ), timeDerivElectric E u (qL u)
    have hV_deriv : ∀ s : ℝ, HasDerivAt V (-timeDerivElectric E s (qL s)) s := fun s ↦ by
      rw [show V = fun u : ℝ ↦ -∫ v in (1 : ℝ)..u, timeDerivElectric E v (qL v) from
        funext fun u ↦ intervalIntegral.integral_symm 1 u]
      exact (htd_cont.integral_hasStrictDerivAt 1 s).hasDerivAt.neg
    have hV_cont : Continuous V :=
      Differentiable.continuous fun s ↦ (hV_deriv s).differentiableAt
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := 1) (u := id) (u' := fun _ ↦ 1)
      (v := V) (v' := fun s ↦ -timeDerivElectric E s (qL s))
      (fun s _ ↦ hasDerivAt_id s) (fun s _ ↦ hV_deriv s)
      intervalIntegrable_const (htd_cont.neg.intervalIntegrable 0 1)
    have hV_int : (∫ s in (0 : ℝ)..1, V s) = loopElectricMoment E qL := by
      have hV1 : V 1 = 0 := by simp [V]
      simp only [id_eq, hV1, mul_zero, zero_mul, sub_self, zero_sub, one_mul, mul_neg,
        intervalIntegral.integral_neg] at hibp
      rw [loopElectricMoment_def]; linarith
    have hi1 : IntervalIntegrable (fun s ↦ ‖deriv qL s‖ ^ 2 / 2) volume 0 1 := by
      rw [← hcurve]
      exact (integral_norm_deriv_blownUpCurve_sq hz hper hpos hfin_z).1.div_const 2
    have hi2 : IntervalIntegrable (fun s ↦ E (qL s) (s : UnitAddCircle)) volume 0 1 :=
      hE_cont.intervalIntegrable 0 1
    have hi3 : IntervalIntegrable V volume 0 1 := hV_cont.intervalIntegrable 0 1
    have hint_Φ : (∫ s in (0 : ℝ)..1, Φ s) = C := by
      change (∫ s in (0 : ℝ)..1,
          ((‖deriv qL s‖ ^ 2 / 2 + E (qL s) (s : UnitAddCircle) + V s) - (‖qL s‖)⁻¹)) = C
      rw [intervalIntegral.integral_sub ((hi1.add hi2).add hi3) hq_int,
        intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_div, ← normSqIntegral_def, ← loopElectricMean_def, hV_int]
      dsimp [C]; ring
    have hnull : volume (Icc (0 : ℝ) 1 ∩ {s : ℝ | qL s = 0}) = 0 :=
      (finite_zeros_Icc_of_circle_finite hq_fin 0 1).countable.measure_zero volume
    have hae : Φ =ᵐ[volume.restrict (uIoc 0 1)] fun _ ↦ C + d := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs_not hs_mem
      rw [uIoc_of_le zero_le_one] at hs_mem
      linarith [hΦ_eq_d s fun h0 ↦ hs_not ⟨⟨hs_mem.1.le, hs_mem.2⟩, h0⟩]
    have hint_ae : (∫ s in (0 : ℝ)..1, Φ s) = C + d := by
      rw [intervalIntegral.integral_congr_ae_restrict hae, intervalIntegral.integral_const]; simp
    linarith
  have hunreg_at : ∀ t : ℝ, qL t ≠ 0 →
      deriv (deriv qL) t + (B (qL t) : ℂ) * I * deriv qL t +
        complexGrad (electricPotentialAt E (t : UnitAddCircle)) (qL t) =
      unregularizedDelayRHS E qL t := by
    intro t hqt
    have hode_t := hq_ode t hqt
    change deriv (deriv qL) t + (B (qL t) : ℂ) * I * deriv qL t +
        qL t / (‖qL t‖ : ℂ) ^ 3 +
        complexGrad (electricPotentialAt E (t : UnitAddCircle)) (qL t) = 0 at hode_t
    have hlhs : deriv (deriv qL) t + (B (qL t) : ℂ) * I * deriv qL t +
        complexGrad (electricPotentialAt E (t : UnitAddCircle)) (qL t) =
        -qL t / (‖qL t‖ : ℂ) ^ 3 := by linear_combination hode_t
    have hΦ_t : Φ t = C := by linarith [hΦ_eq_d t hqt, hd_zero]
    have hbr : -(‖qL t‖)⁻¹ =
        loopElectricMean E qL + loopElectricMoment E qL + normSqIntegral (deriv qL) / 2 -
          (∫ s in (0 : ℝ)..1, (‖qL s‖)⁻¹) -
          (∫ s in t..1, timeDerivElectric E s (qL s)) -
          E (qL t) (t : UnitAddCircle) - ‖deriv qL t‖ ^ 2 / 2 := by
      dsimp only [Φ, C] at hΦ_t; linarith
    have hconj_ne : starRingEnd ℂ (qL t) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hqt
    have hnorm_ne : (‖qL t‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hqt)
    have hnorm_sq : (‖qL t‖ : ℂ) ^ 2 = qL t * starRingEnd ℂ (qL t) := by
      rw [← ofReal_pow, ← normSq_eq_norm_sq, mul_conj]
    rw [hlhs, unregularizedDelayRHS_def, ← hbr]
    push_cast
    have hpow3 : (‖qL t‖ : ℂ) ^ 3 = (qL t * starRingEnd ℂ (qL t)) * (‖qL t‖ : ℂ) := by
      rw [← hnorm_sq]; ring
    rw [hpow3]; field_simp [hqt, hconj_ne, hnorm_ne]
  have hdel_ne : ∀ τ : ℝ, z τ ≠ 0 → deriv (deriv z) τ = delayEqRHS B E z τ := by
    intro τ hzτ
    set t := reparamLift z τ
    have hinv_t : reparamInvLift z t = τ := reparamInvLift_reparamLift hz hper hpos hfin_z τ
    have hne_t : z (reparamInvLift z t) ≠ 0 := by rwa [hinv_t]
    have hqt : qL t ≠ 0 := by
      rw [← hcurve, blownUpCurve_apply]; exact pow_ne_zero 2 hne_t
    have hiff := blownUpCurve_unregularizedDelayEq_iff_at hQ₀ B hE hz hper hpos hfin_z hm hne_t
    rw [hcurve, hinv_t] at hiff
    exact hiff.mp (hunreg_at t hqt)
  have hddz_cont : Continuous (deriv (deriv z)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hz).2).2.continuous
  have hR_cont : Continuous (delayEqRHS B E z) :=
    continuous_delayEqRHS_of_continuousOn_B hQ₀ hB hE hz hm
  rw [satisfiesDelayEq_def]
  intro τ₀
  by_cases hz0 : z τ₀ = 0
  · obtain ⟨δ, hδ_pos, hiso⟩ := exists_radius_zero_singleton_of_finite (hfin_any _ _)
    have hev_eq : deriv (deriv z) =ᶠ[𝓝[≠] τ₀] delayEqRHS B E z := by
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith : τ₀ - δ < τ₀)
        (by linarith : τ₀ < τ₀ + δ)), eventually_mem_nhdsWithin] with τ hτ hne
      exact hdel_ne τ fun h0 ↦ hne (hiso τ hτ h0)
    exact tendsto_nhds_unique
      hddz_cont.continuousAt.continuousWithinAt.tendsto
      (hR_cont.continuousAt.continuousWithinAt.tendsto.congr' hev_eq.symm)
  · exact hdel_ne τ₀ hz0

/-! ### 3. Sign Uniqueness, Periodicity Dichotomy, Parity Disjointness, and Bijection -/

private lemma eq_sign_on_Ioo_of_sq_eq {z₁ z₂ : ℝ → ℂ}
    (hz₁ : Continuous z₁) (hz₂ : Continuous z₂)
    (hsq : ∀ τ : ℝ, (z₁ τ) ^ 2 = (z₂ τ) ^ 2)
    {a b : ℝ} (hab : a < b) (hne : ∀ s ∈ Ioo a b, z₁ s ≠ 0) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ s ∈ Ioo a b, z₂ s = ε * z₁ s := by
  let V₁ : Set ℝ := {s : ℝ | z₂ s + z₁ s ≠ 0}
  let V₂ : Set ℝ := {s : ℝ | z₂ s - z₁ s ≠ 0}
  have hV₁_open : IsOpen V₁ := isOpen_ne.preimage (hz₂.add hz₁)
  have hV₂_open : IsOpen V₂ := isOpen_ne.preimage (hz₂.sub hz₁)
  have hprod_zero : ∀ s : ℝ, (z₂ s - z₁ s) * (z₂ s + z₁ s) = 0 := fun s ↦ by
    calc (z₂ s - z₁ s) * (z₂ s + z₁ s) = (z₂ s) ^ 2 - (z₁ s) ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr (hsq s).symm
  have hV₁_eq : ∀ s ∈ V₁, z₂ s = z₁ s := fun s hs ↦
    sub_eq_zero.mp ((mul_eq_zero.mp (hprod_zero s)).resolve_right hs)
  have hV₂_eq : ∀ s ∈ V₂, z₂ s = -z₁ s := fun s hs ↦
    eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (hprod_zero s)).resolve_left hs)
  have hcov : Ioo a b ⊆ V₁ ∪ V₂ := fun s hs ↦ by
    by_contra hnot
    have h1 : z₂ s + z₁ s = 0 := not_not.mp fun h ↦ hnot (Or.inl h)
    have h2 : z₂ s - z₁ s = 0 := not_not.mp fun h ↦ hnot (Or.inr h)
    have h2z : (2 : ℂ) * z₁ s = 0 := by linear_combination h1 - h2
    exact hne s hs ((mul_eq_zero.mp h2z).resolve_left two_ne_zero)
  have hdisj : ¬(Ioo a b ∩ (V₁ ∩ V₂)).Nonempty := by
    rintro ⟨s, hs, hs₁, hs₂⟩
    have h2z : (2 : ℂ) * z₁ s = 0 := by linear_combination (hV₁_eq s hs₁).symm + hV₂_eq s hs₂
    exact hne s hs ((mul_eq_zero.mp h2z).resolve_left two_ne_zero)
  let mid : ℝ := (a + b) / 2
  have hmid : mid ∈ Ioo a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  rcases hcov hmid with hm₁ | hm₂
  · refine ⟨1, Or.inl rfl, fun s hs ↦ ?_⟩
    rw [one_mul]
    by_contra hne_s
    have hs₂ : s ∈ V₂ := (hcov hs).resolve_left fun hs₁ ↦ hne_s (hV₁_eq s hs₁)
    exact hdisj (isPreconnected_Ioo V₁ V₂ hV₁_open hV₂_open hcov ⟨mid, hmid, hm₁⟩ ⟨s, hs, hs₂⟩)
  · refine ⟨-1, Or.inr rfl, fun s hs ↦ ?_⟩
    rw [neg_one_mul]
    by_contra hne_s
    have hs₁ : s ∈ V₁ := (hcov hs).resolve_right fun hs₂ ↦ hne_s (hV₂_eq s hs₂)
    exact hdisj (isPreconnected_Ioo V₁ V₂ hV₁_open hV₂_open hcov ⟨s, hs, hs₁⟩ ⟨mid, hmid, hm₂⟩)

/-- **Sign uniqueness for differentiable complex curves with transverse zeros**: if
`z₁, z₂ : ℝ → ℂ` are differentiable, `z₁(τ)^2 = z₂(τ)^2` everywhere, and `deriv z₁ τ ≠ 0`
whenever `z₁ τ = 0`, then `z₁ = z₂` or `z₁ = -z₂`. -/
theorem eq_or_eq_neg_of_sq_eq_of_deriv_ne_zero {z₁ z₂ : ℝ → ℂ}
    (hz₁ : Differentiable ℝ z₁) (hz₂ : Differentiable ℝ z₂)
    (hsq : ∀ τ : ℝ, (z₁ τ) ^ 2 = (z₂ τ) ^ 2)
    (hdz₁ : ∀ τ : ℝ, z₁ τ = 0 → deriv z₁ τ ≠ 0) :
    z₁ = z₂ ∨ z₁ = -z₂ := by
  let Upos : Set ℝ := {τ : ℝ | ∀ᶠ s in 𝓝 τ, z₂ s = z₁ s}
  let Uneg : Set ℝ := {τ : ℝ | ∀ᶠ s in 𝓝 τ, z₂ s = -z₁ s}
  have hUpos_open : IsOpen Upos :=
    isOpen_iff_mem_nhds.mpr fun τ hτ ↦ eventually_eventually_nhds.mpr hτ
  have hUneg_open : IsOpen Uneg :=
    isOpen_iff_mem_nhds.mpr fun τ hτ ↦ eventually_eventually_nhds.mpr hτ
  have hdisj : Disjoint Upos Uneg := by
    rw [Set.disjoint_left]
    intro τ h₁ h₂
    have hev0 : z₁ =ᶠ[𝓝 τ] 0 := (h₁.and h₂).mono fun s ⟨hs₁, hs₂⟩ ↦ by
      have h2z : (2 : ℂ) * z₁ s = 0 := by linear_combination hs₁.symm + hs₂
      exact (mul_eq_zero.mp h2z).resolve_left two_ne_zero
    have hz₁0 : z₁ τ = 0 := by simpa using hev0.self_of_nhds
    have hdz₁0 : deriv z₁ τ = 0 := by rw [hev0.deriv_eq]; simp
    exact hdz₁ τ hz₁0 hdz₁0
  have hcov : ∀ τ₀ : ℝ, τ₀ ∈ Upos ∨ τ₀ ∈ Uneg := by
    intro τ₀
    by_cases hz₁0 : z₁ τ₀ = 0
    · have hz₂0 : z₂ τ₀ = 0 := sq_eq_zero_iff.mp (by rw [← hsq τ₀, hz₁0, zero_pow two_ne_zero])
      have hne_d := hdz₁ τ₀ hz₁0
      have htend : Tendsto (slope z₁ τ₀) (𝓝[≠] τ₀) (𝓝 (deriv z₁ τ₀)) :=
        (hz₁ τ₀).hasDerivAt.tendsto_slope
      have hev_slope : ∀ᶠ s in 𝓝[≠] τ₀, slope z₁ τ₀ s ≠ 0 :=
        htend (isOpen_ne.mem_nhds hne_d)
      rw [eventually_nhdsWithin_iff] at hev_slope
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hev_slope
      have hiso : ∀ s ∈ Ioo (τ₀ - δ) (τ₀ + δ), z₁ s = 0 → s = τ₀ := by
        intro s hs hzs
        by_contra hne_s
        apply hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1],
          by linarith [hs.2]⟩) hne_s
        rw [slope_def_module, hzs, hz₁0, sub_zero, smul_zero]
      obtain ⟨ε_r, hε_r, hr_eq⟩ := eq_sign_on_Ioo_of_sq_eq hz₁.continuous hz₂.continuous hsq
        (by linarith : τ₀ < τ₀ + δ)
        (fun s hs hzs ↦ hs.1.ne' (hiso s ⟨by linarith [hs.1], hs.2⟩ hzs))
      obtain ⟨ε_l, _, hl_eq⟩ := eq_sign_on_Ioo_of_sq_eq hz₁.continuous hz₂.continuous hsq
        (by linarith : τ₀ - δ < τ₀)
        (fun s hs hzs ↦ hs.2.ne (hiso s ⟨hs.1, by linarith [hs.2]⟩ hzs))
      have h_slope_lim : ∀ {ε : ℂ} {l : Filter ℝ}, l.NeBot → l ≤ 𝓝[≠] τ₀ →
          (∀ᶠ s in l, z₂ s = ε * z₁ s) → deriv z₂ τ₀ = ε * deriv z₁ τ₀ := by
        intro ε l hl_ne hl_le hev_eq
        have : l.NeBot := hl_ne
        have hsl : slope z₂ τ₀ =ᶠ[l] fun s ↦ ε * slope z₁ τ₀ s := hev_eq.mono fun s hs ↦ by
          dsimp only
          rw [slope_def_module, slope_def_module, hs, hz₂0, hz₁0, sub_zero, sub_zero,
            Complex.real_smul, Complex.real_smul]
          ring
        exact tendsto_nhds_unique
          ((hz₂ τ₀).hasDerivAt.tendsto_slope.mono_left hl_le)
          (((tendsto_const_nhds.mul htend).mono_left hl_le).congr' hsl.symm)
      have hder_r : deriv z₂ τ₀ = ε_r * deriv z₁ τ₀ :=
        h_slope_lim inferInstance (nhdsWithin_mono τ₀ (s := Ioi τ₀) fun _ hs ↦ hs.ne')
          (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by linarith : τ₀ < τ₀ + δ)) hr_eq)
      have hder_l : deriv z₂ τ₀ = ε_l * deriv z₁ τ₀ :=
        h_slope_lim inferInstance (nhdsWithin_mono τ₀ (s := Iio τ₀) fun _ hs ↦ hs.ne)
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT (by linarith : τ₀ - δ < τ₀)) hl_eq)
      have hε_eq : ε_l = ε_r := mul_right_cancel₀ hne_d (hder_l.symm.trans hder_r)
      have hall_Ioo : ∀ᶠ s in 𝓝 τ₀, z₂ s = ε_r * z₁ s := by
        filter_upwards [Ioo_mem_nhds (by linarith : τ₀ - δ < τ₀) (by linarith : τ₀ < τ₀ + δ)]
          with s hs
        rcases lt_trichotomy s τ₀ with hlt | rfl | hgt
        · rw [← hε_eq]; exact hl_eq s ⟨hs.1, hlt⟩
        · rw [hz₂0, hz₁0, mul_zero]
        · exact hr_eq s ⟨hgt, hs.2⟩
      rcases hε_r with rfl | rfl
      · left; exact hall_Ioo.mono fun s hs ↦ by simpa using hs
      · right; exact hall_Ioo.mono fun s hs ↦ by simpa using hs
    · obtain ⟨δ, hδ_pos, hball⟩ :=
        Metric.isOpen_iff.mp (isOpen_ne.preimage hz₁.continuous) τ₀ hz₁0
      have hne_Ioo : ∀ s ∈ Ioo (τ₀ - δ) (τ₀ + δ), z₁ s ≠ 0 := fun s hs ↦ by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      obtain ⟨ε, hε, h_eq⟩ := eq_sign_on_Ioo_of_sq_eq hz₁.continuous hz₂.continuous hsq
        (by linarith : τ₀ - δ < τ₀ + δ) hne_Ioo
      have hev : ∀ᶠ s in 𝓝 τ₀, z₂ s = ε * z₁ s :=
        Filter.eventually_of_mem
          (Ioo_mem_nhds (by linarith : τ₀ - δ < τ₀) (by linarith : τ₀ < τ₀ + δ)) h_eq
      rcases hε with rfl | rfl
      · left; exact hev.mono fun s hs ↦ by simpa using hs
      · right; exact hev.mono fun s hs ↦ by simpa using hs
  have hcompl : Uposᶜ = Uneg := Set.ext fun τ ↦
    ⟨fun hnot ↦ (hcov τ).resolve_left hnot, fun hneg hpos ↦ hdisj.le_bot ⟨hpos, hneg⟩⟩
  have hclopen : IsClopen Upos := ⟨isOpen_compl_iff.mp (hcompl.symm ▸ hUneg_open), hUpos_open⟩
  rcases isClopen_iff.mp hclopen with hempty | huniv
  · right
    have huniv_neg : Uneg = univ := by rw [← hcompl, hempty, compl_empty]
    ext τ
    have hτ : τ ∈ Uneg := huniv_neg ▸ mem_univ τ
    simp only [Pi.neg_apply]
    linear_combination hτ.self_of_nhds
  · left
    ext τ
    have hτ : τ ∈ Upos := huniv ▸ mem_univ τ
    exact hτ.self_of_nhds.symm

/-- **Periodicity/antiperiodicity dichotomy**: if a differentiable curve `z : ℝ → ℂ` has
`1`-periodic square `z(τ + 1)^2 = z(τ)^2` and nonvanishing derivative at every zero, then `z` is
either `1`-periodic or `1`-antiperiodic. -/
theorem periodic_or_antiperiodic_of_sq_periodic {z : ℝ → ℂ} (hz : Differentiable ℝ z)
    (hsq_per : Periodic (fun τ ↦ (z τ) ^ 2) 1)
    (hdz : ∀ τ : ℝ, z τ = 0 → deriv z τ ≠ 0) :
    Periodic z 1 ∨ Antiperiodic z 1 := by
  have hz_shift : Differentiable ℝ (fun τ ↦ z (τ + 1)) :=
    hz.comp (differentiable_id.add_const 1)
  rcases eq_or_eq_neg_of_sq_eq_of_deriv_ne_zero hz hz_shift (fun τ ↦ (hsq_per τ).symm) hdz with
      heq | hneg
  · exact Or.inl fun τ ↦ (congrFun heq τ).symm
  · refine Or.inr fun τ ↦ ?_
    have h := congrFun hneg τ
    simp only [Pi.neg_apply] at h
    linear_combination h

/-- Every smooth Sundman square-root lift `z` of a collisional periodic orbit
`IsCollisionalPeriodicOrbit Q₀ B E q` is either `1`-periodic or `1`-antiperiodic. -/
theorem periodic_or_antiperiodic_of_isCollisionalPeriodicOrbit {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) {q : UnitAddCircle → ℂ}
    (hq : IsCollisionalPeriodicOrbit Q₀ B E q)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hsq : ∀ τ : ℝ, (z τ) ^ 2 =
      q (invNormReparamInvLift (fun s : ℝ ↦ q (s : UnitAddCircle)) τ : UnitAddCircle)) :
    Periodic z 1 ∨ Antiperiodic z 1 := by
  have hdel := satisfiesDelayEq_of_isCollisionalPeriodicOrbit hQ₀ hB hE hq hz hsq
  obtain ⟨hpos, _, _, _, _, _, _⟩ :=
    converse_blownUpCurve_reconstruction hq.1 hq.2.2.1 hq.2.2.2.2.2.2.1 hz hsq
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hS_shift⟩ :=
    invNormReparamLift_isolated_zeros_spec hq.1 hq.2.2.1 hq.2.2.2.2.2.2.1
  have hm : ∀ τ : ℝ, (z τ) ^ 2 ∈ Q₀ := fun τ ↦ by rw [hsq τ]; exact hq.2.1 _
  have hsq_per : Periodic (fun τ ↦ (z τ) ^ 2) 1 := fun τ ↦ by
    dsimp only; rw [hsq (τ + 1), hS_shift τ, AddCircle.coe_add_period, ← hsq τ]
  exact periodic_or_antiperiodic_of_sq_periodic (hz.differentiable (by simp)) hsq_per
    fun τ hz0 ↦ deriv_ne_zero_of_delayEq_of_eq_zero hQ₀ hB hE hz hpos hm hdel hz0

/-- **Uniqueness up to sign of smooth delay solutions with equal blown-up curve**: if `z₁` and
`z₂` are smooth curves with positive $L^2$ norm and `1`-periodic norm solving `SatisfiesDelayEq`
and having `blownUpCurve z₁ = blownUpCurve z₂`, then `z₁ = z₂` or `z₁ = -z₂`. -/
theorem eq_or_eq_neg_of_blownUpCurve_eq {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E)
    {z₁ z₂ : ℝ → ℂ} (hz₁ : ContDiff ℝ ∞ z₁) (hz₂ : ContDiff ℝ ∞ z₂)
    (hper₁ : ∀ s, ‖z₁ (s + 1)‖ = ‖z₁ s‖) (hper₂ : ∀ s, ‖z₂ (s + 1)‖ = ‖z₂ s‖)
    (hpos₁ : 0 < normSqIntegral z₁) (hpos₂ : 0 < normSqIntegral z₂)
    (hm₁ : ∀ τ, (z₁ τ) ^ 2 ∈ Q₀) (hm₂ : ∀ τ, (z₂ τ) ^ 2 ∈ Q₀)
    (hdel₁ : SatisfiesDelayEq B E z₁) (hdel₂ : SatisfiesDelayEq B E z₂)
    (hcurve : blownUpCurve z₁ = blownUpCurve z₂) :
    z₁ = z₂ ∨ z₁ = -z₂ := by
  have hfin₁ := finite_zeros_Icc_of_satisfiesDelayEq hQ₀ hB hE hz₁ hpos₁ hm₁ hdel₁
  have hfin₂ := finite_zeros_Icc_of_satisfiesDelayEq hQ₀ hB hE hz₂ hpos₂ hm₂ hdel₂
  have hrep_eq : reparamLift z₁ = reparamLift z₂ := by
    rw [← invNormReparamInvLift_blownUpCurve hz₁ hper₁ hpos₁ hfin₁, hcurve,
      invNormReparamInvLift_blownUpCurve hz₂ hper₂ hpos₂ hfin₂]
  have hsq : ∀ τ : ℝ, (z₁ τ) ^ 2 = (z₂ τ) ^ 2 := fun τ ↦ by
    have h1 : blownUpCurve z₁ (reparamLift z₁ τ) = (z₁ τ) ^ 2 := by
      rw [blownUpCurve_apply, reparamInvLift_reparamLift hz₁ hper₁ hpos₁ hfin₁]
    have h2 : blownUpCurve z₂ (reparamLift z₂ τ) = (z₂ τ) ^ 2 := by
      rw [blownUpCurve_apply, reparamInvLift_reparamLift hz₂ hper₂ hpos₂ hfin₂]
    rw [← h1, hcurve, hrep_eq, h2]
  exact eq_or_eq_neg_of_sq_eq_of_deriv_ne_zero
    (hz₁.differentiable (by simp)) (hz₂.differentiable (by simp)) hsq
    fun τ hz0 ↦ deriv_ne_zero_of_delayEq_of_eq_zero hQ₀ hB hE hz₁ hpos₁ hm₁ hdel₁ hz0

/-- **Uniqueness up to sign on `BlownUpFreeLoop`**: if two untwisted blown-up loops solving
`SatisfiesDelayEq` have the same `collisionalBlowUp`, they differ at most by sign `z₁ = ±z₂`. -/
theorem eq_or_eq_neg_blownUpFreeLoop_of_collisionalBlowUp_eq {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) {z₁ z₂ : BlownUpFreeLoop Q₀}
    (hdel₁ : SatisfiesDelayEq B E z₁.periodicLift)
    (hdel₂ : SatisfiesDelayEq B E z₂.periodicLift)
    (hEq : collisionalBlowUp z₁ = collisionalBlowUp z₂) :
    z₁ = z₂ ∨ z₁ = -z₂ := by
  have hfin₁ := finite_zeros_Icc_of_satisfiesDelayEq hQ₀ hB hE z₁.contDiff_periodicLift
    z₁.normSqIntegral_periodicLift_pos z₁.periodicLift_sq_mem hdel₁
  have hfin₂ := finite_zeros_Icc_of_satisfiesDelayEq hQ₀ hB hE z₂.contDiff_periodicLift
    z₂.normSqIntegral_periodicLift_pos z₂.periodicLift_sq_mem hdel₂
  have hcurve : blownUpCurve z₁.periodicLift = blownUpCurve z₂.periodicLift := by
    ext t
    rw [← collisionalBlowUp_coe z₁ hfin₁ t, hEq, collisionalBlowUp_coe z₂ hfin₂ t]
  rcases eq_or_eq_neg_of_blownUpCurve_eq hQ₀ hB hE z₁.contDiff_periodicLift
      z₂.contDiff_periodicLift
      (fun s ↦ by rw [z₁.periodic_periodicLift s]) (fun s ↦ by rw [z₂.periodic_periodicLift s])
      z₁.normSqIntegral_periodicLift_pos z₂.normSqIntegral_periodicLift_pos
      z₁.periodicLift_sq_mem z₂.periodicLift_sq_mem hdel₁ hdel₂ hcurve with hp | hn
  · left
    ext x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrFun hp t
  · right
    ext x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrFun hn t

/-- **Uniqueness up to sign on `BlownUpTwistedLoop`**: if two twisted blown-up loops solving
`SatisfiesDelayEq` have the same `twistedCollisionalBlowUp`, they differ at most by sign
`z₁ = ±z₂`. -/
theorem eq_or_eq_neg_blownUpTwistedLoop_of_twistedCollisionalBlowUp_eq {Q₀ : Set ℂ}
    (hQ₀ : IsOpen Q₀) {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) {z₁ z₂ : BlownUpTwistedLoop Q₀}
    (hdel₁ : SatisfiesDelayEq B E z₁) (hdel₂ : SatisfiesDelayEq B E z₂)
    (hEq : twistedCollisionalBlowUp z₁ = twistedCollisionalBlowUp z₂) :
    z₁ = z₂ ∨ z₁ = -z₂ := by
  have hfin₁ := finite_zeros_Icc_of_satisfiesDelayEq hQ₀ hB hE z₁.contDiff_toFun
    z₁.normSqIntegral_pos z₁.apply_sq_mem hdel₁
  have hfin₂ := finite_zeros_Icc_of_satisfiesDelayEq hQ₀ hB hE z₂.contDiff_toFun
    z₂.normSqIntegral_pos z₂.apply_sq_mem hdel₂
  have hcurve : blownUpCurve z₁ = blownUpCurve z₂ := by
    ext t
    rw [← twistedCollisionalBlowUp_coe z₁ hfin₁ t, hEq, twistedCollisionalBlowUp_coe z₂ hfin₂ t]
  rcases eq_or_eq_neg_of_blownUpCurve_eq hQ₀ hB hE z₁.contDiff_toFun z₂.contDiff_toFun
      z₁.norm_add_one z₂.norm_add_one z₁.normSqIntegral_pos z₂.normSqIntegral_pos
      z₁.apply_sq_mem z₂.apply_sq_mem hdel₁ hdel₂ hcurve with hp | hn
  · left; ext t; exact congrFun hp t
  · right; ext t; exact congrFun hn t

/-- **Winding-parity disjointness**: an untwisted blown-up delay solution and a twisted blown-up
delay solution never map to the same collisional periodic orbit. -/
theorem collisionalBlowUp_ne_twistedCollisionalBlowUp {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) {z₁ : BlownUpFreeLoop Q₀}
    {z₂ : BlownUpTwistedLoop Q₀}
    (hdel₁ : SatisfiesDelayEq B E z₁.periodicLift) (hdel₂ : SatisfiesDelayEq B E z₂) :
    collisionalBlowUp z₁ ≠ twistedCollisionalBlowUp z₂ := by
  intro hEq
  have hfin₁ := finite_zeros_Icc_of_satisfiesDelayEq hQ₀ hB hE z₁.contDiff_periodicLift
    z₁.normSqIntegral_periodicLift_pos z₁.periodicLift_sq_mem hdel₁
  have hfin₂ := finite_zeros_Icc_of_satisfiesDelayEq hQ₀ hB hE z₂.contDiff_toFun
    z₂.normSqIntegral_pos z₂.apply_sq_mem hdel₂
  have hcurve : blownUpCurve z₁.periodicLift = blownUpCurve z₂ := by
    ext t
    rw [← collisionalBlowUp_coe z₁ hfin₁ t, hEq, twistedCollisionalBlowUp_coe z₂ hfin₂ t]
  have hz₂_zero : ∀ τ : ℝ, z₂ τ = 0 := by
    rcases eq_or_eq_neg_of_blownUpCurve_eq hQ₀ hB hE z₁.contDiff_periodicLift z₂.contDiff_toFun
        (fun s ↦ by rw [z₁.periodic_periodicLift s]) z₂.norm_add_one
        z₁.normSqIntegral_periodicLift_pos z₂.normSqIntegral_pos
        z₁.periodicLift_sq_mem z₂.apply_sq_mem hdel₁ hdel₂ hcurve with hp | hn
    · intro τ
      have h1 : z₂ (τ + 1) = z₂ τ := by rw [← hp, z₁.periodic_periodicLift τ]
      have h2 : z₂ (τ + 1) = -z₂ τ := z₂.apply_add_one τ
      have h2z : (2 : ℂ) * z₂ τ = 0 := by linear_combination h1.symm + h2
      exact (mul_eq_zero.mp h2z).resolve_left two_ne_zero
    · intro τ
      have h1 : z₂ (τ + 1) = z₂ τ := by
        have ha := congrFun hn (τ + 1)
        have hb := congrFun hn τ
        simp only [Pi.neg_apply, z₁.periodic_periodicLift τ] at ha hb
        linear_combination ha - hb
      have h2 : z₂ (τ + 1) = -z₂ τ := z₂.apply_add_one τ
      have h2z : (2 : ℂ) * z₂ τ = 0 := by linear_combination h1.symm + h2
      exact (mul_eq_zero.mp h2z).resolve_left two_ne_zero
  have hnorm0 : normSqIntegral z₂ = 0 := by
    rw [normSqIntegral_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
      (fun τ _ ↦ by simp [hz₂_zero τ]), intervalIntegral.integral_const]
    simp
  exact z₂.normSqIntegral_pos.ne' hnorm0

/-- **Existence of untwisted or twisted blown-up loop lift**: every collisional periodic orbit
`IsCollisionalPeriodicOrbit Q₀ B E q` lifts under $\Sigma$ either to an untwisted blown-up loop
`z : BlownUpFreeLoop Q₀` solving `SatisfiesDelayEq` or to a twisted blown-up loop
`z : BlownUpTwistedLoop Q₀` solving `SatisfiesDelayEq`. -/
theorem exists_blownUpLoop_of_isCollisionalPeriodicOrbit {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) {q : UnitAddCircle → ℂ}
    (hq : IsCollisionalPeriodicOrbit Q₀ B E q) :
    (∃ z : BlownUpFreeLoop Q₀, SatisfiesDelayEq B E z.periodicLift ∧ collisionalBlowUp z = q) ∨
      (∃ z : BlownUpTwistedLoop Q₀, SatisfiesDelayEq B E z ∧ twistedCollisionalBlowUp z = q) := by
  obtain ⟨z, hz, hsq⟩ := hq.2.2.2.2.2.2.2
  have hdel := satisfiesDelayEq_of_isCollisionalPeriodicOrbit hQ₀ hB hE hq hz hsq
  obtain ⟨hpos, _, _, hfin_z, _, _, hcurve⟩ :=
    converse_blownUpCurve_reconstruction hq.1 hq.2.2.1 hq.2.2.2.2.2.2.1 hz hsq
  have hm : ∀ τ : ℝ, z τ ∈ squaringPreimage Q₀ := fun τ ↦
    mem_squaringPreimage.mpr (by rw [hsq τ]; exact hq.2.1 _)
  rcases periodic_or_antiperiodic_of_isCollisionalPeriodicOrbit hQ₀ hB hE hq hz hsq with
      hper_z | hanti_z
  · let z_free : BlownUpFreeLoop Q₀ :=
      ⟨FreeLoop.ofPeriodic z hz hper_z hm, by rw [FreeLoop.periodicLift_ofPeriodic]; exact hpos⟩
    have hpl : z_free.periodicLift = z := rfl
    refine Or.inl ⟨z_free, hpl ▸ hdel, ?_⟩
    ext x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [collisionalBlowUp_coe z_free (hpl ▸ hfin_z) t, hpl, hcurve]
  · let z_tw : BlownUpTwistedLoop Q₀ := ⟨⟨z, hz, hanti_z, hm⟩, hpos⟩
    have hcoe : (z_tw : ℝ → ℂ) = z := rfl
    refine Or.inr ⟨z_tw, hcoe ▸ hdel, ?_⟩
    ext x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [twistedCollisionalBlowUp_coe z_tw (hcoe ▸ hfin_z) t, hcoe, hcurve]

/-- **Delay-equation characterization of collisional periodic orbits**: `q` is a collisional
periodic orbit of the planar Stark-Zeeman system iff `q` is the extended blow-up of either an
untwisted or a twisted blown-up loop solving `SatisfiesDelayEq`. -/
theorem isCollisionalPeriodicOrbit_iff_exists_blownUpLoop {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) (q : UnitAddCircle → ℂ) :
    IsCollisionalPeriodicOrbit Q₀ B E q ↔
      (∃ z : BlownUpFreeLoop Q₀, SatisfiesDelayEq B E z.periodicLift ∧ collisionalBlowUp z = q) ∨
        (∃ z : BlownUpTwistedLoop Q₀, SatisfiesDelayEq B E z ∧
          twistedCollisionalBlowUp z = q) := by
  refine ⟨exists_blownUpLoop_of_isCollisionalPeriodicOrbit hQ₀ hB hE, ?_⟩
  rintro (⟨z, hdel, rfl⟩ | ⟨z, hdel, rfl⟩)
  · exact isCollisionalPeriodicOrbit_collisionalBlowUp hQ₀ hB hE hdel
  · exact isCollisionalPeriodicOrbit_twistedCollisionalBlowUp hQ₀ hB hE hdel

private lemma continuousOn_B_of_extDeriv {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q) :
    ContinuousOn B Q₀ := by
  have hrot := (extDeriv_eq_magneticTwoForm_iff_oneFormRot hQ₀ hA).mp hdA
  have hcomp (w u : ℂ) : ContDiffOn ℝ ∞ (fun q ↦ fderiv ℝ (fun z ↦ A z ![w]) q u) Q₀ :=
    (((ContinuousAlternatingMap.apply ℝ ℂ ℝ ![w]).contDiff.comp_contDiffOn hA).fderiv_of_isOpen
      hQ₀ (by simp)).clm_apply contDiffOn_const
  have hrot_sm : ContDiffOn ℝ ∞ (oneFormRot A) Q₀ := by
    rw [funext (oneFormRot_def A)]; exact (hcomp I 1).sub (hcomp 1 I)
  exact (hrot_sm.congr fun q hq ↦ (hrot q hq).symm).continuousOn

/-- **Main correspondence theorem**: when $A \in C^\infty(Q_0, T^*Q_0)$ satisfies
$dA = B\,dq_1 \wedge dq_2$ and $E$ is a smooth time-periodic electric potential on $Q_0$, `q` is a
collisional periodic solution of the planar Stark-Zeeman ODE iff `q` is the extended blow-up of
either an untwisted critical point $z \in \mathrm{crit}(\mathcal{F}|_{\mathfrak{L^*Z}_0})$ (even
winding parity) or a twisted critical point $z \in
\mathrm{crit}(\mathcal{F}|_{\mathfrak{L^*_-Z}_0})$ (odd winding parity). -/
theorem isCollisionalPeriodicOrbit_iff_exists_criticalPointBlownUpAction {Q₀ : Set ℂ}
    (hQ₀ : IsOpen Q₀) {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ}
    (hA : ContDiffOn ℝ ∞ A Q₀) (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    (q : UnitAddCircle → ℂ) :
    IsCollisionalPeriodicOrbit Q₀ B E q ↔
      (∃ z : BlownUpFreeLoop Q₀,
          IsCriticalPointBlownUpAction A E z ∧ collisionalBlowUp z = q) ∨
        (∃ z : BlownUpTwistedLoop Q₀,
          IsTwistedCriticalPointBlownUpAction A E z ∧ twistedCollisionalBlowUp z = q) := by
  have hB : ContinuousOn B Q₀ := continuousOn_B_of_extDeriv hQ₀ hA hdA
  rw [isCollisionalPeriodicOrbit_iff_exists_blownUpLoop hQ₀ hB hE q]
  refine or_congr (exists_congr fun z ↦ and_congr_left fun _ ↦
      (isCriticalPointBlownUpAction_iff_satisfiesDelayEq hQ₀ hA hdA hE z).symm)
    (exists_congr fun z ↦ and_congr_left fun _ ↦
      (isTwistedCriticalPointBlownUpAction_iff_satisfiesDelayEq hQ₀ hA hdA hE z).symm)

end Papers.arxiv_2503_09209
