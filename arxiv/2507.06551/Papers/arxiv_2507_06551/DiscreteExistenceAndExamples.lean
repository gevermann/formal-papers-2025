module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Liu, Xiongbo Zheng, Xiaole Li, Mingze
   Ji, "A Family of Block-Centered Schemes for Contaminant Transport Equations with Adsorption
   via Integral Method with Variational Limit", arXiv:2507.06551,
   https://arxiv.org/abs/2507.06551. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2507_06551.Defs
public import Papers.arxiv_2507_06551.DirichletAndExamples
public import Papers.arxiv_2507_06551.DiscreteOperators
public import Papers.arxiv_2507_06551.SmoothConvergence
public import Papers.arxiv_2507_06551.StabilityAndConvergence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Unconditional Discrete Existence and Joint Non-Vacuity on Example 1

Formalization of global solvability of the periodic implicit nonlinear IMVL scheme together with
intended-domain joint non-vacuity for Theorems 4.2 and 4.3:

* **Unconditional discrete solvability (`exists_periodicSchemeStep`,
  `exists_periodicSchemeSolution`)**: variational minimization of a coercive convex-plus-quadratic
  energy shows a genuine discrete solution `(C, Z)` exists for every grid `J ≥ 1`, every `h > 0`,
  every `dt > 0`, positive `D`, and every `(H4)` isotherm `φ`.
* **Joint non-vacuity (`ex1_stability_admissible`, `ex1_convergence_admissible`)**: verification of
  every standing, PDE, regularity, and admissibility hypothesis of `periodic_stability` and
  `hos1`–`hos4_convergence` simultaneously on Example 1 (`ex1U`, `ex1D`, `ex1Phi`, `ex1ExactC`,
  `ex1Z`, `ex1ExactF`), along with concrete discrete solutions witnessing the estimates.
-/

public section

namespace Papers.arxiv_2507_06551

open scoped BigOperators

/-! ### 1. Unconditional Global Existence of Periodic IMVL Discrete Solutions -/

section DiscreteExistence

private lemma primitive_nonneg_of_monotone_zero {φ : ℝ → ℝ} (_hcont : Continuous φ)
    (hmono : Monotone φ) (hzero : φ 0 = 0) (s : ℝ) :
    0 ≤ ∫ t in (0 : ℝ)..s, φ t := by
  rcases le_total 0 s with hs | hs
  · exact intervalIntegral.integral_nonneg hs fun t ht ↦ hzero ▸ hmono ht.1
  · rw [intervalIntegral.integral_symm s 0, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hs fun t ht ↦ by
      have hle : φ t ≤ φ 0 := hmono ht.2
      rw [hzero] at hle; linarith

private lemma continuous_primitive_zero (φ : ℝ → ℝ) (hcont : Continuous φ) :
    Continuous (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, φ t) :=
  continuous_iff_continuousAt.mpr fun s ↦
    (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 s)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).continuousAt

/-- Unconditional single-step solvability of the implicit nonlinear periodic IMVL equations for
every `J ≥ 1`, `h > 0`, `dt > 0`, positive `D`, and `(H4)` isotherm `φ`. -/
theorem exists_periodicSchemeStep (J : ℕ) [NeZero J] {m a2 h dt Dmin : ℝ}
    (hm : 0 < coercivityRadius m a2) (hh : 0 < h) (hdt : 0 < dt)
    {φ : ℝ → ℝ} (h4 : IsModelH4 φ) (hDmin : 0 < Dmin)
    {D : ZMod J → ℝ} (hD : ∀ i : ZMod J, Dmin ≤ D i) (rhs : ZMod J → ℝ) :
    ∃ x : ZMod J → ℝ, ∀ i : ZMod J,
      x i + φ (x i) + dt * avgInvOp J m a2 hm (stagDiffCellToNodeOp J m h
        (fun j ↦ -(D j * avgInvOp J m a2 hm (stagDiffNodeToCellOp J m h x) j))) i = rhs i := by
  let invA := avgInvOp J m a2 hm
  let A_op : (ZMod J → ℝ) →ₗ[ℝ] (ZMod J → ℝ) :=
    { toFun := fun v ↦ invA (stagDiffNodeToCellOp J m h v)
      map_add' := fun u v ↦ by simp only [map_add]
      map_smul' := fun r v ↦ by simp only [map_smul, RingHom.id_apply] }
  let L_op : (ZMod J → ℝ) →ₗ[ℝ] (ZMod J → ℝ) :=
    { toFun := fun v ↦ invA (stagDiffCellToNodeOp J m h (fun j ↦ -(D j * A_op v j)))
      map_add' := fun u v ↦ by
        simp only [map_add, Pi.add_apply]
        have hfun : (fun j : ZMod J ↦ -(D j * (A_op u j + A_op v j))) =
            (fun j ↦ -(D j * A_op u j)) + (fun j ↦ -(D j * A_op v j)) := by
          ext j; simp only [Pi.add_apply]; ring
        rw [hfun, map_add, map_add]
      map_smul' := fun r v ↦ by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hfun : (fun j : ZMod J ↦ -(D j * (r * A_op v j))) =
            r • (fun j ↦ -(D j * A_op v j)) := by
          ext j; simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [hfun, map_smul, map_smul] }
  have hcont_φ : Continuous φ := h4.continuous_phi
  have hmono_φ : Monotone φ := h4.monotone_phi
  have hz_φ : φ 0 = 0 := h4.phi_zero
  let E : (ZMod J → ℝ) → ℝ := fun x ↦
    (∑ i : ZMod J, ((1 / 2) * (x i) ^ 2 + (∫ t in (0 : ℝ)..(x i), φ t) - rhs i * x i)) +
      (dt / 2) * ∑ j : ZMod J, D j * (A_op x j) ^ 2
  have hE0 : E 0 = 0 := by
    simp [E, A_op]
  have hE_cont : Continuous E := by
    have hcont1 : Continuous (fun x : ZMod J → ℝ ↦
        ∑ i : ZMod J, ((1 / 2) * (x i) ^ 2 + (∫ t in (0 : ℝ)..(x i), φ t) - rhs i * x i)) :=
      continuous_finsetSum Finset.univ fun i _ ↦
        (((continuous_const.mul ((continuous_apply i).pow 2)).add
          ((continuous_primitive_zero φ hcont_φ).comp (continuous_apply i))).sub
          (continuous_const.mul (continuous_apply i)))
    have hcontA : Continuous A_op := A_op.continuous_of_finiteDimensional
    have hcont2 : Continuous (fun x : ZMod J → ℝ ↦
        (dt / 2) * ∑ j : ZMod J, D j * (A_op x j) ^ 2) :=
      continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul (((continuous_apply j).comp hcontA).pow 2))
    exact hcont1.add hcont2
  let R : ℝ := 2 * Real.sqrt (∑ i : ZMod J, (rhs i) ^ 2) + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hE_coercive : ∀ x : ZMod J → ℝ, R < ‖x‖ → E 0 < E x := by
    intro x hx
    have hsum_gt : R ^ 2 < ∑ i : ZMod J, (x i) ^ 2 := by
      by_contra hle
      push Not at hle
      have hnorm_le : ‖x‖ ≤ R := (pi_norm_le_iff_of_nonneg hR_pos.le).2 fun i ↦ by
        have hsq : (x i) ^ 2 ≤ R ^ 2 :=
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)).trans hle
        rw [Real.norm_eq_abs]
        rw [← sq_abs (x i)] at hsq
        nlinarith [abs_nonneg (x i), hR_pos]
      linarith
    have hsum1 : (1 / 4) * ∑ i : ZMod J, (x i) ^ 2 - ∑ i : ZMod J, (rhs i) ^ 2 ≤
        ∑ i : ZMod J, ((1 / 2) * (x i) ^ 2 - rhs i * x i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      nlinarith [sq_nonneg ((1 / 2) * x i - rhs i)]
    have hphi_nn : 0 ≤ ∑ i : ZMod J, ∫ t in (0 : ℝ)..(x i), φ t :=
      Finset.sum_nonneg fun i _ ↦ primitive_nonneg_of_monotone_zero hcont_φ hmono_φ hz_φ (x i)
    have hQ_nn : 0 ≤ (dt / 2) * ∑ j : ZMod J, D j * (A_op x j) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hDmin.trans_le (hD j)).le (sq_nonneg _))
    have hR_lb : 4 * ∑ i : ZMod J, (rhs i) ^ 2 + 1 ≤ R ^ 2 := by
      have hs := Real.sq_sqrt (Finset.sum_nonneg (s := (Finset.univ : Finset (ZMod J)))
        fun i _ ↦ sq_nonneg (rhs i))
      have hsq_nn : 0 ≤ Real.sqrt (∑ i : ZMod J, (rhs i) ^ 2) := Real.sqrt_nonneg _
      dsimp only [R]; nlinarith
    have hE_gt : 0 < E x := by
      have hsplit : ∑ i : ZMod J,
          ((1 / 2) * (x i) ^ 2 + (∫ t in (0 : ℝ)..(x i), φ t) - rhs i * x i) =
          (∑ i : ZMod J, ((1 / 2) * (x i) ^ 2 - rhs i * x i)) +
            ∑ i : ZMod J, ∫ t in (0 : ℝ)..(x i), φ t := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      dsimp only [E]
      rw [hsplit]
      nlinarith
    rwa [hE0]
  obtain ⟨xStar, -, hxStar_min⟩ :=
    (isCompact_closedBall (0 : ZMod J → ℝ) R).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hE_cont.continuousOn
  have hxStar_glob : ∀ y : ZMod J → ℝ, E xStar ≤ E y := fun y ↦ by
    by_cases hy : y ∈ Metric.closedBall (0 : ZMod J → ℝ) R
    · exact hxStar_min hy
    · have hy_gt : R < ‖y‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hy
      have hx0 : E xStar ≤ E 0 := hxStar_min (Metric.mem_closedBall_self hR_pos.le)
      exact hx0.trans (hE_coercive y hy_gt).le
  refine ⟨xStar, fun i ↦ ?_⟩
  let e : ZMod J → ℝ := Pi.single i 1
  have hmin : IsLocalMin (fun t : ℝ ↦ E (xStar + t • e)) 0 :=
    Filter.Eventually.of_forall fun t ↦ by simpa using hxStar_glob (xStar + t • e)
  have hL_inner : L_op xStar i = ∑ j : ZMod J, D j * A_op xStar j * A_op e j := by
    have hgi : gridInner h (L_op xStar) e = h * ∑ j : ZMod J, D j * A_op xStar j * A_op e j := by
      dsimp only [L_op, A_op]
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [avgInvOp_symm, gridInner_stagDiffCellToNodeOp, ← avgInvOp_stagDiffNodeToCellOp_comm,
        gridInner_apply, ← mul_neg, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [invA]; ring
    have he_gi : gridInner h (L_op xStar) e = h * L_op xStar i := by
      simp only [gridInner_apply, e, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [he_gi] at hgi
    exact mul_left_cancel₀ hh.ne' hgi
  have hderiv : HasDerivAt (fun t : ℝ ↦ E (xStar + t • e))
      (xStar i + φ (xStar i) - rhs i + dt * L_op xStar i) 0 := by
    have hsplit1 : ∀ t : ℝ,
        (∑ j : ZMod J, ((1 / 2) * ((xStar + t • e) j) ^ 2 +
            (∫ u in (0 : ℝ)..((xStar + t • e) j), φ u) - rhs j * ((xStar + t • e) j))) =
          ((1 / 2) * (xStar i + t) ^ 2 + (∫ u in (0 : ℝ)..(xStar i + t), φ u) -
            rhs i * (xStar i + t)) +
          ∑ j ∈ Finset.univ.erase i, ((1 / 2) * (xStar j) ^ 2 +
            (∫ u in (0 : ℝ)..(xStar j), φ u) - rhs j * xStar j) := by
      intro t
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · simp [e]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [e, hji]
    have hd1 : HasDerivAt (fun t : ℝ ↦
        (1 / 2) * (xStar i + t) ^ 2 + (∫ u in (0 : ℝ)..(xStar i + t), φ u) -
          rhs i * (xStar i + t))
        (xStar i + φ (xStar i) - rhs i) 0 := by
      have ha : HasDerivAt (fun t : ℝ ↦ (1 / 2) * (xStar i + t) ^ 2) (xStar i) 0 := by
        have h := (((hasDerivAt_id (0 : ℝ)).const_add (xStar i)).pow 2).const_mul (1 / 2 : ℝ)
        simpa using h
      have hb : HasDerivAt (fun t : ℝ ↦ ∫ u in (0 : ℝ)..(xStar i + t), φ u) (φ (xStar i)) 0 := by
        have hbase : HasDerivAt (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, φ v) (φ (xStar i + 0))
            (xStar i + 0) :=
          intervalIntegral.integral_hasDerivAt_right
            (hcont_φ.intervalIntegrable 0 (xStar i + 0))
            hcont_φ.stronglyMeasurable.stronglyMeasurableAtFilter hcont_φ.continuousAt
        have hadd : HasDerivAt (fun t : ℝ ↦ xStar i + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (xStar i)
        exact (hbase.comp 0 hadd).congr_deriv (by simp : φ (xStar i + 0) * 1 = φ (xStar i))
      have hc : HasDerivAt (fun t : ℝ ↦ rhs i * (xStar i + t)) (rhs i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (xStar i)).const_mul (rhs i)
      exact (ha.add hb).sub hc
    have hd_part1 : HasDerivAt (fun t : ℝ ↦
        ∑ j : ZMod J, ((1 / 2) * ((xStar + t • e) j) ^ 2 +
          (∫ u in (0 : ℝ)..((xStar + t • e) j), φ u) - rhs j * ((xStar + t • e) j)))
        (xStar i + φ (xStar i) - rhs i) 0 := by
      have heq : (fun t : ℝ ↦ ∑ j : ZMod J, ((1 / 2) * ((xStar + t • e) j) ^ 2 +
            (∫ u in (0 : ℝ)..((xStar + t • e) j), φ u) - rhs j * ((xStar + t • e) j))) =
          fun t ↦ ((1 / 2) * (xStar i + t) ^ 2 + (∫ u in (0 : ℝ)..(xStar i + t), φ u) -
            rhs i * (xStar i + t)) +
          ∑ j ∈ Finset.univ.erase i, ((1 / 2) * (xStar j) ^ 2 +
            (∫ u in (0 : ℝ)..(xStar j), φ u) - rhs j * xStar j) := funext hsplit1
      rw [heq]
      exact hd1.add_const _
    have hd_part2 : HasDerivAt
        (fun t : ℝ ↦ (dt / 2) * ∑ j : ZMod J, D j * (A_op (xStar + t • e) j) ^ 2)
        (dt * L_op xStar i) 0 := by
      have hterm : ∀ j : ZMod J,
          HasDerivAt (fun t : ℝ ↦ D j * (A_op (xStar + t • e) j) ^ 2)
            (2 * (D j * A_op xStar j * A_op e j)) 0 := fun j ↦ by
        have hlin : (fun t ↦ A_op (xStar + t • e) j) =
            fun t ↦ A_op xStar j + t * A_op e j := by
          ext t; rw [map_add, map_smul]; rfl
        have hfn : (fun t : ℝ ↦ D j * (A_op (xStar + t • e) j) ^ 2) =
            fun t ↦ D j * (A_op xStar j + t * A_op e j) ^ 2 :=
          funext fun t ↦ by rw [congrFun hlin t]
        rw [hfn]
        have h1 : HasDerivAt (fun t : ℝ ↦ A_op xStar j + t * A_op e j) (A_op e j) 0 := by
          have h := ((hasDerivAt_id (0 : ℝ)).mul_const (A_op e j)).const_add (A_op xStar j)
          exact h.congr_deriv (by simp)
        have hsq : HasDerivAt (fun t : ℝ ↦ (A_op xStar j + t * A_op e j) ^ 2)
            (2 * A_op xStar j * A_op e j) 0 := by
          have h := h1.pow 2
          refine h.congr_deriv ?_
          norm_num
        exact (hsq.const_mul (D j)).congr_deriv (by ring)
      have hsum := HasDerivAt.sum (u := Finset.univ) fun j _ ↦ hterm j
      have hsum_fn : (∑ j : ZMod J, fun t : ℝ ↦ D j * (A_op (xStar + t • e) j) ^ 2) =
          fun t ↦ ∑ j : ZMod J, D j * (A_op (xStar + t • e) j) ^ 2 := by
        ext t; exact Finset.sum_apply t Finset.univ _
      rw [hsum_fn] at hsum
      have hmul := hsum.const_mul (dt / 2)
      refine hmul.congr_deriv ?_
      rw [hL_inner, ← Finset.mul_sum]
      ring
    exact hd_part1.add hd_part2
  have hzero := hmin.hasDerivAt_eq_zero hderiv
  dsimp only [L_op, A_op, invA, LinearMap.coe_mk, AddHom.coe_mk] at hzero
  linarith

/-- Unconditional global existence of periodic discrete IMVL solutions `(C, Z)` for any initial
state `c0`, grid `J ≥ 1`, step sizes `h, dt > 0`, `(H4)` isotherm `φ`, and `D ≥ Dmin > 0`. -/
theorem exists_periodicSchemeSolution (J : ℕ) [NeZero J] {m a2 mStar a2Star h dt Dmin : ℝ}
    (hm : 0 < coercivityRadius m a2) (hmStar : 0 < coercivityRadius mStar a2Star)
    (hh : 0 < h) (hdt : 0 < dt) {φ : ℝ → ℝ} (h4 : IsModelH4 φ) (hDmin : 0 < Dmin)
    {D : ZMod J → ℝ} (hD : ∀ i : ZMod J, Dmin ≤ D i)
    (u : ZMod J → ℝ) (f : ℕ → ZMod J → ℝ) (c0 : ZMod J → ℝ) :
    ∃ C Z : ℕ → ZMod J → ℝ, C 0 = c0 ∧ ∀ N : ℕ,
      IsPeriodicSchemeSolution m a2 mStar h dt (avgInvOp J mStar a2Star hmStar) φ u D f C Z N := by
  let invA := avgInvOp J m a2 hm
  let invAStar := avgInvOp J mStar a2Star hmStar
  let rhsFn : ℕ → (ZMod J → ℝ) → (ZMod J → ℝ) := fun n cPrev ↦
    fun i ↦ cPrev i + φ (cPrev i) +
      dt * (-(invAStar (nodeDiffOp J mStar h (fun j ↦ u j * cPrev j)) i) + f (n + 1) i)
  have hstep : ∀ n (cPrev : ZMod J → ℝ), ∃ cNext : ZMod J → ℝ, ∀ i : ZMod J,
      cNext i + φ (cNext i) + dt * invA (stagDiffCellToNodeOp J m h
        (fun j ↦ -(D j * invA (stagDiffNodeToCellOp J m h cNext) j))) i = rhsFn n cPrev i :=
    fun n cPrev ↦ exists_periodicSchemeStep J hm hh hdt h4 hDmin hD (rhsFn n cPrev)
  let C : ℕ → ZMod J → ℝ := Nat.rec c0 (fun n cPrev ↦ Classical.choose (hstep n cPrev))
  let Z : ℕ → ZMod J → ℝ := fun k j ↦ -(D j * invA (stagDiffNodeToCellOp J m h (C k)) j)
  refine ⟨C, Z, rfl, fun N ↦ ?_⟩
  rw [isPeriodicSchemeSolution_iff]
  refine ⟨fun n _ ↦ ?_, fun n _ ↦ ?_⟩
  · rw [periodicSchemeEq1_iff]
    have hchoose : ∀ i : ZMod J,
        C (n + 1) i + φ (C (n + 1) i) + dt * invA (stagDiffCellToNodeOp J m h (Z (n + 1))) i =
          rhsFn n (C n) i := fun i ↦ by
      simpa only [C, Z] using Classical.choose_spec (hstep n (C n)) i
    have heq_inv : timeDiff dt C n + timeDiff dt (fun k i ↦ φ (C k i)) n +
          invA (stagDiffCellToNodeOp J m h (Z (n + 1))) =
        -(invAStar (nodeDiffOp J mStar h (fun i ↦ u i * C n i))) + f (n + 1) := by
      ext i
      have hci := hchoose i
      dsimp only [rhsFn] at hci
      simp only [Pi.add_apply, Pi.neg_apply, timeDiff_apply]
      have hsub : (C (n + 1) i - C n i) + (φ (C (n + 1) i) - φ (C n i)) +
          dt * invA (stagDiffCellToNodeOp J m h (Z (n + 1))) i =
          dt * (-(invAStar (nodeDiffOp J mStar h (fun j ↦ u j * C n j)) i) + f (n + 1) i) := by
        linarith
      have hdiv := congrArg (· / dt) hsub
      field_simp [hdt.ne'] at hdiv ⊢
      linarith
    have hap := congrArg (avgOp J m a2) heq_inv
    simpa only [map_add, map_neg, invA, avgOp_avgInvOp] using hap
  · rw [periodicSchemeEq2_iff]
    have hz_eq : (fun j ↦ Z n j / D j) = -(invA (stagDiffNodeToCellOp J m h (C n))) := by
      ext j
      have hDj : D j ≠ 0 := (hDmin.trans_le (hD j)).ne'
      simp only [Z, Pi.neg_apply]
      field_simp [hDj]
    rw [hz_eq, map_neg]
    dsimp only [invA]
    rw [avgOp_avgInvOp]
    abel

end DiscreteExistence

/-! ### 2. Joint Non-Vacuity on Example 1 and Parameter Admissibility -/

section JointNonVacuity

private lemma iteratedDeriv_slice_fst {g : ℝ × ℝ → ℝ} {n k : ℕ}
    (hg : ContDiff ℝ n g) (hk : k ≤ n) (x t : ℝ) :
    iteratedDeriv k (fun y ↦ g (y, t)) x =
      iteratedFDeriv ℝ k g (x, t) (fun _ ↦ ((1 : ℝ), (0 : ℝ))) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    rw [iteratedDeriv_succ]
    have hfun : (iteratedDeriv k fun y ↦ g (y, t)) =
        fun y ↦ iteratedFDeriv ℝ k g (y, t) (fun _ ↦ ((1 : ℝ), (0 : ℝ))) :=
      funext fun y ↦ ih hk_le y
    rw [hfun]
    have hdiff_F : DifferentiableAt ℝ (iteratedFDeriv ℝ k g) (x, t) :=
      hg.differentiable_iteratedFDeriv
        (Nat.cast_lt.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)) (x, t)
    have hcomp : HasFDerivAt (fun y : ℝ ↦ (y, t))
        ((1 : ℝ →L[ℝ] ℝ).prod (0 : ℝ →L[ℝ] ℝ)) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have heval1 : HasFDerivAt (fun y : ℝ ↦ iteratedFDeriv ℝ k g (y, t))
        ((fderiv ℝ (iteratedFDeriv ℝ k g) (x, t)).comp
          ((1 : ℝ →L[ℝ] ℝ).prod (0 : ℝ →L[ℝ] ℝ))) x :=
      hdiff_F.hasFDerivAt.comp x hcomp
    have heval : HasFDerivAt
        (fun y : ℝ ↦ iteratedFDeriv ℝ k g (y, t) (fun _ ↦ ((1 : ℝ), (0 : ℝ))))
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ
          (fun _ ↦ ((1 : ℝ), (0 : ℝ)))).comp
          ((fderiv ℝ (iteratedFDeriv ℝ k g) (x, t)).comp
            ((1 : ℝ →L[ℝ] ℝ).prod (0 : ℝ →L[ℝ] ℝ)))) x :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ
        (fun _ ↦ ((1 : ℝ), (0 : ℝ)))).hasFDerivAt.comp x heval1
    have hder := heval.hasDerivAt.deriv
    rw [hder]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      one_apply_eq_self, zero_apply,
      ContinuousMultilinearMap.apply_apply, iteratedFDeriv_succ_apply_left]
    rfl

private lemma iteratedDeriv_slice_snd {g : ℝ × ℝ → ℝ} {n k : ℕ}
    (hg : ContDiff ℝ n g) (hk : k ≤ n) (x t : ℝ) :
    iteratedDeriv k (fun τ ↦ g (x, τ)) t =
      iteratedFDeriv ℝ k g (x, t) (fun _ ↦ ((0 : ℝ), (1 : ℝ))) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    rw [iteratedDeriv_succ]
    have hfun : (iteratedDeriv k fun τ ↦ g (x, τ)) =
        fun τ ↦ iteratedFDeriv ℝ k g (x, τ) (fun _ ↦ ((0 : ℝ), (1 : ℝ))) :=
      funext fun τ ↦ ih hk_le τ
    rw [hfun]
    have hdiff_F : DifferentiableAt ℝ (iteratedFDeriv ℝ k g) (x, t) :=
      hg.differentiable_iteratedFDeriv
        (Nat.cast_lt.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)) (x, t)
    have hcomp : HasFDerivAt (fun τ : ℝ ↦ (x, τ))
        ((0 : ℝ →L[ℝ] ℝ).prod (1 : ℝ →L[ℝ] ℝ)) t :=
      (hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)
    have heval1 : HasFDerivAt (fun τ : ℝ ↦ iteratedFDeriv ℝ k g (x, τ))
        ((fderiv ℝ (iteratedFDeriv ℝ k g) (x, t)).comp
          ((0 : ℝ →L[ℝ] ℝ).prod (1 : ℝ →L[ℝ] ℝ))) t :=
      hdiff_F.hasFDerivAt.comp t hcomp
    have heval : HasFDerivAt
        (fun τ : ℝ ↦ iteratedFDeriv ℝ k g (x, τ) (fun _ ↦ ((0 : ℝ), (1 : ℝ))))
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ
          (fun _ ↦ ((0 : ℝ), (1 : ℝ)))).comp
          ((fderiv ℝ (iteratedFDeriv ℝ k g) (x, t)).comp
            ((0 : ℝ →L[ℝ] ℝ).prod (1 : ℝ →L[ℝ] ℝ)))) t :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ
        (fun _ ↦ ((0 : ℝ), (1 : ℝ)))).hasFDerivAt.comp t heval1
    have hder := heval.hasDerivAt.deriv
    rw [hder]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      one_apply_eq_self, zero_apply,
      ContinuousMultilinearMap.apply_apply, iteratedFDeriv_succ_apply_left]
    rfl

private lemma deriv_time_deriv_space_eq {g : ℝ × ℝ → ℝ} {n : ℕ}
    (hg : ContDiff ℝ n g) (hn : 2 ≤ n) (x t : ℝ) :
    deriv (fun τ ↦ deriv (fun y ↦ g (y, τ)) x) t =
      iteratedFDeriv ℝ 2 g (x, t) (Fin.cons ((0 : ℝ), (1 : ℝ)) (fun _ ↦ ((1 : ℝ), (0 : ℝ)))) := by
  have h1 : ∀ τ : ℝ, deriv (fun y ↦ g (y, τ)) x =
      iteratedFDeriv ℝ 1 g (x, τ) (fun _ ↦ ((1 : ℝ), (0 : ℝ))) := fun τ ↦ by
    simpa only [iteratedDeriv_one] using iteratedDeriv_slice_fst (k := 1) hg (by omega) x τ
  simp_rw [h1]
  have hdiff_F : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 g) (x, t) :=
    hg.differentiable_iteratedFDeriv (Nat.cast_lt.mpr (by omega : 1 < n)) (x, t)
  have hcomp : HasFDerivAt (fun τ : ℝ ↦ (x, τ)) ((0 : ℝ →L[ℝ] ℝ).prod (1 : ℝ →L[ℝ] ℝ)) t :=
    (hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)
  have heval1 : HasFDerivAt (fun τ : ℝ ↦ iteratedFDeriv ℝ 1 g (x, τ))
      ((fderiv ℝ (iteratedFDeriv ℝ 1 g) (x, t)).comp
        ((0 : ℝ →L[ℝ] ℝ).prod (1 : ℝ →L[ℝ] ℝ))) t :=
    hdiff_F.hasFDerivAt.comp t hcomp
  have heval : HasFDerivAt
      (fun τ : ℝ ↦ iteratedFDeriv ℝ 1 g (x, τ) (fun _ ↦ ((1 : ℝ), (0 : ℝ))))
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ × ℝ) ℝ
        (fun _ ↦ ((1 : ℝ), (0 : ℝ)))).comp
        ((fderiv ℝ (iteratedFDeriv ℝ 1 g) (x, t)).comp
          ((0 : ℝ →L[ℝ] ℝ).prod (1 : ℝ →L[ℝ] ℝ)))) t :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ × ℝ) ℝ
      (fun _ ↦ ((1 : ℝ), (0 : ℝ)))).hasFDerivAt.comp t heval1
  rw [heval.hasDerivAt.deriv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    one_apply_eq_self, zero_apply,
    ContinuousMultilinearMap.apply_apply, iteratedFDeriv_succ_apply_left]
  rfl

private lemma continuous_slice_iteratedDeriv_fst {g : ℝ × ℝ → ℝ} {n k : ℕ}
    (hg : ContDiff ℝ n g) (hk : k ≤ n) :
    Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ g (y, p.2)) p.1) := by
  have heq : (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ g (y, p.2)) p.1) =
      fun p : ℝ × ℝ ↦ iteratedFDeriv ℝ k g p (fun _ ↦ ((1 : ℝ), (0 : ℝ))) :=
    funext fun p ↦ iteratedDeriv_slice_fst hg hk p.1 p.2
  rw [heq]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ
    (fun _ ↦ ((1 : ℝ), (0 : ℝ)))).continuous.comp
    (hg.continuous_iteratedFDeriv (Nat.cast_le.mpr hk))

private lemma continuous_slice_iteratedDeriv_snd {g : ℝ × ℝ → ℝ} {n k : ℕ}
    (hg : ContDiff ℝ n g) (hk : k ≤ n) :
    Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun τ ↦ g (p.1, τ)) p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun τ ↦ g (p.1, τ)) p.2) =
      fun p : ℝ × ℝ ↦ iteratedFDeriv ℝ k g p (fun _ ↦ ((0 : ℝ), (1 : ℝ))) :=
    funext fun p ↦ iteratedDeriv_slice_snd hg hk p.1 p.2
  rw [heq]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ
    (fun _ ↦ ((0 : ℝ), (1 : ℝ)))).continuous.comp
    (hg.continuous_iteratedFDeriv (Nat.cast_le.mpr hk))

private lemma continuous_deriv_time_deriv_space {g : ℝ × ℝ → ℝ} {n : ℕ}
    (hg : ContDiff ℝ n g) (hn : 2 ≤ n) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ deriv (fun y ↦ g (y, τ)) p.1) p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ deriv (fun y ↦ g (y, τ)) p.1) p.2) =
      fun p : ℝ × ℝ ↦ iteratedFDeriv ℝ 2 g p
        (Fin.cons ((0 : ℝ), (1 : ℝ)) (fun _ ↦ ((1 : ℝ), (0 : ℝ)))) :=
    funext fun p ↦ deriv_time_deriv_space_eq hg hn p.1 p.2
  rw [heq]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ × ℝ) ℝ
    (Fin.cons ((0 : ℝ), (1 : ℝ)) (fun _ ↦ ((1 : ℝ), (0 : ℝ))))).continuous.comp
    (hg.continuous_iteratedFDeriv (Nat.cast_le.mpr hn))

/-- Exact diffusive flux $z(x, t) = -D(x) c_x(x, t)$ for Section 5 Example 1. -/
noncomputable def ex1Z (x t : ℝ) : ℝ :=
  -(ex1D x * (Real.exp (-t) * Real.cos (2 * x)))

theorem ex1Z_def : ex1Z = fun x t ↦ -(ex1D x * (Real.exp (-t) * Real.cos (2 * x))) := by rfl

@[simp, grind =]
theorem ex1Z_apply (x t : ℝ) : ex1Z x t = -(ex1D x * (Real.exp (-t) * Real.cos (2 * x))) := by rfl

/-- Joint non-vacuity for Theorem 4.2 (`periodic_stability`): HOS1–HOS4 satisfy all standing
stability hypotheses (`0 < R_a`, `0 < R_a^*`, `m^2 < 7/2`), Example 1 data satisfies `(H3)` and
`(H4)`, and a genuine periodic discrete solution exists for every mesh `J ≥ 1` and step `dt > 0`. -/
theorem ex1_stability_admissible {T : ℝ} (hT : 0 < T) :
    (0 < coercivityRadius hos1M hos1A2 ∧ hos1M ^ 2 < 7 / 2) ∧
    (0 < coercivityRadius hos2M hos2A2 ∧ hos2M ^ 2 < 7 / 2) ∧
    (0 < coercivityRadius hos3M hos3A2 ∧ hos3M ^ 2 < 7 / 2) ∧
    (0 < coercivityRadius hos4StagM hos4StagA2 ∧ 0 < coercivityRadius hos4NodeM hos4NodeA2 ∧
      hos4StagM ^ 2 < 7 / 2) ∧
    IsModelH3 (2 * Real.pi) (1 / 10) (3 / 10) ex1U ex1D ∧
    IsModelH4 ex1Phi ∧
    ∃ τ₀ h₀ K : ℝ, 0 < τ₀ ∧ 0 < h₀ ∧ 0 < K ∧
      ∀ (J N : ℕ) [NeZero J] {h dt : ℝ},
        h = (2 * Real.pi) / J → 0 < dt → dt ≤ τ₀ → h ≤ h₀ → (N : ℝ) * dt ≤ T →
        ∃ C Z : ℕ → ZMod J → ℝ,
          C 0 = (fun i ↦ ex1C0 (gridNode (2 * Real.pi) J i.val)) ∧
          (∀ hmStar : 0 < coercivityRadius hos4NodeM hos4NodeA2,
            IsPeriodicSchemeSolution hos4StagM hos4StagA2 hos4NodeM h dt
              (avgInvOp J hos4NodeM hos4NodeA2 hmStar) ex1Phi
              (fun i ↦ ex1U (gridNode (2 * Real.pi) J i.val))
              (fun i ↦ ex1D (gridCenter (2 * Real.pi) J i.val))
              (fun k i ↦ ex1ExactF (gridNode (2 * Real.pi) J i.val) (k * dt)) C Z N ∧
            gridNormSq h (C N) + gridNormSq h (Z N) ≤
              K * (gridNormSq h (fun i ↦ psiFn ex1Phi (C 0 i)) + gridNormSq h (Z 0) +
                ∑ n ∈ Finset.range (N + 1), dt * gridNormSq h
                  (fun i : ZMod J ↦ ex1ExactF (gridNode (2 * Real.pi) J i.val) (n * dt)))) := by
  have h1 : 0 < coercivityRadius hos1M hos1A2 := by rw [hos1_coercivityRadius]; norm_num
  have h2 : 0 < coercivityRadius hos2M hos2A2 := by rw [hos2_coercivityRadius]; norm_num
  have h3c : 0 < coercivityRadius hos3M hos3A2 := by rw [hos3_coercivityRadius]; norm_num
  have h4s : 0 < coercivityRadius hos4StagM hos4StagA2 := by
    rw [hos4Stag_coercivityRadius]; norm_num
  have h4n : 0 < coercivityRadius hos4NodeM hos4NodeA2 := by
    rw [hos4Node_coercivityRadius]; norm_num
  obtain ⟨τ₀, h₀, K, hτ₀, hh₀, hK, hstab⟩ :=
    periodic_stability (mul_pos zero_lt_two Real.pi_pos) hT h4s h4n hos4StagM_sq_lt
      ex1_isModelH3 ex1_isModelH4
  refine ⟨⟨h1, hos1M_sq_lt⟩, ⟨h2, hos2M_sq_lt⟩, ⟨h3c, hos3M_sq_lt⟩,
    ⟨h4s, h4n, hos4StagM_sq_lt⟩, ex1_isModelH3, ex1_isModelH4, τ₀, h₀, K, hτ₀, hh₀, hK, ?_⟩
  intro J N _ h dt hh hdt_pos hdt_le hh_le hNdt
  have hh_pos : 0 < h := by
    rw [hh]; exact div_pos (mul_pos zero_lt_two Real.pi_pos) (Nat.cast_pos.mpr (NeZero.pos J))
  obtain ⟨C, Z, hC0, hsol⟩ := exists_periodicSchemeSolution J h4s h4n hh_pos hdt_pos
    ex1_isModelH4 (Dmin := (1 / 10 : ℝ)) (by norm_num)
    (D := fun i ↦ ex1D (gridCenter (2 * Real.pi) J i.val)) (fun i ↦ by
      simp only [ex1D_apply]
      linarith [Real.neg_one_le_cos (2 * gridCenter (2 * Real.pi) J i.val)])
    (fun i ↦ ex1U (gridNode (2 * Real.pi) J i.val))
    (fun k i ↦ ex1ExactF (gridNode (2 * Real.pi) J i.val) (k * dt))
    (fun i ↦ ex1C0 (gridNode (2 * Real.pi) J i.val))
  refine ⟨C, Z, hC0, fun hmStar ↦ ?_⟩
  have hsol' := hsol N
  have hst := hstab J N hh hdt_pos hdt_le hh_le hNdt hsol'
  exact ⟨hsol', hst⟩

/-- Joint non-vacuity for Theorem 4.3 (`hos1`–`hos4_convergence`) on Example 1: `ex1U`, `ex1D`,
`ex1Phi`, `ex1ExactC`, `ex1Z`, `ex1ExactF` satisfy every PDE, periodicity, regularity, and scheme
solvability hypothesis of `hos1_convergence` through `hos4_convergence` simultaneously, with
concrete discrete solutions achieving $O(h^{2s} + \Delta t^2)$ convergence for $s = 4, 6, 8$. -/
theorem ex1_convergence_admissible {T : ℝ} (hT : 0 < T) :
    (0 < coercivityRadius hos1M hos1A2 ∧
      0 < coercivityRadius hos2M hos2A2 ∧
      0 < coercivityRadius hos3M hos3A2 ∧
      0 < coercivityRadius hos4StagM hos4StagA2 ∧
      0 < coercivityRadius hos4NodeM hos4NodeA2) ∧
    (ContDiff ℝ 9 ex1U ∧
      (∀ t : ℝ, Function.Periodic (fun x ↦ ex1ExactC x t) (2 * Real.pi)) ∧
      (∀ t ∈ Set.Icc 0 T, ContDiff ℝ 9 (fun x ↦ ex1ExactC x t)) ∧
      (∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ ex1Z x t) (2 * Real.pi) ∧
        ContDiff ℝ 9 (fun x ↦ ex1Z x t)) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, deriv (fun y ↦ ex1ExactC y t) x = -(ex1Z x t / ex1D x)) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        deriv (fun τ ↦ ex1ExactC x τ) t + deriv (fun τ ↦ ex1Phi (ex1ExactC x τ)) t +
          deriv (fun y ↦ ex1Z y t) x + deriv (fun y ↦ ex1U y * ex1ExactC y t) x =
          ex1ExactF x t)) ∧
    ∃ τ₀ K : ℝ, 0 < τ₀ ∧ 0 < K ∧
      ∀ (J N : ℕ) [NeZero J] {h dt : ℝ},
        h = (2 * Real.pi) / J → 0 < dt → dt ≤ τ₀ → (N : ℝ) * dt ≤ T →
        ∃ C Z : ℕ → ZMod J → ℝ,
          (∀ i : ZMod J, C 0 i = ex1ExactC (gridNode (2 * Real.pi) J i.val) 0) ∧
          (∀ hmStar : 0 < coercivityRadius hos4NodeM hos4NodeA2,
            IsPeriodicSchemeSolution hos4StagM hos4StagA2 hos4NodeM h dt
              (avgInvOp J hos4NodeM hos4NodeA2 hmStar) ex1Phi
              (fun i ↦ ex1U (gridNode (2 * Real.pi) J i.val))
              (fun i ↦ ex1D (gridCenter (2 * Real.pi) J i.val))
              (fun k i ↦ ex1ExactF (gridNode (2 * Real.pi) J i.val) (k * dt)) C Z N ∧
            ∑ n ∈ Finset.range N, dt * gridNormSq h (C (n + 1) -
                fun i ↦ ex1ExactC (gridNode (2 * Real.pi) J i.val) ((n + 1 : ℕ) * dt)) ≤
              K * (h ^ 16 + dt ^ 2)) := by
  have h1 : 0 < coercivityRadius hos1M hos1A2 := by rw [hos1_coercivityRadius]; norm_num
  have h2 : 0 < coercivityRadius hos2M hos2A2 := by rw [hos2_coercivityRadius]; norm_num
  have h3c : 0 < coercivityRadius hos3M hos3A2 := by rw [hos3_coercivityRadius]; norm_num
  have h4s : 0 < coercivityRadius hos4StagM hos4StagA2 := by
    rw [hos4Stag_coercivityRadius]; norm_num
  have h4n : 0 < coercivityRadius hos4NodeM hos4NodeA2 := by
    rw [hos4Node_coercivityRadius]; norm_num
  have hu_cd : ContDiff ℝ 9 ex1U := by
    rw [ex1U_def]
    exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hc_joint : ContDiff ℝ 9 (fun p : ℝ × ℝ ↦ ex1ExactC p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ ex1ExactC p.1 p.2) =
        fun p ↦ Real.exp (-p.2) * (Real.sin (2 * p.1) + 1) / 2 := by
      ext p; simp [ex1ExactC_apply]
    rw [heq]
    exact (((Real.contDiff_exp.comp contDiff_snd.neg).mul
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).add contDiff_const)).div_const 2)
  have hz_joint : ContDiff ℝ 9 (fun p : ℝ × ℝ ↦ ex1Z p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ ex1Z p.1 p.2) =
        fun p ↦ -((1 / 10 : ℝ) * (Real.cos (2 * p.1) + 2) *
          (Real.exp (-p.2) * Real.cos (2 * p.1))) := by
      ext p; simp [ex1Z_apply, ex1D_apply]
    rw [heq]
    exact ((contDiff_const.mul
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)).add contDiff_const)).mul
      ((Real.contDiff_exp.comp contDiff_snd.neg).mul
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)))).neg
  have hphi_joint : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ ex1Phi (ex1ExactC p.1 p.2)) := by
    have heq : (fun p : ℝ × ℝ ↦ ex1Phi (ex1ExactC p.1 p.2)) =
        fun p ↦ (5 * ex1ExactC p.1 p.2) / (1 + 6 * ex1ExactC p.1 p.2) := by
      ext p
      have hc0 : 0 ≤ ex1ExactC p.1 p.2 := by
        simp only [ex1ExactC_apply]
        exact div_nonneg (mul_nonneg (Real.exp_pos _).le
          (by linarith [Real.neg_one_le_sin (2 * p.1)])) (by norm_num)
      exact ex1Phi_eq_of_nonneg hc0
    rw [heq]
    have hc2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ ex1ExactC p.1 p.2) := hc_joint.of_le (by norm_num)
    refine (contDiff_const.mul hc2).div (contDiff_const.add (contDiff_const.mul hc2)) ?_
    intro p
    have hc0 : 0 ≤ ex1ExactC p.1 p.2 := by
      simp only [ex1ExactC_apply]
      exact div_nonneg (mul_nonneg (Real.exp_pos _).le
        (by linarith [Real.neg_one_le_sin (2 * p.1)])) (by norm_num)
    linarith
  have hc_xcd : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 9 (fun x ↦ ex1ExactC x t) := fun t _ ↦
    hc_joint.comp (contDiff_id.prodMk contDiff_const)
  have hz_per : ∀ t ∈ Set.Icc 0 T,
      Function.Periodic (fun x ↦ ex1Z x t) (2 * Real.pi) ∧ ContDiff ℝ 9 (fun x ↦ ex1Z x t) := by
    intro t _
    refine ⟨fun x ↦ ?_, hz_joint.comp (contDiff_id.prodMk contDiff_const)⟩
    have hmul : 2 * (x + 2 * Real.pi) = (2 * x + 2 * Real.pi) + 2 * Real.pi := by ring
    simp only [ex1Z_apply, ex1D_apply, hmul, Real.cos_add_two_pi]
  have hc_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (fun τ ↦ ex1ExactC x τ) t :=
    fun x t _ ↦ ((hc_joint.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)).contDiffAt
  have hphi_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      ContDiffAt ℝ 2 (fun τ ↦ ex1Phi (ex1ExactC x τ)) t := fun x t _ ↦
    (hphi_joint.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have hcx_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      ContDiffAt ℝ 1 (fun τ ↦ deriv (fun y ↦ ex1ExactC y τ) x) t := fun x t _ ↦ by
    have hder : (fun τ ↦ deriv (fun y ↦ ex1ExactC y τ) x) =
        fun τ ↦ Real.exp (-τ) * Real.cos (2 * x) := by
      ext τ
      have hdc_eq : (fun y : ℝ ↦ ex1ExactC y τ) =
          fun y ↦ Real.exp (-τ) * (Real.sin (2 * y) + 1) / 2 :=
        funext fun y ↦ ex1ExactC_apply y τ
      have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (2 * y)) (Real.cos (2 * x) * 2) x :=
        (Real.hasDerivAt_sin (2 * x)).comp x
          (((hasDerivAt_id x).const_mul 2).congr_deriv (mul_one 2))
      have hdc : HasDerivAt (fun y ↦ Real.exp (-τ) * (Real.sin (2 * y) + 1) / 2)
          (Real.exp (-τ) * Real.cos (2 * x)) x :=
        (((hsin.add_const 1).const_mul (Real.exp (-τ))).div_const 2).congr_deriv (by ring)
      rw [hdc_eq, hdc.deriv]
    rw [hder]
    exact (((Real.contDiff_exp (n := 1)).comp contDiff_neg).mul contDiff_const).contDiffAt
  have hpde2 : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      deriv (fun y ↦ ex1ExactC y t) x = -(ex1Z x t / ex1D x) := fun x t _ ↦ by
    have hdc_eq : (fun y : ℝ ↦ ex1ExactC y t) =
        fun y ↦ Real.exp (-t) * (Real.sin (2 * y) + 1) / 2 :=
      funext fun y ↦ ex1ExactC_apply y t
    have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (2 * y)) (Real.cos (2 * x) * 2) x :=
      (Real.hasDerivAt_sin (2 * x)).comp x
        (((hasDerivAt_id x).const_mul 2).congr_deriv (mul_one 2))
    have hdc : HasDerivAt (fun y ↦ Real.exp (-t) * (Real.sin (2 * y) + 1) / 2)
        (Real.exp (-t) * Real.cos (2 * x)) x :=
      (((hsin.add_const 1).const_mul (Real.exp (-t))).div_const 2).congr_deriv (by ring)
    have hDpos : ex1D x ≠ 0 := by
      simp only [ex1D_apply]
      linarith [Real.neg_one_le_cos (2 * x)]
    rw [hdc_eq, hdc.deriv, ex1Z_apply]
    field_simp [hDpos]
  have hpde1 : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      deriv (fun τ ↦ ex1ExactC x τ) t + deriv (fun τ ↦ ex1Phi (ex1ExactC x τ)) t +
        deriv (fun y ↦ ex1Z y t) x + deriv (fun y ↦ ex1U y * ex1ExactC y t) x =
        ex1ExactF x t := fun x t _ ↦ by
    have hid := ex1_pde_identity x t
    have hdc : ∀ ξ, deriv (fun y ↦ ex1ExactC y t) ξ = Real.exp (-t) * Real.cos (2 * ξ) :=
      fun ξ ↦ by
        have hdc_eq : (fun y : ℝ ↦ ex1ExactC y t) =
            fun y ↦ Real.exp (-t) * (Real.sin (2 * y) + 1) / 2 :=
          funext fun y ↦ ex1ExactC_apply y t
        have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (2 * y)) (Real.cos (2 * ξ) * 2) ξ :=
          (Real.hasDerivAt_sin (2 * ξ)).comp ξ
            (((hasDerivAt_id ξ).const_mul 2).congr_deriv (mul_one 2))
        have hd : HasDerivAt (fun y ↦ Real.exp (-t) * (Real.sin (2 * y) + 1) / 2)
            (Real.exp (-t) * Real.cos (2 * ξ)) ξ :=
          (((hsin.add_const 1).const_mul (Real.exp (-t))).div_const 2).congr_deriv (by ring)
        rw [hdc_eq, hd.deriv]
    have hflux_eq : (fun ξ ↦ ex1U ξ * ex1ExactC ξ t - ex1D ξ * deriv (fun y ↦ ex1ExactC y t) ξ) =
        fun ξ ↦ ex1U ξ * ex1ExactC ξ t + ex1Z ξ t := by
      ext ξ; rw [hdc ξ, ex1Z_apply]; ring
    have hd_uc : DifferentiableAt ℝ (fun ξ ↦ ex1U ξ * ex1ExactC ξ t) x :=
      ((hu_cd.differentiable (by norm_num)).mul
        ((hc_joint.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num))) x
    have hd_z : DifferentiableAt ℝ (fun ξ ↦ ex1Z ξ t) x :=
      ((hz_joint.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)) x
    have hderiv_add : deriv (fun ξ ↦ ex1U ξ * ex1ExactC ξ t + ex1Z ξ t) x =
        deriv (fun ξ ↦ ex1U ξ * ex1ExactC ξ t) x + deriv (fun ξ ↦ ex1Z ξ t) x :=
      deriv_add hd_uc hd_z
    rw [hflux_eq, hderiv_add] at hid
    linarith
  have hc_xc : ∀ k ≤ 9, ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ ex1ExactC y p.2) p.1)
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 T) := fun k hk ↦
    (continuous_slice_iteratedDeriv_fst (n := 9) hc_joint hk).continuousOn
  have hz_xc : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 9 (fun y ↦ ex1Z y p.2) p.1)
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 T) :=
    (continuous_slice_iteratedDeriv_fst (n := 9) hz_joint le_rfl).continuousOn
  have hc_t1c : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ ex1ExactC p.1 τ) p.2)
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 T) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ ex1ExactC p.1 τ) p.2) =
        fun p : ℝ × ℝ ↦ iteratedDeriv 1 (fun τ ↦ ex1ExactC p.1 τ) p.2 := by
      ext p; simp [iteratedDeriv_one]
    rw [heq]; exact (continuous_slice_iteratedDeriv_snd (n := 9) hc_joint (by decide)).continuousOn
  have hc_t2c : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun τ ↦ ex1ExactC p.1 τ) p.2)
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 T) :=
    (continuous_slice_iteratedDeriv_snd (n := 9) hc_joint (by decide)).continuousOn
  have hphi_t2c : ContinuousOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun τ ↦ ex1Phi (ex1ExactC p.1 τ)) p.2)
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 T) :=
    (continuous_slice_iteratedDeriv_snd (n := 2) hphi_joint le_rfl).continuousOn
  have hcx_t1c : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ deriv (fun y ↦ ex1ExactC y τ) p.1) p.2)
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 T) :=
    (continuous_deriv_time_deriv_space (n := 9) hc_joint (by decide)).continuousOn
  obtain ⟨τ₀, K, hτ₀, hK, hconv⟩ :=
    hos4_convergence (mul_pos zero_lt_two Real.pi_pos) hT h4s h4n ex1_isModelH3 hu_cd
      ex1_isModelH4 ex1_periodic hc_xcd hz_per hc_tcd hphi_tcd hcx_tcd
      hc_xc hz_xc hc_t1c hc_t2c hphi_t2c hcx_t1c hpde2 hpde1
  refine ⟨⟨h1, h2, h3c, h4s, h4n⟩, ⟨hu_cd, ex1_periodic, hc_xcd, hz_per, hpde2, hpde1⟩,
    τ₀, K, hτ₀, hK, ?_⟩
  intro J N _ h dt hh hdt_pos hdt_le hNdt
  have hh_pos : 0 < h := by
    rw [hh]; exact div_pos (mul_pos zero_lt_two Real.pi_pos) (Nat.cast_pos.mpr (NeZero.pos J))
  obtain ⟨C, Z, hC0, hsol⟩ := exists_periodicSchemeSolution J h4s h4n hh_pos hdt_pos
    ex1_isModelH4 (Dmin := (1 / 10 : ℝ)) (by norm_num)
    (D := fun i ↦ ex1D (gridCenter (2 * Real.pi) J i.val)) (fun i ↦ by
      simp only [ex1D_apply]
      linarith [Real.neg_one_le_cos (2 * gridCenter (2 * Real.pi) J i.val)])
    (fun i ↦ ex1U (gridNode (2 * Real.pi) J i.val))
    (fun k i ↦ ex1ExactF (gridNode (2 * Real.pi) J i.val) (k * dt))
    (fun i ↦ ex1ExactC (gridNode (2 * Real.pi) J i.val) 0)
  have hC0' : ∀ i : ZMod J, C 0 i = ex1ExactC (gridNode (2 * Real.pi) J i.val) 0 := fun i ↦ by
    rw [hC0]
  refine ⟨C, Z, hC0', fun hmStar ↦ ?_⟩
  have hsol' := hsol N
  have hconv' := hconv J N hh hdt_pos hdt_le hNdt hC0' hsol'
  exact ⟨hsol', hconv'⟩

end JointNonVacuity

end Papers.arxiv_2507_06551
