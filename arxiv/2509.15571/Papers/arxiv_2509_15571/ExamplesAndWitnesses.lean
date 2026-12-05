module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Elamvazhuthi, Sachin Shivakumar,
   "Uniform Sampling from the Reachable Set Using Optimal Transport", arXiv:2509.15571,
   https://arxiv.org/abs/2509.15571. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Papers.arxiv_2509_15571.OptimizationProblems

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Concrete Dynamical Systems, Mollifier Witness, Non-Vacuity, and Counterexample

This module provides concrete instantiations and counterexamples from Section IV, Appendix A, and
Appendix D of Karthik Elamvazhuthi and Sachin Shivakumar, *Uniform Sampling from the Reachable Set
Using Optimal Transport* (`arXiv:2509.15571`):

## Main declarations

* `defaultMollifier`: explicit `SymmetricPositiveMollifier d` built from a normalized smooth bump
  function supported on the ball of radius `2`.
* `boxSet`, `flowHomeomorph`, `hasPosFiniteLebesgueReachable_of_interior_nonempty`: general
  time-reversal flow homeomorphism showing that Assumption 3 holds whenever the initial set has
  nonempty interior and the remaining standing assumptions hold.
* `vanDerPolDrift`, `vanDerPolCtrl`, `vanDerPolInit`, `vanDerPolU`, `vanDerPolT`,
  `not_hasSmoothLinearGrowth_vanDerPol`: the forced Van der Pol oscillator (`\eqref{eq:vanderpol}`).
* `threeArmDrift`, `threeArmCtrl`, `threeArmInit`, `threeArmU`, `threeArmT`,
  `hasSmoothLinearGrowth_threeArm`, `hasPosFiniteLebesgueReachable_threeArm`: the six-dimensional
  three-arm planar rigid robot (`\eqref{eq:3arm}`).
* `duffingDrift`, `duffingCtrl`, `duffingInit`, `duffingU`, `duffingT`, `duffing_equilibria`,
  `not_hasSmoothLinearGrowth_duffing`: the bistable Duffing oscillator (`\eqref{eq:duffing}`).
* `pendulumDrift`, `pendulumCtrl`, `pendulumInit`, `pendulumU`, `pendulumT`,
  `hasSmoothLinearGrowth_singleArmPendulum`, `hasPosFiniteLebesgueReachable_singleArmPendulum`:
  the forced single-arm nonlinear pendulum (`\eqref{eq:nonlinearpendulum}`).
* `joint_witness_singleArmPendulum`, `joint_witness_threeArmRobot`: simultaneous intended-domain
  witnesses instantiating `feasible_rot`, `exists_minimizer_rot`, `exists_minimizer_rotEps`,
  `exists_minimizer_rotEpsDelta`, and `exists_minimizer_particle` under Assumptions 1–3.
* `ceDrift`, `ceCtrl`, `hasSmoothLinearGrowth_ce`, `not_continuous_endpointMap_ce_zero`,
  `not_continuous_endpointMap_ce`: Appendix D counterexample demonstrating failure of topological
  continuity of the endpoint map on unbounded weak-$L^2$ control spaces.

## Source correspondence

* Particle Method (`def:mollifier`): `defaultMollifier`.
* Section IV.A (`\eqref{eq:vanderpol}`): `vanDerPolDrift`, `vanDerPolCtrl`, `vanDerPolInit`,
  `vanDerPolU`, `vanDerPolT`, `not_hasSmoothLinearGrowth_vanDerPol`.
* Section IV.B (`\eqref{eq:3arm}`): `threeArmDrift`, `threeArmCtrl`, `threeArmInit`,
  `threeArmU`, `threeArmT`, `hasSmoothLinearGrowth_threeArm`,
  `hasPosFiniteLebesgueReachable_threeArm`, `joint_witness_threeArmRobot`.
* Appendix A (`\eqref{eq:duffing}`, `\eqref{eq:nonlinearpendulum}`): `duffingDrift`, `duffingCtrl`,
  `duffingInit`, `duffingU`, `duffingT`, `duffing_equilibria`, `not_hasSmoothLinearGrowth_duffing`,
  `pendulumDrift`, `pendulumCtrl`, `pendulumInit`, `pendulumU`, `pendulumT`,
  `hasSmoothLinearGrowth_singleArmPendulum`, `hasPosFiniteLebesgueReachable_singleArmPendulum`,
  `joint_witness_singleArmPendulum`.
* Appendix D (`Proof of Continuity of the End-point Map`): `ceDrift`, `ceCtrl`,
  `hasSmoothLinearGrowth_ce`, `not_continuous_endpointMap_ce_zero`,
  `not_continuous_endpointMap_ce`.

## Formalization Notes

* Appendix D asserts topological continuity of $E : \mathbb{R}^d \times \mathcal{U} \to
  \mathbb{R}^d$ under Assumption 1 alone; `not_continuous_endpointMap_ce` gives an explicit
  counterexample under standard Lean axioms for unbounded $U = \mathbb{R}^2$.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace Papers.arxiv_2509_15571

/-! ### Explicit Symmetric Positive Mollifier Witness -/

section MollifierWitness

/-- Canonical smooth symmetric positive mollifier on $\mathbb{R}^d$, obtained by normalizing a
radial `ContDiffBump` centered at $0$ with inner radius $1$ and outer radius $2$ by its
Lebesgue integral. -/
noncomputable def defaultMollifier (d : ℕ) : SymmetricPositiveMollifier d :=
  let k0 : ContDiffBump (0 : State d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  { toFun := k0.normed volume
    contDiff_toFun := by exact k0.contDiff_normed
    nonneg := by exact k0.nonneg_normed
    even := by exact k0.normed_neg
    hasCompactSupport_toFun := by exact k0.hasCompactSupport_normed
    integral_eq_one := by exact k0.integral_normed }

theorem defaultMollifier_pos_on_closedBall (d : ℕ) {x : State d}
    (hx : x ∈ Metric.closedBall (0 : State d) 1) :
    0 < defaultMollifier d x := by
  let k0 : ContDiffBump (0 : State d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  change 0 < k0.normed volume x
  rw [ContDiffBump.normed_def, k0.one_of_mem_closedBall hx]
  exact div_pos zero_lt_one k0.integral_pos

end MollifierWitness

/-! ### General Box Sets and Flow-Homeomorphism Criterion -/

section BoxAndFlow

/-- Coordinate hypercube $[a, b]^d \subset \mathbb{R}^d$ inside `State d`. -/
def boxSet (d : ℕ) (a b : ℝ) : Set (State d) :=
  (WithLp.equiv 2 (Fin d → ℝ)) ⁻¹' (Set.pi univ fun _ ↦ Icc a b)

@[simp, grind =]
theorem mem_boxSet_iff {d : ℕ} {a b : ℝ} {x : State d} :
    x ∈ boxSet d a b ↔ ∀ i : Fin d, x i ∈ Icc a b := by
  rw [boxSet, mem_preimage, Set.mem_pi]
  exact ⟨fun h i ↦ h i (mem_univ i), fun h i _ ↦ h i⟩

theorem isCompact_boxSet (d : ℕ) (a b : ℝ) : IsCompact (boxSet d a b) :=
  (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

theorem nonempty_boxSet {d : ℕ} {a b : ℝ} (hab : a ≤ b) : (boxSet d a b).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ ↦ a), mem_boxSet_iff.mpr fun _ ↦ left_mem_Icc.mpr hab⟩

theorem convex_boxSet (d : ℕ) (a b : ℝ) : Convex ℝ (boxSet d a b) :=
  (convex_pi fun _ _ ↦ convex_Icc a b).linear_preimage
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap

theorem interior_nonempty_boxSet {d : ℕ} {a b : ℝ} (hab : a < b) :
    (interior (boxSet d a b)).Nonempty := by
  let e : State d ≃ₜ (Fin d → ℝ) := PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)
  have hsub : Set.pi univ (fun _ : Fin d ↦ Ioo a b) ⊆ Set.pi univ (fun _ ↦ Icc a b) :=
    fun _ hx i _ ↦ Ioo_subset_Icc_self (hx i (mem_univ i))
  have hopen : IsOpen (Set.pi univ (fun _ : Fin d ↦ Ioo a b)) :=
    isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo
  have hmem : (fun _ : Fin d ↦ (a + b) / 2) ∈
      interior (Set.pi univ (fun _ : Fin d ↦ Icc a b)) :=
    interior_maximal hsub hopen fun _ _ ↦ ⟨by linarith, by linarith⟩
  refine ⟨WithLp.toLp 2 (fun _ ↦ (a + b) / 2), ?_⟩
  change WithLp.toLp 2 (fun _ ↦ (a + b) / 2) ∈ interior (e ⁻¹' Set.pi univ (fun _ ↦ Icc a b))
  rw [← e.preimage_interior]
  exact hmem

theorem isCompactInitialSet_boxSet {d : ℕ} {a b : ℝ} (hab : a ≤ b) :
    IsCompactInitialSet (boxSet d a b) := by
  rw [isCompactInitialSet_def]
  exact ⟨nonempty_boxSet hab, isCompact_boxSet d a b⟩

theorem isCompactConvexCtrlSet_boxSet {m : ℕ} {a b : ℝ} (hab : a ≤ b) :
    IsCompactConvexCtrlSet (boxSet m a b) := by
  rw [isCompactConvexCtrlSet_def]
  exact ⟨nonempty_boxSet hab, isCompact_boxSet m a b, convex_boxSet m a b⟩

private lemma norm_toLp_le_sum_abs {d : ℕ} (v : Fin d → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ ∑ i : Fin d, |v i| := by
  have hdecomp : WithLp.toLp 2 v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hdecomp]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]

private lemma contDiff_state_coord {d : ℕ} {n : WithTop ℕ∞} (i : Fin d) :
    ContDiff ℝ n (fun x : State d ↦ x i) :=
  (EuclideanSpace.proj i : State d →L[ℝ] ℝ).contDiff

private lemma contDiff_toLp_fin {d k : ℕ} {n : WithTop ℕ∞} {f : State d → Fin k → ℝ}
    (hf : ∀ i : Fin k, ContDiff ℝ n (fun x ↦ f x i)) :
    ContDiff ℝ n (fun x : State d ↦ WithLp.toLp 2 (f x)) :=
  ((EuclideanSpace.equiv (Fin k) ℝ).symm : (Fin k → ℝ) →L[ℝ] State k).contDiff.comp
    (contDiff_pi.mpr hf)

private lemma hasSmoothLinearGrowth_driftOnly {d : ℕ} {g : State d → State d}
    (hg_diff : ContDiff ℝ 1 g) (hg_bdd : ∃ C > 0, ∀ x : State d, ‖g x‖ ≤ C * (1 + ‖x‖)) :
    HasSmoothLinearGrowth g (Fin.elim0 : Fin 0 → State d → State d) where
  contDiff_drift := hg_diff
  contDiff_ctrl i := i.elim0
  linear_growth := by
    obtain ⟨C, hC, hbdd⟩ := hg_bdd
    exact ⟨C, hC, hbdd, fun i ↦ i.elim0⟩

private lemma hasSmoothLinearGrowth_neg_driftOnly {d : ℕ} {g : State d → State d}
    (hg : HasSmoothLinearGrowth g (Fin.elim0 : Fin 0 → State d → State d)) :
    HasSmoothLinearGrowth (-g) (Fin.elim0 : Fin 0 → State d → State d) := by
  obtain ⟨C, hC, hC₀, _⟩ := hg.linear_growth
  exact hasSmoothLinearGrowth_driftOnly hg.contDiff_drift.neg
    ⟨C, hC, fun x ↦ by simpa only [Pi.neg_apply, norm_neg] using hC₀ x⟩

private lemma flowHomeomorph_left_inv_aux {d : ℕ} {g : State d → State d} {T : ℝ} (hT : 0 ≤ T)
    (hg : HasSmoothLinearGrowth g (Fin.elim0 : Fin 0 → State d → State d)) (x₀ : State d) :
    traj (-g) (Fin.elim0 : Fin 0 → State d → State d) T
      (traj g (Fin.elim0 : Fin 0 → State d → State d) T x₀ 0 T) 0 T = x₀ := by
  let fin0 : Fin 0 → State d → State d := Fin.elim0
  have hg_neg : HasSmoothLinearGrowth (-g) fin0 := hasSmoothLinearGrowth_neg_driftOnly hg
  let x : ℝ → State d := traj g fin0 T x₀ 0
  let y : ℝ → State d := fun t ↦ x (T - t)
  have hmaps : MapsTo (fun t ↦ T - t) (Icc 0 T) (Icc 0 T) := fun t ht ↦
    ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
  have hy_cont : ContinuousOn y (Icc 0 T) :=
    (traj_continuousOn hT hg x₀ 0).comp (continuous_const.sub continuous_id).continuousOn hmaps
  have hgx_cont : ContinuousOn (fun s ↦ g (x s)) (Icc 0 T) :=
    hg.contDiff_drift.continuous.comp_continuousOn (traj_continuousOn hT hg x₀ 0)
  have hgx_int : IntegrableOn (fun s ↦ g (x s)) (Icc 0 T) := hgx_cont.integrableOn_Icc
  have hx_eq : ∀ r ∈ Icc 0 T, x r = x₀ + ∫ s in (0 : ℝ)..r, g (x s) := fun r hr ↦ by
    have hsol := traj_eq_integral hT hg x₀ 0 r hr
    simpa only [controlAffineField_def, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      using hsol
  have hy_sol : IsControlAffineSol (-g) fin0 T (x T) (fun t ↦ (0 : L2Ctrl 0 T) t) y := by
    rw [isControlAffineSol_def]
    refine ⟨hy_cont, fun t ht ↦ ?_⟩
    have hTt : T - t ∈ Icc 0 T := hmaps ht
    have h1 : IntervalIntegrable (fun s ↦ g (x s)) volume 0 (T - t) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hTt.1).mpr
        (hgx_int.mono_set (Icc_subset_Icc_right hTt.2))
    have h2 : IntervalIntegrable (fun s ↦ g (x s)) volume (T - t) T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hTt.2).mpr
        (hgx_int.mono_set (Icc_subset_Icc_left hTt.1))
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hy_sub : y t = x T - ∫ s in (T - t)..T, g (x s) := by
      dsimp only [y]
      rw [hx_eq (T - t) hTt, hx_eq T (right_mem_Icc.mpr hT), ← hadd]
      abel
    have hcomp : (∫ τ in (0 : ℝ)..t, g (y τ)) = ∫ s in (T - t)..T, g (x s) := by
      simpa only [y, sub_zero] using
        intervalIntegral.integral_comp_sub_left (fun s ↦ g (x s)) T (a := 0) (b := t)
    have hfield : (∫ τ in (0 : ℝ)..t,
        controlAffineField (-g) fin0 (y τ) ((0 : L2Ctrl 0 T) τ)) =
        -∫ τ in (0 : ℝ)..t, g (y τ) := by
      simp_rw [controlAffineField_def, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
        Pi.neg_apply, intervalIntegral.integral_neg]
    rw [hy_sub, ← hcomp, sub_eq_add_neg, hfield]
  have heq := eqOn_traj_of_isControlAffineSol hT hg_neg (x T) 0 hy_sol (right_mem_Icc.mpr hT)
  have hyT : y T = x₀ := by
    dsimp only [y]
    rw [sub_self]
    exact traj_initial hT hg x₀ 0
  exact hyT.symm.trans heq |>.symm

/-- For an autonomous control-affine vector field `g` satisfying Assumption 1 and `T ≥ 0`, the
time-`T` forward flow `x₀ ↦ traj g ... x₀ 0 T` is a homeomorphism `State d ≃ₜ State d` whose
inverse is the time-`T` flow of `-g`. -/
noncomputable def flowHomeomorph {d : ℕ} {g : State d → State d} {T : ℝ} (hT : 0 ≤ T)
    (hg : HasSmoothLinearGrowth g (Fin.elim0 : Fin 0 → State d → State d)) :
    State d ≃ₜ State d where
  toFun x₀ := traj g (Fin.elim0 : Fin 0 → State d → State d) T x₀ 0 T
  invFun xT := traj (-g) (Fin.elim0 : Fin 0 → State d → State d) T xT 0 T
  left_inv x₀ := by exact flowHomeomorph_left_inv_aux hT hg x₀
  right_inv xT := by
    have hg_neg := hasSmoothLinearGrowth_neg_driftOnly hg
    have h := flowHomeomorph_left_inv_aux hT hg_neg xT
    simpa only [neg_neg] using h
  continuous_toFun := by
    let S : Set (WeakL2Ctrl 0 T) := {0}
    have hS_bdd : Bornology.IsBounded ((toWeakSpace ℝ (L2Ctrl 0 T)) ⁻¹' S) := by
      rw [show (toWeakSpace ℝ (L2Ctrl 0 T)) ⁻¹' S = {(0 : L2Ctrl 0 T)} by
        ext u; simp [S]]
      exact Bornology.isBounded_singleton
    have hcont := continuousOn_endpointMap_of_isBounded hT hg hS_bdd
    have hcomp : Continuous (fun x₀ : State d ↦ (x₀, (0 : WeakL2Ctrl 0 T))) :=
      continuous_id.prodMk continuous_const
    have h_to : Continuous (fun x₀ : State d ↦ endpointMap g Fin.elim0 T (x₀, 0)) :=
      hcont.comp_continuous hcomp fun x₀ ↦ ⟨mem_univ x₀, rfl⟩
    refine h_to.congr fun x₀ ↦ ?_
    simp [endpointMap_apply]
  continuous_invFun := by
    have hg_neg := hasSmoothLinearGrowth_neg_driftOnly hg
    let S : Set (WeakL2Ctrl 0 T) := {0}
    have hS_bdd : Bornology.IsBounded ((toWeakSpace ℝ (L2Ctrl 0 T)) ⁻¹' S) := by
      rw [show (toWeakSpace ℝ (L2Ctrl 0 T)) ⁻¹' S = {(0 : L2Ctrl 0 T)} by
        ext u; simp [S]]
      exact Bornology.isBounded_singleton
    have hcont := continuousOn_endpointMap_of_isBounded hT hg_neg hS_bdd
    have hcomp : Continuous (fun xT : State d ↦ (xT, (0 : WeakL2Ctrl 0 T))) :=
      continuous_id.prodMk continuous_const
    have h_to : Continuous (fun xT : State d ↦ endpointMap (-g) Fin.elim0 T (xT, 0)) :=
      hcont.comp_continuous hcomp fun xT ↦ ⟨mem_univ xT, rfl⟩
    refine h_to.congr fun xT ↦ ?_
    simp [endpointMap_apply]

theorem flowHomeomorph_apply {d : ℕ} {g : State d → State d} {T : ℝ} (hT : 0 ≤ T)
    (hg : HasSmoothLinearGrowth g (Fin.elim0 : Fin 0 → State d → State d)) (x₀ : State d) :
    flowHomeomorph hT hg x₀ = traj g Fin.elim0 T x₀ 0 T :=
  rfl

/-- **Flow-homeomorphism reachability criterion**: under Assumptions 1 and 2, if `0 ≤ T` and
`interior Ω` is nonempty, then the reachable set `reachableSet f₀ f T Ω U` contains a nonempty
open image of `interior Ω` under a constant-control flow homeomorphism, and therefore has
strictly positive finite Lebesgue measure (Assumption 3). -/
theorem hasPosFiniteLebesgueReachable_of_interior_nonempty {d m : ℕ}
    {f₀ : State d → State d} {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T)
    (hf : HasSmoothLinearGrowth f₀ f) {Ω : Set (State d)} (hΩ_comp : IsCompact Ω)
    (hΩ_int : (interior Ω).Nonempty) {U : Set (Ctrl m)} (hU_ne : U.Nonempty)
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) :
    HasPosFiniteLebesgueReachable f₀ f T Ω U := by
  obtain ⟨u₀, hu₀⟩ := hU_ne
  let g : State d → State d := fun x ↦ controlAffineField f₀ f x u₀
  have hg_diff : ContDiff ℝ 1 g := by
    have heq : g = fun x ↦ f₀ x + ∑ i : Fin m, u₀ i • f i x :=
      funext fun x ↦ controlAffineField_def f₀ f x u₀
    rw [heq]
    exact hf.contDiff_drift.add (ContDiff.sum fun i _ ↦ (hf.contDiff_ctrl i).const_smul (u₀ i))
  have hg_bdd : ∃ C > 0, ∀ x : State d, ‖g x‖ ≤ C * (1 + ‖x‖) := by
    obtain ⟨C, hC, hC₀, hCf⟩ := hf.linear_growth
    refine ⟨C * (1 + ∑ i : Fin m, |u₀ i|), by positivity, fun x ↦ ?_⟩
    have hg_eq : g x = f₀ x + ∑ i : Fin m, u₀ i • f i x := controlAffineField_def f₀ f x u₀
    rw [hg_eq]
    have hsum : ‖∑ i : Fin m, u₀ i • f i x‖ ≤
        (∑ i : Fin m, |u₀ i|) * (C * (1 + ‖x‖)) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hCf i x) (abs_nonneg _)
    calc ‖f₀ x + ∑ i : Fin m, u₀ i • f i x‖
      _ ≤ ‖f₀ x‖ + ‖∑ i : Fin m, u₀ i • f i x‖ := norm_add_le _ _
      _ ≤ C * (1 + ‖x‖) + (∑ i : Fin m, |u₀ i|) * (C * (1 + ‖x‖)) :=
          add_le_add (hC₀ x) hsum
      _ = C * (1 + ∑ i : Fin m, |u₀ i|) * (1 + ‖x‖) := by ring
  have hg : HasSmoothLinearGrowth g Fin.elim0 := hasSmoothLinearGrowth_driftOnly hg_diff hg_bdd
  let e : State d ≃ₜ State d := flowHomeomorph hT hg
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  have hmem : MemLp (fun _ : ℝ ↦ u₀) 2 (volume.restrict (Icc 0 T)) := memLp_const u₀
  let u_ctrl : L2Ctrl m T := hmem.toLp (fun _ ↦ u₀)
  let u_weak : WeakL2Ctrl m T := toWeakSpace ℝ (L2Ctrl m T) u_ctrl
  have hu_adm : u_weak ∈ admissibleControlSet m T U := by
    rw [mem_admissibleControlSet_iff, LinearEquiv.symm_apply_apply]
    filter_upwards [hmem.coeFn_toLp] with t ht
    rwa [ht]
  have he_sub : e '' interior Ω ⊆ reachableSet f₀ f T Ω U := by
    rintro _ ⟨x₀, hx₀_int, rfl⟩
    have hx₀ : x₀ ∈ Ω := interior_subset hx₀_int
    let x : ℝ → State d := traj f₀ f T x₀ u_ctrl
    have hx_sol : IsControlAffineSol g Fin.elim0 T x₀ (fun t ↦ (0 : L2Ctrl 0 T) t) x := by
      rw [isControlAffineSol_def]
      refine ⟨traj_continuousOn hT hf x₀ u_ctrl, fun t ht ↦ ?_⟩
      dsimp only [x]
      rw [traj_eq_integral hT hf x₀ u_ctrl t ht]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      have hu_ae : ∀ᵐ s : ℝ, s ∈ Icc 0 T → u_ctrl s = u₀ :=
        (ae_restrict_iff' measurableSet_Icc).mp hmem.coeFn_toLp
      filter_upwards [hu_ae] with s hs_ae hs_ioc
      rw [uIoc_of_le ht.1] at hs_ioc
      have hs_icc : s ∈ Icc 0 T := (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hs_ioc
      rw [hs_ae hs_icc]
      simp [g, controlAffineField_def]
    have hxT_eq : x T = e x₀ :=
      eqOn_traj_of_isControlAffineSol hT hg x₀ 0 hx_sol (right_mem_Icc.mpr hT)
    rw [mem_reachableSet_iff]
    refine ⟨x₀, hx₀, u_weak, hu_adm, ?_⟩
    rw [endpointMap_apply, LinearEquiv.symm_apply_apply]
    exact hxT_eq
  have hopen : IsOpen (e '' interior Ω) := e.isOpenMap _ isOpen_interior
  have hne : (e '' interior Ω).Nonempty := hΩ_int.image e
  have hpos : 0 < volume (reachableSet f₀ f T Ω U) :=
    lt_of_lt_of_le (hopen.measure_pos volume hne) (measure_mono he_sub)
  exact (hasPosFiniteLebesgueReachable_iff_volume_pos hT hf hΩ_comp hU_comp hU_conv).mpr hpos

end BoxAndFlow

/-! ### Numerical Examples (Section IV and Appendix A) -/

section VanDerPol

/-- Drift vector field of the forced Van der Pol oscillator on $\mathbb{R}^2$. -/
def vanDerPolDrift (μ : ℝ) (z : State 2) : State 2 :=
  !₂[z 1, μ * (1 - (z 0) ^ 2) * z 1 - z 0]

/-- Control vector field of the forced Van der Pol oscillator. -/
def vanDerPolCtrl : Fin 1 → State 2 → State 2 :=
  fun _ _ ↦ !₂[0, 1]

/-- Initial state set $[-1, 1]^2$ for the Van der Pol oscillator. -/
def vanDerPolInit : Set (State 2) :=
  boxSet 2 (-1) 1

/-- Control constraint set $[-0.1, 0.1]$ for the Van der Pol oscillator. -/
def vanDerPolU : Set (Ctrl 1) :=
  boxSet 1 (-0.1) 0.1

/-- Time horizon $T = 15$ for the Van der Pol oscillator. -/
def vanDerPolT : ℝ := 15

theorem contDiff_vanDerPolDrift (μ : ℝ) : ContDiff ℝ 1 (vanDerPolDrift μ) := by
  refine contDiff_toLp_fin (n := 1) fun i ↦ ?_
  fin_cases i
  · exact contDiff_state_coord 1
  · have h0 := contDiff_state_coord (d := 2) (n := 1) 0
    have h1 := contDiff_state_coord (d := 2) (n := 1) 1
    exact ((contDiff_const.mul (contDiff_const.sub (h0.pow 2))).mul h1).sub h0

theorem contDiff_vanDerPolCtrl (i : Fin 1) : ContDiff ℝ 1 (vanDerPolCtrl i) :=
  contDiff_const

theorem isCompactInitialSet_vanDerPolInit : IsCompactInitialSet vanDerPolInit :=
  isCompactInitialSet_boxSet (by norm_num)

theorem isCompactConvexCtrlSet_vanDerPolU : IsCompactConvexCtrlSet vanDerPolU :=
  isCompactConvexCtrlSet_boxSet (by norm_num)

theorem vanDerPol_zero_eq (μ : ℝ) :
    controlAffineField (vanDerPolDrift μ) vanDerPolCtrl 0 0 = 0 := by
  rw [controlAffineField_def]
  ext i
  fin_cases i <;> simp [vanDerPolDrift, vanDerPolCtrl]

/-- For any $\mu \neq 0$, the Van der Pol drift grows cubically along $y = 1$ and therefore does
not satisfy the global linear growth assumption. -/
theorem not_hasSmoothLinearGrowth_vanDerPol {μ : ℝ} (hμ : μ ≠ 0) :
    ¬ HasSmoothLinearGrowth (vanDerPolDrift μ) vanDerPolCtrl := by
  intro hf
  obtain ⟨C, hC, hC₀, _⟩ := hf.linear_growth
  have hμ_pos : 0 < |μ| := abs_pos.mpr hμ
  set r : ℝ := max 2 ((2 * C + 1 + 2 * |μ|) / |μ|)
  have hr_ge2 : 2 ≤ r := le_max_left _ _
  have hr_gt : (2 * C + 1 + |μ|) / |μ| < r := by
    have h1 : (2 * C + 1 + |μ|) / |μ| < (2 * C + 1 + 2 * |μ|) / |μ| :=
      div_lt_div_of_pos_right (by linarith) hμ_pos
    exact h1.trans_le (le_max_right _ _)
  let z : State 2 := !₂[r, 1]
  have hz_norm : ‖z‖ ≤ r + 1 := by
    have h := norm_toLp_le_sum_abs (![r, 1])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      abs_of_nonneg (by linarith : 0 ≤ r), abs_one] at h
    exact h
  have hcoord : |(vanDerPolDrift μ z) 1| ≤ C * (r + 2) := by
    have h1 : |(vanDerPolDrift μ z) 1| ≤ ‖vanDerPolDrift μ z‖ :=
      PiLp.norm_apply_le (vanDerPolDrift μ z) 1
    have h2 := hC₀ z
    have h3 : C * (1 + ‖z‖) ≤ C * (r + 2) := mul_le_mul_of_nonneg_left (by linarith) hC.le
    exact h1.trans (h2.trans h3)
  have hval : (vanDerPolDrift μ z) 1 = μ * (1 - r ^ 2) - r := by
    simp [vanDerPolDrift, z]
  have hlow : |μ| * (r ^ 2 - 1) - r ≤ |(vanDerPolDrift μ z) 1| := by
    rw [hval]
    have h1 : |μ| * (r ^ 2 - 1) = |μ * (1 - r ^ 2)| := by
      rw [abs_mul, abs_sub_comm 1 (r ^ 2), abs_of_nonneg (by nlinarith : 0 ≤ r ^ 2 - 1)]
    have h2 : |r| = r := abs_of_nonneg (by linarith : 0 ≤ r)
    calc |μ| * (r ^ 2 - 1) - r
      _ = |μ * (1 - r ^ 2)| - |r| := by rw [h1, h2]
      _ ≤ |μ * (1 - r ^ 2) - r| := abs_sub_abs_le_abs_sub (μ * (1 - r ^ 2)) r
  have hmul : 2 * C + 1 + |μ| < |μ| * r := by
    linarith [(div_lt_iff₀ hμ_pos).mp hr_gt]
  have hquad : C * (r + 2) < |μ| * (r ^ 2 - 1) - r := by
    have h1 : (2 * C + 1 + |μ|) * r ≤ |μ| * r ^ 2 := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hmul.le (by linarith)
    have h2 : 2 * C ≤ C * r := by nlinarith
    have h3 : |μ| ≤ |μ| * r := by nlinarith
    nlinarith
  linarith

end VanDerPol

section ThreeArmRobot

/-- Link length $l_1 = 1$ of the three-arm planar robot. -/
def threeArmL₁ : ℝ := 1
/-- Link length $l_2 = 0.3$ of the three-arm planar robot. -/
def threeArmL₂ : ℝ := 0.3
/-- Link length $l_3 = 0.4$ of the three-arm planar robot. -/
def threeArmL₃ : ℝ := 0.4
/-- Link mass $m_1 = 1$ of the three-arm planar robot. -/
def threeArmM₁ : ℝ := 1
/-- Link mass $m_2 = 0.3$ of the three-arm planar robot. -/
def threeArmM₂ : ℝ := 0.3
/-- Link mass $m_3 = 0.2$ of the three-arm planar robot. -/
def threeArmM₃ : ℝ := 0.2
/-- Viscous damping $D = 0.05$ of the three-arm planar robot. -/
def threeArmD : ℝ := 0.05
/-- Gravitational acceleration $g = 9.81$ of the three-arm planar robot. -/
def threeArmG : ℝ := 9.81

/-- Diagonal inertia entry $J_3$ of the third link. -/
noncomputable def threeArmJ₃ : ℝ :=
  threeArmM₃ * threeArmL₃ ^ 2 / 12 + threeArmM₃ * (threeArmL₃ / 2) ^ 2

/-- Diagonal inertia entry $J_2$ of the second link. -/
noncomputable def threeArmJ₂ : ℝ :=
  threeArmM₂ * threeArmL₂ ^ 2 / 12 + threeArmM₂ * (threeArmL₂ / 2) ^ 2 +
    threeArmM₃ * threeArmL₂ ^ 2 + threeArmJ₃

/-- Diagonal inertia entry $J_1$ of the first link. -/
noncomputable def threeArmJ₁ : ℝ :=
  threeArmM₁ * threeArmL₁ ^ 2 / 12 + threeArmM₁ * (threeArmL₁ / 2) ^ 2 +
    threeArmM₂ * threeArmL₁ ^ 2 + threeArmM₃ * threeArmL₁ ^ 2 + threeArmJ₂

theorem threeArmJ₃_pos : 0 < threeArmJ₃ := by
  dsimp only [threeArmJ₃, threeArmM₃, threeArmL₃]
  norm_num

theorem threeArmJ₂_pos : 0 < threeArmJ₂ := by
  dsimp only [threeArmJ₂, threeArmJ₃, threeArmM₂, threeArmM₃, threeArmL₂, threeArmL₃]
  norm_num

theorem threeArmJ₁_pos : 0 < threeArmJ₁ := by
  dsimp only [threeArmJ₁, threeArmJ₂, threeArmJ₃, threeArmM₁, threeArmM₂, threeArmM₃,
    threeArmL₁, threeArmL₂, threeArmL₃]
  norm_num

/-- Gravity torque component $G_3(q)$ on joint 3. -/
noncomputable def threeArmGravity₃ (z : State 6) : ℝ :=
  threeArmM₃ * (threeArmL₃ / 2) * Real.cos (z 0 + z 1 + z 2)

/-- Gravity torque component $G_2(q)$ on joint 2. -/
noncomputable def threeArmGravity₂ (z : State 6) : ℝ :=
  threeArmM₂ * (threeArmL₂ / 2) * Real.cos (z 0 + z 1) +
    threeArmM₃ * threeArmL₂ * Real.cos (z 0 + z 1) + threeArmGravity₃ z

/-- Gravity torque component $G_1(q)$ on joint 1. -/
noncomputable def threeArmGravity₁ (z : State 6) : ℝ :=
  threeArmM₁ * (threeArmL₁ / 2) * Real.cos (z 0) +
    threeArmM₂ * threeArmL₁ * Real.cos (z 0) +
    threeArmM₃ * threeArmL₁ * Real.cos (z 0) + threeArmGravity₂ z

/-- Drift vector field of the six-dimensional three-arm planar robot with state
$(q_1, q_2, q_3, \omega_1, \omega_2, \omega_3)$. -/
noncomputable def threeArmDrift (z : State 6) : State 6 :=
  !₂[z 3, z 4, z 5,
    (-threeArmD * z 3 - threeArmG * threeArmGravity₁ z) / threeArmJ₁,
    (-threeArmD * z 4 - threeArmG * threeArmGravity₂ z) / threeArmJ₂,
    (-threeArmD * z 5 - threeArmG * threeArmGravity₃ z) / threeArmJ₃]

/-- Control vector fields of the three-arm planar robot, corresponding to $M^{-1} u(t)$. -/
noncomputable def threeArmCtrl : Fin 3 → State 6 → State 6 :=
  ![fun _ ↦ !₂[0, 0, 0, threeArmJ₁⁻¹, 0, 0],
    fun _ ↦ !₂[0, 0, 0, 0, threeArmJ₂⁻¹, 0],
    fun _ ↦ !₂[0, 0, 0, 0, 0, threeArmJ₃⁻¹]]

/-- Initial set $[-0.1, 0.1]^6$ for the three-arm planar robot. -/
def threeArmInit : Set (State 6) :=
  boxSet 6 (-0.1) 0.1

/-- Control constraint set $[-0.2, 0.2]^3$ for the three-arm planar robot. -/
def threeArmU : Set (Ctrl 3) :=
  boxSet 3 (-0.2) 0.2

/-- Time horizon $T = 20$ for the three-arm planar robot. -/
def threeArmT : ℝ := 20

private lemma contDiff_threeArmGravity₃ : ContDiff ℝ 1 threeArmGravity₃ := by
  have h0 := contDiff_state_coord (d := 6) (n := 1) 0
  have h1 := contDiff_state_coord (d := 6) (n := 1) 1
  have h2 := contDiff_state_coord (d := 6) (n := 1) 2
  exact contDiff_const.mul ((h0.add h1).add h2).cos

private lemma contDiff_threeArmGravity₂ : ContDiff ℝ 1 threeArmGravity₂ := by
  have h0 := contDiff_state_coord (d := 6) (n := 1) 0
  have h1 := contDiff_state_coord (d := 6) (n := 1) 1
  have hc := (h0.add h1).cos
  exact ((contDiff_const.mul hc).add (contDiff_const.mul hc)).add contDiff_threeArmGravity₃

private lemma contDiff_threeArmGravity₁ : ContDiff ℝ 1 threeArmGravity₁ := by
  have h0 := contDiff_state_coord (d := 6) (n := 1) 0
  have hc := h0.cos
  exact (((contDiff_const.mul hc).add (contDiff_const.mul hc)).add
    (contDiff_const.mul hc)).add contDiff_threeArmGravity₂

private lemma abs_threeArmGravity₃_le (z : State 6) : |threeArmGravity₃ z| ≤ 1 := by
  dsimp only [threeArmGravity₃, threeArmM₃, threeArmL₃]
  rw [abs_mul, abs_of_nonneg (by norm_num)]
  calc 0.2 * (0.4 / 2) * |Real.cos (z 0 + z 1 + z 2)|
    _ ≤ 0.2 * (0.4 / 2) * 1 := by gcongr; exact Real.abs_cos_le_one _
    _ ≤ 1 := by norm_num

private lemma abs_threeArmGravity₂_le (z : State 6) : |threeArmGravity₂ z| ≤ 2 := by
  dsimp only [threeArmGravity₂, threeArmM₂, threeArmM₃, threeArmL₂]
  have h1 : |0.3 * (0.3 / 2) * Real.cos (z 0 + z 1)| ≤ 0.5 := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    calc 0.3 * (0.3 / 2) * |Real.cos (z 0 + z 1)|
      _ ≤ 0.3 * (0.3 / 2) * 1 := by gcongr; exact Real.abs_cos_le_one _
      _ ≤ 0.5 := by norm_num
  have h2 : |0.2 * 0.3 * Real.cos (z 0 + z 1)| ≤ 0.5 := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    calc 0.2 * 0.3 * |Real.cos (z 0 + z 1)|
      _ ≤ 0.2 * 0.3 * 1 := by gcongr; exact Real.abs_cos_le_one _
      _ ≤ 0.5 := by norm_num
  have h3 := abs_threeArmGravity₃_le z
  have h12 := abs_add_le (0.3 * (0.3 / 2) * Real.cos (z 0 + z 1))
    (0.2 * 0.3 * Real.cos (z 0 + z 1))
  have h123 := abs_add_le (0.3 * (0.3 / 2) * Real.cos (z 0 + z 1) +
    0.2 * 0.3 * Real.cos (z 0 + z 1)) (threeArmGravity₃ z)
  linarith

private lemma abs_threeArmGravity₁_le (z : State 6) : |threeArmGravity₁ z| ≤ 4 := by
  dsimp only [threeArmGravity₁, threeArmM₁, threeArmM₂, threeArmM₃, threeArmL₁]
  have h1 : |1 * (1 / 2) * Real.cos (z 0)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    calc 1 * (1 / 2) * |Real.cos (z 0)|
      _ ≤ 1 * (1 / 2) * 1 := by gcongr; exact Real.abs_cos_le_one _
      _ ≤ 1 := by norm_num
  have h2 : |0.3 * 1 * Real.cos (z 0)| ≤ 0.5 := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    calc 0.3 * 1 * |Real.cos (z 0)|
      _ ≤ 0.3 * 1 * 1 := by gcongr; exact Real.abs_cos_le_one _
      _ ≤ 0.5 := by norm_num
  have h3 : |0.2 * 1 * Real.cos (z 0)| ≤ 0.5 := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    calc 0.2 * 1 * |Real.cos (z 0)|
      _ ≤ 0.2 * 1 * 1 := by gcongr; exact Real.abs_cos_le_one _
      _ ≤ 0.5 := by norm_num
  have h4 := abs_threeArmGravity₂_le z
  have ha := abs_add_le (1 * (1 / 2) * Real.cos (z 0)) (0.3 * 1 * Real.cos (z 0))
  have hb := abs_add_le (1 * (1 / 2) * Real.cos (z 0) + 0.3 * 1 * Real.cos (z 0))
    (0.2 * 1 * Real.cos (z 0))
  have hc := abs_add_le (1 * (1 / 2) * Real.cos (z 0) + 0.3 * 1 * Real.cos (z 0) +
    0.2 * 1 * Real.cos (z 0)) (threeArmGravity₂ z)
  linarith

/-- The three-arm planar robot satisfies Assumption 1 (`HasSmoothLinearGrowth`). -/
theorem hasSmoothLinearGrowth_threeArm :
    HasSmoothLinearGrowth threeArmDrift threeArmCtrl where
  contDiff_drift := by
    refine contDiff_toLp_fin (n := 1) fun i ↦ ?_
    fin_cases i
    · exact contDiff_state_coord 3
    · exact contDiff_state_coord 4
    · exact contDiff_state_coord 5
    · exact ((contDiff_const.mul (contDiff_state_coord 3)).sub
        (contDiff_const.mul contDiff_threeArmGravity₁)).div_const _
    · exact ((contDiff_const.mul (contDiff_state_coord 4)).sub
        (contDiff_const.mul contDiff_threeArmGravity₂)).div_const _
    · exact ((contDiff_const.mul (contDiff_state_coord 5)).sub
        (contDiff_const.mul contDiff_threeArmGravity₃)).div_const _
  contDiff_ctrl i := by
    fin_cases i <;> exact contDiff_const
  linear_growth := by
    have hJ₃_le_J₂ : threeArmJ₃ ≤ threeArmJ₂ := by
      dsimp only [threeArmJ₂, threeArmJ₃, threeArmM₂, threeArmM₃, threeArmL₂, threeArmL₃]
      norm_num
    have hJ₃_le_J₁ : threeArmJ₃ ≤ threeArmJ₁ := by
      dsimp only [threeArmJ₁, threeArmJ₂, threeArmJ₃, threeArmM₁, threeArmM₂, threeArmM₃,
        threeArmL₁, threeArmL₂, threeArmL₃]
      norm_num
    let K : ℝ := (threeArmD + threeArmG * 4) / threeArmJ₃
    have hD_nn : 0 ≤ threeArmD := by dsimp only [threeArmD]; norm_num
    have hg_nn : 0 ≤ threeArmG := by dsimp only [threeArmG]; norm_num
    have hK_nn : 0 ≤ K := div_nonneg (by positivity) threeArmJ₃_pos.le
    let C : ℝ := 3 + 3 * K + threeArmJ₃⁻¹
    have hC_pos : 0 < C := by
      have hJ3inv := inv_pos.mpr threeArmJ₃_pos
      positivity
    have hterm : ∀ (z : State 6) (k : Fin 6) (G J : ℝ), 0 < J → threeArmJ₃ ≤ J → |G| ≤ 4 →
        |(-threeArmD * z k - threeArmG * G) / J| ≤ K * (1 + ‖z‖) := by
      intro z k G J hJ hJle hG
      rw [abs_div, abs_of_pos hJ]
      have hnum : |-threeArmD * z k - threeArmG * G| ≤ threeArmD * ‖z‖ + threeArmG * 4 := by
        refine (abs_sub (-threeArmD * z k) (threeArmG * G)).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_neg, abs_of_nonneg hD_nn]
          exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le z k) hD_nn
        · rw [abs_mul, abs_of_nonneg hg_nn]
          exact mul_le_mul_of_nonneg_left hG hg_nn
      calc |-threeArmD * z k - threeArmG * G| / J
        _ ≤ (threeArmD * ‖z‖ + threeArmG * 4) / J :=
            div_le_div_of_nonneg_right hnum hJ.le
        _ ≤ (threeArmD * ‖z‖ + threeArmG * 4) / threeArmJ₃ :=
            div_le_div_of_nonneg_left (by positivity) threeArmJ₃_pos hJle
        _ ≤ ((threeArmD + threeArmG * 4) * (1 + ‖z‖)) / threeArmJ₃ :=
            div_le_div_of_nonneg_right (by nlinarith [norm_nonneg z]) threeArmJ₃_pos.le
        _ = K * (1 + ‖z‖) := by dsimp only [K]; ring
    refine ⟨C, hC_pos, fun z ↦ ?_, fun i z ↦ ?_⟩
    · refine (norm_toLp_le_sum_abs _).trans ?_
      rw [Fin.sum_univ_six]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hz3 : |z 3| ≤ ‖z‖ := PiLp.norm_apply_le z 3
      have hz4 : |z 4| ≤ ‖z‖ := PiLp.norm_apply_le z 4
      have hz5 : |z 5| ≤ ‖z‖ := PiLp.norm_apply_le z 5
      have ht1 := hterm z 3 (threeArmGravity₁ z) threeArmJ₁ threeArmJ₁_pos hJ₃_le_J₁
        (abs_threeArmGravity₁_le z)
      have ht2 := hterm z 4 (threeArmGravity₂ z) threeArmJ₂ threeArmJ₂_pos hJ₃_le_J₂
        ((abs_threeArmGravity₂_le z).trans (by norm_num))
      have ht3 := hterm z 5 (threeArmGravity₃ z) threeArmJ₃ threeArmJ₃_pos le_rfl
        ((abs_threeArmGravity₃_le z).trans (by norm_num))
      dsimp only [C]
      nlinarith [inv_pos.mpr threeArmJ₃_pos, norm_nonneg z]
    · fin_cases i
      · refine (norm_toLp_le_sum_abs _).trans ?_
        rw [Fin.sum_univ_six]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_zero, zero_add,
          add_zero, abs_of_pos (inv_pos.mpr threeArmJ₁_pos)]
        have hinv : threeArmJ₁⁻¹ ≤ threeArmJ₃⁻¹ :=
          inv_anti₀ threeArmJ₃_pos hJ₃_le_J₁
        dsimp only [C]
        nlinarith [norm_nonneg z]
      · refine (norm_toLp_le_sum_abs _).trans ?_
        rw [Fin.sum_univ_six]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_zero, zero_add,
          add_zero, abs_of_pos (inv_pos.mpr threeArmJ₂_pos)]
        have hinv : threeArmJ₂⁻¹ ≤ threeArmJ₃⁻¹ :=
          inv_anti₀ threeArmJ₃_pos hJ₃_le_J₂
        dsimp only [C]
        nlinarith [norm_nonneg z]
      · refine (norm_toLp_le_sum_abs _).trans ?_
        rw [Fin.sum_univ_six]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_zero, zero_add,
          add_zero, abs_of_pos (inv_pos.mpr threeArmJ₃_pos)]
        dsimp only [C]
        nlinarith [norm_nonneg z]

theorem isCompactInitialSet_threeArmInit : IsCompactInitialSet threeArmInit :=
  isCompactInitialSet_boxSet (by norm_num)

theorem isCompactConvexCtrlSet_threeArmU : IsCompactConvexCtrlSet threeArmU :=
  isCompactConvexCtrlSet_boxSet (by norm_num)

/-- The three-arm planar robot satisfies Assumption 3 (`HasPosFiniteLebesgueReachable`) at
$T = 20$. -/
theorem hasPosFiniteLebesgueReachable_threeArm :
    HasPosFiniteLebesgueReachable threeArmDrift threeArmCtrl threeArmT threeArmInit threeArmU :=
  hasPosFiniteLebesgueReachable_of_interior_nonempty (by dsimp only [threeArmT]; norm_num)
    hasSmoothLinearGrowth_threeArm (isCompact_boxSet 6 (-0.1) 0.1)
    (interior_nonempty_boxSet (by norm_num)) (nonempty_boxSet (by norm_num))
    (isCompact_boxSet 3 (-0.2) 0.2) (convex_boxSet 3 (-0.2) 0.2)

end ThreeArmRobot

section Duffing

/-- Drift vector field of the bistable Duffing oscillator on $\mathbb{R}^2$. -/
def duffingDrift (δ α β : ℝ) (z : State 2) : State 2 :=
  !₂[z 1, -δ * z 1 + α * z 0 - β * (z 0) ^ 3]

/-- Control vector field of the Duffing oscillator. -/
def duffingCtrl : Fin 1 → State 2 → State 2 :=
  fun _ _ ↦ !₂[0, 1]

/-- Initial singleton $\{0\} \subset \mathbb{R}^2$ for the Duffing oscillator. -/
def duffingInit : Set (State 2) := {0}

/-- Control constraint set $[-1, 1]$ for the Duffing oscillator. -/
def duffingU : Set (Ctrl 1) :=
  boxSet 1 (-1) 1

/-- Time horizon $T = 5$ for the Duffing oscillator. -/
def duffingT : ℝ := 5

theorem contDiff_duffingDrift (δ α β : ℝ) : ContDiff ℝ 1 (duffingDrift δ α β) := by
  refine contDiff_toLp_fin (n := 1) fun i ↦ ?_
  fin_cases i
  · exact contDiff_state_coord 1
  · have h0 := contDiff_state_coord (d := 2) (n := 1) 0
    have h1 := contDiff_state_coord (d := 2) (n := 1) 1
    exact (((contDiff_const.mul h1).add (contDiff_const.mul h0)).sub
      (contDiff_const.mul (h0.pow 3)))

theorem contDiff_duffingCtrl (i : Fin 1) : ContDiff ℝ 1 (duffingCtrl i) :=
  contDiff_const

theorem isCompactInitialSet_duffingInit : IsCompactInitialSet duffingInit := by
  rw [isCompactInitialSet_def]
  exact ⟨singleton_nonempty 0, isCompact_singleton⟩

theorem isCompactConvexCtrlSet_duffingU : IsCompactConvexCtrlSet duffingU :=
  isCompactConvexCtrlSet_boxSet (by norm_num)

/-- Zero-control equilibria at $(0, 0)$ and $(\pm 1, 0)$ for the bistable Duffing oscillator
($\alpha = \beta = 1$). -/
theorem duffing_equilibria (δ : ℝ) :
    controlAffineField (duffingDrift δ 1 1) duffingCtrl 0 0 = 0 ∧
      controlAffineField (duffingDrift δ 1 1) duffingCtrl !₂[1, 0] 0 = 0 ∧
      controlAffineField (duffingDrift δ 1 1) duffingCtrl !₂[-1, 0] 0 = 0 := by
  simp only [controlAffineField_def, PiLp.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    ext i
    fin_cases i <;> simp [duffingDrift]
  ring

/-- For any $\beta \neq 0$, the Duffing drift fails global linear growth due to $-\beta x^3$. -/
theorem not_hasSmoothLinearGrowth_duffing (δ α : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    ¬ HasSmoothLinearGrowth (duffingDrift δ α β) duffingCtrl := by
  intro hf
  obtain ⟨C, hC, hC₀, _⟩ := hf.linear_growth
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  set r : ℝ := max 1 ((|α| + 2 * C + 1) / |β|)
  have hr_ge1 : 1 ≤ r := le_max_left _ _
  have hr_gt : (|α| + 2 * C) / |β| < r := by
    have h1 : (|α| + 2 * C) / |β| < (|α| + 2 * C + 1) / |β| :=
      div_lt_div_of_pos_right (by linarith) hβ_pos
    exact h1.trans_le (le_max_right _ _)
  let z : State 2 := !₂[r, 0]
  have hz_norm : ‖z‖ ≤ r := by
    have h := norm_toLp_le_sum_abs (![r, 0])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      abs_of_nonneg (by linarith : 0 ≤ r), abs_zero, add_zero] at h
    exact h
  have hcoord : |(duffingDrift δ α β z) 1| ≤ C * (1 + r) := by
    have h1 : |(duffingDrift δ α β z) 1| ≤ ‖duffingDrift δ α β z‖ :=
      PiLp.norm_apply_le (duffingDrift δ α β z) 1
    have h2 := hC₀ z
    have h3 : C * (1 + ‖z‖) ≤ C * (1 + r) := mul_le_mul_of_nonneg_left (by linarith) hC.le
    exact h1.trans (h2.trans h3)
  have hval : (duffingDrift δ α β z) 1 = α * r - β * r ^ 3 := by
    simp [duffingDrift, z]
  have hlow : |β| * r ^ 3 - |α| * r ≤ |(duffingDrift δ α β z) 1| := by
    rw [hval, abs_sub_comm]
    have h1 : |β| * r ^ 3 = |β * r ^ 3| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ r) 3)]
    have h2 : |α| * r = |α * r| := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ r)]
    rw [h1, h2]
    exact abs_sub_abs_le_abs_sub (β * r ^ 3) (α * r)
  have hmul : |α| + 2 * C < |β| * r := by
    linarith [(div_lt_iff₀ hβ_pos).mp hr_gt]
  have hcub : C * (1 + r) < |β| * r ^ 3 - |α| * r := by
    have hr2 : r ≤ r ^ 2 := by nlinarith
    have h1 : (|α| + 2 * C) * r ^ 2 < |β| * r ^ 3 := by
      rw [show |β| * r ^ 3 = (|β| * r) * r ^ 2 by ring]
      exact mul_lt_mul_of_pos_right hmul (by positivity)
    have hnn : 0 ≤ |α| + 2 * C := by positivity
    have h2 : (|α| + 2 * C) * r ≤ (|α| + 2 * C) * r ^ 2 :=
      mul_le_mul_of_nonneg_left hr2 hnn
    have h3 : C ≤ C * r := by nlinarith
    linarith [show (|α| + 2 * C) * r = |α| * r + 2 * C * r by ring,
      show C * (1 + r) = C + C * r by ring]
  linarith

end Duffing

section SingleArmPendulum

/-- Drift vector field of the forced damped nonlinear pendulum on $\mathbb{R}^2$. -/
noncomputable def pendulumDrift (g l β : ℝ) (z : State 2) : State 2 :=
  !₂[z 1, -(g / l) * Real.sin (z 0) - β * z 1]

/-- Control vector field of the single-arm nonlinear pendulum. -/
def pendulumCtrl : Fin 1 → State 2 → State 2 :=
  fun _ _ ↦ !₂[0, 1]

/-- Initial state set $[-1, 1]^2$ for the single-arm nonlinear pendulum. -/
def pendulumInit : Set (State 2) :=
  boxSet 2 (-1) 1

/-- Control constraint set $[-1, 1]$ for the single-arm nonlinear pendulum. -/
def pendulumU : Set (Ctrl 1) :=
  boxSet 1 (-1) 1

/-- Time horizon $T = 15$ for the single-arm nonlinear pendulum. -/
def pendulumT : ℝ := 15

/-- The nonlinear pendulum satisfies Assumption 1 (`HasSmoothLinearGrowth`) for all parameters
`g, l, β : ℝ` (in particular `g = 9.81`, `l = 1`, `β = 0.1`). -/
theorem hasSmoothLinearGrowth_pendulum (g l β : ℝ) :
    HasSmoothLinearGrowth (pendulumDrift g l β) pendulumCtrl where
  contDiff_drift := by
    refine contDiff_toLp_fin (n := 1) fun i ↦ ?_
    fin_cases i
    · exact contDiff_state_coord 1
    · have h0 := contDiff_state_coord (d := 2) (n := 1) 0
      have h1 := contDiff_state_coord (d := 2) (n := 1) 1
      exact (contDiff_const.mul h0.sin).sub (contDiff_const.mul h1)
  contDiff_ctrl _ := contDiff_const
  linear_growth := by
    let C : ℝ := 1 + |g / l| + |β|
    have hC_pos : 0 < C := by positivity
    refine ⟨C, hC_pos, fun z ↦ ?_, fun _ z ↦ ?_⟩
    · refine (norm_toLp_le_sum_abs _).trans ?_
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hz0 : |z 1| ≤ ‖z‖ := PiLp.norm_apply_le z 1
      have hsin : |-(g / l) * Real.sin (z 0) - β * z 1| ≤ |g / l| + |β| * ‖z‖ := by
        refine (abs_sub (-(g / l) * Real.sin (z 0)) (β * z 1)).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_neg]
          calc |g / l| * |Real.sin (z 0)|
            _ ≤ |g / l| * 1 := by gcongr; exact Real.abs_sin_le_one _
            _ = |g / l| := mul_one _
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_left hz0 (abs_nonneg _)
      dsimp only [C]
      nlinarith [abs_nonneg (g / l), abs_nonneg β, norm_nonneg z]
    · refine (norm_toLp_le_sum_abs _).trans ?_
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_zero, abs_one, zero_add]
      dsimp only [C]
      nlinarith [abs_nonneg (g / l), abs_nonneg β, norm_nonneg z]

theorem hasSmoothLinearGrowth_singleArmPendulum :
    HasSmoothLinearGrowth (pendulumDrift 9.81 1 0.1) pendulumCtrl :=
  hasSmoothLinearGrowth_pendulum 9.81 1 0.1

theorem isCompactInitialSet_pendulumInit : IsCompactInitialSet pendulumInit :=
  isCompactInitialSet_boxSet (by norm_num)

theorem isCompactConvexCtrlSet_pendulumU : IsCompactConvexCtrlSet pendulumU :=
  isCompactConvexCtrlSet_boxSet (by norm_num)

/-- The nonlinear pendulum satisfies Assumption 3 (`HasPosFiniteLebesgueReachable`) at $T = 15$
for any parameter triple `(g, l, β)`. -/
theorem hasPosFiniteLebesgueReachable_pendulum (g l β : ℝ) :
    HasPosFiniteLebesgueReachable (pendulumDrift g l β) pendulumCtrl pendulumT
      pendulumInit pendulumU :=
  hasPosFiniteLebesgueReachable_of_interior_nonempty (by dsimp only [pendulumT]; norm_num)
    (hasSmoothLinearGrowth_pendulum g l β) (isCompact_boxSet 2 (-1) 1)
    (interior_nonempty_boxSet (by norm_num)) (nonempty_boxSet (by norm_num))
    (isCompact_boxSet 1 (-1) 1) (convex_boxSet 1 (-1) 1)

theorem hasPosFiniteLebesgueReachable_singleArmPendulum :
    HasPosFiniteLebesgueReachable (pendulumDrift 9.81 1 0.1) pendulumCtrl pendulumT
      pendulumInit pendulumU :=
  hasPosFiniteLebesgueReachable_pendulum 9.81 1 0.1

end SingleArmPendulum

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

section JointWitnesses

/-- Joint intended-domain witness on the single-arm nonlinear pendulum (`d = 2`, `m = 1`,
`T = 15`, `g = 9.81`, `l = 1`, `β = 0.1`): all Assumptions 1–3 hold simultaneously, problem
`ROT` is feasible, and `ROT`, `ROT_ε`, `ROT_{ε,δ}`, and `ROT_{ε,δ,N}` all attain global
minimizers (using `defaultMollifier 2`). -/
theorem joint_witness_singleArmPendulum {N : ℕ} [NeZero N] {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    let f₀ := pendulumDrift 9.81 1 0.1
    let f := pendulumCtrl
    let T := pendulumT
    let Ω := pendulumInit
    let U := pendulumU
    let hT : 0 ≤ T := by dsimp only [T, pendulumT]; norm_num
    let hf := hasSmoothLinearGrowth_singleArmPendulum
    let hU := isCompactConvexCtrlSet_pendulumU
    let hR := hasPosFiniteLebesgueReachable_singleArmPendulum
    (∃ P : ProbabilityMeasure (ControlDomain 2 1 T Ω U),
      pushforwardEndpoint f₀ f T hT hf hU.2.1 hU.2.2 P =
        uniformReachableMeasure f₀ f T Ω U hR.1 hR.2) ∧
    (∃ P : ProbabilityMeasure (ControlDomain 2 1 T Ω U),
      IsMinOn (rotEnergy f₀ f T hT hf hU.2.1 hU.2.2 hR.1 hR.2) univ P ∧
        rotEnergy f₀ f T hT hf hU.2.1 hU.2.2 hR.1 hR.2 P < ⊤) ∧
    (∃ P : ProbabilityMeasure (ControlDomain 2 1 T Ω U),
      IsMinOn (rotEpsEnergy f₀ f T hT hf hU.2.1 hU.2.2 ε) univ P ∧
        rotEpsEnergy f₀ f T hT hf hU.2.1 hU.2.2 ε P < ⊤) ∧
    (∃ P : ProbabilityMeasure (ControlDomain 2 1 T Ω U),
      IsMinOn (rotEpsDeltaEnergy f₀ f T hT hf hU.2.1 hU.2.2 (defaultMollifier 2) ε δ) univ P) ∧
    (∃ pts : Fin N → ControlDomain 2 1 T Ω U,
      IsMinOn (particleEnergy f₀ f T (defaultMollifier 2) ε δ) univ pts) := by
  intro f₀ f T Ω U hT hf hU hR
  have hΩ := isCompactInitialSet_pendulumInit
  exact ⟨feasible_rot hT hf hΩ.1 hΩ.2 hU.1 hU.2.1 hU.2.2 hR.1 hR.2,
    exists_minimizer_rot hT hf hΩ.1 hΩ.2 hU.1 hU.2.1 hU.2.2 hR.1 hR.2,
    exists_minimizer_rotEps hT hf hΩ.1 hΩ.2 hU.1 hU.2.1 hU.2.2 hR.1 hR.2 hε,
    exists_minimizer_rotEpsDelta hT hf hΩ.1 hΩ.2 hU.1 hU.2.1 hU.2.2 (defaultMollifier 2) hε hδ,
    exists_minimizer_particle hT hf hΩ.1 hΩ.2 hU.1 hU.2.1 hU.2.2 (defaultMollifier 2) hε hδ⟩

/-- Joint intended-domain witness on the three-arm planar rigid robot (`d = 6`, `m = 3`,
`T = 20`): all Assumptions 1–3 hold simultaneously, problem `ROT` is feasible, and `ROT`, `ROT_ε`,
`ROT_{ε,δ}`, and `ROT_{ε,δ,N}` all attain global minimizers (using `defaultMollifier 6`). -/
theorem joint_witness_threeArmRobot {N : ℕ} [NeZero N] {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    let f₀ := threeArmDrift
    let f := threeArmCtrl
    let T := threeArmT
    let Ω := threeArmInit
    let U := threeArmU
    let hT : 0 ≤ T := by dsimp only [T, threeArmT]; norm_num
    let hf := hasSmoothLinearGrowth_threeArm
    let hU := isCompactConvexCtrlSet_threeArmU
    let hR := hasPosFiniteLebesgueReachable_threeArm
    (∃ P : ProbabilityMeasure (ControlDomain 6 3 T Ω U),
      pushforwardEndpoint f₀ f T hT hf hU.2.1 hU.2.2 P =
        uniformReachableMeasure f₀ f T Ω U hR.1 hR.2) ∧
    (∃ P : ProbabilityMeasure (ControlDomain 6 3 T Ω U),
      IsMinOn (rotEnergy f₀ f T hT hf hU.2.1 hU.2.2 hR.1 hR.2) univ P ∧
        rotEnergy f₀ f T hT hf hU.2.1 hU.2.2 hR.1 hR.2 P < ⊤) ∧
    (∃ P : ProbabilityMeasure (ControlDomain 6 3 T Ω U),
      IsMinOn (rotEpsEnergy f₀ f T hT hf hU.2.1 hU.2.2 ε) univ P ∧
        rotEpsEnergy f₀ f T hT hf hU.2.1 hU.2.2 ε P < ⊤) ∧
    (∃ P : ProbabilityMeasure (ControlDomain 6 3 T Ω U),
      IsMinOn (rotEpsDeltaEnergy f₀ f T hT hf hU.2.1 hU.2.2 (defaultMollifier 6) ε δ) univ P) ∧
    (∃ pts : Fin N → ControlDomain 6 3 T Ω U,
      IsMinOn (particleEnergy f₀ f T (defaultMollifier 6) ε δ) univ pts) := by
  intro f₀ f T Ω U hT hf hU hR
  have hΩ := isCompactInitialSet_threeArmInit
  exact ⟨feasible_rot hT hf hΩ.1 hΩ.2 hU.1 hU.2.1 hU.2.2 hR.1 hR.2,
    exists_minimizer_rot hT hf hΩ.1 hΩ.2 hU.1 hU.2.1 hU.2.2 hR.1 hR.2,
    exists_minimizer_rotEps hT hf hΩ.1 hΩ.2 hU.1 hU.2.1 hU.2.2 hR.1 hR.2 hε,
    exists_minimizer_rotEpsDelta hT hf hΩ.1 hΩ.2 hU.1 hU.2.1 hU.2.2 (defaultMollifier 6) hε hδ,
    exists_minimizer_particle hT hf hΩ.1 hΩ.2 hU.1 hU.2.1 hU.2.2 (defaultMollifier 6) hε hδ⟩

end JointWitnesses

/-! ### Appendix D Counterexample on Unbounded Control Space -/

section AppendixDCounterexample

/-- Drift field $f_0(x_1, x_2) = (0, \sqrt{1 + x_1^2} - 1)$ for the Appendix D unbounded-control
counterexample. -/
noncomputable def ceDrift (x : State 2) : State 2 :=
  !₂[0, Real.sqrt (1 + (x 0) ^ 2) - 1]

/-- Control vector fields $f_1(x) = (1, 0)$, $f_2(x) = (0, 0)$ for the Appendix D
unbounded-control counterexample. -/
def ceCtrl : Fin 2 → State 2 → State 2 :=
  ![fun _ ↦ !₂[1, 0], fun _ ↦ 0]

/-- The Appendix D counterexample dynamics satisfy Assumption 1 (`HasSmoothLinearGrowth`). -/
theorem hasSmoothLinearGrowth_ce : HasSmoothLinearGrowth ceDrift ceCtrl where
  contDiff_drift := by
    refine contDiff_toLp_fin (n := 1) fun i ↦ ?_
    fin_cases i
    · exact contDiff_const
    · have h0 := contDiff_state_coord (d := 2) (n := 1) 0
      have hpos : ∀ x : State 2, 1 + (x 0) ^ 2 ≠ 0 := fun x ↦ by positivity
      exact ((contDiff_const.add (h0.pow 2)).sqrt hpos).sub contDiff_const
  contDiff_ctrl i := by
    fin_cases i <;> exact contDiff_const
  linear_growth := by
    refine ⟨1, one_pos, fun x ↦ ?_, fun i x ↦ ?_⟩
    · have hsqrt_ge : 1 ≤ Real.sqrt (1 + (x 0) ^ 2) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + (x 0) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (x 0)])
      have hsqrt_le : Real.sqrt (1 + (x 0) ^ 2) ≤ 1 + |x 0| := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        nlinarith [abs_nonneg (x 0), sq_abs (x 0)]
      have hnorm : ‖ceDrift x‖ ≤ |x 0| := by
        refine (norm_toLp_le_sum_abs _).trans ?_
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_zero, zero_add]
        rw [abs_of_nonneg (sub_nonneg.mpr hsqrt_ge)]
        linarith
      exact hnorm.trans ((PiLp.norm_apply_le x 0).trans (by linarith))
    · fin_cases i
      · refine (norm_toLp_le_sum_abs _).trans ?_
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_one, abs_zero, add_zero]
        linarith [norm_nonneg x]
      · change ‖ceCtrl 1 x‖ ≤ 1 * (1 + ‖x‖)
        rw [show ceCtrl 1 x = 0 from rfl, norm_zero]
        exact mul_nonneg zero_le_one (by positivity)

private lemma ce_coord1_eq (u : L2Ctrl 2 1) :
    (endpointMap ceDrift ceCtrl 1 (0, toWeakSpace ℝ (L2Ctrl 2 1) u)) 1 =
      ∫ s in (0 : ℝ)..1, (Real.sqrt (1 + (∫ τ in (0 : ℝ)..s, u τ 0) ^ 2) - 1) := by
  have hfin : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hu_int : IntegrableOn (fun s ↦ u s 0) (Icc (0 : ℝ) 1) :=
    ((EuclideanSpace.proj (0 : Fin 2) : Ctrl 2 →L[ℝ] ℝ).comp_memLp u).integrable one_le_two
  let x₁ : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, u τ 0
  let x₂ : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, (Real.sqrt (1 + (x₁ τ) ^ 2) - 1)
  let y : ℝ → State 2 := fun s ↦ !₂[x₁ s, x₂ s]
  have hx₁_cont : ContinuousOn x₁ (Icc 0 1) := by
    have hu_uIcc : IntegrableOn (fun s ↦ u s 0) (uIcc 0 1) := by
      rwa [uIcc_of_le zero_le_one]
    have h := intervalIntegral.continuousOn_primitive_interval hu_uIcc
    rwa [uIcc_of_le zero_le_one] at h
  have hg_cont : ContinuousOn (fun s ↦ Real.sqrt (1 + (x₁ s) ^ 2) - 1) (Icc 0 1) :=
    ((continuousOn_const.add (hx₁_cont.pow 2)).sqrt).sub continuousOn_const
  have hg_int : IntegrableOn (fun s ↦ Real.sqrt (1 + (x₁ s) ^ 2) - 1) (Icc 0 1) :=
    hg_cont.integrableOn_Icc
  have hx₂_cont : ContinuousOn x₂ (Icc 0 1) := by
    have hg_uIcc : IntegrableOn (fun s ↦ Real.sqrt (1 + (x₁ s) ^ 2) - 1) (uIcc 0 1) := by
      rwa [uIcc_of_le zero_le_one]
    have h := intervalIntegral.continuousOn_primitive_interval hg_uIcc
    rwa [uIcc_of_le zero_le_one] at h
  have hy_cont : ContinuousOn y (Icc 0 1) := by
    change ContinuousOn (fun s ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x₁ s, x₂ s]) (Icc 0 1)
    refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous).comp_continuousOn
      (continuousOn_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact hx₁_cont
    · exact hx₂_cont
  have hy_sol : IsControlAffineSol ceDrift ceCtrl 1 0 (fun t ↦ u t) y := by
    rw [isControlAffineSol_def]
    refine ⟨hy_cont, fun t ht ↦ ?_⟩
    have hsub : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.2
    have h1_ii : IntervalIntegrable (fun s ↦ u s 0) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hu_int.mono_set hsub)
    have h2_ii : IntervalIntegrable (fun s ↦ Real.sqrt (1 + (x₁ s) ^ 2) - 1) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hg_int.mono_set hsub)
    have hf_eq : (fun s ↦ controlAffineField ceDrift ceCtrl (y s) (u s)) =
        fun s ↦ (u s 0) • !₂[1, 0] +
          (Real.sqrt (1 + (x₁ s) ^ 2) - 1) • !₂[0, 1] := by
      ext s i
      fin_cases i <;>
        simp [controlAffineField_def, Fin.sum_univ_two, ceDrift, ceCtrl, y]
    have hint_eq : (∫ s in (0 : ℝ)..t, controlAffineField ceDrift ceCtrl (y s) (u s)) = y t := by
      rw [hf_eq, intervalIntegral.integral_add (h1_ii.smul_continuousOn continuousOn_const)
        (h2_ii.smul_continuousOn continuousOn_const),
        intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
      ext i
      fin_cases i <;> simp [y, x₁, x₂]
    rw [hint_eq, zero_add]
  have heq := eqOn_traj_of_isControlAffineSol zero_le_one hasSmoothLinearGrowth_ce 0 u hy_sol
    (right_mem_Icc.mpr zero_le_one)
  rw [endpointMap_apply, LinearEquiv.symm_apply_apply, ← heq]
  simp [y, x₂, x₁]

/-- **Appendix D counterexample (fixed `x₀ = 0`)**: on the unbounded control space `WeakL2Ctrl 2 1`
(corresponding to $U = \mathbb{R}^2$), the map `u ↦ endpointMap ceDrift ceCtrl 1 (0, u)` is NOT
topologically continuous, even though `ceDrift` and `ceCtrl` satisfy Assumption 1. -/
theorem not_continuous_endpointMap_ce_zero :
    ¬ Continuous (fun u : WeakL2Ctrl 2 1 ↦ endpointMap ceDrift ceCtrl 1 (0, u)) := by
  intro hcont
  have hfin : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have h0_eq : endpointMap ceDrift ceCtrl 1 (0, 0) = 0 := by
    have h0_ae : ∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 → (0 : L2Ctrl 2 1) s = 0 :=
      (ae_restrict_iff' measurableSet_Icc).mp
        (Lp.coeFn_zero (Ctrl 2) 2 (volume.restrict (Icc (0 : ℝ) 1)))
    have hy0 : IsControlAffineSol ceDrift ceCtrl 1 0 (fun t ↦ (0 : L2Ctrl 2 1) t) (fun _ ↦ 0) := by
      rw [isControlAffineSol_def]
      refine ⟨continuousOn_const, fun t ht ↦ ?_⟩
      have hint0 : (∫ s in (0 : ℝ)..t,
          controlAffineField ceDrift ceCtrl (0 : State 2) ((0 : L2Ctrl 2 1) s)) = 0 := by
        rw [← intervalIntegral.integral_zero (a := (0 : ℝ)) (b := t) (E := State 2)]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [h0_ae] with s hs hs_ioc
        rw [uIoc_of_le ht.1] at hs_ioc
        have hs_icc : s ∈ Icc (0 : ℝ) 1 :=
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hs_ioc
        rw [hs hs_icc, controlAffineField_def]
        ext i
        fin_cases i <;> simp [ceDrift, ceCtrl]
      rw [hint0, add_zero]
    have heq := eqOn_traj_of_isControlAffineSol zero_le_one hasSmoothLinearGrowth_ce 0 0 hy0
      (right_mem_Icc.mpr zero_le_one)
    rw [endpointMap_apply, map_zero, ← heq]
  have hnbhd : {u : WeakL2Ctrl 2 1 | endpointMap ceDrift ceCtrl 1 (0, u) ∈ Metric.ball 0 1} ∈
      𝓝 (0 : WeakL2Ctrl 2 1) := by
    have hca : Tendsto (fun u : WeakL2Ctrl 2 1 ↦ endpointMap ceDrift ceCtrl 1 (0, u))
        (𝓝 0) (𝓝 (endpointMap ceDrift ceCtrl 1 (0, 0))) :=
      hcont.continuousAt (x := (0 : WeakL2Ctrl 2 1))
    rw [h0_eq] at hca
    exact hca (Metric.ball_mem_nhds 0 one_pos)
  let B := (topDualPairing ℝ (L2Ctrl 2 1)).flip
  obtain ⟨V, hV_mem, hV_sub⟩ := (LinearMap.hasBasis_weakBilin B).mem_iff.mp hnbhd
  obtain ⟨s, r, hr_pos, rfl⟩ := B.toSeminormFamily.basisSets_iff.mp hV_mem
  let k : ℕ := s.card + 1
  have hk_pos : (0 : ℝ) < k := by positivity
  let e₀ : Ctrl 2 := !₂[1, 0]
  let I : Fin k → Set ℝ := fun j ↦ Ioc ((j : ℝ) / k) (((j : ℝ) + 1) / k)
  have hI_meas : ∀ j : Fin k, MeasurableSet (I j) := fun _ ↦ measurableSet_Ioc
  let ψ : Fin k → ℝ → Ctrl 2 := fun j ↦ (I j).indicator (fun _ ↦ e₀)
  have hψ_mem : ∀ j : Fin k, MemLp (ψ j) 2 (volume.restrict (Icc 0 1)) := fun j ↦ by
    refine MemLp.of_bound ((aestronglyMeasurable_const).indicator (hI_meas j)) ‖e₀‖ ?_
    filter_upwards with t
    by_cases ht : t ∈ I j <;> simp [ψ, ht]
  let g : Fin k → L2Ctrl 2 1 := fun j ↦ (hψ_mem j).toLp (ψ j)
  let T : (Fin k → ℝ) →ₗ[ℝ] L2Ctrl 2 1 :=
    { toFun := fun c ↦ ∑ j : Fin k, c j • g j
      map_add' := fun c₁ c₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  let L : (Fin k → ℝ) →ₗ[ℝ] (↥s → ℝ) :=
    { toFun := fun c φ ↦ φ.1 (T c)
      map_add' := fun c₁ c₂ ↦ by ext φ; simp [map_add]
      map_smul' := fun a c ↦ by ext φ; simp [map_smul] }
  have hfin_lt : Module.finrank ℝ (↥s → ℝ) < Module.finrank ℝ (Fin k → ℝ) := by
    rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    exact Nat.lt_succ_self s.card
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hfin_lt)
  have hc_ker : ∀ φ ∈ s, φ (T c) = 0 := fun φ hφ ↦
    congrFun (LinearMap.mem_ker.mp hc_mem) ⟨φ, hφ⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, c i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hc_ne (funext h)
  let w : L2Ctrl 2 1 := T c
  let a : ℝ := (i₀ : ℝ) / k
  let b : ℝ := ((i₀ : ℝ) + 1) / k
  have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hk_pos.le
  have hab : a < b := div_lt_div_of_pos_right (by linarith) hk_pos
  have hb1 : b ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast i₀.isLt)
  have hsub_ab : Ioc a b ⊆ Icc (0 : ℝ) 1 := fun t ht ↦ ⟨ha0.trans ht.1.le, ht.2.trans hb1⟩
  have hw_ae_ab : ∀ᵐ t ∂volume.restrict (Ioc a b), (w t) 0 = c i₀ := by
    have hae_g : ∀ j : Fin k, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), g j t = ψ j t :=
      fun j ↦ (hψ_mem j).coeFn_toLp
    have hsum_ae : ∀ S : Finset (Fin k),
        (∑ j ∈ S, c j • g j : L2Ctrl 2 1) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
          fun t ↦ ∑ j ∈ S, c j • g j t := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
          filter_upwards [Lp.coeFn_zero (Ctrl 2) 2 (volume.restrict (Icc (0 : ℝ) 1))] with t ht
          rw [Finset.sum_empty, ht]
          rfl
      | insert j S hj ih =>
          simp only [Finset.sum_insert hj]
          filter_upwards [Lp.coeFn_add (c j • g j) (∑ m ∈ S, c m • g m),
            Lp.coeFn_smul (c j) (g j), ih] with t ht1 ht2 ht3
          rw [ht1, Pi.add_apply, ht2, Pi.smul_apply, ht3]
    have hae_sum : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        w t = ∑ j : Fin k, c j • ψ j t := by
      have hae_all : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
          ∀ j : Fin k, g j t = ψ j t := ae_all_iff.mpr hae_g
      filter_upwards [hsum_ae Finset.univ, hae_all] with t ht_sum ht_g
      change (∑ j : Fin k, c j • g j : L2Ctrl 2 1) t = _
      rw [ht_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [ht_g j]
    have hae_res := ae_restrict_of_ae_restrict_of_subset hsub_ab hae_sum
    filter_upwards [hae_res, ae_restrict_mem measurableSet_Ioc] with t ht_eq ht_ab
    rw [ht_eq]
    have hcoord : (∑ j : Fin k, c j • ψ j t) 0 = ∑ j : Fin k, c j * (ψ j t) 0 := by
      simp [Finset.sum_apply]
    rw [hcoord]
    refine (Finset.sum_eq_single i₀ (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i₀) h)).trans
      ?_
    · have ht_not : t ∉ I j := by
        intro hmem
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · have hj1 : (j : ℝ) + 1 ≤ (i₀ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          have hle : ((j : ℝ) + 1) / k ≤ a := div_le_div_of_nonneg_right hj1 hk_pos.le
          linarith [hmem.2, ht_ab.1]
        · have hi1 : (i₀ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          have hle : b ≤ (j : ℝ) / k := div_le_div_of_nonneg_right hi1 hk_pos.le
          linarith [hmem.1, ht_ab.2]
      simp [ψ, ht_not]
    · have ht_mem : t ∈ I i₀ := ht_ab
      simp [ψ, ht_mem, e₀]
  have hint_ab : ∫ t in a..b, (w t) 0 = c i₀ * (b - a) := by
    rw [intervalIntegral.integral_of_le hab.le]
    calc ∫ t in Ioc a b, (w t) 0
      _ = ∫ _ in Ioc a b, c i₀ := setIntegral_congr_ae measurableSet_Ioc
            ((ae_restrict_iff' measurableSet_Ioc).mp hw_ae_ab)
      _ = (volume.real (Ioc a b)) * c i₀ := setIntegral_const _
      _ = c i₀ * (b - a) := by
          rw [Real.volume_real_Ioc_of_le hab.le, mul_comm]
  let x₁ : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, (w τ) 0
  have hu_int : IntegrableOn (fun s ↦ (w s) 0) (Icc (0 : ℝ) 1) :=
    ((EuclideanSpace.proj (0 : Fin 2) : Ctrl 2 →L[ℝ] ℝ).comp_memLp w).integrable one_le_two
  have hx₁_cont : ContinuousOn x₁ (Icc 0 1) := by
    have hu_uIcc : IntegrableOn (fun s ↦ (w s) 0) (uIcc 0 1) := by
      rwa [uIcc_of_le zero_le_one]
    have h := intervalIntegral.continuousOn_primitive_interval hu_uIcc
    rwa [uIcc_of_le zero_le_one] at h
  have hdiff_ne : x₁ b - x₁ a ≠ 0 := by
    have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le ha0).mpr
      (hu_int.mono_set (Icc_subset_Icc_right (hab.le.trans hb1)))
    have h2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
      (hu_int.mono_set (Icc_subset_Icc ha0 hb1))
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hsub : x₁ b - x₁ a = ∫ τ in a..b, (w τ) 0 := by
      dsimp only [x₁]
      rw [← hadd, add_sub_cancel_left]
    rw [hsub, hint_ab]
    exact mul_ne_zero hi₀ (sub_ne_zero.mpr hab.ne')
  obtain ⟨t₀, ht₀_mem, ht₀_ne⟩ : ∃ t₀ ∈ Icc (0 : ℝ) 1, x₁ t₀ ≠ 0 := by
    by_cases ha_ne : x₁ a = 0
    · exact ⟨b, ⟨ha0.trans hab.le, hb1⟩, fun hb_eq ↦ hdiff_ne (by rw [ha_ne, hb_eq, sub_zero])⟩
    · exact ⟨a, ⟨ha0, hab.le.trans hb1⟩, ha_ne⟩
  set η : ℝ := |x₁ t₀| / 2
  have hη_pos : 0 < η := half_pos (abs_pos.mpr ht₀_ne)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hx₁_cont t₀ ht₀_mem η hη_pos
  let p : ℝ := max 0 (t₀ - δ / 2)
  let q : ℝ := min 1 (t₀ + δ / 2)
  have hpq : p < q := by
    dsimp only [p, q]
    rcases lt_or_eq_of_le ht₀_mem.1 with h0 | rfl
    · exact lt_min (max_lt zero_lt_one (by linarith [ht₀_mem.2]))
        (max_lt (by linarith) (by linarith))
    · rw [show max 0 (0 - δ / 2) = 0 from max_eq_left (by linarith)]
      exact lt_min zero_lt_one (by linarith)
  have hp0 : 0 ≤ p := le_max_left _ _
  have hq1 : q ≤ 1 := min_le_left _ _
  have hsub_pq : Icc p q ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hp0 hq1
  have hx₁_low : ∀ s ∈ Icc p q, η ≤ |x₁ s| := by
    intro s hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := hsub_pq hs
    have hdist : dist s t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have hs_ge : t₀ - δ / 2 ≤ s := (le_max_right _ _).trans hs.1
      have hs_le : s ≤ t₀ + δ / 2 := hs.2.trans (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    have hds := hδ s hs01 hdist
    rw [Real.dist_eq, abs_sub_comm] at hds
    have habs : |x₁ t₀| - |x₁ s| ≤ |x₁ t₀ - x₁ s| := abs_sub_abs_le_abs_sub (x₁ t₀) (x₁ s)
    linarith [show η = |x₁ t₀| / 2 from rfl]
  set α : ℝ := (2 / (q - p) + 1) / η
  have hα_pos : 0 < α := div_pos (by positivity) hη_pos
  let u_weak : WeakL2Ctrl 2 1 := toWeakSpace ℝ (L2Ctrl 2 1) (α • w)
  have hu_in_ball : (α • w : WeakBilin B) ∈ (s.sup B.toSeminormFamily).ball 0 r := by
    rw [Seminorm.ball_finset_sup_eq_iInter _ _ _ hr_pos]
    simp only [mem_iInter, Seminorm.mem_ball_zero]
    intro φ hφ
    have h0 : B.toSeminormFamily φ (α • w : WeakBilin B) = 0 := by
      change ‖B (α • w) φ‖ = 0
      have hB : B (α • w) φ = φ (α • w) := rfl
      rw [hB, map_smul, smul_eq_mul, hc_ker φ hφ, mul_zero, norm_zero]
    rwa [h0]
  have hu_norm_lt : ‖endpointMap ceDrift ceCtrl 1 (0, u_weak)‖ < 1 := by
    have hmem : u_weak ∈ id ((s.sup B.toSeminormFamily).ball 0 r) := hu_in_ball
    have hball : endpointMap ceDrift ceCtrl 1 (0, u_weak) ∈ Metric.ball (0 : State 2) 1 :=
      hV_sub hmem
    exact mem_ball_zero_iff.mp hball
  have hcoord_gt : 1 < (endpointMap ceDrift ceCtrl 1 (0, u_weak)) (1 : Fin 2) := by
    have hce := ce_coord1_eq (α • w)
    have hx₁_smul : ∀ s ∈ Icc (0 : ℝ) 1, (∫ τ in (0 : ℝ)..s, (α • w) τ 0) = α * x₁ s := by
      intro s hs
      have hcongr : ∀ᵐ τ : ℝ, τ ∈ uIoc (0 : ℝ) s → (α • w) τ 0 = α * w τ 0 := by
        have hae := (ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_smul α w)
        filter_upwards [hae] with τ hτ hτ_ioc
        rw [uIoc_of_le hs.1] at hτ_ioc
        have hτ_icc : τ ∈ Icc (0 : ℝ) 1 :=
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)) hτ_ioc
        rw [hτ hτ_icc, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
      rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const_mul]
    rw [hce]
    have hint_smul :
        (∫ s in (0 : ℝ)..1, (Real.sqrt (1 + (∫ τ in (0 : ℝ)..s, (α • w) τ 0) ^ 2) - 1)) =
        ∫ s in (0 : ℝ)..1, (Real.sqrt (1 + (α * x₁ s) ^ 2) - 1) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le zero_le_one] at hs
      rw [hx₁_smul s hs]
    rw [hint_smul]
    let Φ : ℝ → ℝ := fun s ↦ Real.sqrt (1 + (α * x₁ s) ^ 2) - 1
    have hΦ_nn : ∀ s : ℝ, 0 ≤ Φ s := fun s ↦ by
      dsimp only [Φ]
      rw [sub_nonneg]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + (α * x₁ s) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (α * x₁ s)])
    have hΦ_cont : ContinuousOn Φ (Icc 0 1) :=
      ((continuousOn_const.add ((continuousOn_const.mul hx₁_cont).pow 2)).sqrt).sub
        continuousOn_const
    have hΦ_int : IntegrableOn Φ (Icc 0 1) := hΦ_cont.integrableOn_Icc
    have hΦ_ii : IntervalIntegrable Φ volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hΦ_int
    have hΦ_pq : IntervalIntegrable Φ volume p q :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hpq.le).mpr (hΦ_int.mono_set hsub_pq)
    have hmono1 : (∫ s in p..q, Φ s) ≤ ∫ s in (0 : ℝ)..1, Φ s :=
      intervalIntegral.integral_mono_interval hp0 hpq.le hq1
        (Eventually.of_forall hΦ_nn) hΦ_ii
    have hmono2 : (q - p) * (α * η - 1) ≤ ∫ s in p..q, Φ s := by
      have hc_eq : (q - p) * (α * η - 1) = ∫ _ in p..q, (α * η - 1) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [hc_eq]
      refine intervalIntegral.integral_mono_ae_restrict hpq.le intervalIntegrable_const hΦ_pq ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hlow : α * η ≤ |α * x₁ s| := by
        rw [abs_mul, abs_of_pos hα_pos]
        exact mul_le_mul_of_nonneg_left (hx₁_low s hs) hα_pos.le
      have hsq : (α * η) ^ 2 ≤ (α * x₁ s) ^ 2 := by
        rw [← sq_abs (α * x₁ s)]
        exact pow_le_pow_left₀ (mul_nonneg hα_pos.le hη_pos.le) hlow 2
      have hsqrt : α * η ≤ Real.sqrt (1 + (α * x₁ s) ^ 2) := by
        rw [← Real.sqrt_sq (mul_nonneg hα_pos.le hη_pos.le)]
        exact Real.sqrt_le_sqrt (by linarith)
      dsimp only [Φ]
      linarith
    have hval_gt : 1 < (q - p) * (α * η - 1) := by
      have hqmp : q - p ≠ 0 := (sub_pos.mpr hpq).ne'
      have heq : (q - p) * (α * η - 1) = 2 := by
        dsimp only [α]
        field_simp [hη_pos.ne', hqmp]
        ring
      linarith
    exact hval_gt.trans_le (hmono2.trans hmono1)
  have hle_norm : (endpointMap ceDrift ceCtrl 1 (0, u_weak)) (1 : Fin 2) ≤
      ‖endpointMap ceDrift ceCtrl 1 (0, u_weak)‖ := by
    refine (le_abs_self _).trans ?_
    simpa only [Real.norm_eq_abs] using
      PiLp.norm_apply_le (endpointMap ceDrift ceCtrl 1 (0, u_weak)) (1 : Fin 2)
  linarith

/-- **Appendix D counterexample (joint state-control product)**: the endpoint map
`endpointMap ceDrift ceCtrl 1 : State 2 × WeakL2Ctrl 2 1 → State 2` is NOT continuous for
unbounded control sets $U = \mathbb{R}^2$. -/
theorem not_continuous_endpointMap_ce :
    ¬ Continuous (endpointMap ceDrift ceCtrl 1) := by
  intro hcont
  exact not_continuous_endpointMap_ce_zero
    (hcont.comp (continuous_const.prodMk continuous_id))

end AppendixDCounterexample

end Papers.arxiv_2509_15571
