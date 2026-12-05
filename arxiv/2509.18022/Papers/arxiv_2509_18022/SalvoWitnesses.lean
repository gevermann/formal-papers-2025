module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sabyasachi Mondal, Bhaskar Biswas, and Venkatraman Renganathan, "Cooperative missile guidance
design using Distributed Nonlinear Dynamic Inversion", arXiv:2509.18022 (v1),
https://arxiv.org/abs/2509.18022v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2509_18022/README.md. -/

public import Papers.arxiv_2509_18022.GuidanceDesign

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concrete Three-Missile Cooperative Salvo Engagement Witnesses

Unconditional non-degenerate three-missile engagement witnesses instantiating cooperative DNDI
guidance, exponential error decay, and synchronized salvo interception from Section 6 of
`main.tex` (Mondal, Biswas, and Renganathan, `arXiv:2509.18022v1`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_18022.three_missile_closedLoop_salvo_witness`:
  smooth closed-loop DNDI witness on `[0, 10]` over the path graph `0 — 1 — 2` with `β = ![1,0,0]`.
- `Papers.arxiv_2509_18022.three_missile_salvo_interception_witness`:
  nominal-slope (`δ = -1`, `tf = 20`) three-missile synchronized salvo interception witness.
- `Papers.arxiv_2509_18022.three_missile_affine_slope_salvo_interception_witness`:
  general negative-slope (`δ = -1/2`, `tgo0 = 20`, `tf = 40`) salvo interception witness.

## Source correspondence

- Section 6 of `main.tex` (Three-missile cooperative salvo attack):
  `Papers.arxiv_2509_18022.three_missile_closedLoop_salvo_witness`,
  `Papers.arxiv_2509_18022.three_missile_salvo_interception_witness`,
  `Papers.arxiv_2509_18022.three_missile_affine_slope_salvo_interception_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_18022

open Matrix
open scoped Matrix Topology

/-! ### 5. Concrete Three-Missile Closed-Loop Salvo Engagement Witnesses -/

section ConcreteSalvoWitnesses

private def witnessOffset : Fin 3 → ℝ :=
  ![-2, 0, 2]

private def witnessTgo (i : Fin 3) (t : ℝ) : ℝ :=
  (20 - t) + witnessOffset i * Real.exp (-t)

private def witnessLogRate (i : Fin 3) (s : ℝ) : ℝ :=
  -(max 1 (witnessTgo i s))⁻¹

private def witnessLogRange (i : Fin 3) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, witnessLogRate i s

private def witnessRange (i : Fin 3) (t : ℝ) : ℝ :=
  2000 * Real.exp (witnessLogRange i t)

private def witnessRangeRate (i : Fin 3) (t : ℝ) : ℝ :=
  -(witnessRange i t / witnessTgo i t)

private def witnessSpeed (i : Fin 3) (t : ℝ) : ℝ :=
  witnessRange i t / witnessTgo i t

private def witnessTangentialAccel (i : Fin 3) (t : ℝ) : ℝ :=
  (witnessRange i t * witnessOffset i * Real.exp (-t)) / (witnessTgo i t) ^ 2

private lemma posDef_one_fin2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun v hv ↦ ?_
  rw [star_trivial, Matrix.one_mulVec]
  simp only [dotProduct, Fin.sum_univ_two]
  by_contra hle
  apply hv
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Pi.zero_apply]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma isHurwitzStable_neg_one_fin2 :
    (-(1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmul
  obtain ⟨r, hvr⟩ : ∃ r : Fin 2, v r ≠ 0 := Function.ne_iff.mp hv
  have hmap : (-(1 : Matrix (Fin 2) (Fin 2) ℝ)).map (algebraMap ℝ ℂ) = -1 := by
    ext a b
    rcases eq_or_ne a b with rfl | hab
    · simp
    · simp [hab]
  rw [hmap, Matrix.neg_mulVec, Matrix.one_mulVec] at hmul
  have hr_eq : -v r = z * v r := congrFun hmul r
  have hz1 : (z + 1) * v r = 0 := by linear_combination hr_eq.symm
  have hz : z = -1 := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hz1).resolve_right hvr)
  rw [hz]
  norm_num

private lemma one_lt_witnessTgo {i : Fin 3} {t : ℝ} (ht : t ∈ Set.Ioo (-1 / 2 : ℝ) 15) :
    1 < witnessTgo i t := by
  have hexp_gt : 1 / 2 < Real.exp t := by linarith [Real.add_one_le_exp t, ht.1]
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hexp_prod : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp_lt : Real.exp (-t) < 2 := by nlinarith
  fin_cases i <;> dsimp [witnessTgo, witnessOffset] <;> linarith [ht.2]

private lemma continuous_witnessLogRate (i : Fin 3) : Continuous (witnessLogRate i) := by
  have hw_cont : Continuous (witnessTgo i) :=
    (continuous_const.sub continuous_id).add
      (continuous_const.mul (Real.continuous_exp.comp continuous_neg))
  have hmax_cont : Continuous fun s ↦ max (1 : ℝ) (witnessTgo i s) :=
    continuous_const.max hw_cont
  have hmax_ne : ∀ s, max (1 : ℝ) (witnessTgo i s) ≠ 0 := fun s ↦ by
    have hle : (1 : ℝ) ≤ max 1 (witnessTgo i s) := le_max_left 1 _
    linarith
  exact (hmax_cont.inv₀ hmax_ne).neg

private lemma hasDerivAt_witnessRange (i : Fin 3) {t : ℝ} (ht : t ∈ Set.Ioo (-1 / 2 : ℝ) 15) :
    HasDerivAt (witnessRange i) (witnessRangeRate i t) t := by
  have hcont := continuous_witnessLogRate i
  have hPhi : HasDerivAt (witnessLogRange i) (witnessLogRate i t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hr_raw : HasDerivAt (witnessRange i)
      (2000 * (Real.exp (witnessLogRange i t) * witnessLogRate i t)) t :=
    ((Real.hasDerivAt_exp (witnessLogRange i t)).comp t hPhi).const_mul 2000
  have hmax : max (1 : ℝ) (witnessTgo i t) = witnessTgo i t :=
    max_eq_right (one_lt_witnessTgo ht).le
  refine hr_raw.congr_deriv ?_
  dsimp only [witnessRangeRate, witnessRange, witnessLogRate]
  rw [hmax]
  ring

private lemma hasDerivAt_witnessTgo (i : Fin 3) (t : ℝ) :
    HasDerivAt (witnessTgo i) (-1 - witnessOffset i * Real.exp (-t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 20 - s) (-1) t := by
    simpa using (hasDerivAt_const t (20 : ℝ)).fun_sub (hasDerivAt_id t)
  have h2 : HasDerivAt (fun s : ℝ ↦ witnessOffset i * Real.exp (-s))
      (-(witnessOffset i * Real.exp (-t))) t := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_id t).fun_neg.exp
    refine (hexp.const_mul (witnessOffset i)).congr_deriv ?_
    ring
  refine (h1.fun_add h2).congr_deriv ?_
  ring

private lemma hasDerivAt_witnessSpeed (i : Fin 3) {t : ℝ} (ht : t ∈ Set.Ioo (-1 / 2 : ℝ) 15) :
    HasDerivAt (witnessSpeed i) (witnessTangentialAccel i t) t := by
  have hw_pos : 0 < witnessTgo i t := lt_trans zero_lt_one (one_lt_witnessTgo ht)
  have hw_ne : witnessTgo i t ≠ 0 := hw_pos.ne'
  have hdiv := (hasDerivAt_witnessRange i ht).div (hasDerivAt_witnessTgo i t) hw_ne
  refine hdiv.congr_deriv ?_
  dsimp only [witnessRangeRate, witnessTangentialAccel]
  field_simp [hw_ne]
  ring

private lemma witness_engagementTimeToGo_eq (lam0 : Fin 3 → ℝ) {s : ℝ}
    (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) 15) (j : Fin 3) :
    engagementTimeToGo ![witnessRange j s, witnessRangeRate j s, lam0 j, 0] = witnessTgo j s := by
  have hr_ne : witnessRange j s ≠ 0 := (mul_pos (by positivity) (Real.exp_pos _)).ne'
  have hw_ne : witnessTgo j s ≠ 0 := (lt_trans zero_lt_one (one_lt_witnessTgo hs)).ne'
  rw [engagementTimeToGo_def]
  dsimp only [witnessRangeRate]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hr_ne, hw_ne]

private lemma hasDerivAt_witnessState (lam0 : Fin 3 → ℝ) {s : ℝ}
    (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) 15) (j : Fin 3) :
    let X : Fin 3 → ℝ → Fin 4 → ℝ :=
      fun i τ ↦ ![witnessRange i τ, witnessRangeRate i τ, lam0 i, 0]
    let U : Fin 3 → ℝ → Fin 2 → ℝ := fun i τ ↦ ![witnessTangentialAccel i τ, 0]
    HasDerivAt (X j) (engagementDrift (X j s) + engagementInputMatrix (X j s) *ᵥ U j s) s := by
  intro X U
  rw [hasDerivAt_pi]
  have h0 : HasDerivAt (fun τ ↦ X j τ 0)
      ((engagementDrift (X j s) + engagementInputMatrix (X j s) *ᵥ U j s) 0) s := by
    dsimp only [X]
    simp only [Matrix.cons_val_zero, Pi.add_apply, engagementDrift_zero,
      engagementInputMatrix_mulVec_zero, add_zero, Matrix.cons_val_one]
    exact hasDerivAt_witnessRange j hs
  have h1 : HasDerivAt (fun τ ↦ X j τ 1)
      ((engagementDrift (X j s) + engagementInputMatrix (X j s) *ᵥ U j s) 1) s := by
    dsimp only [X, U]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply, engagementDrift_one,
      engagementInputMatrix_mulVec_one, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    refine (hasDerivAt_witnessSpeed j hs).fun_neg.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun τ ↦ X j τ 2)
      ((engagementDrift (X j s) + engagementInputMatrix (X j s) *ᵥ U j s) 2) s := by
    dsimp only [X]
    simp only [Matrix.cons_val_two, Pi.add_apply, engagementDrift_two,
      engagementInputMatrix_mulVec_two, add_zero, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    exact hasDerivAt_const s _
  have h3 : HasDerivAt (fun τ ↦ X j τ 3)
      ((engagementDrift (X j s) + engagementInputMatrix (X j s) *ᵥ U j s) 3) s := by
    dsimp only [X, U]
    simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.add_apply,
      engagementDrift_three, engagementInputMatrix_mulVec_three, Matrix.cons_val_one,
      Matrix.cons_val_zero, mul_zero, zero_div, neg_zero, add_zero]
    exact hasDerivAt_const s (0 : ℝ)
  intro k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma witnessRotatedControl_eq_dndi {A : Matrix (Fin 3) (Fin 3) ℝ} {β : Fin 3 → ℝ}
    (hA : IsUndirectedWeightedAdj A) (hconn : (supportGraph A).Connected)
    (hβ_nonneg : ∀ j, 0 ≤ β j) (hβ_pos : ∃ i₀, 0 < β i₀)
    (lam0 : Fin 3 → ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) 15) (i : Fin 3) :
    let K : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let X : Fin 3 → ℝ → Fin 4 → ℝ :=
      fun j τ ↦ ![witnessRange j τ, witnessRangeRate j τ, lam0 j, 0]
    let U : Fin 3 → ℝ → Fin 2 → ℝ := fun j τ ↦ ![witnessTangentialAccel j τ, 0]
    U i s = missileDndiRotatedControl A β K (fun j ↦ X j s)
      (fun j ↦ engagementOutputDrift (X j s) + engagementOutputInputMatrix (X j s) *ᵥ U j s)
      (virtualLeaderOutput (-1) 20 s) (virtualLeaderOutputDeriv (-1)) i := by
  intro K X U
  let Y : Fin 3 → Fin 2 → ℝ := fun j ↦ engagementOutput (X j s)
  let dY : Fin 3 → Fin 2 → ℝ := fun j ↦
    engagementOutputDrift (X j s) + engagementOutputInputMatrix (X j s) *ᵥ U j s
  let YL : Fin 2 → ℝ := virtualLeaderOutput (-1) 20 s
  let dYL : Fin 2 → ℝ := virtualLeaderOutputDeriv (-1)
  have hX_ne : ∀ j : Fin 3, X j s 0 ≠ 0 ∧ X j s 1 ≠ 0 := fun j ↦ by
    have hr_pos : 0 < witnessRange j s := mul_pos (by positivity) (Real.exp_pos _)
    have hw_pos : 0 < witnessTgo j s := lt_trans zero_lt_one (one_lt_witnessTgo hs)
    exact ⟨hr_pos.ne', (neg_lt_zero.mpr (div_pos hr_pos hw_pos)).ne⟩
  have hg : IsUnit (engagementOutputInputMatrix (X i s)) :=
    isUnit_engagementOutputInputMatrix (hX_ne i).1 (hX_ne i).2
  have hc : weightedDegree A i + β i ≠ 0 :=
    (weightedDegree_add_pinning_pos hA hconn hβ_nonneg hβ_pos i).ne'
  have hdY_val : ∀ j : Fin 3, dY j = ![-1 - witnessOffset j * Real.exp (-s), 0] := fun j ↦ by
    have hY1 : HasDerivAt (fun τ ↦ engagementOutput (X j τ)) (dY j) s :=
      hasDerivAt_engagementOutput (hasDerivAt_witnessState lam0 hs j) (hX_ne j).2
    have hY2_ev : (fun τ ↦ engagementOutput (X j τ)) =ᶠ[𝓝 s] fun τ ↦ ![witnessTgo j τ, 0] := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with τ hτ
      rw [funext_iff, Fin.forall_fin_two]
      simp only [engagementOutput_zero, engagementOutput_one, X,
        witness_engagementTimeToGo_eq lam0 hτ j, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, and_self]
    have hY2 : HasDerivAt (fun τ ↦ ![witnessTgo j τ, 0])
        ![-1 - witnessOffset j * Real.exp (-s), 0] s := by
      rw [hasDerivAt_pi, Fin.forall_fin_two]
      exact ⟨hasDerivAt_witnessTgo j s, hasDerivAt_const s (0 : ℝ)⟩
    exact hY1.unique (hY2.congr_of_eventuallyEq hY2_ev)
  have hsub_rel : ∀ j : Fin 3, dY j - dYL = -(Y j - YL) := fun j ↦ by
    rw [hdY_val j, funext_iff, Fin.forall_fin_two]
    simp only [Y, YL, dYL, engagementOutput_zero, engagementOutput_one,
      witness_engagementTimeToGo_eq lam0 hs j, virtualLeaderOutput_zero, virtualLeaderOutput_one,
      virtualLeaderOutputDeriv_zero, virtualLeaderOutputDeriv_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.sub_apply, Pi.neg_apply, X, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    exact ⟨by dsimp [witnessTgo]; ring, by ring⟩
  rw [missileDndiRotatedControl_def,
    dndiControl_iff_error_algebraic (fY := fun j ↦ engagementOutputDrift (X j s))
      (gY := fun j ↦ engagementOutputInputMatrix (X j s)) (U := fun j ↦ U j s) hg hc,
    ← consensusTrackingError_def A β dY dYL i]
  have herr_rel : consensusTrackingError A β dY dYL i = -consensusTrackingError A β Y YL i := by
    rw [consensusTrackingError_eq_sum, consensusTrackingError_eq_sum]
    have hpair : ∀ j : Fin 3, dY i - dY j = -(Y i - Y j) := fun j ↦ by
      calc dY i - dY j = (dY i - dYL) - (dY j - dYL) := by abel
        _ = -(Y i - YL) - -(Y j - YL) := by rw [hsub_rel i, hsub_rel j]
        _ = -(Y i - Y j) := by abel
    simp only [hpair, hsub_rel i, smul_neg, Finset.sum_neg_distrib, neg_add_rev]
    abel
  rw [herr_rel]
  simp [K, Y, YL]

/-- **Concrete three-missile closed-loop DNDI salvo engagement witness**: over the sparse connected
path graph `0 — 1 — 2` with single-missile leader pinning `β = ![1, 0, 0]`, uniform positive
definite gain `K = fun _ ↦ 1`, distinct collision-course bearings `(π/4, π/2, 3π/4)`, stationary
target `(0, 2000)`, initial range `2000`, and distinct initial times-to-go `(18, 20, 22)` (mean
`20` and nonzero initial consensus tracking error `-4` at missile `0`), there exists a smooth
three-missile engagement on `Set.Icc (0 : ℝ) 10` satisfying the planar missile kinematics, polar
engagement equations, four-dimensional control-affine state-space ODE, fleet and local cooperative
DNDI guidance laws in both rotated and body acceleration coordinates, closed-loop first-order error
ODE, and quantitative exponential error decay. -/
theorem three_missile_closedLoop_salvo_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ match i, j with
      | 0, 1 => 1
      | 1, 0 => 1
      | 1, 2 => 1
      | 2, 1 => 1
      | _, _ => 0
    let β : Fin 3 → ℝ := ![1, 0, 0]
    let K : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let lam : Fin 3 → ℝ → ℝ :=
      fun i _ ↦ (![Real.pi / 4, Real.pi / 2, 3 * Real.pi / 4] : Fin 3 → ℝ) i
    ∃ (V γ x z r r' atAcc anAcc : Fin 3 → ℝ → ℝ)
      (X : Fin 3 → ℝ → Fin 4 → ℝ) (U : Fin 3 → ℝ → Fin 2 → ℝ),
      IsUndirectedWeightedAdj A ∧
      (supportGraph A).Connected ∧
      ¬ (supportGraph A).Adj 0 2 ∧
      (∀ i, 0 ≤ β i) ∧ 0 < β 0 ∧ β 1 = 0 ∧ β 2 = 0 ∧
      (∀ i, (K i).PosDef) ∧
      (∀ i, (-K i).IsHurwitzStable) ∧
      (∀ i (v : Fin 2 → ℝ), 1 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K i *ᵥ v)) ∧
      Function.Injective (fun i ↦ lam i 0) ∧
      (∀ i, r i 0 = 2000) ∧
      engagementTimeToGo (X 0 0) = 18 ∧
      engagementTimeToGo (X 1 0) = 20 ∧
      engagementTimeToGo (X 2 0) = 22 ∧
      initialMeanTimeToGo (fun i ↦ X i 0) = 20 ∧
      nominalInterceptTime (-1) (initialMeanTimeToGo (fun i ↦ X i 0)) = 20 ∧
      consensusTrackingError A β
        (fun j ↦ engagementOutput (X j 0)) (virtualLeaderOutput (-1) 20 0) 0 0 = -4 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 10, ∀ i : Fin 3,
        0 < V i t ∧ 0 < r i t ∧ r' i t < 0 ∧ 0 < engagementTimeToGo (X i t) ∧
        X i t = ![r i t, r' i t, lam i t, 0] ∧
        IsMissileTrajectoryAt (V i) (γ i) (x i) (z i) (atAcc i) (anAcc i) t ∧
        IsPolarEngagementAt 0 2000 (x i) (z i) (r i) (lam i) t ∧
        HasDerivAt (r i) (r' i t) t ∧
        HasDerivAt (lam i) 0 t ∧
        HasDerivAt (X i)
          (engagementDrift (X i t) + engagementInputMatrix (X i t) *ᵥ U i t) t ∧
        U i t = engagementControlRot (γ i t - X i t 2) *ᵥ ![atAcc i t, anAcc i t] ∧
        U i t = fleetMissileDndiRotatedControl A β K (fun j ↦ X j t)
          (virtualLeaderOutput (-1) 20 t) (virtualLeaderOutputDeriv (-1)) i ∧
        U i t = missileDndiRotatedControl A β K (fun j ↦ X j t)
          (fun j ↦ engagementOutputDrift (X j t) +
            engagementOutputInputMatrix (X j t) *ᵥ U j t)
          (virtualLeaderOutput (-1) 20 t) (virtualLeaderOutputDeriv (-1)) i ∧
        ![atAcc i t, anAcc i t] = missileDndiBodyAccel A β K (fun j ↦ γ j t) (fun j ↦ X j t)
          (fun j ↦ engagementOutputDrift (X j t) +
            engagementOutputInputMatrix (X j t) *ᵥ U j t)
          (virtualLeaderOutput (-1) 20 t) (virtualLeaderOutputDeriv (-1)) i ∧
        HasDerivAt
          (fun s ↦ consensusTrackingError A β
            (fun j ↦ engagementOutput (X j s)) (virtualLeaderOutput (-1) 20 s) i)
          (-(K i *ᵥ consensusTrackingError A β
            (fun j ↦ engagementOutput (X j t)) (virtualLeaderOutput (-1) 20 t) i)) t ∧
        consensusTrackingError A β
            (fun j ↦ engagementOutput (X j t)) (virtualLeaderOutput (-1) 20 t) i ⬝ᵥ
          consensusTrackingError A β
            (fun j ↦ engagementOutput (X j t)) (virtualLeaderOutput (-1) 20 t) i ≤
          Real.exp (-(2 * t)) *
            (consensusTrackingError A β
                (fun j ↦ engagementOutput (X j 0)) (virtualLeaderOutput (-1) 20 0) i ⬝ᵥ
              consensusTrackingError A β
                (fun j ↦ engagementOutput (X j 0)) (virtualLeaderOutput (-1) 20 0) i) := by
  intro A β K lam
  let lam0 : Fin 3 → ℝ := ![Real.pi / 4, Real.pi / 2, 3 * Real.pi / 4]
  let γ : Fin 3 → ℝ → ℝ := lam
  let x : Fin 3 → ℝ → ℝ := fun i s ↦ 0 - witnessRange i s * Real.cos (lam i s)
  let z : Fin 3 → ℝ → ℝ := fun i s ↦ 2000 - witnessRange i s * Real.sin (lam i s)
  let anAcc : Fin 3 → ℝ → ℝ := fun _ _ ↦ 0
  let X : Fin 3 → ℝ → Fin 4 → ℝ := fun i s ↦ ![witnessRange i s, witnessRangeRate i s, lam i s, 0]
  let U : Fin 3 → ℝ → Fin 2 → ℝ := fun i s ↦ ![witnessTangentialAccel i s, 0]
  have hA : IsUndirectedWeightedAdj A := by
    rw [isUndirectedWeightedAdj_iff]
    refine ⟨?_, fun i ↦ by fin_cases i <;> rfl, fun i j ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i <;> fin_cases j <;> norm_num [A]
  have hconn : (supportGraph A).Connected := by
    have hadj01 : (supportGraph A).Adj 0 1 := by rw [hA.adj_supportGraph_iff]; norm_num [A]
    have hadj12 : (supportGraph A).Adj 1 2 := by rw [hA.adj_supportGraph_iff]; norm_num [A]
    have hreach1 : ∀ i : Fin 3, (supportGraph A).Reachable 1 i := fun i ↦ by
      fin_cases i
      · exact hadj01.symm.reachable
      · exact SimpleGraph.Reachable.refl 1
      · exact hadj12.reachable
    exact ⟨fun i j ↦ (hreach1 i).symm.trans (hreach1 j)⟩
  have hnot_adj02 : ¬ (supportGraph A).Adj 0 2 := by
    rw [hA.adj_supportGraph_iff]
    norm_num [A]
  have hβ_nonneg : ∀ i, 0 ≤ β i := fun i ↦ by fin_cases i <;> norm_num [β]
  have hβ_pos : ∃ i₀, 0 < β i₀ := ⟨0, by norm_num [β]⟩
  have hK_posDef : ∀ i, (K i).PosDef := fun _ ↦ posDef_one_fin2
  have hK_hurwitz : ∀ i, (-K i).IsHurwitzStable := fun _ ↦ isHurwitzStable_neg_one_fin2
  have hK_coercive : ∀ i (v : Fin 2 → ℝ), 1 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K i *ᵥ v) := fun _ v ↦ by simp [K]
  have hlam_inj : Function.Injective (fun i ↦ lam i 0) := by
    intro i j hij
    have hpi : 0 < Real.pi := Real.pi_pos
    fin_cases i <;> fin_cases j <;> dsimp [lam] at hij <;> first | rfl | linarith
  have hr0 : ∀ i, witnessRange i 0 = 2000 := fun i ↦ by simp [witnessRange, witnessLogRange]
  have htgo_eq : ∀ s ∈ Set.Ioo (-1 / 2 : ℝ) 15, ∀ j : Fin 3,
      engagementTimeToGo (X j s) = witnessTgo j s :=
    fun s hs j ↦ witness_engagementTimeToGo_eq lam0 hs j
  have h0_Ioo : (0 : ℝ) ∈ Set.Ioo (-1 / 2 : ℝ) 15 := ⟨by norm_num, by norm_num⟩
  have htgo0_0 : engagementTimeToGo (X 0 0) = 18 := by
    rw [htgo_eq 0 h0_Ioo 0]; norm_num [witnessTgo, witnessOffset]
  have htgo1_0 : engagementTimeToGo (X 1 0) = 20 := by
    rw [htgo_eq 0 h0_Ioo 1]; norm_num [witnessTgo, witnessOffset]
  have htgo2_0 : engagementTimeToGo (X 2 0) = 22 := by
    rw [htgo_eq 0 h0_Ioo 2]; norm_num [witnessTgo, witnessOffset]
  have hmean0 : initialMeanTimeToGo (fun i ↦ X i 0) = 20 := by
    rw [initialMeanTimeToGo_def, Fin.sum_univ_three, htgo0_0, htgo1_0, htgo2_0]; norm_num
  have hnom0 : nominalInterceptTime (-1) (initialMeanTimeToGo (fun i ↦ X i 0)) = 20 := by
    rw [hmean0, nominalInterceptTime_neg_one]
  have herr0 : consensusTrackingError A β
      (fun j ↦ engagementOutput (X j 0)) (virtualLeaderOutput (-1) 20 0) 0 0 = -4 := by
    rw [consensusTrackingError_eq_sum]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Fin.sum_univ_three,
      engagementOutput_zero, virtualLeaderOutput_zero, htgo0_0, htgo1_0, htgo2_0]
    norm_num [A, β]
  have hX_ne_Ioo : ∀ s ∈ Set.Ioo (-1 / 2 : ℝ) 15, ∀ j : Fin 3,
      X j s 0 ≠ 0 ∧ X j s 1 ≠ 0 := fun s hs j ↦ by
    have hr_pos : 0 < witnessRange j s := mul_pos (by positivity) (Real.exp_pos _)
    have hw_pos : 0 < witnessTgo j s := lt_trans zero_lt_one (one_lt_witnessTgo hs)
    exact ⟨hr_pos.ne', (neg_lt_zero.mpr (div_pos hr_pos hw_pos)).ne⟩
  have hX_deriv_Ioo : ∀ s ∈ Set.Ioo (-1 / 2 : ℝ) 15, ∀ j : Fin 3,
      HasDerivAt (X j) (engagementDrift (X j s) + engagementInputMatrix (X j s) *ᵥ U j s) s :=
    fun s hs j ↦ hasDerivAt_witnessState lam0 hs j
  have hU_dndi_Ioo : ∀ s ∈ Set.Ioo (-1 / 2 : ℝ) 15, ∀ i : Fin 3,
      U i s = missileDndiRotatedControl A β K (fun j ↦ X j s)
        (fun j ↦ engagementOutputDrift (X j s) + engagementOutputInputMatrix (X j s) *ᵥ U j s)
        (virtualLeaderOutput (-1) 20 s) (virtualLeaderOutputDeriv (-1)) i :=
    fun s hs i ↦ witnessRotatedControl_eq_dndi hA hconn hβ_nonneg hβ_pos lam0 hs i
  have hIcc_sub : Set.Icc (0 : ℝ) 10 ⊆ Set.Ioo (-1 / 2 : ℝ) 15 := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨witnessSpeed, γ, x, z, witnessRange, witnessRangeRate, witnessTangentialAccel, anAcc,
    X, U, hA, hconn, hnot_adj02, hβ_nonneg, by norm_num [β], rfl, rfl, hK_posDef, hK_hurwitz,
    hK_coercive, hlam_inj, hr0, htgo0_0, htgo1_0, htgo2_0, hmean0, hnom0, herr0, ?_⟩
  intro t ht i
  have ht_Ioo : t ∈ Set.Ioo (-1 / 2 : ℝ) 15 := hIcc_sub ht
  have hr_pos : 0 < witnessRange i t := mul_pos (by positivity) (Real.exp_pos _)
  have hw_pos : 0 < witnessTgo i t := lt_trans zero_lt_one (one_lt_witnessTgo ht_Ioo)
  have hV_pos : 0 < witnessSpeed i t := div_pos hr_pos hw_pos
  have hr'_neg : witnessRangeRate i t < 0 := neg_lt_zero.mpr hV_pos
  have htgo_pos : 0 < engagementTimeToGo (X i t) := by
    rw [htgo_eq t ht_Ioo i]
    exact hw_pos
  have hr_d : HasDerivAt (witnessRange i) (witnessRangeRate i t) t :=
    hasDerivAt_witnessRange i ht_Ioo
  have hlam_d : HasDerivAt (lam i) 0 t := hasDerivAt_const t _
  have htraj : IsMissileTrajectoryAt (witnessSpeed i) (γ i) (x i) (z i)
      (witnessTangentialAccel i) (anAcc i) t := by
    rw [isMissileTrajectoryAt_iff]
    have hr_kin : HasDerivAt (witnessRange i)
        (-(witnessSpeed i t * Real.cos (γ i t - lam i t))) t := by
      refine hr_d.congr_deriv ?_
      simp [γ, witnessRangeRate, witnessSpeed]
    have hlam_kin : HasDerivAt (lam i)
        (-(witnessSpeed i t * Real.sin (γ i t - lam i t)) / witnessRange i t) t := by
      refine hlam_d.congr_deriv ?_
      simp [γ]
    obtain ⟨hx_d, hz_d⟩ :=
      cartesian_kinematics_of_polar_engagement (xT := 0) (zT := 2000) hr_kin hlam_kin hr_pos.ne'
    refine ⟨hV_pos.ne', hasDerivAt_witnessSpeed i ht_Ioo, ?_, hx_d, hz_d⟩
    simpa [γ, anAcc] using hlam_d
  have hpol : IsPolarEngagementAt 0 2000 (x i) (z i) (witnessRange i) (lam i) t := by
    rw [isPolarEngagementAt_iff]
    exact ⟨by dsimp [x]; ring, by dsimp [z]; ring⟩
  have hU_rot : U i t =
      engagementControlRot (γ i t - X i t 2) *ᵥ ![witnessTangentialAccel i t, anAcc i t] := by
    have hφ : γ i t - X i t 2 = 0 := sub_self _
    rw [hφ, engagementControlRot_zero, Matrix.one_mulVec]
  have hU_local : U i t = missileDndiRotatedControl A β K (fun j ↦ X j t)
      (fun j ↦ engagementOutputDrift (X j t) + engagementOutputInputMatrix (X j t) *ᵥ U j t)
      (virtualLeaderOutput (-1) 20 t) (virtualLeaderOutputDeriv (-1)) i :=
    hU_dndi_Ioo t ht_Ioo i
  have hU_fleet : U i t = fleetMissileDndiRotatedControl A β K (fun j ↦ X j t)
      (virtualLeaderOutput (-1) 20 t) (virtualLeaderOutputDeriv (-1)) i := by
    obtain ⟨_, _, huniq⟩ := existsUnique_fleet_missileDndiControl (K := K) hA hconn hβ_nonneg
      hβ_pos (hX_ne_Ioo t ht_Ioo) (virtualLeaderOutput (-1) 20 t) (virtualLeaderOutputDeriv (-1))
    have hp1 := huniq
      (fun j ↦ engagementOutputDrift (X j t) + engagementOutputInputMatrix (X j t) *ᵥ U j t,
        fun j ↦ U j t)
      (fun j ↦ ⟨rfl, hU_dndi_Ioo t ht_Ioo j⟩)
    have hp2 := huniq
      (fleetMissileDndiOutputDeriv A β K (fun j ↦ X j t)
          (virtualLeaderOutput (-1) 20 t) (virtualLeaderOutputDeriv (-1)),
        fleetMissileDndiRotatedControl A β K (fun j ↦ X j t)
          (virtualLeaderOutput (-1) 20 t) (virtualLeaderOutputDeriv (-1)))
      (fleetMissileDndiControl_spec hA hconn hβ_nonneg hβ_pos (hX_ne_Ioo t ht_Ioo)
        (virtualLeaderOutput (-1) 20 t) (virtualLeaderOutputDeriv (-1)))
    exact congrFun (congrArg Prod.snd (hp1.trans hp2.symm)) i
  have hbody : ![witnessTangentialAccel i t, anAcc i t] =
      missileDndiBodyAccel A β K (fun j ↦ γ j t) (fun j ↦ X j t)
        (fun j ↦ engagementOutputDrift (X j t) + engagementOutputInputMatrix (X j t) *ᵥ U j t)
        (virtualLeaderOutput (-1) 20 t) (virtualLeaderOutputDeriv (-1)) i := by
    have hφ : γ i t - X i t 2 = 0 := sub_self _
    rw [missileDndiBodyAccel_def, hφ, engagementControlRot_zero, inv_one, Matrix.one_mulVec,
      ← hU_local]
  have herr_deriv := hasDerivAt_missile_consensusTrackingError hA hconn hβ_nonneg hβ_pos
    (hX_ne_Ioo t ht_Ioo) (hX_deriv_Ioo t ht_Ioo) hU_local
  have herr_decay := missile_consensusTrackingError_dotProduct_le_exp_on_Icc (T := 10)
    (by norm_num) hA hconn hβ_nonneg hβ_pos (hK_coercive i)
    (fun s hs ↦ hX_ne_Ioo s (hIcc_sub hs))
    (fun s hs ↦ hX_deriv_Ioo s (hIcc_sub hs))
    (fun s hs ↦ hU_dndi_Ioo s (hIcc_sub hs) i) t ht
  rw [mul_one] at herr_decay
  exact ⟨hV_pos, hr_pos, hr'_neg, htgo_pos, rfl, htraj, hpol, hr_d, hlam_d,
    hX_deriv_Ioo t ht_Ioo i, hU_rot, hU_fleet, hU_local, hbody, herr_deriv, herr_decay⟩

/-- **Concrete three-missile synchronized terminal salvo witness**: three missiles approaching the
stationary target `(0, 2000)` along distinct constant bearings `(π/4, π/2, 3π/4)` on
`Set.Icc (0 : ℝ) 20` satisfy every hypothesis of
`salvo_interception_of_nominal_timeToGo_and_zero_losRate` and achieve simultaneous impact at
`(0, 2000)` at `tf = 20`. -/
theorem three_missile_salvo_interception_witness :
    let lam : Fin 3 → ℝ → ℝ :=
      fun i _ ↦ (![Real.pi / 4, Real.pi / 2, 3 * Real.pi / 4] : Fin 3 → ℝ) i
    let r : Fin 3 → ℝ → ℝ := fun _ t ↦ 100 * (20 - t)
    let r' : Fin 3 → ℝ → ℝ := fun _ _ ↦ -100
    let x : Fin 3 → ℝ → ℝ := fun i t ↦ 0 - r i t * Real.cos (lam i t)
    let z : Fin 3 → ℝ → ℝ := fun i t ↦ 2000 - r i t * Real.sin (lam i t)
    Function.Injective (fun i ↦ lam i 0) ∧
      (∀ i, ContinuousOn (r i) (Set.Icc 0 20)) ∧
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 20, IsPolarEngagementAt 0 2000 (x i) (z i) (r i) (lam i) t) ∧
      (∀ i, ∀ t ∈ Set.Ico (0 : ℝ) 20,
        0 < r i t ∧ r' i t < 0 ∧ HasDerivAt (r i) (r' i t) t ∧
          engagementTimeToGo ![r i t, r' i t, lam i t, 0] = 20 - t) ∧
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 20, HasDerivAt (lam i) 0 t) ∧
      (∀ i, r i 20 = 0 ∧ x i 20 = 0 ∧ z i 20 = 2000) := by
  intro lam r r' x z
  have hlam_inj : Function.Injective (fun i ↦ lam i 0) := by
    intro i j hij
    have hpi : 0 < Real.pi := Real.pi_pos
    fin_cases i <;> fin_cases j <;> dsimp [lam] at hij <;> first | rfl | linarith
  have hr_cont : ∀ i, ContinuousOn (r i) (Set.Icc 0 20) := fun _ ↦
    (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
  have hpol : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 20,
      IsPolarEngagementAt 0 2000 (x i) (z i) (r i) (lam i) t := fun i t _ ↦ by
    rw [isPolarEngagementAt_iff]
    exact ⟨by dsimp [x]; ring, by dsimp [z]; ring⟩
  have hIco : ∀ i, ∀ t ∈ Set.Ico (0 : ℝ) 20,
      0 < r i t ∧ r' i t < 0 ∧ HasDerivAt (r i) (r' i t) t ∧
        engagementTimeToGo ![r i t, r' i t, lam i t, 0] = 20 - t := fun i t ht ↦ by
    have hr_pos : 0 < r i t := by dsimp [r]; linarith [ht.2]
    have hr'_neg : r' i t < 0 := by norm_num [r']
    have hr_d : HasDerivAt (r i) (r' i t) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ 20 - s) (-1) t := by
        simpa using (hasDerivAt_const t (20 : ℝ)).fun_sub (hasDerivAt_id t)
      refine (hsub.const_mul 100).congr_deriv ?_
      norm_num [r']
    have htgo : engagementTimeToGo ![r i t, r' i t, lam i t, 0] = 20 - t := by
      rw [engagementTimeToGo_def]
      dsimp [r, r']
      ring
    exact ⟨hr_pos, hr'_neg, hr_d, htgo⟩
  have hlam_d : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 20, HasDerivAt (lam i) 0 t := fun _ t _ ↦
    hasDerivAt_const t _
  refine ⟨hlam_inj, hr_cont, hpol, hIco, hlam_d, fun i ↦ ?_⟩
  exact (salvo_interception_of_nominal_timeToGo_and_zero_losRate (by norm_num) hr_cont hpol
    hIco hlam_d i).2.2

/-- **General negative-slope three-missile salvo interception witness**: for the non-unit affine
virtual-leader schedule `δ = -1 / 2`, `tgo0 = 20` (yielding `nominalInterceptTime (-1 / 2) 20 = 40`
and quadratic power-law range profile `r(t) = (5 / 4) (40 - t)²`), three missiles approaching
`(0, 2000)` along distinct constant bearings `(π/4, π/2, 3π/4)` satisfy every hypothesis of
`salvo_interception_of_affine_timeToGo_and_zero_losRate` and achieve simultaneous impact at
`(0, 2000)` at `tf = 40`. -/
theorem three_missile_affine_slope_salvo_interception_witness :
    let lam : Fin 3 → ℝ → ℝ :=
      fun i _ ↦ (![Real.pi / 4, Real.pi / 2, 3 * Real.pi / 4] : Fin 3 → ℝ) i
    let r : Fin 3 → ℝ → ℝ := fun _ t ↦ (5 / 4 : ℝ) * (40 - t) ^ 2
    let r' : Fin 3 → ℝ → ℝ := fun _ t ↦ -(5 / 2 : ℝ) * (40 - t)
    let x : Fin 3 → ℝ → ℝ := fun i t ↦ 0 - r i t * Real.cos (lam i t)
    let z : Fin 3 → ℝ → ℝ := fun i t ↦ 2000 - r i t * Real.sin (lam i t)
    nominalInterceptTime (-(1 / 2 : ℝ)) 20 = 40 ∧
      Function.Injective (fun i ↦ lam i 0) ∧
      (∀ i, ContinuousOn (r i) (Set.Icc 0 40)) ∧
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 40, IsPolarEngagementAt 0 2000 (x i) (z i) (r i) (lam i) t) ∧
      (∀ i, ∀ t ∈ Set.Ico (0 : ℝ) 40,
        0 < r i t ∧ r' i t < 0 ∧ HasDerivAt (r i) (r' i t) t ∧
          engagementTimeToGo ![r i t, r' i t, lam i t, 0] = -(1 / 2 : ℝ) * t + 20) ∧
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 40, HasDerivAt (lam i) 0 t) ∧
      (∀ i, r i 40 = 0 ∧ x i 40 = 0 ∧ z i 40 = 2000) := by
  intro lam r r' x z
  have htf_eq : nominalInterceptTime (-(1 / 2 : ℝ)) 20 = 40 := by
    rw [nominalInterceptTime_def]; norm_num
  have hlam_inj : Function.Injective (fun i ↦ lam i 0) := by
    intro i j hij; have hpi : 0 < Real.pi := Real.pi_pos
    fin_cases i <;> fin_cases j <;> dsimp [lam] at hij <;> first | rfl | linarith
  have hr_cont : ∀ i, ContinuousOn (r i) (Set.Icc 0 40) := fun _ ↦
    (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).continuousOn
  have hpol : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 40,
      IsPolarEngagementAt 0 2000 (x i) (z i) (r i) (lam i) t := fun i t _ ↦ by
    rw [isPolarEngagementAt_iff]; exact ⟨by dsimp [x]; ring, by dsimp [z]; ring⟩
  have hIco : ∀ i, ∀ t ∈ Set.Ico (0 : ℝ) 40,
      0 < r i t ∧ r' i t < 0 ∧ HasDerivAt (r i) (r' i t) t ∧
        engagementTimeToGo ![r i t, r' i t, lam i t, 0] = -(1 / 2 : ℝ) * t + 20 := fun i t ht ↦ by
    have hsub_pos : 0 < 40 - t := sub_pos.mpr ht.2
    have hsub : HasDerivAt (fun s : ℝ ↦ 40 - s) (-1) t := by
      simpa using (hasDerivAt_const t (40 : ℝ)).fun_sub (hasDerivAt_id t)
    refine ⟨by dsimp [r]; positivity, by dsimp [r']; linarith,
      ((hsub.pow 2).const_mul (5 / 4 : ℝ)).congr_deriv (by dsimp [r']; ring), ?_⟩
    rw [engagementTimeToGo_def]; dsimp [r, r']
    have hne : 40 - t ≠ 0 := hsub_pos.ne'
    field_simp [hne]; ring
  have hlam_d : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 40, HasDerivAt (lam i) 0 t := fun _ t _ ↦
    hasDerivAt_const t _
  refine ⟨htf_eq, hlam_inj, hr_cont, hpol, hIco, hlam_d, fun i ↦ ?_⟩
  have hres := salvo_interception_of_affine_timeToGo_and_zero_losRate
    (x := x) (z := z) (r := r) (r' := r') (lam := lam) (δ := -(1 / 2 : ℝ)) (tgo0 := 20)
    (by norm_num) (by norm_num) (by simpa only [htf_eq] using hr_cont)
    (by simpa only [htf_eq] using hpol) (by simpa only [htf_eq] using hIco)
    (by simpa only [htf_eq] using hlam_d) i
  simpa only [htf_eq] using hres.2.2

end ConcreteSalvoWitnesses

end Papers.arxiv_2509_18022
