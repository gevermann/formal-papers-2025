module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayanho Biswas, Soumitro Banerjee, Viktor
   Avrutin, Iryna Sushko, "Doubling bifurcations of invariant closed curves in 3D maps",
   arXiv:2509.12943 (v1), https://arxiv.org/abs/2509.12943v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12943.EvenPeriod.CircleModel
public import Papers.arxiv_2509_12943.EvenPeriod.SmoothDiffeo

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Instances.Matrix

/-!
# Attracting Period-8 Orbit and Disproof of the Printed Even-Period Claim

Orbit, period, Jacobian, and hyperbolicity analysis of the global $C^\infty$ 3D diffeomorphism
`loopDoubledEvenCycleMap` (`p = 4`, `2 * p = 8`), culminating in `not_printedEvenPeriodClaim`.

Along the horizontal unit circles at `z = ±1`, `loopDoubledEvenCycleMap` realizes a loop-doubled
pair (`loopDoubledEvenCycleMap_isLoopDoubledPair`). The point `![1, 0, 1]` has minimal period `8`
under `loopDoubledEvenCycleMap`, minimal period `4` under `loopDoubledEvenCycleMap^[2]`, maps after
`4` steps to `![-1, 0, 1] ≠ ![1, 0, 1]`, and is a discrete attracting fixed point of the eighth
iterate with diagonal Jacobian `diag((1/2)^8, (15/16)^8, (1/2)^8)`.

## Main declarations

* `loopDoubledEvenCycleMap_isLoopDoubledPair`: loop-doubled horizontal unit circles at `z = ±1`.
* `loopDoubledEvenCycleMap_minimalPeriod`, `loopDoubledEvenCycleMap_iterate_two_minimalPeriod`,
  `loopDoubledEvenCycleMap_iterate_four`.
* `jacobianMatrix_loopDoubledEvenCycleMap_iterate_eight`,
  `isDiscreteAttractingPt_loopDoubledEvenCycleMap_iterate_eight`.
* `not_printedEvenPeriodClaim`: refutation of `PrintedEvenPeriodClaim`.

## Source correspondence

- Specification: `main.tex`, Section 3.3 (`lines 372–385`).
-/

public section

namespace Papers.arxiv_2509_12943

open Dynamics Function Matrix Metric Set Topology

private noncomputable def cylCircleEquiv (c : ℝ) :
    UnitAddCircle ≃ₜ ({p : Fin 3 → ℝ | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = c} : Set (Fin 3 → ℝ)) :=
  let φ : UnitAddCircle → {p : Fin 3 → ℝ | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = c} := fun t ↦
    ⟨![(unitAddCircleEquivSphere2 t : EuclideanSpace ℝ (Fin 2)) 0,
       (unitAddCircleEquivSphere2 t : EuclideanSpace ℝ (Fin 2)) 1, c], by
      have h := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mpr
        (mem_sphere_zero_iff_norm.mp (unitAddCircleEquivSphere2 t).2)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      exact ⟨by simpa [Real.norm_eq_abs, sq_abs] using h, rfl⟩⟩
  have hcont : Continuous φ := Continuous.subtype_mk (continuous_pi fun i ↦ by
    fin_cases i
    · exact (PiLp.continuous_apply 2 _ 0).comp
        (continuous_subtype_val.comp unitAddCircleEquivSphere2.continuous)
    · exact (PiLp.continuous_apply 2 _ 1).comp
        (continuous_subtype_val.comp unitAddCircleEquivSphere2.continuous)
    · exact continuous_const) _
  have hbij : Bijective φ := ⟨fun a b hab ↦ unitAddCircleEquivSphere2.injective (Subtype.ext
    (PiLp.ext fun k ↦ by
      fin_cases k
      · exact congrArg (fun x : {p : Fin 3 → ℝ | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = c} ↦ x.1 0) hab
      · exact congrArg (fun x : {p : Fin 3 → ℝ | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = c} ↦ x.1 1) hab)),
    fun ⟨p, hp1, hp2⟩ ↦ by
      have hm : (!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)) ∈
          sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow]
        simpa [Real.norm_eq_abs, sq_abs] using hp1
      refine ⟨unitAddCircleEquivSphere2.symm ⟨!₂[p 0, p 1], hm⟩, Subtype.ext ?_⟩
      ext i; fin_cases i
      · exact congrArg (fun u : Sphere1 ↦ (u : EuclideanSpace ℝ (Fin 2)) 0)
          (unitAddCircleEquivSphere2.apply_symm_apply ⟨!₂[p 0, p 1], hm⟩)
      · exact congrArg (fun u : Sphere1 ↦ (u : EuclideanSpace ℝ (Fin 2)) 1)
          (unitAddCircleEquivSphere2.apply_symm_apply ⟨!₂[p 0, p 1], hm⟩)
      · exact hp2.symm⟩
  hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hbij)

private lemma loopDoubledEvenCycleMap_normSq_xy (p : Fin 3 → ℝ) :
    loopDoubledEvenCycleMap p 0 ^ 2 + loopDoubledEvenCycleMap p 1 ^ 2 =
      (radPolyMap (Real.sqrt (p 0 ^ 2 + p 1 ^ 2))) ^ 2 := by
  rw [loopDoubledEvenCycleMap_eq_comp, Function.comp_apply]; set q := radialTwistPhaseMap p
  have hrot : rotPi4FlipZ q 0 ^ 2 + rotPi4FlipZ q 1 ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
    set w := (q 0 : ℂ) + (q 1 : ℂ) * Complex.I
    have hw' : rotPi4FlipZ q 0 = (zeta8 * w).re ∧ rotPi4FlipZ q 1 = (zeta8 * w).im := by
      rw [rotPi4FlipZ_def, ← zeta8_def]; exact ⟨rfl, rfl⟩
    rw [hw'.1, hw'.2, ← Complex.normSq_add_mul_I, Complex.re_add_im, Complex.normSq_mul,
      zeta8_normSq, one_mul, Complex.normSq_add_mul_I]
  have heq : q 0 ^ 2 + q 1 ^ 2 =
      Complex.normSq (planarTwist ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)) := by
    dsimp only [q]; rw [radialTwistPhaseMap_def]; dsimp only
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Complex.normSq_add_mul_I, Complex.re_add_im, planarTwist_def]
    simp [Complex.normSq_add_mul_I, twistBeta_def, neg_div]
  rw [hrot, heq, Complex.normSq_eq_norm_sq, planarTwist_norm]; congr 2
  rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]

/-- `loopDoubledEvenCycleMap` exhibits a loop-doubled pair of disjoint horizontal unit circles
at `z = 1` and `z = -1`. -/
theorem loopDoubledEvenCycleMap_isLoopDoubledPair :
    IsLoopDoubledPair loopDoubledEvenCycleMap
      {p : Fin 3 → ℝ | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 1}
      {p : Fin 3 → ℝ | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = -1} := by
  have himg : ∀ s : ℝ, s = 1 ∨ s = -1 →
      loopDoubledEvenCycleMap '' {p : Fin 3 → ℝ | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = s} =
        {p : Fin 3 → ℝ | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = -s} := fun s hs ↦ by
    ext q; constructor
    · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩; refine ⟨?_, ?_⟩
      · rw [loopDoubledEvenCycleMap_normSq_xy, hp1, Real.sqrt_one, radPolyMap_def]; norm_num
      · rw [loopDoubledEvenCycleMap_def]; dsimp only; rw [hp2]
        rcases hs with rfl | rfl <;> norm_num
    · rintro ⟨hq1, hq2⟩; obtain ⟨p, rfl⟩ := bijective_loopDoubledEvenCycleMap.2 q
      refine ⟨p, ⟨?_, ?_⟩, rfl⟩
      · have hnorm : (radPolyMap (Real.sqrt (p 0 ^ 2 + p 1 ^ 2))) ^ 2 = 1 := by
          rw [← loopDoubledEvenCycleMap_normSq_xy p, hq1]
        have hr_nn : 0 ≤ radPolyMap (Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) := by
          rw [show (0 : ℝ) = radPolyMap 0 by rw [radPolyMap_def]; norm_num]
          exact radPolyMap_strictMono.monotone (Real.sqrt_nonneg _)
        have hrad1 : radPolyMap (Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) = radPolyMap 1 := by
          have h1 : radPolyMap 1 = 1 := by rw [radPolyMap_def]; norm_num
          nlinarith [sq_eq_one_iff.mp hnorm]
        have hsq := congrArg (· ^ 2) (radPolyMap_strictMono.injective hrad1)
        rwa [Real.sq_sqrt (by positivity), one_pow] at hsq
      · have hzp : -(radPolyMap (p 2)) = -s := by
          simpa [loopDoubledEvenCycleMap_def, radPolyMap_def] using hq2
        have hz_id : radPolyMap s = s := by
          rw [radPolyMap_def]; rcases hs with rfl | rfl <;> norm_num
        exact radPolyMap_strictMono.injective (by linarith)
  have h01 := himg 1 (Or.inl rfl)
  have h10 : loopDoubledEvenCycleMap '' {p : Fin 3 → ℝ | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = -1} =
      {p : Fin 3 → ℝ | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 1} := by simpa using himg (-1) (Or.inr rfl)
  have hcomp (s : Set (Fin 3 → ℝ)) : loopDoubledEvenCycleMap^[2] '' s =
      loopDoubledEvenCycleMap '' (loopDoubledEvenCycleMap '' s) := Set.image_comp _ _ _
  rw [isLoopDoubledPair_iff, isInvariantClosedCurve_iff, isInvariantClosedCurve_iff]
  refine ⟨disjoint_left.mpr fun p h0 h1 ↦ by linarith [h0.2, h1.2],
    ⟨⟨cylCircleEquiv 1⟩, by rw [hcomp, h01, h10]⟩,
    ⟨⟨cylCircleEquiv (-1)⟩, by rw [hcomp, h10, h01]⟩, h01, h10⟩

private lemma radialTwistPhaseMap_fix_orbit : radialTwistPhaseMap ![1, 0, 1] = ![1, 0, 1] := by
  rw [radialTwistPhaseMap_def]; have hbeta : twistBeta 1 0 = 0 := by simp [twistBeta_def]
  ext i; fin_cases i <;> simp [hbeta] <;> norm_num

private lemma rotPi4FlipZ_iterate (k : ℕ) (p : Fin 3 → ℝ) :
    rotPi4FlipZ^[k] p =
      let w : ℂ := zeta8 ^ k * ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)
      ![w.re, w.im, (-1 : ℝ) ^ k * p 2] := by
  induction k with
  | zero => ext i; fin_cases i <;> simp
  | succ k ih =>
    rw [iterate_succ_apply', ih, rotPi4FlipZ_def]; dsimp only
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.re_add_im]
    ext i; fin_cases i <;> simp [zeta8_def, pow_succ', mul_assoc]

private lemma commute_iterate_comp {α : Type*} {f g : α → α} (h : Function.Commute f g) (k : ℕ) :
    (f ∘ g)^[k] = f^[k] ∘ g^[k] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext x; rw [iterate_succ_apply', ih, Function.comp_apply, Function.comp_apply,
      show g (f^[k] (g^[k] x)) = f^[k] (g (g^[k] x)) from
        (Function.Commute.iterate_right h.symm k) _,
      ← iterate_succ_apply' f k, ← iterate_succ_apply' g k, Function.comp_apply]

private lemma loopDoubledEvenCycleMap_iterate_orbit (k : ℕ) :
    loopDoubledEvenCycleMap^[k] ![1, 0, 1] = rotPi4FlipZ^[k] ![1, 0, 1] := by
  rw [loopDoubledEvenCycleMap_eq_comp, commute_iterate_comp commute_rotPi4FlipZ_radialTwistPhaseMap,
    Function.comp_apply]
  have hfix : radialTwistPhaseMap^[k] ![1, 0, 1] = ![1, 0, 1] := by
    induction k with
    | zero => rfl | succ k ih => rw [iterate_succ_apply', ih, radialTwistPhaseMap_fix_orbit]
  rw [hfix]

/-- At `![1, 0, 1]`, `loopDoubledEvenCycleMap` has minimal period `8`. -/
theorem loopDoubledEvenCycleMap_minimalPeriod :
    minimalPeriod loopDoubledEvenCycleMap ![1, 0, 1] = 8 := by
  have hper : IsPeriodicPt loopDoubledEvenCycleMap 8 ![1, 0, 1] := by
    rw [IsPeriodicPt, IsFixedPt, loopDoubledEvenCycleMap_iterate_orbit, rotPi4FlipZ_iterate]
    simp [zeta8_pow_eight]; norm_num
  refine (hper.minimalPeriod_le (by norm_num)).antisymm (not_lt.mp fun hlt ↦ ?_)
  have hm_pos := hper.minimalPeriod_pos (by norm_num)
  have hm_fix := isPeriodicPt_minimalPeriod loopDoubledEvenCycleMap ![1, 0, 1]
  rw [IsPeriodicPt, IsFixedPt, loopDoubledEvenCycleMap_iterate_orbit, rotPi4FlipZ_iterate] at hm_fix
  have h0 := congrFun hm_fix 0; have h1 := congrFun hm_fix 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_one, Complex.ofReal_zero,
    zero_mul, add_zero, mul_one] at h0 h1
  exact zeta8_pow_ne_one hm_pos hlt (Complex.ext h0 h1)

/-- At `![1, 0, 1]`, `loopDoubledEvenCycleMap^[2]` has minimal period `4`. -/
theorem loopDoubledEvenCycleMap_iterate_two_minimalPeriod :
    minimalPeriod (loopDoubledEvenCycleMap^[2]) ![1, 0, 1] = 4 := by
  rw [minimalPeriod_iterate_eq_div_gcd (by norm_num), loopDoubledEvenCycleMap_minimalPeriod]
  norm_num

/-- `(loopDoubledEvenCycleMap^[4]) ![1, 0, 1] = ![-1, 0, 1]`. -/
theorem loopDoubledEvenCycleMap_iterate_four :
    loopDoubledEvenCycleMap^[4] ![1, 0, 1] = ![-1, 0, 1] := by
  rw [loopDoubledEvenCycleMap_iterate_orbit, rotPi4FlipZ_iterate]; simp [zeta8_pow_four]; norm_num

private lemma jacobianMatrix_radialTwistPhaseMap_at_orbit :
    HasFDerivAt radialTwistPhaseMap
      (Matrix.toLin' (Matrix.diagonal ![1 / 2, 15 / 16, 1 / 2])).toContinuousLinearMap
      ![1, 0, 1] := by
  let x₀ : Fin 3 → ℝ := ![1, 0, 1]
  let π₀ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let π₁ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  let π₂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  have hu : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 0 ^ 2 + q 1 ^ 2) (2 • π₀) x₀ :=
    (((π₀.hasFDerivAt (x := x₀)).pow 2).add ((π₁.hasFDerivAt (x := x₀)).pow 2)).congr_fderiv
      (by ext v; simp [π₀, π₁, x₀])
  have hs : HasFDerivAt (fun q : Fin 3 → ℝ ↦ 1 / 2 + 1 / (1 + (q 0 ^ 2 + q 1 ^ 2)))
      ((-1 / 2 : ℝ) • π₀) x₀ := by
    have hinv_aux : HasFDerivAt (fun q : Fin 3 → ℝ ↦ (1 + (q 0 ^ 2 + q 1 ^ 2))⁻¹)
        ((-1 / 2 : ℝ) • π₀) x₀ :=
      ((hasDerivAt_inv (by norm_num [x₀] : 1 + (x₀ 0 ^ 2 + x₀ 1 ^ 2) ≠ 0)).hasFDerivAt.comp x₀
        ((hasFDerivAt_const (1 : ℝ) x₀).add hu)).congr_fderiv (by ext v; simp [x₀, π₀]; ring)
    have hinv : HasFDerivAt (fun q : Fin 3 → ℝ ↦ 1 / (1 + (q 0 ^ 2 + q 1 ^ 2)))
        ((-1 / 2 : ℝ) • π₀) x₀ := by simp_rw [one_div]; exact hinv_aux
    exact ((hasFDerivAt_const (1 / 2 : ℝ) x₀).add hinv).congr_fderiv (by ext v; simp)
  have hw : HasFDerivAt (fun q : Fin 3 → ℝ ↦ (q 0 : ℂ) + (q 1 : ℂ) * Complex.I)
      (Complex.ofRealCLM.comp π₀ +
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I).comp π₁) x₀ :=
    (Complex.ofRealCLM.hasFDerivAt.comp x₀ π₀.hasFDerivAt).add
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I).hasFDerivAt.comp x₀
        π₁.hasFDerivAt)
  have hw8 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I) ^ 8)
      ((8 : ℂ) • (Complex.ofRealCLM.comp π₀ +
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I).comp π₁)) x₀ :=
    (hw.pow 8).congr_fderiv (by ext v; simp [x₀])
  have him8 : HasFDerivAt (fun q : Fin 3 → ℝ ↦
      (1 / 64 : ℝ) * (((q 0 : ℂ) + (q 1 : ℂ) * Complex.I) ^ 8).im) ((1 / 8 : ℝ) • π₁) x₀ :=
    ((Complex.imCLM.hasFDerivAt.comp x₀ hw8).const_mul (1 / 64 : ℝ)).congr_fderiv
      (by ext v; simp [π₁]; ring)
  have hu4 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ (q 0 ^ 2 + q 1 ^ 2) ^ 4) (8 • π₀) x₀ :=
    (hu.pow 4).congr_fderiv (by ext v; simp [x₀]; ring)
  have hden : HasFDerivAt (fun q : Fin 3 → ℝ ↦ 1 + (q 0 ^ 2 + q 1 ^ 2) ^ 4) (8 • π₀) x₀ :=
    ((hasFDerivAt_const (1 : ℝ) x₀).add hu4).congr_fderiv (by ext v; simp)
  have hden_ne : 1 + (x₀ 0 ^ 2 + x₀ 1 ^ 2) ^ 4 ≠ 0 := by norm_num [x₀]
  have hβ : HasFDerivAt (fun q : Fin 3 → ℝ ↦ twistBeta (q 0) (q 1)) ((1 / 16 : ℝ) • π₁) x₀ :=
    ((him8.mul ((hasDerivAt_inv hden_ne).hasFDerivAt.comp x₀ hden)).congr_fderiv
      (by ext v; simp [x₀, π₀, π₁]; ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by dsimp only; rw [twistBeta_def, div_eq_mul_inv]; rfl)
  have hexp : HasFDerivAt (fun q : Fin 3 → ℝ ↦
      Complex.exp (-((twistBeta (q 0) (q 1) : ℝ) : ℂ) * Complex.I))
      ((-((1 / 16 : ℝ) : ℂ) * Complex.I) • (Complex.ofRealCLM.comp π₁)) x₀ :=
    ((Complex.ofRealCLM.hasFDerivAt.comp x₀ hβ).neg.mul_const Complex.I).cexp.congr_fderiv
      (by ext v; simp [x₀, twistBeta_def, π₁]; ring)
  have hxy : HasFDerivAt (fun q : Fin 3 → ℝ ↦
      ((1 / 2 + 1 / (1 + (q 0 ^ 2 + q 1 ^ 2)) : ℝ) : ℂ) *
        Complex.exp (-((twistBeta (q 0) (q 1) : ℝ) : ℂ) * Complex.I) *
          ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I))
      ((1 / 2 : ℝ) • (Complex.ofRealCLM.comp π₀) +
        (15 / 16 : ℝ) • ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I).comp π₁)) x₀ :=
    (((Complex.ofRealCLM.hasFDerivAt.comp x₀ hs).mul hexp).mul hw).congr_fderiv
      (by ext v; simp [x₀, twistBeta_def, π₀, π₁]; ring)
  have hz : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 2 / 2 + q 2 / (1 + q 2 ^ 2))
      ((1 / 2 : ℝ) • π₂) x₀ := by
    have hz' : HasFDerivAt (radPolyMap ∘ π₂) ((1 / 2 : ℝ) • π₂) x₀ :=
      ((radPolyMap_hasDerivAt (x₀ 2)).hasFDerivAt.comp x₀ π₂.hasFDerivAt).congr_fderiv
        (by ext v; simp [x₀, π₂]; ring)
    exact hz'.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ (radPolyMap_def (q 2)).symm)
  let L : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ :=
    (Matrix.toLin' (Matrix.diagonal ![1 / 2, 15 / 16, 1 / 2])).toContinuousLinearMap
  have hpi : ∀ i : Fin 3, HasFDerivAt (fun q : Fin 3 → ℝ ↦ radialTwistPhaseMap q i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp L) x₀ := fun i ↦ by
    fin_cases i
    · exact ((Complex.reCLM.hasFDerivAt.comp x₀ hxy).congr_fderiv
        (by ext v; simp [L, π₀, π₁, Matrix.toLin'_apply, Matrix.mulVec_diagonal])
        ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ by dsimp only; rw [radialTwistPhaseMap_def]; rfl)
    · exact ((Complex.imCLM.hasFDerivAt.comp x₀ hxy).congr_fderiv
        (by ext v; simp [L, π₀, π₁, Matrix.toLin'_apply, Matrix.mulVec_diagonal])
        ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ by dsimp only; rw [radialTwistPhaseMap_def]; rfl)
    · exact (hz.congr_fderiv
        (by ext v; simp [L, π₂, Matrix.toLin'_apply, Matrix.mulVec_diagonal])
        ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ by dsimp only; rw [radialTwistPhaseMap_def]; rfl)
  exact (hasFDerivAt_pi.mpr hpi).congr_fderiv (by ext v i; rfl)

/-- `jacobianMatrix (loopDoubledEvenCycleMap^[8]) ![1, 0, 1]` is
`diag((1/2)^8, (15/16)^8, (1/2)^8)`. -/
theorem jacobianMatrix_loopDoubledEvenCycleMap_iterate_eight :
    jacobianMatrix (loopDoubledEvenCycleMap^[8]) ![1, 0, 1] =
      Matrix.diagonal ![(1 / 2 : ℝ) ^ 8, (15 / 16 : ℝ) ^ 8, (1 / 2 : ℝ) ^ 8] := by
  have heq : loopDoubledEvenCycleMap^[8] = radialTwistPhaseMap^[8] := by
    ext p i; rw [loopDoubledEvenCycleMap_eq_comp,
      commute_iterate_comp commute_rotPi4FlipZ_radialTwistPhaseMap, Function.comp_apply,
      rotPi4FlipZ_iterate]
    fin_cases i <;> simp [zeta8_pow_eight]; norm_num
  rw [heq]
  have hfix : ∀ n : ℕ, radialTwistPhaseMap^[n] ![1, 0, 1] = ![1, 0, 1] := fun n ↦ by
    induction n with
    | zero => rfl | succ m hm => rw [iterate_succ_apply', hm, radialTwistPhaseMap_fix_orbit]
  let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1 / 2, 15 / 16, 1 / 2]
  have hiter : ∀ k : ℕ, HasFDerivAt (radialTwistPhaseMap^[k])
      (Matrix.toLin' (J ^ k)).toContinuousLinearMap ![1, 0, 1] := fun k ↦ by
    induction k with
    | zero => exact (hasFDerivAt_id (![1, 0, 1] : Fin 3 → ℝ)).congr_fderiv (by ext v i; simp)
    | succ k ih =>
      have hc := HasFDerivAt.comp (![1, 0, 1] : Fin 3 → ℝ)
        (hfix k ▸ jacobianMatrix_radialTwistPhaseMap_at_orbit) ih
      rw [show radialTwistPhaseMap ∘ radialTwistPhaseMap^[k] = radialTwistPhaseMap^[k + 1] from
        funext fun x ↦ (iterate_succ_apply' radialTwistPhaseMap k x).symm] at hc
      exact hc.congr_fderiv (by ext v i; simp [pow_succ', J, Matrix.toLin'_apply])
  rw [jacobianMatrix_eq_of_hasFDerivAt (hiter 8)]; dsimp only [J]; rw [Matrix.diagonal_pow]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `![1, 0, 1]` is an attracting fixed point of `loopDoubledEvenCycleMap^[8]`. -/
theorem isDiscreteAttractingPt_loopDoubledEvenCycleMap_iterate_eight :
    IsDiscreteAttractingPt (loopDoubledEvenCycleMap^[8]) ![1, 0, 1] := by
  have hfix : IsFixedPt (loopDoubledEvenCycleMap^[8]) ![1, 0, 1] := by
    rw [IsFixedPt, loopDoubledEvenCycleMap_iterate_orbit, rotPi4FlipZ_iterate]
    simp [zeta8_pow_eight]; norm_num
  have hdiff : DifferentiableAt ℝ (loopDoubledEvenCycleMap^[8]) ![1, 0, 1] := by
    have hcomp : ∀ k : ℕ, DifferentiableAt ℝ (loopDoubledEvenCycleMap^[k]) ![1, 0, 1] := fun k ↦ by
      induction k with
      | zero => exact differentiableAt_id
      | succ k ih =>
        rw [show loopDoubledEvenCycleMap^[k + 1] = loopDoubledEvenCycleMap ∘
          loopDoubledEvenCycleMap^[k] from funext fun x ↦ iterate_succ_apply' _ k x]
        exact (contDiff_loopDoubledEvenCycleMap.differentiable (by simp) _).comp _ ih
    exact hcomp 8
  refine ⟨hfix, hdiff, fun z hz ↦ ?_⟩
  rw [complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix,
    jacobianMatrix_loopDoubledEvenCycleMap_iterate_eight,
    mem_complexifiedSpectrum_toLin'_diagonal_iff] at hz
  obtain ⟨i, rfl⟩ := hz; fin_cases i <;> norm_num

/-- **Disproof of the printed even-period claim (`not_printedEvenPeriodClaim`)**. -/
theorem not_printedEvenPeriodClaim : ¬ PrintedEvenPeriodClaim := by
  rw [printedEvenPeriodClaim_iff]
  intro hclaim
  have h4 := hclaim 4 (by decide) (by norm_num) loopDoubledEvenCycleMap
    {p : Fin 3 → ℝ | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 1}
    {p : Fin 3 → ℝ | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = -1}
    ![1, 0, 1] contDiff_loopDoubledEvenCycleMap bijective_loopDoubledEvenCycleMap
    exists_smooth_inverse_loopDoubledEvenCycleMap loopDoubledEvenCycleMap_isLoopDoubledPair
    (by norm_num) isDiscreteAttractingPt_loopDoubledEvenCycleMap_iterate_eight
    loopDoubledEvenCycleMap_minimalPeriod loopDoubledEvenCycleMap_iterate_two_minimalPeriod
  rw [loopDoubledEvenCycleMap_iterate_four] at h4; norm_num at h4

end Papers.arxiv_2509_12943
