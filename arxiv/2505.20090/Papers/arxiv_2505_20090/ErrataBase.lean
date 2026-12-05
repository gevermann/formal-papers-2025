module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Göbel, Dario Dennstädt, Lukas Lanza,
   Karl Worthmann, Thomas Berger, Tobias Damm, "On Model Predictive Funnel Control with
   Equilibrium Endpoint Constraints", arXiv:2505.20090, https://arxiv.org/abs/2505.20090.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20090.MPFC

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Shared Base Constructions for Errata Counterexamples

Shared 1D Euclidean-space helpers, `negInputSystem` (`f(y, u) = -u`), the piecewise-linear
surjective Nussbaum function `sawtoothN`, tent-integral / log-sqrt gluing utilities, and the
parameter sequences `(cEven, cOdd, ηSeq, LE, LO, ...)` used in Counterexamples 1 and 2 under
standard Lean axioms.
-/

namespace Papers.arxiv_2505_20090

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped InnerProductSpace Topology

public section

section OneDimHelpers

/-- Embed a scalar `x : ℝ` into `StateVec 1`. -/
noncomputable def vec1 (x : ℝ) : StateVec 1 :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ x)

/-- Coordinate evaluation of `vec1`. -/
@[simp]
theorem vec1_apply (x : ℝ) (i : Fin 1) : vec1 x i = x := by rfl

/-- Any vector in `StateVec 1` equals `vec1` of its 0th coordinate. -/
theorem vec1_eq_self (v : StateVec 1) : v = vec1 (v 0) := by
  ext i; fin_cases i; exact (vec1_apply (v 0) 0).symm

/-- Euclidean norm of `vec1 x` equals `|x|`. -/
theorem norm_vec1 (x : ℝ) : ‖vec1 x‖ = |x| := by
  rw [PiLp.norm_eq_of_L2]; simp [vec1_apply, Real.sqrt_sq_eq_abs]

/-- Real inner product of `vec1 x` and `vec1 y` equals `x * y`. -/
theorem inner_vec1 (x y : ℝ) : inner ℝ (vec1 x) (vec1 y) = x * y := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, vec1_apply, mul_comm]

/-- `vec1 : ℝ → StateVec 1` is continuous. -/
theorem continuous_vec1 : Continuous vec1 := by
  have heq : vec1 = fun x : ℝ ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ x) := rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ continuous_id)

/-- Vector derivative of `t ↦ vec1 (g t)` from scalar derivative `HasDerivAt g g' x`. -/
theorem hasDerivAt_vec1 {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ vec1 (g t)) (vec1 g') x := by
  have h1 : (fun t ↦ vec1 (g t)) = fun t ↦ g t • vec1 1 := by ext t i; simp [vec1_apply]
  have h2 : vec1 g' = g' • vec1 1 := by ext i; simp [vec1_apply]
  rw [h1, h2]; exact hg.smul_const (vec1 1)

/-- For `Q = 1` and `R = 0` on `StateVec 1`, `stageCost 1 0 y u = (y 0) ^ 2`. -/
theorem stageCost_one_zero (y u : StateVec 1) :
    stageCost (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 y u = (y 0) ^ 2 := by
  rw [stageCost_apply]
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin y = y := by
    simp [Matrix.toEuclideanLin]
  have h0 : (0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin u = 0 := by simp
  rw [h1, h0, inner_zero_right, add_zero]
  conv_lhs => rw [vec1_eq_self y]
  rw [inner_vec1, sq]

/-- The `1 × 1` identity matrix is positive definite. -/
theorem posDef_one_fin1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  refine ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
  have hx0 : x 0 ≠ 0 := fun h ↦ hx (Finsupp.ext fun i ↦ by fin_cases i; exact h)
  simpa [Finsupp.sum_fintype, dotProduct, Matrix.mulVec] using mul_self_pos.mpr hx0

/-- Derivative of `s ↦ (max 0 (s - a)) ^ 2` everywhere on `ℝ`. -/
theorem hasDerivAt_max_zero_sq (a : ℝ) :
    ∀ t : ℝ, HasDerivAt (fun s ↦ (max 0 (s - a)) ^ 2) (2 * max 0 (t - a)) t := by
  intro t; rcases lt_trichotomy t a with hlt | rfl | hgt
  · have hev : (fun s ↦ (max 0 (s - a)) ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds hlt] with s hs
      rw [max_eq_left (sub_nonpos.mpr hs.le), sq, mul_zero]
    rw [max_eq_left (sub_nonpos.mpr hlt.le), mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · have hL : HasDerivWithinAt (fun s ↦ (max 0 (s - t)) ^ 2) 0 (Iic t) t :=
      (hasDerivWithinAt_const t (Iic t) (0 : ℝ)).congr
        (fun s hs ↦ by rw [max_eq_left (sub_nonpos.mpr hs), sq, mul_zero]) (by simp)
    have hR : HasDerivWithinAt (fun s ↦ (max 0 (s - t)) ^ 2) 0 (Ici t) t := by
      have hd0 : HasDerivAt (fun s : ℝ ↦ (s - t) ^ 2) 0 t := by
        convert (by simpa [sub_self] using ((hasDerivAt_id t).sub_const t).pow 2) using 1
      exact hd0.hasDerivWithinAt.congr
        (fun s hs ↦ by rw [max_eq_right (sub_nonneg.mpr hs)]) (by simp)
    have hu := hL.union hR; rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
    simpa [sub_self] using hu
  · have hev : (fun s ↦ (max 0 (s - a)) ^ 2) =ᶠ[𝓝 t] fun s ↦ (s - a) ^ 2 := by
      filter_upwards [eventually_gt_nhds hgt] with s hs
      rw [max_eq_right (sub_nonneg.mpr hs.le)]
    have hd0 : HasDerivAt (fun s : ℝ ↦ (s - a) ^ 2) (2 * (t - a)) t := by
      convert (by simpa using ((hasDerivAt_id t).sub_const a).pow 2) using 1
    rw [max_eq_right (sub_nonneg.mpr hgt.le)]; exact hd0.congr_of_eventuallyEq hev

end OneDimHelpers

section Counterexample2Base

/-- Linear integrator system `f(y, u) = -u` on `ℝ¹`, belonging to class `𝒮` and satisfying
`UniqueZeroContinuation`. -/
def negInputSystem (zu : StateVec 1 × StateVec 1) : StateVec 1 := -zu.2

/-- Coordinate evaluation of `negInputSystem`. -/
@[simp]
theorem negInputSystem_apply (zu : StateVec 1 × StateVec 1) (i : Fin 1) :
    negInputSystem zu i = -zu.2 i := by
  simp [negInputSystem]

/-- `negInputSystem` satisfies `InSystemClassS` (with `ν = 1 / 2`). -/
theorem inSystemClassS_negInputSystem : InSystemClassS negInputSystem := by
  rw [inSystemClassS_iff, highGainProperty_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have heq : negInputSystem = fun p : StateVec 1 × StateVec 1 ↦ -p.2 := rfl
    rw [heq]; exact continuous_snd.neg
  · refine ⟨1 / 2, by norm_num, by norm_num, fun K _ M ↦ ?_⟩
    refine ⟨max (4 * M) 0, fun z _ v hv_lo _ ↦ ?_⟩
    have hneg : negInputSystem (z, -(max (4 * M) 0 • v)) = max (4 * M) 0 • v := by
      simp [negInputSystem]
    rw [hneg, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hv_sq : (1 / 4 : ℝ) ≤ ‖v‖ ^ 2 := by nlinarith
    have hm1 : 0 ≤ max (4 * M) 0 := le_max_right _ _
    have hm2 : 4 * M ≤ max (4 * M) 0 := le_max_left _ _
    nlinarith
  · simp [negInputSystem]

/-- `negInputSystem` satisfies `UniqueZeroContinuation`. -/
theorem uniqueZeroContinuation_negInputSystem : UniqueZeroContinuation negInputSystem := by
  rw [uniqueZeroContinuation_iff]
  intro a b y _ hsol hy0 t ht
  rw [isCaratheodorySolOn_iff] at hsol
  have heq := hsol.2.2 t ht
  have hzero : (fun s : ℝ ↦ negInputSystem (y s, 0)) = fun _ ↦ (0 : StateVec 1) := by
    ext s i; simp [negInputSystem]
  rw [hzero, intervalIntegral.integral_zero, add_zero] at heq
  rw [heq, hy0]

/-- Sawtooth block amplitude `1000 * 16 ^ n` on block `[4n, 4n + 4]`. -/
noncomputable def sawAmp (n : ℕ) : ℝ := 1000 * (16 : ℝ) ^ n

/-- Evaluation formula for `sawAmp`. -/
theorem sawAmp_apply (n : ℕ) : sawAmp n = 1000 * (16 : ℝ) ^ n := by rfl

/-- `sawAmp n` is strictly positive for all `n`. -/
theorem sawAmp_pos (n : ℕ) : 0 < sawAmp n := by dsimp only [sawAmp]; positivity

private def sawUnit (u : ℝ) : ℝ :=
  max 0 (1 - |u - 1|) - max 0 (1 - |u - 3|)

private lemma continuous_sawUnit : Continuous sawUnit :=
  (continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)).sub
    (continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs))

private lemma sawUnit_eq_zero_of_le_zero {u : ℝ} (hu : u ≤ 0) : sawUnit u = 0 := by
  dsimp only [sawUnit]
  rw [show |u - 1| = 1 - u by rw [abs_of_nonpos (by linarith)]; ring,
    show |u - 3| = 3 - u by rw [abs_of_nonpos (by linarith)]; ring,
    max_eq_left (by linarith : 1 - (1 - u) ≤ 0),
    max_eq_left (by linarith : 1 - (3 - u) ≤ 0), sub_zero]

private lemma sawUnit_eq_zero_of_ge_four {u : ℝ} (hu : 4 ≤ u) : sawUnit u = 0 := by
  dsimp only [sawUnit]
  rw [abs_of_nonneg (by linarith : 0 ≤ u - 1), abs_of_nonneg (by linarith : 0 ≤ u - 3),
    max_eq_left (by linarith : 1 - (u - 1) ≤ 0),
    max_eq_left (by linarith : 1 - (u - 3) ≤ 0), sub_zero]

private lemma sawUnit_leg1 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : sawUnit u = u := by
  dsimp only [sawUnit]
  rw [show |u - 1| = 1 - u by rw [abs_of_nonpos (by linarith)]; ring,
    show |u - 3| = 3 - u by rw [abs_of_nonpos (by linarith)]; ring,
    max_eq_right (by linarith : 0 ≤ 1 - (1 - u)),
    max_eq_left (by linarith : 1 - (3 - u) ≤ 0)]
  ring

private lemma sawUnit_leg2 {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) : sawUnit u = 2 - u := by
  dsimp only [sawUnit]
  rw [abs_of_nonneg (by linarith : 0 ≤ u - 1),
    show |u - 3| = 3 - u by rw [abs_of_nonpos (by linarith)]; ring,
    max_eq_right (by linarith : 0 ≤ 1 - (u - 1)),
    max_eq_left (by linarith : 1 - (3 - u) ≤ 0)]
  ring

private lemma sawUnit_leg3 {u : ℝ} (hu2 : 2 ≤ u) (hu3 : u ≤ 3) : sawUnit u = -(u - 2) := by
  dsimp only [sawUnit]
  rw [abs_of_nonneg (by linarith : 0 ≤ u - 1),
    show |u - 3| = 3 - u by rw [abs_of_nonpos (by linarith)]; ring,
    max_eq_left (by linarith : 1 - (u - 1) ≤ 0),
    max_eq_right (by linarith : 0 ≤ 1 - (3 - u))]
  ring

private lemma sawUnit_leg4 {u : ℝ} (hu3 : 3 ≤ u) (hu4 : u ≤ 4) : sawUnit u = -(4 - u) := by
  dsimp only [sawUnit]
  rw [abs_of_nonneg (by linarith : 0 ≤ u - 1), abs_of_nonneg (by linarith : 0 ≤ u - 3),
    max_eq_left (by linarith : 1 - (u - 1) ≤ 0),
    max_eq_right (by linarith : 0 ≤ 1 - (u - 3))]
  ring

/-- Piecewise-linear sawtooth Nussbaum function on `[0, ∞)` with period `4` and exponentially
growing amplitude `1000 * 16 ^ n` on `[4n, 4n + 4]`. -/
noncomputable def sawtoothN (s : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (Nat.floor (max s 0 / 4) + 1), sawAmp n * sawUnit (s - 4 * (n : ℝ))

private lemma sawtoothN_eq_sum_of_lt {s : ℝ} {M : ℕ} (hM : 0 < M) (hs : s < 4 * (M : ℝ)) :
    sawtoothN s = ∑ n ∈ Finset.range M, sawAmp n * sawUnit (s - 4 * (n : ℝ)) := by
  let K : ℕ := Nat.floor (max s 0 / 4) + 1
  have hKM : K ≤ M := by
    by_cases hs0 : s ≤ 0
    · have : Nat.floor (max s 0 / 4) = 0 := by rw [max_eq_right hs0, zero_div, Nat.floor_zero]
      dsimp only [K]; omega
    · push Not at hs0
      have hfl : Nat.floor (max s 0 / 4) < M :=
        (Nat.floor_lt (by positivity)).mpr (by rw [max_eq_left hs0.le]; linarith)
      dsimp only [K]; omega
  rw [sawtoothN, ← Finset.sum_subset (Finset.range_mono hKM)]
  intro n _ hn_not
  rw [Finset.mem_range, not_lt] at hn_not
  have h1 : s ≤ max s 0 := le_max_left _ _
  have h2 : max s 0 / 4 < (K : ℝ) := by dsimp only [K]; push_cast; exact Nat.lt_floor_add_one _
  have h3 : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_not
  rw [sawUnit_eq_zero_of_le_zero (by linarith : s - 4 * (n : ℝ) ≤ 0), mul_zero]

private lemma sawtoothN_eq_block {n : ℕ} {s : ℝ}
    (hs1 : 4 * (n : ℝ) ≤ s) (hs2 : s ≤ 4 * (n : ℝ) + 4) :
    sawtoothN s = sawAmp n * sawUnit (s - 4 * (n : ℝ)) := by
  rw [sawtoothN_eq_sum_of_lt (Nat.succ_pos _) (by push_cast; linarith : s < 4 * ((n + 2 : ℕ) : ℝ))]
  refine Finset.sum_eq_single n (fun k _ hkn ↦ ?_) (by simp)
  rcases lt_or_gt_of_ne hkn with hlt | hgt
  · have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
    rw [sawUnit_eq_zero_of_ge_four (by linarith), mul_zero]
  · have : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
    rw [sawUnit_eq_zero_of_le_zero (by linarith), mul_zero]

/-- Linear formula for `sawtoothN` on `[4n, 4n + 1]`. -/
theorem sawtoothN_leg1 {n : ℕ} {s : ℝ}
    (hs1 : 4 * (n : ℝ) ≤ s) (hs2 : s ≤ 4 * (n : ℝ) + 1) :
    sawtoothN s = sawAmp n * (s - 4 * (n : ℝ)) := by
  rw [sawtoothN_eq_block hs1 (by linarith), sawUnit_leg1 (by linarith) (by linarith)]

/-- Linear formula for `sawtoothN` on `[4n + 1, 4n + 2]`. -/
theorem sawtoothN_leg2 {n : ℕ} {s : ℝ}
    (hs1 : 4 * (n : ℝ) + 1 ≤ s) (hs2 : s ≤ 4 * (n : ℝ) + 2) :
    sawtoothN s = sawAmp n * (4 * (n : ℝ) + 2 - s) := by
  rw [sawtoothN_eq_block (by linarith) (by linarith), sawUnit_leg2 (by linarith) (by linarith)]
  ring

/-- Linear formula for `sawtoothN` on `[4n + 2, 4n + 3]`. -/
theorem sawtoothN_leg3 {n : ℕ} {s : ℝ}
    (hs1 : 4 * (n : ℝ) + 2 ≤ s) (hs2 : s ≤ 4 * (n : ℝ) + 3) :
    sawtoothN s = -sawAmp n * (s - (4 * (n : ℝ) + 2)) := by
  rw [sawtoothN_eq_block (by linarith) (by linarith), sawUnit_leg3 (by linarith) (by linarith)]
  ring

/-- Linear formula for `sawtoothN` on `[4n + 3, 4n + 4]`. -/
theorem sawtoothN_leg4 {n : ℕ} {s : ℝ}
    (hs1 : 4 * (n : ℝ) + 3 ≤ s) (hs2 : s ≤ 4 * (n : ℝ) + 4) :
    sawtoothN s = -sawAmp n * (4 * (n : ℝ) + 4 - s) := by
  rw [sawtoothN_eq_block (by linarith) (by linarith), sawUnit_leg4 (by linarith) (by linarith)]
  ring

private lemma continuous_sum_range (M : ℕ) (g : ℕ → ℝ → ℝ) (hg : ∀ n, Continuous (g n)) :
    Continuous (fun s : ℝ ↦ ∑ n ∈ Finset.range M, g n s) := by
  induction M with
  | zero => simpa using continuous_const
  | succ k ih => simp_rw [Finset.sum_range_succ]; exact ih.add (hg k)

/-- `sawtoothN` is continuous everywhere on `ℝ`. -/
theorem continuous_sawtoothN : Continuous sawtoothN := by
  rw [continuous_iff_continuousAt]
  intro s₀
  let M : ℕ := Nat.floor (max s₀ 0 / 4) + 2
  have hs₀_lt : s₀ < 4 * (M : ℝ) := by
    have h1 : s₀ ≤ max s₀ 0 := le_max_left _ _
    have h2 : max s₀ 0 / 4 < (Nat.floor (max s₀ 0 / 4) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hM : (M : ℝ) = (Nat.floor (max s₀ 0 / 4) : ℝ) + 2 := by push_cast [M]; ring
    linarith
  have hev : sawtoothN =ᶠ[𝓝 s₀]
      fun s ↦ ∑ n ∈ Finset.range M, sawAmp n * sawUnit (s - 4 * (n : ℝ)) := by
    filter_upwards [eventually_lt_nhds hs₀_lt] with s hs
    exact sawtoothN_eq_sum_of_lt (Nat.succ_pos _) hs
  have hcont : Continuous
      (fun s : ℝ ↦ ∑ n ∈ Finset.range M, sawAmp n * sawUnit (s - 4 * (n : ℝ))) :=
    continuous_sum_range M _ fun _ ↦
      continuous_const.mul (continuous_sawUnit.comp (continuous_id.sub continuous_const))
  exact hcont.continuousAt.congr hev.symm

/-- `sawtoothN` is an admissible continuous Nussbaum surjection `[0, ∞) → ℝ`. -/
theorem isAdmissibleNussbaum_sawtoothN : IsAdmissibleNussbaum sawtoothN := by
  rw [isAdmissibleNussbaum_iff]
  refine ⟨continuous_sawtoothN.continuousOn, fun y _ ↦ ?_⟩
  let n : ℕ := Nat.ceil |y|
  have h16 : (n : ℝ) ≤ (16 : ℝ) ^ n := by
    induction n with
    | zero => norm_num
    | succ k ih =>
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have : (1 : ℝ) ≤ (16 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      push_cast; rw [pow_succ]; nlinarith
  have hle_amp : |y| ≤ sawAmp n := by
    have := Nat.le_ceil |y|; dsimp only [sawAmp]; nlinarith
  have hamp_pos := sawAmp_pos n
  rcases le_or_gt 0 y with hy_nn | hy_neg
  · have hy_le : y ≤ sawAmp n := by rwa [abs_of_nonneg hy_nn] at hle_amp
    let s : ℝ := 4 * (n : ℝ) + y / sawAmp n
    have hdiv_nn : 0 ≤ y / sawAmp n := div_nonneg hy_nn hamp_pos.le
    have hdiv_le : y / sawAmp n ≤ 1 := (div_le_one hamp_pos).mpr hy_le
    have hs1 : 4 * (n : ℝ) ≤ s := by linarith
    have hs2 : s ≤ 4 * (n : ℝ) + 1 := by linarith
    refine ⟨s, le_trans (by positivity) hs1, ?_⟩
    rw [sawtoothN_leg1 hs1 hs2]; dsimp only [s]; field_simp [hamp_pos.ne']; ring
  · have hy_le : -y ≤ sawAmp n := by rwa [abs_of_neg hy_neg] at hle_amp
    let s : ℝ := 4 * (n : ℝ) + 2 + (-y) / sawAmp n
    have hdiv_nn : 0 ≤ (-y) / sawAmp n := div_nonneg (by linarith) hamp_pos.le
    have hdiv_le : (-y) / sawAmp n ≤ 1 := (div_le_one hamp_pos).mpr hy_le
    have hs1 : 4 * (n : ℝ) + 2 ≤ s := by linarith
    have hs2 : s ≤ 4 * (n : ℝ) + 3 := by linarith
    refine ⟨s, le_trans (by positivity) hs1, ?_⟩
    rw [sawtoothN_leg3 hs1 hs2]; dsimp only [s]; field_simp [hamp_pos.ne']; ring

/-- Glue two `StrictMonoOn` properties across an overlapping boundary point `p`. -/
theorem strictMonoOn_glue {g : ℝ → ℝ} {p : ℝ} {S₁ S₂ : Set ℝ}
    (hS₁ : ∀ x ∈ S₁, x ≤ p) (hS₂ : ∀ x ∈ S₂, p ≤ x) (hp₁ : p ∈ S₁) (hp₂ : p ∈ S₂)
    (m₁ : StrictMonoOn g S₁) (m₂ : StrictMonoOn g S₂) : StrictMonoOn g (S₁ ∪ S₂) := by
  rintro a (ha | ha) b (hb | hb) hab
  · exact m₁ ha hb hab
  · have hle : g a ≤ g p := (eq_or_lt_of_le (hS₁ a ha)).elim (· ▸ le_rfl) fun h ↦ (m₁ ha hp₁ h).le
    rcases eq_or_lt_of_le (hS₂ b hb) with rfl | hlt
    · exact m₁ ha hp₁ (lt_of_le_of_ne (hS₁ a ha) fun h ↦ hab.ne' (h ▸ rfl))
    · exact hle.trans_lt (m₂ hp₂ hb hlt)
  · linarith [hS₂ a ha, hS₁ b hb]
  · exact m₂ ha hb hab

/-- Assemble an `IsAdmissibleAlpha c` witness from four continuous strictly increasing glued
pieces on `[0, s₁]`, `[s₁, s₂]`, `[s₂, s₃]`, and `[s₃, 1)`. -/
theorem isAdmissibleAlpha_of_four_pieces
    {c s₁ s₂ s₃ : ℝ} (hs₀ : 0 < s₁) (hs₁₂ : s₁ < s₂) (hs₂₃ : s₂ < s₃) (hs₃ : s₃ < 1)
    {f₀ f₁ f₂ f₃ : ℝ → ℝ}
    (hf₀_cont : ContinuousOn f₀ (Icc 0 s₁)) (hf₀_mono : StrictMonoOn f₀ (Icc 0 s₁))
    (hf₀_zero : f₀ 0 = 2 * c)
    (hf₁_cont : ContinuousOn f₁ (Icc s₁ s₂)) (hf₁_mono : StrictMonoOn f₁ (Icc s₁ s₂))
    (hf₂_cont : ContinuousOn f₂ (Icc s₂ s₃)) (hf₂_mono : StrictMonoOn f₂ (Icc s₂ s₃))
    (hf₃_cont : ContinuousOn f₃ (Ico s₃ 1)) (hf₃_mono : StrictMonoOn f₃ (Ico s₃ 1))
    (hf₃_top : Tendsto f₃ (𝓝[<] 1) atTop)
    (h01 : f₀ s₁ = f₁ s₁) (h12 : f₁ s₂ = f₂ s₂) (h23 : f₂ s₃ = f₃ s₃) :
    IsAdmissibleAlpha c (fun s ↦ if s ≤ s₁ then f₀ s else if s ≤ s₂ then f₁ s
      else if s ≤ s₃ then f₂ s else f₃ s) := by
  let g : ℝ → ℝ := fun s ↦ if s ≤ s₁ then f₀ s else if s ≤ s₂ then f₁ s
    else if s ≤ s₃ then f₂ s else f₃ s
  have hg₀ : EqOn g f₀ (Icc 0 s₁) := fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ (h hs.2).elim
  have hg₁ : EqOn g f₁ (Icc s₁ s₂) := fun s hs ↦ by
    dsimp only [g]; rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, h01]
    · rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hgt h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hs.2).elim]
  have hg₂ : EqOn g f₂ (Icc s₂ s₃) := fun s hs ↦ by
    dsimp only [g]; rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt (hs₁₂.trans_le hs.1) h).elim]
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, h12]
    · rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hgt h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hs.2).elim]
  have hg₃ : EqOn g f₃ (Ico s₃ 1) := fun s hs ↦ by
    dsimp only [g]
    rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt (hs₁₂.trans (hs₂₃.trans_le hs.1)) h).elim,
      ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt (hs₂₃.trans_le hs.1) h).elim]
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, h23]
    · rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hgt h).elim]
  have hc02 : ContinuousOn g (Icc 0 s₃) := by
    have hc01 : ContinuousOn g (Icc 0 s₂) := by
      rw [← Icc_union_Icc_eq_Icc hs₀.le hs₁₂.le]
      exact (hf₀_cont.congr hg₀).union_of_isClosed (hf₁_cont.congr hg₁) isClosed_Icc isClosed_Icc
    rw [← Icc_union_Icc_eq_Icc (hs₀.le.trans hs₁₂.le) hs₂₃.le]
    exact hc01.union_of_isClosed (hf₂_cont.congr hg₂) isClosed_Icc isClosed_Icc
  have h0s3 : 0 ≤ s₃ := (hs₀.trans (hs₁₂.trans hs₂₃)).le
  have hg_cont : ContinuousOn g (Ico 0 1) := fun s hs ↦ by
    rcases lt_trichotomy s s₃ with hlt | rfl | hgt
    · exact (hc02 s ⟨hs.1, hlt.le⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio s₃, isOpen_Iio, hlt, fun _ hx ↦ ⟨hx.2.1, hx.1.le⟩⟩)
    · have hL : ContinuousWithinAt g (Iic s) s :=
        (hc02 s ⟨h0s3, le_rfl⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
          ⟨Ioi 0, isOpen_Ioi, hs₀.trans (hs₁₂.trans hs₂₃), fun _ hx ↦ ⟨hx.1.le, hx.2⟩⟩)
      have hR : ContinuousWithinAt g (Ici s) s :=
        ((hf₃_cont.congr hg₃) s ⟨le_rfl, hs₃⟩).mono_of_mem_nhdsWithin
          (mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, hs₃, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩)
      have hun := hL.union hR; rw [Iic_union_Ici, continuousWithinAt_univ] at hun
      exact hun.continuousWithinAt
    · exact ((hf₃_cont.congr hg₃) s ⟨hgt.le, hs.2⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Ioi s₃, isOpen_Ioi, hgt, fun _ hx ↦ ⟨hx.1.le, hx.2.2⟩⟩)
  have hm02 : StrictMonoOn g (Icc 0 s₂) := by
    rw [← Icc_union_Icc_eq_Icc hs₀.le hs₁₂.le]
    exact strictMonoOn_glue (fun _ h ↦ h.2) (fun _ h ↦ h.1) ⟨hs₀.le, le_rfl⟩ ⟨le_rfl, hs₁₂.le⟩
      (hf₀_mono.congr hg₀.symm) (hf₁_mono.congr hg₁.symm)
  have hm03 : StrictMonoOn g (Icc 0 s₃) := by
    rw [← Icc_union_Icc_eq_Icc (hs₀.le.trans hs₁₂.le) hs₂₃.le]
    exact strictMonoOn_glue (fun _ h ↦ h.2) (fun _ h ↦ h.1) ⟨hs₀.le.trans hs₁₂.le, le_rfl⟩
      ⟨le_rfl, hs₂₃.le⟩ hm02 (hf₂_mono.congr hg₂.symm)
  have hg_mono : StrictMonoOn g (Ico 0 1) := by
    have hun : Ico (0 : ℝ) 1 = Icc 0 s₃ ∪ Ico s₃ 1 := by
      ext x; simp only [mem_Ico, mem_union, mem_Icc]
      exact ⟨fun ⟨h0, h1⟩ ↦ (le_or_gt x s₃).elim (fun h ↦ Or.inl ⟨h0, h⟩)
          (fun h ↦ Or.inr ⟨h.le, h1⟩),
        fun h ↦ h.elim (fun ⟨h0, h⟩ ↦ ⟨h0, h.trans_lt hs₃⟩) (fun ⟨h, h1⟩ ↦ ⟨h0s3.trans h, h1⟩)⟩
    rw [hun]
    exact strictMonoOn_glue (fun _ h ↦ h.2) (fun _ h ↦ h.1) ⟨h0s3, le_rfl⟩ ⟨le_rfl, hs₃⟩
      hm03 (hf₃_mono.congr hg₃.symm)
  have hg0 : g 0 = 2 * c := by
    dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ (h hs₀.le).elim, hf₀_zero]
  rw [isAdmissibleAlpha_iff]
  refine ⟨hg_cont, ⟨fun s hs ↦ ?_, hg_mono.injOn, fun y hy ↦ ?_⟩⟩
  · rw [mem_Ici, ← hg0]; rcases eq_or_lt_of_le hs.1 with rfl | hp
    · exact le_rfl
    · exact (hg_mono ⟨le_rfl, zero_lt_one⟩ hs hp).le
  · rw [mem_Ici] at hy
    obtain ⟨δ, hδ_lt, hδ_prop⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
      ((Filter.tendsto_atTop.mp hf₃_top) (y + 1))
    let t : ℝ := (max s₃ δ + 1) / 2
    have hmax1 : max s₃ δ < 1 := max_lt hs₃ hδ_lt
    have ht_s3 : s₃ < t := by dsimp only [t]; linarith [le_max_left s₃ δ]
    have ht_δ : δ < t := by dsimp only [t]; linarith [le_max_right s₃ δ]
    have ht_1 : t < 1 := by dsimp only [t]; linarith
    have ht0 : 0 ≤ t := h0s3.trans ht_s3.le
    have hg_t : y + 1 ≤ g t := by rw [hg₃ ⟨ht_s3.le, ht_1⟩]; exact hδ_prop ⟨ht_δ, ht_1⟩
    have hsub : Icc 0 t ⊆ Ico 0 1 := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht_1⟩
    have hmid : y ∈ Set.Icc (g 0) (g t) := ⟨by linarith, by linarith⟩
    obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc ht0 (hg_cont.mono hsub) hmid
    exact ⟨s, hsub hs_mem, hs_eq⟩

end Counterexample2Base

section Counterexample2Tools

private lemma hasDerivAt_ite_le {f₁ f₂ f₁' f₂' : ℝ → ℝ} {p : ℝ}
    (h₁ : ∀ x, HasDerivAt f₁ (f₁' x) x) (h₂ : ∀ x, HasDerivAt f₂ (f₂' x) x)
    (hval : f₁ p = f₂ p) (hder : f₁' p = f₂' p) :
    ∀ x, HasDerivAt (fun t ↦ if t ≤ p then f₁ t else f₂ t)
      (if x ≤ p then f₁' x else f₂' x) x := by
  intro x; rcases lt_trichotomy x p with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt.le).elim]
    exact (h₁ x).congr_of_eventuallyEq (by
      filter_upwards [eventually_lt_nhds hlt] with t ht
      exact ite_eq_left_iff.mpr fun h ↦ (h ht.le).elim)
  · rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]
    have hL : HasDerivWithinAt (fun t ↦ if t ≤ x then f₁ t else f₂ t) (f₁' x) (Iic x) x :=
      (h₁ x).hasDerivWithinAt.congr (fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ (h ht).elim)
        (ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim)
    have hR : HasDerivWithinAt (fun t ↦ if t ≤ x then f₁ t else f₂ t) (f₁' x) (Ici x) x :=
      (hder ▸ (h₂ x).hasDerivWithinAt).congr
        (fun t ht ↦ (eq_or_lt_of_le ht).elim
          (fun h ↦ by subst h; rw [ite_eq_left_iff.mpr fun hn ↦ (hn le_rfl).elim, hval])
          fun h ↦ ite_eq_right_iff.mpr fun hn ↦ (not_le_of_gt h hn).elim)
        (by rw [ite_eq_left_iff.mpr fun hn ↦ (hn le_rfl).elim, hval])
    have hu := hL.union hR; rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu; exact hu
  · rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hgt h).elim]
    exact (h₂ x).congr_of_eventuallyEq (by
      filter_upwards [eventually_gt_nhds hgt] with t ht
      exact ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt ht h).elim)

/-- Continuous piecewise-linear tent derivative supported on `[a, b]` with peak `κ`. -/
noncomputable def tentDeriv (a b κ τ : ℝ) : ℝ :=
  if τ ≤ a then 0 else if τ ≤ (a + b) / 2 then (2 * κ / (b - a)) * (τ - a)
  else if τ ≤ b then (2 * κ / (b - a)) * (b - τ) else 0

/-- Antiderivative of `tentDeriv a b κ` vanishing for `τ ≤ a` and reaching `κ * (b - a) / 2`
for `b ≤ τ`. -/
noncomputable def tentInt (a b κ τ : ℝ) : ℝ :=
  if τ ≤ a then 0 else if τ ≤ (a + b) / 2 then (κ / (b - a)) * (τ - a) ^ 2
  else if τ ≤ b then κ * (b - a) / 2 - (κ / (b - a)) * (b - τ) ^ 2 else κ * (b - a) / 2

/-- Continuity of `tentDeriv a b κ` when `a < b`. -/
theorem continuous_tentDeriv (a b κ : ℝ) (hab : a < b) : Continuous (tentDeriv a b κ) := by
  have h1 : Continuous (fun τ : ℝ ↦ if τ ≤ b then (2 * κ / (b - a)) * (b - τ) else 0) :=
    Continuous.if_le (continuous_const.mul (continuous_const.sub continuous_id)) continuous_const
      continuous_id continuous_const fun _ h ↦ by simp [h]
  have h2 : Continuous (fun τ : ℝ ↦ if τ ≤ (a + b) / 2 then (2 * κ / (b - a)) * (τ - a)
      else if τ ≤ b then (2 * κ / (b - a)) * (b - τ) else 0) :=
    Continuous.if_le (continuous_const.mul (continuous_id.sub continuous_const)) h1
      continuous_id continuous_const fun τ h ↦ by
        rw [ite_eq_left_iff.mpr fun hn ↦ (hn (by linarith [hab])).elim, h]; ring
  refine Continuous.if_le continuous_const h2 continuous_id continuous_const fun τ h ↦ ?_
  rw [ite_eq_left_iff.mpr fun hn ↦ (hn (by linarith [hab])).elim, h]; ring

/-- Everywhere differentiability of `tentInt a b κ` with derivative `tentDeriv a b κ`. -/
theorem hasDerivAt_tentInt {a b κ : ℝ} (hab : a < b) :
    ∀ τ, HasDerivAt (tentInt a b κ) (tentDeriv a b κ τ) τ := by
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hd3 : ∀ t, HasDerivAt (fun x ↦ κ * (b - a) / 2 - (κ / (b - a)) * (b - x) ^ 2)
      ((2 * κ / (b - a)) * (b - t)) t := fun t ↦ by
    have hp : HasDerivAt (fun x : ℝ ↦ (b - x) ^ 2) (2 * (b - t) * (-1)) t := by
      convert (by simpa using ((hasDerivAt_id t).const_sub b).pow 2) using 1; ring
    convert ((hasDerivAt_const t (κ * (b - a) / 2)).sub (hp.const_mul (κ / (b - a)))) using 1
    ring
  have h3 := hasDerivAt_ite_le (p := b) hd3 (fun t ↦ hasDerivAt_const t (κ * (b - a) / 2))
    (by ring) (by ring)
  have hd2 : ∀ t, HasDerivAt (fun x ↦ (κ / (b - a)) * (x - a) ^ 2)
      ((2 * κ / (b - a)) * (t - a)) t := fun t ↦ by
    have hp : HasDerivAt (fun x : ℝ ↦ (x - a) ^ 2) (2 * (t - a)) t := by
      convert (by simpa using ((hasDerivAt_id t).sub_const a).pow 2) using 1
    convert hp.const_mul (κ / (b - a)) using 1; ring
  have hm_le : (a + b) / 2 ≤ b := by linarith
  have ha_le : a ≤ (a + b) / 2 := by linarith
  exact hasDerivAt_ite_le (fun t ↦ hasDerivAt_const t 0)
    (hasDerivAt_ite_le hd2 h3
      (by rw [ite_eq_left_iff.mpr fun h ↦ (h hm_le).elim]; field_simp; ring)
      (by rw [ite_eq_left_iff.mpr fun h ↦ (h hm_le).elim]; ring))
    (by rw [ite_eq_left_iff.mpr fun h ↦ (h ha_le).elim]; ring)
    (by rw [ite_eq_left_iff.mpr fun h ↦ (h ha_le).elim]; ring)

/-- `tentInt` vanishes for `τ ≤ a`. -/
theorem tentInt_eq_zero_of_le {a b κ τ : ℝ} (hτ : τ ≤ a) : tentInt a b κ τ = 0 := by
  simp [tentInt, hτ]

/-- `tentInt` formula on the left half `[a, (a + b) / 2]`. -/
theorem tentInt_eq_left_of_mem {a b κ τ : ℝ} (ha : a ≤ τ) (hm : τ ≤ (a + b) / 2) :
    tentInt a b κ τ = (κ / (b - a)) * (τ - a) ^ 2 := by
  rcases eq_or_lt_of_le ha with rfl | hgt
  · simp [tentInt]
  · dsimp only [tentInt]
    rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hgt h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hm).elim]

/-- `tentInt` formula on the right half `((a + b) / 2, b]`. -/
theorem tentInt_eq_right_of_mem {a b κ τ : ℝ} (hab : a < b)
    (hm : (a + b) / 2 < τ) (hb : τ ≤ b) :
    tentInt a b κ τ = κ * (b - a) / 2 - (κ / (b - a)) * (b - τ) ^ 2 := by
  dsimp only [tentInt]
  rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt (by linarith : a < τ) h).elim,
    ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hm h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hb).elim]

/-- `tentInt` equals `κ * (b - a) / 2` for `b ≤ τ`. -/
theorem tentInt_eq_top_of_ge {a b κ τ : ℝ} (hab : a < b) (hτ : b ≤ τ) :
    tentInt a b κ τ = κ * (b - a) / 2 := by
  dsimp only [tentInt]
  rw [ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_right_iff.mpr fun h ↦ by linarith]
  rcases eq_or_lt_of_le hτ with rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hgt h).elim]

/-- `tentDeriv` vanishes for `τ ≤ a`. -/
theorem tentDeriv_eq_zero_of_le {a b κ τ : ℝ} (hτ : τ ≤ a) : tentDeriv a b κ τ = 0 := by
  simp [tentDeriv, hτ]

/-- `tentDeriv` formula on the left half `[a, (a + b) / 2]`. -/
theorem tentDeriv_eq_left_of_mem {a b κ τ : ℝ} (ha : a ≤ τ) (hm : τ ≤ (a + b) / 2) :
    tentDeriv a b κ τ = (2 * κ / (b - a)) * (τ - a) := by
  rcases eq_or_lt_of_le ha with rfl | hgt
  · simp [tentDeriv]
  · dsimp only [tentDeriv]
    rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hgt h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hm).elim]

/-- `tentDeriv` formula on the right half `((a + b) / 2, b]`. -/
theorem tentDeriv_eq_right_of_mem {a b κ τ : ℝ} (hab : a < b)
    (hm : (a + b) / 2 < τ) (hb : τ ≤ b) :
    tentDeriv a b κ τ = (2 * κ / (b - a)) * (b - τ) := by
  dsimp only [tentDeriv]
  rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt (by linarith : a < τ) h).elim,
    ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hm h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hb).elim]

/-- `tentDeriv` vanishes for `b ≤ τ`. -/
theorem tentDeriv_eq_zero_of_ge {a b κ τ : ℝ} (hab : a < b) (hτ : b ≤ τ) :
    tentDeriv a b κ τ = 0 := by
  dsimp only [tentDeriv]
  rw [ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_right_iff.mpr fun h ↦ by linarith]
  rcases eq_or_lt_of_le hτ with rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hgt h).elim]

/-- Global bounds `0 ≤ tentInt a b κ τ ≤ κ * (b - a) / 2` when `a < b` and `0 ≤ κ`. -/
theorem tentInt_bounds {a b κ τ : ℝ} (hab : a < b) (hκ : 0 ≤ κ) :
    0 ≤ tentInt a b κ τ ∧ tentInt a b κ τ ≤ κ * (b - a) / 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  dsimp only [tentInt]; split_ifs with h1 h2 h3
  · exact ⟨le_rfl, by positivity⟩
  · have hsq : (τ - a) ^ 2 ≤ ((b - a) / 2) ^ 2 := by nlinarith
    have hle := mul_le_mul_of_nonneg_left hsq (div_nonneg hκ hba.le)
    have hcalc : (κ / (b - a)) * ((b - a) / 2) ^ 2 = κ * (b - a) / 4 := by field_simp; ring
    exact ⟨by positivity, by linarith [mul_nonneg hκ hba.le]⟩
  · have hsq : (b - τ) ^ 2 ≤ ((b - a) / 2) ^ 2 := by nlinarith
    have hle := mul_le_mul_of_nonneg_left hsq (div_nonneg hκ hba.le)
    have hcalc : (κ / (b - a)) * ((b - a) / 2) ^ 2 = κ * (b - a) / 4 := by field_simp; ring
    exact ⟨by linarith [mul_nonneg hκ hba.le], sub_le_self _ (by positivity)⟩
  · exact ⟨by positivity, le_rfl⟩

/-- Continuity on `[a, b]` of `s ↦ c * √(log (s / a) / L)` for `0 < a`. -/
theorem continuousOn_logSqrt_div {a b c L : ℝ} (ha : 0 < a) :
    ContinuousOn (fun s ↦ c * Real.sqrt (Real.log (s / a) / L)) (Icc a b) :=
  continuousOn_const.mul (ContinuousOn.sqrt
    ((ContinuousOn.log (continuousOn_id.div_const a)
      fun _ (hs : _ ∈ Icc a b) ↦ div_ne_zero (ha.trans_le hs.1).ne' ha.ne').div_const L))

/-- Strict monotonicity on `[a, b]` of `s ↦ c * √(log (s / a) / L)` for `0 < a, c, L`. -/
theorem strictMonoOn_logSqrt_div {a b c L : ℝ} (ha : 0 < a) (hc : 0 < c) (hL : 0 < L) :
    StrictMonoOn (fun s ↦ c * Real.sqrt (Real.log (s / a) / L)) (Icc a b) := fun _ hx _ hy hxy ↦
  mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt
    (div_nonneg (Real.log_nonneg ((one_le_div ha).mpr hx.1)) hL.le)
    (div_lt_div_of_pos_right (Real.strictMonoOn_log (div_pos (ha.trans_le hx.1) ha)
      (div_pos (ha.trans_le hy.1) ha) (div_lt_div_of_pos_right hxy ha)) hL)) hc

/-- Continuity on `[a, b]` of `s ↦ c * √(log (b / s) / L)` for `0 < a`. -/
theorem continuousOn_logSqrt_div_left {a b c L : ℝ} (ha : 0 < a) :
    ContinuousOn (fun s ↦ c * Real.sqrt (Real.log (b / s) / L)) (Icc a b) :=
  continuousOn_const.mul (ContinuousOn.sqrt ((ContinuousOn.log
    (continuousOn_const.div continuousOn_id fun _ (hs : _ ∈ Icc a b) ↦ (ha.trans_le hs.1).ne')
    fun _ (hs : _ ∈ Icc a b) ↦ div_ne_zero ((ha.trans_le hs.1).trans_le hs.2).ne'
      (ha.trans_le hs.1).ne').div_const L))

/-- Strict antitonicity on `[a, b]` of `s ↦ c * √(log (b / s) / L)` for `0 < a, b, c, L`. -/
theorem strictAntiOn_logSqrt_div_left {a b c L : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) :
    StrictAntiOn (fun s ↦ c * Real.sqrt (Real.log (b / s) / L)) (Icc a b) := fun _ hx _ hy hxy ↦
  mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt
    (div_nonneg (Real.log_nonneg ((one_le_div (ha.trans_le hy.1)).mpr hy.2)) hL.le)
    (div_lt_div_of_pos_right (Real.strictMonoOn_log (div_pos hb (ha.trans_le hy.1))
      (div_pos hb (ha.trans_le hx.1)) (div_lt_div_of_pos_left hb (ha.trans_le hx.1) hxy)) hL)) hc

/-- Assemble an `IsAdmissibleAlpha c` witness with linear left cap `[0, s₁]`, two middle
pieces `f₁, f₂`, and `(1 - s)⁻¹` blowup tail on `[s₃, 1)`. -/
theorem isAdmissibleAlpha_of_mid_pieces
    {c s₁ s₂ s₃ p₁ p₂ : ℝ} (hs₀ : 0 < s₁) (hs₁₂ : s₁ < s₂) (hs₂₃ : s₂ < s₃) (hs₃ : s₃ < 1)
    (hp₁ : 2 * c < p₁) {f₁ f₂ : ℝ → ℝ}
    (hf₁_cont : ContinuousOn f₁ (Icc s₁ s₂)) (hf₁_mono : StrictMonoOn f₁ (Icc s₁ s₂))
    (hf₂_cont : ContinuousOn f₂ (Icc s₂ s₃)) (hf₂_mono : StrictMonoOn f₂ (Icc s₂ s₃))
    (h01 : p₁ = f₁ s₁) (h12 : f₁ s₂ = f₂ s₂) (h23 : f₂ s₃ = p₂) :
    IsAdmissibleAlpha c (fun s ↦ if s ≤ s₁ then 2 * c + (p₁ - 2 * c) * (s / s₁)
      else if s ≤ s₂ then f₁ s else if s ≤ s₃ then f₂ s else p₂ + (s - s₃) / (1 - s)) := by
  have hf₀_cont : ContinuousOn (fun s ↦ 2 * c + (p₁ - 2 * c) * (s / s₁)) (Icc 0 s₁) :=
    continuousOn_const.add (continuousOn_const.mul (continuousOn_id.div_const s₁))
  have hf₀_mono : StrictMonoOn (fun s ↦ 2 * c + (p₁ - 2 * c) * (s / s₁)) (Icc 0 s₁) :=
    fun x _ y _ hxy ↦ add_lt_add_right
      (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hxy hs₀) (sub_pos.mpr hp₁)) (2 * c)
  have hf₃_cont : ContinuousOn (fun s ↦ p₂ + (s - s₃) / (1 - s)) (Ico s₃ 1) :=
    continuousOn_const.add ((continuousOn_id.sub continuousOn_const).div
      (continuousOn_const.sub continuousOn_id) fun _ hs ↦ (sub_pos.mpr hs.2).ne')
  have hf₃_mono : StrictMonoOn (fun s ↦ p₂ + (s - s₃) / (1 - s)) (Ico s₃ 1) :=
    fun _ hx _ hy hxy ↦ add_lt_add_right ((div_lt_div_iff₀ (sub_pos.mpr hx.2)
      (sub_pos.mpr hy.2)).mpr (by nlinarith [hs₃])) p₂
  have hf₃_top : Tendsto (fun s ↦ p₂ + (s - s₃) / (1 - s)) (𝓝[<] 1) atTop := by
    have ht : Continuous (fun s : ℝ ↦ 1 - s) := continuous_const.sub continuous_id
    have h1 : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (ht.tendsto 1).mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun _ hs ↦ sub_pos.mpr hs⟩
    have hinv := (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop (sub_pos.mpr hs₃)
    refine (hinv.atTop_add (tendsto_const_nhds (x := p₂ - 1))).congr'
      (eventually_mem_nhdsWithin.mono fun s hs ↦ ?_)
    have hne : 1 - s ≠ 0 := (sub_pos.mpr hs).ne'
    dsimp only [Function.comp_def]; field_simp; ring
  exact isAdmissibleAlpha_of_four_pieces hs₀ hs₁₂ hs₂₃ hs₃ hf₀_cont hf₀_mono (by simp)
    hf₁_cont hf₁_mono hf₂_cont hf₂_mono hf₃_cont hf₃_mono hf₃_top
    (by simp [hs₀.ne', ← h01]) h12 (by simp [h23])

/-- Verify `IsPredictedFunnelSol negInputSystem α sawtoothN c 2 2 (y 0) y` for a scalar log-spline
ansatz `y τ = vec1 (r₀ * exp (w τ) * (c * (2 - τ)))`. -/
theorem isPredictedFunnelSol_negInput_of_scalar
    {α : ℝ → ℝ} {c r₀ : ℝ} {w w' : ℝ → ℝ}
    (hc : 0 < c) (hr₀ : 0 < r₀) (hw'_cont : Continuous w')
    (hw_deriv : ∀ τ : ℝ, HasDerivAt w (w' τ) τ)
    (hr_lt : ∀ τ ∈ Icc (0 : ℝ) 2, r₀ * Real.exp (w τ) < 1)
    (hode : ∀ τ ∈ Ico (0 : ℝ) 2,
      sawtoothN (α ((r₀ * Real.exp (w τ)) ^ 2)) = c - c * (2 - τ) * w' τ) :
    let y : ℝ → StateVec 1 := fun τ ↦ vec1 (r₀ * Real.exp (w τ) * (c * (2 - τ)))
    IsPredictedFunnelSol negInputSystem α sawtoothN c 2 2 (y 0) y := by
  intro y
  let r : ℝ → ℝ := fun τ ↦ r₀ * Real.exp (w τ)
  let g_sc : ℝ → ℝ := fun τ ↦ (w' τ * (c * (2 - τ)) - c) * r τ
  let g : ℝ → StateVec 1 := fun τ ↦ vec1 (g_sc τ)
  have hr_cont : Continuous r := continuous_const.mul (Real.continuous_exp.comp
    (continuous_iff_continuousAt.mpr fun τ ↦ (hw_deriv τ).continuousAt))
  have hg_cont : Continuous g := continuous_vec1.comp
    (((hw'_cont.mul (continuous_const.mul (continuous_const.sub continuous_id))).sub
      continuous_const).mul hr_cont)
  have hderiv : ∀ τ : ℝ, HasDerivAt y (g τ) τ := fun τ ↦ by
    have hr_d : HasDerivAt r (r τ * w' τ) τ := by
      convert ((hw_deriv τ).exp).const_mul r₀ using 1; ring
    have hφ_d : HasDerivAt (fun s : ℝ ↦ c * (2 - s)) (-c) τ := by
      simpa using ((hasDerivAt_id τ).const_sub 2).const_mul c
    have hy_d : HasDerivAt (fun s ↦ r s * (c * (2 - s))) (g_sc τ) τ := by
      convert hr_d.mul hφ_d using 1; dsimp only [g_sc, r]; ring
    exact hasDerivAt_vec1 hy_d
  have hmatch : ∀ τ ∈ Ico (0 : ℝ) 2,
      negInputSystem (y τ, funnelFeedback sawtoothN α c 2 τ (y τ)) = g τ := fun τ hτ ↦ by
    have h2τ : 2 - τ ≠ 0 := (sub_pos.mpr hτ.2).ne'
    have hφ_eq : funnelBoundary c 2 τ = c * (2 - τ) := funnelBoundary_apply c 2 τ
    have hy_norm : ‖y τ‖ = r τ * (c * (2 - τ)) := by
      dsimp only [y]; rw [norm_vec1, abs_of_nonneg (mul_nonneg
        (mul_pos hr₀ (Real.exp_pos _)).le (mul_pos hc (sub_pos.mpr hτ.2)).le)]
    have hratio : ‖y τ‖ ^ 2 / funnelBoundary c 2 τ ^ 2 = r τ ^ 2 := by
      rw [hy_norm, hφ_eq]; field_simp [h2τ, hc.ne']
    rw [funnelFeedback_apply_of_lt _ _ hτ.2, hratio, hode τ hτ]
    ext i; fin_cases i; dsimp only [y, g, g_sc, r]
    simp only [negInputSystem_apply, PiLp.smul_apply, smul_eq_mul, vec1_apply, hφ_eq]
    field_simp [h2τ, hc.ne']; ring
  rw [isPredictedFunnelSol_iff]
  refine ⟨?_, rfl, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · rw [isCaratheodorySolOn_iff]
    have hy_cont : Continuous y :=
      continuous_vec1.comp (hr_cont.mul (continuous_const.mul (continuous_const.sub continuous_id)))
    have hne2 : ∀ᵐ s ∂volume, s ≠ (2 : ℝ) := by simp [ae_iff]
    refine ⟨hy_cont.continuousOn, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · refine (hg_cont.intervalIntegrable 0 t).congr_ae ?_
      rw [uIoc_of_le ht.1]
      exact (ae_restrict_iff' measurableSet_Ioc).mpr (hne2.mono fun s hs2 hm ↦
        (hmatch s ⟨hm.1.le, lt_of_le_of_ne (hm.2.trans ht.2) hs2⟩).symm)
    · have hint_eq : (∫ s in (0 : ℝ)..t,
          negInputSystem (y s, funnelFeedback sawtoothN α c 2 s (y s))) = ∫ s in (0 : ℝ)..t, g s :=
        intervalIntegral.integral_congr_ae (hne2.mono fun s hs2 hm ↦ by
          rw [uIoc_of_le ht.1] at hm
          exact hmatch s ⟨hm.1.le, lt_of_le_of_ne (hm.2.trans ht.2) hs2⟩)
      rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
        (hg_cont.intervalIntegrable 0 t)]
      abel
  · have hφ_pos : 0 < c * (2 - τ) := mul_pos hc (sub_pos.mpr hτ.2)
    have hnorm : ‖y τ‖ = r τ * (c * (2 - τ)) := by
      dsimp only [y]
      rw [norm_vec1, abs_of_nonneg (mul_nonneg (mul_pos hr₀ (Real.exp_pos _)).le hφ_pos.le)]
    rw [hnorm, funnelBoundary_apply]; exact mul_lt_of_lt_one_left hφ_pos (hr_lt τ ⟨hτ.1, hτ.2.le⟩)
  · have hτ2 : τ = 2 := le_antisymm hτ.2 hτ.1
    subst hτ2; ext i; fin_cases i; simp [y, vec1_apply]

end Counterexample2Tools

section Counterexample2Seq

/-- Exponentially small funnel radius scale `ηSeq k = (1 / 4) ^ (k + 8)`. -/
noncomputable def ηSeq (k : ℕ) : ℝ := (1 / 4 : ℝ) ^ (k + 8)

/-- Even-step funnel slope parameter `cEven k = 1 + 1 / 12 + 4 * (1 / 4) ^ (k + 4)`. -/
noncomputable def cEven (k : ℕ) : ℝ := 1 + 1 / 12 + 4 * (1 / 4 : ℝ) ^ (k + 4)

/-- Odd-step funnel slope parameter `cOdd k = 1 + 3 * (1 / 4) ^ (k + 4)`. -/
noncomputable def cOdd (k : ℕ) : ℝ := 1 + 3 * (1 / 4 : ℝ) ^ (k + 4)

private lemma ηSeq_apply (k : ℕ) : ηSeq k = (1 / 4 : ℝ) ^ (k + 8) := by rfl

/-- Monotonicity step `ηSeq (k + 1) ≤ ηSeq k`. -/
theorem ηSeq_succ_le (k : ℕ) : ηSeq (k + 1) ≤ ηSeq k := by
  have hp : (0 : ℝ) < (1 / 4 : ℝ) ^ (k + 8) := by positivity
  rw [ηSeq_apply, ηSeq_apply, show k + 1 + 8 = (k + 8) + 1 by omega, pow_succ]
  linarith

/-- Evaluation formula for `cEven`. -/
theorem cEven_apply (k : ℕ) : cEven k = 1 + 1 / 12 + 4 * (1 / 4 : ℝ) ^ (k + 4) := by rfl

/-- Evaluation formula for `cOdd`. -/
theorem cOdd_apply (k : ℕ) : cOdd k = 1 + 3 * (1 / 4 : ℝ) ^ (k + 4) := by rfl

/-- Positivity of `ηSeq k`. -/
theorem ηSeq_pos (k : ℕ) : 0 < ηSeq k := by dsimp only [ηSeq]; positivity

/-- Upper bound `ηSeq k ≤ 1 / 65536`. -/
theorem ηSeq_le (k : ℕ) : ηSeq k ≤ 1 / 65536 := by
  have hle : (1 / 4 : ℝ) ^ (k + 8) ≤ (1 / 4 : ℝ) ^ 8 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  dsimp only [ηSeq]; linarith [show (1 / 4 : ℝ) ^ 8 = 1 / 65536 by norm_num]

/-- Uniform bounds `1 + 1 / 12 < cEven k ≤ 1 + 1 / 12 + 1 / 64`. -/
theorem cEven_bounds (k : ℕ) : 1 + 1 / 12 < cEven k ∧ cEven k ≤ 1 + 1 / 12 + 1 / 64 := by
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ (k + 4) := by positivity
  have hle : (1 / 4 : ℝ) ^ (k + 4) ≤ (1 / 4 : ℝ) ^ 4 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  dsimp only [cEven]; exact ⟨by linarith, by linarith [show (1 / 4 : ℝ) ^ 4 = 1 / 256 by norm_num]⟩

/-- Uniform bounds `1 < cOdd k ≤ 1 + 3 / 256`. -/
theorem cOdd_bounds (k : ℕ) : 1 < cOdd k ∧ cOdd k ≤ 1 + 3 / 256 := by
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ (k + 4) := by positivity
  have hle : (1 / 4 : ℝ) ^ (k + 4) ≤ (1 / 4 : ℝ) ^ 4 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  dsimp only [cOdd]; exact ⟨by linarith, by linarith [show (1 / 4 : ℝ) ^ 4 = 1 / 256 by norm_num]⟩

/-- `cEven` is strictly decreasing. -/
theorem cEven_strictAnti : StrictAnti cEven := strictAnti_nat_of_succ_lt fun k ↦ by
  dsimp only [cEven]; rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ]
  linarith [show (0 : ℝ) < (1 / 4 : ℝ) ^ (k + 4) by positivity]

/-- `cOdd` is strictly decreasing. -/
theorem cOdd_strictAnti : StrictAnti cOdd := strictAnti_nat_of_succ_lt fun k ↦ by
  dsimp only [cOdd]; rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ]
  linarith [show (0 : ℝ) < (1 / 4 : ℝ) ^ (k + 4) by positivity]

/-- Every `cOdd j` lies strictly below every `cEven k`. -/
theorem cOdd_lt_cEven (j k : ℕ) : cOdd j < cEven k := by
  linarith [(cOdd_bounds j).2, (cEven_bounds k).1]

/-- Even-to-odd cost margin `cEven k - (cOdd k + 1 / 12) = 256 * ηSeq k`. -/
theorem cEven_sub_cOdd_add_twelfth (k : ℕ) :
    cEven k - (cOdd k + 1 / 12) = 256 * ηSeq k := by
  dsimp only [cEven, cOdd, ηSeq]
  rw [show k + 8 = (k + 4) + 4 by omega, pow_add]; norm_num; ring

/-- Odd-to-even cost margin `(cOdd k + 1 / 12) - cEven (k + 1) = 512 * ηSeq k`. -/
theorem cOdd_add_twelfth_sub_cEven_succ (k : ℕ) :
    cOdd k + 1 / 12 - cEven (k + 1) = 512 * ηSeq k := by
  dsimp only [cEven, cOdd, ηSeq]
  rw [show k + 1 + 4 = (k + 4) + 1 by omega, show k + 8 = (k + 4) + 4 by omega,
    pow_succ, pow_add]
  norm_num; ring

private lemma log_two_lt_three_fourths : Real.log 2 < 3 / 4 := by
  have hpow := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num : 3 ≠ 0)
  have h3 : (Real.exp 1) ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog := Real.log_lt_log (by positivity) (show (2 : ℝ) ^ 4 < Real.exp 3 by
    norm_num at hpow; linarith)
  rw [Real.log_pow, Real.log_exp] at hlog; push_cast at hlog; linarith

private lemma half_lt_log_two : 1 / 2 < Real.log 2 := by
  have hlog := Real.log_lt_log (Real.exp_pos 1) (show Real.exp 1 < (2 : ℝ) ^ 2 by
    linarith [Real.exp_one_lt_three])
  rw [Real.log_exp, Real.log_pow] at hlog; push_cast at hlog; linarith

/-- Even-step log drop `LE k = -log (2 * ηSeq k)`. -/
noncomputable def LE (k : ℕ) : ℝ := -Real.log (2 * ηSeq k)

/-- Odd-step log rise `LO k = log (2 / ηSeq k)`. -/
noncomputable def LO (k : ℕ) : ℝ := Real.log (2 / ηSeq k)

/-- Closed form `LE k = (2k + 15) * log 2`. -/
theorem LE_eq (k : ℕ) : LE k = (2 * (k : ℝ) + 15) * Real.log 2 := by
  dsimp only [LE, ηSeq]
  have heq : 2 * (1 / 4 : ℝ) ^ (k + 8) = ((2 : ℝ) ^ (2 * k + 15))⁻¹ := by
    have h4 : (1 / 4 : ℝ) ^ (k + 8) = ((2 : ℝ) ^ (2 * (k + 8)))⁻¹ := by
      rw [one_div, inv_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    rw [h4, show 2 * (k + 8) = (2 * k + 15) + 1 by omega, pow_succ]
    have hp : (2 : ℝ) ^ (2 * k + 15) ≠ 0 := by positivity
    field_simp
  rw [heq, Real.log_inv, neg_neg, Real.log_pow]; push_cast; ring

/-- Closed form `LO k = (2k + 17) * log 2`. -/
theorem LO_eq (k : ℕ) : LO k = (2 * (k : ℝ) + 17) * Real.log 2 := by
  dsimp only [LO, ηSeq]
  have heq : 2 / (1 / 4 : ℝ) ^ (k + 8) = (2 : ℝ) ^ (2 * k + 17) := by
    have h4 : (1 / 4 : ℝ) ^ (k + 8) = ((2 : ℝ) ^ (2 * (k + 8)))⁻¹ := by
      rw [one_div, inv_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    rw [h4, div_inv_eq_mul, show 2 * k + 17 = 2 * (k + 8) + 1 by omega, pow_succ, mul_comm]
  rw [heq, Real.log_pow]; push_cast; ring

/-- Bounds on `LE k`. -/
theorem LE_bounds (k : ℕ) : 15 / 2 < LE k ∧ LE k < (2 * (k : ℝ) + 15) * (3 / 4) := by
  rw [LE_eq]; have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  exact ⟨by nlinarith [half_lt_log_two],
    mul_lt_mul_of_pos_left log_two_lt_three_fourths (by linarith)⟩

/-- Bounds on `LO k`. -/
theorem LO_bounds (k : ℕ) : 17 / 2 < LO k ∧ LO k < (2 * (k : ℝ) + 17) * (3 / 4) := by
  rw [LO_eq]; have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  exact ⟨by nlinarith [half_lt_log_two],
    mul_lt_mul_of_pos_left log_two_lt_three_fourths (by linarith)⟩

private lemma lin_lt_pow1024 (k : ℕ) : (2 * (k : ℝ) + 17) ≤ 17 * (1024 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have : (0 : ℝ) < (1024 : ℝ) ^ m := by positivity
    push_cast; rw [pow_succ]; nlinarith

private lemma η_mul_sawAmp_eq (k : ℕ) :
    ηSeq k * sawAmp (3 * (k + 1)) = (125 / 2 : ℝ) * (1024 : ℝ) ^ k := by
  dsimp only [ηSeq, sawAmp]
  rw [show 3 * (k + 1) = 3 * k + 3 by omega, pow_add, pow_add, pow_mul (16 : ℝ) 3 k]
  have hpow : (1 / 4 : ℝ) ^ k * ((16 : ℝ) ^ 3) ^ k = (1024 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  calc (1 / 4 : ℝ) ^ k * (1 / 4 : ℝ) ^ 8 * (1000 * (((16 : ℝ) ^ 3) ^ k * (16 : ℝ) ^ 3))
    _ = ((1 / 4 : ℝ) ^ k * ((16 : ℝ) ^ 3) ^ k) * ((1 / 4 : ℝ) ^ 8 * (1000 * (16 : ℝ) ^ 3)) := by
      ring
    _ = (1024 : ℝ) ^ k * (125 / 2 : ℝ) := by rw [hpow]; norm_num
    _ = (125 / 2 : ℝ) * (1024 : ℝ) ^ k := by ring

/-- Even-step initial funnel ratio `r₀E k = 1 / (4 * cEven k)`. -/
noncomputable def r₀E (k : ℕ) : ℝ := 1 / (4 * cEven k)

/-- Even-step final funnel ratio `rLowE k = ηSeq k / (2 * cEven k)`. -/
noncomputable def rLowE (k : ℕ) : ℝ := ηSeq k / (2 * cEven k)

/-- Even-step midpoint funnel ratio `rMidE k = r₀E k * exp (-LE k / 2)`. -/
noncomputable def rMidE (k : ℕ) : ℝ := r₀E k * Real.exp (-LE k / 2)

/-- Even-step transition width `δE k`. -/
noncomputable def δE (k : ℕ) : ℝ :=
  4 * cEven k * LE k / (sawAmp (3 * (k + 1)) + cEven k * (LE k - 1))

/-- Even-step tent slope parameter `κE k = 2 * LE k / δE k`. -/
noncomputable def κE (k : ℕ) : ℝ := 2 * LE k / δE k

/-- Evaluation formula for `r₀E`. -/
theorem r₀E_apply (k : ℕ) : r₀E k = 1 / (4 * cEven k) := by rfl

/-- Evaluation formula for `rLowE`. -/
theorem rLowE_apply (k : ℕ) : rLowE k = ηSeq k / (2 * cEven k) := by rfl

/-- Evaluation formula for `rMidE`. -/
theorem rMidE_apply (k : ℕ) : rMidE k = r₀E k * Real.exp (-LE k / 2) := by rfl

/-- Evaluation formula for `δE`. -/
theorem δE_apply (k : ℕ) :
    δE k = 4 * cEven k * LE k / (sawAmp (3 * (k + 1)) + cEven k * (LE k - 1)) := by rfl

/-- Evaluation formula for `κE`. -/
theorem κE_apply (k : ℕ) : κE k = 2 * LE k / δE k := by rfl

/-- Exponential identity `exp (-LE k) = 2 * ηSeq k`. -/
theorem exp_neg_LE (k : ℕ) : Real.exp (-LE k) = 2 * ηSeq k := by
  dsimp only [LE]; rw [neg_neg, Real.exp_log (mul_pos zero_lt_two (ηSeq_pos k))]

/-- Relation `rLowE k = r₀E k * exp (-LE k)`. -/
theorem rLowE_eq_r₀E_mul (k : ℕ) : rLowE k = r₀E k * Real.exp (-LE k) := by
  rw [exp_neg_LE]; dsimp only [rLowE, r₀E]
  have hc : cEven k ≠ 0 := by linarith [(cEven_bounds k).1]
  field_simp; ring

/-- Strict ordering `0 < rLowE k < rMidE k < r₀E k < 1 / 4`. -/
theorem rE_chain (k : ℕ) :
    0 < rLowE k ∧ rLowE k < rMidE k ∧ rMidE k < r₀E k ∧ r₀E k < 1 / 4 := by
  have hc1 := (cEven_bounds k).1; have hr₀ : 0 < r₀E k := by dsimp only [r₀E]; positivity
  have hLE : 0 < LE k := by linarith [(LE_bounds k).1]
  refine ⟨div_pos (ηSeq_pos k) (by linarith), ?_, ?_, ?_⟩
  · rw [rLowE_eq_r₀E_mul]; exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hr₀
  · simpa [rMidE] using mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (by linarith)) hr₀
  · dsimp only [r₀E]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith

/-- Bounds `0 < δE k < ηSeq k`. -/
theorem δE_bounds (k : ℕ) : 0 < δE k ∧ δE k < ηSeq k := by
  have hc := cEven_bounds k; have hLE := LE_bounds k; have hk := lin_lt_pow1024 k
  have hden_pos : 0 < sawAmp (3 * (k + 1)) + cEven k * (LE k - 1) := by
    have := sawAmp_pos (3 * (k + 1)); have : 0 ≤ cEven k * (LE k - 1) := by nlinarith
    linarith
  have hprod := η_mul_sawAmp_eq k
  have hp1024 : (0 : ℝ) < (1024 : ℝ) ^ k := by positivity
  have h1 : 4 * cEven k * LE k < (125 / 2 : ℝ) * (1024 : ℝ) ^ k := by
    have : cEven k < 9 / 8 := by linarith
    nlinarith
  have h2 : 0 ≤ ηSeq k * (cEven k * (LE k - 1)) := mul_nonneg (ηSeq_pos k).le (by nlinarith)
  exact ⟨div_pos (by nlinarith) hden_pos, (div_lt_iff₀ hden_pos).mpr (by nlinarith)⟩

/-- Tent integral product `κE k * δE k / 2 = LE k`. -/
theorem κE_mul_δE_div_two (k : ℕ) : κE k * δE k / 2 = LE k := by
  dsimp only [κE]; field_simp [(δE_bounds k).1.ne']

/-- Odd-step initial funnel ratio `rLowO k = ηSeq k / (4 * cOdd k)`. -/
noncomputable def rLowO (k : ℕ) : ℝ := ηSeq k / (4 * cOdd k)

/-- Odd-step final funnel ratio `rTopO k = 1 / (2 * cOdd k)`. -/
noncomputable def rTopO (k : ℕ) : ℝ := 1 / (2 * cOdd k)

/-- Odd-step midpoint funnel ratio `rMidO k = rLowO k * exp (LO k / 2)`. -/
noncomputable def rMidO (k : ℕ) : ℝ := rLowO k * Real.exp (LO k / 2)

/-- Odd-step transition width `δO k`. -/
noncomputable def δO (k : ℕ) : ℝ :=
  2 * cOdd k * LO k / (sawAmp (3 * (k + 1) + 1) - cOdd k * (LO k - 1))

/-- Odd-step tent slope parameter `κO k = 2 * LO k / δO k`. -/
noncomputable def κO (k : ℕ) : ℝ := 2 * LO k / δO k

/-- Evaluation formula for `rLowO`. -/
theorem rLowO_apply (k : ℕ) : rLowO k = ηSeq k / (4 * cOdd k) := by rfl

/-- Evaluation formula for `rTopO`. -/
theorem rTopO_apply (k : ℕ) : rTopO k = 1 / (2 * cOdd k) := by rfl

/-- Evaluation formula for `rMidO`. -/
theorem rMidO_apply (k : ℕ) : rMidO k = rLowO k * Real.exp (LO k / 2) := by rfl

/-- Evaluation formula for `δO`. -/
theorem δO_apply (k : ℕ) :
    δO k = 2 * cOdd k * LO k / (sawAmp (3 * (k + 1) + 1) - cOdd k * (LO k - 1)) := by rfl

/-- Evaluation formula for `κO`. -/
theorem κO_apply (k : ℕ) : κO k = 2 * LO k / δO k := by rfl

/-- Exponential identity `exp (LO k) = 2 / ηSeq k`. -/
theorem exp_LO (k : ℕ) : Real.exp (LO k) = 2 / ηSeq k := by
  dsimp only [LO]; exact Real.exp_log (div_pos zero_lt_two (ηSeq_pos k))

/-- Relation `rTopO k = rLowO k * exp (LO k)`. -/
theorem rTopO_eq_rLowO_mul (k : ℕ) : rTopO k = rLowO k * Real.exp (LO k) := by
  rw [exp_LO]; dsimp only [rTopO, rLowO]
  have hc : cOdd k ≠ 0 := by linarith [(cOdd_bounds k).1]
  have hη : ηSeq k ≠ 0 := (ηSeq_pos k).ne'
  field_simp; ring

/-- Strict ordering `0 < rLowO k < rMidO k < rTopO k < 1 / 2`. -/
theorem rO_chain (k : ℕ) :
    0 < rLowO k ∧ rLowO k < rMidO k ∧ rMidO k < rTopO k ∧ rTopO k < 1 / 2 := by
  have hc1 := (cOdd_bounds k).1; have hrL : 0 < rLowO k := div_pos (ηSeq_pos k) (by linarith)
  have hLO : 0 < LO k := by linarith [(LO_bounds k).1]
  refine ⟨hrL, ?_, ?_, ?_⟩
  · simpa [rMidO] using mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr (by linarith)) hrL
  · rw [rTopO_eq_rLowO_mul]; exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hrL
  · dsimp only [rTopO]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith

/-- Denominator positivity and bounds `0 < δO k < ηSeq k`. -/
theorem δO_bounds (k : ℕ) :
    0 < sawAmp (3 * (k + 1) + 1) - cOdd k * (LO k - 1) ∧ 0 < δO k ∧ δO k < ηSeq k := by
  have hc := cOdd_bounds k; have hLO := LO_bounds k; have hk := lin_lt_pow1024 k
  have hsaw16 : sawAmp (3 * (k + 1) + 1) = 16 * sawAmp (3 * (k + 1)) := by
    dsimp only [sawAmp]; rw [pow_succ]; ring
  have hprod : ηSeq k * sawAmp (3 * (k + 1) + 1) = 1000 * (1024 : ℝ) ^ k := by
    rw [hsaw16]; linarith [η_mul_sawAmp_eq k]
  have hsaw_ge : (1000 : ℝ) * (1024 : ℝ) ^ k ≤ sawAmp (3 * (k + 1) + 1) := by
    nlinarith [(ηSeq_le k).trans (by norm_num : (1 / 65536 : ℝ) ≤ 1), sawAmp_pos (3 * (k + 1) + 1)]
  have hp1024 : (0 : ℝ) < (1024 : ℝ) ^ k := by positivity
  have hcorr : cOdd k * (LO k - 1) < (500 : ℝ) * (1024 : ℝ) ^ k := by
    have : cOdd k < 9 / 8 := by linarith
    nlinarith
  have hden_pos : 0 < sawAmp (3 * (k + 1) + 1) - cOdd k * (LO k - 1) := by linarith
  have hnum_lt : 2 * cOdd k * LO k < (500 : ℝ) * (1024 : ℝ) ^ k := by
    have : cOdd k < 9 / 8 := by linarith
    nlinarith
  have hmul : 2 * cOdd k * LO k < ηSeq k * (sawAmp (3 * (k + 1) + 1) - cOdd k * (LO k - 1)) := by
    nlinarith [ηSeq_pos k]
  exact ⟨hden_pos, div_pos (by nlinarith) hden_pos, (div_lt_iff₀ hden_pos).mpr hmul⟩

/-- Tent integral product `κO k * δO k / 2 = LO k`. -/
theorem κO_mul_δO_div_two (k : ℕ) : κO k * δO k / 2 = LO k := by
  dsimp only [κO]; field_simp [(δO_bounds k).2.1.ne']

end Counterexample2Seq

end

end Papers.arxiv_2505_20090
