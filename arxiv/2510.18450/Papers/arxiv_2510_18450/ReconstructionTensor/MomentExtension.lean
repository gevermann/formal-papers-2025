module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sombuddha Bhattacharyya, Tuhin Mondal,
   Suman Kumar Sahoo, "The Momentum Light Ray Transform", arXiv:2510.18450v1,
   https://arxiv.org/abs/2510.18450v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18450.InjectivityPartial.TimeMoments

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Lagrange

/-!
# Time-Moment Data Extraction and Great-Circle Lagrange Continuation

This module implements constructive time-moment data extraction and great-circle
trigonometric-polynomial Lagrange continuation for `Theorem \ref{rec_mt}` (`arXiv:2510.18450`):

- `mlrtMomentData`: extracts the `r`-th time-moment spatial integral
  `∫ s, s^k * timeMomentTensor r f (x + s • ω) (1, ω)` from `mlrt 1 m k f` and lower moments
  `j < r` (`mlrtMomentData_eq`, `mlrtMomentData_eq_of_eqOn_sphereBall`).
- `momentHyperplaneFourier`: computes the orthogonal-hyperplane Fourier transform of extracted
  moment integrals and identifies it with `spatialMomentFourier 1 k B ξ ω`
  (`momentHyperplaneFourier_eq_spatialMomentFourier`).
- `reconMomentFourier`: constructively recovers `spatialMomentFourier 1 k B ξ ω` at any
  `ξ ∈ partialConeVecs ω₀ δ` and unit `ω ⊥ ξ` (`3 ≤ n`) via trigonometric-polynomial Lagrange
  interpolation on `2 * (k + m) + 1` nodes along a great circle in `sphereBall ω₀ δ`
  (`reconMomentFourier_eq`, `reconMomentFourier_eq_of_eqOn_sphereBall`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_18450

open MeasureTheory Set
open scoped InnerProductSpace Topology

section TimeMomentData

private lemma abs_gt_notMem_Icc_me {S s : ℝ} (hs : s ∉ Icc (-S) S) : S < |s| := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hs
  rcases hs with h | h <;> [exact lt_abs.mpr (Or.inr (by linarith)); exact lt_abs.mpr (Or.inl h)]

private lemma lightDir_time_space_eq_me {n : ℕ} (t : ℝ) (x : SpaceVec n) :
    lightDir t x = t • EuclideanSpace.single 0 (1 : ℝ) + lightDirLinearCLM n x := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp

private lemma lightDir_add_smul_one_me {n : ℕ} (t s : ℝ) (x ω : SpaceVec n) :
    lightDir t x + s • lightDir 1 ω = lightDir (t + s) (x + s • ω) := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp [smul_eq_mul]

private lemma integrable_spatial_line_moment {n m : ℕ} (p : ℕ)
    {B : SpaceVec n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hB_cont : Continuous B) (hB_cpt : HasCompactSupport B)
    (x : SpaceVec n) {ω : SpaceVec n} (hω : ‖ω‖ = 1) (v : Spacetime n) :
    Integrable (fun s : ℝ ↦ (s : ℂ) ^ p * B (x + s • ω) (fun _ ↦ v)) volume := by
  obtain ⟨R, hR⟩ := hB_cpt.isCompact.isBounded.subset_closedBall (0 : SpaceVec n)
  let S := max R 0 + ‖x‖
  have hcont : Continuous (fun s : ℝ ↦ (s : ℂ) ^ p * B (x + s • ω) (fun _ ↦ v)) :=
    (Complex.continuous_ofReal.pow p).mul
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Spacetime n) ℂ
        (fun _ ↦ v)).continuous.comp
        (hB_cont.comp (continuous_const.add (continuous_id.smul continuous_const))))
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -S) (b := S))
      fun s hs ↦ by_contra fun hnot ↦ ?_)
  have hs_gt : S < |s| := abs_gt_notMem_Icc_me hnot
  have h1 : |s| = ‖s • ω‖ := by rw [norm_smul, Real.norm_eq_abs, hω, mul_one]
  have h2 : ‖s • ω‖ ≤ ‖x + s • ω‖ + ‖x‖ := by simpa using norm_sub_le (x + s • ω) x
  have hxR : R < ‖x + s • ω‖ := by linarith [le_max_left R 0]
  have hB0 : B (x + s • ω) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
    have hb := hR hm; rw [Metric.mem_closedBall, dist_zero_right] at hb; linarith
  exact hs (by simp [hB0])

/-- Constructive extraction of the `r`-th time-moment line integral
`∫ s, s^k * timeMomentTensor r f (x + s • ω) (fun _ ↦ lightDir 1 ω)` from `M = mlrt 1 m` and the
previously recovered time moments `prevB j hj = timeMomentTensor j f` (`j < r`). -/
def mlrtMomentData {n m : ℕ} (r : ℕ) (M : ℕ → Spacetime n → SpaceVec n → ℂ)
    (prevB : (j : ℕ) → j < r → SpaceVec n → (Spacetime n) [×m]→L[ℝ] ℂ)
    (k : ℕ) (x ω : SpaceVec n) : ℂ :=
  (∫ t : ℝ, (t : ℂ) ^ r * M k (lightDir t x) ω) -
    ∑ j : Fin r, (Nat.choose r j.1 : ℂ) * (-1 : ℂ) ^ (r - j.1) *
      ∫ s : ℝ, (s : ℂ) ^ (k + (r - j.1)) * prevB j.1 j.2 (x + s • ω) (fun _ ↦ lightDir 1 ω)

/-- Function-level unfolding of `mlrtMomentData`. -/
lemma mlrtMomentData_def {n m : ℕ} (r : ℕ) (M : ℕ → Spacetime n → SpaceVec n → ℂ)
    (prevB : (j : ℕ) → j < r → SpaceVec n → (Spacetime n) [×m]→L[ℝ] ℂ) :
    mlrtMomentData r M prevB = fun k x ω ↦
      (∫ t : ℝ, (t : ℂ) ^ r * M k (lightDir t x) ω) -
        ∑ j : Fin r, (Nat.choose r j.1 : ℂ) * (-1 : ℂ) ^ (r - j.1) *
          ∫ s : ℝ, (s : ℂ) ^ (k + (r - j.1)) *
            prevB j.1 j.2 (x + s • ω) (fun _ ↦ lightDir 1 ω) := by rfl

/-- Pointwise evaluation of `mlrtMomentData`. -/
@[simp]
theorem mlrtMomentData_apply {n m : ℕ} (r : ℕ) (M : ℕ → Spacetime n → SpaceVec n → ℂ)
    (prevB : (j : ℕ) → j < r → SpaceVec n → (Spacetime n) [×m]→L[ℝ] ℂ)
    (k : ℕ) (x ω : SpaceVec n) :
    mlrtMomentData r M prevB k x ω =
      (∫ t : ℝ, (t : ℂ) ^ r * M k (lightDir t x) ω) -
        ∑ j : Fin r, (Nat.choose r j.1 : ℂ) * (-1 : ℂ) ^ (r - j.1) *
          ∫ s : ℝ, (s : ℂ) ^ (k + (r - j.1)) *
            prevB j.1 j.2 (x + s • ω) (fun _ ↦ lightDir 1 ω) := by rfl

/-- Locality of `mlrtMomentData` on `sphereBall ω₀ δ` for moments `k ≤ m`. -/
theorem mlrtMomentData_eq_of_eqOn_sphereBall {n m r : ℕ} {ω₀ : SpaceVec n} {δ : ℝ}
    {M₁ M₂ : ℕ → Spacetime n → SpaceVec n → ℂ}
    {prevB₁ prevB₂ : (j : ℕ) → j < r → SpaceVec n → (Spacetime n) [×m]→L[ℝ] ℂ}
    {k : ℕ} (hk : k ≤ m)
    (hM : ∀ k' ≤ m, ∀ tx : Spacetime n, ∀ ω' ∈ sphereBall ω₀ δ, M₁ k' tx ω' = M₂ k' tx ω')
    (hprev : ∀ (j : ℕ) (hj : j < r), prevB₁ j hj = prevB₂ j hj)
    (x : SpaceVec n) {ω : SpaceVec n} (hω : ω ∈ sphereBall ω₀ δ) :
    mlrtMomentData r M₁ prevB₁ k x ω = mlrtMomentData r M₂ prevB₂ k x ω := by
  simp only [mlrtMomentData_apply]
  congr 1
  · congr 1 with t
    rw [hM k hk (lightDir t x) ω hω]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hprev j.1 j.2]

/-- Correctness of `mlrtMomentData`: when `M k' = mlrt 1 m k' f` and
`prevB j hj = timeMomentTensor j f`, `mlrtMomentData r (fun k' ↦ mlrt 1 m k' f) prevB k x ω`
recovers `∫ s : ℝ, (s : ℂ) ^ k * timeMomentTensor r f (x + s • ω) (fun _ ↦ lightDir 1 ω)` for
`‖ω‖ = 1`. -/
theorem mlrtMomentData_eq {n m : ℕ} {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f) {r k : ℕ} (_hk : k ≤ m)
    {prevB : (j : ℕ) → j < r → SpaceVec n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hprev : ∀ (j : ℕ) (hj : j < r), prevB j hj = timeMomentTensor j f)
    (x : SpaceVec n) {ω : SpaceVec n} (hω : ‖ω‖ = 1) :
    mlrtMomentData r (fun k' ↦ mlrt 1 m k' f) prevB k x ω =
      ∫ s : ℝ, (s : ℂ) ^ k * timeMomentTensor r f (x + s • ω) (fun _ ↦ lightDir 1 ω) := by
  obtain ⟨R, _, hvanT, hvanX⟩ := exists_time_and_space_cutoff hf
  let Φ : ℝ → ℝ → ℂ := fun t s ↦
    (t : ℂ) ^ r * ((s : ℂ) ^ k * f (lightDir (t + s) (x + s • ω)) (fun _ ↦ lightDir 1 ω))
  have hΦ_cont : Continuous (Function.uncurry Φ) := by
    have harg : Continuous (fun p : ℝ × ℝ ↦ lightDir (p.1 + p.2) (x + p.2 • ω)) := by
      simp_rw [lightDir_time_space_eq_me]
      exact ((continuous_fst.add continuous_snd).smul continuous_const).add
        ((lightDirLinearCLM n).continuous.comp
          (continuous_const.add (continuous_snd.smul continuous_const)))
    have hf_cont := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Spacetime n) ℂ
      (fun _ ↦ lightDir 1 ω)).continuous.comp (hf.contDiff.continuous.comp harg)
    exact ((Complex.continuous_ofReal.comp continuous_fst).pow r).mul
      (((Complex.continuous_ofReal.comp continuous_snd).pow k).mul hf_cont)
  let S := R + ‖x‖ + 1
  let T := R + S + 1
  have hΦ_int : Integrable (Function.uncurry Φ) (volume.prod volume) := by
    refine hΦ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -T) (b := T)).prod (isCompact_Icc (a := -S) (b := S))) ?_)
    rintro ⟨t, s⟩ hts; rw [Function.mem_support] at hts; by_contra hnot
    rw [mem_prod, not_and_or] at hnot
    have hf0 : f (lightDir (t + s) (x + s • ω)) = 0 := by
      by_cases hs_gt : S < |s|
      · have h1 : |s| = ‖s • ω‖ := by rw [norm_smul, Real.norm_eq_abs, hω, mul_one]
        have h2 : ‖s • ω‖ ≤ ‖x + s • ω‖ + ‖x‖ := by simpa using norm_sub_le (x + s • ω) x
        exact hvanX (x + s • ω) (t + s) (by linarith)
      · rw [not_lt] at hs_gt
        have ht_gt := abs_gt_notMem_Icc_me (hnot.elim id fun h ↦ absurd (abs_gt_notMem_Icc_me h)
          (not_lt.mpr hs_gt))
        have htri : |t| ≤ |t + s| + |s| := by
          simpa [add_sub_cancel_right] using abs_sub (t + s) s
        exact hvanT (x + s • ω) (t + s) (by linarith)
    simp [Φ, hf0] at hts
  have hfub : (∫ t : ℝ, (t : ℂ) ^ r * mlrt 1 m k f (lightDir t x) ω) =
      ∫ s : ℝ, (s : ℂ) ^ k * ∫ t : ℝ,
        (t : ℂ) ^ r * f (lightDir (t + s) (x + s • ω)) (fun _ ↦ lightDir 1 ω) := by
    rw [show (fun t : ℝ ↦ (t : ℂ) ^ r * mlrt 1 m k f (lightDir t x) ω) =
          fun t ↦ ∫ s : ℝ, Φ t s from funext fun t ↦ by
        rw [mlrt_apply, ← integral_const_mul]; congr 1 with s
        dsimp only [Φ]; rw [lightDir_add_smul_one_me],
      integral_integral_swap hΦ_int]
    congr 1 with s; dsimp only [Φ]; rw [← integral_const_mul]; congr 1 with t; ring
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Spacetime n) ℂ
    (fun _ ↦ lightDir 1 ω)
  have hinner : ∀ s : ℝ, (∫ t : ℝ,
      (t : ℂ) ^ r * f (lightDir (t + s) (x + s • ω)) (fun _ ↦ lightDir 1 ω)) =
      ∑ j ∈ Finset.range (r + 1),
        (Nat.choose r j : ℂ) * (-1 : ℂ) ^ (r - j) * (s : ℂ) ^ (r - j) *
          timeMomentTensor j f (x + s • ω) (fun _ ↦ lightDir 1 ω) := fun s ↦ by
    have hshift := integral_add_right_eq_self (μ := volume) (fun t : ℝ ↦ ((t - s : ℝ) : ℂ) ^ r *
      f (lightDir t (x + s • ω)) (fun _ ↦ lightDir 1 ω)) s
    simp only [add_sub_cancel_right] at hshift; rw [hshift]
    have hbin : (fun u : ℝ ↦ ((u - s : ℝ) : ℂ) ^ r *
        f (lightDir u (x + s • ω)) (fun _ ↦ lightDir 1 ω)) =
        fun u : ℝ ↦ ∑ j ∈ Finset.range (r + 1),
          ((Nat.choose r j : ℂ) * (-1 : ℂ) ^ (r - j) * (s : ℂ) ^ (r - j)) *
            ((u : ℂ) ^ j * f (lightDir u (x + s • ω)) (fun _ ↦ lightDir 1 ω)) := by
      ext u; rw [Complex.ofReal_sub, sub_eq_add_neg, add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [neg_eq_neg_one_mul, mul_pow]; ring
    rw [hbin, integral_finsetSum _ fun j _ ↦ by
      simpa [L, smul_apply] using (L.integrable_comp (integrable_timeMoment_integrand j hf
        (x + s • ω))).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    have htm : (∫ u : ℝ, (u : ℂ) ^ j * f (lightDir u (x + s • ω)) (fun _ ↦ lightDir 1 ω)) =
        timeMomentTensor j f (x + s • ω) (fun _ ↦ lightDir 1 ω) := by
      change _ = L (timeMomentTensor j f (x + s • ω))
      rw [timeMomentTensor_apply, ← L.integral_comp_comm (integrable_timeMoment_integrand j hf _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by simp [L, smul_apply])
    rw [htm]
  have houter : (∫ s : ℝ, (s : ℂ) ^ k * ∑ j ∈ Finset.range (r + 1),
        (Nat.choose r j : ℂ) * (-1 : ℂ) ^ (r - j) * (s : ℂ) ^ (r - j) *
          timeMomentTensor j f (x + s • ω) (fun _ ↦ lightDir 1 ω)) =
      ∑ j ∈ Finset.range (r + 1),
        (Nat.choose r j : ℂ) * (-1 : ℂ) ^ (r - j) *
          ∫ s : ℝ, (s : ℂ) ^ (k + (r - j)) *
            timeMomentTensor j f (x + s • ω) (fun _ ↦ lightDir 1 ω) := by
    have hpt : (fun s : ℝ ↦ (s : ℂ) ^ k * ∑ j ∈ Finset.range (r + 1),
          (Nat.choose r j : ℂ) * (-1 : ℂ) ^ (r - j) * (s : ℂ) ^ (r - j) *
            timeMomentTensor j f (x + s • ω) (fun _ ↦ lightDir 1 ω)) =
        fun s : ℝ ↦ ∑ j ∈ Finset.range (r + 1),
          ((Nat.choose r j : ℂ) * (-1 : ℂ) ^ (r - j)) *
            ((s : ℂ) ^ (k + (r - j)) *
              timeMomentTensor j f (x + s • ω) (fun _ ↦ lightDir 1 ω)) := by
      ext s; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add]; ring
    rw [hpt, integral_finsetSum _ fun j _ ↦
      (integrable_spatial_line_moment (k + (r - j)) (contDiff_timeMomentTensor j hf).continuous
        (hasCompactSupport_timeMomentTensor j hf) x hω (lightDir 1 ω)).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hprev_sum : (∑ j : Fin r, (Nat.choose r j.1 : ℂ) * (-1 : ℂ) ^ (r - j.1) *
        ∫ s : ℝ, (s : ℂ) ^ (k + (r - j.1)) *
          prevB j.1 j.2 (x + s • ω) (fun _ ↦ lightDir 1 ω)) =
      ∑ j ∈ Finset.range r, (Nat.choose r j : ℂ) * (-1 : ℂ) ^ (r - j) *
        ∫ s : ℝ, (s : ℂ) ^ (k + (r - j)) *
          timeMomentTensor j f (x + s • ω) (fun _ ↦ lightDir 1 ω) :=
    (Finset.sum_congr rfl fun (j : Fin r) _ ↦ by rw [hprev j.1 j.2]).trans
      (Fin.sum_univ_eq_sum_range (fun j ↦ (Nat.choose r j : ℂ) * (-1 : ℂ) ^ (r - j) *
        ∫ s : ℝ, (s : ℂ) ^ (k + (r - j)) *
          timeMomentTensor j f (x + s • ω) (fun _ ↦ lightDir 1 ω)) r)
  rw [mlrtMomentData_apply, hfub]
  simp_rw [hinner]
  rw [houter, Finset.sum_range_succ, hprev_sum, add_sub_cancel_left]
  simp

end TimeMomentData

section MomentHyperplaneFourier

/-- Orthogonal hyperplane Fourier transform
`∫_{y ∈ ω^⊥} exp(-i ⟨y, ξ⟩) D(y, ω) dy` of a spatial line-moment data function `D`. -/
def momentHyperplaneFourier {n : ℕ} (D : SpaceVec n → SpaceVec n → ℂ)
    (ξ ω : SpaceVec n) : ℂ :=
  ∫ y : ↥(orthogonalHyperplane ω),
    Complex.exp (-Complex.I * (⟪y.1, ξ⟫_ℝ : ℂ)) * D y.1 ω

/-- Function-level unfolding of `momentHyperplaneFourier`. -/
lemma momentHyperplaneFourier_def {n : ℕ} (D : SpaceVec n → SpaceVec n → ℂ) :
    momentHyperplaneFourier D = fun ξ ω ↦
      ∫ y : ↥(orthogonalHyperplane ω),
        Complex.exp (-Complex.I * (⟪y.1, ξ⟫_ℝ : ℂ)) * D y.1 ω := by rfl

/-- Pointwise evaluation of `momentHyperplaneFourier`. -/
@[simp]
theorem momentHyperplaneFourier_apply {n : ℕ} (D : SpaceVec n → SpaceVec n → ℂ)
    (ξ ω : SpaceVec n) :
    momentHyperplaneFourier D ξ ω =
      ∫ y : ↥(orthogonalHyperplane ω),
        Complex.exp (-Complex.I * (⟪y.1, ξ⟫_ℝ : ℂ)) * D y.1 ω := by rfl

/-- Locality of `momentHyperplaneFourier` in `D · ω` at fixed `ω`. -/
theorem momentHyperplaneFourier_eq_of_eqOn {n : ℕ} {D₁ D₂ : SpaceVec n → SpaceVec n → ℂ}
    {ξ ω : SpaceVec n} (heq : ∀ x : SpaceVec n, D₁ x ω = D₂ x ω) :
    momentHyperplaneFourier D₁ ξ ω = momentHyperplaneFourier D₂ ξ ω := by
  simp only [momentHyperplaneFourier_apply]
  congr 1 with y
  rw [heq y.1]

/-- Identification of `momentHyperplaneFourier D ξ ω` with `spatialMomentFourier 1 k B ξ ω` when
`D x ω = ∫ s, s^k * B (x + s • ω) (fun _ ↦ lightDir 1 ω)` and `ξ ⊥ ω`, `‖ω‖ = 1`. -/
theorem momentHyperplaneFourier_eq_spatialMomentFourier {n m : ℕ} (k : ℕ)
    {D : SpaceVec n → SpaceVec n → ℂ} {B : SpaceVec n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hB_cd : ContDiff ℝ (⊤ : ℕ∞) B) (hB_cpt : HasCompactSupport B)
    (hB_sym : ∀ x, B x ∈ SymmetricTensorSpace (Spacetime n) m)
    {ξ ω : SpaceVec n} (hω : ‖ω‖ = 1) (hξω : ⟪ξ, ω⟫_ℝ = 0)
    (hD : ∀ x : SpaceVec n,
      D x ω = ∫ s : ℝ, (s : ℂ) ^ k * B (x + s • ω) (fun _ ↦ lightDir 1 ω)) :
    momentHyperplaneFourier D ξ ω = spatialMomentFourier 1 k B ξ ω := by
  have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)
  let g : (l : Fin (m + 1)) → SpaceVec n → (SpaceVec n) [×l.1]→L[ℝ] ℂ :=
    fun l z ↦ spacetimeToSpatialSlice l.1 (Nat.le_of_lt_succ l.isLt) (B z)
  have hg_sp : ∀ l : Fin (m + 1), IsSmoothCompactSpatialTensor n l.1 (g l) := fun l ↦ by
    have hfun : g l = fun z ↦
        spacetimeToSpatialSliceCLM n m l.1 (Nat.le_of_lt_succ l.isLt) (B z) := by
      ext z v; simp [g]
    exact ⟨hfun ▸ ((spacetimeToSpatialSliceCLM n m l.1 _).restrictScalars ℝ).contDiff.comp hB_cd,
      hfun ▸ hB_cpt.comp_left (spacetimeToSpatialSliceCLM n m l.1 _).map_zero,
      fun z ↦ spacetimeToSpatialSlice_mem_symmetricTensorSpace _ (hB_sym z)⟩
  have hD_sum : ∀ x : SpaceVec n, D x ω =
      ∑ l : Fin (m + 1), ((Nat.choose m l.1 : ℝ) * (1 : ℝ) ^ (m - l.1) : ℂ) *
        spatialMRT l.1 k (g l) x ω := fun x ↦ by
    rw [hD x]
    have hpt : (fun s : ℝ ↦ (s : ℂ) ^ k * B (x + s • ω) (fun _ ↦ lightDir 1 ω)) =
        fun s : ℝ ↦ ∑ l : Fin (m + 1), ((Nat.choose m l.1 : ℝ) * (1 : ℝ) ^ (m - l.1) : ℂ) *
          ((s : ℂ) ^ k * g l (x + s • ω) (fun _ ↦ ω)) := by
      ext s
      rw [apply_lightDir_eq_sum_spacetimeToSpatialSlice (hB_sym (x + s • ω)) 1 ω, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [g]; push_cast; ring
    rw [hpt, integral_finsetSum _ fun l _ ↦
      (integrable_spatialMRT_integrand k (hg_sp l) x hω_ne).const_mul _]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul, ← spatialMRT_apply]
  rw [spatialMomentFourier_eq_orthogonalHyperplane 1 k hB_cd hB_cpt hB_sym ξ hω hξω,
    momentHyperplaneFourier_apply]
  congr 1 with y
  rw [hD_sum y.1]

end MomentHyperplaneFourier

section GreatCircleInterpolation

private lemma cmm_linear_comb_trig_me {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : ℕ}
    (T : E [×l]→L[ℝ] ℂ) (a b : ℝ) (ω₁ u₂ : E) :
    T (fun _ ↦ a • ω₁ + b • u₂) = ∑ s : Finset (Fin l),
      ((a : ℂ) ^ s.card * (b : ℂ) ^ (l - s.card)) *
        T (s.piecewise (fun _ ↦ ω₁) (fun _ ↦ u₂)) := by
  have hsplit : (fun _ : Fin l ↦ a • ω₁ + b • u₂) =
      (fun _ ↦ a • ω₁) + (fun _ ↦ b • u₂) := rfl
  rw [hsplit, T.map_add_univ]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hvec : s.piecewise (fun _ ↦ a • ω₁) (fun _ ↦ b • u₂) =
      fun j ↦ (if j ∈ s then a else b) • s.piecewise (fun _ ↦ ω₁) (fun _ ↦ u₂) j := by
    ext j; by_cases hj : j ∈ s <;> simp [Finset.piecewise, hj]
  rw [hvec, T.map_smul_univ, Complex.real_smul]
  have hprod : (∏ j : Fin l, if j ∈ s then a else b) = a ^ s.card * b ^ (l - s.card) := by
    simp only [Finset.prod_ite, Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter]
    congr 2
    rw [Finset.filter_not, Finset.card_sdiff]
    simp [Finset.card_univ, Fintype.card_fin]
  rw [hprod, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow]

private abbrev CircleIdx (m k : ℕ) : Type := Σ l : Fin (m + 1), Fin (k + 1) × Finset (Fin l.1)

private def circlePPow {m k : ℕ} (p : CircleIdx m k) : ℕ := p.2.1.1 + p.2.2.card

private def circleQPow {m k : ℕ} (p : CircleIdx m k) : ℕ :=
  (k - p.2.1.1) + (p.1.1 - p.2.2.card)

private lemma circlePPow_add_circleQPow_le {m k : ℕ} (p : CircleIdx m k) :
    circlePPow p + circleQPow p ≤ k + m := by
  have h1 : p.2.1.1 ≤ k := Nat.le_of_lt_succ p.2.1.isLt
  have h2 : p.2.2.card ≤ p.1.1 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have h3 : p.1.1 ≤ m := Nat.le_of_lt_succ p.1.isLt
  dsimp only [circlePPow, circleQPow]
  omega

private def circleTermCoeff {n m : ℕ} (k : ℕ) (B : SpaceVec n → (Spacetime n) [×m]→L[ℝ] ℂ)
    (ξ ω₁ u₂ : SpaceVec n) (p : CircleIdx m k) : ℂ :=
  ((Nat.choose m p.1.1 : ℝ) * (1 : ℝ) ^ (m - p.1.1) : ℂ) * (Nat.choose k p.2.1.1 : ℂ) *
    ∫ x : SpaceVec n, Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) *
      ((⟪x, ω₁⟫_ℝ : ℂ) ^ p.2.1.1 * (⟪x, u₂⟫_ℝ : ℂ) ^ (k - p.2.1.1)) *
      spacetimeToSpatialSlice p.1.1 (Nat.le_of_lt_succ p.1.isLt) (B x)
        (p.2.2.piecewise (fun _ ↦ ω₁) (fun _ ↦ u₂))

private lemma norm_greatCircle_eq_one {n : ℕ} {ω₁ u₂ : SpaceVec n}
    (hω₁ : ‖ω₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₂ω₁ : ⟪u₂, ω₁⟫_ℝ = 0) (θ : ℝ) :
    ‖Real.cos θ • ω₁ + Real.sin θ • u₂‖ = 1 := by
  have hsq : ‖Real.cos θ • ω₁ + Real.sin θ • u₂‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, real_inner_comm u₂ ω₁, hu₂ω₁,
      mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, hω₁, hu₂, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])

private lemma spatialMomentFourier_eq_integral_of_orth {n m : ℕ} (c : ℝ) (k : ℕ)
    {B : SpaceVec n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hB_cd : ContDiff ℝ (⊤ : ℕ∞) B) (hB_cpt : HasCompactSupport B)
    (hB_sym : ∀ x, B x ∈ SymmetricTensorSpace (Spacetime n) m)
    {ξ ω : SpaceVec n} (hω : ‖ω‖ = 1) (hξω : ⟪ξ, ω⟫_ℝ = 0) :
    spatialMomentFourier c k B ξ ω =
      ∫ x : SpaceVec n, Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) *
        ((⟪x, ω⟫_ℝ : ℂ) ^ k * ∑ l : Fin (m + 1),
          ((Nat.choose m l.1 : ℝ) * c ^ (m - l.1) : ℂ) *
            spacetimeToSpatialSlice l.1 (Nat.le_of_lt_succ l.isLt) (B x) (fun _ ↦ ω)) := by
  let g : (l : Fin (m + 1)) → SpaceVec n → (SpaceVec n) [×l.1]→L[ℝ] ℂ :=
    fun l z ↦ spacetimeToSpatialSlice l.1 (Nat.le_of_lt_succ l.isLt) (B z)
  have hg_sp : ∀ l : Fin (m + 1), IsSmoothCompactSpatialTensor n l.1 (g l) := fun l ↦ by
    have hfun : g l = fun z ↦
        spacetimeToSpatialSliceCLM n m l.1 (Nat.le_of_lt_succ l.isLt) (B z) := by
      ext z v; simp [g]
    exact ⟨hfun ▸ ((spacetimeToSpatialSliceCLM n m l.1 _).restrictScalars ℝ).contDiff.comp hB_cd,
      hfun ▸ hB_cpt.comp_left (spacetimeToSpatialSliceCLM n m l.1 _).map_zero,
      fun z ↦ spacetimeToSpatialSlice_mem_symmetricTensorSpace _ (hB_sym z)⟩
  let Φ : SpaceVec n → ℂ := fun x ↦ Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) *
    ((⟪x, ω⟫_ℝ : ℂ) ^ k * ∑ l : Fin (m + 1),
      ((Nat.choose m l.1 : ℝ) * c ^ (m - l.1) : ℂ) * g l x (fun _ ↦ ω))
  have hΦ_cont : Continuous Φ := by
    refine Continuous.mul (by fun_prop) (Continuous.mul (by fun_prop) (continuous_finsetSum _
      fun l _ ↦ continuous_const.mul ((ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin l.1 ↦ SpaceVec n) ℂ (fun _ ↦ ω)).continuous.comp
          (hg_sp l).contDiff.continuous)))
  have hΦ_cpt : HasCompactSupport Φ := by
    obtain ⟨R, hR⟩ := hB_cpt.isCompact.isBounded.subset_closedBall (0 : SpaceVec n)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : SpaceVec n) R)
      fun x hx ↦ ?_
    rw [Function.mem_support] at hx; rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt; rw [not_le] at hlt
    have hBx0 : B x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have hb := hR hm; rw [Metric.mem_closedBall, dist_zero_right] at hb; linarith
    simp [Φ, g, hBx0] at hx
  have hΦ_int : Integrable Φ volume := hΦ_cont.integrable_of_hasCompactSupport hΦ_cpt
  have hΦ_prod : Integrable (fun sy : ℝ × ↥(orthogonalHyperplane ω) ↦ Φ (sy.1 • ω + sy.2.1))
      (volume.prod volume) :=
    ((measurePreserving_orthogonalSliceMeasurableEquiv ω hω).integrable_comp_emb
      (orthogonalSliceMeasurableEquiv ω hω).measurableEmbedding).mpr hΦ_int
  have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)
  have hinner_ωξ : ⟪ω, ξ⟫_ℝ = 0 := by rwa [real_inner_comm]
  have h_eq : (∫ x : SpaceVec n, Φ x) =
      ∫ y : ↥(orthogonalHyperplane ω), Complex.exp (-Complex.I * (⟪y.1, ξ⟫_ℝ : ℂ)) *
        ∑ l : Fin (m + 1), ((Nat.choose m l.1 : ℝ) * c ^ (m - l.1) : ℂ) *
          spatialMRT l.1 k (g l) y.1 ω := by
    rw [integral_comp_orthogonalSlice ω hω hΦ_int, integral_integral_swap hΦ_prod]
    congr 1 with y
    have hpt : (fun s : ℝ ↦ Φ (s • ω + y.1)) = fun s : ℝ ↦
        ∑ l : Fin (m + 1), (Complex.exp (-Complex.I * (⟪y.1, ξ⟫_ℝ : ℂ)) *
          ((Nat.choose m l.1 : ℝ) * c ^ (m - l.1) : ℂ)) *
          ((s : ℂ) ^ k * g l (y.1 + s • ω) (fun _ ↦ ω)) := by
      ext s; dsimp only [Φ]
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hinner_ωξ, mul_zero, zero_add,
        inner_smul_add_orthogonalHyperplane ω hω, add_comm (s • ω) y.1, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
    rw [hpt, integral_finsetSum _ fun l _ ↦
      (integrable_spatialMRT_integrand k (hg_sp l) y.1 hω_ne).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul, ← spatialMRT_apply]
    ring
  rw [spatialMomentFourier_eq_orthogonalHyperplane c k hB_cd hB_cpt hB_sym ξ hω hξω]
  exact h_eq.symm

private lemma spatialMomentFourier_circle_eq_trigSum {n m : ℕ} (k : ℕ)
    {B : SpaceVec n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hB_cd : ContDiff ℝ (⊤ : ℕ∞) B) (hB_cpt : HasCompactSupport B)
    (hB_sym : ∀ x, B x ∈ SymmetricTensorSpace (Spacetime n) m)
    {ξ ω₁ u₂ : SpaceVec n} (hω₁ : ‖ω₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hu₂ω₁ : ⟪u₂, ω₁⟫_ℝ = 0) (hξω₁ : ⟪ξ, ω₁⟫_ℝ = 0) (hξu₂ : ⟪ξ, u₂⟫_ℝ = 0) (θ : ℝ) :
    spatialMomentFourier 1 k B ξ (Real.cos θ • ω₁ + Real.sin θ • u₂) =
      ∑ p : CircleIdx m k, circleTermCoeff k B ξ ω₁ u₂ p *
        ((Real.cos θ : ℂ) ^ circlePPow p * (Real.sin θ : ℂ) ^ circleQPow p) := by
  have hγ_norm : ‖Real.cos θ • ω₁ + Real.sin θ • u₂‖ = 1 :=
    norm_greatCircle_eq_one hω₁ hu₂ hu₂ω₁ θ
  have hγ_orth : ⟪ξ, Real.cos θ • ω₁ + Real.sin θ • u₂⟫_ℝ = 0 := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, hξω₁, hξu₂, mul_zero, mul_zero,
      add_zero]
  rw [spatialMomentFourier_eq_integral_of_orth 1 k hB_cd hB_cpt hB_sym hγ_norm hγ_orth]
  let γ := Real.cos θ • ω₁ + Real.sin θ • u₂
  have hpt : (fun x : SpaceVec n ↦ Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) *
      ((⟪x, γ⟫_ℝ : ℂ) ^ k * ∑ l : Fin (m + 1),
        ((Nat.choose m l.1 : ℝ) * (1 : ℝ) ^ (m - l.1) : ℂ) *
          spacetimeToSpatialSlice l.1 (Nat.le_of_lt_succ l.isLt) (B x) (fun _ ↦ γ))) =
      fun x : SpaceVec n ↦ ∑ p : CircleIdx m k,
        (((Real.cos θ : ℂ) ^ circlePPow p * (Real.sin θ : ℂ) ^ circleQPow p) *
          (((Nat.choose m p.1.1 : ℝ) * (1 : ℝ) ^ (m - p.1.1) : ℂ) *
            (Nat.choose k p.2.1.1 : ℂ))) *
        (Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) *
          ((⟪x, ω₁⟫_ℝ : ℂ) ^ p.2.1.1 * (⟪x, u₂⟫_ℝ : ℂ) ^ (k - p.2.1.1)) *
          spacetimeToSpatialSlice p.1.1 (Nat.le_of_lt_succ p.1.isLt) (B x)
            (p.2.2.piecewise (fun _ ↦ ω₁) (fun _ ↦ u₂))) := by
    ext x
    have hpow : (⟪x, γ⟫_ℝ : ℂ) ^ k = ∑ j : Fin (k + 1),
        (Nat.choose k j.1 : ℂ) * ((Real.cos θ : ℂ) ^ j.1 * (Real.sin θ : ℂ) ^ (k - j.1)) *
          ((⟪x, ω₁⟫_ℝ : ℂ) ^ j.1 * (⟪x, u₂⟫_ℝ : ℂ) ^ (k - j.1)) := by
      have hlin : (⟪x, γ⟫_ℝ : ℂ) =
          (Real.cos θ : ℂ) * (⟪x, ω₁⟫_ℝ : ℂ) + (Real.sin θ : ℂ) * (⟪x, u₂⟫_ℝ : ℂ) := by
        dsimp only [γ]; rw [inner_add_right, inner_smul_right, inner_smul_right]; push_cast; rfl
      rw [hlin, add_pow, Fin.sum_univ_eq_sum_range (fun j ↦ (Nat.choose k j : ℂ) *
        ((Real.cos θ : ℂ) ^ j * (Real.sin θ : ℂ) ^ (k - j)) *
        ((⟪x, ω₁⟫_ℝ : ℂ) ^ j * (⟪x, u₂⟫_ℝ : ℂ) ^ (k - j)))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [mul_pow, mul_pow]; ring
    rw [hpow]
    conv_rhs => rw [Fintype.sum_sigma]; simp only [Fintype.sum_prod_type]
    dsimp only [γ]
    simp_rw [cmm_linear_comb_trig_me]
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [circlePPow, circleQPow]; rw [pow_add, pow_add]; ring
  rw [hpt, integral_finsetSum _ fun p _ ↦
    (integrable_spatialSlice_piece k p.2.1.1 p.1.1 (Nat.le_of_lt_succ p.1.isLt) hB_cd hB_cpt
      ξ ω₁ u₂ _).const_mul _]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_const_mul]; dsimp only [circleTermCoeff]; ring

private lemma norm_greatCircle_sub_le {n : ℕ} {ω₁ u₂ : SpaceVec n}
    (hω₁ : ‖ω₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₂ω₁ : ⟪u₂, ω₁⟫_ℝ = 0) (θ : ℝ) :
    ‖Real.cos θ • ω₁ + Real.sin θ • u₂ - ω₁‖ ≤ |θ| := by
  have hdiff : Real.cos θ • ω₁ + Real.sin θ • u₂ - ω₁ =
      (Real.cos θ - 1) • ω₁ + Real.sin θ • u₂ := by
    rw [sub_smul, one_smul]; abel
  have hsq : ‖Real.cos θ • ω₁ + Real.sin θ • u₂ - ω₁‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [hdiff, norm_add_sq_real, inner_smul_left, inner_smul_right, real_inner_comm u₂ ω₁, hu₂ω₁,
      mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, hω₁, hu₂, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ from by ring] at h2
      linarith [Real.cos_sq_add_sin_sq (θ / 2)]
    have htrig := Real.cos_sq_add_sin_sq θ
    linarith [show (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = 2 - 2 * Real.cos θ by
      linear_combination htrig]
  have habs : |2 * Real.sin (θ / 2)| ≤ |θ| := by
    rw [abs_mul, abs_two]
    calc 2 * |Real.sin (θ / 2)| ≤ 2 * |θ / 2| := mul_le_mul_of_nonneg_left
          (Real.abs_sin_le_abs (x := θ / 2)) zero_le_two
      _ = |θ| := by rw [abs_div, abs_two]; ring
  have hsq_le : ‖Real.cos θ • ω₁ + Real.sin θ • u₂ - ω₁‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [hsq, ← sq_abs (2 * Real.sin (θ / 2))]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  nlinarith [norm_nonneg (Real.cos θ • ω₁ + Real.sin θ • u₂ - ω₁), abs_nonneg θ]

private lemma greatCircle_step_mem_sphereBall {n : ℕ} {ω₀ ω₁ u₂ : SpaceVec n} {δ : ℝ}
    (hω₁ : ω₁ ∈ sphereBall ω₀ δ) (hu₂ : ‖u₂‖ = 1) (hu₂ω₁ : ⟪u₂, ω₁⟫_ℝ = 0)
    (N : ℕ) (j : Fin (2 * N + 1)) :
    let ε := δ - ‖ω₁ - ω₀‖
    let h := min (ε / (2 * N + 2 : ℝ)) (Real.pi / (2 * N + 2 : ℝ))
    Real.cos ((j.1 : ℝ) * h) • ω₁ + Real.sin ((j.1 : ℝ) * h) • u₂ ∈ sphereBall ω₀ δ := by
  intro ε h
  obtain ⟨hω₁_norm, hω₁_dist⟩ := (mem_sphereBall_iff ω₀ δ ω₁).mp hω₁
  have hε_pos : 0 < ε := sub_pos.mpr hω₁_dist
  have hden_pos : (0 : ℝ) < (2 * N + 2 : ℝ) := by positivity
  have hh_pos : 0 < h := lt_min (div_pos hε_pos hden_pos) (div_pos Real.pi_pos hden_pos)
  have hj_lt : (j.1 : ℝ) < (2 * N + 2 : ℝ) := by
    exact_mod_cast lt_trans j.isLt (by omega : 2 * N + 1 < 2 * N + 2)
  have hjh_nonneg : 0 ≤ (j.1 : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh_pos.le
  have hjh_lt : (j.1 : ℝ) * h < ε := by
    have h1 : (j.1 : ℝ) * h < (2 * N + 2 : ℝ) * h := mul_lt_mul_of_pos_right hj_lt hh_pos
    have h2 : (2 * N + 2 : ℝ) * h ≤ (2 * N + 2 : ℝ) * (ε / (2 * N + 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hden_pos.le
    rw [mul_div_cancel₀ _ hden_pos.ne'] at h2
    linarith
  rw [mem_sphereBall_iff]
  refine ⟨norm_greatCircle_eq_one hω₁_norm hu₂ hu₂ω₁ ((j.1 : ℝ) * h), ?_⟩
  have htri : ‖Real.cos ((j.1 : ℝ) * h) • ω₁ + Real.sin ((j.1 : ℝ) * h) • u₂ - ω₀‖ ≤
      ‖Real.cos ((j.1 : ℝ) * h) • ω₁ + Real.sin ((j.1 : ℝ) * h) • u₂ - ω₁‖ + ‖ω₁ - ω₀‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le
      (Real.cos ((j.1 : ℝ) * h) • ω₁ + Real.sin ((j.1 : ℝ) * h) • u₂ - ω₁) (ω₁ - ω₀)
  have hstep := norm_greatCircle_sub_le hω₁_norm hu₂ hu₂ω₁ ((j.1 : ℝ) * h)
  rw [abs_of_nonneg hjh_nonneg] at hstep
  linarith

private lemma injOn_circleNodes {N : ℕ} {h : ℝ} (hh_pos : 0 < h)
    (hh_le : h ≤ Real.pi / (2 * N + 2 : ℝ)) :
    Set.InjOn (fun j : Fin (2 * N + 1) ↦ Complex.exp (Complex.I * ((j.1 : ℝ) * h : ℂ)))
      ↑(Finset.univ : Finset (Fin (2 * N + 1))) := by
  intro j₁ _ j₂ _ heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨q, hq⟩ := heq
  have him := congrArg Complex.im hq
  simp only [Complex.ofReal_natCast, Complex.mul_im, Complex.I_re, Complex.natCast_re,
    Complex.ofReal_im, mul_zero, Complex.natCast_im, Complex.ofReal_re, zero_mul, add_zero,
    Complex.I_im, Complex.mul_re, sub_zero, one_mul, zero_add, Complex.add_im,
    Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat, mul_one, Complex.intCast_im,
    sub_self] at him
  have hden_pos : (0 : ℝ) < (2 * N + 2 : ℝ) := by positivity
  have hj₁ : (j₁.1 : ℝ) < (2 * N + 2 : ℝ) := by
    exact_mod_cast lt_trans j₁.isLt (by omega : 2 * N + 1 < 2 * N + 2)
  have hj₂ : (j₂.1 : ℝ) < (2 * N + 2 : ℝ) := by
    exact_mod_cast lt_trans j₂.isLt (by omega : 2 * N + 1 < 2 * N + 2)
  have hdiff_lt : |((j₁.1 : ℝ) - (j₂.1 : ℝ)) * h| < 2 * Real.pi := by
    have hdiff_abs : |(j₁.1 : ℝ) - (j₂.1 : ℝ)| < (2 * N + 2 : ℝ) := by
      rw [abs_lt]; constructor <;> linarith [show (0 : ℝ) ≤ j₁.1 from Nat.cast_nonneg _,
        show (0 : ℝ) ≤ j₂.1 from Nat.cast_nonneg _]
    rw [abs_mul, abs_of_pos hh_pos]
    calc |(j₁.1 : ℝ) - (j₂.1 : ℝ)| * h
        < (2 * N + 2 : ℝ) * h := mul_lt_mul_of_pos_right hdiff_abs hh_pos
      _ ≤ (2 * N + 2 : ℝ) * (Real.pi / (2 * N + 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hh_le hden_pos.le
      _ = Real.pi := mul_div_cancel₀ _ hden_pos.ne'
      _ < 2 * Real.pi := by linarith [Real.pi_pos]
  have hq0 : q = 0 := by
    by_contra hqne
    have hq1 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hqne
    have hbd : 2 * Real.pi ≤ |(q : ℝ) * (2 * Real.pi)| := by
      rw [abs_mul, abs_of_pos (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    have heq_real : ((j₁.1 : ℝ) - (j₂.1 : ℝ)) * h = (q : ℝ) * (2 * Real.pi) := by
      linarith
    rw [heq_real] at hdiff_lt
    linarith
  have hdiff0 : ((j₁.1 : ℝ) - (j₂.1 : ℝ)) * h = 0 := by
    rw [hq0] at him; simp only [Int.cast_zero, zero_mul, add_zero] at him; linarith
  have hval : (j₁.1 : ℝ) = (j₂.1 : ℝ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_right hh_pos.ne')
  exact Fin.ext (by exact_mod_cast hval)

private lemma exp_mul_I_mul_cos_sin (θ : ℝ) :
    let w := Complex.exp (Complex.I * (θ : ℂ))
    w * (Real.cos θ : ℂ) = (1 / 2 : ℂ) * (w ^ 2 + 1) ∧
      w * (Real.sin θ : ℂ) = (2 * Complex.I)⁻¹ * (w ^ 2 - 1) := by
  intro w
  have hw : w = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    dsimp only [w]; rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hw_inv : w⁻¹ = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    dsimp only [w]
    rw [← Complex.exp_neg, show -(Complex.I * (θ : ℂ)) = (-(θ : ℂ)) * Complex.I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hcos2 : 2 * (Real.cos θ : ℂ) = w + w⁻¹ := by rw [hw_inv, hw]; ring
  have hsin2 : 2 * Complex.I * (Real.sin θ : ℂ) = w - w⁻¹ := by rw [hw_inv, hw]; ring
  constructor
  · have hmul := congrArg (w * ·) hcos2
    simp only [mul_add, mul_inv_cancel₀ hw_ne] at hmul
    linear_combination (1 / 2 : ℂ) * hmul
  · have hmul := congrArg (w * ·) hsin2
    simp only [mul_sub, mul_inv_cancel₀ hw_ne] at hmul
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    calc w * (Real.sin θ : ℂ)
        = (2 * Complex.I)⁻¹ * (w * (2 * Complex.I * (Real.sin θ : ℂ))) := by
          field_simp [h2I]
      _ = (2 * Complex.I)⁻¹ * (w ^ 2 - 1) := by rw [hmul]; ring

/-- Constructive recovery of `spatialMomentFourier 1 k B ξ ω` for any `ξ ∈ partialConeVecs ω₀ δ`
and any unit `ω ⊥ ξ` (`3 ≤ n`) from hyperplane data `momentHyperplaneFourier D ξ ω'` on
`ω' ∈ sphereBall ω₀ δ`, using trigonometric-polynomial Lagrange interpolation on `2 * (k + m) + 1`
equispaced nodes along the great circle through `ω₁ ∈ sphereBall ω₀ δ ∩ ξ^⊥` and `ω`. -/
def reconMomentFourier (n m : ℕ) (ω₀ : SpaceVec n) (δ : ℝ) (k : ℕ)
    (D : SpaceVec n → SpaceVec n → ℂ) (ξ ω : SpaceVec n) : ℂ := by
  classical
  exact if hcond : 3 ≤ n ∧ 0 < δ ∧ ‖ω₀‖ = 1 ∧ ξ ∈ partialConeVecs ω₀ δ ∧ ‖ω‖ = 1 ∧ ⟪ξ, ω⟫_ℝ = 0
  then
    let hξ := (mem_partialConeVecs_iff ω₀ δ ξ).mp hcond.2.2.2.1
    let ω₁ := hξ.2.choose
    let hω₁_mem := (mem_sphereBall_iff ω₀ δ ω₁).mp hξ.2.choose_spec.1
    let hex := exists_unit_orth_plane_and_angle hcond.1 hξ.1 hω₁_mem.1 hξ.2.choose_spec.2
      hcond.2.2.2.2.1 hcond.2.2.2.2.2
    let u₂ := hex.choose
    let θ₂ := hex.choose_spec.choose
    let N := k + m
    let ε := δ - ‖ω₁ - ω₀‖
    let h := min (ε / (2 * N + 2 : ℝ)) (Real.pi / (2 * N + 2 : ℝ))
    let z : Fin (2 * N + 1) → ℂ := fun j ↦ Complex.exp (Complex.I * ((j.1 : ℝ) * h : ℂ))
    let γ : ℝ → SpaceVec n := fun θ ↦ Real.cos θ • ω₁ + Real.sin θ • u₂
    Complex.exp (-Complex.I * ((N : ℝ) * θ₂ : ℂ)) *
      (Lagrange.interpolate Finset.univ z fun j ↦
        z j ^ N * momentHyperplaneFourier D ξ (γ ((j.1 : ℝ) * h))).eval
        (Complex.exp (Complex.I * (θ₂ : ℂ)))
  else 0

/-- `reconMomentFourier` depends only on the values `D x ω'` for `ω' ∈ sphereBall ω₀ δ`. -/
theorem reconMomentFourier_eq_of_eqOn_sphereBall {n m : ℕ} {ω₀ : SpaceVec n} {δ : ℝ} {k : ℕ}
    {D₁ D₂ : SpaceVec n → SpaceVec n → ℂ}
    (heq : ∀ (x : SpaceVec n), ∀ ω' ∈ sphereBall ω₀ δ, D₁ x ω' = D₂ x ω') :
    reconMomentFourier n m ω₀ δ k D₁ = reconMomentFourier n m ω₀ δ k D₂ := by
  classical
  ext ξ ω
  by_cases hcond : 3 ≤ n ∧ 0 < δ ∧ ‖ω₀‖ = 1 ∧ ξ ∈ partialConeVecs ω₀ δ ∧ ‖ω‖ = 1 ∧ ⟪ξ, ω⟫_ℝ = 0
  · simp only [reconMomentFourier, dite_eq_left hcond]
    congr 2
    refine Lagrange.interpolate_eq_of_values_eq_on _ _ fun j _ ↦ ?_
    congr 1
    let hξ := (mem_partialConeVecs_iff ω₀ δ ξ).mp hcond.2.2.2.1
    let ω₁ := hξ.2.choose
    let hω₁_mem := (mem_sphereBall_iff ω₀ δ ω₁).mp hξ.2.choose_spec.1
    let hex := exists_unit_orth_plane_and_angle hcond.1 hξ.1 hω₁_mem.1 hξ.2.choose_spec.2
      hcond.2.2.2.2.1 hcond.2.2.2.2.2
    let u₂ := hex.choose
    have hplane := hex.choose_spec.choose_spec
    have hmem := greatCircle_step_mem_sphereBall hξ.2.choose_spec.1 hplane.1 hplane.2.1 (k + m) j
    exact momentHyperplaneFourier_eq_of_eqOn fun x ↦ heq x _ hmem
  · simp only [reconMomentFourier, dite_eq_right hcond]

/-- Exactness of `reconMomentFourier`: when `D x ω' = ∫ s, s^k * B (x + s • ω') (1, ω')` for
all `ω' ∈ sphereBall ω₀ δ`,
`reconMomentFourier n m ω₀ δ k D ξ ω = spatialMomentFourier 1 k B ξ ω`. -/
theorem reconMomentFourier_eq {n m : ℕ} (hn : 3 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    {ω₀ : SpaceVec n} (hω₀ : ‖ω₀‖ = 1) (k : ℕ) {D : SpaceVec n → SpaceVec n → ℂ}
    {B : SpaceVec n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hB_cd : ContDiff ℝ (⊤ : ℕ∞) B) (hB_cpt : HasCompactSupport B)
    (hB_sym : ∀ x, B x ∈ SymmetricTensorSpace (Spacetime n) m)
    {ξ : SpaceVec n} (hξ : ξ ∈ partialConeVecs ω₀ δ)
    {ω : SpaceVec n} (hω : ‖ω‖ = 1) (hξω : ⟪ξ, ω⟫_ℝ = 0)
    (hD : ∀ (x : SpaceVec n), ∀ ω' ∈ sphereBall ω₀ δ,
      D x ω' = ∫ s : ℝ, (s : ℂ) ^ k * B (x + s • ω') (fun _ ↦ lightDir 1 ω')) :
    reconMomentFourier n m ω₀ δ k D ξ ω = spatialMomentFourier 1 k B ξ ω := by
  classical
  have hcond : 3 ≤ n ∧ 0 < δ ∧ ‖ω₀‖ = 1 ∧ ξ ∈ partialConeVecs ω₀ δ ∧ ‖ω‖ = 1 ∧ ⟪ξ, ω⟫_ℝ = 0 :=
    ⟨hn, hδ, hω₀, hξ, hω, hξω⟩
  simp only [reconMomentFourier, dite_eq_left hcond]
  set hξ_parts := (mem_partialConeVecs_iff ω₀ δ ξ).mp hcond.2.2.2.1
  set ω₁ := hξ_parts.2.choose
  set hω₁_spec := hξ_parts.2.choose_spec
  set hω₁_mem := (mem_sphereBall_iff ω₀ δ ω₁).mp hω₁_spec.1
  set hex := exists_unit_orth_plane_and_angle hcond.1 hξ_parts.1 hω₁_mem.1 hω₁_spec.2
    hcond.2.2.2.2.1 hcond.2.2.2.2.2
  set u₂ := hex.choose
  set θ₂ := hex.choose_spec.choose
  have hplane := hex.choose_spec.choose_spec
  set N := k + m
  set ε := δ - ‖ω₁ - ω₀‖
  set h := min (ε / (2 * N + 2 : ℝ)) (Real.pi / (2 * N + 2 : ℝ))
  let z : Fin (2 * N + 1) → ℂ := fun j ↦ Complex.exp (Complex.I * ((j.1 : ℝ) * h : ℂ))
  let γ : ℝ → SpaceVec n := fun θ ↦ Real.cos θ • ω₁ + Real.sin θ • u₂
  let cosPoly : Polynomial ℂ := Polynomial.C (1 / 2 : ℂ) * (Polynomial.X ^ 2 + 1)
  let sinPoly : Polynomial ℂ := Polynomial.C ((2 * Complex.I)⁻¹) * (Polynomial.X ^ 2 - 1)
  let termPoly (p : CircleIdx m k) : Polynomial ℂ :=
    Polynomial.C (circleTermCoeff k B ξ ω₁ u₂ p) *
      Polynomial.X ^ (N - (circlePPow p + circleQPow p)) *
      (cosPoly ^ circlePPow p * sinPoly ^ circleQPow p)
  let P : Polynomial ℂ := ∑ p : CircleIdx m k, termPoly p
  have hP_eval : ∀ θ : ℝ,
      P.eval (Complex.exp (Complex.I * (θ : ℂ))) =
        Complex.exp (Complex.I * (θ : ℂ)) ^ N * spatialMomentFourier 1 k B ξ (γ θ) := fun θ ↦ by
    set w := Complex.exp (Complex.I * (θ : ℂ))
    obtain ⟨hw_cos, hw_sin⟩ := exp_mul_I_mul_cos_sin θ
    rw [spatialMomentFourier_circle_eq_trigSum k hB_cd hB_cpt hB_sym hω₁_mem.1 hplane.1
      hplane.2.1 hω₁_spec.2 (by rw [real_inner_comm]; exact hplane.2.2.1) θ, Finset.mul_sum]
    dsimp only [P]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsum_le := circlePPow_add_circleQPow_le p
    have hexp_split : w ^ N = w ^ (N - (circlePPow p + circleQPow p)) *
        (w ^ circlePPow p * w ^ circleQPow p) := by
      rw [← pow_add, ← pow_add, show N - (circlePPow p + circleQPow p) +
        (circlePPow p + circleQPow p) = N by omega]
    dsimp only [termPoly, cosPoly, sinPoly]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one]
    rw [← hw_cos, ← hw_sin, mul_pow, mul_pow, hexp_split]
    ring
  have hP_natDeg : P.natDegree ≤ 2 * N := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun p _ ↦ ?_
    have h1 : (Polynomial.C (circleTermCoeff k B ξ ω₁ u₂ p) *
        Polynomial.X ^ (N - (circlePPow p + circleQPow p))).natDegree ≤
        N - (circlePPow p + circleQPow p) :=
      (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
    have hcos_deg : cosPoly.natDegree ≤ 2 :=
      (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_add_le _ _).trans
        (max_le (Polynomial.natDegree_X_pow_le _) (by simp)))
    have hsin_deg : sinPoly.natDegree ≤ 2 :=
      (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans
        (max_le (Polynomial.natDegree_X_pow_le _) (by simp)))
    have h2 : (cosPoly ^ circlePPow p).natDegree ≤ 2 * circlePPow p :=
      (Polynomial.natDegree_pow_le).trans
        ((Nat.mul_le_mul_left (circlePPow p) hcos_deg).trans_eq (mul_comm _ 2))
    have h3 : (sinPoly ^ circleQPow p).natDegree ≤ 2 * circleQPow p :=
      (Polynomial.natDegree_pow_le).trans
        ((Nat.mul_le_mul_left (circleQPow p) hsin_deg).trans_eq (mul_comm _ 2))
    have hsum_le := circlePPow_add_circleQPow_le p
    calc (termPoly p).natDegree
        ≤ (Polynomial.C (circleTermCoeff k B ξ ω₁ u₂ p) *
            Polynomial.X ^ (N - (circlePPow p + circleQPow p))).natDegree +
          (cosPoly ^ circlePPow p * sinPoly ^ circleQPow p).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ (N - (circlePPow p + circleQPow p)) + (2 * circlePPow p + 2 * circleQPow p) :=
          Nat.add_le_add h1 (Polynomial.natDegree_mul_le.trans (Nat.add_le_add h2 h3))
      _ ≤ 2 * N := by omega
  have hP_deg : P.degree < ↑(Finset.univ : Finset (Fin (2 * N + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hP_natDeg))
  have hε_pos : 0 < ε := sub_pos.mpr hω₁_mem.2
  have hden_pos : (0 : ℝ) < (2 * N + 2 : ℝ) := by positivity
  have hh_pos : 0 < h := lt_min (div_pos hε_pos hden_pos) (div_pos Real.pi_pos hden_pos)
  have hinj : Set.InjOn z ↑(Finset.univ : Finset (Fin (2 * N + 1))) :=
    injOn_circleNodes hh_pos (min_le_right _ _)
  have heval_nodes : ∀ j ∈ (Finset.univ : Finset (Fin (2 * N + 1))),
      P.eval (z j) = z j ^ N * momentHyperplaneFourier D ξ (γ ((j.1 : ℝ) * h)) := fun j _ ↦ by
    have hmem : γ ((j.1 : ℝ) * h) ∈ sphereBall ω₀ δ :=
      greatCircle_step_mem_sphereBall hω₁_spec.1 hplane.1 hplane.2.1 N j
    have hnorm : ‖γ ((j.1 : ℝ) * h)‖ = 1 := ((mem_sphereBall_iff ω₀ δ _).mp hmem).1
    have horth : ⟪ξ, γ ((j.1 : ℝ) * h)⟫_ℝ = 0 := by
      dsimp only [γ]
      rw [inner_add_right, inner_smul_right, inner_smul_right, hω₁_spec.2,
        real_inner_comm u₂ ξ, hplane.2.2.1, mul_zero, mul_zero, add_zero]
    dsimp only [z]
    rw [← Complex.ofReal_mul, hP_eval ((j.1 : ℝ) * h),
      momentHyperplaneFourier_eq_spatialMomentFourier k hB_cd hB_cpt hB_sym hnorm horth
        (fun x ↦ hD x _ hmem)]
  have hP_eq := Lagrange.eq_interpolate_of_eval_eq _ hinj hP_deg heval_nodes
  rw [← hP_eq, hP_eval θ₂]
  dsimp only [γ]
  rw [← hplane.2.2.2, ← mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
  have hzero_exp : -Complex.I * ((N : ℝ) * θ₂ : ℂ) + (N : ℕ) * (Complex.I * (θ₂ : ℂ)) = 0 := by
    push_cast; ring
  rw [hzero_exp, Complex.exp_zero, one_mul]

end GreatCircleInterpolation

end Papers.arxiv_2510_18450
