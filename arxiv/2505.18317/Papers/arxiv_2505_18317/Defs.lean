/-
Copyright (c) 2025 Jacob Kewarth (source paper, CC BY 4.0).
Adapted from "On the Rigidity of the Roots of Power Series with Constrained Coefficients"
(https://arxiv.org/abs/2505.18317), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/).
Modifications: Formalized in Lean 4; provided without warranties of any kind;
no endorsement by the original author is implied.
-/

module

public import PaperLib.Analysis.Complex.ConstrainedSeries.Basic
public import Papers.arxiv_2505_18317.CoeffSet

/-!
# Root Radii, Real-Alphabet Bridges, and Outer Annulus Bounds

Real-alphabet bridges, root-set radii, symmetries, and Cauchy outer annulus bounds for power
series with constrained real and complex coefficients in
`Sigma_Sets.tex`:

1. Real-alphabet membership characterizations (`mem_sigmaSet_image_ofReal_iff`,
   `mem_unitSigmaSet_image_ofReal_iff`, `mem_polySigmaSet_image_ofReal_iff`), scaling invariance,
   negation and conjugation symmetries, and first-quadrant reduction (`first_quadrant_reduction`).
2. The inner radius `innerRadius`, outer radius `outerRadius`, and angular radius `angleRadius`,
   together with their nonnegativity, unit-disc bounds, non-real witness `(1 + i) / 2` for
   symmetric normalized sets, and the comparison `outerRadius S ≤ innerRadius S`.
3. The Cauchy outer annulus containment `sigmaSet_subset_annulus_coeffRatioMax` (valid even when
   `0 ∈ S`) and its opposite-sign sharpness witness
   `inv_coeffRatioMax_add_one_mem_sigmaSet_of_opposite_sign`, plus normalized symmetric
   specializations.

## Main declarations

* `Papers.«arxiv-2505.18317».isBounded_image_ofReal_iff`,
  `Papers.«arxiv-2505.18317».summable_ofReal_powerSeries_of_isBounded`,
  `Papers.«arxiv-2505.18317».mem_sigmaSet_image_ofReal`,
  `Papers.«arxiv-2505.18317».mem_sigmaSet_image_ofReal_iff`,
  `Papers.«arxiv-2505.18317».mem_unitSigmaSet_image_ofReal`,
  `Papers.«arxiv-2505.18317».mem_unitSigmaSet_image_ofReal_iff`,
  `Papers.«arxiv-2505.18317».mem_polySigmaSet_image_ofReal_iff`,
  `Papers.«arxiv-2505.18317».mem_unitSigmaSet_image_ofReal_of_poly`,
  `Papers.«arxiv-2505.18317».sigmaSet_image_ofReal_image_mul_eq`.
* `Papers.«arxiv-2505.18317».neg_mem_sigmaSet_image_ofReal_iff`,
  `Papers.«arxiv-2505.18317».neg_mem_unitSigmaSet_image_ofReal_iff`,
  `Papers.«arxiv-2505.18317».conj_mem_sigmaSet_image_ofReal_iff`,
  `Papers.«arxiv-2505.18317».conj_mem_unitSigmaSet_image_ofReal_iff`,
  `Papers.«arxiv-2505.18317».first_quadrant_reduction`,
  `Papers.«arxiv-2505.18317».exists_eventually_root_partialSum_of_tsum_ofReal_eq_zero`,
  `Papers.«arxiv-2505.18317».sigmaSet_image_ofReal_eq_ball_inter_closure_polySigmaSet`.
* `Papers.«arxiv-2505.18317».innerRadius`, `Papers.«arxiv-2505.18317».innerRadius_def`,
  `Papers.«arxiv-2505.18317».innerRadius_nonneg`, `Papers.«arxiv-2505.18317».innerRadius_le_one`,
  `Papers.«arxiv-2505.18317».innerRadius_le_of_annulus_subset`,
  `Papers.«arxiv-2505.18317».annulus_subset_sigmaSet_of_innerRadius_lt`,
  `Papers.«arxiv-2505.18317».le_innerRadius_iff`.
* `Papers.«arxiv-2505.18317».outerRadius`, `Papers.«arxiv-2505.18317».outerRadius_def`,
  `Papers.«arxiv-2505.18317».outerRadius_nonneg`,
  `Papers.«arxiv-2505.18317».bddAbove_outerRadius_set`,
  `Papers.«arxiv-2505.18317».le_outerRadius_of_subset_annulus`,
  `Papers.«arxiv-2505.18317».le_outerRadius_of_subset_annulus_of_nonempty`,
  `Papers.«arxiv-2505.18317».outerRadius_le_norm_of_mem_sdiff`,
  `Papers.«arxiv-2505.18317».outerRadius_lt_one_of_nonempty`,
  `Papers.«arxiv-2505.18317».half_one_add_I_mem_unitSigmaSet_sdiff_real`,
  `Papers.«arxiv-2505.18317».nonempty_sigmaSet_sdiff_real_of_isNormalized_isSymmetric`,
  `Papers.«arxiv-2505.18317».outerRadius_le_innerRadius_of_nonempty`,
  `Papers.«arxiv-2505.18317».outerRadius_le_innerRadius`,
  `Papers.«arxiv-2505.18317».sigmaSet_image_ofReal_singleton_one`,
  `Papers.«arxiv-2505.18317».not_bddAbove_outerRadius_set_singleton_one`.
* `Papers.«arxiv-2505.18317».angleRadius`, `Papers.«arxiv-2505.18317».angleRadius_def`,
  `Papers.«arxiv-2505.18317».angleRadius_nonneg`, `Papers.«arxiv-2505.18317».angleRadius_le_one`,
  `Papers.«arxiv-2505.18317».angleRadius_le_of_mem`,
  `Papers.«arxiv-2505.18317».angleRadius_eq_sInf_of_nonempty`,
  `Papers.«arxiv-2505.18317».angleRadius_eq_one_of_disjoint`,
  `Papers.«arxiv-2505.18317».le_angleRadius_iff`,
  `Papers.«arxiv-2505.18317».angleRadius_neg_angle_eq`,
  `Papers.«arxiv-2505.18317».angleRadius_add_pi_eq`,
  `Papers.«arxiv-2505.18317».angleRadius_add_two_pi_eq`,
  `Papers.«arxiv-2505.18317».outerRadius_le_angleRadius`,
  `Papers.«arxiv-2505.18317».outerRadius_le_angleRadius_of_isNormalized_isSymmetric`.
* `Papers.«arxiv-2505.18317».sigmaSet_subset_annulus_coeffRatioMax`,
  `Papers.«arxiv-2505.18317».sigmaSet_image_ofReal_subset_annulus_maxAbsCoeff`,
  `Papers.«arxiv-2505.18317».inv_coeffRatioMax_add_one_le_innerRadius`,
  `Papers.«arxiv-2505.18317».inv_maxAbsCoeff_add_one_le_innerRadius`,
  `Papers.«arxiv-2505.18317».inv_coeffRatioMax_add_one_le_outerRadius`,
  `Papers.«arxiv-2505.18317».inv_maxAbsCoeff_add_one_le_outerRadius_of_nonempty`,
  `Papers.«arxiv-2505.18317».inv_maxAbsCoeff_add_one_le_outerRadius`,
  `Papers.«arxiv-2505.18317».inv_coeffRatioMax_add_one_le_angleRadius`,
  `Papers.«arxiv-2505.18317».inv_maxAbsCoeff_add_one_le_angleRadius`,
  `Papers.«arxiv-2505.18317».inv_coeffRatioMax_add_one_mem_sigmaSet_of_opposite_sign`,
  `Papers.«arxiv-2505.18317».inv_maxAbsCoeff_add_one_mem_unitSigmaSet`,
  `Papers.«arxiv-2505.18317».inv_maxAbsCoeff_mem_unitSigmaSet`,
  `Papers.«arxiv-2505.18317».angleRadius_zero_eq_inv_maxAbsCoeff_add_one`.

## Source correspondence

Corresponds to `Sigma_Sets.tex` (`arXiv:2505.18317v1`):
* Section 1 (lines 78–101): `innerRadius`, `outerRadius`, and `outerRadius_le_innerRadius`.
* Section 2 (lines 151–198, `\label{outerannulus}`): real-alphabet bridges, negation and
  conjugation symmetries, first-quadrant reduction, scaling invariance, and Cauchy outer annulus
  containment and sharpness.
* Section 4.2 (lines 653–655): `angleRadius` and its ray-infimum characterization.

For statement notes and counterexamples, see `Papers/arxiv-2505.18317/README.md` (`##
Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2505_18317

open Complex Filter Metric Set Topology ConstrainedPowerSeries

section RealAlphabetBridges

/-- Embedding a real set `S` into `ℂ` preserves boundedness. -/
@[scoped simp]
theorem isBounded_image_ofReal_iff {S : Set ℝ} :
    Bornology.IsBounded (Complex.ofReal '' S) ↔ Bornology.IsBounded S := by
  simp only [Metric.isBounded_iff_subset_closedBall (0 : ℂ),
    Metric.isBounded_iff_subset_closedBall (0 : ℝ), Set.subset_def, Set.mem_image,
    mem_closedBall_zero_iff]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, fun s hs ↦ by simpa using hr (s : ℂ) ⟨s, hs, rfl⟩⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, fun _ ⟨s, hs, h⟩ ↦ by simpa [← h] using hr s hs⟩

/-- When `S : Set ℝ` is bounded, any real coefficient sequence in `S` gives a summable power series
on the open unit disc. -/
theorem summable_ofReal_powerSeries_of_isBounded {S : Set ℝ} (hS : Bornology.IsBounded S)
    {p : ℕ → ℝ} (hp : ∀ j, p j ∈ S) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun j ↦ (p j : ℂ) * z ^ j) :=
  summable_powerSeries_of_isBounded (isBounded_image_ofReal_iff.mpr hS)
    (fun j ↦ ⟨p j, hp j, rfl⟩) hz

/-- Membership characterization for `sigmaSet (Complex.ofReal '' S)` in terms of real
coefficient sequences. -/
theorem mem_sigmaSet_image_ofReal {S : Set ℝ} {z : ℂ} :
    z ∈ sigmaSet (Complex.ofReal '' S) ↔
      ‖z‖ < 1 ∧ ∃ p : ℕ → ℝ, (∀ j, p j ∈ S) ∧ p 0 ≠ 0 ∧
        Summable (fun j ↦ (p j : ℂ) * z ^ j) ∧ ∑' j, (p j : ℂ) * z ^ j = 0 := by
  rw [mem_sigmaSet, mem_ball_zero_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨q, hq, hq0, hsum, hroot⟩
    choose p hp hpeq using hq
    have hp0 : p 0 ≠ 0 := by
      intro h0
      apply hq0
      rw [← hpeq 0, h0, Complex.ofReal_zero]
    have hfun : (fun j ↦ (p j : ℂ) * z ^ j) = fun j ↦ q j * z ^ j :=
      funext fun j ↦ by rw [hpeq j]
    exact ⟨p, hp, hp0, hfun ▸ hsum, hfun ▸ hroot⟩
  · rintro ⟨p, hp, hp0, hsum, hroot⟩
    exact ⟨fun j ↦ (p j : ℂ), fun j ↦ ⟨p j, hp j, rfl⟩,
      Complex.ofReal_ne_zero.mpr hp0, hsum, hroot⟩

/-- Simplified membership characterization for `sigmaSet (Complex.ofReal '' S)` when `S : Set ℝ`
is bounded. -/
theorem mem_sigmaSet_image_ofReal_iff {S : Set ℝ} (hS : Bornology.IsBounded S) {z : ℂ} :
    z ∈ sigmaSet (Complex.ofReal '' S) ↔
      ‖z‖ < 1 ∧ ∃ p : ℕ → ℝ, (∀ j, p j ∈ S) ∧ p 0 ≠ 0 ∧ ∑' j, (p j : ℂ) * z ^ j = 0 := by
  rw [mem_sigmaSet_image_ofReal]
  refine and_congr_right fun hz ↦ exists_congr fun p ↦ and_congr_right fun hp ↦
    and_congr_right fun _ ↦ ?_
  exact ⟨fun ⟨_, hroot⟩ ↦ hroot,
    fun hroot ↦ ⟨summable_ofReal_powerSeries_of_isBounded hS hp hz, hroot⟩⟩

/-- Membership characterization for `unitSigmaSet (Complex.ofReal '' S)` in terms of real
coefficient sequences. -/
theorem mem_unitSigmaSet_image_ofReal {S : Set ℝ} {z : ℂ} :
    z ∈ unitSigmaSet (Complex.ofReal '' S) ↔
      ‖z‖ < 1 ∧ ∃ p : ℕ → ℝ, (∀ j, p j ∈ S) ∧ p 0 = 1 ∧
        Summable (fun j ↦ (p j : ℂ) * z ^ j) ∧ ∑' j, (p j : ℂ) * z ^ j = 0 := by
  rw [mem_unitSigmaSet, mem_ball_zero_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨q, hq, hq0, hsum, hroot⟩
    choose p hp hpeq using hq
    have hp0 : p 0 = 1 := by
      apply Complex.ofReal_injective
      rw [hpeq 0, hq0, Complex.ofReal_one]
    have hfun : (fun j ↦ (p j : ℂ) * z ^ j) = fun j ↦ q j * z ^ j :=
      funext fun j ↦ by rw [hpeq j]
    exact ⟨p, hp, hp0, hfun ▸ hsum, hfun ▸ hroot⟩
  · rintro ⟨p, hp, hp0, hsum, hroot⟩
    exact ⟨fun j ↦ (p j : ℂ), fun j ↦ ⟨p j, hp j, rfl⟩,
      by simp [hp0], hsum, hroot⟩

/-- Simplified membership characterization for `unitSigmaSet (Complex.ofReal '' S)` when
`S : Set ℝ` is bounded. -/
theorem mem_unitSigmaSet_image_ofReal_iff {S : Set ℝ} (hS : Bornology.IsBounded S) {z : ℂ} :
    z ∈ unitSigmaSet (Complex.ofReal '' S) ↔
      ‖z‖ < 1 ∧ ∃ p : ℕ → ℝ, (∀ j, p j ∈ S) ∧ p 0 = 1 ∧ ∑' j, (p j : ℂ) * z ^ j = 0 := by
  rw [mem_unitSigmaSet_image_ofReal]
  refine and_congr_right fun hz ↦ exists_congr fun p ↦ and_congr_right fun hp ↦
    and_congr_right fun _ ↦ ?_
  exact ⟨fun ⟨_, hroot⟩ ↦ hroot,
    fun hroot ↦ ⟨summable_ofReal_powerSeries_of_isBounded hS hp hz, hroot⟩⟩

/-- Membership characterization for `polySigmaSet (Complex.ofReal '' S)` in terms of real
coefficient sequences. -/
theorem mem_polySigmaSet_image_ofReal_iff {S : Set ℝ} {z : ℂ} :
    z ∈ polySigmaSet (Complex.ofReal '' S) ↔
      ‖z‖ < 1 ∧ ∃ (n : ℕ) (p : ℕ → ℝ), (∀ j ≤ n, p j ∈ S) ∧ p 0 ≠ 0 ∧
        ∑ j ∈ Finset.range (n + 1), (p j : ℂ) * z ^ j = 0 := by
  classical
  rw [mem_polySigmaSet, mem_ball_zero_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨n, q, hq, hq0, hroot⟩
    have hq' : ∀ j ≤ n, ∃ p ∈ S, (p : ℂ) = q j := fun j hj ↦ hq j hj
    choose! p hp hpeq using hq'
    refine ⟨n, fun j ↦ if j ≤ n then p j else 0, fun j hj ↦ ?_, ?_, ?_⟩
    · simp only [hj, ↓reduceIte]
      exact hp j hj
    · have h0 : 0 ≤ n := Nat.zero_le n
      simp only [h0, ↓reduceIte]
      intro hp0
      apply hq0
      rw [← hpeq 0 h0, hp0, Complex.ofReal_zero]
    · rw [← hroot]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [hjn, ↓reduceIte]
      rw [hpeq j hjn]
  · rintro ⟨n, p, hp, hp0, hroot⟩
    exact ⟨n, fun j ↦ (p j : ℂ), fun j hj ↦ ⟨p j, hp j hj, rfl⟩,
      Complex.ofReal_ne_zero.mpr hp0, hroot⟩

/-- Every root `z` in the open unit disc of a polynomial with real coefficients `p j ∈ S`
(`j ≤ n`) and `p 0 = 1` belongs to `unitSigmaSet (Complex.ofReal '' S)`. -/
theorem mem_unitSigmaSet_image_ofReal_of_poly {S : Set ℝ} {n : ℕ} {p : ℕ → ℝ} {z : ℂ}
    (hz : ‖z‖ < 1) (hp : ∀ j ≤ n, p j ∈ S) (hp0 : p 0 = 1)
    (hroot : ∑ j ∈ Finset.range (n + 1), (p j : ℂ) * z ^ j = 0) :
    z ∈ unitSigmaSet (Complex.ofReal '' S) :=
  mem_unitSigmaSet_of_poly_eq_zero hz (fun j hj ↦ ⟨p j, hp j hj, rfl⟩)
    (by simp [hp0]) hroot

/-- Scaling a real coefficient set by a nonzero real constant preserves `sigmaSet`. -/
theorem sigmaSet_image_ofReal_image_mul_eq (S : Set ℝ) {c : ℝ} (hc : c ≠ 0) :
    sigmaSet (Complex.ofReal '' ((c * ·) '' S)) = sigmaSet (Complex.ofReal '' S) := by
  have himg : Complex.ofReal '' ((c * ·) '' S) =
      ((c : ℂ) * ·) '' (Complex.ofReal '' S) := by
    ext w
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨(s : ℂ), ⟨s, hs, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨c * s, ⟨s, hs, rfl⟩, by simp⟩
  rw [himg, sigmaSet_image_mul_eq _ (Complex.ofReal_ne_zero.mpr hc)]

/-- For a symmetric real coefficient set `S`, `sigmaSet (Complex.ofReal '' S)` is invariant
under negation. -/
theorem neg_mem_sigmaSet_image_ofReal_iff {S : Set ℝ} (hsym : IsSymmetricCoeffSet S) {z : ℂ} :
    -z ∈ sigmaSet (Complex.ofReal '' S) ↔ z ∈ sigmaSet (Complex.ofReal '' S) :=
  neg_mem_sigmaSet_iff
    ((isSymmetricCoeffSet_def (Complex.ofReal '' S)).mp (isSymmetricCoeffSet_image_ofReal hsym))

/-- For a symmetric real coefficient set `S`, `unitSigmaSet (Complex.ofReal '' S)` is invariant
under negation. -/
theorem neg_mem_unitSigmaSet_image_ofReal_iff {S : Set ℝ} (hsym : IsSymmetricCoeffSet S)
    {z : ℂ} :
    -z ∈ unitSigmaSet (Complex.ofReal '' S) ↔ z ∈ unitSigmaSet (Complex.ofReal '' S) :=
  neg_mem_unitSigmaSet_iff
    ((isSymmetricCoeffSet_def (Complex.ofReal '' S)).mp (isSymmetricCoeffSet_image_ofReal hsym))

/-- For any real coefficient set `S`, `sigmaSet (Complex.ofReal '' S)` is invariant under complex
conjugation. -/
theorem conj_mem_sigmaSet_image_ofReal_iff (S : Set ℝ) {z : ℂ} :
    starRingEnd ℂ z ∈ sigmaSet (Complex.ofReal '' S) ↔ z ∈ sigmaSet (Complex.ofReal '' S) :=
  conj_mem_sigmaSet_ofReal_iff S

/-- For any real coefficient set `S`, `unitSigmaSet (Complex.ofReal '' S)` is invariant under
complex conjugation. -/
theorem conj_mem_unitSigmaSet_image_ofReal_iff (S : Set ℝ) {z : ℂ} :
    starRingEnd ℂ z ∈ unitSigmaSet (Complex.ofReal '' S) ↔
      z ∈ unitSigmaSet (Complex.ofReal '' S) :=
  conj_mem_unitSigmaSet_iff fun _ h ↦ by
    obtain ⟨s, _, hs⟩ := h
    exact hs ▸ Complex.conj_ofReal s

/-- First-quadrant reduction for symmetric real coefficient sets: every `z : ℂ` has a companion
`w` in the closed first quadrant with the same norm, the same non-reality status, and equivalent
membership in `sigmaSet (Complex.ofReal '' S)`. -/
theorem first_quadrant_reduction {S : Set ℝ} (hsym : IsSymmetricCoeffSet S) (z : ℂ) :
    ∃ w : ℂ, 0 ≤ w.re ∧ 0 ≤ w.im ∧ ‖w‖ = ‖z‖ ∧
      (w ∈ Set.range Complex.ofReal ↔ z ∈ Set.range Complex.ofReal) ∧
      (w ∈ sigmaSet (Complex.ofReal '' S) ↔ z ∈ sigmaSet (Complex.ofReal '' S)) := by
  let w : ℂ := ⟨|z.re|, |z.im|⟩
  have hw_norm : ‖w‖ = ‖z‖ := by
    apply sq_eq_sq₀ (norm_nonneg w) (norm_nonneg z) |>.mp
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp [w]
  have hw_real : w ∈ Set.range Complex.ofReal ↔ z ∈ Set.range Complex.ofReal := by
    have him : ∀ u : ℂ, u ∈ Set.range Complex.ofReal ↔ u.im = 0 := fun u ↦
      ⟨fun ⟨x, hx⟩ ↦ by rw [← hx, Complex.ofReal_im],
        fun h ↦ ⟨u.re, Complex.ext rfl h.symm⟩⟩
    rw [him w, him z]
    simp [w]
  have hw_sigma :
      w ∈ sigmaSet (Complex.ofReal '' S) ↔ z ∈ sigmaSet (Complex.ofReal '' S) := by
    rcases le_total 0 z.re with hre | hre <;> rcases le_total 0 z.im with him | him
    · have hwz : w = z :=
        Complex.ext (abs_of_nonneg hre) (abs_of_nonneg him)
      rw [hwz]
    · have hwz : w = starRingEnd ℂ z := by
        apply Complex.ext
        · simp [w, abs_of_nonneg hre]
        · simp [w, abs_of_nonpos him]
      rw [hwz, conj_mem_sigmaSet_image_ofReal_iff]
    · have hwz : w = -(starRingEnd ℂ z) := by
        apply Complex.ext
        · simp [w, abs_of_nonpos hre]
        · simp [w, abs_of_nonneg him]
      rw [hwz, neg_mem_sigmaSet_image_ofReal_iff hsym, conj_mem_sigmaSet_image_ofReal_iff]
    · have hwz : w = -z := by
        apply Complex.ext
        · simp [w, abs_of_nonpos hre]
        · simp [w, abs_of_nonpos him]
      rw [hwz, neg_mem_sigmaSet_image_ofReal_iff hsym]
  exact ⟨w, abs_nonneg z.re, abs_nonneg z.im, hw_norm, hw_real, hw_sigma⟩

/-- Real-coefficient Hurwitz approximation by polynomial partial sums. -/
theorem exists_eventually_root_partialSum_of_tsum_ofReal_eq_zero {S : Set ℝ}
    (hS : Bornology.IsBounded S) {p : ℕ → ℝ} (hp : ∀ j, p j ∈ S) (hp0 : p 0 ≠ 0)
    {z : ℂ} (hz : ‖z‖ < 1) (hroot : ∑' j, (p j : ℂ) * z ^ j = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∃ w ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.ball z ε,
      ∑ j ∈ Finset.range (N + 1), (p j : ℂ) * w ^ j = 0 :=
  exists_eventually_root_partialSum_of_tsum_eq_zero (isBounded_image_ofReal_iff.mpr hS)
    (fun j ↦ ⟨p j, hp j, rfl⟩) (Complex.ofReal_ne_zero.mpr hp0) (mem_ball_zero_iff.mpr hz)
    hroot hε

/-- Hurwitz polynomial closure for finite real coefficient sets avoiding `0`. -/
theorem sigmaSet_image_ofReal_eq_ball_inter_closure_polySigmaSet {S : Set ℝ}
    (hfin : S.Finite) (h0 : (0 : ℝ) ∉ S) :
    sigmaSet (Complex.ofReal '' S) =
      Metric.ball (0 : ℂ) 1 ∩ closure (polySigmaSet (Complex.ofReal '' S)) := by
  refine sigmaSet_eq_ball_inter_closure_polySigmaSet (hfin.image _) ?_
  rintro ⟨s, hs, hs0⟩
  exact h0 (Complex.ofReal_eq_zero.mp hs0 ▸ hs)

end RealAlphabetBridges

section Radii

/-- The inner radius `ρ_inn(S)` of a real coefficient set `S`, defined as the infimum of `R > 0`
such that `{z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ < 1} ⊆ sigmaSet (Complex.ofReal '' S)`. -/
noncomputable def innerRadius (S : Set ℝ) : ℝ :=
  sInf {R : ℝ | 0 < R ∧ {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ < 1} ⊆ sigmaSet (Complex.ofReal '' S)}

/-- Definitional unfolding of `Papers.«arxiv-2505.18317».innerRadius`. -/
theorem innerRadius_def (S : Set ℝ) :
    innerRadius S =
      sInf {R : ℝ | 0 < R ∧ {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ < 1} ⊆ sigmaSet (Complex.ofReal '' S)} :=
  rfl

private theorem innerRadiusSet_one_mem (S : Set ℝ) :
    (1 : ℝ) ∈
      {R : ℝ | 0 < R ∧ {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ < 1} ⊆ sigmaSet (Complex.ofReal '' S)} := by
  refine ⟨zero_lt_one, fun z hz ↦ ?_⟩
  exfalso
  linarith [hz.1, hz.2]

private theorem innerRadiusSet_bddBelow (S : Set ℝ) :
    BddBelow
      {R : ℝ | 0 < R ∧ {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ < 1} ⊆ sigmaSet (Complex.ofReal '' S)} :=
  ⟨0, fun _ hR ↦ hR.1.le⟩

/-- `innerRadius S` is always nonnegative. -/
theorem innerRadius_nonneg (S : Set ℝ) : 0 ≤ innerRadius S := by
  rw [innerRadius_def]
  exact Real.sInf_nonneg fun _ hR ↦ hR.1.le

/-- `innerRadius S` is always at most `1`. -/
theorem innerRadius_le_one (S : Set ℝ) : innerRadius S ≤ 1 := by
  rw [innerRadius_def]
  exact csInf_le (innerRadiusSet_bddBelow S) (innerRadiusSet_one_mem S)

/-- Any positive `R` whose annulus `{z | R ≤ ‖z‖ ∧ ‖z‖ < 1}` lies in
`sigmaSet (Complex.ofReal '' S)` upper-bounds `innerRadius S`. -/
theorem innerRadius_le_of_annulus_subset {S : Set ℝ} {R : ℝ} (hR : 0 < R)
    (hsub : {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ < 1} ⊆ sigmaSet (Complex.ofReal '' S)) :
    innerRadius S ≤ R := by
  rw [innerRadius_def]
  exact csInf_le (innerRadiusSet_bddBelow S) ⟨hR, hsub⟩

/-- If `innerRadius S < R`, then `{z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ < 1} ⊆ sigmaSet (Complex.ofReal '' S)`. -/
theorem annulus_subset_sigmaSet_of_innerRadius_lt {S : Set ℝ} {R : ℝ}
    (hR : innerRadius S < R) :
    {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ < 1} ⊆ sigmaSet (Complex.ofReal '' S) := by
  rw [innerRadius_def] at hR
  obtain ⟨R', hR'mem, hR'lt⟩ := exists_lt_of_csInf_lt ⟨1, innerRadiusSet_one_mem S⟩ hR
  intro z hz
  exact hR'mem.2 ⟨hR'lt.le.trans hz.1, hz.2⟩

/-- Lower-bound characterization of `innerRadius S`. -/
theorem le_innerRadius_iff {S : Set ℝ} {B : ℝ} :
    B ≤ innerRadius S ↔
      ∀ R : ℝ, 0 < R →
        {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ < 1} ⊆ sigmaSet (Complex.ofReal '' S) → B ≤ R := by
  rw [innerRadius_def]
  constructor
  · intro h R hR hsub
    exact h.trans (csInf_le (innerRadiusSet_bddBelow S) ⟨hR, hsub⟩)
  · intro h
    exact le_csInf ⟨1, innerRadiusSet_one_mem S⟩ fun R hR ↦ h R hR.1 hR.2

/-- The outer radius `ρ_out(S)` of a real coefficient set `S`, defined as the supremum of `R > 0`
such that every non-real root in `sigmaSet (Complex.ofReal '' S)` lies in
`{z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ < 1}`. -/
noncomputable def outerRadius (S : Set ℝ) : ℝ :=
  sSup {R : ℝ | 0 < R ∧
    sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal ⊆ {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ < 1}}

/-- Definitional unfolding of `Papers.«arxiv-2505.18317».outerRadius`. -/
theorem outerRadius_def (S : Set ℝ) :
    outerRadius S =
      sSup {R : ℝ | 0 < R ∧
        sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal ⊆
          {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ < 1}} :=
  rfl

/-- `outerRadius S` is always nonnegative. -/
theorem outerRadius_nonneg (S : Set ℝ) : 0 ≤ outerRadius S := by
  rw [outerRadius_def]
  exact Real.sSup_nonneg fun _ hR ↦ hR.1.le

/-- Whenever `sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal` is nonempty, the defining
set of `outerRadius S` is bounded above. -/
theorem bddAbove_outerRadius_set {S : Set ℝ}
    (hne : (sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal).Nonempty) :
    BddAbove {R : ℝ | 0 < R ∧
      sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal ⊆
        {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ < 1}} := by
  rcases hne with ⟨z₀, hz₀⟩
  exact ⟨‖z₀‖, fun _ hR ↦ (hR.2 hz₀).1⟩

/-- Any positive `R` whose annulus `{z | R ≤ ‖z‖ ∧ ‖z‖ < 1}` contains all non-real elements of
`sigmaSet (Complex.ofReal '' S)` lower-bounds `outerRadius S`, provided the defining set is bounded
above. -/
theorem le_outerRadius_of_subset_annulus {S : Set ℝ} {R : ℝ} (hR : 0 < R)
    (hsub :
      sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal ⊆ {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ < 1})
    (hbdd : BddAbove {R' : ℝ | 0 < R' ∧
      sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal ⊆
        {z : ℂ | R' ≤ ‖z‖ ∧ ‖z‖ < 1}}) :
    R ≤ outerRadius S := by
  rw [outerRadius_def]
  exact le_csSup hbdd ⟨hR, hsub⟩

/-- When non-real roots exist in `sigmaSet (Complex.ofReal '' S)`, any positive `R` whose annulus
contains them lower-bounds `outerRadius S`. -/
theorem le_outerRadius_of_subset_annulus_of_nonempty {S : Set ℝ}
    (hne : (sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal).Nonempty)
    {R : ℝ} (hR : 0 < R)
    (hsub :
      sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal ⊆ {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ < 1}) :
    R ≤ outerRadius S :=
  le_outerRadius_of_subset_annulus hR hsub (bddAbove_outerRadius_set hne)

/-- Every non-real root `z ∈ sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal` satisfies
`outerRadius S ≤ ‖z‖`. -/
theorem outerRadius_le_norm_of_mem_sdiff {S : Set ℝ} {z : ℂ}
    (hz : z ∈ sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal) :
    outerRadius S ≤ ‖z‖ := by
  rw [outerRadius_def]
  set A : Set ℝ := {R : ℝ | 0 < R ∧
    sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal ⊆ {w : ℂ | R ≤ ‖w‖ ∧ ‖w‖ < 1}}
  by_cases hAne : A.Nonempty
  · exact csSup_le hAne fun _ hR ↦ (hR.2 hz).1
  · rw [Set.not_nonempty_iff_eq_empty.mp hAne, Real.sSup_empty]
    exact norm_nonneg z

/-- Whenever `sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal` is nonempty,
`outerRadius S < 1`. -/
theorem outerRadius_lt_one_of_nonempty {S : Set ℝ}
    (hne : (sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal).Nonempty) :
    outerRadius S < 1 := by
  rcases hne with ⟨z, hz⟩
  exact (outerRadius_le_norm_of_mem_sdiff hz).trans_lt (mem_ball_zero_iff.mp hz.1.1)

/-- For any symmetric normalized real coefficient set `S`, the complex point `(1 + i) / 2` lies
in `unitSigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal`, witnessed by the series
`1 - z + ∑_{j=2}^∞ z^j`. -/
theorem half_one_add_I_mem_unitSigmaSet_sdiff_real {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S) :
    (1 + Complex.I) / 2 ∈ unitSigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal := by
  let z : ℂ := (1 + Complex.I) / 2
  have hz_im : z.im = 1 / 2 := by
    simp [z, Complex.add_im, Complex.div_ofNat]
  have hz_re : z.re = 1 / 2 := by
    simp [z, Complex.add_re, Complex.div_ofNat]
  have hz_norm_sq : ‖z‖ ^ 2 = 1 / 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz_re, hz_im]
    norm_num
  have hz_lt_one : ‖z‖ < 1 := by
    nlinarith [norm_nonneg z, hz_norm_sq]
  have hz_not_real : z ∉ Set.range Complex.ofReal := by
    rintro ⟨x, hx⟩
    have him := congrArg Complex.im hx
    rw [Complex.ofReal_im, hz_im] at him
    norm_num at him
  let p : ℕ → ℝ
    | 0 => 1
    | 1 => -1
    | _ + 2 => 1
  have hp_mem : ∀ j, p j ∈ S := by
    intro j
    rcases j with _ | _ | j
    · exact hS.one_mem
    · exact hS.neg_one_mem hsym
    · exact hS.one_mem
  have hsum : Summable (fun j : ℕ ↦ (p j : ℂ) * z ^ j) :=
    summable_ofReal_powerSeries_of_isBounded hS.finite.isBounded hp_mem hz_lt_one
  have hroot : ∑' j : ℕ, (p j : ℂ) * z ^ j = 0 := by
    have hsplit := hsum.sum_add_tsum_nat_add 2
    have hhead : ∑ j ∈ Finset.range 2, (p j : ℂ) * z ^ j = 1 - z := by
      simp [Finset.sum_range_succ, p]
      ring
    have htail : ∑' m : ℕ, (p (m + 2) : ℂ) * z ^ (m + 2) = z ^ 2 * (1 - z)⁻¹ := by
      have hcongr : (fun m : ℕ ↦ (p (m + 2) : ℂ) * z ^ (m + 2)) =
          fun m : ℕ ↦ z ^ 2 * z ^ m := by
        ext m
        simp [p, pow_add, mul_comm]
      rw [hcongr, tsum_mul_left, tsum_geometric_of_norm_lt_one hz_lt_one]
    have h1z_ne : (1 - z) ≠ 0 := by
      intro h0
      have hz1 : z = 1 := sub_eq_zero.mp h0 |>.symm
      rw [hz1, norm_one] at hz_lt_one
      exact lt_irrefl 1 hz_lt_one
    have hquad : 1 - 2 * z + 2 * z ^ 2 = 0 := by
      apply Complex.ext <;> simp [z, pow_two]
      norm_num
    rw [← hsplit, hhead, htail]
    calc
      (1 - z) + z ^ 2 * (1 - z)⁻¹ = (1 - 2 * z + 2 * z ^ 2) * (1 - z)⁻¹ := by
        field_simp [h1z_ne]
        ring
      _ = 0 := by rw [hquad, zero_mul]
  refine ⟨(mem_unitSigmaSet_image_ofReal_iff hS.finite.isBounded).mpr
    ⟨hz_lt_one, p, hp_mem, rfl, hroot⟩, hz_not_real⟩

/-- Every symmetric normalized real coefficient set has at least one non-real root in
`sigmaSet (Complex.ofReal '' S)`. -/
theorem nonempty_sigmaSet_sdiff_real_of_isNormalized_isSymmetric {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S) :
    (sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal).Nonempty :=
  let h := half_one_add_I_mem_unitSigmaSet_sdiff_real hS hsym
  ⟨(1 + Complex.I) / 2, unitSigmaSet_subset_sigmaSet _ h.1, h.2⟩

/-- Whenever `sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal` is nonempty,
`outerRadius S ≤ innerRadius S`. -/
theorem outerRadius_le_innerRadius_of_nonempty {S : Set ℝ}
    (hne : (sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal).Nonempty) :
    outerRadius S ≤ innerRadius S := by
  rw [outerRadius_def, innerRadius_def]
  set Aout : Set ℝ := {R : ℝ | 0 < R ∧
    sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal ⊆ {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ < 1}}
  by_cases hAne : Aout.Nonempty
  · refine csSup_le hAne fun R₁ hR₁ ↦ ?_
    refine le_csInf ⟨1, innerRadiusSet_one_mem S⟩ fun R₂ hR₂ ↦ ?_
    by_contra hlt
    have hR₂_lt_R₁ : R₂ < R₁ := lt_of_not_ge hlt
    rcases hne with ⟨z₀, hz₀⟩
    have hR₁_lt_one : R₁ < 1 :=
      (hR₁.2 hz₀).1.trans_lt (hR₁.2 hz₀).2
    obtain ⟨r, hr₂, hr₁⟩ := exists_between hR₂_lt_R₁
    have hr_pos : 0 < r := hR₂.1.trans hr₂
    have hr_lt_one : r < 1 := hr₁.trans hR₁_lt_one
    let w : ℂ := (r : ℂ) * Complex.I
    have hw_norm : ‖w‖ = r := by
      simp [w, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hw_sigma : w ∈ sigmaSet (Complex.ofReal '' S) :=
      hR₂.2 ⟨hw_norm.symm ▸ hr₂.le, hw_norm.symm ▸ hr_lt_one⟩
    have hw_not_real : w ∉ Set.range Complex.ofReal := by
      rintro ⟨x, hx⟩
      have him := congrArg Complex.im hx
      simp [w] at him
      exact hr_pos.ne' him.symm
    have hR₁_le : R₁ ≤ ‖w‖ := (hR₁.2 ⟨hw_sigma, hw_not_real⟩).1
    linarith [hw_norm]
  · rw [Set.not_nonempty_iff_eq_empty.mp hAne, Real.sSup_empty]
    exact Real.sInf_nonneg fun _ hR ↦ hR.1.le

/-- For every symmetric normalized real coefficient set `S`, `outerRadius S ≤ innerRadius S`. -/
theorem outerRadius_le_innerRadius {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S) :
    outerRadius S ≤ innerRadius S :=
  outerRadius_le_innerRadius_of_nonempty
    (nonempty_sigmaSet_sdiff_real_of_isNormalized_isSymmetric hS hsym)

/-- For the singleton coefficient set `{1}`, `sigmaSet (Complex.ofReal '' {1})` is empty. -/
theorem sigmaSet_image_ofReal_singleton_one :
    sigmaSet (Complex.ofReal '' ({1} : Set ℝ)) = ∅ := by
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hz
  rw [mem_sigmaSet_image_ofReal_iff (Set.finite_singleton (1 : ℝ)).isBounded] at hz
  rcases hz with ⟨hz_lt, p, hp, _, hroot⟩
  have hpeq : (fun j : ℕ ↦ (p j : ℂ) * z ^ j) = fun j : ℕ ↦ z ^ j := by
    ext j
    have hj : p j = 1 := Set.mem_singleton_iff.mp (hp j)
    simp [hj]
  rw [hpeq, tsum_geometric_of_norm_lt_one hz_lt] at hroot
  have h1z : 1 - z ≠ 0 := by
    intro h0
    have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
    rw [hz1, norm_one] at hz_lt
    exact lt_irrefl 1 hz_lt
  exact inv_ne_zero h1z hroot

/-- The defining set of `outerRadius {1}` equals `Set.Ioi 0` and is therefore not bounded
above. -/
theorem not_bddAbove_outerRadius_set_singleton_one :
    ¬ BddAbove {R : ℝ | 0 < R ∧
      sigmaSet (Complex.ofReal '' ({1} : Set ℝ)) \ Set.range Complex.ofReal ⊆
        {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ < 1}} := by
  have heq :
      {R : ℝ | 0 < R ∧
        sigmaSet (Complex.ofReal '' ({1} : Set ℝ)) \ Set.range Complex.ofReal ⊆
          {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ < 1}} = Set.Ioi 0 := by
    rw [sigmaSet_image_ofReal_singleton_one]
    ext R
    simp
  rw [heq]
  exact not_bddAbove_Ioi 0

/-- The angular radius `ρ_θ(S)` along ray angle `θ`, defined as the infimum of
`{R > 0 | R * exp(i * θ) ∈ sigmaSet (Complex.ofReal '' S)} ∪ {1}`. Taking the union with `{1}`
totalizes the empty-ray case to `1` (the outer boundary of the open unit disc) rather than `0`,
while agreeing with the raw ray infimum whenever the ray meets `sigmaSet (Complex.ofReal '' S)`. -/
noncomputable def angleRadius (S : Set ℝ) (θ : ℝ) : ℝ :=
  sInf ({R : ℝ | 0 < R ∧
    (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ sigmaSet (Complex.ofReal '' S)} ∪ {1})

/-- Definitional unfolding of `Papers.«arxiv-2505.18317».angleRadius`. -/
theorem angleRadius_def (S : Set ℝ) (θ : ℝ) :
    angleRadius S θ =
      sInf ({R : ℝ | 0 < R ∧
        (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ sigmaSet (Complex.ofReal '' S)} ∪ {1}) :=
  rfl

private theorem angleRadiusSet_bddBelow (S : Set ℝ) (θ : ℝ) :
    BddBelow ({R : ℝ | 0 < R ∧
      (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ sigmaSet (Complex.ofReal '' S)} ∪ {1}) := by
  refine ⟨0, fun R hR ↦ ?_⟩
  rcases hR with hR | rfl
  · exact hR.1.le
  · exact zero_le_one

/-- `angleRadius S θ` is always nonnegative. -/
theorem angleRadius_nonneg (S : Set ℝ) (θ : ℝ) : 0 ≤ angleRadius S θ := by
  rw [angleRadius_def]
  refine Real.sInf_nonneg fun R hR ↦ ?_
  rcases hR with hR | rfl
  · exact hR.1.le
  · exact zero_le_one

/-- `angleRadius S θ` is always at most `1`. -/
theorem angleRadius_le_one (S : Set ℝ) (θ : ℝ) : angleRadius S θ ≤ 1 := by
  rw [angleRadius_def]
  exact csInf_le (angleRadiusSet_bddBelow S θ) (Or.inr rfl)

/-- Any positive radius `R` whose ray point `(R : ℂ) * exp ((θ : ℂ) * I)` belongs to
`sigmaSet (Complex.ofReal '' S)` upper-bounds `angleRadius S θ`. -/
theorem angleRadius_le_of_mem {S : Set ℝ} {θ R : ℝ} (hR : 0 < R)
    (hz : (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ sigmaSet (Complex.ofReal '' S)) :
    angleRadius S θ ≤ R := by
  rw [angleRadius_def]
  exact csInf_le (angleRadiusSet_bddBelow S θ) (Or.inl ⟨hR, hz⟩)

/-- Whenever the ray at angle `θ` meets `sigmaSet (Complex.ofReal '' S)`, `angleRadius S θ` agrees
exactly with the raw infimum `sInf {R > 0 | R * exp (θ * I) ∈ sigmaSet (Complex.ofReal '' S)}`. -/
theorem angleRadius_eq_sInf_of_nonempty {S : Set ℝ} {θ : ℝ}
    (hne : ({R : ℝ | 0 < R ∧
      (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈
        sigmaSet (Complex.ofReal '' S)}).Nonempty) :
    angleRadius S θ =
      sInf {R : ℝ | 0 < R ∧
        (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ sigmaSet (Complex.ofReal '' S)} := by
  rw [angleRadius_def]
  set A : Set ℝ := {R : ℝ | 0 < R ∧
    (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ sigmaSet (Complex.ofReal '' S)}
  have hAbdd : BddBelow A := ⟨0, fun _ hR ↦ hR.1.le⟩
  rcases hne with ⟨R₀, hR₀⟩
  have hR₀_lt_one : R₀ < 1 := by
    have hnorm : ‖(R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 :=
      mem_ball_zero_iff.mp (sigmaSet_subset_ball _ hR₀.2)
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR₀.1.le,
      Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
  apply le_antisymm
  · exact csInf_le_csInf (angleRadiusSet_bddBelow S θ) ⟨R₀, hR₀⟩ Set.subset_union_left
  · refine le_csInf ⟨R₀, Or.inl hR₀⟩ fun x hx ↦ ?_
    rcases hx with hx | rfl
    · exact csInf_le hAbdd hx
    · exact (csInf_le hAbdd hR₀).trans hR₀_lt_one.le

/-- When the ray at angle `θ` does not meet `sigmaSet (Complex.ofReal '' S)`, `angleRadius S θ`
equals `1`. -/
theorem angleRadius_eq_one_of_disjoint {S : Set ℝ} {θ : ℝ}
    (hdisj : ∀ R : ℝ, 0 < R →
      (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∉ sigmaSet (Complex.ofReal '' S)) :
    angleRadius S θ = 1 := by
  rw [angleRadius_def]
  have hemp :
      {R : ℝ | 0 < R ∧
        (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ sigmaSet (Complex.ofReal '' S)} = ∅ := by
    ext R
    simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, not_and]
    exact fun hR ↦ hdisj R hR
  rw [hemp, Set.empty_union, csInf_singleton]

/-- Lower-bound characterization of `angleRadius S θ` for `B ≤ 1`. -/
theorem le_angleRadius_iff {S : Set ℝ} {θ B : ℝ} (hB : B ≤ 1) :
    B ≤ angleRadius S θ ↔
      ∀ R : ℝ, 0 < R →
        (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ sigmaSet (Complex.ofReal '' S) → B ≤ R := by
  rw [angleRadius_def]
  constructor
  · intro h R hR hz
    exact h.trans (csInf_le (angleRadiusSet_bddBelow S θ) (Or.inl ⟨hR, hz⟩))
  · intro h
    refine le_csInf ⟨1, Or.inr rfl⟩ fun R hR ↦ ?_
    rcases hR with hR | rfl
    · exact h R hR.1 hR.2
    · exact hB

/-- Conjugation symmetry implies `angleRadius S (-θ) = angleRadius S θ`. -/
theorem angleRadius_neg_angle_eq (S : Set ℝ) (θ : ℝ) :
    angleRadius S (-θ) = angleRadius S θ := by
  rw [angleRadius_def, angleRadius_def]
  congr 2
  ext R
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ?_
  have hconj :
      (R : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
        starRingEnd ℂ ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp [map_mul, Complex.conj_ofReal]
  rw [hconj, conj_mem_sigmaSet_image_ofReal_iff]

/-- For a symmetric real coefficient set `S`, shifting the ray angle by `π` preserves
`angleRadius`. -/
theorem angleRadius_add_pi_eq {S : Set ℝ} (hsym : IsSymmetricCoeffSet S) (θ : ℝ) :
    angleRadius S (θ + Real.pi) = angleRadius S θ := by
  rw [angleRadius_def, angleRadius_def]
  congr 2
  ext R
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ?_
  have hneg :
      (R : ℂ) * Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) =
        -((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [hneg, neg_mem_sigmaSet_image_ofReal_iff hsym]

/-- Shifting the ray angle by `2 * π` preserves `angleRadius`. -/
theorem angleRadius_add_two_pi_eq (S : Set ℝ) (θ : ℝ) :
    angleRadius S (θ + 2 * Real.pi) = angleRadius S θ := by
  rw [angleRadius_def, angleRadius_def]
  congr 2
  ext R
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ?_
  have hper :
      (R : ℂ) * Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, mul_assoc (2 : ℂ), ← mul_assoc (2 : ℂ) (Real.pi : ℂ) Complex.I,
      Complex.exp_two_pi_mul_I, mul_one]
  rw [hper]

/-- For any non-real ray angle (`Real.sin θ ≠ 0`), `outerRadius S ≤ angleRadius S θ` whenever
`sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal` is nonempty. -/
theorem outerRadius_le_angleRadius {S : Set ℝ}
    (hne : (sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal).Nonempty)
    {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    outerRadius S ≤ angleRadius S θ := by
  rw [le_angleRadius_iff (outerRadius_lt_one_of_nonempty hne).le]
  intro R hR hz
  have hnot_real : (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∉ Set.range Complex.ofReal := by
    rintro ⟨x, hx⟩
    have him := congrArg Complex.im hx
    rw [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.exp_ofReal_mul_I_im] at him
    exact mul_ne_zero hR.ne' hsin him.symm
  have hnorm : ‖(R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = R := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  simpa only [hnorm] using outerRadius_le_norm_of_mem_sdiff ⟨hz, hnot_real⟩

/-- For a symmetric normalized real coefficient set `S` and any non-real ray angle
(`Real.sin θ ≠ 0`), `outerRadius S ≤ angleRadius S θ`. -/
theorem outerRadius_le_angleRadius_of_isNormalized_isSymmetric {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S)
    {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    outerRadius S ≤ angleRadius S θ :=
  outerRadius_le_angleRadius (nonempty_sigmaSet_sdiff_real_of_isNormalized_isSymmetric hS hsym)
    hsin

end Radii

section OuterAnnulus

/-- **Cauchy outer annulus containment**: for any finite set `S : Set ℂ` containing a nonzero
element, every `z ∈ sigmaSet S` lies in the annulus `(coeffRatioMax S + 1)⁻¹ ≤ ‖z‖ < 1`
(valid even when `0 ∈ S`). -/
theorem sigmaSet_subset_annulus_coeffRatioMax {S : Set ℂ} (hfin : S.Finite)
    (hne : ∃ t ∈ S, t ≠ 0) :
    sigmaSet S ⊆ {z : ℂ | (coeffRatioMax S + 1)⁻¹ ≤ ‖z‖ ∧ ‖z‖ < 1} := by
  have h1 : 1 ≤ coeffRatioMax S := one_le_coeffRatioMax hfin hne
  intro z hz
  rw [mem_sigmaSet] at hz
  rcases hz with ⟨hz_ball, p, hp, hp0, _, hroot⟩
  have hz_lt_one : ‖z‖ < 1 := mem_ball_zero_iff.mp hz_ball
  refine ⟨?_, hz_lt_one⟩
  by_contra hlt
  have hz_lt : ‖z‖ < (coeffRatioMax S + 1)⁻¹ := lt_of_not_ge hlt
  have hε : 0 < (coeffRatioMax S + 1)⁻¹ - ‖z‖ := sub_pos.mpr hz_lt
  have hev := exists_eventually_root_partialSum_of_tsum_eq_zero hfin.isBounded hp hp0
    hz_ball hroot hε
  obtain ⟨N, w, ⟨_, hw_ball⟩, hw_root⟩ := hev.exists
  have hw_ann := cauchy_polynomial_root_annulus hfin (fun j _ ↦ hp j) hp0 hw_root
  have hw_dist : ‖w - z‖ < (coeffRatioMax S + 1)⁻¹ - ‖z‖ := by
    simpa [dist_eq_norm] using Metric.mem_ball.mp hw_ball
  have hw_tri : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by
    simpa [add_sub_cancel] using norm_add_le z (w - z)
  linarith [hw_ann.1, h1]

/-- Normalized real specialization of the Cauchy outer annulus containment: for any normalized
real coefficient set `S`, `sigmaSet (Complex.ofReal '' S)` lies in
`{z : ℂ | (maxAbsCoeff S + 1)⁻¹ ≤ ‖z‖ ∧ ‖z‖ < 1}`. -/
theorem sigmaSet_image_ofReal_subset_annulus_maxAbsCoeff {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) :
    sigmaSet (Complex.ofReal '' S) ⊆ {z : ℂ | (maxAbsCoeff S + 1)⁻¹ ≤ ‖z‖ ∧ ‖z‖ < 1} := by
  have hfin : (Complex.ofReal '' S).Finite := hS.finite.image _
  have hne : ∃ t ∈ Complex.ofReal '' S, t ≠ 0 :=
    ⟨1, ⟨1, hS.one_mem, by simp⟩, one_ne_zero⟩
  have hsub := sigmaSet_subset_annulus_coeffRatioMax hfin hne
  rwa [coeffRatioMax_image_ofReal_of_isNormalizedCoeffSet hS] at hsub

/-- General Cauchy lower bound on `innerRadius S` for finite real sets containing a nonzero
element. -/
theorem inv_coeffRatioMax_add_one_le_innerRadius {S : Set ℝ} (hfin : S.Finite)
    (hne : ∃ t ∈ S, t ≠ 0) :
    (coeffRatioMax (Complex.ofReal '' S) + 1)⁻¹ ≤ innerRadius S := by
  have hfin_c : (Complex.ofReal '' S).Finite := hfin.image _
  have hne_c : ∃ t ∈ Complex.ofReal '' S, t ≠ 0 :=
    let ⟨t, ht, ht0⟩ := hne
    ⟨(t : ℂ), ⟨t, ht, rfl⟩, Complex.ofReal_ne_zero.mpr ht0⟩
  have h1 : 1 ≤ coeffRatioMax (Complex.ofReal '' S) := one_le_coeffRatioMax hfin_c hne_c
  have hle1 : (coeffRatioMax (Complex.ofReal '' S) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith)
  rw [le_innerRadius_iff]
  intro R hR hsub
  by_cases hR1 : 1 ≤ R
  · exact hle1.trans hR1
  · have hR_lt : R < 1 := lt_of_not_ge hR1
    have hnorm : ‖(R : ℂ)‖ = R := by
      rw [Complex.norm_real, Real.norm_of_nonneg hR.le]
    have hmem : (R : ℂ) ∈ sigmaSet (Complex.ofReal '' S) :=
      hsub ⟨hnorm.symm ▸ le_rfl, hnorm.symm ▸ hR_lt⟩
    simpa only [hnorm] using (sigmaSet_subset_annulus_coeffRatioMax hfin_c hne_c hmem).1

/-- Normalized Cauchy lower bound `(maxAbsCoeff S + 1)⁻¹ ≤ innerRadius S`. -/
theorem inv_maxAbsCoeff_add_one_le_innerRadius {S : Set ℝ} (hS : IsNormalizedCoeffSet S) :
    (maxAbsCoeff S + 1)⁻¹ ≤ innerRadius S := by
  have h := inv_coeffRatioMax_add_one_le_innerRadius hS.finite ⟨1, hS.one_mem, one_ne_zero⟩
  rwa [coeffRatioMax_image_ofReal_of_isNormalizedCoeffSet hS] at h

/-- General Cauchy lower bound on `outerRadius S` when non-real roots exist in
`sigmaSet (Complex.ofReal '' S)`. -/
theorem inv_coeffRatioMax_add_one_le_outerRadius {S : Set ℝ} (hfin : S.Finite)
    (hne : ∃ t ∈ S, t ≠ 0)
    (hne_nr : (sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal).Nonempty) :
    (coeffRatioMax (Complex.ofReal '' S) + 1)⁻¹ ≤ outerRadius S := by
  have hfin_c : (Complex.ofReal '' S).Finite := hfin.image _
  have hne_c : ∃ t ∈ Complex.ofReal '' S, t ≠ 0 :=
    let ⟨t, ht, ht0⟩ := hne
    ⟨(t : ℂ), ⟨t, ht, rfl⟩, Complex.ofReal_ne_zero.mpr ht0⟩
  have hpos : 0 < (coeffRatioMax (Complex.ofReal '' S) + 1)⁻¹ := by
    have h1 := one_le_coeffRatioMax hfin_c hne_c
    positivity
  refine le_outerRadius_of_subset_annulus_of_nonempty hne_nr hpos ?_
  exact Set.sdiff_subset.trans (sigmaSet_subset_annulus_coeffRatioMax hfin_c hne_c)

/-- Normalized Cauchy lower bound `(maxAbsCoeff S + 1)⁻¹ ≤ outerRadius S` whenever non-real
roots exist in `sigmaSet (Complex.ofReal '' S)`. -/
theorem inv_maxAbsCoeff_add_one_le_outerRadius_of_nonempty {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S)
    (hne_nr : (sigmaSet (Complex.ofReal '' S) \ Set.range Complex.ofReal).Nonempty) :
    (maxAbsCoeff S + 1)⁻¹ ≤ outerRadius S := by
  have h := inv_coeffRatioMax_add_one_le_outerRadius hS.finite ⟨1, hS.one_mem, one_ne_zero⟩
    hne_nr
  rwa [coeffRatioMax_image_ofReal_of_isNormalizedCoeffSet hS] at h

/-- Normalized symmetric Cauchy lower bound `(maxAbsCoeff S + 1)⁻¹ ≤ outerRadius S`. -/
theorem inv_maxAbsCoeff_add_one_le_outerRadius {S : Set ℝ} (hS : IsNormalizedCoeffSet S)
    (hsym : IsSymmetricCoeffSet S) :
    (maxAbsCoeff S + 1)⁻¹ ≤ outerRadius S :=
  inv_maxAbsCoeff_add_one_le_outerRadius_of_nonempty hS
    (nonempty_sigmaSet_sdiff_real_of_isNormalized_isSymmetric hS hsym)

/-- General Cauchy lower bound on `angleRadius S θ` for finite real sets containing a nonzero
element. -/
theorem inv_coeffRatioMax_add_one_le_angleRadius {S : Set ℝ} (hfin : S.Finite)
    (hne : ∃ t ∈ S, t ≠ 0) (θ : ℝ) :
    (coeffRatioMax (Complex.ofReal '' S) + 1)⁻¹ ≤ angleRadius S θ := by
  have hfin_c : (Complex.ofReal '' S).Finite := hfin.image _
  have hne_c : ∃ t ∈ Complex.ofReal '' S, t ≠ 0 :=
    let ⟨t, ht, ht0⟩ := hne
    ⟨(t : ℂ), ⟨t, ht, rfl⟩, Complex.ofReal_ne_zero.mpr ht0⟩
  have h1 : 1 ≤ coeffRatioMax (Complex.ofReal '' S) := one_le_coeffRatioMax hfin_c hne_c
  have hle1 : (coeffRatioMax (Complex.ofReal '' S) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith)
  rw [le_angleRadius_iff hle1]
  intro R hR hz
  have hnorm : ‖(R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = R := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  simpa only [hnorm] using (sigmaSet_subset_annulus_coeffRatioMax hfin_c hne_c hz).1

/-- Normalized Cauchy lower bound `(maxAbsCoeff S + 1)⁻¹ ≤ angleRadius S θ`. -/
theorem inv_maxAbsCoeff_add_one_le_angleRadius {S : Set ℝ} (hS : IsNormalizedCoeffSet S)
    (θ : ℝ) :
    (maxAbsCoeff S + 1)⁻¹ ≤ angleRadius S θ := by
  have h := inv_coeffRatioMax_add_one_le_angleRadius hS.finite ⟨1, hS.one_mem, one_ne_zero⟩ θ
  rwa [coeffRatioMax_image_ofReal_of_isNormalizedCoeffSet hS] at h

private lemma tsum_const_tail_root {a b r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hab : a * (1 - r) + b * r = 0) :
    ∑' j : ℕ, ((if j = 0 then a else b : ℝ) : ℂ) * (r : ℂ) ^ j = 0 := by
  let p : ℕ → ℝ := fun j ↦ if j = 0 then a else b
  have hnorm_lt : ‖(r : ℂ)‖ < 1 := by
    rwa [Complex.norm_real, Real.norm_of_nonneg hr0]
  have hbdd : Bornology.IsBounded ({a, b} : Set ℝ) :=
    ((Set.finite_singleton b).insert a).isBounded
  have hsum : Summable (fun j : ℕ ↦ (p j : ℂ) * (r : ℂ) ^ j) := by
    refine summable_ofReal_powerSeries_of_isBounded hbdd (fun j ↦ ?_) hnorm_lt
    by_cases hj : j = 0
    · simp [p, hj]
    · simp [p, hj]
  have hsplit := hsum.tsum_eq_zero_add
  have htail : ∑' m : ℕ, (p (m + 1) : ℂ) * (r : ℂ) ^ (m + 1) =
      (b : ℂ) * (r : ℂ) * (1 - (r : ℂ))⁻¹ := by
    have hcongr : (fun m : ℕ ↦ (p (m + 1) : ℂ) * (r : ℂ) ^ (m + 1)) =
        fun m : ℕ ↦ ((b : ℂ) * (r : ℂ)) * (r : ℂ) ^ m := by
      ext m
      simp [p, pow_succ', mul_assoc]
    rw [hcongr, tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm_lt]
  have h1r_ne : (1 - (r : ℂ)) ≠ 0 := by
    intro h0
    have hr_eq : (r : ℂ) = 1 := (sub_eq_zero.mp h0).symm
    have : r = 1 := Complex.ofReal_injective hr_eq
    linarith
  have hab_c : (a : ℂ) * (1 - (r : ℂ)) + (b : ℂ) * (r : ℂ) = 0 := by
    exact_mod_cast hab
  rw [hsplit, htail]
  simp only [p, ↓reduceIte, pow_zero, mul_one]
  calc
    (a : ℂ) + (b : ℂ) * (r : ℂ) * (1 - (r : ℂ))⁻¹
        = ((a : ℂ) * (1 - (r : ℂ)) + (b : ℂ) * (r : ℂ)) * (1 - (r : ℂ))⁻¹ := by
          field_simp [h1r_ne]
    _ = 0 := by rw [hab_c, zero_mul]

/-- Sharpness of the Cauchy outer annulus bound when the extremal nonzero elements have opposite
signs: if `s_min, s_max ∈ S` achieve `minPosNorm S` and `maxAbsCoeff S` with `s_min * s_max < 0`,
then `((coeffRatioMax (Complex.ofReal '' S) + 1 : ℝ)⁻¹ : ℂ) ∈ sigmaSet (Complex.ofReal '' S)`. -/
theorem inv_coeffRatioMax_add_one_mem_sigmaSet_of_opposite_sign {S : Set ℝ} (hfin : S.Finite)
    {s_min s_max : ℝ} (hs_min : s_min ∈ S) (hs_max : s_max ∈ S) (hs_min0 : s_min ≠ 0)
    (hmin : |s_min| = minPosNorm S) (hmax : |s_max| = maxAbsCoeff S)
    (hopp : s_min * s_max < 0) :
    ((coeffRatioMax (Complex.ofReal '' S) + 1 : ℝ)⁻¹ : ℂ) ∈ sigmaSet (Complex.ofReal '' S) := by
  have hfin_c : (Complex.ofReal '' S).Finite := hfin.image _
  have hne_c : ∃ t ∈ Complex.ofReal '' S, t ≠ 0 :=
    ⟨(s_min : ℂ), ⟨s_min, hs_min, rfl⟩, Complex.ofReal_ne_zero.mpr hs_min0⟩
  set M : ℝ := coeffRatioMax (Complex.ofReal '' S)
  have hM_eq : M = |s_max| / |s_min| := by
    dsimp only [M]
    rw [coeffRatioMax_eq_div hfin_c hne_c, maxAbsCoeff_image_ofReal, minPosNorm_image_ofReal,
      hmin, hmax]
  have hM_ge_one : 1 ≤ M := one_le_coeffRatioMax hfin_c hne_c
  set r : ℝ := (M + 1)⁻¹
  have hr0 : 0 < r := inv_pos.mpr (by linarith)
  have hr1 : r < 1 := by
    dsimp only [r]
    rw [inv_lt_one_iff₀]
    right
    linarith
  have hs_min_abs_pos : 0 < |s_min| := abs_pos.mpr hs_min0
  have hs_max_eq : s_max = -M * s_min := by
    have hM_opp : M = -s_max / s_min := by
      rw [hM_eq]
      rcases lt_or_gt_of_ne hs_min0 with hs_min_neg | hs_min_pos
      · have hs_max_pos : 0 < s_max := by nlinarith
        rw [abs_of_pos hs_max_pos, abs_of_neg hs_min_neg]
        ring
      · have hs_max_neg : s_max < 0 := by nlinarith
        rw [abs_of_neg hs_max_neg, abs_of_pos hs_min_pos]
    rw [hM_opp]
    field_simp [hs_min0]
  have hab : s_min * (1 - r) + s_max * r = 0 := by
    have hM1_ne : M + 1 ≠ 0 := by linarith
    dsimp only [r]
    rw [hs_max_eq]
    field_simp [hM1_ne]
    ring
  have hz_eq : ((coeffRatioMax (Complex.ofReal '' S) + 1 : ℝ)⁻¹ : ℂ) = (r : ℂ) := by
    dsimp only [r, M]
    push_cast
    rfl
  have hnorm_lt : ‖((coeffRatioMax (Complex.ofReal '' S) + 1 : ℝ)⁻¹ : ℂ)‖ < 1 := by
    rw [hz_eq, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact hr1
  refine (mem_sigmaSet_image_ofReal_iff hfin.isBounded).mpr
    ⟨hnorm_lt, fun j ↦ if j = 0 then s_min else s_max, fun j ↦ ?_, hs_min0, ?_⟩
  · by_cases hj : j = 0 <;> simp [hj, hs_min, hs_max]
  · rw [hz_eq]
    exact tsum_const_tail_root hr0.le hr1 hab

/-- For every symmetric normalized real coefficient set `S`, `(maxAbsCoeff S + 1)⁻¹` belongs to
`unitSigmaSet (Complex.ofReal '' S)`. -/
theorem inv_maxAbsCoeff_add_one_mem_unitSigmaSet {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S) :
    ((maxAbsCoeff S + 1)⁻¹ : ℂ) ∈ unitSigmaSet (Complex.ofReal '' S) := by
  set M : ℝ := maxAbsCoeff S
  have hM1 : 1 ≤ M := one_le_maxAbsCoeff_of_isNormalizedCoeffSet hS
  have hnegM : -M ∈ S := neg_maxAbsCoeff_mem_of_isSymmetric_finite hS.finite hS.nonempty hsym
  set r : ℝ := (M + 1)⁻¹
  have hr0 : 0 < r := inv_pos.mpr (by linarith)
  have hr1 : r < 1 := by
    dsimp only [r]
    rw [inv_lt_one_iff₀]
    right
    linarith
  have hab : (1 : ℝ) * (1 - r) + (-M) * r = 0 := by
    have hM1_ne : M + 1 ≠ 0 := by linarith
    dsimp only [r]
    field_simp [hM1_ne]
    ring
  have hz_eq : ((maxAbsCoeff S + 1)⁻¹ : ℂ) = (r : ℂ) := by
    dsimp only [r, M]
    push_cast
    rfl
  have hnorm_lt : ‖((maxAbsCoeff S + 1)⁻¹ : ℂ)‖ < 1 := by
    rw [hz_eq, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact hr1
  refine (mem_unitSigmaSet_image_ofReal_iff hS.finite.isBounded).mpr
    ⟨hnorm_lt, fun j ↦ if j = 0 then 1 else -M, fun j ↦ ?_, rfl, ?_⟩
  · by_cases hj : j = 0 <;> simp [hj, hS.one_mem, hnegM]
  · rw [hz_eq]
    exact tsum_const_tail_root hr0.le hr1 hab

/-- For a symmetric normalized real coefficient set `S` with `1 < maxAbsCoeff S`,
`1 / maxAbsCoeff S` belongs to `unitSigmaSet (Complex.ofReal '' S)` via the linear polynomial
`1 - maxAbsCoeff S * z`. -/
theorem inv_maxAbsCoeff_mem_unitSigmaSet {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S) (hM : 1 < maxAbsCoeff S) :
    (1 / maxAbsCoeff S : ℂ) ∈ unitSigmaSet (Complex.ofReal '' S) := by
  have hM_pos : 0 < maxAbsCoeff S := zero_lt_one.trans hM
  have hnegM : -maxAbsCoeff S ∈ S :=
    neg_maxAbsCoeff_mem_of_isSymmetric_finite hS.finite hS.nonempty hsym
  let z : ℂ := (1 / maxAbsCoeff S : ℂ)
  have hz_eq : z = ((1 / maxAbsCoeff S : ℝ) : ℂ) := by
    dsimp only [z]
    push_cast
    rfl
  have hz_lt : ‖z‖ < 1 := by
    rw [hz_eq, Complex.norm_real, Real.norm_of_nonneg (div_nonneg zero_le_one hM_pos.le),
      one_div]
    exact (inv_lt_one_iff₀).mpr (Or.inr hM)
  let p : ℕ → ℂ
    | 0 => 1
    | _ + 1 => ((-maxAbsCoeff S : ℝ) : ℂ)
  have hp_mem : ∀ j ≤ 1, p j ∈ Complex.ofReal '' S := by
    intro j _
    rcases j with _ | j
    · exact ⟨1, hS.one_mem, by simp [p]⟩
    · exact ⟨-maxAbsCoeff S, hnegM, by simp [p]⟩
  have hroot : ∑ j ∈ Finset.range 2, p j * z ^ j = 0 := by
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
      pow_one, p, z]
    push_cast
    field_simp [hM_pos.ne']
    ring
  exact mem_unitSigmaSet_of_poly_eq_zero hz_lt hp_mem rfl hroot

/-- For every symmetric normalized real coefficient set `S`, the angular radius at `θ = 0` equals
`(maxAbsCoeff S + 1)⁻¹`. -/
theorem angleRadius_zero_eq_inv_maxAbsCoeff_add_one {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsym : IsSymmetricCoeffSet S) :
    angleRadius S 0 = (maxAbsCoeff S + 1)⁻¹ := by
  apply le_antisymm
  · have hM1 : 1 ≤ maxAbsCoeff S := one_le_maxAbsCoeff_of_isNormalizedCoeffSet hS
    have hr_pos : 0 < (maxAbsCoeff S + 1)⁻¹ := inv_pos.mpr (by linarith)
    have hunit : (((maxAbsCoeff S + 1)⁻¹ : ℝ) : ℂ) ∈ unitSigmaSet (Complex.ofReal '' S) := by
      push_cast
      exact inv_maxAbsCoeff_add_one_mem_unitSigmaSet hS hsym
    have hmem :
        ((((maxAbsCoeff S + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) ∈
          sigmaSet (Complex.ofReal '' S) := by
      simpa using unitSigmaSet_subset_sigmaSet _ hunit
    exact angleRadius_le_of_mem hr_pos hmem
  · exact inv_maxAbsCoeff_add_one_le_angleRadius hS 0

end OuterAnnulus

end Papers.arxiv_2505_18317
