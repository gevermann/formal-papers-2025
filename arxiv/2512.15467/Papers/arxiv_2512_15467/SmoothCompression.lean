module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Müller, Yuri Tomilov, "On
   regularity of compressions and diagonals of operator functions", arXiv:2512.15467,
   https://arxiv.org/abs/2512.15467, DOI: https://doi.org/10.1112/jlms.70433. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.OperatorCompression.Bourin

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Smooth Scalar Compressions of Bounded Operators

Formalization of smooth scalar compressions (`\label{partition_intro}`, Section 5) of Vladimir
Müller and Yuri Tomilov, *On regularity of compressions and diagonals of operator functions*
(`arXiv:2512.15467`, `continuous_parameter22.tex`), under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.15467».smooth_scalar_compression`: given `A : H →L[ℂ] H`, an open set
  `Ω ⊆ ℂ`, smoothness order `r : ℕ∞`, and a real-$C^r$ function `d : ℂ → ℂ` mapping `Ω` into
  `interior A.essentialNumericalRange`, constructs a sequence `u : ℕ → ℂ → H` of real-$C^r$
  unit-vector-valued maps satisfying `⟪u m ω, u n ω'⟫_ℂ = 0` for `m ≠ n`,
  `⟪u n ω, A (u n ω)⟫_ℂ = d ω`, and an infinite-dimensional separable complex Hilbert space `X`
  with a real-$C^r$ isometry-valued map `S : ℂ → (X →L[ℂ] H)` satisfying
  `A.compression (S ω) = d ω • 1` on `Ω`.
- `Papers.«arxiv-2512.15467».smooth_scalar_compression_quadCycleL2_witness`: intended-domain
  non-vacuity witness on `lp (fun _ : ℕ ↦ ℂ) 2` for `ContinuousLinearMap.quadCycleL2`.

## Source correspondence

- `continuous_parameter22.tex`:
  - Section 1 (`\label{partition_intro}`, `lines 341–357`) and Section 5 (`lines 1372–1487`):
    `smooth_scalar_compression`, `smooth_scalar_compression_quadCycleL2_witness`.

## Formalization notes

None.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Topology ENNReal

namespace Papers.arxiv_2512_15467

section TriangleBarycentric

private noncomputable def triVertex (z₀ : ℂ) (R : ℝ) : Fin 3 → ℂ
  | 0 => z₀ + (R : ℂ)
  | 1 => z₀ + (-(R / 2) : ℝ) + ((R * Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  | 2 => z₀ + (-(R / 2) : ℝ) - ((R * Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

private lemma triVertex_mem_ball {z₀ : ℂ} {R : ℝ} (hR : 0 < R) (j : Fin 3) :
    triVertex z₀ R j ∈ Metric.ball z₀ (2 * R) := by
  rw [Metric.mem_ball, dist_eq_norm]
  fin_cases j <;> dsimp only
  · simp only [triVertex, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hR.le]
    linarith
  · have hsq : ‖triVertex z₀ R 1 - z₀‖ ^ 2 = R ^ 2 := by
      have hdiff : triVertex z₀ R 1 - z₀ =
          (-(R / 2) : ℝ) + ((R * Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
        simp [triVertex]; ring
      rw [hdiff, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    have hnorm : ‖triVertex z₀ R 1 - z₀‖ = R := by
      nlinarith [norm_nonneg (triVertex z₀ R 1 - z₀)]
    change ‖triVertex z₀ R 1 - z₀‖ < 2 * R
    rw [hnorm]
    linarith
  · have hsq : ‖triVertex z₀ R 2 - z₀‖ ^ 2 = R ^ 2 := by
      have hdiff : triVertex z₀ R 2 - z₀ =
          (-(R / 2) : ℝ) - ((R * Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
        simp [triVertex]; ring
      rw [hdiff, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_self, sub_zero, Complex.sub_im,
        Complex.mul_im, add_zero, zero_sub]
      have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    have hnorm : ‖triVertex z₀ R 2 - z₀‖ = R := by
      nlinarith [norm_nonneg (triVertex z₀ R 2 - z₀)]
    change ‖triVertex z₀ R 2 - z₀‖ < 2 * R
    rw [hnorm]
    linarith

private noncomputable def baryCoord (z₀ : ℂ) (R : ℝ) : Fin 3 → ℂ → ℝ
  | 0 => fun w ↦ 1 / 3 + (2 / 3) * ((w - z₀).re / R)
  | 1 => fun w ↦ 1 / 3 - (1 / 3) * ((w - z₀).re / R) +
      (1 / Real.sqrt 3) * ((w - z₀).im / R)
  | 2 => fun w ↦ 1 / 3 - (1 / 3) * ((w - z₀).re / R) -
      (1 / Real.sqrt 3) * ((w - z₀).im / R)

private lemma sum_baryCoord (z₀ : ℂ) (R : ℝ) (w : ℂ) :
    ∑ j : Fin 3, baryCoord z₀ R j w = 1 := by
  rw [Fin.sum_univ_three]
  simp only [baryCoord]
  ring

private lemma sum_baryCoord_mul_triVertex (z₀ : ℂ) {R : ℝ} (hR : R ≠ 0) (w : ℂ) :
    ∑ j : Fin 3, (baryCoord z₀ R j w : ℂ) * triVertex z₀ R j = w := by
  rw [Fin.sum_univ_three]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsne : Real.sqrt 3 ≠ 0 := by positivity
  apply Complex.ext <;>
    simp only [baryCoord, triVertex, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.add_im, Complex.mul_im, Complex.sub_im,
      Complex.I_re, Complex.I_im, zero_mul, sub_zero, add_zero, mul_zero, mul_one] <;>
    · field_simp [hR, hsne]
      nlinarith [hs]

private lemma baryCoord_pos_of_mem_ball {z₀ : ℂ} {R : ℝ} (hR : 0 < R) {w : ℂ}
    (hw : w ∈ Metric.ball z₀ (R / 4)) (j : Fin 3) : 0 < baryCoord z₀ R j w := by
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hre : |(w - z₀).re| < R / 4 := (Complex.abs_re_le_norm _).trans_lt hw
  have him : |(w - z₀).im| < R / 4 := (Complex.abs_im_le_norm _).trans_lt hw
  have hre_div : |(w - z₀).re / R| < 1 / 4 := by
    rw [abs_div, abs_of_pos hR]
    exact (div_lt_div_iff_of_pos_right hR).mpr hre |>.trans_eq (by field_simp [hR.ne'])
  have him_div : |(w - z₀).im / R| < 1 / 4 := by
    rw [abs_div, abs_of_pos hR]
    exact (div_lt_div_iff_of_pos_right hR).mpr him |>.trans_eq (by field_simp [hR.ne'])
  obtain ⟨hre_lo, hre_hi⟩ := abs_lt.mp hre_div
  obtain ⟨him_lo, him_hi⟩ := abs_lt.mp him_div
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hinv_pos : 0 < 1 / Real.sqrt 3 := by positivity
  have hinv_lt : 1 / Real.sqrt 3 < 1 := (div_lt_one (by positivity)).mpr hsqrt_gt
  have him_prod_lt : (1 / Real.sqrt 3) * ((w - z₀).im / R) < 1 / 4 := by nlinarith
  have him_prod_gt : -(1 / 4 : ℝ) < (1 / Real.sqrt 3) * ((w - z₀).im / R) := by nlinarith
  fin_cases j <;> simp only [baryCoord] <;> linarith

private lemma contDiff_baryCoord (z₀ : ℂ) (R : ℝ) (n : WithTop ℕ∞) (j : Fin 3) :
    ContDiff ℝ n (baryCoord z₀ R j) := by
  have hre : ContDiff ℝ n (fun w : ℂ ↦ (w - z₀).re / R) :=
    (Complex.reCLM.contDiff.comp (contDiff_id.sub contDiff_const)).div_const R
  have him : ContDiff ℝ n (fun w : ℂ ↦ (w - z₀).im / R) :=
    (Complex.imCLM.contDiff.comp (contDiff_id.sub contDiff_const)).div_const R
  fin_cases j
  · exact contDiff_const.add (contDiff_const.mul hre)
  · exact (contDiff_const.sub (contDiff_const.mul hre)).add (contDiff_const.mul him)
  · exact (contDiff_const.sub (contDiff_const.mul hre)).sub (contDiff_const.mul him)

end TriangleBarycentric

section RationalCoverAndPOU

private def ratCenter (p : ℚ × ℚ × ℚ) : ℂ := ⟨(p.1 : ℝ), (p.2.1 : ℝ)⟩

private def GoodBall {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (Ω : Set ℂ) (d : ℂ → ℂ) (p : ℚ × ℚ × ℚ) : Prop :=
  0 < (p.2.2 : ℝ) ∧
  Metric.closedBall (ratCenter p) (2 * (p.2.2 : ℝ)) ⊆ Ω ∧
  ∃ z : ℂ, ∃ ρ > 0, Metric.ball z ρ ⊆ interior A.essentialNumericalRange ∧
    ∀ ω ∈ Metric.closedBall (ratCenter p) (2 * (p.2.2 : ℝ)), d ω ∈ Metric.ball z (ρ / 8)

private lemma exists_goodBall_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) {Ω : Set ℂ} (hΩ : IsOpen Ω) {d : ℂ → ℂ} (hd_cont : ContinuousOn d Ω)
    (hdW : ∀ ω ∈ Ω, d ω ∈ interior A.essentialNumericalRange) {ω : ℂ} (hω : ω ∈ Ω) :
    ∃ p : ℚ × ℚ × ℚ, GoodBall A Ω d p ∧ ω ∈ Metric.ball (ratCenter p) (p.2.2 : ℝ) := by
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior (d ω) (hdW ω hω)
  have hd_at : ContinuousAt d ω := hd_cont.continuousAt (hΩ.mem_nhds hω)
  have hpre : d ⁻¹' Metric.ball (d ω) (ρ / 8) ∈ 𝓝 ω :=
    hd_at.preimage_mem_nhds (Metric.ball_mem_nhds (d ω) (by positivity))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hΩ.mem_nhds hω) hpre)
  obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (show ω.re - δ / 8 < ω.re + δ / 8 by linarith)
  obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (show ω.im - δ / 8 < ω.im + δ / 8 by linarith)
  obtain ⟨q₃, hq₃_lo, hq₃_hi⟩ := exists_rat_btwn (show δ / 4 < δ / 3 by linarith)
  let p : ℚ × ℚ × ℚ := (q₁, q₂, q₃)
  have hdist : dist (ratCenter p) ω < δ / 4 := by
    have hre : |(ratCenter p - ω).re| < δ / 8 := abs_lt.mpr ⟨by simp [ratCenter, p]; linarith,
      by simp [ratCenter, p]; linarith⟩
    have him : |(ratCenter p - ω).im| < δ / 8 := abs_lt.mpr ⟨by simp [ratCenter, p]; linarith,
      by simp [ratCenter, p]; linarith⟩
    have hle : ‖ratCenter p - ω‖ ≤ |(ratCenter p - ω).re| + |(ratCenter p - ω).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    rw [dist_eq_norm]
    linarith
  have hq₃_pos : 0 < (p.2.2 : ℝ) := by dsimp [p]; linarith
  have hsub_δ : Metric.closedBall (ratCenter p) (2 * (p.2.2 : ℝ)) ⊆ Metric.ball ω δ := by
    intro ω' hω'
    rw [Metric.mem_closedBall] at hω'
    rw [Metric.mem_ball]
    calc dist ω' ω ≤ dist ω' (ratCenter p) + dist (ratCenter p) ω := dist_triangle _ _ _
      _ < 2 * (q₃ : ℝ) + δ / 4 := add_lt_add_of_le_of_lt hω' hdist
      _ < 2 * (δ / 3) + δ / 4 := by linarith
      _ < δ := by linarith
  refine ⟨p, ⟨hq₃_pos, hsub_δ.trans (hδ_ball.trans Set.inter_subset_left), d ω, ρ, hρ_pos,
    hρ_ball, fun ω' hω' ↦ (hδ_ball (hsub_δ hω')).2⟩, ?_⟩
  rw [Metric.mem_ball, dist_comm]
  exact hdist.trans hq₃_lo

private def pouWeight (φ : ℕ → ℂ → ℝ) (k : ℕ) (z : ℂ) : ℝ :=
  φ k z * ∏ j ∈ Finset.range k, (1 - φ j z)

private lemma sum_pouWeight_eq_one_sub_prod (φ : ℕ → ℂ → ℝ) (n : ℕ) (z : ℂ) :
    ∑ k ∈ Finset.range n, pouWeight φ k z = 1 - ∏ j ∈ Finset.range n, (1 - φ j z) := by
  induction n with
  | zero => simp
  | @succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.prod_range_succ, pouWeight]
    ring

private lemma pouWeight_eq_zero_of_lt {φ : ℕ → ℂ → ℝ} {m k : ℕ} {z : ℂ} (hmk : m < k)
    (hm1 : φ m z = 1) : pouWeight φ k z = 0 := by
  have hprod : ∏ j ∈ Finset.range k, (1 - φ j z) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hmk) (by simp [hm1])
  simp [pouWeight, hprod]

private lemma sum_pouWeight_sq_ge_of_one {φ : ℕ → ℂ → ℝ}
    {m : ℕ} {z : ℂ} (hm1 : φ m z = 1) :
    1 / ((m + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.range (m + 1), pouWeight φ k z ^ 2 := by
  have hsum1 : ∑ k ∈ Finset.range (m + 1), pouWeight φ k z = 1 := by
    rw [sum_pouWeight_eq_one_sub_prod,
      Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self m)) (by simp [hm1]), sub_zero]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (m + 1)) (f := fun k ↦ pouWeight φ k z)
  rw [Finset.card_range, hsum1, one_pow] at hcs
  have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hpos, mul_comm]
  exact hcs

private lemma exists_goodBall_seq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) {Ω : Set ℂ} (hΩ : IsOpen Ω) {d : ℂ → ℂ} (hd_cont : ContinuousOn d Ω)
    (hdW : ∀ ω ∈ Ω, d ω ∈ interior A.essentialNumericalRange) {ω₀ : ℂ} (hω₀ : ω₀ ∈ Ω) :
    ∃ (ctr : ℕ → ℂ) (rad : ℕ → ℝ) (zc : ℕ → ℂ) (ρ : ℕ → ℝ),
      (∀ k, 0 < rad k) ∧ (∀ k, 0 < ρ k) ∧
      (∀ k, Metric.ball (zc k) (ρ k) ⊆ interior A.essentialNumericalRange) ∧
      (∀ k, ∀ ω ∈ Metric.closedBall (ctr k) (2 * rad k), d ω ∈ Metric.ball (zc k) (ρ k / 8)) ∧
      (∀ ω ∈ Ω, ∃ m : ℕ, ω ∈ Metric.ball (ctr m) (rad m)) := by
  obtain ⟨p₀, hp₀_good, _⟩ := exists_goodBall_mem A hΩ hd_cont hdW hω₀
  have : Nonempty {p : ℚ × ℚ × ℚ // GoodBall A Ω d p} := ⟨⟨p₀, hp₀_good⟩⟩
  obtain ⟨seq, hseq_surj⟩ := exists_surjective_nat {p : ℚ × ℚ × ℚ // GoodBall A Ω d p}
  let ctr : ℕ → ℂ := fun k ↦ ratCenter (seq k).1
  let rad : ℕ → ℝ := fun k ↦ ((seq k).1.2.2 : ℝ)
  let zc : ℕ → ℂ := fun k ↦ Classical.choose (seq k).2.2.2
  have hzc_spec : ∀ k, ∃ ρ > 0, Metric.ball (zc k) ρ ⊆ interior A.essentialNumericalRange ∧
      ∀ ω ∈ Metric.closedBall (ctr k) (2 * rad k), d ω ∈ Metric.ball (zc k) (ρ / 8) :=
    fun k ↦ Classical.choose_spec (seq k).2.2.2
  let ρ : ℕ → ℝ := fun k ↦ Classical.choose (hzc_spec k)
  refine ⟨ctr, rad, zc, ρ, fun k ↦ (seq k).2.1,
    fun k ↦ (Classical.choose_spec (hzc_spec k)).1,
    fun k ↦ (Classical.choose_spec (hzc_spec k)).2.1,
    fun k ↦ (Classical.choose_spec (hzc_spec k)).2.2, fun ω hω ↦ ?_⟩
  obtain ⟨p, hp_good, hωp⟩ := exists_goodBall_mem A hΩ hd_cont hdW hω
  obtain ⟨m, hm⟩ := hseq_surj ⟨p, hp_good⟩
  exact ⟨m, by simpa [ctr, rad, hm] using hωp⟩

private lemma exists_sq_pou (Ω : Set ℂ) (r : ℕ∞) (ctr : ℕ → ℂ) (rad : ℕ → ℝ)
    (hrad_pos : ∀ k, 0 < rad k) (hcover : ∀ ω ∈ Ω, ∃ m : ℕ, ω ∈ Metric.ball (ctr m) (rad m)) :
    ∃ φ h : ℕ → ℂ → ℝ,
      (∀ k, tsupport (φ k) ⊆ Metric.ball (ctr k) (2 * rad k)) ∧
      (∀ k, ContDiffOn ℝ (r : WithTop ℕ∞) (h k) Ω) ∧
      (∀ k ω, ω ∉ tsupport (φ k) → h k ω = 0) ∧
      (∀ m k ω, m < k → ω ∈ Metric.ball (ctr m) (rad m) → h k ω = 0) ∧
      (∀ m, ∀ ω ∈ Metric.ball (ctr m) (rad m), ω ∈ Ω →
        ∑ k ∈ Finset.range (m + 1), h k ω ^ 2 = 1) := by
  let bump : ∀ k, ContDiffBump (ctr k) := fun k ↦
    ⟨rad k, (3 / 2) * rad k, hrad_pos k, by linarith [hrad_pos k]⟩
  let φ : ℕ → ℂ → ℝ := fun k z ↦ bump k z
  have hφ_cd : ∀ k, ContDiff ℝ (r : WithTop ℕ∞) (φ k) := fun k ↦ (bump k).contDiff
  have hφ_one : ∀ k z, z ∈ Metric.closedBall (ctr k) (rad k) → φ k z = 1 :=
    fun k z hz ↦ (bump k).one_of_mem_closedBall hz
  have hφ_tsupp : ∀ k, tsupport (φ k) ⊆ Metric.ball (ctr k) (2 * rad k) := by
    intro k
    rw [(bump k).tsupport_eq]
    dsimp [bump]
    exact Metric.closedBall_subset_ball (by linarith [hrad_pos k])
  let ψ : ℕ → ℂ → ℝ := pouWeight φ
  have hψ_cd : ∀ k, ContDiff ℝ (r : WithTop ℕ∞) (ψ k) := fun k ↦
    (hφ_cd k).mul (contDiff_prod fun j _ ↦ contDiff_const.sub (hφ_cd j))
  have hψ_vanish : ∀ m k z, m < k → z ∈ Metric.ball (ctr m) (rad m) → ψ k z = 0 :=
    fun m k z hmk hz ↦ pouWeight_eq_zero_of_lt hmk (hφ_one m z (Metric.ball_subset_closedBall hz))
  let Φ : ℂ → ℝ := fun z ↦ ∑' k, ψ k z ^ 2
  have hΦ_eq_on : ∀ m, ∀ z ∈ Metric.ball (ctr m) (rad m),
      Φ z = ∑ k ∈ Finset.range (m + 1), ψ k z ^ 2 := fun m z hz ↦ by
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    rw [hψ_vanish m k z hk hz, zero_pow two_ne_zero]
  have hΦ_pos : ∀ ω ∈ Ω, 0 < Φ ω := by
    intro ω hω
    obtain ⟨m, hm⟩ := hcover ω hω
    rw [hΦ_eq_on m ω hm]
    have hge := sum_pouWeight_sq_ge_of_one (hφ_one m ω (Metric.ball_subset_closedBall hm))
    exact (by positivity : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ)).trans_le hge
  have hΦ_cd : ContDiffOn ℝ (r : WithTop ℕ∞) Φ Ω := by
    refine contDiffOn_of_locally_contDiffOn fun ω hω ↦ ?_
    obtain ⟨m, hm⟩ := hcover ω hω
    refine ⟨Metric.ball (ctr m) (rad m), Metric.isOpen_ball, hm, ?_⟩
    have hsum_cd : ContDiffOn ℝ (r : WithTop ℕ∞)
        (fun z ↦ ∑ k ∈ Finset.range (m + 1), ψ k z ^ 2) (Ω ∩ Metric.ball (ctr m) (rad m)) :=
      ContDiffOn.sum fun k _ ↦ ((hψ_cd k).pow 2).contDiffOn
    exact hsum_cd.congr fun z hz ↦ hΦ_eq_on m z hz.2
  let h : ℕ → ℂ → ℝ := fun k ω ↦ ψ k ω / Real.sqrt (Φ ω)
  refine ⟨φ, h, hφ_tsupp, fun k ↦ (hψ_cd k).contDiffOn.div
      (hΦ_cd.sqrt fun ω hω ↦ (hΦ_pos ω hω).ne')
      fun ω hω ↦ (Real.sqrt_pos.mpr (hΦ_pos ω hω)).ne',
    fun k ω hω ↦ ?_, fun m k ω hmk hω ↦ by simp [h, hψ_vanish m k ω hmk hω],
    fun m ω hωm hωΩ ↦ ?_⟩
  · have hφ0 : φ k ω = 0 := image_eq_zero_of_notMem_tsupport hω
    simp [h, ψ, pouWeight, hφ0]
  · have hΦp : 0 < Φ ω := hΦ_pos ω hωΩ
    simp_rw [h, div_pow, Real.sq_sqrt hΦp.le, ← Finset.sum_div, ← hΦ_eq_on m ω hωm]
    exact div_self hΦp.ne'

private lemma sum_finset_tri_diag (s : Finset ℕ) (c : ℕ → Fin 3 → ℝ)
    (B : ℕ → Fin 3 → ℕ → Fin 3 → ℂ)
    (hzero : ∀ k ∈ s, ∀ j : Fin 3, ∀ k' ∈ s, ∀ j' : Fin 3,
      (k, j) ≠ (k', j') → B k j k' j' = 0) :
    (∑ k ∈ s, ∑ j : Fin 3, ∑ k' ∈ s, ∑ j' : Fin 3,
      (c k j : ℂ) * ((c k' j' : ℂ) * B k j k' j')) =
      ∑ k ∈ s, ∑ j : Fin 3, ((c k j ^ 2 : ℝ) : ℂ) * B k j k j := by
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single j]
    · rw [← mul_assoc, ← Complex.ofReal_mul, ← sq]
    · intro j' _ hj'
      simp [hzero k hk j k hk j' (by simp [hj'.symm])]
    · intro hj_mem; exact False.elim (hj_mem (Finset.mem_univ j))
  · intro k' hk' hk_ne
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    simp [hzero k hk j k' hk' j' (by simp [hk_ne.symm])]
  · intro hk_mem; exact False.elim (hk_mem hk)

end RationalCoverAndPOU

section OrthoConstruction

private def natNatFinThreeEquiv : ℕ × ℕ × Fin 3 ≃ ℕ where
  toFun x := 3 * Nat.pair x.1 x.2.1 + x.2.2.val
  invFun m :=
    let p := Nat.unpair (m / 3)
    (p.1, p.2, ⟨m % 3, Nat.mod_lt m (by norm_num)⟩)
  left_inv x := by
    rcases x with ⟨n, k, ⟨j, hj⟩⟩
    have hdiv : (3 * Nat.pair n k + j) / 3 = Nat.pair n k := by omega
    have hmod : (3 * Nat.pair n k + j) % 3 = j := by omega
    simp [hdiv, hmod, Nat.unpair_pair]
  right_inv m := by
    simp only [Nat.pair_unpair]
    omega

private lemma exists_diagOrtho_family {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (a : ℕ → Fin 3 → ℂ)
    (ha : ∀ k j, a k j ∈ interior A.essentialNumericalRange) :
    ∃ v : ℕ → ℕ → Fin 3 → H,
      (∀ n k j, ‖v n k j‖ = 1) ∧
      (∀ n k j, ⟪v n k j, A (v n k j)⟫_ℂ = a k j) ∧
      (∀ n k j n' k' j', (n, k, j) ≠ (n', k', j') →
        ⟪v n k j, v n' k' j'⟫_ℂ = 0 ∧ ⟪v n k j, A (v n' k' j')⟫_ℂ = 0) := by
  let target : ℕ → ℂ := fun m ↦ a (natNatFinThreeEquiv.symm m).2.1
    (natNatFinThreeEquiv.symm m).2.2
  obtain ⟨w, _, hw_orth, hw_mat⟩ :=
    A.exists_orthonormal_mem_inner_eq_seq_of_mem_interior_essentialNumericalRange
      (L := (⊤ : Submodule ℂ H)) isClosed_univ target (fun _ ↦ ha _ _)
  refine ⟨fun n k j ↦ w (natNatFinThreeEquiv (n, k, j)),
    fun n k j ↦ hw_orth.1 _, fun n k j ↦ ?_, fun n k j n' k' j' hne ↦ ?_⟩
  · simpa [target, Equiv.symm_apply_apply] using
      hw_mat (natNatFinThreeEquiv (n, k, j)) (natNatFinThreeEquiv (n, k, j))
  · have hne' : natNatFinThreeEquiv (n, k, j) ≠ natNatFinThreeEquiv (n', k', j') :=
      fun heq ↦ hne (natNatFinThreeEquiv.injective heq)
    exact ⟨hw_orth.2 hne', by
      simpa [hne'] using
        hw_mat (natNatFinThreeEquiv (n, k, j)) (natNatFinThreeEquiv (n', k', j'))⟩

private noncomputable def orthSeqCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {e : ℕ → H} (he : Orthonormal ℂ e) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] H :=
  (he.orthogonalFamily).linearIsometry.toContinuousLinearMap

private lemma hasSum_orthSeqCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {e : ℕ → H} (he : Orthonormal ℂ e) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    HasSum (fun n ↦ x n • e n) (orthSeqCLM he x) := by
  simpa [orthSeqCLM, LinearIsometry.toSpanSingleton_apply] using
    (he.orthogonalFamily).hasSum_linearIsometry x

private lemma inner_orthSeqCLM_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {e : ℕ → H} (he : Orthonormal ℂ e) (x y : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪orthSeqCLM he x, orthSeqCLM he y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (he.orthogonalFamily).linearIsometry.inner_map_map x y

private lemma inner_orthSeqCLM_op_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (B : H →L[ℂ] H) {e₁ e₂ : ℕ → H}
    (he₁ : Orthonormal ℂ e₁) (he₂ : Orthonormal ℂ e₂)
    (horth : ∀ n m, ⟪e₁ n, B (e₂ m)⟫_ℂ = 0) (x y : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪orthSeqCLM he₁ x, B (orthSeqCLM he₂ y)⟫_ℂ = 0 := by
  have hright : ∀ n, ⟪e₁ n, B (orthSeqCLM he₂ y)⟫_ℂ = 0 := fun n ↦ by
    have hsum : HasSum (fun m ↦ y m * ⟪e₁ n, B (e₂ m)⟫_ℂ)
        ⟪e₁ n, B (orthSeqCLM he₂ y)⟫_ℂ := by
      have hmap := (hasSum_orthSeqCLM he₂ y).mapL ((innerSL ℂ (e₁ n)).comp B)
      simpa [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul, inner_smul_right]
        using hmap
    simp_rw [horth, mul_zero] at hsum
    exact hsum.unique hasSum_zero
  have hleft : Filter.Tendsto (fun s : Finset ℕ ↦ ⟪∑ n ∈ s, x n • e₁ n, B (orthSeqCLM he₂ y)⟫_ℂ)
      Filter.atTop (nhds ⟪orthSeqCLM he₁ x, B (orthSeqCLM he₂ y)⟫_ℂ) :=
    (continuous_id.inner continuous_const).continuousAt.tendsto.comp (hasSum_orthSeqCLM he₁ x)
  have hzero : Filter.Tendsto (fun s : Finset ℕ ↦ ⟪∑ n ∈ s, x n • e₁ n, B (orthSeqCLM he₂ y)⟫_ℂ)
      Filter.atTop (nhds 0) := by
    have heq : (fun s : Finset ℕ ↦ ⟪∑ n ∈ s, x n • e₁ n, B (orthSeqCLM he₂ y)⟫_ℂ) =
        fun _ ↦ (0 : ℂ) := by
      funext s
      simp [hright]
    rw [heq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hleft hzero

private lemma inner_orthSeqCLM_op_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) {e : ℕ → H}
    (he : Orthonormal ℂ e) (a : ℂ)
    (hmat : ∀ n m, ⟪e n, A (e m)⟫_ℂ = if n = m then a else 0)
    (x y : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪orthSeqCLM he x, A (orthSeqCLM he y)⟫_ℂ = a * ⟪x, y⟫_ℂ := by
  have hright : ∀ n, ⟪e n, A (orthSeqCLM he y)⟫_ℂ = y n * a := fun n ↦ by
    have hsum : HasSum (fun m ↦ y m * ⟪e n, A (e m)⟫_ℂ) ⟪e n, A (orthSeqCLM he y)⟫_ℂ := by
      have hmap := (hasSum_orthSeqCLM he y).mapL ((innerSL ℂ (e n)).comp A)
      simpa [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul, inner_smul_right]
        using hmap
    have hite : HasSum (fun m ↦ y m * (if n = m then a else 0)) (y n * a) := by
      have h0 : (fun m ↦ y m * (if n = m then a else 0)) =
          fun m ↦ if m = n then y n * a else 0 := by
        ext m
        by_cases hm : m = n
        · subst hm; simp
        · simp [hm, ne_comm.mp hm]
      rw [h0]
      exact hasSum_ite_eq n (y n * a)
    simp_rw [hmat] at hsum
    exact hsum.unique hite
  have hleft : Filter.Tendsto (fun s : Finset ℕ ↦ ⟪∑ n ∈ s, x n • e n, A (orthSeqCLM he y)⟫_ℂ)
      Filter.atTop (nhds ⟪orthSeqCLM he x, A (orthSeqCLM he y)⟫_ℂ) :=
    (continuous_id.inner continuous_const).continuousAt.tendsto.comp (hasSum_orthSeqCLM he x)
  have hlim : Filter.Tendsto (fun s : Finset ℕ ↦ ⟪∑ n ∈ s, x n • e n, A (orthSeqCLM he y)⟫_ℂ)
      Filter.atTop (nhds (a * ⟪x, y⟫_ℂ)) := by
    have heq : (fun s : Finset ℕ ↦ ⟪∑ n ∈ s, x n • e n, A (orthSeqCLM he y)⟫_ℂ) =
        fun s : Finset ℕ ↦ a * ∑ n ∈ s, ⟪x n, y n⟫_ℂ := by
      funext s
      simp_rw [sum_inner, inner_smul_left, hright, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [RCLike.inner_apply (𝕜 := ℂ), starRingEnd_apply]
      ring
    rw [heq]
    exact (continuous_const_mul a).continuousAt.tendsto.comp (lp.hasSum_inner x y)
  exact tendsto_nhds_unique hleft hlim

end OrthoConstruction

section MainSmoothTheorem

private lemma not_finiteDimensional_l2_nat :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := fun _ ↦
  Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := ℂ)).finite

private lemma separableSpace_l2_nat :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  exact lp.separableSpace (by simp)

/-- Smooth scalar compressions: given a bounded linear operator `A : H →L[ℂ] H`, an open set
`Ω ⊆ ℂ`, a smoothness order `r : ℕ∞`, and a real-$C^r$ function `d : ℂ → ℂ` mapping `Ω` into
`interior A.essentialNumericalRange`, there exist real-$C^r$ unit-vector-valued functions
`u : ℕ → ℂ → H` satisfying `⟪u m ω, u n ω'⟫_ℂ = 0` for `m ≠ n`, `⟪u n ω, A (u n ω)⟫_ℂ = d ω`,
and an infinite-dimensional separable complex Hilbert space `X` with a real-$C^r$ isometry-valued
map `S : ℂ → (X →L[ℂ] H)` such that `A.compression (S ω) = d ω • 1` for every `ω ∈ Ω`. -/
theorem smooth_scalar_compression {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) {Ω : Set ℂ} (hΩ : IsOpen Ω) (r : ℕ∞) {d : ℂ → ℂ}
    (hd : ContDiffOn ℝ (r : WithTop ℕ∞) d Ω)
    (hdW : ∀ ω ∈ Ω, d ω ∈ interior A.essentialNumericalRange) :
    ∃ u : ℕ → ℂ → H,
      (∀ n, ContDiffOn ℝ (r : WithTop ℕ∞) (u n) Ω) ∧
      (∀ n, ∀ ω ∈ Ω, ‖u n ω‖ = 1) ∧
      (∀ m n, m ≠ n → ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ⟪u m ω, u n ω'⟫_ℂ = 0) ∧
      (∀ n, ∀ ω ∈ Ω, ⟪u n ω, A (u n ω)⟫_ℂ = d ω) ∧
      (∃ (X : Type) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X) (_ : CompleteSpace X)
          (_ : ¬ FiniteDimensional ℂ X) (_ : TopologicalSpace.SeparableSpace X),
        ∃ S : ℂ → (X →L[ℂ] H), ContDiffOn ℝ (r : WithTop ℕ∞) S Ω ∧
          ∀ ω ∈ Ω, Isometry (S ω) ∧ A.compression (S ω) = d ω • (1 : X →L[ℂ] X)) := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨ω₀, hω₀⟩
  · refine ⟨fun _ _ ↦ 0, fun _ ↦ contDiffOn_empty, fun _ _ h ↦ False.elim h,
      fun _ _ _ _ h ↦ False.elim h, fun _ _ h ↦ False.elim h,
      lp (fun _ : ℕ ↦ ℂ) 2, inferInstance, inferInstance, inferInstance,
      not_finiteDimensional_l2_nat, separableSpace_l2_nat,
      fun _ ↦ 0, contDiffOn_empty, fun _ h ↦ False.elim h⟩
  obtain ⟨ctr, rad, zc, ρ, hrad_pos, hρ_pos, hρ_ball, hd_ball, hcover⟩ :=
    exists_goodBall_seq A hΩ hd.continuousOn hdW hω₀
  obtain ⟨φ, h, hφ_tsupp, hh_cd, hh_zero_of_not_tsupp, hh_vanish, hsum_hh_sq⟩ :=
    exists_sq_pou Ω r ctr rad hrad_pos hcover
  let a : ℕ → Fin 3 → ℂ := fun k j ↦ triVertex (zc k) (ρ k / 2) j
  have ha_mem : ∀ k j, a k j ∈ interior A.essentialNumericalRange := fun k j ↦
    hρ_ball k (by simpa [a, show 2 * (ρ k / 2) = ρ k by ring] using
      triVertex_mem_ball (half_pos (hρ_pos k)) j)
  let β : ℕ → Fin 3 → ℂ → ℝ := fun k j w ↦ baryCoord (zc k) (ρ k / 2) j w
  have hβ_sum : ∀ k w, ∑ j : Fin 3, β k j w = 1 := fun k w ↦ sum_baryCoord _ _ w
  have hβ_comb : ∀ k w, ∑ j : Fin 3, (β k j w : ℂ) * a k j = w :=
    fun k w ↦ sum_baryCoord_mul_triVertex (zc k) (half_pos (hρ_pos k)).ne' w
  have hβ_pos : ∀ k ω, ω ∈ Metric.ball (ctr k) (2 * rad k) → ∀ j : Fin 3, 0 < β k j (d ω) := by
    intro k ω hω j
    refine baryCoord_pos_of_mem_ball (half_pos (hρ_pos k)) ?_ j
    simpa [show (ρ k / 2) / 4 = ρ k / 8 by ring] using
      hd_ball k ω (Metric.ball_subset_closedBall hω)
  let c : ℕ → Fin 3 → ℂ → ℝ := fun k j ω ↦ h k ω * Real.sqrt (β k j (d ω))
  have hc_cd : ∀ k j, ContDiffOn ℝ (r : WithTop ℕ∞) (c k j) Ω := by
    intro k j
    refine contDiffOn_of_locally_contDiffOn fun ω hω ↦ ?_
    by_cases hmem : ω ∈ Metric.ball (ctr k) (2 * rad k)
    · refine ⟨Metric.ball (ctr k) (2 * rad k), Metric.isOpen_ball, hmem, ?_⟩
      have hd_sub : ContDiffOn ℝ (r : WithTop ℕ∞) d (Ω ∩ Metric.ball (ctr k) (2 * rad k)) :=
        hd.mono Set.inter_subset_left
      have hβd_cd : ContDiffOn ℝ (r : WithTop ℕ∞) (fun z ↦ β k j (d z))
          (Ω ∩ Metric.ball (ctr k) (2 * rad k)) :=
        (contDiff_baryCoord (zc k) (ρ k / 2) (r : WithTop ℕ∞) j).comp_contDiffOn hd_sub
      have hsqrt_cd : ContDiffOn ℝ (r : WithTop ℕ∞) (fun z ↦ Real.sqrt (β k j (d z)))
          (Ω ∩ Metric.ball (ctr k) (2 * rad k)) :=
        hβd_cd.sqrt fun z hz ↦ (hβ_pos k z hz.2 j).ne'
      exact ((hh_cd k).mono Set.inter_subset_left).mul hsqrt_cd
    · refine ⟨(tsupport (φ k))ᶜ, (isClosed_tsupport (φ k)).isOpen_compl,
        fun hts ↦ hmem (hφ_tsupp k hts), ?_⟩
      exact contDiffOn_const (c := (0 : ℝ)).congr fun z hz ↦ by
        simp [c, hh_zero_of_not_tsupp k z hz.2]
  have hc_sq : ∀ k j ω, c k j ω ^ 2 = h k ω ^ 2 * β k j (d ω) := by
    intro k j ω
    by_cases h0 : h k ω = 0
    · simp [c, h0]
    · have hts : ω ∈ tsupport (φ k) := by
        by_contra hnot
        exact h0 (hh_zero_of_not_tsupp k ω hnot)
      have hpos : 0 < β k j (d ω) := hβ_pos k ω (hφ_tsupp k hts) j
      simp only [c, mul_pow, Real.sq_sqrt hpos.le]
  have hc_vanish : ∀ m k ω, m < k → ω ∈ Metric.ball (ctr m) (rad m) → ∀ j, c k j ω = 0 :=
    fun m k ω hmk hω j ↦ by simp [c, hh_vanish m k ω hmk hω]
  obtain ⟨v, hv1, hvA, hv_orth⟩ := exists_diagOrtho_family A a ha_mem
  let u : ℕ → ℂ → H := fun n ω ↦ ∑' k : ℕ, ∑ j : Fin 3, (c k j ω : ℂ) • v n k j
  have hu_eq_sum : ∀ m n, ∀ ω ∈ Metric.ball (ctr m) (rad m),
      u n ω = ∑ k ∈ Finset.range (m + 1), ∑ j : Fin 3, (c k j ω : ℂ) • v n k j := by
    intro m n ω hω
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    simp [hc_vanish m k ω hk hω]
  have hu_cd : ∀ n, ContDiffOn ℝ (r : WithTop ℕ∞) (u n) Ω := by
    intro n
    refine contDiffOn_of_locally_contDiffOn fun ω hω ↦ ?_
    obtain ⟨m, hm⟩ := hcover ω hω
    refine ⟨Metric.ball (ctr m) (rad m), Metric.isOpen_ball, hm, ?_⟩
    have hsum_cd : ContDiffOn ℝ (r : WithTop ℕ∞)
        (fun z ↦ ∑ k ∈ Finset.range (m + 1), ∑ j : Fin 3, (c k j z : ℂ) • v n k j)
        (Ω ∩ Metric.ball (ctr m) (rad m)) := by
      refine ContDiffOn.sum fun k _ ↦ ContDiffOn.sum fun j _ ↦ ?_
      have hcC : ContDiffOn ℝ (r : WithTop ℕ∞) (fun z ↦ (c k j z : ℂ))
          (Ω ∩ Metric.ball (ctr m) (rad m)) :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn ((hc_cd k j).mono Set.inter_subset_left)
      exact hcC.smul_const (v n k j)
    exact hsum_cd.congr fun z hz ↦ hu_eq_sum m n z hz.2
  have hu_norm : ∀ n, ∀ ω ∈ Ω, ‖u n ω‖ = 1 := by
    intro n ω hω
    obtain ⟨m, hm⟩ := hcover ω hω
    have hinner_sq : ⟪u n ω, u n ω⟫_ℂ = 1 := by
      rw [hu_eq_sum m n ω hm, sum_inner]
      simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      rw [sum_finset_tri_diag (Finset.range (m + 1)) (fun k j ↦ c k j ω)
        (fun k j k' j' ↦ ⟪v n k j, v n k' j'⟫_ℂ)
        fun k _ j k' _ j' hne ↦ (hv_orth n k j n k' j' (by simp [hne])).1]
      have hvnorm : ∀ k j, ⟪v n k j, v n k j⟫_ℂ = 1 := fun k j ↦ by
        rw [inner_self_eq_norm_sq_to_K, hv1 n k j]; norm_num
      simp_rw [hvnorm, mul_one, hc_sq, Complex.ofReal_mul, ← Finset.mul_sum, ← Complex.ofReal_sum,
        hβ_sum, Complex.ofReal_one, mul_one, ← Complex.ofReal_sum, hsum_hh_sq m ω hm hω,
        Complex.ofReal_one]
    have hsq : ‖u n ω‖ ^ 2 = 1 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (u n ω), hinner_sq]; simp
    nlinarith [norm_nonneg (u n ω)]
  have hu_orth : ∀ m n, m ≠ n → ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ⟪u m ω, u n ω'⟫_ℂ = 0 := by
    intro m n hmn ω hω ω' hω'
    obtain ⟨M₁, hM₁⟩ := hcover ω hω
    obtain ⟨M₂, hM₂⟩ := hcover ω' hω'
    rw [hu_eq_sum M₁ m ω hM₁, hu_eq_sum M₂ n ω' hM₂, sum_inner]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [sum_inner]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun k' _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    rw [inner_smul_left, inner_smul_right,
      (hv_orth m k j n k' j' (by simp [hmn])).1, mul_zero, mul_zero]
  have hu_quad : ∀ n, ∀ ω ∈ Ω, ⟪u n ω, A (u n ω)⟫_ℂ = d ω := by
    intro n ω hω
    obtain ⟨m, hm⟩ := hcover ω hω
    rw [hu_eq_sum m n ω hm, sum_inner]
    simp_rw [sum_inner, map_sum, map_smul, inner_sum, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    rw [sum_finset_tri_diag (Finset.range (m + 1)) (fun k j ↦ c k j ω)
      (fun k j k' j' ↦ ⟪v n k j, A (v n k' j')⟫_ℂ)
      fun k _ j k' _ j' hne ↦ (hv_orth n k j n k' j' (by simp [hne])).2]
    simp_rw [hvA, hc_sq, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum, hβ_comb,
      ← Finset.sum_mul, ← Complex.ofReal_sum, hsum_hh_sq m ω hm hω, Complex.ofReal_one, one_mul]
  let X := lp (fun _ : ℕ ↦ ℂ) 2
  have hv_unit_orth : ∀ k j, Orthonormal ℂ (fun n ↦ v n k j) := by
    intro k j
    rw [orthonormal_iff_ite]
    intro n n'
    split_ifs with hnn
    · subst hnn; simp [hv1 n k j]
    · exact (hv_orth n k j n' k j (by simp [hnn])).1
  let T : ℕ → Fin 3 → (X →L[ℂ] H) := fun k j ↦ orthSeqCLM (hv_unit_orth k j)
  let S : ℂ → (X →L[ℂ] H) := fun ω ↦ ∑' k : ℕ, ∑ j : Fin 3, (c k j ω : ℂ) • T k j
  have hS_eq_sum : ∀ m, ∀ ω ∈ Metric.ball (ctr m) (rad m),
      S ω = ∑ k ∈ Finset.range (m + 1), ∑ j : Fin 3, (c k j ω : ℂ) • T k j := by
    intro m ω hω
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    simp [hc_vanish m k ω hk hω]
  have hS_cd : ContDiffOn ℝ (r : WithTop ℕ∞) S Ω := by
    refine contDiffOn_of_locally_contDiffOn fun ω hω ↦ ?_
    obtain ⟨m, hm⟩ := hcover ω hω
    refine ⟨Metric.ball (ctr m) (rad m), Metric.isOpen_ball, hm, ?_⟩
    have hsum_cd : ContDiffOn ℝ (r : WithTop ℕ∞)
        (fun z ↦ ∑ k ∈ Finset.range (m + 1), ∑ j : Fin 3, (c k j z : ℂ) • T k j)
        (Ω ∩ Metric.ball (ctr m) (rad m)) := by
      refine ContDiffOn.sum fun k _ ↦ ContDiffOn.sum fun j _ ↦ ?_
      have hcC : ContDiffOn ℝ (r : WithTop ℕ∞) (fun z ↦ (c k j z : ℂ))
          (Ω ∩ Metric.ball (ctr m) (rad m)) :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn ((hc_cd k j).mono Set.inter_subset_left)
      exact hcC.smul_const (T k j)
    exact hsum_cd.congr fun z hz ↦ hS_eq_sum m z hz.2
  have hS_iso : ∀ ω ∈ Ω, Isometry (S ω) := by
    intro ω hω
    obtain ⟨m, hm⟩ := hcover ω hω
    refine AddMonoidHomClass.isometry_of_norm (S ω) fun x ↦ ?_
    have hinner_sq : ⟪S ω x, S ω x⟫_ℂ = ⟪x, x⟫_ℂ := by
      rw [hS_eq_sum m ω hm]
      simp only [sum_apply, smul_apply]
      simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      rw [sum_finset_tri_diag (Finset.range (m + 1)) (fun k j ↦ c k j ω)
        (fun k j k' j' ↦ ⟪T k j x, T k' j' x⟫_ℂ) fun k _ j k' _ j' hne ↦
          inner_orthSeqCLM_op_eq_zero (1 : H →L[ℂ] H) (hv_unit_orth k j) (hv_unit_orth k' j')
            (fun n n' ↦ by simpa using (hv_orth n k j n' k' j' (by simp [hne])).1) x x]
      have hT_self : ∀ k j, ⟪T k j x, T k j x⟫_ℂ = ⟪x, x⟫_ℂ :=
        fun k j ↦ inner_orthSeqCLM_self (hv_unit_orth k j) x x
      simp_rw [hT_self, ← Finset.sum_mul, hc_sq, Complex.ofReal_mul, ← Finset.mul_sum,
        ← Complex.ofReal_sum, hβ_sum, Complex.ofReal_one, mul_one, ← Complex.ofReal_sum,
        hsum_hh_sq m ω hm hω, Complex.ofReal_one, one_mul]
    have hsq : ‖S ω x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (S ω x), ← inner_self_eq_norm_sq (𝕜 := ℂ) x, hinner_sq]
    nlinarith [norm_nonneg (S ω x), norm_nonneg x]
  have hS_comp : ∀ ω ∈ Ω, A.compression (S ω) = d ω • (1 : X →L[ℂ] X) := by
    intro ω hω
    obtain ⟨m, hm⟩ := hcover ω hω
    ext1 x
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [A.inner_compression_apply (S ω) y x, smul_apply,
      one_apply_eq_self, inner_smul_right, hS_eq_sum m ω hm]
    simp only [sum_apply, smul_apply, map_sum, map_smul]
    simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [sum_finset_tri_diag (Finset.range (m + 1)) (fun k j ↦ c k j ω)
      (fun k j k' j' ↦ ⟪T k j y, A (T k' j' x)⟫_ℂ) fun k _ j k' _ j' hne ↦
        inner_orthSeqCLM_op_eq_zero A (hv_unit_orth k j) (hv_unit_orth k' j')
          (fun n n' ↦ (hv_orth n k j n' k' j' (by simp [hne])).2) y x]
    have hdiag_T : ∀ k j, ⟪T k j y, A (T k j x)⟫_ℂ = a k j * ⟪y, x⟫_ℂ := fun k j ↦
      inner_orthSeqCLM_op_self A (hv_unit_orth k j) (a k j) (fun n n' ↦ by
        split_ifs with hnn
        · subst hnn; exact hvA n k j
        · exact (hv_orth n k j n' k j (by simp [hnn])).2) y x
    simp_rw [hdiag_T, hc_sq, Complex.ofReal_mul, ← mul_assoc, ← Finset.sum_mul,
      show ∀ k j, ((h k ω ^ 2 : ℝ) : ℂ) * (β k j (d ω) : ℂ) * a k j =
        ((h k ω ^ 2 : ℝ) : ℂ) * ((β k j (d ω) : ℂ) * a k j) from fun _ _ ↦ mul_assoc _ _ _,
      ← Finset.mul_sum, hβ_comb, ← Finset.sum_mul, ← Complex.ofReal_sum, hsum_hh_sq m ω hm hω,
      Complex.ofReal_one, one_mul]
  exact ⟨u, hu_cd, hu_norm, hu_orth, hu_quad,
    X, inferInstance, inferInstance, inferInstance,
    not_finiteDimensional_l2_nat, separableSpace_l2_nat,
    S, hS_cd, fun ω hω ↦ ⟨hS_iso ω hω, hS_comp ω hω⟩⟩

/-- Intended-domain non-vacuity witness for `smooth_scalar_compression` on `lp (fun _ : ℕ ↦ ℂ) 2`:
`ContinuousLinearMap.quadCycleL2` admits smooth orthonormal compressions realizing `d ω = ω` on an
open disk around `0`. -/
theorem smooth_scalar_compression_quadCycleL2_witness :
    ∃ δ > 0, ∃ u : ℕ → ℂ → lp (fun _ : ℕ ↦ ℂ) 2,
      (∀ n, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u n) (Metric.ball (0 : ℂ) δ)) ∧
      (∀ n, ∀ ω ∈ Metric.ball (0 : ℂ) δ, ‖u n ω‖ = 1) ∧
      (∀ m n, m ≠ n → ∀ ω ∈ Metric.ball (0 : ℂ) δ, ∀ ω' ∈ Metric.ball (0 : ℂ) δ,
        ⟪u m ω, u n ω'⟫_ℂ = 0) ∧
      (∀ n, ∀ ω ∈ Metric.ball (0 : ℂ) δ,
        ⟪u n ω, ContinuousLinearMap.quadCycleL2 (u n ω)⟫_ℂ = ω) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : ℂ)
    ContinuousLinearMap.zero_mem_interior_essentialNumericalRange_quadCycleL2
  obtain ⟨u, hcd, hnorm, horth, hquad, -⟩ := smooth_scalar_compression
    ContinuousLinearMap.quadCycleL2 Metric.isOpen_ball (⊤ : ℕ∞)
    (d := id) contDiff_id.contDiffOn fun ω hω ↦ hball hω
  exact ⟨δ, hδ, u, hcd, hnorm, horth, hquad⟩

end MainSmoothTheorem

end Papers.arxiv_2512_15467
