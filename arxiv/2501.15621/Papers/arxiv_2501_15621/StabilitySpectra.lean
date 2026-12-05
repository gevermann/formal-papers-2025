module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shikun Cui and Dmitry E. Pelinovsky, "Instability bands for periodic traveling waves in the
modified Korteweg-de Vries equation", arXiv:2501.15621 (v1), https://arxiv.org/abs/2501.15621.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2501_15621.LaxPairSquaredEigenfunctions
public import Papers.arxiv_2501_15621.PeriodicWaveforms
public import Papers.arxiv_2501_15621.SpectralCorrespondence
public import Papers.arxiv_2501_15621.TravelingWaves

import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytical Results on the Lax and Stability Spectra for Periodic Traveling Waves

This module formalizes the Kamchatnov root relations and algebraic spectral-map analysis of
Section 4 (Theorem 1, Remark 3, and Theorem 2) of Cui and Pelinovsky (`arXiv:2501.15621v1`)
for periodic traveling waves of the focusing modified Korteweg-de Vries (mKdV) equation, proved
under standard Lean axioms:

1. **Kamchatnov root relations and factorization of the characteristic polynomial `P(λ)`**
   (`kamchatnovLambda1`, `kamchatnovLambda2`, `kamchatnovLambda3`,
   `charPolyP_eq_prod_kamchatnov`, `charPolyP_eq_prod_kamchatnov_ofReal`,
   `charPolyP_eq_zero_iff_of_satisfiesVietaRelations`, `charPolyP_conj`): the six roots
   `{±λ₁, ±λ₂, ±λ₃}` of `P(λ) = 16 λ^6 - 8 c λ^4 + (c^2 + 4 d) λ^2 - b^2` are given in terms of
   the four roots `{u₁, u₂, u₃, u₄}` of `Q(u) = d` by
   `λ₁ = (u₁ + u₂) / 2`, `λ₂ = (u₁ + u₃) / 2`, `λ₃ = (u₂ + u₃) / 2`, yielding the exact
   factorization `P(λ) = 16 (λ^2 - λ₁^2) (λ^2 - λ₂^2) (λ^2 - λ₃^2)` and conjugation symmetry
   `P(\bar{λ}) = \overline{P(λ)}` for real `(c, d, b)`.
2. **Squared-eigenfunction stability spectrum map** (`imaginaryAxis_eq_range_mul_I`,
   `stabilitySpectrumOf_union`, `stabilitySpectrumOf_neg`,
   `mem_imaginaryAxis_of_sq_eq_four_mul_iff`, `exists_sq_eq_four_mul_and_re_pos`,
   `exists_re_pos_mem_stabilitySpectrumOf`): building on `imaginaryAxis` and
   `stabilitySpectrumOf` from `SpectralCorrespondence`, the image of a Lax spectrum `S ⊂ ℂ` under
   `Λ^2 = 4 P(λ)` distributes over unions, is invariant under `λ ↦ -λ`, lies on `i ℝ` at `λ` if
   and only if `Im(P(λ)) = 0` and `Re(P(λ)) ≤ 0`, and contains an unstable eigenvalue with
   `Re(Λ) > 0` whenever `Im(P(λ)) ≠ 0` or `Re(P(λ)) > 0`.
3. **Spectral stability of the four-real-root periodic waveform** (`dnLaxSpectrum`,
   `kamchatnov_real_root_ordering`, `stabilitySpectrumOf_imaginaryAxis_realRoots`,
   `stabilitySpectrumOf_centralSegment_realRoots`,
   `stabilitySpectrumOf_outerSegments_subset_imaginaryAxis`,
   `stabilitySpectrumOf_dnLaxSpectrum_eq_imaginaryAxis`): when `u₄ ≤ u₃ ≤ u₂ ≤ u₁` are real roots
   of `Q(u) = d`, `0 ≤ |λ₃| ≤ λ₂ ≤ λ₁` and the Lax spectrum
   `i ℝ ∪ [-λ₁, -λ₂] ∪ [-|λ₃|, |λ₃|] ∪ [λ₂, λ₁]` maps onto `i ℝ`.
4. **Spectral instability of the two-real-root / complex-pair periodic waveform**
   (`complexKamchatnovLambda2`, `complexKamchatnovLambda3`, `charPolyP_eq_complexRoots`,
   `cnLaxSpectrum`, `stabilitySpectrumOf_imaginaryAxis_union_realSegment_complexRoots`,
   `re_charPolyP_of_satisfiesComplexVietaRelations`,
   `im_charPolyP_of_satisfiesComplexVietaRelations`,
   `exists_unstable_of_case1_realCrossingOutside`,
   `exists_unstable_of_offAxis_noncritical`,
   `stabilitySpectrumOf_cnLaxSpectrum_instability`): when `u₂ < u₁` are real and
   `u₃ = \bar{u}_4 = γ + i η` (`η > 0`), `i ℝ ∪ [-|λ₁|, |λ₁|]` covers `i ℝ` while the complex
   bands `S_plus ∪ S_minus` (`S_minus = -S_plus`) map to symmetric bands about `Λ = 0` not
   contained in `i ℝ` across all four band-topology cases.

## Main declarations

* `Papers.arxiv_2501_15621.kamchatnovLambda1`,
  `Papers.arxiv_2501_15621.kamchatnovLambda2`,
  `Papers.arxiv_2501_15621.kamchatnovLambda3`: Kamchatnov characteristic root formulas
  `λ₁ = (u₁ + u₂) / 2`, `λ₂ = (u₁ + u₃) / 2`, `λ₃ = (u₂ + u₃) / 2`.
* `Papers.arxiv_2501_15621.charPolyP_eq_prod_kamchatnov`,
  `Papers.arxiv_2501_15621.charPolyP_eq_prod_kamchatnov_ofReal`,
  `Papers.arxiv_2501_15621.charPolyP_eq_zero_iff_of_satisfiesVietaRelations`,
  `Papers.arxiv_2501_15621.charPolyP_conj`: factorization
  `P(λ) = 16 (λ^2 - λ₁^2) (λ^2 - λ₂^2) (λ^2 - λ₃^2)`, root characterization, and conjugation
  symmetry of `P(λ)`.
* `Papers.arxiv_2501_15621.dnLaxSpectrum`,
  `Papers.arxiv_2501_15621.stabilitySpectrumOf_dnLaxSpectrum_eq_imaginaryAxis`: Lax spectrum
  `i ℝ ∪ [-λ₁, -λ₂] ∪ [-|λ₃|, |λ₃|] ∪ [λ₂, λ₁]` and spectral stability (`stabilitySpectrum = i ℝ`)
  for the four-real-root periodic traveling wave.
* `Papers.arxiv_2501_15621.complexKamchatnovLambda2`,
  `Papers.arxiv_2501_15621.complexKamchatnovLambda3`,
  `Papers.arxiv_2501_15621.charPolyP_eq_complexRoots`,
  `Papers.arxiv_2501_15621.cnLaxSpectrum`,
  `Papers.arxiv_2501_15621.stabilitySpectrumOf_cnLaxSpectrum_instability`: complex Kamchatnov
  roots, Lax spectrum `i ℝ ∪ [-|λ₁|, |λ₁|] ∪ S_plus ∪ S_minus`, and spectral instability for the
  complex-conjugate-root periodic traveling wave.

## Source correspondence

* `\label{rel-lambda-u}`: `kamchatnovLambda1`, `kamchatnovLambda2`, `kamchatnovLambda3`,
  `charPolyP_eq_prod_kamchatnov`, `charPolyP_eq_prod_kamchatnov_ofReal`,
  `charPolyP_eq_zero_iff_of_satisfiesVietaRelations`, `charPolyP_conj`.
* `\label{theorem-stab}`, `\label{Lax-dn}`: `dnLaxSpectrum`, `kamchatnov_real_root_ordering`,
  `stabilitySpectrumOf_imaginaryAxis_realRoots`,
  `stabilitySpectrumOf_centralSegment_realRoots`,
  `stabilitySpectrumOf_outerSegments_subset_imaginaryAxis`,
  `stabilitySpectrumOf_dnLaxSpectrum_eq_imaginaryAxis`.
* `\label{theorem-instab}`, `\label{Lax-cn}`: `complexKamchatnovLambda2`,
  `complexKamchatnovLambda3`, `complexKamchatnovLambda3_eq_neg_conj`,
  `charPolyP_eq_complexRoots`, `cnLaxSpectrum`,
  `stabilitySpectrumOf_imaginaryAxis_union_realSegment_complexRoots`,
  `re_charPolyP_of_satisfiesComplexVietaRelations`,
  `im_charPolyP_of_satisfiesComplexVietaRelations`,
  `exists_unstable_of_case1_realCrossingOutside`,
  `exists_unstable_of_offAxis_noncritical`,
  `stabilitySpectrumOf_cnLaxSpectrum_instability`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_15621

/-! ### 1. Kamchatnov Root Relations and Factorization of `P(λ)` -/

/-- First Kamchatnov characteristic root `λ₁ = (u₁ + u₂) / 2` associated with roots `u₁, u₂` of
the quartic potential `Q(u) = d`. -/
def kamchatnovLambda1 {R : Type*} [DivisionRing R] (u₁ u₂ : R) : R :=
  (u₁ + u₂) / 2

lemma kamchatnovLambda1_def {R : Type*} [DivisionRing R] (u₁ u₂ : R) :
    kamchatnovLambda1 u₁ u₂ = (u₁ + u₂) / 2 := by rfl

@[simp, grind =]
lemma kamchatnovLambda1_apply {R : Type*} [DivisionRing R] (u₁ u₂ : R) :
    kamchatnovLambda1 u₁ u₂ = (u₁ + u₂) / 2 := by rfl

/-- Second Kamchatnov characteristic root `λ₂ = (u₁ + u₃) / 2` associated with roots `u₁, u₃` of
the quartic potential `Q(u) = d`. -/
def kamchatnovLambda2 {R : Type*} [DivisionRing R] (u₁ u₃ : R) : R :=
  (u₁ + u₃) / 2

lemma kamchatnovLambda2_def {R : Type*} [DivisionRing R] (u₁ u₃ : R) :
    kamchatnovLambda2 u₁ u₃ = (u₁ + u₃) / 2 := by rfl

@[simp, grind =]
lemma kamchatnovLambda2_apply {R : Type*} [DivisionRing R] (u₁ u₃ : R) :
    kamchatnovLambda2 u₁ u₃ = (u₁ + u₃) / 2 := by rfl

/-- Third Kamchatnov characteristic root `λ₃ = (u₂ + u₃) / 2` associated with roots `u₂, u₃` of
the quartic potential `Q(u) = d`. -/
def kamchatnovLambda3 {R : Type*} [DivisionRing R] (u₂ u₃ : R) : R :=
  (u₂ + u₃) / 2

lemma kamchatnovLambda3_def {R : Type*} [DivisionRing R] (u₂ u₃ : R) :
    kamchatnovLambda3 u₂ u₃ = (u₂ + u₃) / 2 := by rfl

@[simp, grind =]
lemma kamchatnovLambda3_apply {R : Type*} [DivisionRing R] (u₂ u₃ : R) :
    kamchatnovLambda3 u₂ u₃ = (u₂ + u₃) / 2 := by rfl

/-- If `(u₁, u₂, u₃, u₄)` satisfy the Vieta relations for `(c, b, d)` in `ℂ`, then the degree-6
characteristic polynomial `P(λ) = 16 λ^6 - 8 c λ^4 + (c^2 + 4 d) λ^2 - b^2` factors as
`16 (λ^2 - λ₁^2) (λ^2 - λ₂^2) (λ^2 - λ₃^2)` where `λ₁ = (u₁ + u₂) / 2`,
`λ₂ = (u₁ + u₃) / 2`, and `λ₃ = (u₂ + u₃) / 2`. -/
theorem charPolyP_eq_prod_kamchatnov {u₁ u₂ u₃ u₄ c b d : ℂ}
    (h : SatisfiesVietaRelations u₁ u₂ u₃ u₄ c b d) (lam : ℂ) :
    charPolyP c d b lam =
      16 * (lam ^ 2 - kamchatnovLambda1 u₁ u₂ ^ 2) *
        (lam ^ 2 - kamchatnovLambda2 u₁ u₃ ^ 2) *
        (lam ^ 2 - kamchatnovLambda3 u₂ u₃ ^ 2) := by
  rw [satisfiesVietaRelations_iff] at h
  rcases h with ⟨h1, h2, h3, h4⟩
  have hu4 : u₄ = -(u₁ + u₂ + u₃) := by linear_combination h1
  have hc : c = -(u₁ * u₂ + u₁ * u₃ + u₁ * u₄ + u₂ * u₃ + u₂ * u₄ + u₃ * u₄) := by
    linear_combination h2
  have hb : b = (u₁ * u₂ * u₃ + u₁ * u₂ * u₄ + u₁ * u₃ * u₄ + u₂ * u₃ * u₄) / 2 := by
    linear_combination -h3 / 2
  have hd : d = -(u₁ * u₂ * u₃ * u₄) := by linear_combination h4
  rw [charPolyP_apply, kamchatnovLambda1_apply, kamchatnovLambda2_apply, kamchatnovLambda3_apply,
    hc, hb, hd, hu4]
  ring

/-- Real-parameter specialization of the Kamchatnov factorization of `P(λ)`: if real roots
`(u₁, u₂, u₃, u₄)` satisfy `SatisfiesVietaRelations u₁ u₂ u₃ u₄ c b d`, then
`P(λ) = 16 (λ^2 - λ₁^2) (λ^2 - λ₂^2) (λ^2 - λ₃^2)` for all `λ ∈ ℂ`. -/
theorem charPolyP_eq_prod_kamchatnov_ofReal {u₁ u₂ u₃ u₄ c b d : ℝ}
    (h : SatisfiesVietaRelations u₁ u₂ u₃ u₄ c b d) (lam : ℂ) :
    charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam =
      16 * (lam ^ 2 - ((kamchatnovLambda1 u₁ u₂ : ℝ) : ℂ) ^ 2) *
        (lam ^ 2 - ((kamchatnovLambda2 u₁ u₃ : ℝ) : ℂ) ^ 2) *
        (lam ^ 2 - ((kamchatnovLambda3 u₂ u₃ : ℝ) : ℂ) ^ 2) := by
  have hc :
      SatisfiesVietaRelations (u₁ : ℂ) (u₂ : ℂ) (u₃ : ℂ) (u₄ : ℂ) (c : ℂ) (b : ℂ) (d : ℂ) := by
    rw [satisfiesVietaRelations_iff] at h ⊢
    rcases h with ⟨h1, h2, h3, h4⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩
  rw [charPolyP_eq_prod_kamchatnov hc lam]
  simp [kamchatnovLambda1_apply, kamchatnovLambda2_apply, kamchatnovLambda3_apply]

/-- If `(u₁, u₂, u₃, u₄)` satisfy the Vieta relations for `(c, b, d)` in `ℂ`, then the roots of
`P(λ) = 0` are precisely `{±λ₁, ±λ₂, ±λ₃}`. -/
theorem charPolyP_eq_zero_iff_of_satisfiesVietaRelations {u₁ u₂ u₃ u₄ c b d : ℂ}
    (h : SatisfiesVietaRelations u₁ u₂ u₃ u₄ c b d) (lam : ℂ) :
    charPolyP c d b lam = 0 ↔
      lam = kamchatnovLambda1 u₁ u₂ ∨ lam = -kamchatnovLambda1 u₁ u₂ ∨
        lam = kamchatnovLambda2 u₁ u₃ ∨ lam = -kamchatnovLambda2 u₁ u₃ ∨
        lam = kamchatnovLambda3 u₂ u₃ ∨ lam = -kamchatnovLambda3 u₂ u₃ := by
  rw [charPolyP_eq_prod_kamchatnov h lam]
  have h16 : (16 : ℂ) ≠ 0 := by norm_num
  simp only [mul_eq_zero, h16, false_or, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
  tauto

/-- For real traveling-wave parameters `(c, d, b)`, the characteristic polynomial satisfies the
conjugation symmetry `P(\bar{λ}) = \overline{P(λ)}`. -/
theorem charPolyP_conj (c d b : ℝ) (lam : ℂ) :
    charPolyP (c : ℂ) (d : ℂ) (b : ℂ) (starRingEnd ℂ lam) =
      starRingEnd ℂ (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam) := by
  simp only [charPolyP_apply, map_sub, map_add, map_mul, map_pow, map_ofNat, Complex.conj_ofReal]

/-! ### 2. Squared-Eigenfunction Stability Spectrum Map -/

/-- The imaginary axis `{z ∈ ℂ | Re(z) = 0}` coincides with the range of `y ↦ y i` (`y ∈ ℝ`). -/
theorem imaginaryAxis_eq_range_mul_I :
    imaginaryAxis = Set.range (fun y : ℝ ↦ (y : ℂ) * Complex.I) := by
  ext z
  simp only [mem_imaginaryAxis_iff, Set.mem_range]
  constructor
  · intro hz
    refine ⟨z.im, ?_⟩
    apply Complex.ext <;> simp [hz]
  · rintro ⟨y, rfl⟩
    simp

/-- The stability spectrum map distributes over binary unions of Lax spectrum sets. -/
@[simp]
theorem stabilitySpectrumOf_union (c d b : ℝ) (S₁ S₂ : Set ℂ) :
    stabilitySpectrumOf c d b (S₁ ∪ S₂) =
      stabilitySpectrumOf c d b S₁ ∪ stabilitySpectrumOf c d b S₂ := by
  ext Λ
  simp only [mem_stabilitySpectrumOf_iff, Set.mem_union]
  aesop

/-- Because `P(-λ) = P(λ)`, reflecting a Lax spectrum set `S` about `λ = 0` leaves the induced
stability spectrum unchanged. -/
theorem stabilitySpectrumOf_neg (c d b : ℝ) (S : Set ℂ) :
    stabilitySpectrumOf c d b ((fun lam : ℂ ↦ -lam) '' S) =
      stabilitySpectrumOf c d b S := by
  ext Λ
  simp only [mem_stabilitySpectrumOf_iff, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨lam, hlam, rfl⟩, hΛ⟩
    rw [charPolyP_neg] at hΛ
    exact ⟨lam, hlam, hΛ⟩
  · rintro ⟨lam, hlam, hΛ⟩
    refine ⟨-lam, ⟨lam, hlam, rfl⟩, ?_⟩
    rw [charPolyP_neg]
    exact hΛ

/-- If `Λ^2 = 4 z` in `ℂ`, then `Λ` lies on the imaginary axis `i ℝ` if and only if `Im(z) = 0`
and `Re(z) ≤ 0`. -/
theorem mem_imaginaryAxis_of_sq_eq_four_mul_iff {Λ z : ℂ} (h : Λ ^ 2 = 4 * z) :
    Λ ∈ imaginaryAxis ↔ z.im = 0 ∧ z.re ≤ 0 := by
  have hre : Λ.re ^ 2 - Λ.im ^ 2 = 4 * z.re := by
    have h1 := congr_arg Complex.re h
    simp only [sq, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at h1
    linarith
  have him : 2 * Λ.re * Λ.im = 4 * z.im := by
    have h2 := congr_arg Complex.im h
    simp only [sq, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat] at h2
    linarith
  rw [mem_imaginaryAxis_iff]
  constructor
  · intro h0
    rw [h0] at hre him
    refine ⟨by linarith, ?_⟩
    have : 0 ≤ Λ.im ^ 2 := sq_nonneg Λ.im
    linarith
  · rintro ⟨hzim, hzre⟩
    have hmul : Λ.re * Λ.im = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact h0
    · rw [h0] at hre
      have h1 : Λ.re ^ 2 ≤ 0 := by linarith
      have h2 : 0 ≤ Λ.re ^ 2 := sq_nonneg Λ.re
      exact sq_eq_zero_iff.mp (le_antisymm h1 h2)

/-- For any `z ∈ ℂ` with `Im(z) ≠ 0` or `Re(z) > 0`, there exists `Λ ∈ ℂ` such that `Λ^2 = 4 z`
and `Re(Λ) > 0` (in particular, `Λ ∉ imaginaryAxis`). -/
theorem exists_sq_eq_four_mul_and_re_pos {z : ℂ} (hz : z.im ≠ 0 ∨ 0 < z.re) :
    ∃ Λ : ℂ, Λ ^ 2 = 4 * z ∧ 0 < Λ.re := by
  let r : ℝ := Real.sqrt (z.re ^ 2 + z.im ^ 2)
  have hr_sq : r ^ 2 = z.re ^ 2 + z.im ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hre_le : |z.re| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hplus_nonneg : 0 ≤ 2 * (r + z.re) := by
    have := neg_le_of_abs_le hre_le
    linarith
  have hminus_nonneg : 0 ≤ 2 * (r - z.re) := by
    have := le_of_abs_le hre_le
    linarith
  let u : ℝ := Real.sqrt (2 * (r + z.re))
  let v : ℝ :=
    if 0 ≤ z.im then Real.sqrt (2 * (r - z.re)) else -Real.sqrt (2 * (r - z.re))
  have hu_sq : u ^ 2 = 2 * (r + z.re) := Real.sq_sqrt hplus_nonneg
  have hv_sq : v ^ 2 = 2 * (r - z.re) := by
    dsimp [v]
    split_ifs
    · exact Real.sq_sqrt hminus_nonneg
    · rw [neg_sq]
      exact Real.sq_sqrt hminus_nonneg
  have huv : u * v = 2 * z.im := by
    have prod_eq : Real.sqrt (2 * (r + z.re)) * Real.sqrt (2 * (r - z.re)) = 2 * |z.im| := by
      rw [← Real.sqrt_mul hplus_nonneg]
      have h_alg : 2 * (r + z.re) * (2 * (r - z.re)) = (2 * z.im) ^ 2 := by
        calc
          2 * (r + z.re) * (2 * (r - z.re)) = 4 * (r ^ 2 - z.re ^ 2) := by ring
          _ = 4 * (z.re ^ 2 + z.im ^ 2 - z.re ^ 2) := by rw [hr_sq]
          _ = (2 * z.im) ^ 2 := by ring
      rw [h_alg, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp [u, v]
    split_ifs with him
    · rw [prod_eq, abs_of_nonneg him]
    · push Not at him
      rw [mul_neg, prod_eq, abs_of_neg him]
      ring
  have hΛ_re : ((u : ℂ) + (v : ℂ) * Complex.I).re = u := by simp
  have hΛ_im : ((u : ℂ) + (v : ℂ) * Complex.I).im = v := by simp
  refine ⟨(u : ℂ) + (v : ℂ) * Complex.I, ?_, ?_⟩
  · apply Complex.ext
    · rw [sq, Complex.mul_re, hΛ_re, hΛ_im]
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
      linarith [hu_sq, hv_sq, sq u, sq v]
    · rw [sq, Complex.mul_im, hΛ_re, hΛ_im]
      simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
      linarith [huv]
  · rw [hΛ_re]
    dsimp [u]
    apply Real.sqrt_pos.mpr
    rcases hz with him | hre
    · have him_sq : 0 < z.im ^ 2 := sq_pos_of_ne_zero him
      have h_lt : (-z.re) ^ 2 < r ^ 2 := by linarith [hr_sq]
      have h_abs : |-z.re| < |r| := sq_lt_sq.mp h_lt
      have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
      rw [abs_of_nonneg hr_nonneg] at h_abs
      have := le_abs_self (-z.re)
      linarith
    · have := neg_le_of_abs_le hre_le
      linarith

/-- If `λ ∈ S` satisfies `Im(P(λ)) ≠ 0` or `Re(P(λ)) > 0`, then `stabilitySpectrumOf c d b S`
contains an unstable eigenvalue `Λ` with `Re(Λ) > 0` (and thus `Λ ∉ imaginaryAxis`). -/
theorem exists_re_pos_mem_stabilitySpectrumOf {c d b : ℝ} {S : Set ℂ} {lam : ℂ}
    (hlam : lam ∈ S)
    (hP : (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam).im ≠ 0 ∨
      0 < (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam).re) :
    ∃ Λ ∈ stabilitySpectrumOf c d b S, 0 < Λ.re ∧ Λ ∉ imaginaryAxis := by
  obtain ⟨Λ, hΛsq, hΛre⟩ := exists_sq_eq_four_mul_and_re_pos hP
  refine ⟨Λ, (mem_stabilitySpectrumOf_iff c d b S Λ).mpr ⟨lam, hlam, hΛsq⟩, hΛre, ?_⟩
  rw [mem_imaginaryAxis_iff]
  exact hΛre.ne'

/-! ### 3. Theorem 1: Spectral Stability of the Four-Real-Root Periodic Waveform -/

/-- If four real roots satisfy `u₄ ≤ u₃ ≤ u₂ ≤ u₁` and `u₁ + u₂ + u₃ + u₄ = 0`, then the
Kamchatnov roots satisfy `λ₃ ≤ λ₂ ≤ λ₁` and `0 ≤ |λ₃| ≤ λ₂ ≤ λ₁`. -/
theorem kamchatnov_real_root_ordering {u₁ u₂ u₃ u₄ : ℝ}
    (h43 : u₄ ≤ u₃) (h32 : u₃ ≤ u₂) (h21 : u₂ ≤ u₁)
    (hsum : u₁ + u₂ + u₃ + u₄ = 0) :
    kamchatnovLambda3 u₂ u₃ ≤ kamchatnovLambda2 u₁ u₃ ∧
      kamchatnovLambda2 u₁ u₃ ≤ kamchatnovLambda1 u₁ u₂ ∧
      |kamchatnovLambda3 u₂ u₃| ≤ kamchatnovLambda2 u₁ u₃ := by
  simp only [kamchatnovLambda1_apply, kamchatnovLambda2_apply, kamchatnovLambda3_apply]
  refine ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- The Lax spectrum
`i ℝ ∪ [-λ₁, -λ₂] ∪ [-|λ₃|, |λ₃|] ∪ [λ₂, λ₁]` for the four-real-root periodic traveling wave
generalizing the dnoidal wave. -/
def dnLaxSpectrum (lam₁ lam₂ lam₃ : ℝ) : Set ℂ :=
  imaginaryAxis ∪
    ((fun x : ℝ ↦ (x : ℂ)) ''
      (Set.Icc (-lam₁) (-lam₂) ∪ Set.Icc (-|lam₃|) |lam₃| ∪ Set.Icc lam₂ lam₁))

lemma dnLaxSpectrum_def (lam₁ lam₂ lam₃ : ℝ) :
    dnLaxSpectrum lam₁ lam₂ lam₃ =
      imaginaryAxis ∪
        ((fun x : ℝ ↦ (x : ℂ)) ''
          (Set.Icc (-lam₁) (-lam₂) ∪ Set.Icc (-|lam₃|) |lam₃| ∪ Set.Icc lam₂ lam₁)) := by rfl

@[simp, grind =]
lemma mem_dnLaxSpectrum_iff (lam₁ lam₂ lam₃ : ℝ) (lam : ℂ) :
    lam ∈ dnLaxSpectrum lam₁ lam₂ lam₃ ↔
      lam ∈ imaginaryAxis ∨
        lam ∈ (fun x : ℝ ↦ (x : ℂ)) ''
          (Set.Icc (-lam₁) (-lam₂) ∪ Set.Icc (-|lam₃|) |lam₃| ∪ Set.Icc lam₂ lam₁) := by rfl

/-- Evaluation of `P(i y)` (`y ∈ ℝ`) along the imaginary axis when `(u₁, u₂, u₃, u₄)` are real
roots satisfying the Vieta relations:
`P(i y) = -16 (y^2 + λ₁^2) (y^2 + λ₂^2) (y^2 + λ₃^2)`. -/
theorem charPolyP_mul_I_of_satisfiesVietaRelations {u₁ u₂ u₃ u₄ c b d : ℝ}
    (h : SatisfiesVietaRelations u₁ u₂ u₃ u₄ c b d) (y : ℝ) :
    charPolyP (c : ℂ) (d : ℂ) (b : ℂ) ((y : ℂ) * Complex.I) =
      ((-16 * (y ^ 2 + kamchatnovLambda1 u₁ u₂ ^ 2) *
        (y ^ 2 + kamchatnovLambda2 u₁ u₃ ^ 2) *
        (y ^ 2 + kamchatnovLambda3 u₂ u₃ ^ 2) : ℝ) : ℂ) := by
  rw [charPolyP_eq_prod_kamchatnov_ofReal h ((y : ℂ) * Complex.I)]
  have hy : ((y : ℂ) * Complex.I) ^ 2 = ((-y ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  rw [hy]
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_ofNat]
  ring

/-- Evaluation of `P(x)` (`x ∈ ℝ`) along the real axis when `(u₁, u₂, u₃, u₄)` are real roots
satisfying the Vieta relations:
`P(x) = 16 (x^2 - λ₁^2) (x^2 - λ₂^2) (x^2 - λ₃^2)`. -/
theorem charPolyP_ofReal_of_satisfiesVietaRelations {u₁ u₂ u₃ u₄ c b d : ℝ}
    (h : SatisfiesVietaRelations u₁ u₂ u₃ u₄ c b d) (x : ℝ) :
    charPolyP (c : ℂ) (d : ℂ) (b : ℂ) (x : ℂ) =
      ((16 * (x ^ 2 - kamchatnovLambda1 u₁ u₂ ^ 2) *
        (x ^ 2 - kamchatnovLambda2 u₁ u₃ ^ 2) *
        (x ^ 2 - kamchatnovLambda3 u₂ u₃ ^ 2) : ℝ) : ℂ) := by
  rw [charPolyP_eq_prod_kamchatnov_ofReal h (x : ℂ)]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_ofNat]

private lemma sq_imaginary_eq_neg_real_iff (Λ : ℂ) (R : ℝ) (hR : 0 ≤ R) :
    Λ ^ 2 = ((-R ^ 2 : ℝ) : ℂ) ↔ Λ.re = 0 ∧ |Λ.im| = R := by
  constructor
  · intro h
    have hre : Λ.re ^ 2 - Λ.im ^ 2 = -R ^ 2 := by
      have h1 := congr_arg Complex.re h
      simp only [sq, Complex.mul_re, Complex.ofReal_re] at h1
      linarith
    have him : 2 * Λ.re * Λ.im = 0 := by
      have h2 := congr_arg Complex.im h
      simp only [sq, Complex.mul_im, Complex.ofReal_im] at h2
      linarith
    have h0 : Λ.re = 0 := by
      rcases mul_eq_zero.mp (by linarith : Λ.re * Λ.im = 0) with h0 | h0
      · exact h0
      · rw [h0] at hre
        have : Λ.re ^ 2 ≤ 0 := by linarith [sq_nonneg R]
        exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
    rw [h0] at hre
    have him_sq : Λ.im ^ 2 = R ^ 2 := by linarith
    exact ⟨h0, by rw [← Real.sqrt_sq_eq_abs, him_sq, Real.sqrt_sq hR]⟩
  · rintro ⟨hre, him⟩
    have hΛ : Λ = (Λ.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    have him_sq : Λ.im ^ 2 = R ^ 2 := by
      rw [← sq_abs, him]
    rw [hΛ, mul_pow, Complex.I_sq]
    have hcast : ((Λ.im : ℂ) ^ 2 * -1 : ℂ) = ((-Λ.im ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, him_sq]

private lemma kamchatnov_real_root_sq_ordering {u₁ u₂ u₃ u₄ c b d : ℝ}
    (h43 : u₄ ≤ u₃) (h32 : u₃ ≤ u₂) (h21 : u₂ ≤ u₁)
    (h : SatisfiesVietaRelations u₁ u₂ u₃ u₄ c b d) :
    0 ≤ kamchatnovLambda2 u₁ u₃ ∧
      0 ≤ kamchatnovLambda1 u₁ u₂ ∧
      kamchatnovLambda3 u₂ u₃ ^ 2 ≤ kamchatnovLambda2 u₁ u₃ ^ 2 ∧
      kamchatnovLambda2 u₁ u₃ ^ 2 ≤ kamchatnovLambda1 u₁ u₂ ^ 2 := by
  have hord := kamchatnov_real_root_ordering h43 h32 h21 ((satisfiesVietaRelations_iff ..).mp h).1
  have hlam2 : 0 ≤ kamchatnovLambda2 u₁ u₃ :=
    (abs_nonneg (kamchatnovLambda3 u₂ u₃)).trans hord.2.2
  have hlam1 : 0 ≤ kamchatnovLambda1 u₁ u₂ := hlam2.trans hord.2.1
  have h32_sq : kamchatnovLambda3 u₂ u₃ ^ 2 ≤ kamchatnovLambda2 u₁ u₃ ^ 2 := by
    rw [← sq_abs (kamchatnovLambda3 u₂ u₃)]
    exact pow_le_pow_left₀ (abs_nonneg _) hord.2.2 2
  have h21_sq : kamchatnovLambda2 u₁ u₃ ^ 2 ≤ kamchatnovLambda1 u₁ u₂ ^ 2 :=
    pow_le_pow_left₀ hlam2 hord.2.1 2
  exact ⟨hlam2, hlam1, h32_sq, h21_sq⟩

/-- Image of the imaginary axis `i ℝ` under the stability spectrum map for four real roots
`u₄ ≤ u₃ ≤ u₂ ≤ u₁`:
`stabilitySpectrumOf c d b imaginaryAxis = (-∞, -8 λ₁ λ₂ |λ₃|] i ∪ [8 λ₁ λ₂ |λ₃|, ∞) i`. -/
theorem stabilitySpectrumOf_imaginaryAxis_realRoots {u₁ u₂ u₃ u₄ c b d : ℝ}
    (h43 : u₄ ≤ u₃) (h32 : u₃ ≤ u₂) (h21 : u₂ ≤ u₁)
    (h : SatisfiesVietaRelations u₁ u₂ u₃ u₄ c b d) :
    stabilitySpectrumOf c d b imaginaryAxis =
      {Λ : ℂ |
        Λ.re = 0 ∧
          8 * kamchatnovLambda1 u₁ u₂ * kamchatnovLambda2 u₁ u₃ *
            |kamchatnovLambda3 u₂ u₃| ≤ |Λ.im|} := by
  obtain ⟨hlam2_nonneg, hlam1_nonneg, -, -⟩ :=
    kamchatnov_real_root_sq_ordering h43 h32 h21 h
  let lam₁ := kamchatnovLambda1 u₁ u₂
  let lam₂ := kamchatnovLambda2 u₁ u₃
  let lam₃ := kamchatnovLambda3 u₂ u₃
  let M₀ : ℝ := 8 * lam₁ * lam₂ * |lam₃|
  have hM₀_nonneg : 0 ≤ M₀ := by positivity
  let g : ℝ → ℝ := fun t ↦ 64 * (t + lam₁ ^ 2) * (t + lam₂ ^ 2) * (t + lam₃ ^ 2)
  have hg0 : g 0 = M₀ ^ 2 := by
    calc
      g 0 = 64 * lam₁ ^ 2 * lam₂ ^ 2 * |lam₃| ^ 2 := by
        dsimp [g]
        rw [sq_abs]
        ring
      _ = M₀ ^ 2 := by
        dsimp [M₀]
        ring
  ext Λ
  simp only [mem_stabilitySpectrumOf_iff, imaginaryAxis_eq_range_mul_I, Set.mem_range,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, hΛ⟩
    rw [charPolyP_mul_I_of_satisfiesVietaRelations h y] at hΛ
    have h_eq : Λ ^ 2 = ((-g (y ^ 2) : ℝ) : ℂ) := by
      rw [hΛ]
      dsimp [g, lam₁, lam₂, lam₃]
      simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
      congr 1
      ring
    have hgy_ge : M₀ ^ 2 ≤ g (y ^ 2) := by
      rw [← hg0]
      dsimp [g]
      have ht : 0 ≤ y ^ 2 := sq_nonneg y
      have h1 : lam₁ ^ 2 ≤ y ^ 2 + lam₁ ^ 2 := le_add_of_nonneg_left ht
      have h2 : lam₂ ^ 2 ≤ y ^ 2 + lam₂ ^ 2 := le_add_of_nonneg_left ht
      have h3 : lam₃ ^ 2 ≤ y ^ 2 + lam₃ ^ 2 := le_add_of_nonneg_left ht
      have h12 : lam₁ ^ 2 * lam₂ ^ 2 ≤ (y ^ 2 + lam₁ ^ 2) * (y ^ 2 + lam₂ ^ 2) :=
        mul_le_mul h1 h2 (sq_nonneg lam₂) (by positivity)
      have h123 :
          lam₁ ^ 2 * lam₂ ^ 2 * lam₃ ^ 2 ≤
            (y ^ 2 + lam₁ ^ 2) * (y ^ 2 + lam₂ ^ 2) * (y ^ 2 + lam₃ ^ 2) :=
        mul_le_mul h12 h3 (sq_nonneg lam₃) (by positivity)
      have h64 :
          64 * ((y ^ 2 + lam₁ ^ 2) * (y ^ 2 + lam₂ ^ 2) * (y ^ 2 + lam₃ ^ 2)) =
            64 * (y ^ 2 + lam₁ ^ 2) * (y ^ 2 + lam₂ ^ 2) * (y ^ 2 + lam₃ ^ 2) := by ring
      have h64_0 :
          64 * (lam₁ ^ 2 * lam₂ ^ 2 * lam₃ ^ 2) =
            64 * (0 + lam₁ ^ 2) * (0 + lam₂ ^ 2) * (0 + lam₃ ^ 2) := by ring
      linarith
    have hgy_nonneg : 0 ≤ g (y ^ 2) := (sq_nonneg M₀).trans hgy_ge
    rw [← Real.sq_sqrt hgy_nonneg] at h_eq
    obtain ⟨hre, him⟩ := (sq_imaginary_eq_neg_real_iff Λ _ (Real.sqrt_nonneg _)).mp h_eq
    refine ⟨hre, ?_⟩
    change M₀ ≤ |Λ.im|
    rw [him, ← Real.sqrt_sq hM₀_nonneg]
    exact Real.sqrt_le_sqrt hgy_ge
  · rintro ⟨hre, him⟩
    let T : ℝ := 1 + |Λ.im| ^ 2
    have hT_nonneg : 0 ≤ T := by positivity
    have hg_cont : ContinuousOn g (Set.Icc 0 T) := by
      dsimp [g]
      fun_prop
    have h_target : |Λ.im| ^ 2 ∈ Set.Icc (g 0) (g T) := by
      rw [hg0]
      refine ⟨pow_le_pow_left₀ hM₀_nonneg him 2, ?_⟩
      dsimp [g, T]
      have h1 : 1 ≤ 1 + |Λ.im| ^ 2 + lam₁ ^ 2 := by linarith [sq_nonneg |Λ.im|, sq_nonneg lam₁]
      have h2 : 1 ≤ 1 + |Λ.im| ^ 2 + lam₂ ^ 2 := by linarith [sq_nonneg |Λ.im|, sq_nonneg lam₂]
      have h3 : |Λ.im| ^ 2 ≤ 1 + |Λ.im| ^ 2 + lam₃ ^ 2 := by linarith [sq_nonneg lam₃]
      have h12 : (1 : ℝ) * 1 ≤ (1 + |Λ.im| ^ 2 + lam₁ ^ 2) * (1 + |Λ.im| ^ 2 + lam₂ ^ 2) :=
        mul_le_mul h1 h2 zero_le_one (by linarith)
      have h123 :
          (1 : ℝ) * 1 * |Λ.im| ^ 2 ≤
            (1 + |Λ.im| ^ 2 + lam₁ ^ 2) * (1 + |Λ.im| ^ 2 + lam₂ ^ 2) *
              (1 + |Λ.im| ^ 2 + lam₃ ^ 2) :=
        mul_le_mul h12 h3 (sq_nonneg _) (by linarith)
      have h64 :
          64 * ((1 + |Λ.im| ^ 2 + lam₁ ^ 2) * (1 + |Λ.im| ^ 2 + lam₂ ^ 2) *
              (1 + |Λ.im| ^ 2 + lam₃ ^ 2)) =
            64 * (1 + |Λ.im| ^ 2 + lam₁ ^ 2) * (1 + |Λ.im| ^ 2 + lam₂ ^ 2) *
              (1 + |Λ.im| ^ 2 + lam₃ ^ 2) := by ring
      linarith [sq_nonneg |Λ.im|]
    obtain ⟨t, ht_mem, hgt⟩ := intermediate_value_Icc hT_nonneg hg_cont h_target
    let y : ℝ := Real.sqrt t
    have hy_sq : y ^ 2 = t := Real.sq_sqrt ht_mem.1
    refine ⟨(y : ℂ) * Complex.I, ⟨y, rfl⟩, ?_⟩
    rw [charPolyP_mul_I_of_satisfiesVietaRelations h y]
    have h_rhs :
        4 * ((-16 * (y ^ 2 + lam₁ ^ 2) * (y ^ 2 + lam₂ ^ 2) * (y ^ 2 + lam₃ ^ 2) : ℝ) : ℂ) =
          ((-|Λ.im| ^ 2 : ℝ) : ℂ) := by
      have hreal :
          -64 * (y ^ 2 + lam₁ ^ 2) * (y ^ 2 + lam₂ ^ 2) * (y ^ 2 + lam₃ ^ 2) = -|Λ.im| ^ 2 := by
        calc
          -64 * (y ^ 2 + lam₁ ^ 2) * (y ^ 2 + lam₂ ^ 2) * (y ^ 2 + lam₃ ^ 2) = -g t := by
            dsimp [g]
            rw [hy_sq]
            ring
          _ = -|Λ.im| ^ 2 := by rw [hgt]
      simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
      congr 1
      linarith
    change Λ ^ 2 =
      4 * ((-16 * (y ^ 2 + lam₁ ^ 2) * (y ^ 2 + lam₂ ^ 2) * (y ^ 2 + lam₃ ^ 2) : ℝ) : ℂ)
    rw [h_rhs]
    exact (sq_imaginary_eq_neg_real_iff Λ |Λ.im| (abs_nonneg _)).mpr ⟨hre, rfl⟩

/-- Image of the central real segment `[-|λ₃|, |λ₃|]` under the stability spectrum map for four
real roots `u₄ ≤ u₃ ≤ u₂ ≤ u₁`:
`stabilitySpectrumOf c d b ([-|λ₃|, |λ₃|]) = [-8 λ₁ λ₂ |λ₃|, 8 λ₁ λ₂ |λ₃|] i`. -/
theorem stabilitySpectrumOf_centralSegment_realRoots {u₁ u₂ u₃ u₄ c b d : ℝ}
    (h43 : u₄ ≤ u₃) (h32 : u₃ ≤ u₂) (h21 : u₂ ≤ u₁)
    (h : SatisfiesVietaRelations u₁ u₂ u₃ u₄ c b d) :
    stabilitySpectrumOf c d b ((fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-|kamchatnovLambda3 u₂ u₃|)
      |kamchatnovLambda3 u₂ u₃|) =
      {Λ : ℂ |
        Λ.re = 0 ∧
          |Λ.im| ≤
            8 * kamchatnovLambda1 u₁ u₂ * kamchatnovLambda2 u₁ u₃ *
              |kamchatnovLambda3 u₂ u₃|} := by
  obtain ⟨hlam2_nonneg, hlam1_nonneg, h32_sq, h21_sq⟩ :=
    kamchatnov_real_root_sq_ordering h43 h32 h21 h
  let lam₁ := kamchatnovLambda1 u₁ u₂
  let lam₂ := kamchatnovLambda2 u₁ u₃
  let lam₃ := kamchatnovLambda3 u₂ u₃
  let M₀ : ℝ := 8 * lam₁ * lam₂ * |lam₃|
  have hM₀_nonneg : 0 ≤ M₀ := by positivity
  let f : ℝ → ℝ := fun t ↦ 64 * (lam₁ ^ 2 - t) * (lam₂ ^ 2 - t) * (lam₃ ^ 2 - t)
  have hf0 : f 0 = M₀ ^ 2 := by
    calc
      f 0 = 64 * lam₁ ^ 2 * lam₂ ^ 2 * |lam₃| ^ 2 := by
        dsimp [f]
        rw [sq_abs]
        ring
      _ = M₀ ^ 2 := by
        dsimp [M₀]
        ring
  have hf_end : f (lam₃ ^ 2) = 0 := by
    dsimp [f]
    ring
  ext Λ
  simp only [mem_stabilitySpectrumOf_iff, Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hΛ⟩
    rw [charPolyP_ofReal_of_satisfiesVietaRelations h x] at hΛ
    have hx_abs : |x| ≤ |lam₃| := abs_le.mpr hx
    have hx_sq : x ^ 2 ≤ lam₃ ^ 2 := by
      rw [← sq_abs x, ← sq_abs lam₃]
      exact pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
    have hfx_nonneg : 0 ≤ f (x ^ 2) := by
      dsimp [f]
      have h1 : 0 ≤ lam₁ ^ 2 - x ^ 2 := by linarith
      have h2 : 0 ≤ lam₂ ^ 2 - x ^ 2 := by linarith
      have h3 : 0 ≤ lam₃ ^ 2 - x ^ 2 := by linarith
      positivity
    have hfx_le : f (x ^ 2) ≤ M₀ ^ 2 := by
      rw [← hf0]
      dsimp [f]
      have ht : 0 ≤ x ^ 2 := sq_nonneg x
      have h1 : lam₁ ^ 2 - x ^ 2 ≤ lam₁ ^ 2 := by linarith
      have h2 : lam₂ ^ 2 - x ^ 2 ≤ lam₂ ^ 2 := by linarith
      have h3 : lam₃ ^ 2 - x ^ 2 ≤ lam₃ ^ 2 := by linarith
      have h12 : (lam₁ ^ 2 - x ^ 2) * (lam₂ ^ 2 - x ^ 2) ≤ lam₁ ^ 2 * lam₂ ^ 2 :=
        mul_le_mul h1 h2 (by linarith) (sq_nonneg lam₁)
      have h123 :
          (lam₁ ^ 2 - x ^ 2) * (lam₂ ^ 2 - x ^ 2) * (lam₃ ^ 2 - x ^ 2) ≤
            lam₁ ^ 2 * lam₂ ^ 2 * lam₃ ^ 2 :=
        mul_le_mul h12 h3 (by linarith) (by positivity)
      have h64 :
          64 * ((lam₁ ^ 2 - x ^ 2) * (lam₂ ^ 2 - x ^ 2) * (lam₃ ^ 2 - x ^ 2)) =
            64 * (lam₁ ^ 2 - x ^ 2) * (lam₂ ^ 2 - x ^ 2) * (lam₃ ^ 2 - x ^ 2) := by ring
      have h64_0 :
          64 * (lam₁ ^ 2 * lam₂ ^ 2 * lam₃ ^ 2) =
            64 * (lam₁ ^ 2 - 0) * (lam₂ ^ 2 - 0) * (lam₃ ^ 2 - 0) := by ring
      linarith
    have h_eq : Λ ^ 2 = ((-f (x ^ 2) : ℝ) : ℂ) := by
      rw [hΛ]
      dsimp [f, lam₁, lam₂, lam₃]
      simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
      congr 1
      ring
    rw [← Real.sq_sqrt hfx_nonneg] at h_eq
    obtain ⟨hre, him⟩ := (sq_imaginary_eq_neg_real_iff Λ _ (Real.sqrt_nonneg _)).mp h_eq
    refine ⟨hre, ?_⟩
    change |Λ.im| ≤ M₀
    rw [him, ← Real.sqrt_sq hM₀_nonneg]
    exact Real.sqrt_le_sqrt hfx_le
  · rintro ⟨hre, him⟩
    have hf_cont : ContinuousOn f (Set.Icc 0 (lam₃ ^ 2)) := by
      dsimp [f]
      fun_prop
    have h_target : |Λ.im| ^ 2 ∈ Set.Icc (f (lam₃ ^ 2)) (f 0) := by
      rw [hf_end, hf0]
      exact ⟨sq_nonneg _, pow_le_pow_left₀ (abs_nonneg _) him 2⟩
    obtain ⟨t, ht_mem, hft⟩ :=
      intermediate_value_Icc' (sq_nonneg lam₃) hf_cont h_target
    let x : ℝ := Real.sqrt t
    have hx_sq : x ^ 2 = t := Real.sq_sqrt ht_mem.1
    have hx_mem : -|lam₃| ≤ x ∧ x ≤ |lam₃| := by
      have hx_nonneg : 0 ≤ x := Real.sqrt_nonneg t
      have hx_le : x ≤ |lam₃| := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt ht_mem.2
      exact ⟨(neg_nonpos.mpr (abs_nonneg lam₃)).trans hx_nonneg, hx_le⟩
    refine ⟨(x : ℂ), ⟨x, hx_mem, rfl⟩, ?_⟩
    rw [charPolyP_ofReal_of_satisfiesVietaRelations h x]
    have h_rhs :
        4 * ((16 * (x ^ 2 - lam₁ ^ 2) * (x ^ 2 - lam₂ ^ 2) * (x ^ 2 - lam₃ ^ 2) : ℝ) : ℂ) =
          ((-|Λ.im| ^ 2 : ℝ) : ℂ) := by
      have hreal :
          64 * (x ^ 2 - lam₁ ^ 2) * (x ^ 2 - lam₂ ^ 2) * (x ^ 2 - lam₃ ^ 2) = -|Λ.im| ^ 2 := by
        calc
          64 * (x ^ 2 - lam₁ ^ 2) * (x ^ 2 - lam₂ ^ 2) * (x ^ 2 - lam₃ ^ 2) = -f t := by
            dsimp [f]
            rw [hx_sq]
            ring
          _ = -|Λ.im| ^ 2 := by rw [hft]
      simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
      congr 1
      linarith
    change Λ ^ 2 =
      4 * ((16 * (x ^ 2 - lam₁ ^ 2) * (x ^ 2 - lam₂ ^ 2) * (x ^ 2 - lam₃ ^ 2) : ℝ) : ℂ)
    rw [h_rhs]
    exact (sq_imaginary_eq_neg_real_iff Λ |Λ.im| (abs_nonneg _)).mpr ⟨hre, rfl⟩

/-- The outer real segments `[-λ₁, -λ₂] ∪ [λ₂, λ₁]` of the Lax spectrum map into `i ℝ` under the
stability spectrum map (covering a subset of `i ℝ` for a second time). -/
theorem stabilitySpectrumOf_outerSegments_subset_imaginaryAxis {u₁ u₂ u₃ u₄ c b d : ℝ}
    (h43 : u₄ ≤ u₃) (h32 : u₃ ≤ u₂) (h21 : u₂ ≤ u₁)
    (h : SatisfiesVietaRelations u₁ u₂ u₃ u₄ c b d) :
    stabilitySpectrumOf c d b
      ((fun x : ℝ ↦ (x : ℂ)) ''
        (Set.Icc (-kamchatnovLambda1 u₁ u₂) (-kamchatnovLambda2 u₁ u₃) ∪
          Set.Icc (kamchatnovLambda2 u₁ u₃) (kamchatnovLambda1 u₁ u₂))) ⊆
      imaginaryAxis := by
  obtain ⟨hlam2_nonneg, -, h32_sq, -⟩ :=
    kamchatnov_real_root_sq_ordering h43 h32 h21 h
  intro Λ hΛ_mem
  rcases (mem_stabilitySpectrumOf_iff ..).mp hΛ_mem with ⟨_, ⟨x, hx, rfl⟩, hΛ⟩
  rw [mem_imaginaryAxis_of_sq_eq_four_mul_iff hΛ,
    charPolyP_ofReal_of_satisfiesVietaRelations h x, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  have hx_sq : kamchatnovLambda2 u₁ u₃ ^ 2 ≤ x ^ 2 ∧ x ^ 2 ≤ kamchatnovLambda1 u₁ u₂ ^ 2 := by
    rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · have h1 : kamchatnovLambda2 u₁ u₃ ≤ -x := by linarith
      have h2 : -x ≤ kamchatnovLambda1 u₁ u₂ := by linarith
      have h1s := pow_le_pow_left₀ hlam2_nonneg h1 2
      have h2s := pow_le_pow_left₀ (hlam2_nonneg.trans h1) h2 2
      simpa using And.intro h1s h2s
    · exact ⟨pow_le_pow_left₀ hlam2_nonneg hx1 2,
        pow_le_pow_left₀ (hlam2_nonneg.trans hx1) hx2 2⟩
  have h1 : x ^ 2 - kamchatnovLambda1 u₁ u₂ ^ 2 ≤ 0 := by linarith
  have h2 : 0 ≤ x ^ 2 - kamchatnovLambda2 u₁ u₃ ^ 2 := by linarith
  have h3 : 0 ≤ x ^ 2 - kamchatnovLambda3 u₂ u₃ ^ 2 := by linarith
  have h23 :
      0 ≤ (x ^ 2 - kamchatnovLambda2 u₁ u₃ ^ 2) * (x ^ 2 - kamchatnovLambda3 u₂ u₃ ^ 2) :=
    mul_nonneg h2 h3
  have h123 :
      (x ^ 2 - kamchatnovLambda1 u₁ u₂ ^ 2) *
        ((x ^ 2 - kamchatnovLambda2 u₁ u₃ ^ 2) * (x ^ 2 - kamchatnovLambda3 u₂ u₃ ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg h1 h23
  linarith

/-- For the four-real-root periodic traveling wave with roots `u₄ ≤ u₃ ≤ u₂ ≤ u₁` satisfying the
Vieta relations for `(c, b, d)`, if the Lax spectrum is
`i ℝ ∪ [-λ₁, -λ₂] ∪ [-|λ₃|, |λ₃|] ∪ [λ₂, λ₁]`, then the stability spectrum is `i ℝ`. -/
theorem stabilitySpectrumOf_dnLaxSpectrum_eq_imaginaryAxis {u₁ u₂ u₃ u₄ c b d : ℝ}
    (h43 : u₄ ≤ u₃) (h32 : u₃ ≤ u₂) (h21 : u₂ ≤ u₁)
    (h : SatisfiesVietaRelations u₁ u₂ u₃ u₄ c b d) :
    stabilitySpectrumOf c d b
      (dnLaxSpectrum (kamchatnovLambda1 u₁ u₂) (kamchatnovLambda2 u₁ u₃)
        (kamchatnovLambda3 u₂ u₃)) =
      imaginaryAxis := by
  let lam₁ := kamchatnovLambda1 u₁ u₂
  let lam₂ := kamchatnovLambda2 u₁ u₃
  let lam₃ := kamchatnovLambda3 u₂ u₃
  have hsplit :
      dnLaxSpectrum lam₁ lam₂ lam₃ =
        (imaginaryAxis ∪ ((fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-|lam₃|) |lam₃|)) ∪
          ((fun x : ℝ ↦ (x : ℂ)) '' (Set.Icc (-lam₁) (-lam₂) ∪ Set.Icc lam₂ lam₁)) := by
    rw [dnLaxSpectrum_def, Set.image_union, Set.image_union, Set.image_union]
    ext z
    simp only [Set.mem_union]
    tauto
  rw [hsplit, stabilitySpectrumOf_union, stabilitySpectrumOf_union,
    stabilitySpectrumOf_imaginaryAxis_realRoots h43 h32 h21 h,
    stabilitySpectrumOf_centralSegment_realRoots h43 h32 h21 h]
  have hcov :
      {Λ : ℂ | Λ.re = 0 ∧ 8 * lam₁ * lam₂ * |lam₃| ≤ |Λ.im|} ∪
        {Λ : ℂ | Λ.re = 0 ∧ |Λ.im| ≤ 8 * lam₁ * lam₂ * |lam₃|} = imaginaryAxis := by
    ext Λ
    simp only [Set.mem_union, Set.mem_ofPred_eq, mem_imaginaryAxis_iff]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hre ↦ ?_⟩
    rcases le_total (8 * lam₁ * lam₂ * |lam₃|) |Λ.im| with hle | hle
    · exact Or.inl ⟨hre, hle⟩
    · exact Or.inr ⟨hre, hle⟩
  rw [hcov, Set.union_eq_self_of_subset_right
    (stabilitySpectrumOf_outerSegments_subset_imaginaryAxis h43 h32 h21 h)]

/-! ### 4. Theorem 2: Spectral Instability of the Complex-Conjugate-Root Periodic Waveform -/

/-- Second Kamchatnov root `λ₂ = (u₁ + γ) / 2 + i (η / 2)` for two real roots `u₁, u₂` and complex
roots `u₃ = \bar{u}_4 = γ + i η`. -/
def complexKamchatnovLambda2 (u₁ γ η : ℝ) : ℂ :=
  (((u₁ + γ) / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I

lemma complexKamchatnovLambda2_def (u₁ γ η : ℝ) :
    complexKamchatnovLambda2 u₁ γ η =
      (((u₁ + γ) / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I := by rfl

@[simp, grind =]
lemma complexKamchatnovLambda2_apply (u₁ γ η : ℝ) :
    complexKamchatnovLambda2 u₁ γ η =
      (((u₁ + γ) / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I := by rfl

/-- Real part of `complexKamchatnovLambda2 u₁ γ η`. -/
lemma complexKamchatnovLambda2_re (u₁ γ η : ℝ) :
    (complexKamchatnovLambda2 u₁ γ η).re = (u₁ + γ) / 2 := by
  simp [complexKamchatnovLambda2_apply]

/-- Imaginary part of `complexKamchatnovLambda2 u₁ γ η`. -/
lemma complexKamchatnovLambda2_im (u₁ γ η : ℝ) :
    (complexKamchatnovLambda2 u₁ γ η).im = η / 2 := by
  simp [complexKamchatnovLambda2_apply]

/-- Third Kamchatnov root `λ₃ = (u₂ + γ) / 2 + i (η / 2)` for two real roots `u₁, u₂` and complex
roots `u₃ = \bar{u}_4 = γ + i η`. -/
def complexKamchatnovLambda3 (u₂ γ η : ℝ) : ℂ :=
  (((u₂ + γ) / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I

lemma complexKamchatnovLambda3_def (u₂ γ η : ℝ) :
    complexKamchatnovLambda3 u₂ γ η =
      (((u₂ + γ) / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I := by rfl

@[simp, grind =]
lemma complexKamchatnovLambda3_apply (u₂ γ η : ℝ) :
    complexKamchatnovLambda3 u₂ γ η =
      (((u₂ + γ) / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I := by rfl

/-- Real part of `complexKamchatnovLambda3 u₂ γ η`. -/
lemma complexKamchatnovLambda3_re (u₂ γ η : ℝ) :
    (complexKamchatnovLambda3 u₂ γ η).re = (u₂ + γ) / 2 := by
  simp [complexKamchatnovLambda3_apply]

/-- Imaginary part of `complexKamchatnovLambda3 u₂ γ η`. -/
lemma complexKamchatnovLambda3_im (u₂ γ η : ℝ) :
    (complexKamchatnovLambda3 u₂ γ η).im = η / 2 := by
  simp [complexKamchatnovLambda3_apply]

/-- When `u₁ + u₂ + 2 γ = 0`, the complex Kamchatnov roots satisfy `λ₃ = -\bar{λ}_2`, so
`{±λ₂, ±λ₃}` forms a complex-conjugate quadruplet. -/
theorem complexKamchatnovLambda3_eq_neg_conj {u₁ u₂ γ η : ℝ}
    (hsum : u₁ + u₂ + 2 * γ = 0) :
    complexKamchatnovLambda3 u₂ γ η = -starRingEnd ℂ (complexKamchatnovLambda2 u₁ γ η) := by
  apply Complex.ext
  · simp only [complexKamchatnovLambda3_re, Complex.neg_re, Complex.conj_re,
      complexKamchatnovLambda2_re]
    linarith
  · simp only [complexKamchatnovLambda3_im, Complex.neg_im, Complex.conj_im,
      complexKamchatnovLambda2_im, neg_neg]

/-- When `u₂ < u₁`, `0 < η`, and `u₁ + u₂ + 2 γ = 0`, the root `λ₂` lies strictly in the first
quadrant (`Re(λ₂) > 0`, `Im(λ₂) > 0`), and `Im(λ₂^2) > 0`. -/
theorem complexKamchatnovLambda2_pos {u₁ u₂ γ η : ℝ}
    (hu : u₂ < u₁) (hη : 0 < η) (hsum : u₁ + u₂ + 2 * γ = 0) :
    0 < (complexKamchatnovLambda2 u₁ γ η).re ∧
      0 < (complexKamchatnovLambda2 u₁ γ η).im ∧
      0 < ((complexKamchatnovLambda2 u₁ γ η) ^ 2).im := by
  have hre : 0 < (complexKamchatnovLambda2 u₁ γ η).re := by
    rw [complexKamchatnovLambda2_re]
    linarith
  have him : 0 < (complexKamchatnovLambda2 u₁ γ η).im := by
    rw [complexKamchatnovLambda2_im]
    linarith
  refine ⟨hre, him, ?_⟩
  have hsq : ((complexKamchatnovLambda2 u₁ γ η) ^ 2).im =
      2 * (complexKamchatnovLambda2 u₁ γ η).re * (complexKamchatnovLambda2 u₁ γ η).im := by
    simp [sq, Complex.mul_im]
    ring
  rw [hsq]
  positivity

/-- Representation of the characteristic polynomial `P(λ)` for the two-real-root / complex-pair
periodic waveform:
`P(λ) = 16 (λ^2 - λ₁^2) ((λ^2 - Re(λ₂^2))^2 + (Im(λ₂^2))^2)`. -/
theorem charPolyP_eq_complexRoots {u₁ u₂ γ η c b d : ℝ}
    (h : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d) (lam : ℂ) :
    charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam =
      16 * (lam ^ 2 - ((kamchatnovLambda1 u₁ u₂ : ℝ) : ℂ) ^ 2) *
        ((lam ^ 2 - (((complexKamchatnovLambda2 u₁ γ η) ^ 2).re : ℂ)) ^ 2 +
          ((((complexKamchatnovLambda2 u₁ γ η) ^ 2).im : ℂ)) ^ 2) := by
  have hvieta := (satisfiesVietaRelations_complex_iff u₁ u₂ γ η c b d).mpr h
  rw [charPolyP_eq_prod_kamchatnov hvieta lam]
  have h1 : kamchatnovLambda1 (u₁ : ℂ) (u₂ : ℂ) = ((kamchatnovLambda1 u₁ u₂ : ℝ) : ℂ) := by
    simp [kamchatnovLambda1_apply]
  have h2 :
      kamchatnovLambda2 (u₁ : ℂ) ((γ : ℂ) + (η : ℂ) * Complex.I) =
        complexKamchatnovLambda2 u₁ γ η := by
    simp [kamchatnovLambda2_apply, complexKamchatnovLambda2_apply]
    ring
  have h3 :
      kamchatnovLambda3 (u₂ : ℂ) ((γ : ℂ) + (η : ℂ) * Complex.I) =
        complexKamchatnovLambda3 u₂ γ η := by
    simp [kamchatnovLambda3_apply, complexKamchatnovLambda3_apply]
    ring
  have hsum : u₁ + u₂ + 2 * γ = 0 := ((satisfiesComplexVietaRelations_iff ..).mp h).1
  rw [h1, h2, h3, complexKamchatnovLambda3_eq_neg_conj hsum, neg_sq, ← map_pow]
  let w : ℂ := (complexKamchatnovLambda2 u₁ γ η) ^ 2
  have hw_add : w + starRingEnd ℂ w = 2 * (w.re : ℂ) := by
    apply Complex.ext <;> simp
    ring
  have hw_mul : w * starRingEnd ℂ w = (w.re : ℂ) ^ 2 + (w.im : ℂ) ^ 2 := by
    apply Complex.ext <;> simp [sq]
    ring
  calc
    16 * (lam ^ 2 - ((kamchatnovLambda1 u₁ u₂ : ℝ) : ℂ) ^ 2) * (lam ^ 2 - w) *
        (lam ^ 2 - starRingEnd ℂ w) =
      16 * (lam ^ 2 - ((kamchatnovLambda1 u₁ u₂ : ℝ) : ℂ) ^ 2) *
        ((lam ^ 2) ^ 2 - (w + starRingEnd ℂ w) * lam ^ 2 + w * starRingEnd ℂ w) := by ring
    _ = 16 * (lam ^ 2 - ((kamchatnovLambda1 u₁ u₂ : ℝ) : ℂ) ^ 2) *
        ((lam ^ 2 - (w.re : ℂ)) ^ 2 + (w.im : ℂ) ^ 2) := by
      rw [hw_add, hw_mul]
      ring

/-- The Lax spectrum `i ℝ ∪ [-|λ₁|, |λ₁|] ∪ S_plus ∪ S_minus` for the two-real-root / complex-pair
periodic traveling wave generalizing the cnoidal wave. -/
def cnLaxSpectrum (lam₁ : ℝ) (S_plus S_minus : Set ℂ) : Set ℂ :=
  imaginaryAxis ∪ ((fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-|lam₁|) |lam₁|) ∪ S_plus ∪ S_minus

lemma cnLaxSpectrum_def (lam₁ : ℝ) (S_plus S_minus : Set ℂ) :
    cnLaxSpectrum lam₁ S_plus S_minus =
      imaginaryAxis ∪ ((fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-|lam₁|) |lam₁|) ∪
        S_plus ∪ S_minus := by rfl

@[simp, grind =]
lemma mem_cnLaxSpectrum_iff (lam₁ : ℝ) (S_plus S_minus : Set ℂ) (lam : ℂ) :
    lam ∈ cnLaxSpectrum lam₁ S_plus S_minus ↔
      ((lam ∈ imaginaryAxis ∨ lam ∈ (fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-|lam₁|) |lam₁|) ∨
        lam ∈ S_plus) ∨ lam ∈ S_minus := by rfl

/-- Evaluation of `P(i y)` (`y ∈ ℝ`) along `i ℝ` for the complex-root periodic waveform:
`P(i y) = -16 (y^2 + λ₁^2) ((y^2 + Re(λ₂^2))^2 + (Im(λ₂^2))^2)`. -/
theorem charPolyP_mul_I_of_satisfiesComplexVietaRelations {u₁ u₂ γ η c b d : ℝ}
    (h : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d) (y : ℝ) :
    charPolyP (c : ℂ) (d : ℂ) (b : ℂ) ((y : ℂ) * Complex.I) =
      ((-16 * (y ^ 2 + kamchatnovLambda1 u₁ u₂ ^ 2) *
        ((y ^ 2 + ((complexKamchatnovLambda2 u₁ γ η) ^ 2).re) ^ 2 +
          ((complexKamchatnovLambda2 u₁ γ η) ^ 2).im ^ 2) : ℝ) : ℂ) := by
  rw [charPolyP_eq_complexRoots h ((y : ℂ) * Complex.I)]
  have hy : ((y : ℂ) * Complex.I) ^ 2 = ((-y ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  rw [hy]
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_ofNat]
  ring

/-- Evaluation of `P(x)` (`x ∈ ℝ`) along `ℝ` for the complex-root periodic waveform:
`P(x) = 16 (x^2 - λ₁^2) ((x^2 - Re(λ₂^2))^2 + (Im(λ₂^2))^2)`. -/
theorem charPolyP_ofReal_of_satisfiesComplexVietaRelations {u₁ u₂ γ η c b d : ℝ}
    (h : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d) (x : ℝ) :
    charPolyP (c : ℂ) (d : ℂ) (b : ℂ) (x : ℂ) =
      ((16 * (x ^ 2 - kamchatnovLambda1 u₁ u₂ ^ 2) *
        ((x ^ 2 - ((complexKamchatnovLambda2 u₁ γ η) ^ 2).re) ^ 2 +
          ((complexKamchatnovLambda2 u₁ γ η) ^ 2).im ^ 2) : ℝ) : ℂ) := by
  rw [charPolyP_eq_complexRoots h (x : ℂ)]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_ofNat]

private lemma re_sq_add_im_sq_sq_eq_norm_pow_four (z : ℂ) :
    (z ^ 2).re ^ 2 + (z ^ 2).im ^ 2 = (‖z‖ ^ 2) ^ 2 := by
  have h1 : (z ^ 2).re ^ 2 + (z ^ 2).im ^ 2 = ‖z ^ 2‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [h1, norm_pow]

/-- For the complex-root periodic waveform, `i ℝ` maps into `i ℝ` under the stability spectrum map
and covers `(-∞, -8 |λ₁| ‖λ₂‖^2] i ∪ [8 |λ₁| ‖λ₂‖^2, ∞) i`. -/
theorem stabilitySpectrumOf_imaginaryAxis_complexRoots {u₁ u₂ γ η c b d : ℝ}
    (h : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d) :
    {Λ : ℂ |
      Λ.re = 0 ∧
        8 * |kamchatnovLambda1 u₁ u₂| * ‖complexKamchatnovLambda2 u₁ γ η‖ ^ 2 ≤ |Λ.im|} ⊆
      stabilitySpectrumOf c d b imaginaryAxis ∧
      stabilitySpectrumOf c d b imaginaryAxis ⊆ imaginaryAxis := by
  let lam₁ := kamchatnovLambda1 u₁ u₂
  let lam₂ := complexKamchatnovLambda2 u₁ γ η
  let u₀ := (lam₂ ^ 2).re
  let v₀ := (lam₂ ^ 2).im
  let M₀ : ℝ := 8 * |lam₁| * ‖lam₂‖ ^ 2
  have hM₀_nonneg : 0 ≤ M₀ := by positivity
  let g : ℝ → ℝ := fun t ↦ 64 * (t + lam₁ ^ 2) * ((t + u₀) ^ 2 + v₀ ^ 2)
  have hg0 : g 0 = M₀ ^ 2 := by
    calc
      g 0 = 64 * |lam₁| ^ 2 * ((lam₂ ^ 2).re ^ 2 + (lam₂ ^ 2).im ^ 2) := by
        dsimp [g, u₀, v₀]
        rw [sq_abs]
        ring
      _ = M₀ ^ 2 := by
        rw [re_sq_add_im_sq_sq_eq_norm_pow_four lam₂]
        dsimp [M₀]
        ring
  refine ⟨?_, ?_⟩
  · rintro Λ ⟨hre, him⟩
    simp only [mem_stabilitySpectrumOf_iff, imaginaryAxis_eq_range_mul_I, Set.mem_range]
    let T : ℝ := 1 + |u₀| + |Λ.im| ^ 2
    have hT_nonneg : 0 ≤ T := by positivity
    have hg_cont : ContinuousOn g (Set.Icc 0 T) := by
      dsimp [g]
      fun_prop
    have h_target : |Λ.im| ^ 2 ∈ Set.Icc (g 0) (g T) := by
      rw [hg0]
      refine ⟨pow_le_pow_left₀ hM₀_nonneg him 2, ?_⟩
      dsimp [g, T]
      have h1 : |Λ.im| ^ 2 ≤ 1 + |u₀| + |Λ.im| ^ 2 + lam₁ ^ 2 := by
        linarith [abs_nonneg u₀, sq_nonneg lam₁]
      have h2 : 1 ≤ 1 + |u₀| + |Λ.im| ^ 2 + u₀ := by
        have := neg_le_of_abs_le (le_refl |u₀|)
        linarith [sq_nonneg |Λ.im|]
      have h2_sq : 1 ^ 2 ≤ (1 + |u₀| + |Λ.im| ^ 2 + u₀) ^ 2 :=
        pow_le_pow_left₀ zero_le_one h2 2
      have h3 : 1 ≤ (1 + |u₀| + |Λ.im| ^ 2 + u₀) ^ 2 + v₀ ^ 2 := by
        linarith [sq_nonneg v₀]
      have h13 :
          |Λ.im| ^ 2 * 1 ≤
            (1 + |u₀| + |Λ.im| ^ 2 + lam₁ ^ 2) * ((1 + |u₀| + |Λ.im| ^ 2 + u₀) ^ 2 + v₀ ^ 2) :=
        mul_le_mul h1 h3 zero_le_one (by linarith [sq_nonneg |Λ.im|])
      have h64 :
          64 * ((1 + |u₀| + |Λ.im| ^ 2 + lam₁ ^ 2) *
              ((1 + |u₀| + |Λ.im| ^ 2 + u₀) ^ 2 + v₀ ^ 2)) =
            64 * (1 + |u₀| + |Λ.im| ^ 2 + lam₁ ^ 2) *
              ((1 + |u₀| + |Λ.im| ^ 2 + u₀) ^ 2 + v₀ ^ 2) := by ring
      linarith [sq_nonneg |Λ.im|]
    obtain ⟨t, ht_mem, hgt⟩ := intermediate_value_Icc hT_nonneg hg_cont h_target
    let y : ℝ := Real.sqrt t
    have hy_sq : y ^ 2 = t := Real.sq_sqrt ht_mem.1
    refine ⟨(y : ℂ) * Complex.I, ⟨y, rfl⟩, ?_⟩
    rw [charPolyP_mul_I_of_satisfiesComplexVietaRelations h y]
    have h_rhs :
        4 * ((-16 * (y ^ 2 + lam₁ ^ 2) * ((y ^ 2 + u₀) ^ 2 + v₀ ^ 2) : ℝ) : ℂ) =
          ((-|Λ.im| ^ 2 : ℝ) : ℂ) := by
      have hreal : -64 * (y ^ 2 + lam₁ ^ 2) * ((y ^ 2 + u₀) ^ 2 + v₀ ^ 2) = -|Λ.im| ^ 2 := by
        calc
          -64 * (y ^ 2 + lam₁ ^ 2) * ((y ^ 2 + u₀) ^ 2 + v₀ ^ 2) = -g t := by
            dsimp [g]
            rw [hy_sq]
            ring
          _ = -|Λ.im| ^ 2 := by rw [hgt]
      simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
      congr 1
      linarith
    change Λ ^ 2 = 4 * ((-16 * (y ^ 2 + lam₁ ^ 2) * ((y ^ 2 + u₀) ^ 2 + v₀ ^ 2) : ℝ) : ℂ)
    rw [h_rhs]
    exact (sq_imaginary_eq_neg_real_iff Λ |Λ.im| (abs_nonneg _)).mpr ⟨hre, rfl⟩
  · intro Λ hΛ_mem
    rcases (mem_stabilitySpectrumOf_iff ..).mp hΛ_mem with ⟨lam, hlam, hΛ⟩
    rw [imaginaryAxis_eq_range_mul_I] at hlam
    rcases hlam with ⟨y, rfl⟩
    rw [mem_imaginaryAxis_of_sq_eq_four_mul_iff hΛ,
      charPolyP_mul_I_of_satisfiesComplexVietaRelations h y, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, ?_⟩
    have hpos : 0 ≤ 16 * (y ^ 2 + lam₁ ^ 2) * ((y ^ 2 + u₀) ^ 2 + v₀ ^ 2) := by positivity
    linarith

/-- For the complex-root periodic waveform, the real segment `[-|λ₁|, |λ₁|]` maps into `i ℝ` under
the stability spectrum map and covers `[-8 |λ₁| ‖λ₂‖^2, 8 |λ₁| ‖λ₂‖^2] i`. -/
theorem stabilitySpectrumOf_realSegment_complexRoots {u₁ u₂ γ η c b d : ℝ}
    (h : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d) :
    {Λ : ℂ |
      Λ.re = 0 ∧
        |Λ.im| ≤ 8 * |kamchatnovLambda1 u₁ u₂| * ‖complexKamchatnovLambda2 u₁ γ η‖ ^ 2} ⊆
      stabilitySpectrumOf c d b
        ((fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-|kamchatnovLambda1 u₁ u₂|)
          |kamchatnovLambda1 u₁ u₂|) ∧
      stabilitySpectrumOf c d b
        ((fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-|kamchatnovLambda1 u₁ u₂|)
          |kamchatnovLambda1 u₁ u₂|) ⊆ imaginaryAxis := by
  let lam₁ := kamchatnovLambda1 u₁ u₂
  let lam₂ := complexKamchatnovLambda2 u₁ γ η
  let u₀ := (lam₂ ^ 2).re
  let v₀ := (lam₂ ^ 2).im
  let M₀ : ℝ := 8 * |lam₁| * ‖lam₂‖ ^ 2
  let f : ℝ → ℝ := fun t ↦ 64 * (lam₁ ^ 2 - t) * ((t - u₀) ^ 2 + v₀ ^ 2)
  have hf0 : f 0 = M₀ ^ 2 := by
    calc
      f 0 = 64 * |lam₁| ^ 2 * ((lam₂ ^ 2).re ^ 2 + (lam₂ ^ 2).im ^ 2) := by
        dsimp [f, u₀, v₀]
        rw [sq_abs]
        ring
      _ = M₀ ^ 2 := by
        rw [re_sq_add_im_sq_sq_eq_norm_pow_four lam₂]
        dsimp [M₀]
        ring
  have hf_end : f (lam₁ ^ 2) = 0 := by
    dsimp [f]
    ring
  refine ⟨?_, ?_⟩
  · rintro Λ ⟨hre, him⟩
    simp only [mem_stabilitySpectrumOf_iff, Set.mem_image, Set.mem_Icc]
    have hf_cont : ContinuousOn f (Set.Icc 0 (lam₁ ^ 2)) := by
      dsimp [f]
      fun_prop
    have h_target : |Λ.im| ^ 2 ∈ Set.Icc (f (lam₁ ^ 2)) (f 0) := by
      rw [hf_end, hf0]
      exact ⟨sq_nonneg _, pow_le_pow_left₀ (abs_nonneg _) him 2⟩
    obtain ⟨t, ht_mem, hft⟩ :=
      intermediate_value_Icc' (sq_nonneg lam₁) hf_cont h_target
    let x : ℝ := Real.sqrt t
    have hx_sq : x ^ 2 = t := Real.sq_sqrt ht_mem.1
    have hx_mem : -|lam₁| ≤ x ∧ x ≤ |lam₁| := by
      have hx_nonneg : 0 ≤ x := Real.sqrt_nonneg t
      have hx_le : x ≤ |lam₁| := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt ht_mem.2
      exact ⟨(neg_nonpos.mpr (abs_nonneg lam₁)).trans hx_nonneg, hx_le⟩
    refine ⟨(x : ℂ), ⟨x, hx_mem, rfl⟩, ?_⟩
    rw [charPolyP_ofReal_of_satisfiesComplexVietaRelations h x]
    have h_rhs :
        4 * ((16 * (x ^ 2 - lam₁ ^ 2) * ((x ^ 2 - u₀) ^ 2 + v₀ ^ 2) : ℝ) : ℂ) =
          ((-|Λ.im| ^ 2 : ℝ) : ℂ) := by
      have hreal : 64 * (x ^ 2 - lam₁ ^ 2) * ((x ^ 2 - u₀) ^ 2 + v₀ ^ 2) = -|Λ.im| ^ 2 := by
        calc
          64 * (x ^ 2 - lam₁ ^ 2) * ((x ^ 2 - u₀) ^ 2 + v₀ ^ 2) = -f t := by
            dsimp [f]
            rw [hx_sq]
            ring
          _ = -|Λ.im| ^ 2 := by rw [hft]
      simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
      congr 1
      linarith
    change Λ ^ 2 = 4 * ((16 * (x ^ 2 - lam₁ ^ 2) * ((x ^ 2 - u₀) ^ 2 + v₀ ^ 2) : ℝ) : ℂ)
    rw [h_rhs]
    exact (sq_imaginary_eq_neg_real_iff Λ |Λ.im| (abs_nonneg _)).mpr ⟨hre, rfl⟩
  · intro Λ hΛ_mem
    rcases (mem_stabilitySpectrumOf_iff ..).mp hΛ_mem with ⟨_, ⟨x, hx, rfl⟩, hΛ⟩
    rw [mem_imaginaryAxis_of_sq_eq_four_mul_iff hΛ,
      charPolyP_ofReal_of_satisfiesComplexVietaRelations h x, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, ?_⟩
    have hx_abs : |x| ≤ |lam₁| := abs_le.mpr hx
    have hx_sq : x ^ 2 ≤ lam₁ ^ 2 := by
      rw [← sq_abs x, ← sq_abs lam₁]
      exact pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
    have h1 : x ^ 2 - lam₁ ^ 2 ≤ 0 := by linarith
    have h2 : 0 ≤ (x ^ 2 - u₀) ^ 2 + v₀ ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have h12 : (x ^ 2 - lam₁ ^ 2) * ((x ^ 2 - u₀) ^ 2 + v₀ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h1 h2
    linarith

/-- For the complex-root periodic waveform, the union `i ℝ ∪ [-|λ₁|, |λ₁|]` maps onto the entire
imaginary axis `i ℝ` under the stability spectrum map. -/
theorem stabilitySpectrumOf_imaginaryAxis_union_realSegment_complexRoots {u₁ u₂ γ η c b d : ℝ}
    (h : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d) :
    stabilitySpectrumOf c d b
      (imaginaryAxis ∪
        ((fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-|kamchatnovLambda1 u₁ u₂|)
          |kamchatnovLambda1 u₁ u₂|)) =
      imaginaryAxis := by
  rw [stabilitySpectrumOf_union]
  have h1 := stabilitySpectrumOf_imaginaryAxis_complexRoots h
  have h2 := stabilitySpectrumOf_realSegment_complexRoots h
  apply Set.Subset.antisymm (Set.union_subset h1.2 h2.2)
  intro Λ hΛ
  rw [mem_imaginaryAxis_iff] at hΛ
  rcases le_total
      (8 * |kamchatnovLambda1 u₁ u₂| * ‖complexKamchatnovLambda2 u₁ γ η‖ ^ 2) |Λ.im| with hle | hle
  · exact Or.inl (h1.1 ⟨hΛ, hle⟩)
  · exact Or.inr (h2.1 ⟨hΛ, hle⟩)

/-- Real part of `P(λ)` in terms of `α = Re(λ^2)` and `β = Im(λ^2)` for the complex-root periodic
waveform. -/
theorem re_charPolyP_of_satisfiesComplexVietaRelations {u₁ u₂ γ η c b d : ℝ}
    (h : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d) (lam : ℂ) :
    (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam).re =
      16 *
        (((lam ^ 2).re - kamchatnovLambda1 u₁ u₂ ^ 2) *
          (((lam ^ 2).re - ((complexKamchatnovLambda2 u₁ γ η) ^ 2).re) ^ 2 +
            ((complexKamchatnovLambda2 u₁ γ η) ^ 2).im ^ 2 - (lam ^ 2).im ^ 2) -
          2 * (lam ^ 2).im ^ 2 *
            ((lam ^ 2).re - ((complexKamchatnovLambda2 u₁ γ η) ^ 2).re)) := by
  rw [charPolyP_eq_complexRoots h lam]
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- Imaginary part of `P(λ)` in terms of `α = Re(λ^2)` and `β = Im(λ^2)` for the complex-root
periodic waveform:
`Im(P(λ)) = 16 β (3 (α - u₀)^2 + 2 (u₀ - a) (α - u₀) + v₀^2 - β^2)` where
`a = λ₁^2`, `u₀ = Re(λ₂^2)`, and `v₀ = Im(λ₂^2)`. -/
theorem im_charPolyP_of_satisfiesComplexVietaRelations {u₁ u₂ γ η c b d : ℝ}
    (h : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d) (lam : ℂ) :
    (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam).im =
      16 * (lam ^ 2).im *
        (3 * ((lam ^ 2).re - ((complexKamchatnovLambda2 u₁ γ η) ^ 2).re) ^ 2 +
          2 * (((complexKamchatnovLambda2 u₁ γ η) ^ 2).re - kamchatnovLambda1 u₁ u₂ ^ 2) *
            ((lam ^ 2).re - ((complexKamchatnovLambda2 u₁ γ η) ^ 2).re) +
          ((complexKamchatnovLambda2 u₁ γ η) ^ 2).im ^ 2 - (lam ^ 2).im ^ 2) := by
  rw [charPolyP_eq_complexRoots h lam]
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- Case 1 of the instability proof: if `S_plus` intersects `ℝ` at a point `x₀` outside
`[-|λ₁|, |λ₁|]`, then `Re(P(x₀)) > 0` and `Im(P(x₀)) = 0`, producing a strictly positive real
unstable eigenvalue `Λ ∈ stabilitySpectrumOf c d b S_plus` with `Λ ∉ imaginaryAxis`. -/
theorem exists_unstable_of_case1_realCrossingOutside {u₁ u₂ γ η c b d : ℝ} {S_plus : Set ℂ}
    (hu : u₂ < u₁) (hη : 0 < η)
    (h : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d)
    {x₀ : ℝ} (hx₀_mem : (x₀ : ℂ) ∈ S_plus)
    (hx₀_gt : |kamchatnovLambda1 u₁ u₂| < |x₀|) :
    0 < (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) (x₀ : ℂ)).re ∧
      (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) (x₀ : ℂ)).im = 0 ∧
      ∃ Λ ∈ stabilitySpectrumOf c d b S_plus, 0 < Λ.re ∧ Λ ∉ imaginaryAxis := by
  have hsum := ((satisfiesComplexVietaRelations_iff ..).mp h).1
  have hpos := complexKamchatnovLambda2_pos hu hη hsum
  rw [charPolyP_ofReal_of_satisfiesComplexVietaRelations h x₀, Complex.ofReal_re, Complex.ofReal_im]
  have hx_sq : kamchatnovLambda1 u₁ u₂ ^ 2 < x₀ ^ 2 := by
    rw [← sq_abs (kamchatnovLambda1 u₁ u₂), ← sq_abs x₀]
    exact pow_lt_pow_left₀ hx₀_gt (abs_nonneg _) (by decide)
  have h1 : 0 < x₀ ^ 2 - kamchatnovLambda1 u₁ u₂ ^ 2 := by linarith
  have h2 :
      0 < (x₀ ^ 2 - ((complexKamchatnovLambda2 u₁ γ η) ^ 2).re) ^ 2 +
        ((complexKamchatnovLambda2 u₁ γ η) ^ 2).im ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hpos.2.2)
  have hP_pos :
      0 < 16 * (x₀ ^ 2 - kamchatnovLambda1 u₁ u₂ ^ 2) *
        ((x₀ ^ 2 - ((complexKamchatnovLambda2 u₁ γ η) ^ 2).re) ^ 2 +
          ((complexKamchatnovLambda2 u₁ γ η) ^ 2).im ^ 2) := by positivity
  refine ⟨hP_pos, rfl, ?_⟩
  apply exists_re_pos_mem_stabilitySpectrumOf hx₀_mem
  rw [charPolyP_ofReal_of_satisfiesComplexVietaRelations h x₀, Complex.ofReal_re]
  exact Or.inr hP_pos

/-- Cases 2, 3, and 4 of the instability proof: if `S_plus` contains a point `λ` off the coordinate
axes (`Re(λ) ≠ 0`, `Im(λ) ≠ 0`) where
`3 (α - u₀)^2 + 2 (u₀ - a) (α - u₀) + v₀^2 ≠ β^2` for `α = Re(λ^2)` and `β = Im(λ^2)` (which holds
near any non-critical real crossing `λ₀ ∈ (0, |λ₁|]` in Case 2, near `λ = 0` when `c^2 + 4 d ≠ 0`
in Case 3, and near any non-critical imaginary crossing `λ₀ ∈ i ℝ \ {0}` in Case 4), then
`Im(P(λ)) ≠ 0`, producing an unstable eigenvalue `Λ ∈ stabilitySpectrumOf c d b S_plus` with
`Re(Λ) > 0` (`Λ ∉ imaginaryAxis`). -/
theorem exists_unstable_of_offAxis_noncritical {u₁ u₂ γ η c b d : ℝ} {S_plus : Set ℂ}
    (h : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d)
    {lam : ℂ} (hlam_mem : lam ∈ S_plus)
    (hre : lam.re ≠ 0) (him : lam.im ≠ 0)
    (hnoncrit :
      3 * ((lam ^ 2).re - ((complexKamchatnovLambda2 u₁ γ η) ^ 2).re) ^ 2 +
        2 * (((complexKamchatnovLambda2 u₁ γ η) ^ 2).re - kamchatnovLambda1 u₁ u₂ ^ 2) *
          ((lam ^ 2).re - ((complexKamchatnovLambda2 u₁ γ η) ^ 2).re) +
        ((complexKamchatnovLambda2 u₁ γ η) ^ 2).im ^ 2 ≠ (lam ^ 2).im ^ 2) :
    (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam).im ≠ 0 ∧
      ∃ Λ ∈ stabilitySpectrumOf c d b S_plus, 0 < Λ.re ∧ Λ ∉ imaginaryAxis := by
  have hβ : (lam ^ 2).im ≠ 0 := by
    have : (lam ^ 2).im = 2 * lam.re * lam.im := by
      simp [sq, Complex.mul_im]
      ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hre) him
  have himP : (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam).im ≠ 0 := by
    rw [im_charPolyP_of_satisfiesComplexVietaRelations h lam]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hβ) (sub_ne_zero.mpr hnoncrit)
  exact ⟨himP, exists_re_pos_mem_stabilitySpectrumOf hlam_mem (Or.inl himP)⟩

/-- For the two-real-root / complex-pair periodic traveling wave, if the Lax spectrum is
`i ℝ ∪ [-|λ₁|, |λ₁|] ∪ S_plus ∪ S_minus` with `S_minus = -S_plus` and `S_plus` contains a spectral
point `λ` where `Im(P(λ)) ≠ 0` or `Re(P(λ)) > 0` (as established in Cases 1–4 of the instability
analysis), then:
1. the stability spectrum equals `i ℝ ∪ stabilitySpectrumOf c d b (S_plus ∪ S_minus)` (and
   `stabilitySpectrumOf c d b (S_plus ∪ S_minus) = stabilitySpectrumOf c d b S_plus`),
2. the band `stabilitySpectrumOf c d b (S_plus ∪ S_minus)` is symmetric about `Λ = 0`, and
3. `stabilitySpectrumOf c d b (S_plus ∪ S_minus)` is not contained in `i ℝ` (it contains an unstable
   eigenvalue `Λ` with `Re(Λ) > 0`). -/
theorem stabilitySpectrumOf_cnLaxSpectrum_instability {u₁ u₂ γ η c b d : ℝ}
    {S_plus S_minus : Set ℂ}
    (h : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d)
    (hS_minus : S_minus = (fun lam : ℂ ↦ -lam) '' S_plus)
    (hS_plus : ∃ lam ∈ S_plus,
      (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam).im ≠ 0 ∨
        0 < (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam).re) :
    stabilitySpectrumOf c d b
        (cnLaxSpectrum (kamchatnovLambda1 u₁ u₂) S_plus S_minus) =
      imaginaryAxis ∪ stabilitySpectrumOf c d b (S_plus ∪ S_minus) ∧
      stabilitySpectrumOf c d b (S_plus ∪ S_minus) = stabilitySpectrumOf c d b S_plus ∧
      (∀ Λ : ℂ,
        -Λ ∈ stabilitySpectrumOf c d b (S_plus ∪ S_minus) ↔
          Λ ∈ stabilitySpectrumOf c d b (S_plus ∪ S_minus)) ∧
      ¬ (stabilitySpectrumOf c d b (S_plus ∪ S_minus) ⊆ imaginaryAxis) ∧
      ∃ Λ ∈ stabilitySpectrumOf c d b
        (cnLaxSpectrum (kamchatnovLambda1 u₁ u₂) S_plus S_minus),
        0 < Λ.re ∧ Λ ∉ imaginaryAxis := by
  have hband_eq :
      stabilitySpectrumOf c d b (S_plus ∪ S_minus) = stabilitySpectrumOf c d b S_plus := by
    rw [hS_minus, stabilitySpectrumOf_union, stabilitySpectrumOf_neg, Set.union_self]
  have hcn_eq :
      stabilitySpectrumOf c d b
        (cnLaxSpectrum (kamchatnovLambda1 u₁ u₂) S_plus S_minus) =
        imaginaryAxis ∪ stabilitySpectrumOf c d b (S_plus ∪ S_minus) := by
    rw [cnLaxSpectrum_def, Set.union_assoc, stabilitySpectrumOf_union,
      stabilitySpectrumOf_imaginaryAxis_union_realSegment_complexRoots h]
  rcases hS_plus with ⟨lam, hlam, hP⟩
  obtain ⟨Λ, hΛ_mem, hΛ_re, hΛ_not_im⟩ := exists_re_pos_mem_stabilitySpectrumOf hlam hP
  have hΛ_band : Λ ∈ stabilitySpectrumOf c d b (S_plus ∪ S_minus) := by
    rw [hband_eq]
    exact hΛ_mem
  refine ⟨hcn_eq, hband_eq, neg_mem_stabilitySpectrumOf_iff c d b (S_plus ∪ S_minus), ?_, ?_⟩
  · intro hsub
    exact hΛ_not_im (hsub hΛ_band)
  · refine ⟨Λ, ?_, hΛ_re, hΛ_not_im⟩
    rw [hcn_eq]
    exact Or.inr hΛ_band

end Papers.arxiv_2501_15621

end
