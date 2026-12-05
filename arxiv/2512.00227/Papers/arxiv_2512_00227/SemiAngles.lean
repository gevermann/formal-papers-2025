module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Bottazzi, Cristian Conde,
   "Semi-inner product and angles in Schatten ideals", arXiv:2512.00227,
   https://arxiv.org/abs/2512.00227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.SchattenGeometry.Orthogonality
public import PaperLib.Analysis.OperatorIdeal.SchattenGeometry.PolarSpectral
public import PaperLib.Analysis.OperatorIdeal.SchattenGeometry.PositiveTrace
public import PaperLib.Analysis.OperatorIdeal.SchattenGeometry.SemiInner

/-!
# Normalized Semi-Inner Angles `α_{Y, X}` and `β_{Y, X}` in Schatten Ideals

Formalization of Subsection 4.1 (*"A First Approach to the Notion of Angle"*) of Tamara Bottazzi
and Cristian Conde, *"Semi-inner product and angles in Schatten ideals"* (`arXiv:2512.00227`).

## Main declarations

- `Papers.arxiv_2512_00227.semiAngleAlpha` (`α_{Y, X}`, Definition 4.1, Eq. 4.1),
  `Papers.arxiv_2512_00227.semiAngleBeta` (`β_{Y, X}`, Definition 4.1, Eq. 4.2).
- `Papers.arxiv_2512_00227.semiAngleAlpha_smul`,
  `Papers.arxiv_2512_00227.smul_semiAngleAlpha`,
  `Papers.arxiv_2512_00227.semiAngleAlpha_self`,
  `Papers.arxiv_2512_00227.norm_semiAngleAlpha_le_one`,
  `Papers.arxiv_2512_00227.semiAngleAlpha_eq_zero_iff_birkhoffOrthogonal`
  (Proposition 4.2 (1)--(5)).
- `Papers.arxiv_2512_00227.norm_semiAngleAlpha_eq_one_tfae` (Theorem 4.3 (1)--(4)).
- `Papers.arxiv_2512_00227.semiAngleAlpha_symm_of_real_smul` (Corollary 4.4).
- `Papers.arxiv_2512_00227.norm_semiAngleAlpha_sq_le`,
  `Papers.arxiv_2512_00227.semiAngleBeta_sq_le` (Theorem 4.5, Eqs. 4.4--4.5).
- `Papers.arxiv_2512_00227.semiAngleAlpha_eq_zero_of_disjoint_support` (Eq. 4.6),
  `Papers.arxiv_2512_00227.semiAngleAlpha_eq_zero_iff_mutual_birkhoffOrthogonal`
  (Corollary 4.6),
  `Papers.arxiv_2512_00227.semiAngleAlpha_eq_zero_of_nonneg_birkhoffOrthogonal`
  (Proposition 4.7).
- `Papers.arxiv_2512_00227.matrix_semiInner_one_symm_tfae` (Proposition 4.8 (1)--(3)),
  `Papers.arxiv_2512_00227.matrix_semiInner_one_symm_iff_trace_two_le` (Eq. 4.8),
  `Papers.arxiv_2512_00227.matrix_semiInner_one_symm_of_trace_zero_two`
  (Section 4.1, `p = 2` symmetry of trace-zero operators).

## Source correspondence

`Semi_inner_product_in_bp.tex`:
- Subsection 4.1: Definition 4.1 (`\label{semiangles}`, Eqs. `\eqref{def alpha}`,
  `\eqref{def beta}`), Proposition 4.2,
  Theorem 4.3, Corollary 4.4, Theorem 4.5 (`\eqref{cota CS alpha}`,
  `\eqref{cota CS beta}`), Eq. `\eqref{alpha=0}`, Corollary 4.6,
  Proposition 4.7,
  Proposition 4.8, and Eq. `\eqref{equiv}`.

## Formalization Notes

See `README.md#formalization-notes` (Item 2 and Item 5):
- Proposition 4.8 and Eq. (4.8) factor `U†` on the
  right of the first term (`|Z| U† = Z†` instead of `U |Z| = Z`); `matrix_semiInner_one_symm_tfae`
  and `matrix_semiInner_one_symm_iff_trace_two_le` formalize the repaired identities (including
  `0 < Module.finrank ℂ H` so `n^{2/p - 1} = ‖I‖_p^{2 - p}` when `p = 2`).
- In Section 4.1 (unnumbered trace-zero example, line 1164), the unqualified "for any `p > 1`"
  claim is impossible at `p = 2`: `matrix_semiInner_one_symm_of_trace_zero_two` proves that every
  trace-zero operator on a finite-dimensional complex Hilbert space satisfies
  `[Z, I]_2 = [I, Z]_2 = 0` (so the repaired `3 × 3` counterexample requires `p ≠ 2`).
-/

public section

noncomputable section

open Filter Finset InnerProductSpace Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal
open scoped NormedSpace

namespace Papers.arxiv_2512_00227

open TauCeti TauCeti.SchattenEnd

section Subsection41SemiAngles

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Normalized complex semi-angle `α_{Y, X}` (Definition 4.1, Eq. 4.1):**
for `1 ≤ p` and `X, Y ∈ B_p(H)`, `α_{Y, X} = [Y, X]_p / (‖X‖_p ‖Y‖_p)` (defaulting to `0` when
`X = 0` or `Y = 0` by Lean division totalization). -/
@[expose] def semiAngleAlpha {p : ℝ} {hp : 1 ≤ p} (Y X : SchattenEnd ℂ H p hp) : ℂ :=
  semiInner Y X / ((‖X‖ * ‖Y‖ : ℝ) : ℂ)

/-- **Normalized real semi-angle `β_{Y, X}` (Definition 4.1, Eq. 4.2):**
`β_{Y, X} = Re(α_{Y, X})`. -/
@[expose] def semiAngleBeta {p : ℝ} {hp : 1 ≤ p} (Y X : SchattenEnd ℂ H p hp) : ℝ :=
  (semiAngleAlpha Y X).re

theorem semiAngleAlpha_def {p : ℝ} {hp : 1 ≤ p} (Y X : SchattenEnd ℂ H p hp) :
    semiAngleAlpha Y X = semiInner Y X / ((‖X‖ * ‖Y‖ : ℝ) : ℂ) :=
  rfl

theorem semiAngleBeta_def {p : ℝ} {hp : 1 ≤ p} (Y X : SchattenEnd ℂ H p hp) :
    semiAngleBeta Y X = (semiAngleAlpha Y X).re :=
  rfl

@[simp]
theorem semiAngleAlpha_zero_left {p : ℝ} {hp : 1 ≤ p} (X : SchattenEnd ℂ H p hp) :
    semiAngleAlpha (0 : SchattenEnd ℂ H p hp) X = 0 := by
  simp [semiAngleAlpha_def]

@[simp]
theorem semiAngleAlpha_zero_right {p : ℝ} {hp : 1 ≤ p} (Y : SchattenEnd ℂ H p hp) :
    semiAngleAlpha Y (0 : SchattenEnd ℂ H p hp) = 0 := by
  simp [semiAngleAlpha_def]

@[simp]
theorem semiAngleBeta_zero_left {p : ℝ} {hp : 1 ≤ p} (X : SchattenEnd ℂ H p hp) :
    semiAngleBeta (0 : SchattenEnd ℂ H p hp) X = 0 := by
  simp [semiAngleBeta_def]

@[simp]
theorem semiAngleBeta_zero_right {p : ℝ} {hp : 1 ≤ p} (Y : SchattenEnd ℂ H p hp) :
    semiAngleBeta Y (0 : SchattenEnd ℂ H p hp) = 0 := by
  simp [semiAngleBeta_def]

/-- **Biscalar phase homogeneity of `α_{Y, X}` (Proposition 4.2 (1)):**
for `1 < p` and `a, b ∈ ℂ \ {0}`, `α_{a Y, b X} = (b̄ a / (|a| |b|)) α_{Y, X}`. -/
theorem semiAngleAlpha_smul {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (Y X : SchattenEnd ℂ H p hp) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    semiAngleAlpha (a • Y) (b • X) =
      (star b * a / ((‖a‖ * ‖b‖ : ℝ) : ℂ)) * semiAngleAlpha Y X := by
  rw [semiAngleAlpha_def, semiAngleAlpha_def, semiInner_smul_left, semiInner_smul_right hp1,
    norm_smul, norm_smul]
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hab_ne : ((‖a‖ * ‖b‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos ha_pos hb_pos).ne'
  push_cast
  field_simp [hab_ne]

/-- **Left scalar identity for `α_{Y, X}` (Proposition 4.2 (2)):**
for `1 < p` and `a ∈ ℂ \ {0}`, `a α_{Y, X} = |a| α_{a Y, X}`. -/
theorem smul_semiAngleAlpha {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (Y X : SchattenEnd ℂ H p hp) {a : ℂ} (ha : a ≠ 0) :
    a * semiAngleAlpha Y X = ((‖a‖ : ℝ) : ℂ) * semiAngleAlpha (a • Y) X := by
  have h1 := semiAngleAlpha_smul hp1 Y X ha one_ne_zero
  rw [one_smul] at h1
  have ha_ne : ((‖a‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr ha).ne'
  rw [h1]
  simp only [star_one, one_mul, norm_one, mul_one]
  field_simp [ha_ne]

/-- **Diagonal normalization of `α` (Proposition 4.2 (3)):**
for `1 ≤ p` and `X ≠ 0`, `α_{X, X} = 1`. -/
theorem semiAngleAlpha_self {p : ℝ} {hp : 1 ≤ p}
    {X : SchattenEnd ℂ H p hp} (hX : X ≠ 0) :
    semiAngleAlpha X X = 1 := by
  rw [semiAngleAlpha_def, semiInner_self]
  have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX
  have hne : ((‖X‖ : ℝ) : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hX_pos.ne')
  push_cast
  rw [← sq, div_self hne]

/-- **Unit-disc bound `|α_{Y, X}| ≤ 1` (Proposition 4.2 (4)):**
for `1 ≤ p` and `X, Y ∈ B_p(H)`, `‖α_{Y, X}‖ ≤ 1`. -/
theorem norm_semiAngleAlpha_le_one {p : ℝ} {hp : 1 ≤ p}
    (Y X : SchattenEnd ℂ H p hp) :
    ‖semiAngleAlpha Y X‖ ≤ 1 := by
  rcases eq_or_ne X 0 with rfl | hX
  · simp
  rcases eq_or_ne Y 0 with rfl | hY
  · simp
  have hpos : 0 < ‖X‖ * ‖Y‖ := mul_pos (norm_pos_iff.mpr hX) (norm_pos_iff.mpr hY)
  rw [semiAngleAlpha_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    div_le_one hpos]
  exact (norm_semiInner_le Y X).trans_eq (mul_comm _ _)

/-- **Characterization of Birkhoff--James orthogonality via `α` (Proposition 4.2 (5)):**
for `1 < p` and `X, Y ∈ B_p(H)`, `α_{Y, X} = 0 ↔ X ⊥_B Y`. -/
theorem semiAngleAlpha_eq_zero_iff_birkhoffOrthogonal {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (Y X : SchattenEnd ℂ H p hp) :
    semiAngleAlpha Y X = 0 ↔ (X ⊥_B Y) := by
  rw [birkhoffOrthogonal_iff_semiInner_eq_zero hp1, semiAngleAlpha_def, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · have h0 : ‖X‖ * ‖Y‖ = 0 := Complex.ofReal_eq_zero.mp h
      rcases mul_eq_zero.mp h0 with hX0 | hY0
      · rw [norm_eq_zero.mp hX0]
        exact semiInner_zero_right Y
      · rw [norm_eq_zero.mp hY0]
        exact semiInner_zero_left X
  · intro h
    exact Or.inl h

/-- **Unit-modulus characterization of `α_{Y, X}` (Theorem 4.3):**
for `1 < p` and nonzero `X, Y ∈ B_p(H)`, the following four conditions are equivalent:
1. `|α_{Y, X}| = 1`.
2. `X ∥_N Y`.
3. `Y ∥_N X`.
4. `|α_{X, Y}| = 1`. -/
theorem norm_semiAngleAlpha_eq_one_tfae {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    {X Y : SchattenEnd ℂ H p hp} (hX : X ≠ 0) (hY : Y ≠ 0) :
    List.TFAE
      [‖semiAngleAlpha Y X‖ = 1,
       X ∥_N Y,
       Y ∥_N X,
       ‖semiAngleAlpha X Y‖ = 1] := by
  have hXY_pos : 0 < ‖X‖ * ‖Y‖ := mul_pos (norm_pos_iff.mpr hX) (norm_pos_iff.mpr hY)
  have hYX_pos : 0 < ‖Y‖ * ‖X‖ := mul_pos (norm_pos_iff.mpr hY) (norm_pos_iff.mpr hX)
  have h12 : ‖semiAngleAlpha Y X‖ = 1 ↔ (X ∥_N Y) := by
    rw [semiAngleAlpha_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hXY_pos.le,
      div_eq_one_iff_eq hXY_pos.ne', normParallel_iff_norm_semiInner_eq hp1, mul_comm]
  have h43 : ‖semiAngleAlpha X Y‖ = 1 ↔ (Y ∥_N X) := by
    rw [semiAngleAlpha_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hYX_pos.le,
      div_eq_one_iff_eq hYX_pos.ne', normParallel_iff_norm_semiInner_eq hp1, mul_comm]
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := NormedSpace.normParallel_symm
  tfae_have 3 ↔ 4 := h43.symm
  tfae_finish

/-- **Symmetry of `α` for real scalar multiples (Corollary 4.4):**
for `1 < p`, `X ∈ B_p(H)`, and `a : ℝ`, `α_{a X, X} = α_{X, a X}`. -/
theorem semiAngleAlpha_symm_of_real_smul {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X : SchattenEnd ℂ H p hp) (a : ℝ) :
    semiAngleAlpha ((a : ℂ) • X) X = semiAngleAlpha X ((a : ℂ) • X) := by
  rcases eq_or_ne X 0 with rfl | hX
  · simp
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have h1 := semiAngleAlpha_smul hp1 X X haC one_ne_zero
  have h2 := semiAngleAlpha_smul hp1 X X one_ne_zero haC
  rw [one_smul, semiAngleAlpha_self hX] at h1 h2
  rw [h1, h2]
  simp only [star_one, one_mul, mul_one, Complex.star_def, Complex.conj_ofReal, norm_one]

/-- Helper: `α_{|Y|, |X|}` is real and nonnegative, hence equals `β_{|Y|, |X|}`. -/
theorem semiAngleAlpha_modulus_eq_ofReal {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (Y X : SchattenEnd ℂ H p hp) :
    semiAngleAlpha Y.modulus X.modulus = ((semiAngleBeta Y.modulus X.modulus : ℝ) : ℂ) ∧
      0 ≤ semiAngleBeta Y.modulus X.modulus := by
  obtain ⟨hre, him⟩ := re_semiInner_modulus_nonneg hp1 Y X
  have hdenom : 0 ≤ ‖X.modulus‖ * ‖Y.modulus‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have him_a : (semiAngleAlpha Y.modulus X.modulus).im = 0 := by
    rw [semiAngleAlpha_def, Complex.div_ofReal_im, him, Complex.ofReal_im, zero_div]
  have hre_a : 0 ≤ semiAngleBeta Y.modulus X.modulus := by
    rw [semiAngleBeta_def, semiAngleAlpha_def, Complex.div_ofReal_re]
    exact div_nonneg hre hdenom
  exact ⟨Complex.ext rfl him_a, hre_a⟩

/-- **Modulus Cauchy--Schwarz inequality for `α` (Theorem 4.5, Eq. 4.4):**
for `1 < p` and `X, Y ∈ B_p(H)`, `|α_{Y, X}|^2 ≤ β_{|Y†|, |X†|} β_{|Y|, |X|}`
(where `α_{|Y†|, |X†|} = β_{|Y†|, |X†|}` and `α_{|Y|, |X|} = β_{|Y|, |X|}` are real nonnegative). -/
theorem norm_semiAngleAlpha_sq_le {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (Y X : SchattenEnd ℂ H p hp) :
    ‖semiAngleAlpha Y X‖ ^ 2 ≤
      semiAngleBeta Y.adjoint.modulus X.adjoint.modulus *
        semiAngleBeta Y.modulus X.modulus := by
  rcases eq_or_ne X 0 with rfl | hX
  · simpa only [semiAngleAlpha_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] using
      mul_nonneg
        (semiAngleAlpha_modulus_eq_ofReal hp1 Y.adjoint (0 : SchattenEnd ℂ H p hp).adjoint).2
        (semiAngleAlpha_modulus_eq_ofReal hp1 Y 0).2
  rcases eq_or_ne Y 0 with rfl | hY
  · simpa only [semiAngleAlpha_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] using
      mul_nonneg
        (semiAngleAlpha_modulus_eq_ofReal hp1 (0 : SchattenEnd ℂ H p hp).adjoint X.adjoint).2
        (semiAngleAlpha_modulus_eq_ofReal hp1 0 X).2
  have hcs := norm_semiInner_sq_le_modulus hp1 Y X
  have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX
  have hY_pos : 0 < ‖Y‖ := norm_pos_iff.mpr hY
  have hdenom_pos : 0 < ‖X‖ * ‖Y‖ := mul_pos hX_pos hY_pos
  have hmod_X : ‖X.modulus‖ = ‖X‖ := SchattenSpace.norm_modulus X
  have hmod_Y : ‖Y.modulus‖ = ‖Y‖ := SchattenSpace.norm_modulus Y
  have hmod_Xa : ‖X.adjoint.modulus‖ = ‖X‖ := by
    rw [SchattenSpace.norm_modulus, SchattenSpace.norm_adjoint]
  have hmod_Ya : ‖Y.adjoint.modulus‖ = ‖Y‖ := by
    rw [SchattenSpace.norm_modulus, SchattenSpace.norm_adjoint]
  rw [semiAngleAlpha_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hdenom_pos.le,
    div_pow, semiAngleBeta_def, semiAngleBeta_def, semiAngleAlpha_def, semiAngleAlpha_def,
    Complex.div_ofReal_re, Complex.div_ofReal_re, hmod_X, hmod_Y, hmod_Xa, hmod_Ya]
  calc ‖semiInner Y X‖ ^ 2 / (‖X‖ * ‖Y‖) ^ 2
      ≤ ((semiInner Y.adjoint.modulus X.adjoint.modulus).re *
          (semiInner Y.modulus X.modulus).re) / (‖X‖ * ‖Y‖) ^ 2 :=
        div_le_div_of_nonneg_right hcs (sq_nonneg _)
    _ = ((semiInner Y.adjoint.modulus X.adjoint.modulus).re / (‖X‖ * ‖Y‖)) *
          ((semiInner Y.modulus X.modulus).re / (‖X‖ * ‖Y‖)) := by ring

/-- **Modulus Cauchy--Schwarz inequality for `β` (Theorem 4.5, Eq. 4.5):**
for `1 < p` and `X, Y ∈ B_p(H)`, `β_{Y, X}^2 ≤ β_{|Y†|, |X†|} β_{|Y|, |X|}`. -/
theorem semiAngleBeta_sq_le {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (Y X : SchattenEnd ℂ H p hp) :
    semiAngleBeta Y X ^ 2 ≤
      semiAngleBeta Y.adjoint.modulus X.adjoint.modulus *
        semiAngleBeta Y.modulus X.modulus := by
  calc semiAngleBeta Y X ^ 2
      = |(semiAngleAlpha Y X).re| ^ 2 := (sq_abs _).symm
    _ ≤ ‖semiAngleAlpha Y X‖ ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    _ ≤ semiAngleBeta Y.adjoint.modulus X.adjoint.modulus *
          semiAngleBeta Y.modulus X.modulus := norm_semiAngleAlpha_sq_le hp1 Y X

/-- **Vanishing of `α` for disjoint-support operators (Eq. 4.6):**
if `Y† ∘L X = 0` (which alone implies `X† ∘L Y = 0`, and in particular holds under disjoint
supports `X Y† = Y† X = 0`), then `α_{Y, X} = 0` and `α_{X, Y} = 0`. -/
theorem semiAngleAlpha_eq_zero_of_disjoint_support {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp)
    (hYX : (Y.toContinuousLinearMap†) ∘L X.toContinuousLinearMap = 0) :
    semiAngleAlpha Y X = 0 ∧ semiAngleAlpha X Y = 0 := by
  have hXY_adj : (X.toContinuousLinearMap†) ∘L Y.toContinuousLinearMap = 0 := by
    have hadj := congrArg ContinuousLinearMap.adjoint hYX
    simpa only [ContinuousLinearMap.adjoint_comp, map_zero,
      ContinuousLinearMap.adjoint_adjoint] using hadj
  have hvanish : ∀ A B : H →L[ℂ] H,
      (A†) ∘L B = 0 → (A.modulus ^ (p - 1)) ∘L A.polarFactor† ∘L B = 0 := by
    intro A B hAB
    ext v
    have hAv : A ((A.polarFactor† ∘L B) v) = 0 := by
      have hop : A ∘L (A.polarFactor† ∘L B) = 0 := by
        calc A ∘L (A.polarFactor† ∘L B)
            = (A.polarFactor ∘L A.modulus) ∘L (A.polarFactor† ∘L B) := by
                rw [A.polarFactor_comp_modulus]
          _ = A.polarFactor ∘L ((A.modulus ∘L A.polarFactor†) ∘L B) := by
                simp only [ContinuousLinearMap.comp_assoc]
          _ = A.polarFactor ∘L ((A†) ∘L B) := by
                rw [A.modulus_comp_adjoint_polarFactor]
          _ = 0 := by rw [hAB, ContinuousLinearMap.comp_zero]
      simpa only [ContinuousLinearMap.comp_apply, zero_apply] using
        congrFun (congrArg DFunLike.coe hop) v
    rw [ContinuousLinearMap.comp_apply]
    exact (ContinuousLinearMap.rpow_modulus_apply_eq_zero_iff
      A (sub_pos.mpr hp1) ((A.polarFactor† ∘L B) v)).mpr hAv
  have hsemi1 : semiInner Y X = 0 := by
    rw [semiInner_def, hvanish X.toContinuousLinearMap Y.toContinuousLinearMap hXY_adj,
      ContinuousLinearMap.operatorTrace_zero, mul_zero]
  have hsemi2 : semiInner X Y = 0 := by
    rw [semiInner_def, hvanish Y.toContinuousLinearMap X.toContinuousLinearMap hYX,
      ContinuousLinearMap.operatorTrace_zero, mul_zero]
  exact ⟨by simp [semiAngleAlpha_def, hsemi1], by simp [semiAngleAlpha_def, hsemi2]⟩

/-- **Mutual Birkhoff--James orthogonality characterization (Corollary 4.6):**
for `1 < p` and `X, Y ∈ B_p(H)`, `α_{Y, X} = α_{X, Y} = 0 ↔ X ⊥_B Y ∧ Y ⊥_B X`. -/
theorem semiAngleAlpha_eq_zero_iff_mutual_birkhoffOrthogonal {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp) :
    (semiAngleAlpha Y X = 0 ∧ semiAngleAlpha X Y = 0) ↔ ((X ⊥_B Y) ∧ (Y ⊥_B X)) := by
  rw [semiAngleAlpha_eq_zero_iff_birkhoffOrthogonal hp1 Y X,
    semiAngleAlpha_eq_zero_iff_birkhoffOrthogonal hp1 X Y]

/-- **Orthogonal positive operators have `α_{Y, X} = α_{X, Y} = 0` (Proposition 4.7):**
for `1 < p` and positive `X, Y ≥ 0` in `B_p(H)`, `X ⊥_B Y` implies `α_{Y, X} = 0` and
`α_{X, Y} = 0`. -/
theorem semiAngleAlpha_eq_zero_of_nonneg_birkhoffOrthogonal {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp)
    (hX : 0 ≤ X.toContinuousLinearMap) (hY : 0 ≤ Y.toContinuousLinearMap)
    (horth : X ⊥_B Y) :
    semiAngleAlpha Y X = 0 ∧ semiAngleAlpha X Y = 0 := by
  have horth' : Y ⊥_B X := (birkhoffOrthogonal_comm_of_nonneg hp1 X Y hX hY).mp horth
  exact (semiAngleAlpha_eq_zero_iff_mutual_birkhoffOrthogonal hp1 X Y).mpr ⟨horth, horth'⟩

/-- **Finite-dimensional symmetry of `[Z, I]_p = [I, Z]_p` (repaired Proposition 4.8):**
on a finite-dimensional complex Hilbert space `H` of dimension `n = Module.finrank ℂ H > 0`
with `1 < p` and polar decomposition `Z = U |Z|`, the following three conditions are equivalent:
1. `[Z, I]_p = [I, Z]_p`.
2. `tr(n^{2/p - 1} U |Z| - ‖Z‖_p^{2-p} |Z|^{p-1} U†) = 0`.
3. `I ⊥_B (n^{2/p - 1} U |Z| - ‖Z‖_p^{2-p} |Z|^{p-1} U†)`. -/
theorem matrix_semiInner_one_symm_tfae [FiniteDimensional ℂ H]
    (hn : 0 < Module.finrank ℂ H) {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (Z : SchattenEnd ℂ H p hp) {U : H →L[ℂ] H}
    (hZU : U ∘L Z.toContinuousLinearMap.modulus = Z.toContinuousLinearMap) :
    let n : ℝ := (Module.finrank ℂ H : ℝ)
    let W : H →L[ℂ] H :=
      ((n ^ (2 / p - 1) : ℝ) : ℂ) • (U ∘L Z.toContinuousLinearMap.modulus) -
        ((‖Z‖ ^ (2 - p) : ℝ) : ℂ) • ((Z.toContinuousLinearMap.modulus ^ (p - 1)) ∘L U†)
    let W_sch : SchattenEnd ℂ H p hp :=
      ⟨W, mem_schatten_of_finiteRank p hp inferInstance⟩
    List.TFAE
      [semiInner Z (one H p hp) = semiInner (one H p hp) Z,
       W.operatorTrace = 0,
       (one H p hp) ⊥_B W_sch] := by
  intro n W W_sch
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hmem_tc : ∀ T : H →L[ℂ] H,
      T ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    intro T
    rw [← OperatorIdealFamily.schatten_one]
    exact mem_schatten_of_finiteRank 1 le_rfl inferInstance
  have htr_smul : ∀ (c : ℂ) (T : H →L[ℂ] H),
      (c • T).operatorTrace = c * T.operatorTrace := by
    intro c T
    let Tc : ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier :=
      ⟨T, hmem_tc T⟩
    have h1 : TauCeti.traceClassTraceCLM ℂ H (c • Tc) =
        c • TauCeti.traceClassTraceCLM ℂ H Tc := map_smul _ c Tc
    rw [TauCeti.traceClassTraceCLM_apply, TauCeti.traceClassTraceCLM_apply, smul_eq_mul] at h1
    exact h1
  have htr_sub : ∀ (S T : H →L[ℂ] H),
      (S - T).operatorTrace = S.operatorTrace - T.operatorTrace := by
    intro S T
    let Sc : ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier :=
      ⟨S, hmem_tc S⟩
    let Tc : ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier :=
      ⟨T, hmem_tc T⟩
    have h1 : TauCeti.traceClassTraceCLM ℂ H (Sc - Tc) =
        TauCeti.traceClassTraceCLM ℂ H Sc - TauCeti.traceClassTraceCLM ℂ H Tc := map_sub _ Sc Tc
    rw [TauCeti.traceClassTraceCLM_apply, TauCeti.traceClassTraceCLM_apply,
      TauCeti.traceClassTraceCLM_apply] at h1
    exact h1
  have htr1 : (1 : H →L[ℂ] H).operatorTrace = (n : ℂ) := by
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass (hmem_tc 1)
      (stdOrthonormalBasis ℂ H).toHilbertBasis, tsum_fintype]
    simp [n, OrthonormalBasis.coe_toHilbertBasis, (stdOrthonormalBasis ℂ H).orthonormal.1]
  have hI_norm_pow : ‖one H p hp‖ ^ (2 - p) = n ^ (2 / p - 1) := by
    have hI_rpow : ((‖one H p hp‖ ^ p : ℝ) : ℂ) = (n : ℂ) := by
      rw [← operatorTrace_rpow_modulus_self (one H p hp), toContinuousLinearMap_one,
        ContinuousLinearMap.modulus_one, CFC.one_rpow, htr1]
    have hI_p : ‖one H p hp‖ ^ p = n := by exact_mod_cast hI_rpow
    have hI_eq : ‖one H p hp‖ = n ^ (1 / p) := by
      calc ‖one H p hp‖
          = (‖one H p hp‖ ^ p) ^ (1 / p) := by
              rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
        _ = n ^ (1 / p) := by rw [hI_p]
    rw [hI_eq, ← Real.rpow_mul hn_pos.le]
    congr 1
    field_simp [hp0.ne']
  have h12 : semiInner Z (one H p hp) = semiInner (one H p hp) Z ↔ W.operatorTrace = 0 := by
    rw [semiInner_one_right hp1 Z, hI_norm_pow,
      semiInner_eq_of_isPartialIsometry hp1 (one H p hp) Z hZU,
      toContinuousLinearMap_one, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
    have hZ_eq : ((n ^ (2 / p - 1) : ℝ) : ℂ) * Z.toContinuousLinearMap.operatorTrace =
        (((n ^ (2 / p - 1) : ℝ) : ℂ) • (U ∘L Z.toContinuousLinearMap.modulus)).operatorTrace := by
      rw [htr_smul, hZU]
    have hZp1_eq : ((‖Z‖ ^ (2 - p) : ℝ) : ℂ) *
          ((Z.toContinuousLinearMap.modulus ^ (p - 1)) ∘L U†).operatorTrace =
        (((‖Z‖ ^ (2 - p) : ℝ) : ℂ) •
          ((Z.toContinuousLinearMap.modulus ^ (p - 1)) ∘L U†)).operatorTrace := by
      rw [htr_smul]
    rw [hZ_eq, hZp1_eq, ← sub_eq_zero, ← htr_sub]
  have h23 : W.operatorTrace = 0 ↔ ((one H p hp) ⊥_B W_sch) :=
    (one_birkhoffOrthogonal_iff_operatorTrace_eq_zero hp1 W_sch).symm
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- **Finite-dimensional symmetry of `[Z, I]_p = [I, Z]_p` for `p ≥ 2` (repaired Eq. 4.8):**
for `2 ≤ p` and `0 < Module.finrank ℂ H`,
`[Z, I]_p = [I, Z]_p ↔ tr(n^{2/p - 1} Z - ‖Z‖_p^{2-p} |Z|^{p-2} Z†) = 0`. -/
theorem matrix_semiInner_one_symm_iff_trace_two_le [FiniteDimensional ℂ H]
    (hn : 0 < Module.finrank ℂ H) {p : ℝ} {hp : 1 ≤ p} (hp2 : 2 ≤ p)
    (Z : SchattenEnd ℂ H p hp) :
    let n : ℝ := (Module.finrank ℂ H : ℝ)
    semiInner Z (one H p hp) = semiInner (one H p hp) Z ↔
      (((n ^ (2 / p - 1) : ℝ) : ℂ) • Z.toContinuousLinearMap -
        ((‖Z‖ ^ (2 - p) : ℝ) : ℂ) •
          ((Z.toContinuousLinearMap.modulus ^ (p - 2)) ∘L
            (Z.toContinuousLinearMap†))).operatorTrace = 0 := by
  intro n
  have hp1 : 1 < p := by linarith
  have hZU : Z.toContinuousLinearMap.polarFactor ∘L Z.toContinuousLinearMap.modulus =
      Z.toContinuousLinearMap :=
    Z.toContinuousLinearMap.polarFactor_comp_modulus
  have htfae := matrix_semiInner_one_symm_tfae hn hp1 Z hZU
  have h12 : semiInner Z (one H p hp) = semiInner (one H p hp) Z ↔
      (((n ^ (2 / p - 1) : ℝ) : ℂ) •
          (Z.toContinuousLinearMap.polarFactor ∘L Z.toContinuousLinearMap.modulus) -
        ((‖Z‖ ^ (2 - p) : ℝ) : ℂ) •
          ((Z.toContinuousLinearMap.modulus ^ (p - 1)) ∘L
            Z.toContinuousLinearMap.polarFactor†)).operatorTrace = 0 :=
    htfae.out 1 2
  rw [h12, hZU]
  have hmod_fact : (Z.toContinuousLinearMap.modulus ^ (p - 1)) ∘L
      Z.toContinuousLinearMap.polarFactor† =
      (Z.toContinuousLinearMap.modulus ^ (p - 2)) ∘L (Z.toContinuousLinearMap†) := by
    have hsplit : Z.toContinuousLinearMap.modulus ^ (p - 1) =
        (Z.toContinuousLinearMap.modulus ^ (p - 2)) ∘L Z.toContinuousLinearMap.modulus := by
      have hp2_nn : 0 ≤ p - 2 := sub_nonneg.mpr hp2
      have hadd := ContinuousLinearMap.rpow_add_of_nonneg Z.toContinuousLinearMap.modulus_nonneg
        hp2_nn zero_le_one
      rw [CFC.rpow_one (ha := Z.toContinuousLinearMap.modulus_nonneg)] at hadd
      rw [← hadd]
      congr 1; ring
    rw [hsplit, ContinuousLinearMap.comp_assoc,
      Z.toContinuousLinearMap.modulus_comp_adjoint_polarFactor]
  rw [hmod_fact]

/-- **Symmetry of `[Z, I]_2 = [I, Z]_2 = 0` for every trace-zero operator at `p = 2`:**
on a finite-dimensional complex Hilbert space `H`, every operator `Z ∈ B_2(H)` with
`tr(Z) = 0` satisfies `[Z, I]_2 = 0`, `[I, Z]_2 = 0`, and `[Z, I]_2 = [I, Z]_2`. This shows
that the unqualified "for any `p > 1`" non-symmetry claim in Section 4.1 cannot hold at `p = 2`
and explains why the repaired `3 × 3` counterexample requires `p ≠ 2`. -/
theorem matrix_semiInner_one_symm_of_trace_zero_two [FiniteDimensional ℂ H]
    (Z : SchattenEnd ℂ H 2 one_le_two)
    (htr : Z.toContinuousLinearMap.operatorTrace = 0) :
    semiInner Z (one H 2 one_le_two) = 0 ∧
      semiInner (one H 2 one_le_two) Z = 0 ∧
      semiInner Z (one H 2 one_le_two) = semiInner (one H 2 one_le_two) Z := by
  have hZI : semiInner Z (one H 2 one_le_two) = 0 := by
    rw [semiInner_one_right one_lt_two Z, htr, mul_zero]
  have hmem_tc : ∀ T : H →L[ℂ] H,
      T ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    intro T
    rw [← OperatorIdealFamily.schatten_one]
    exact mem_schatten_of_finiteRank 1 le_rfl inferInstance
  have htr_adj : (Z.toContinuousLinearMap†).operatorTrace = 0 := by
    have hbasis := (stdOrthonormalBasis ℂ H).toHilbertBasis
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      (hmem_tc (Z.toContinuousLinearMap†)) hbasis, tsum_fintype]
    have htr_sum :
        (∑ i, inner ℂ (hbasis i) (Z.toContinuousLinearMap (hbasis i))) = 0 := by
      have h := ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
        (hmem_tc Z.toContinuousLinearMap) hbasis
      rw [tsum_fintype, htr] at h
      exact h
    have hterm : ∀ i,
        inner ℂ (hbasis i) ((Z.toContinuousLinearMap†) (hbasis i)) =
          starRingEnd ℂ (inner ℂ (hbasis i) (Z.toContinuousLinearMap (hbasis i))) := by
      intro i
      rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
    simp_rw [hterm]
    rw [← map_sum, htr_sum, map_zero]
  have hIZ : semiInner (one H 2 one_le_two) Z = 0 := by
    rw [semiInner_two_eq_hilbertSchmidtInner, ← ContinuousLinearMap.operatorTrace_adjoint_comp,
      toContinuousLinearMap_one, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id,
      htr_adj]
  exact ⟨hZI, hIZ, hZI.trans hIZ.symm⟩

end Subsection41SemiAngles

end Papers.arxiv_2512_00227
