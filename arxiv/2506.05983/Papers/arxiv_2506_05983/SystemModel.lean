module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Capacity of
   MIMO Systems Aided by Microwave Linear Analog Computers (MiLACs)", arXiv:2506.05983 (v1),
   https://arxiv.org/abs/2506.05983v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MiLAC-Aided MIMO System Model, Admittance and Scattering Representations

Formalizes Sections II, III, and IV-A of Matteo Nerini and Bruno Clerckx,
*Capacity of MIMO Systems Aided by Microwave Linear Analog Computers (MiLACs)*
(`arXiv:2506.05983v1`).

## Main declarations

- `isLosslessReciprocalAdmittance`, `isLosslessReciprocalAdmittance_iff_conjTranspose_and_isSymm`,
  `admittanceOfComponents`, `isLosslessReciprocalAdmittance_admittanceOfComponents`:
  lossless and reciprocal multiport admittance matrices $\mathbf{Y} = j\mathbf{B}$ with
  $\mathbf{B} = \mathbf{B}^T \in \mathbb{R}^{N \times N}$ and circuit component synthesis.
- `isLosslessReciprocalScattering`, `scatteringOfAdmittance`, `admittanceOfScattering`,
  `isLosslessReciprocalScattering_scatteringOfAdmittance`,
  `isLosslessReciprocalAdmittance_admittanceOfScattering`:
  unitary symmetric scattering parameter representation $\boldsymbol{\Theta}$ and its inverse
  Cayley transform with reference admittance $Y_0 > 0$.
- `txPrecoderOfAdmittance`, `rxCombinerOfAdmittance`, `txPrecoderOfScattering`,
  `rxCombinerOfScattering`, `txPrecoderOfAdmittance_eq_ofScattering`,
  `rxCombinerOfAdmittance_eq_ofScattering`:
  beamforming matrices $\mathbf{F}$ and $\mathbf{G}$ induced by transmitter and receiver MiLACs.
- `milacEndToEndOutput`, `achievableRate`, `achievableRate_eq_row_col`,
  `achievableRate_eq_normalized_row`, `IsPowerAllocation`, `IsFeasibleAdmittanceDesign`,
  `IsFeasibleScatteringDesign`:
  end-to-end baseband MIMO model, per-stream interference-as-noise rate, row-norm invariance,
  and feasible design predicates.

## Source correspondence

Anchored to `main.tex` (`arXiv:2506.05983v1`):
- Section II, Eqs. (1)–(12): `milacEndToEndOutput`,
  `txPrecoderOfAdmittance`, `rxCombinerOfAdmittance`, `admittanceOfComponents`,
  `isLosslessReciprocalAdmittance`.
- Section III, Eqs. (13)–(21): `achievableRate`,
  `achievableRate_eq_row_col`, `achievableRate_eq_normalized_row`, `IsPowerAllocation`,
  `IsFeasibleAdmittanceDesign`.
- Section IV-A, Eqs. (22)–(41): `scatteringOfAdmittance`,
  `admittanceOfScattering`, `isLosslessReciprocalScattering`, `txPrecoderOfScattering`,
  `rxCombinerOfScattering`, `txPrecoderOfAdmittance_eq_ofScattering`,
  `rxCombinerOfAdmittance_eq_ofScattering`, `IsFeasibleScatteringDesign`.

## References

- Matteo Nerini and Bruno Clerckx, *Capacity of MIMO Systems Aided by Microwave Linear Analog
  Computers (MiLACs)*, `arXiv:2506.05983v1` (2025).
-/

public section

open scoped BigOperators Matrix ComplexConjugate

namespace Papers.arxiv_2506_05983

/-! ### Lossless and Reciprocal Admittance and Scattering Matrices -/

section NetworkRepresentations

/-- A multiport microwave admittance matrix `Y` is lossless and reciprocal if `Y = j • B` for a
real symmetric susceptance matrix `B`. -/
@[expose] def isLosslessReciprocalAdmittance {n : Type*} (Y : Matrix n n ℂ) : Prop :=
  ∃ B : Matrix n n ℝ, Y = Complex.I • B.map Complex.ofReal ∧ B.IsSymm

lemma isLosslessReciprocalAdmittance_def {n : Type*} (Y : Matrix n n ℂ) :
    isLosslessReciprocalAdmittance Y ↔
      ∃ B : Matrix n n ℝ, Y = Complex.I • B.map Complex.ofReal ∧ B.IsSymm :=
  Iff.rfl

/-- Characterization of lossless and reciprocal admittance matrices as skew-Hermitian and
complex-symmetric matrices (`Yᴴ = -Y` and `Y.IsSymm`). -/
theorem isLosslessReciprocalAdmittance_iff_conjTranspose_and_isSymm {n : Type*}
    (Y : Matrix n n ℂ) :
    isLosslessReciprocalAdmittance Y ↔ Yᴴ = -Y ∧ Y.IsSymm := by
  constructor
  · rintro ⟨B, rfl, hB⟩
    refine ⟨?_, ?_⟩
    · ext i k
      simp [Matrix.conjTranspose_apply, hB.apply i k]
    · ext i k
      simp [Matrix.transpose_apply, hB.apply i k]
  · rintro ⟨hH, hS⟩
    refine ⟨Y.map Complex.im, ?_, ?_⟩
    · ext i k
      have hconj : star (Y k i) = -Y i k := congr_fun (congr_fun hH i) k
      have hsym : Y i k = Y k i := hS.apply k i
      rw [← hsym] at hconj
      have hre : (Y i k).re = 0 := by
        have hre_eq := congr_arg Complex.re hconj
        simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre_eq
        linarith
      apply Complex.ext
      · simp [hre]
      · simp
    · ext i k
      simp [Matrix.transpose_apply, hS.apply i k]

/-- Admittance matrix synthesized from shunt admittances `Ycomp k k` to ground and series
admittances `Ycomp i k` (`i ≠ k`) between ports `i` and `k`. -/
@[expose] def admittanceOfComponents {n : Type*} [Fintype n] [DecidableEq n]
    (Ycomp : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun i k ↦ if i = k then ∑ m, Ycomp m k else -Ycomp i k

@[simp]
lemma admittanceOfComponents_apply {n : Type*} [Fintype n] [DecidableEq n]
    (Ycomp : Matrix n n ℂ) (i k : n) :
    admittanceOfComponents Ycomp i k = if i = k then ∑ m, Ycomp m k else -Ycomp i k := rfl

/-- Purely imaginary and symmetric component admittances `Ycomp i k = j * B_{i,k}` with
`B_{i,k} = B_{k,i} ∈ ℝ` produce a lossless and reciprocal admittance matrix. -/
theorem isLosslessReciprocalAdmittance_admittanceOfComponents {n : Type*} [Fintype n]
    [DecidableEq n] (Ycomp : Matrix n n ℂ)
    (hlossless : ∀ i k, (Ycomp i k).re = 0)
    (hrecip : ∀ i k, i ≠ k → Ycomp i k = Ycomp k i) :
    isLosslessReciprocalAdmittance (admittanceOfComponents Ycomp) := by
  rw [isLosslessReciprocalAdmittance_iff_conjTranspose_and_isSymm]
  refine ⟨?_, ?_⟩
  · ext i k
    simp only [Matrix.conjTranspose_apply, admittanceOfComponents_apply, Matrix.neg_apply]
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte, star_sum, Complex.star_def]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      apply Complex.ext <;> simp [hlossless m i]
    · have hki : k ≠ i := Ne.symm hik
      simp only [hik, hki, ↓reduceIte, Complex.star_def]
      rw [hrecip k i hki]
      apply Complex.ext <;> simp [hlossless i k]
  · ext i k
    simp only [Matrix.transpose_apply, admittanceOfComponents_apply]
    by_cases hik : i = k
    · subst hik; simp
    · have hki : k ≠ i := Ne.symm hik
      simp only [hik, hki, ↓reduceIte]
      rw [hrecip k i hki]

/-- A multiport microwave scattering matrix `Θ` is lossless and reciprocal if `Θ` is unitary and
complex-symmetric. -/
@[expose] def isLosslessReciprocalScattering {n : Type*} [Fintype n] [DecidableEq n]
    (Θ : Matrix n n ℂ) : Prop :=
  Θ ∈ Matrix.unitaryGroup n ℂ ∧ Θ.IsSymm

lemma isLosslessReciprocalScattering_def {n : Type*} [Fintype n] [DecidableEq n]
    (Θ : Matrix n n ℂ) :
    isLosslessReciprocalScattering Θ ↔ Θ ∈ Matrix.unitaryGroup n ℂ ∧ Θ.IsSymm :=
  Iff.rfl

/-- Characterization of lossless and reciprocal scattering matrices via `Θᴴ * Θ = 1` and
`Θ.IsSymm`. -/
theorem isLosslessReciprocalScattering_iff {n : Type*} [Fintype n] [DecidableEq n]
    (Θ : Matrix n n ℂ) :
    isLosslessReciprocalScattering Θ ↔ Θᴴ * Θ = 1 ∧ Θ.IsSymm := by
  rw [isLosslessReciprocalScattering_def, Matrix.mem_unitaryGroup_iff']
  rfl

/-- For any positive reference admittance `Y₀ > 0` and lossless reciprocal admittance matrix `Y`,
the matrix `Y₀ • 1 + Y` is nonsingular (`det ≠ 0`). -/
theorem det_smul_one_add_ne_zero_of_isLosslessReciprocal {n : Type*} [Fintype n] [DecidableEq n]
    {Y₀ : ℝ} (hY₀ : 0 < Y₀) {Y : Matrix n n ℂ} (hY : isLosslessReciprocalAdmittance Y) :
    ((Y₀ : ℂ) • (1 : Matrix n n ℂ) + Y).det ≠ 0 := by
  obtain ⟨B, rfl, hB⟩ := hY
  set Bc : Matrix n n ℂ := B.map Complex.ofReal
  let A : Matrix n n ℂ := (Y₀ : ℂ) • (1 : Matrix n n ℂ) + Complex.I • Bc
  have hBcH : Bcᴴ = Bc := by
    ext i k
    simp [Bc, Matrix.conjTranspose_apply, hB.apply i k]
  have hAH : Aᴴ = (Y₀ : ℂ) • (1 : Matrix n n ℂ) - Complex.I • Bc := by
    simp [A, hBcH, sub_eq_add_neg, add_comm]
  have hprod : Aᴴ * A = ((Y₀ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) + Bcᴴ * Bc := by
    rw [hBcH]
    ext i k
    simp only [hAH, A, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Complex.ofReal_pow]
    have hterm : ∀ x : n,
        ((Y₀ : ℂ) * (if i = x then 1 else 0) - Complex.I * Bc i x) *
          ((Y₀ : ℂ) * (if x = k then 1 else 0) + Complex.I * Bc x k) =
        (Y₀ : ℂ) ^ 2 * ((if i = x then 1 else 0) * (if x = k then 1 else 0)) +
          (Y₀ : ℂ) * Complex.I *
            ((if i = x then 1 else 0) * Bc x k - Bc i x * (if x = k then 1 else 0)) +
          Bc i x * Bc x k := by
      intro x
      have hI : Complex.I * Complex.I = (-1 : ℂ) := Complex.I_mul_I
      calc
        ((Y₀ : ℂ) * (if i = x then 1 else 0) - Complex.I * Bc i x) *
            ((Y₀ : ℂ) * (if x = k then 1 else 0) + Complex.I * Bc x k) =
          (Y₀ : ℂ) ^ 2 * ((if i = x then 1 else 0) * (if x = k then 1 else 0)) +
            (Y₀ : ℂ) * Complex.I *
              ((if i = x then 1 else 0) * Bc x k - Bc i x * (if x = k then 1 else 0)) -
            (Complex.I * Complex.I) * (Bc i x * Bc x k) := by ring
        _ = _ := by rw [hI]; ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hdiag : ∑ x : n, (if i = x then (1 : ℂ) else 0) * (if x = k then 1 else 0) =
        if i = k then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · by_cases hik : i = k <;> simp [hik]
      · intro x _ hxi; simp [Ne.symm hxi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hcross1 : ∑ x : n, (if i = x then (1 : ℂ) else 0) * Bc x k = Bc i k := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hxi; simp [Ne.symm hxi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hcross2 : ∑ x : n, Bc i x * (if x = k then (1 : ℂ) else 0) = Bc i k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro x _ hxk; simp [hxk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hdiag, hcross1, hcross2]
    ring
  intro hdet
  have hvec : ∃ v : n → ℂ, v ≠ 0 ∧ A *ᵥ v = 0 := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨v, hv0, hAv⟩ := hvec
  have hquad : star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) = 0 := by
    rw [← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_zero, dotProduct_zero]
  have hre : Complex.re (star v ⬝ᵥ ((Aᴴ * A) *ᵥ v)) =
      Y₀ ^ 2 * (∑ i : n, Complex.normSq (v i)) +
        ∑ i : n, Complex.normSq ((Bc *ᵥ v) i) := by
    rw [hprod, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    congr 1
    · simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, mul_one, Pi.star_apply]
        have hcs : star (v i) * (((Y₀ ^ 2 : ℝ) : ℂ) * v i) =
            ((Y₀ ^ 2 : ℝ) : ℂ) * (star (v i) * v i) := by ring
        rw [hcs, Complex.star_def, Complex.conj_mul']
        simp [Complex.normSq_eq_norm_sq, sq]
      · intro j _ hji
        simp [Ne.symm hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · have hBcv : star v ⬝ᵥ ((Bcᴴ * Bc) *ᵥ v) = star (Bc *ᵥ v) ⬝ᵥ (Bc *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
          star_star]
      rw [hBcv]
      simp only [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
      simp [Complex.normSq_eq_norm_sq, sq]
  have hsum_pos : 0 < ∑ i : n, Complex.normSq (v i) := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
    exact Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
  have hsum2_nonneg : 0 ≤ ∑ i : n, Complex.normSq ((Bc *ᵥ v) i) :=
    Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _
  have hpos_val : 0 < Y₀ ^ 2 * (∑ i : n, Complex.normSq (v i)) +
      ∑ i : n, Complex.normSq ((Bc *ᵥ v) i) := by
    have := mul_pos (sq_pos_of_pos hY₀) hsum_pos
    linarith
  rw [hquad, Complex.zero_re] at hre
  linarith

/-- Scattering parameter matrix `Θ = (Y₀ • 1 + Y)⁻¹ * (Y₀ • 1 - Y)` associated with an
admittance matrix `Y` and reference admittance `Y₀`. -/
@[expose] noncomputable def scatteringOfAdmittance {n : Type*} [Fintype n] [DecidableEq n]
    (Y₀ : ℝ) (Y : Matrix n n ℂ) : Matrix n n ℂ :=
  ((Y₀ : ℂ) • (1 : Matrix n n ℂ) + Y)⁻¹ * ((Y₀ : ℂ) • (1 : Matrix n n ℂ) - Y)

lemma scatteringOfAdmittance_def {n : Type*} [Fintype n] [DecidableEq n]
    (Y₀ : ℝ) (Y : Matrix n n ℂ) :
    scatteringOfAdmittance Y₀ Y =
      ((Y₀ : ℂ) • (1 : Matrix n n ℂ) + Y)⁻¹ * ((Y₀ : ℂ) • (1 : Matrix n n ℂ) - Y) := rfl

/-- Admittance matrix `Y = Y₀ • (2 • (Θ + 1)⁻¹ - 1)` reconstructed from a scattering matrix `Θ`
and reference admittance `Y₀`. -/
@[expose] noncomputable def admittanceOfScattering {n : Type*} [Fintype n] [DecidableEq n]
    (Y₀ : ℝ) (Θ : Matrix n n ℂ) : Matrix n n ℂ :=
  (Y₀ : ℂ) • ((2 : ℂ) • (Θ + 1)⁻¹ - 1)

lemma admittanceOfScattering_def {n : Type*} [Fintype n] [DecidableEq n]
    (Y₀ : ℝ) (Θ : Matrix n n ℂ) :
    admittanceOfScattering Y₀ Θ = (Y₀ : ℂ) • ((2 : ℂ) • (Θ + 1)⁻¹ - 1) := rfl

/-- Equivalent form `Θ = 2 Y₀ (Y₀ I + Y)⁻¹ - I` of the admittance-to-scattering transform. -/
theorem scatteringOfAdmittance_eq_two_mul_inv_sub_one {n : Type*} [Fintype n] [DecidableEq n]
    {Y₀ : ℝ} {Y : Matrix n n ℂ}
    (hdet : ((Y₀ : ℂ) • (1 : Matrix n n ℂ) + Y).det ≠ 0) :
    scatteringOfAdmittance Y₀ Y =
      (2 * (Y₀ : ℂ)) • ((Y₀ : ℂ) • (1 : Matrix n n ℂ) + Y)⁻¹ - 1 := by
  let M : Matrix n n ℂ := (Y₀ : ℂ) • (1 : Matrix n n ℂ) + Y
  have hM : IsUnit M.det := Ne.isUnit hdet
  have hsplit : (Y₀ : ℂ) • (1 : Matrix n n ℂ) - Y = (2 * (Y₀ : ℂ)) • (1 : Matrix n n ℂ) - M := by
    simp only [M]
    ext i k
    simp [two_mul]
    ring
  rw [scatteringOfAdmittance_def]
  change M⁻¹ * ((Y₀ : ℂ) • (1 : Matrix n n ℂ) - Y) = (2 * (Y₀ : ℂ)) • M⁻¹ - 1
  rw [hsplit, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.nonsing_inv_mul M hM]

/-- Inverse relation `(Y / Y₀ + I)⁻¹ = (1 / 2) • (Θ + I)` relating the normalized admittance
resolvent to the scattering matrix. -/
theorem inv_inv_smul_add_one_eq_half_add_one {n : Type*} [Fintype n] [DecidableEq n]
    {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0) {Y : Matrix n n ℂ}
    (hdet : ((Y₀ : ℂ) • (1 : Matrix n n ℂ) + Y).det ≠ 0) :
    (((Y₀ : ℂ)⁻¹ • Y + 1)⁻¹) = ((1 / 2 : ℂ)) • (scatteringOfAdmittance Y₀ Y + 1) := by
  have hY₀c : (Y₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY₀
  let M : Matrix n n ℂ := (Y₀ : ℂ) • (1 : Matrix n n ℂ) + Y
  have hM : IsUnit M.det := Ne.isUnit hdet
  have hΘ : scatteringOfAdmittance Y₀ Y + 1 = (2 * (Y₀ : ℂ)) • M⁻¹ := by
    rw [scatteringOfAdmittance_eq_two_mul_inv_sub_one hdet, sub_add_cancel]
  rw [hΘ, smul_smul]
  have hcoeff : (1 / 2 : ℂ) * (2 * (Y₀ : ℂ)) = (Y₀ : ℂ) := by field_simp
  rw [hcoeff]
  have hrel : (Y₀ : ℂ)⁻¹ • Y + 1 = (Y₀ : ℂ)⁻¹ • M := by
    simp only [M, smul_add, smul_smul, inv_mul_cancel₀ hY₀c, one_smul, add_comm]
  rw [hrel]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hY₀c, one_smul,
    Matrix.mul_nonsing_inv M hM]

/-- The matrix `Θ + 1` is nonsingular whenever `Θ = scatteringOfAdmittance Y₀ Y` with `Y₀ ≠ 0`
and `det (Y₀ I + Y) ≠ 0`. -/
theorem det_scatteringOfAdmittance_add_one_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0) {Y : Matrix n n ℂ}
    (hdet : ((Y₀ : ℂ) • (1 : Matrix n n ℂ) + Y).det ≠ 0) :
    (scatteringOfAdmittance Y₀ Y + 1).det ≠ 0 := by
  have hY₀c : (Y₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY₀
  let M : Matrix n n ℂ := (Y₀ : ℂ) • (1 : Matrix n n ℂ) + Y
  have hM : IsUnit M.det := Ne.isUnit hdet
  rw [scatteringOfAdmittance_eq_two_mul_inv_sub_one hdet, sub_add_cancel, Matrix.det_smul,
    Matrix.det_nonsing_inv]
  have h2Y₀ : (2 * (Y₀ : ℂ)) ^ Fintype.card n ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero hY₀c)
  exact mul_ne_zero h2Y₀ hM.ringInverse.ne_zero

/-- Left-inverse property `admittanceOfScattering Y₀ (scatteringOfAdmittance Y₀ Y) = Y`. -/
theorem admittanceOfScattering_scatteringOfAdmittance {n : Type*} [Fintype n] [DecidableEq n]
    {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0) {Y : Matrix n n ℂ}
    (hdet : ((Y₀ : ℂ) • (1 : Matrix n n ℂ) + Y).det ≠ 0) :
    admittanceOfScattering Y₀ (scatteringOfAdmittance Y₀ Y) = Y := by
  have hY₀c : (Y₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY₀
  let M : Matrix n n ℂ := (Y₀ : ℂ) • (1 : Matrix n n ℂ) + Y
  have hM : IsUnit M.det := Ne.isUnit hdet
  have hΘ : scatteringOfAdmittance Y₀ Y + 1 = (2 * (Y₀ : ℂ)) • M⁻¹ := by
    rw [scatteringOfAdmittance_eq_two_mul_inv_sub_one hdet, sub_add_cancel]
  have hinv : ((2 * (Y₀ : ℂ)) • M⁻¹)⁻¹ = (2 * (Y₀ : ℂ))⁻¹ • M := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero hY₀c), one_smul, Matrix.nonsing_inv_mul M hM]
  rw [admittanceOfScattering_def, hΘ, hinv, smul_smul]
  have hcoeff : (2 : ℂ) * (2 * (Y₀ : ℂ))⁻¹ = (Y₀ : ℂ)⁻¹ := by field_simp
  rw [hcoeff, smul_sub, smul_smul, mul_inv_cancel₀ hY₀c, one_smul]
  simp [M]

/-- Right-inverse property `scatteringOfAdmittance Y₀ (admittanceOfScattering Y₀ Θ) = Θ` whenever
`Y₀ ≠ 0` and `det (Θ + 1) ≠ 0`. -/
theorem scatteringOfAdmittance_admittanceOfScattering {n : Type*} [Fintype n] [DecidableEq n]
    {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0) {Θ : Matrix n n ℂ}
    (hdet : (Θ + 1).det ≠ 0) :
    scatteringOfAdmittance Y₀ (admittanceOfScattering Y₀ Θ) = Θ := by
  have hY₀c : (Y₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY₀
  have hΘ1 : IsUnit (Θ + 1).det := Ne.isUnit hdet
  have hsum : (Y₀ : ℂ) • (1 : Matrix n n ℂ) + admittanceOfScattering Y₀ Θ =
      (2 * (Y₀ : ℂ)) • (Θ + 1)⁻¹ := by
    rw [admittanceOfScattering_def]
    ext i k
    simp
    ring
  have hsum_inv : ((2 * (Y₀ : ℂ)) • (Θ + 1)⁻¹)⁻¹ = (2 * (Y₀ : ℂ))⁻¹ • (Θ + 1) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero hY₀c), one_smul,
      Matrix.nonsing_inv_mul (Θ + 1) hΘ1]
  have hsum_det : ((Y₀ : ℂ) • (1 : Matrix n n ℂ) + admittanceOfScattering Y₀ Θ).det ≠ 0 := by
    rw [hsum, Matrix.det_smul, Matrix.det_nonsing_inv]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hY₀c)) hΘ1.ringInverse.ne_zero
  rw [scatteringOfAdmittance_eq_two_mul_inv_sub_one hsum_det, hsum, hsum_inv, smul_smul]
  have hcoeff : (2 * (Y₀ : ℂ)) * (2 * (Y₀ : ℂ))⁻¹ = 1 :=
    mul_inv_cancel₀ (mul_ne_zero two_ne_zero hY₀c)
  rw [hcoeff, one_smul, add_sub_cancel_right]

/-- A lossless and reciprocal admittance matrix `Y` with `Y₀ > 0` induces a unitary and
complex-symmetric scattering matrix `scatteringOfAdmittance Y₀ Y`. -/
theorem isLosslessReciprocalScattering_scatteringOfAdmittance {n : Type*} [Fintype n]
    [DecidableEq n] {Y₀ : ℝ} (hY₀ : 0 < Y₀) {Y : Matrix n n ℂ}
    (hY : isLosslessReciprocalAdmittance Y) :
    isLosslessReciprocalScattering (scatteringOfAdmittance Y₀ Y) := by
  have hdet := det_smul_one_add_ne_zero_of_isLosslessReciprocal hY₀ hY
  rw [isLosslessReciprocalAdmittance_iff_conjTranspose_and_isSymm] at hY
  obtain ⟨hYH, hYS⟩ := hY
  let M : Matrix n n ℂ := (Y₀ : ℂ) • (1 : Matrix n n ℂ) + Y
  let N : Matrix n n ℂ := (Y₀ : ℂ) • (1 : Matrix n n ℂ) - Y
  have hM : IsUnit M.det := Ne.isUnit hdet
  have hMH : Mᴴ = N := by
    simp only [M, N, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, hYH, sub_eq_add_neg]
  have hNH : Nᴴ = M := by
    simp only [M, N, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, hYH, sub_neg_eq_add]
  have hcomm : M * N = N * M := by
    have h1 :
        M * N = ((Y₀ : ℂ) • (1 : Matrix n n ℂ)) * ((Y₀ : ℂ) • (1 : Matrix n n ℂ)) - Y * Y := by
      simp only [M, N, Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        smul_add, Matrix.one_mul, Matrix.mul_one]
      abel
    have h2 :
        N * M = ((Y₀ : ℂ) • (1 : Matrix n n ℂ)) * ((Y₀ : ℂ) • (1 : Matrix n n ℂ)) - Y * Y := by
      simp only [M, N, Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        smul_sub, Matrix.one_mul, Matrix.mul_one]
      abel
    rw [h1, h2]
  have hMT : Mᵀ = M := by
    simp only [M, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hYS.eq]
  have hNT : Nᵀ = N := by
    simp only [N, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hYS.eq]
  have hN : IsUnit N.det := by
    rw [← hMH, Matrix.det_conjTranspose]
    exact hM.star
  have hinv_comm : M⁻¹ * N = N * M⁻¹ := by
    calc
      M⁻¹ * N = M⁻¹ * (N * (M * M⁻¹)) := by rw [Matrix.mul_nonsing_inv M hM, Matrix.mul_one]
      _ = M⁻¹ * ((N * M) * M⁻¹) := by rw [Matrix.mul_assoc]
      _ = M⁻¹ * ((M * N) * M⁻¹) := by rw [hcomm]
      _ = (M⁻¹ * M) * (N * M⁻¹) := by simp [Matrix.mul_assoc]
      _ = N * M⁻¹ := by rw [Matrix.nonsing_inv_mul M hM, Matrix.one_mul]
  rw [isLosslessReciprocalScattering_iff]
  refine ⟨?_, ?_⟩
  · rw [scatteringOfAdmittance_def]
    change (M⁻¹ * N)ᴴ * (M⁻¹ * N) = 1
    rw [Matrix.conjTranspose_mul, hNH, Matrix.conjTranspose_nonsing_inv, hMH]
    calc
      M * N⁻¹ * (M⁻¹ * N) = M * (N⁻¹ * (M⁻¹ * N)) := by rw [Matrix.mul_assoc]
      _ = M * (N⁻¹ * (N * M⁻¹)) := by rw [hinv_comm]
      _ = M * ((N⁻¹ * N) * M⁻¹) := by rw [Matrix.mul_assoc]
      _ = M * M⁻¹ := by rw [Matrix.nonsing_inv_mul N hN, Matrix.one_mul]
      _ = 1 := Matrix.mul_nonsing_inv M hM
  · rw [Matrix.IsSymm, scatteringOfAdmittance_def]
    change (M⁻¹ * N)ᵀ = M⁻¹ * N
    rw [Matrix.transpose_mul, hNT, Matrix.transpose_nonsing_inv, hMT, hinv_comm]

/-- Conversely, a unitary symmetric scattering matrix `Θ` with `det (Θ + 1) ≠ 0` yields a lossless
and reciprocal admittance matrix `admittanceOfScattering Y₀ Θ`. -/
theorem isLosslessReciprocalAdmittance_admittanceOfScattering {n : Type*} [Fintype n]
    [DecidableEq n] (Y₀ : ℝ) {Θ : Matrix n n ℂ}
    (hΘ : isLosslessReciprocalScattering Θ) (hdet : (Θ + 1).det ≠ 0) :
    isLosslessReciprocalAdmittance (admittanceOfScattering Y₀ Θ) := by
  rw [isLosslessReciprocalScattering_iff] at hΘ
  obtain ⟨hΘU, hΘS⟩ := hΘ
  have hΘ1 : IsUnit (Θ + 1).det := Ne.isUnit hdet
  rw [isLosslessReciprocalAdmittance_iff_conjTranspose_and_isSymm]
  refine ⟨?_, ?_⟩
  · rw [admittanceOfScattering_def, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one]
    have hstar2 : star (2 : ℂ) = 2 := by norm_num
    rw [hstar2, ← smul_neg]
    congr 1
    have hkey : (Θᴴ + 1)⁻¹ = Θ * (Θ + 1)⁻¹ := by
      apply Matrix.inv_eq_right_inv
      calc
        (Θᴴ + 1) * (Θ * (Θ + 1)⁻¹) = (Θᴴ * Θ + Θ) * (Θ + 1)⁻¹ := by
          noncomm_ring
        _ = (1 + Θ) * (Θ + 1)⁻¹ := by rw [hΘU]
        _ = (Θ + 1) * (Θ + 1)⁻¹ := by rw [add_comm]
        _ = 1 := Matrix.mul_nonsing_inv (Θ + 1) hΘ1
    rw [hkey]
    have hΘeq : Θ = (Θ + 1) - 1 := (add_sub_cancel_right Θ 1).symm
    calc
      (2 : ℂ) • (Θ * (Θ + 1)⁻¹) - 1 =
          (2 : ℂ) • (((Θ + 1) - 1) * (Θ + 1)⁻¹) - 1 := by nth_rw 1 [hΘeq]
      _ = (2 : ℂ) • ((Θ + 1) * (Θ + 1)⁻¹ - (Θ + 1)⁻¹) - 1 := by rw [Matrix.sub_mul, Matrix.one_mul]
      _ = (2 : ℂ) • (1 - (Θ + 1)⁻¹) - 1 := by rw [Matrix.mul_nonsing_inv (Θ + 1) hΘ1]
      _ = -((2 : ℂ) • (Θ + 1)⁻¹ - 1) := by
          ext i k
          simp [two_mul]
          ring
  · rw [Matrix.IsSymm, admittanceOfScattering_def, Matrix.transpose_smul, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_nonsing_inv,
      Matrix.transpose_add, Matrix.transpose_one, hΘS.eq]

end NetworkRepresentations

/-! ### Transmitter Precoder, Receiver Combiner, End-to-End Model, and Achievable Rate -/

section MimoModel

/-- Precoding matrix `F ∈ ℂ^{N_T × N_S}` implemented by a transmitter MiLAC with admittance matrix
`YF ∈ ℂ^{(N_S + N_T) × (N_S + N_T)}` and reference admittance `Y₀`. -/
@[expose] noncomputable def txPrecoderOfAdmittance {N_S N_T : ℕ} (Y₀ : ℝ)
    (YF : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ) : Matrix (Fin N_T) (Fin N_S) ℂ :=
  (((Y₀ : ℂ)⁻¹ • YF + 1)⁻¹).toBlocks₂₁

lemma txPrecoderOfAdmittance_def {N_S N_T : ℕ} (Y₀ : ℝ)
    (YF : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ) :
    txPrecoderOfAdmittance Y₀ YF = (((Y₀ : ℂ)⁻¹ • YF + 1)⁻¹).toBlocks₂₁ := rfl

/-- Combining matrix `G ∈ ℂ^{N_S × N_R}` implemented by a receiver MiLAC with admittance matrix
`YG ∈ ℂ^{(N_R + N_S) × (N_R + N_S)}` and reference admittance `Y₀`. -/
@[expose] noncomputable def rxCombinerOfAdmittance {N_R N_S : ℕ} (Y₀ : ℝ)
    (YG : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ) : Matrix (Fin N_S) (Fin N_R) ℂ :=
  (((Y₀ : ℂ)⁻¹ • YG + 1)⁻¹).toBlocks₂₁

lemma rxCombinerOfAdmittance_def {N_R N_S : ℕ} (Y₀ : ℝ)
    (YG : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ) :
    rxCombinerOfAdmittance Y₀ YG = (((Y₀ : ℂ)⁻¹ • YG + 1)⁻¹).toBlocks₂₁ := rfl

/-- Precoding matrix `F = (1/2) [Θ_F]_{N_S + N_T, N_S}` in terms of the transmitter MiLAC
scattering matrix `Θ_F`. -/
@[expose] noncomputable def txPrecoderOfScattering {N_S N_T : ℕ}
    (ΘF : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ) : Matrix (Fin N_T) (Fin N_S) ℂ :=
  ((1 / 2 : ℂ)) • ΘF.toBlocks₂₁

lemma txPrecoderOfScattering_def {N_S N_T : ℕ}
    (ΘF : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ) :
    txPrecoderOfScattering ΘF = ((1 / 2 : ℂ)) • ΘF.toBlocks₂₁ := rfl

/-- Combining matrix `G = (1/2) [Θ_G]_{N_R + N_S, N_R}` in terms of the receiver MiLAC
scattering matrix `Θ_G`. -/
@[expose] noncomputable def rxCombinerOfScattering {N_R N_S : ℕ}
    (ΘG : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ) : Matrix (Fin N_S) (Fin N_R) ℂ :=
  ((1 / 2 : ℂ)) • ΘG.toBlocks₂₁

lemma rxCombinerOfScattering_def {N_R N_S : ℕ}
    (ΘG : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ) :
    rxCombinerOfScattering ΘG = ((1 / 2 : ℂ)) • ΘG.toBlocks₂₁ := rfl

/-- Equivalence between admittance-domain and scattering-domain transmitter precoders. -/
theorem txPrecoderOfAdmittance_eq_ofScattering {N_S N_T : ℕ} {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    {YF : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ}
    (hdet : ((Y₀ : ℂ) • (1 : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ) + YF).det ≠ 0) :
    txPrecoderOfAdmittance Y₀ YF =
      txPrecoderOfScattering (scatteringOfAdmittance Y₀ YF) := by
  rw [txPrecoderOfAdmittance, inv_inv_smul_add_one_eq_half_add_one hY₀ hdet,
    txPrecoderOfScattering]
  ext i s
  simp [Matrix.toBlocks₂₁]

/-- Equivalence between admittance-domain and scattering-domain receiver combiners. -/
theorem rxCombinerOfAdmittance_eq_ofScattering {N_R N_S : ℕ} {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    {YG : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ}
    (hdet : ((Y₀ : ℂ) • (1 : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ) + YG).det ≠ 0) :
    rxCombinerOfAdmittance Y₀ YG =
      rxCombinerOfScattering (scatteringOfAdmittance Y₀ YG) := by
  rw [rxCombinerOfAdmittance, inv_inv_smul_add_one_eq_half_add_one hY₀ hdet,
    rxCombinerOfScattering]
  ext s r
  simp [Matrix.toBlocks₂₁]

/-- End-to-end baseband signal `z = √P_T G H F P^{1/2} s + G n` at the receiving RF chains. -/
@[expose] noncomputable def milacEndToEndOutput {N_R N_T N_S : ℕ}
    (H : Matrix (Fin N_R) (Fin N_T) ℂ) (F : Matrix (Fin N_T) (Fin N_S) ℂ)
    (G : Matrix (Fin N_S) (Fin N_R) ℂ) (p : Fin N_S → ℝ) (P_T : ℝ)
    (s : Fin N_S → ℂ) (n : Fin N_R → ℂ) : Fin N_S → ℂ :=
  ((Real.sqrt P_T : ℂ) • (G * H * F * Matrix.diagonal fun k ↦ (Real.sqrt (p k) : ℂ))) *ᵥ s +
    G *ᵥ n

/-- Achievable sum rate `R` (in bits/s/Hz) of the MiLAC-aided MIMO system treating inter-stream
interference as noise. -/
@[expose] noncomputable def achievableRate {N_R N_T N_S : ℕ}
    (H : Matrix (Fin N_R) (Fin N_T) ℂ) (F : Matrix (Fin N_T) (Fin N_S) ℂ)
    (G : Matrix (Fin N_S) (Fin N_R) ℂ) (p : Fin N_S → ℝ) (P_T σsq : ℝ) : ℝ :=
  ∑ s : Fin N_S, Real.logb 2 (1 +
    (P_T * p s * Complex.normSq ((G * H * F) s s)) /
      (P_T * (∑ t ∈ Finset.univ.erase s, p t * Complex.normSq ((G * H * F) s t)) +
        (∑ r : Fin N_R, Complex.normSq (G s r)) * σsq))

/-- Row-column inner-product form of `achievableRate` (`[G H F]_{s,t} = g_s H f_t`). -/
theorem achievableRate_eq_row_col {N_R N_T N_S : ℕ}
    (H : Matrix (Fin N_R) (Fin N_T) ℂ) (F : Matrix (Fin N_T) (Fin N_S) ℂ)
    (G : Matrix (Fin N_S) (Fin N_R) ℂ) (p : Fin N_S → ℝ) (P_T σsq : ℝ) :
    achievableRate H F G p P_T σsq =
      ∑ s : Fin N_S, Real.logb 2 (1 +
        (P_T * p s * Complex.normSq (∑ r : Fin N_R, ∑ t' : Fin N_T, G s r * H r t' * F t' s)) /
          (P_T * (∑ t ∈ Finset.univ.erase s,
              p t * Complex.normSq (∑ r : Fin N_R, ∑ t' : Fin N_T, G s r * H r t' * F t' t)) +
            (∑ r : Fin N_R, Complex.normSq (G s r)) * σsq)) := by
  unfold achievableRate
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hentry : ∀ u : Fin N_S,
      (G * H * F) s u = ∑ r : Fin N_R, ∑ t' : Fin N_T, G s r * H r t' * F t' u := by
    intro u
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp only [hentry]

/-- Row-norm invariance of `achievableRate`: normalizing each combiner row `ĝ_s = g_s / ‖g_s‖`
leaves `R` unchanged. -/
theorem achievableRate_eq_normalized_row {N_R N_T N_S : ℕ}
    (H : Matrix (Fin N_R) (Fin N_T) ℂ) (F : Matrix (Fin N_T) (Fin N_S) ℂ)
    (G : Matrix (Fin N_S) (Fin N_R) ℂ) (p : Fin N_S → ℝ) (P_T σsq : ℝ) :
    let Ghat : Matrix (Fin N_S) (Fin N_R) ℂ :=
      Matrix.of fun s r ↦ G s r / (Real.sqrt (∑ r' : Fin N_R, Complex.normSq (G s r')) : ℂ)
    achievableRate H F G p P_T σsq =
      ∑ s : Fin N_S, Real.logb 2 (1 +
        (P_T * p s * Complex.normSq ((Ghat * H * F) s s)) /
          (P_T * (∑ t ∈ Finset.univ.erase s,
            p t * Complex.normSq ((Ghat * H * F) s t)) + σsq)) := by
  intro Ghat
  unfold achievableRate
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  set nsq : ℝ := ∑ r' : Fin N_R, Complex.normSq (G s r')
  have hnsq_nonneg : 0 ≤ nsq := Finset.sum_nonneg fun r' _ ↦ Complex.normSq_nonneg _
  have hGhat_row : ∀ u : Fin N_S,
      (Ghat * H * F) s u = (G * H * F) s u / (Real.sqrt nsq : ℂ) := by
    intro u
    simp only [Ghat, Matrix.mul_apply, Matrix.of_apply, div_mul_eq_mul_div,
      ← Finset.sum_div, nsq]
  have hnormSq_scale : ∀ u : Fin N_S,
      Complex.normSq ((Ghat * H * F) s u) = Complex.normSq ((G * H * F) s u) / nsq := by
    intro u
    rw [hGhat_row u, Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt hnsq_nonneg]
  by_cases hzero : nsq = 0
  · have hG_row_zero : ∀ r : Fin N_R, G s r = 0 := by
      intro r
      have hle : Complex.normSq (G s r) ≤ nsq :=
        Finset.single_le_sum (fun r' _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ r)
      have h0 : Complex.normSq (G s r) = 0 := le_antisymm (hzero ▸ hle) (Complex.normSq_nonneg _)
      exact Complex.normSq_eq_zero.mp h0
    have hGHF_zero : (G * H * F) s s = 0 := by
      simp [Matrix.mul_apply, hG_row_zero]
    simp [hzero, hGHF_zero, hnormSq_scale]
  · congr 2
    simp only [hnormSq_scale]
    have hnum : P_T * p s * (Complex.normSq ((G * H * F) s s) / nsq) =
        (P_T * p s * Complex.normSq ((G * H * F) s s)) / nsq := by ring
    have hden : P_T * (∑ t ∈ Finset.univ.erase s, p t * (Complex.normSq ((G * H * F) s t) / nsq)) +
        σsq = (P_T * (∑ t ∈ Finset.univ.erase s, p t * Complex.normSq ((G * H * F) s t)) +
          nsq * σsq) / nsq := by
      have hsum : ∑ t ∈ Finset.univ.erase s, p t * (Complex.normSq ((G * H * F) s t) / nsq) =
          (∑ t ∈ Finset.univ.erase s, p t * Complex.normSq ((G * H * F) s t)) / nsq := by
        simp only [← mul_div_assoc, ← Finset.sum_div]
      rw [hsum]
      field_simp [hzero]
    rw [hnum, hden, div_div_div_cancel_right₀ hzero]

/-- Valid normalized power allocation `p_1, …, p_{N_S}` satisfying `0 ≤ p_s` and `∑ p_s = 1`. -/
@[expose] def IsPowerAllocation {N_S : ℕ} (p : Fin N_S → ℝ) : Prop :=
  (∀ s : Fin N_S, 0 ≤ p s) ∧ ∑ s : Fin N_S, p s = 1

/-- Feasibility predicate for the original admittance-domain MiLAC rate maximization problem. -/
@[expose] def IsFeasibleAdmittanceDesign {N_R N_T N_S : ℕ} (Y₀ : ℝ)
    (YF : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ)
    (YG : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ)
    (p : Fin N_S → ℝ) : Prop :=
  isLosslessReciprocalAdmittance YF ∧ isLosslessReciprocalAdmittance YG ∧ IsPowerAllocation p ∧
    0 < Y₀

/-- Feasibility predicate for the scattering-domain MiLAC rate maximization problem. -/
@[expose] def IsFeasibleScatteringDesign {N_R N_T N_S : ℕ}
    (ΘF : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ)
    (ΘG : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ)
    (p : Fin N_S → ℝ) : Prop :=
  isLosslessReciprocalScattering ΘF ∧ isLosslessReciprocalScattering ΘG ∧ IsPowerAllocation p

/-- Every feasible admittance design maps to a feasible scattering design with identical precoder
and combiner matrices. -/
theorem feasibleScattering_of_admittance {N_R N_T N_S : ℕ} {Y₀ : ℝ}
    {YF : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ}
    {YG : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ}
    {p : Fin N_S → ℝ} (h : IsFeasibleAdmittanceDesign Y₀ YF YG p) :
    IsFeasibleScatteringDesign (scatteringOfAdmittance Y₀ YF) (scatteringOfAdmittance Y₀ YG) p ∧
      txPrecoderOfAdmittance Y₀ YF = txPrecoderOfScattering (scatteringOfAdmittance Y₀ YF) ∧
      rxCombinerOfAdmittance Y₀ YG = rxCombinerOfScattering (scatteringOfAdmittance Y₀ YG) := by
  obtain ⟨hYF, hYG, hp, hY₀⟩ := h
  have hdetF := det_smul_one_add_ne_zero_of_isLosslessReciprocal hY₀ hYF
  have hdetG := det_smul_one_add_ne_zero_of_isLosslessReciprocal hY₀ hYG
  exact ⟨⟨isLosslessReciprocalScattering_scatteringOfAdmittance hY₀ hYF,
      isLosslessReciprocalScattering_scatteringOfAdmittance hY₀ hYG, hp⟩,
    txPrecoderOfAdmittance_eq_ofScattering hY₀.ne' hdetF,
    rxCombinerOfAdmittance_eq_ofScattering hY₀.ne' hdetG⟩

/-- Any feasible scattering design with `det (Θ_F + 1) ≠ 0` and `det (Θ_G + 1) ≠ 0` yields a
feasible admittance design with identical precoder and combiner matrices. -/
theorem feasibleAdmittance_of_scattering {N_R N_T N_S : ℕ} {Y₀ : ℝ} (hY₀ : 0 < Y₀)
    {ΘF : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ}
    {ΘG : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ}
    {p : Fin N_S → ℝ} (h : IsFeasibleScatteringDesign ΘF ΘG p)
    (hdetF : (ΘF + 1).det ≠ 0) (hdetG : (ΘG + 1).det ≠ 0) :
    IsFeasibleAdmittanceDesign Y₀ (admittanceOfScattering Y₀ ΘF) (admittanceOfScattering Y₀ ΘG) p ∧
      txPrecoderOfAdmittance Y₀ (admittanceOfScattering Y₀ ΘF) = txPrecoderOfScattering ΘF ∧
      rxCombinerOfAdmittance Y₀ (admittanceOfScattering Y₀ ΘG) = rxCombinerOfScattering ΘG := by
  obtain ⟨hΘF, hΘG, hp⟩ := h
  have hYF := isLosslessReciprocalAdmittance_admittanceOfScattering Y₀ hΘF hdetF
  have hYG := isLosslessReciprocalAdmittance_admittanceOfScattering Y₀ hΘG hdetG
  have hdetYF := det_smul_one_add_ne_zero_of_isLosslessReciprocal hY₀ hYF
  have hdetYG := det_smul_one_add_ne_zero_of_isLosslessReciprocal hY₀ hYG
  refine ⟨⟨hYF, hYG, hp, hY₀⟩, ?_, ?_⟩
  · rw [txPrecoderOfAdmittance_eq_ofScattering hY₀.ne' hdetYF,
      scatteringOfAdmittance_admittanceOfScattering hY₀.ne' hdetF]
  · rw [rxCombinerOfAdmittance_eq_ofScattering hY₀.ne' hdetYG,
      scatteringOfAdmittance_admittanceOfScattering hY₀.ne' hdetG]

/-- Rectangular `N_R × N_T` diagonal matrix `Σ` placing singular values `σ_0, …, σ_{min(N_R,N_T)-1}`
on the main diagonal. -/
@[expose] noncomputable def rectDiagSigma {N_R N_T : ℕ} (σ : Fin (min N_R N_T) → ℝ) :
    Matrix (Fin N_R) (Fin N_T) ℂ :=
  Matrix.of fun r t ↦
    if h : r.1 = t.1 then (σ ⟨r.1, Nat.lt_min.2 ⟨r.2, h ▸ t.2⟩⟩ : ℂ) else 0

@[simp]
lemma rectDiagSigma_apply {N_R N_T : ℕ} (σ : Fin (min N_R N_T) → ℝ) (r : Fin N_R) (t : Fin N_T) :
    rectDiagSigma σ r t =
      if h : r.1 = t.1 then (σ ⟨r.1, Nat.lt_min.2 ⟨r.2, h ▸ t.2⟩⟩ : ℂ) else 0 := rfl

end MimoModel

end Papers.arxiv_2506_05983
