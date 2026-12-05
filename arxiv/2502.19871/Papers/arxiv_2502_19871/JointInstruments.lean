module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Carmeli, T. Heinosaari, A. Toigo,
   "Postponing the choice: advantage of deferred measurements in quantum information
   processing", arXiv:2502.19871 (v1), https://arxiv.org/abs/2502.19871v1, DOI:
   https://doi.org/10.1088/1367-2630/adf87c. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19871.Definitions
public import Papers.arxiv_2502_19871.JointCloners

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Joint Instruments and Weyl–Heisenberg Covariant Vector Measures

Formalization of the extremal joint instruments and Weyl–Heisenberg covariant vector measures from
Carmeli, Heinosaari, and Toigo, *Postponing the choice: advantage of deferred measurements in
quantum information processing* (`arXiv:2502.19871v1`).

## Main declarations

- Extremal joint instruments: `optJointInstrument`, `tildeJointInstrument`, `minusJointInstrument`,
  `cornerJointInstrument`, closed-form expansions, complete positivity, induced effects, total
  channels, boundary coincidence, and `Matrix.IsJointInstrument` theorems.
- Weyl–Heisenberg covariant vector measures: `optVectorMeasure`, `tildeVectorMeasure`,
  `minusVectorMeasure`, `cornerVectorMeasure`, positive semidefiniteness, trace normalization, and
  explicit `Matrix.weylCovariantInstrumentOfMeasure` identifications.

## Source correspondence

Corresponds to `CHT_postponing_choice.tex`:
- Section 3.1: `optJointInstrument`, `optJointInstrument_eq`,
  `isJointInstrument_optJointInstrument`, `isJointInstrument_optJointInstrument_of_boundary`.
- Section 4.2:
  `tildeJointInstrument`, `minusJointInstrument`, `cornerJointInstrument`, and their
  channel, effect, and joint-instrument theorems.
- Section 5 (`\label{sec:proof}`, vector measures): `optVectorMeasure`, `tildeVectorMeasure`,
  `minusVectorMeasure`, `cornerVectorMeasure`, and their covariance identifications.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2502_19871

/-! ### Extremal Joint Instruments and Weyl–Heisenberg Covariant Vector Measures -/

section JointInstrumentsAndMeasures

private lemma ofReal_smul_matrix {n m : Type*} (r : ℝ) (A : Matrix n m ℂ) :
    (r : ℂ) • A = r • A := by ext i j; simp [Complex.real_smul]

private lemma ell_two_eq {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hm : m₂ d ≤ r) (hr : r ≤ 1) :
    paramA 2 d r ^ 2 + paramB r ^ 2 + (2 / (d : ℝ)) * paramA 2 d r * paramB r = 1 := by
  have hell := paramA_sq_add_paramB_sq_add (by decide : 1 ≤ 2) hd
    (by simpa [m₂_def] using hm) hr
  rwa [show ((d : ℝ) ^ (2 : ℕ)) = (d : ℝ) ^ 2 by ring, Real.sqrt_sq (Nat.cast_nonneg d)] at hell

private lemma ell_two_mul_card {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hm : m₂ d ≤ r) (hr : r ≤ 1) :
    (d : ℂ) * ((paramA 2 d r : ℂ) ^ 2 + (paramB r : ℂ) ^ 2) +
      2 * (paramA 2 d r : ℂ) * (paramB r : ℂ) = (d : ℂ) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hR := congrArg (fun x : ℝ ↦ (d : ℂ) * (x : ℂ)) (ell_two_eq hd hm hr)
  push_cast at hR; field_simp [hd_ne] at hR; linear_combination hR

private lemma conj_one_add_flip_kronecker_one {n : Type*} [Fintype n] [DecidableEq n]
    (α β : ℂ) (ρ : Matrix n n ℂ) :
    (α • (1 : Matrix (n × n) (n × n) ℂ) + β • flipMatrix n) * (ρ ⊗ₖ (1 : Matrix n n ℂ)) *
        (α • (1 : Matrix (n × n) (n × n) ℂ) + β • flipMatrix n) =
      (α * α) • (ρ ⊗ₖ (1 : Matrix n n ℂ)) +
        (α * β) • ((ρ ⊗ₖ (1 : Matrix n n ℂ)) * flipMatrix n +
          flipMatrix n * (ρ ⊗ₖ (1 : Matrix n n ℂ))) +
        (β * β) • ((1 : Matrix n n ℂ) ⊗ₖ ρ) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, flipMatrix_kronecker_mul_flipMatrix ρ (1 : Matrix n n ℂ)]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma adjointMap_depolarizingMap_sharp {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) (r : ℝ) :
    (fun x ↦ Matrix.adjointMap (Matrix.depolarizingMap n r) (Q x)) =
      Matrix.uniformNoisyMeter Q r := by
  ext x i j
  rw [Matrix.adjointMap_depolarizingMap, Matrix.uniformNoisyMeter_eq_depolarizingMap_of_sharp hQ]

private lemma sharp_sandwich_eq {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) (x : X) (ρ : Matrix n n ℂ) :
    Q x * ρ * Q x = (ρ * Q x).trace • Q x := by
  classical
  obtain ⟨b, hb⟩ := (Matrix.isSharpPOVM_iff_exists_orthonormalBasis Q).mp hQ
  rw [hb x]; ext i j
  simp only [Matrix.mul_apply, Matrix.ketBraProj_apply, Matrix.smul_apply, Matrix.trace,
    Matrix.diag_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

private lemma partialTraceLeft_kronecker_conj_one_add_flip {n : Type*} [Fintype n] [DecidableEq n]
    (α β : ℝ) {Qx : Matrix n n ℂ} (hTr : Qx.trace = 1) (ρ : Matrix n n ℂ) :
    Matrix.partialTraceLeft ((Qx ⊗ₖ (1 : Matrix n n ℂ)) *
        (((α : ℂ) • (1 : Matrix (n × n) (n × n) ℂ) + (β : ℂ) • flipMatrix n) *
          (((Fintype.card n : ℂ)⁻¹) • (ρ ⊗ₖ (1 : Matrix n n ℂ))) *
          ((α : ℂ) • 1 + (β : ℂ) • flipMatrix n))) =
      ((Fintype.card n : ℂ)⁻¹) • (((α ^ 2 : ℝ) : ℂ) • ((ρ * Qx).trace • (1 : Matrix n n ℂ)) +
        ((α * β : ℝ) : ℂ) • (ρ * Qx + Qx * ρ) + ((β ^ 2 : ℝ) : ℂ) • ρ) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.partialTraceLeft_smul,
    conj_one_add_flip_kronecker_one, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add, Matrix.partialTraceLeft_add,
    Matrix.partialTraceLeft_add, Matrix.partialTraceLeft_smul, Matrix.partialTraceLeft_smul,
    Matrix.partialTraceLeft_smul, Matrix.partialTraceLeft_add]
  have h1 : Matrix.partialTraceLeft ((Qx ⊗ₖ (1 : Matrix n n ℂ)) * (ρ ⊗ₖ (1 : Matrix n n ℂ))) =
      (ρ * Qx).trace • (1 : Matrix n n ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.partialTraceLeft_kronecker,
      Matrix.trace_mul_comm]
  have h2 : Matrix.partialTraceLeft
      ((Qx ⊗ₖ (1 : Matrix n n ℂ)) * ((ρ ⊗ₖ (1 : Matrix n n ℂ)) * flipMatrix n)) = Qx * ρ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      partialTraceLeft_kronecker_one_mul_flipMatrix]
  have h3 : Matrix.partialTraceLeft
      ((Qx ⊗ₖ (1 : Matrix n n ℂ)) * (flipMatrix n * (ρ ⊗ₖ (1 : Matrix n n ℂ)))) = ρ * Qx := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (Qx ⊗ₖ 1), flipMatrix_mul_kronecker,
      ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      partialTraceLeft_kronecker_mul_flipMatrix, Matrix.one_mul]
  have h4 : Matrix.partialTraceLeft ((Qx ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ ρ)) =
      ρ := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.partialTraceLeft_kronecker, hTr, one_smul]
  rw [h1, h2, h3, h4]; congr 1; ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; push_cast; ring

/-- Optimal cloning-based joint instrument `\ii^{(s)}` (`\label{eq:optJ}`, line 858). -/
def optJointInstrument {X n : Type*} [Fintype n] [DecidableEq n] (Q : X → Matrix n n ℂ) (s : ℝ) :
    X → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) := Matrix.clonerInstrument (optClonerChannel n s) Q

/-- Definitional expansion of `optJointInstrument`. -/
theorem optJointInstrument_def {X n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (s : ℝ) :
    optJointInstrument Q s = Matrix.clonerInstrument (optClonerChannel n s) Q := by rfl

/-- Pointwise evaluation of `optJointInstrument Q s x ρ`. -/
@[simp, grind =]
theorem optJointInstrument_apply {X n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (s : ℝ) (x : X) (ρ : Matrix n n ℂ) : optJointInstrument Q s x ρ =
      Matrix.partialTraceLeft ((Q x ⊗ₖ (1 : Matrix n n ℂ)) * optClonerChannel n s ρ) := by
  rw [optJointInstrument, Matrix.clonerInstrument_apply]

/-- Closed-form expansion of `optJointInstrument Q s` (`\label{eq:optJ}`, line 859). -/
theorem optJointInstrument_eq {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) (s : ℝ) (x : X) (ρ : Matrix n n ℂ) :
    optJointInstrument Q s x ρ = ((Fintype.card n : ℂ)⁻¹) •
      (((paramA 2 (Fintype.card n) s ^ 2 : ℝ) : ℂ) • ((ρ * Q x).trace • (1 : Matrix n n ℂ)) +
        ((paramA 2 (Fintype.card n) s * paramB s : ℝ) : ℂ) • (ρ * Q x + Q x * ρ) +
        ((paramB s ^ 2 : ℝ) : ℂ) • ρ) := by
  rw [optJointInstrument_apply, optClonerChannel_apply]
  exact partialTraceLeft_kronecker_conj_one_add_flip _ _ (hQ.trace_eq_one x) ρ

/-- For `2 ≤ d` and `m₂ d ≤ s ≤ 1`, `optJointInstrument Q s` is a joint instrument for
`(uniformNoisyMeter Q s, depolarizingMap n (1 - paramA 2 d s ^ 2))`. -/
theorem isJointInstrument_optJointInstrument {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q)
    {s : ℝ} (hm : m₂ (Fintype.card n) ≤ s) (hs : s ≤ 1) :
    Matrix.IsJointInstrument (optJointInstrument Q s) (Matrix.uniformNoisyMeter Q s)
      (Matrix.depolarizingMap n (1 - paramA 2 (Fintype.card n) s ^ 2)) := by
  have hj := (isJointChannel_optClonerChannel hcard hm hs).isJointInstrument_clonerInstrument
    hQ.isPOVM
  rwa [adjointMap_depolarizingMap_sharp hQ] at hj

/-- When `(s, t) ∈ [0, 1]²` attains equality in `eq:QI_comp`, `optJointInstrument Q s` is a joint
instrument for `(uniformNoisyMeter Q s, depolarizingMap n t)`. -/
theorem isJointInstrument_optJointInstrument_of_boundary {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht1 : t ≤ 1)
    (heq : s + t - 1 = (2 / (Fintype.card n : ℝ)) * Real.sqrt ((1 - s) * (1 - t))) :
    Matrix.IsJointInstrument (optJointInstrument Q s) (Matrix.uniformNoisyMeter Q s)
      (Matrix.depolarizingMap n t) := by
  have hj := (isJointChannel_optClonerChannel_of_boundary hcard hs0 hs1 ht1
    heq).isJointInstrument_clonerInstrument hQ.isPOVM
  rwa [adjointMap_depolarizingMap_sharp hQ] at hj

/-- Swapped cloning-based joint instrument `\tilde{\ii}^{(t)}` (`\label{eq:tildeJ}`, line 1200).
-/
def tildeJointInstrument {X n : Type*} [Fintype n] [DecidableEq n] (Q : X → Matrix n n ℂ)
    (t : ℝ) : X → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :=
  Matrix.clonerInstrument (tildeClonerChannel n t) Q

/-- Definitional expansion of `tildeJointInstrument`. -/
theorem tildeJointInstrument_def {X n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (t : ℝ) :
    tildeJointInstrument Q t = Matrix.clonerInstrument (tildeClonerChannel n t) Q := by rfl

/-- Pointwise evaluation of `tildeJointInstrument Q t x ρ`. -/
@[simp, grind =]
theorem tildeJointInstrument_apply {X n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (t : ℝ) (x : X) (ρ : Matrix n n ℂ) : tildeJointInstrument Q t x ρ =
      Matrix.partialTraceLeft ((Q x ⊗ₖ (1 : Matrix n n ℂ)) * tildeClonerChannel n t ρ) := by
  rw [tildeJointInstrument, Matrix.clonerInstrument_apply]

/-- Closed-form expansion of `tildeJointInstrument Q t` (`\label{eq:tildeJ}`, line 1201). -/
theorem tildeJointInstrument_eq {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) (t : ℝ) (x : X) (ρ : Matrix n n ℂ) :
    tildeJointInstrument Q t x ρ = ((Fintype.card n : ℂ)⁻¹) •
      (((paramB t ^ 2 : ℝ) : ℂ) • ((ρ * Q x).trace • (1 : Matrix n n ℂ)) +
        ((paramA 2 (Fintype.card n) t * paramB t : ℝ) : ℂ) • (ρ * Q x + Q x * ρ) +
        ((paramA 2 (Fintype.card n) t ^ 2 : ℝ) : ℂ) • ρ) := by
  rw [tildeJointInstrument_apply, tildeClonerChannel_apply,
    partialTraceLeft_kronecker_conj_one_add_flip _ _ (hQ.trace_eq_one x) ρ, mul_comm (paramB t)]

/-- For `2 ≤ d` and `m₂ d ≤ t ≤ 1`, `tildeJointInstrument Q t` is a joint instrument for
`(uniformNoisyMeter Q (sMax d t), depolarizingMap n t)`. -/
theorem isJointInstrument_tildeJointInstrument {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {t : ℝ} (hm : m₂ (Fintype.card n) ≤ t) (ht : t ≤ 1) :
    Matrix.IsJointInstrument (tildeJointInstrument Q t)
      (Matrix.uniformNoisyMeter Q (sMax (Fintype.card n) t)) (Matrix.depolarizingMap n t) := by
  have hj := (isJointChannel_tildeClonerChannel hcard hm ht).isJointInstrument_clonerInstrument
    hQ.isPOVM
  rwa [adjointMap_depolarizingMap_sharp hQ, one_sub_paramA_sq_eq_sMax hcard hm ht] at hj

/-- On the nonnegative boundary, `optJointInstrument Q s = tildeJointInstrument Q t` (line 1205).
-/
theorem optJointInstrument_eq_tildeJointInstrument_of_boundary {X n : Type*} [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) (Q : X → Matrix n n ℂ) {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (heq : s + t - 1 = (2 / (Fintype.card n : ℝ)) * Real.sqrt ((1 - s) * (1 - t))) :
    optJointInstrument Q s = tildeJointInstrument Q t := by
  rw [optJointInstrument_def, tildeJointInstrument_def,
    optClonerChannel_eq_tildeClonerChannel_of_boundary hcard hs0 hs1 ht0 ht1 heq]

/-- Lower-boundary extremal joint instrument `\tilde{\ii}_-^{(t)}` (`\label{eq:tildeJminus}`,
lines 1207–1210). -/
def minusJointInstrument {X n : Type*} [Fintype n] [DecidableEq n] (Q : X → Matrix n n ℂ)
    (t : ℝ) (x : X) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun ρ := ((Fintype.card n : ℂ)⁻¹) • ((((paramB t ^ 2 : ℝ) : ℂ) * (ρ * (1 - Q x)).trace) • Q x +
    (((paramA 2 (Fintype.card n) t + (2 / (Fintype.card n : ℝ)) * paramB t : ℝ) : ℂ) •
        (1 : Matrix n n ℂ) - (paramB t : ℂ) • Q x) * ρ *
      (((paramA 2 (Fintype.card n) t + (2 / (Fintype.card n : ℝ)) * paramB t : ℝ) : ℂ) •
        (1 : Matrix n n ℂ) - (paramB t : ℂ) • Q x))
  map_add' _ _ := by
    ext i j; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]; ring
  map_smul' _ _ := by
    ext i j; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Definitional expansion of `minusJointInstrument`. -/
theorem minusJointInstrument_def {X n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (t : ℝ) (x : X) :
    ⇑(minusJointInstrument Q t x) = fun ρ ↦ ((Fintype.card n : ℂ)⁻¹) •
      ((((paramB t ^ 2 : ℝ) : ℂ) * (ρ * (1 - Q x)).trace) • Q x +
        (((paramA 2 (Fintype.card n) t + (2 / (Fintype.card n : ℝ)) * paramB t : ℝ) : ℂ) •
            (1 : Matrix n n ℂ) - (paramB t : ℂ) • Q x) * ρ *
          (((paramA 2 (Fintype.card n) t + (2 / (Fintype.card n : ℝ)) * paramB t : ℝ) : ℂ) •
            (1 : Matrix n n ℂ) - (paramB t : ℂ) • Q x)) := by rfl

/-- Pointwise evaluation of `minusJointInstrument Q t x ρ`. -/
@[simp, grind =]
theorem minusJointInstrument_apply {X n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (t : ℝ) (x : X) (ρ : Matrix n n ℂ) :
    minusJointInstrument Q t x ρ = ((Fintype.card n : ℂ)⁻¹) •
      ((((paramB t ^ 2 : ℝ) : ℂ) * (ρ * (1 - Q x)).trace) • Q x +
        (((paramA 2 (Fintype.card n) t + (2 / (Fintype.card n : ℝ)) * paramB t : ℝ) : ℂ) •
            (1 : Matrix n n ℂ) - (paramB t : ℂ) • Q x) * ρ *
          (((paramA 2 (Fintype.card n) t + (2 / (Fintype.card n : ℝ)) * paramB t : ℝ) : ℂ) •
            (1 : Matrix n n ℂ) - (paramB t : ℂ) • Q x)) := by rfl

/-- Every branch `minusJointInstrument Q t x` is completely positive for any quantum meter `Q` and
any real `t`. -/
theorem isCompletelyPositiveMap_minusJointInstrument {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] {Q : X → Matrix n n ℂ} (hQ : Matrix.IsPOVM Q) (t : ℝ) (x : X) :
    Matrix.IsCompletelyPositiveMap (minusJointInstrument Q t x) := by
  let K : Matrix n n ℂ := ((paramA 2 (Fintype.card n) t +
      (2 / (Fintype.card n : ℝ)) * paramB t : ℝ) : ℂ) • (1 : Matrix n n ℂ) - (paramB t : ℂ) • Q x
  have hK : Kᴴ = K := by
    simp only [K, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      (hQ.posSemidef x).isHermitian.eq, Complex.star_def, Complex.conj_ofReal]
  have hsum : ∀ f : Unit → Matrix n n ℂ, ∑ u : Unit, f u = f () := fun f ↦
    Finset.sum_eq_single () (fun u _ hu ↦ absurd (Subsingleton.elim u ()) hu) (by simp)
  have heq : minusJointInstrument Q t x = ((Fintype.card n : ℝ)⁻¹) •
      ((paramB t ^ 2) • Matrix.measureAndPrepareMap (fun _ : Unit ↦ 1 - Q x) (fun _ ↦ Q x) +
        Matrix.unitaryChannel K) := by
    ext ρ i j
    simp only [minusJointInstrument_apply, LinearMap.smul_apply, LinearMap.add_apply,
      Matrix.measureAndPrepareMap_apply, hsum, Matrix.unitaryChannel_apply, hK, Complex.real_smul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, K]
    push_cast; ring
  rw [heq]
  have h1Q : (1 - Q x).PosSemidef := by rw [← Matrix.le_iff]; exact hQ.le_one x
  exact (((Matrix.isCompletelyPositiveMap_measureAndPrepareMap (fun _ ↦ h1Q)
      (fun _ ↦ hQ.posSemidef x)).smul (sq_nonneg _)).add
    (Matrix.IsCompletelyPositiveMap.unitaryChannel K)).smul (by positivity)

/-- Induced effect of `minusJointInstrument Q t x` (line 1214). -/
theorem adjointMap_minusJointInstrument_one {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {t : ℝ} (hm : m₂ (Fintype.card n) ≤ t) (ht : t ≤ 1) (x : X) :
    Matrix.adjointMap (minusJointInstrument Q t x) 1 =
      Matrix.uniformNoisyMeter Q
        (-(2 / (Fintype.card n : ℝ)) * paramB t *
          (paramA 2 (Fintype.card n) t + (2 / (Fintype.card n : ℝ)) * paramB t)) x := by
  have hd_ne : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hell := ell_two_mul_card hcard hm ht
  let c : ℂ := (paramA 2 (Fintype.card n) t : ℂ) + (2 / (Fintype.card n : ℂ)) * (paramB t : ℂ)
  let K : Matrix n n ℂ := c • (1 : Matrix n n ℂ) - (paramB t : ℂ) • Q x
  have hK2 : K * K = (c ^ 2) • (1 : Matrix n n ℂ) +
      ((paramB t : ℂ) ^ 2 - 2 * c * (paramB t : ℂ)) • Q x := by
    simp only [K, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hQ.mul_self x]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]; ring
  have hbc : (paramB t : ℂ) ^ 2 + c ^ 2 = 1 + 2 * (paramB t : ℂ) * c / (Fintype.card n : ℂ) := by
    dsimp only [c]; field_simp [hd_ne]; linear_combination (Fintype.card n : ℂ) * hell
  refine Matrix.ext_iff_trace_mul_left.mpr fun ρ ↦ ?_
  rw [Matrix.trace_adjointMap_mul, Matrix.mul_one, minusJointInstrument_apply]
  have hKeq : (((paramA 2 (Fintype.card n) t + (2 / (Fintype.card n : ℝ)) * paramB t : ℝ) : ℂ) •
      (1 : Matrix n n ℂ) - (paramB t : ℂ) • Q x) = K := by dsimp only [K, c]; push_cast; rfl
  have htrK : (K * ρ * K).trace = (ρ * (K * K)).trace := by
    rw [Matrix.trace_mul_comm (K * ρ) K, ← Matrix.mul_assoc, Matrix.trace_mul_comm (K * K) ρ]
  rw [hKeq, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, hQ.trace_eq_one x, htrK, hK2,
    Matrix.uniformNoisyMeter_apply, hQ.card_eq]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul, mul_one]
  push_cast at hbc ⊢
  calc (Fintype.card n : ℂ)⁻¹ * ((paramB t : ℂ) ^ 2 * (ρ.trace - (ρ * Q x).trace) +
        (c ^ 2 * ρ.trace + ((paramB t : ℂ) ^ 2 - 2 * c * (paramB t : ℂ)) * (ρ * Q x).trace))
      = (Fintype.card n : ℂ)⁻¹ * (((paramB t : ℂ) ^ 2 + c ^ 2) * ρ.trace -
          2 * (paramB t : ℂ) * c * (ρ * Q x).trace) := by ring
    _ = _ := by rw [hbc]; dsimp only [c]; field_simp [hd_ne]; ring

/-- Total channel `∑ x, minusJointInstrument Q t x = depolarizingMap n t` for `2 ≤ d` and
`m₂ d ≤ t ≤ 1` (line 1214). -/
theorem sum_minusJointInstrument {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q)
    {t : ℝ} (hm : m₂ (Fintype.card n) ≤ t) (ht : t ≤ 1) :
    ∑ x : X, minusJointInstrument Q t x = Matrix.depolarizingMap n t := by
  have hd_ne : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hell := ell_two_mul_card hcard hm ht
  have hb2 : (paramB t : ℂ) ^ 2 = 1 - (t : ℂ) := by exact_mod_cast paramB_sq ht
  let c : ℂ := (paramA 2 (Fintype.card n) t : ℂ) + (2 / (Fintype.card n : ℂ)) * (paramB t : ℂ)
  have hct : c ^ 2 * (Fintype.card n : ℂ) - 2 * c * (paramB t : ℂ) =
      (t : ℂ) * (Fintype.card n : ℂ) := by
    dsimp only [c]; field_simp [hd_ne]
    linear_combination (Fintype.card n : ℂ) * hell - (Fintype.card n : ℂ) ^ 2 * hb2
  refine LinearMap.ext fun ρ ↦ ?_; rw [LinearMap.sum_apply]
  have hterm (x : X) : minusJointInstrument Q t x ρ = ((Fintype.card n : ℂ)⁻¹) •
      (((paramB t : ℂ) ^ 2) • (ρ.trace • Q x) + (c ^ 2) • ρ -
        (c * (paramB t : ℂ)) • (ρ * Q x + Q x * ρ)) := by
    rw [minusJointInstrument_apply]; congr 1
    have htr_sub : (((paramB t ^ 2 : ℝ) : ℂ) * (ρ * (1 - Q x)).trace) • Q x =
        ((paramB t : ℂ) ^ 2) • (ρ.trace • Q x) - ((paramB t : ℂ) ^ 2) • (Q x * ρ * Q x) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, sharp_sandwich_eq hQ x ρ]
      ext p q; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [htr_sub]; ext p q
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, c]
    push_cast; ring
  have hsumQ : ∑ x : X, Q x = 1 := hQ.isPOVM.sum_eq_one
  have hsum_add : ∑ x : X, (ρ * Q x + Q x * ρ) = (2 : ℂ) • ρ := by
    rw [Finset.sum_add_distrib, ← Matrix.mul_sum, ← Matrix.sum_mul, hsumQ, Matrix.mul_one,
      Matrix.one_mul, two_smul]
  have hsum_ρ : ∑ _ : X, ρ = (Fintype.card n : ℂ) • ρ := by
    rw [Finset.sum_const, Finset.card_univ, hQ.card_eq, ← Nat.cast_smul_eq_nsmul ℂ]
  simp_rw [hterm, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.smul_sum, hsumQ, hsum_add, hsum_ρ]
  ext i j; rw [Matrix.depolarizingMap_apply]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  push_cast; field_simp [hd_ne]
  linear_combination ρ i j * hct + (ρ.trace * if i = j then 1 else 0) * hb2

/-- Whenever `m₂ d ≤ t ≤ 1` and `tThresh d t = t`, `minusJointInstrument Q t` is a joint
instrument for `(uniformNoisyMeter Q (sMin d t), depolarizingMap n t)` (lines 1212–1219). -/
theorem isJointInstrument_minusJointInstrument {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {t : ℝ} (hm : m₂ (Fintype.card n) ≤ t) (ht : t ≤ 1)
    (hth : tThresh (Fintype.card n) t = t) :
    Matrix.IsJointInstrument (minusJointInstrument Q t)
      (Matrix.uniformNoisyMeter Q (sMin (Fintype.card n) t)) (Matrix.depolarizingMap n t) :=
  (Matrix.isJointInstrument_iff _ _ _).mpr ⟨(Matrix.isQuantumInstrument_iff _).mpr
    ⟨isCompletelyPositiveMap_minusJointInstrument hQ.isPOVM t, by
      rw [sum_minusJointInstrument hcard hQ hm ht]
      exact Matrix.isTracePreservingMap_depolarizingMap n t⟩,
    fun x ↦ by
      rw [adjointMap_minusJointInstrument_one hcard hQ hm ht x,
        neg_two_div_mul_paramB_mul_eq_sMin hcard hm ht hth],
    sum_minusJointInstrument hcard hQ hm ht⟩

/-- Corner extremal joint instrument `\ii_\Lcorner` (`\label{eq:Jcorner}`, lines 1222–1228). -/
def cornerJointInstrument {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (x : X) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun ρ := ((1 / ((Fintype.card n : ℝ) ^ 2 - 1) : ℝ) : ℂ) •
    (((1 / ((Fintype.card n : ℝ) - 2) : ℝ) : ℂ) • (Q x * ρ + ρ * Q x - ρ) +
      ((1 / (((Fintype.card n : ℝ) - 1) * ((Fintype.card n : ℝ) - 2)) : ℝ) : ℂ) •
        ((∑ z : X, (ρ * Q z).trace • Q z) - (Fintype.card n : ℂ) • ((ρ * Q x).trace • Q x)) +
      (((Fintype.card n : ℝ) / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) •
        ((ρ * (1 - Q x)).trace • (1 : Matrix n n ℂ)))
  map_add' _ _ := by
    ext i j; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Matrix.add_apply,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, Finset.sum_add_distrib, smul_eq_mul,
      add_smul]; ring
  map_smul' _ _ := by
    ext i j; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_assoc]; rw [← Finset.mul_sum]; ring

/-- Definitional expansion of `cornerJointInstrument`. -/
theorem cornerJointInstrument_def {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (x : X) :
    ⇑(cornerJointInstrument Q x) = fun ρ ↦ ((1 / ((Fintype.card n : ℝ) ^ 2 - 1) : ℝ) : ℂ) •
      (((1 / ((Fintype.card n : ℝ) - 2) : ℝ) : ℂ) • (Q x * ρ + ρ * Q x - ρ) +
        ((1 / (((Fintype.card n : ℝ) - 1) * ((Fintype.card n : ℝ) - 2)) : ℝ) : ℂ) •
          ((∑ z : X, (ρ * Q z).trace • Q z) - (Fintype.card n : ℂ) • ((ρ * Q x).trace • Q x)) +
        (((Fintype.card n : ℝ) / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) •
          ((ρ * (1 - Q x)).trace • (1 : Matrix n n ℂ))) := by rfl

/-- Pointwise evaluation of `cornerJointInstrument Q x ρ`. -/
@[simp, grind =]
theorem cornerJointInstrument_apply {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (x : X) (ρ : Matrix n n ℂ) :
    cornerJointInstrument Q x ρ = ((1 / ((Fintype.card n : ℝ) ^ 2 - 1) : ℝ) : ℂ) •
      (((1 / ((Fintype.card n : ℝ) - 2) : ℝ) : ℂ) • (Q x * ρ + ρ * Q x - ρ) +
        ((1 / (((Fintype.card n : ℝ) - 1) * ((Fintype.card n : ℝ) - 2)) : ℝ) : ℂ) •
          ((∑ z : X, (ρ * Q z).trace • Q z) - (Fintype.card n : ℂ) • ((ρ * Q x).trace • Q x)) +
        (((Fintype.card n : ℝ) / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) •
          ((ρ * (1 - Q x)).trace • (1 : Matrix n n ℂ))) := by rfl

private lemma corner_dim_ne_zero {d : ℕ} (hd : 3 ≤ d) :
    (d : ℂ) ≠ 0 ∧ (d : ℂ) - 1 ≠ 0 ∧ (d : ℂ) - 2 ≠ 0 ∧ (d : ℂ) + 1 ≠ 0 ∧
      (d : ℂ) ^ 2 - 1 ≠ 0 := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact ⟨by exact_mod_cast (by linarith : (d : ℝ) ≠ 0),
    by exact_mod_cast (by linarith : (d : ℝ) - 1 ≠ 0),
    by exact_mod_cast (by linarith : (d : ℝ) - 2 ≠ 0),
    by exact_mod_cast (by linarith : (d : ℝ) + 1 ≠ 0),
    by exact_mod_cast (by nlinarith : (d : ℝ) ^ 2 - 1 ≠ 0)⟩

/-- Induced effect of `cornerJointInstrument Q x` equals `uniformNoisyMeter Q (m₁ d)` for
`3 ≤ d`. -/
theorem adjointMap_cornerJointInstrument_one {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (hcard : 3 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) (x : X) :
    Matrix.adjointMap (cornerJointInstrument Q x) 1 =
      Matrix.uniformNoisyMeter Q (m₁ (Fintype.card n)) x := by
  obtain ⟨hdc, hcm1, hcm2, _, hc2m1⟩ := corner_dim_ne_zero hcard
  refine Matrix.ext_iff_trace_mul_left.mpr fun ρ ↦ ?_
  rw [Matrix.trace_adjointMap_mul, Matrix.mul_one, cornerJointInstrument_apply]
  have hsum_tr : ∑ z : X, (ρ * Q z).trace = ρ.trace := by
    rw [← Matrix.trace_sum, ← Matrix.mul_sum, hQ.isPOVM.sum_eq_one, Matrix.mul_one]
  rw [Matrix.uniformNoisyMeter_apply, m₁_def, hQ.card_eq]
  simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sum,
    Matrix.trace_one, hQ.trace_eq_one, smul_eq_mul, mul_one, hsum_tr,
    Matrix.trace_mul_comm (Q x) ρ, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul]
  push_cast; field_simp [hdc, hcm1, hcm2, hc2m1]; ring

/-- Total channel `∑ x, cornerJointInstrument Q x = depolarizingMap n (m₂ d)` for `3 ≤ d`. -/
theorem sum_cornerJointInstrument {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    (hcard : 3 ≤ Fintype.card n) {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) :
    ∑ x : X, cornerJointInstrument Q x = Matrix.depolarizingMap n (m₂ (Fintype.card n)) := by
  obtain ⟨hdc, hcm1, hcm2, _, hc2m1⟩ := corner_dim_ne_zero hcard
  refine LinearMap.ext fun ρ ↦ ?_; rw [LinearMap.sum_apply]
  have htr : ∑ x : X, (ρ * (1 - Q x)).trace • (1 : Matrix n n ℂ) =
      ((Fintype.card n : ℂ) • ρ.trace - ρ.trace) • (1 : Matrix n n ℂ) := by
    rw [← Finset.sum_smul]; congr 1
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, hQ.card_eq, ← Nat.cast_smul_eq_nsmul ℂ,
      ← Matrix.trace_sum, ← Matrix.mul_sum, hQ.isPOVM.sum_eq_one, Matrix.mul_one]
  have hsumQ : ∑ x : X, Q x = 1 := hQ.isPOVM.sum_eq_one
  simp only [cornerJointInstrument_apply, ← Finset.smul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum, hsumQ, Matrix.one_mul,
    Matrix.mul_one, Finset.sum_const, Finset.card_univ, hQ.card_eq, ← Nat.cast_smul_eq_nsmul ℂ,
    sub_self, smul_zero, add_zero, htr]
  ext i j; rw [Matrix.depolarizingMap_apply, m₂_def]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  push_cast; field_simp [hdc, hcm1, hcm2, hc2m1]; ring

private lemma fourierProj_zero_apply (d : ℕ) [NeZero d] (i j : ZMod d) :
    Matrix.fourierProj d 0 i j = (d : ℂ)⁻¹ := by
  rw [Matrix.fourierProj_apply, zero_mul, WeylHeisenberg.rootOfUnity_zero, mul_one]

private lemma mul_stdProj_mul_apply (d : ℕ) [NeZero d] (L R : Matrix (ZMod d) (ZMod d) ℂ)
    (z u v : ZMod d) : (L * Matrix.stdProj d z * R) u v = L u z * R z v := by
  rw [Matrix.stdProj_eq_single, Matrix.mul_apply, Finset.sum_eq_single z
    (fun k _ hk ↦ by rw [Matrix.mul_single_apply_of_ne 1 z z u k hk L, zero_mul]) (by simp),
    Matrix.mul_single_apply_same, mul_one]

private lemma stdProj_mul_apply (d : ℕ) [NeZero d] (z a b : ZMod d)
    (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    (Matrix.stdProj d z * ρ) a b = if z = a then ρ z b else 0 := by
  rw [Matrix.stdProj_eq_single]; by_cases ha : z = a
  · subst ha; simp [Matrix.single_mul_apply_same]
  · simp [ha, Matrix.single_mul_apply_of_ne 1 z z a b (Ne.symm ha) ρ]

private lemma mul_stdProj_apply (d : ℕ) [NeZero d] (z a b : ZMod d)
    (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    (ρ * Matrix.stdProj d z) a b = if z = b then ρ a z else 0 := by
  rw [Matrix.stdProj_eq_single]; by_cases hb : z = b
  · subst hb; simp [Matrix.mul_single_apply_same]
  · simp [hb, Matrix.mul_single_apply_of_ne 1 z z a b (Ne.symm hb) ρ]

private lemma trace_mul_stdProj (d : ℕ) [NeZero d] (z : ZMod d) (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    (ρ * Matrix.stdProj d z).trace = ρ z z := by
  rw [Matrix.stdProj_eq_single, Matrix.trace_mul_single, op_smul_eq_smul, one_smul]

private lemma trace_mul_one_sub_stdProj (d : ℕ) [NeZero d] (z : ZMod d)
    (ρ : Matrix (ZMod d) (ZMod d) ℂ) : (ρ * (1 - Matrix.stdProj d z)).trace = ρ.trace - ρ z z := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, trace_mul_stdProj]

private lemma sum_diag_addLeft (d : ℕ) [NeZero d] (a : ZMod d) (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    ∑ x : ZMod d, ρ (a + x) (a + x) = ρ.trace := by
  simpa [Matrix.trace, Matrix.diag_apply] using
    Fintype.sum_equiv (Equiv.addLeft a) (fun x ↦ ρ (a + x) (a + x)) (fun u ↦ ρ u u) fun _ ↦ rfl

private def stdFourierMeasure (d : ℕ) [NeZero d] (y : ZMod d → ZMod d) (α γ : ℝ) (x : ZMod d) :
    Matrix (ZMod d) (ZMod d) ℂ :=
  ((d : ℂ)⁻¹) • (((α : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) +
      (((if x = (0 : ZMod d) then γ else 0 : ℝ) : ℂ)) • Matrix.fourierProj d 0) *
    Matrix.stdProj d (y x) * ((α : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) +
      (((if x = (0 : ZMod d) then γ else 0 : ℝ) : ℂ)) • Matrix.fourierProj d 0))

private lemma stdFourierMeasure_posSemidef (d : ℕ) [NeZero d] (y : ZMod d → ZMod d) (α γ : ℝ)
    (x : ZMod d) : (stdFourierMeasure d y α γ x).PosSemidef := by
  let K : Matrix (ZMod d) (ZMod d) ℂ := (α : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) +
    (((if x = (0 : ZMod d) then γ else 0 : ℝ) : ℂ)) • Matrix.fourierProj d 0
  have hK : Kᴴ = K := by
    simp only [K, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      (Matrix.posSemidef_fourierProj d 0).isHermitian.eq, Complex.star_def, Complex.conj_ofReal]
  have hpsd :=
    ((Matrix.isSharpPOVM_stdProj d).isPOVM.posSemidef (y x)).mul_mul_conjTranspose_same K
  rw [hK] at hpsd
  rw [stdFourierMeasure, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ofReal_smul_matrix]
  exact hpsd.smul (by positivity)

private lemma sum_trace_stdFourierMeasure (d : ℕ) [NeZero d] (y : ZMod d → ZMod d) (α β : ℝ)
    (hhell : α ^ 2 + β ^ 2 + (2 / (d : ℝ)) * α * β = 1) :
    ∑ x : ZMod d, (stdFourierMeasure d y α ((d : ℝ) * β) x).trace = 1 := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hQP0 (z : ZMod d) : (Matrix.stdProj d z * Matrix.fourierProj d 0).trace = (d : ℂ)⁻¹ := by
    rw [(Matrix.areMutuallyUnbiasedPOVMs_iff _ _).mp
      (Matrix.areMutuallyUnbiasedPOVMs_stdProj_fourierProj d) z 0, ZMod.card d]
  have htr (x : ZMod d) : (stdFourierMeasure d y α ((d : ℝ) * β) x).trace = (d : ℂ)⁻¹ *
      ((α : ℂ) ^ 2 + if x = 0 then (2 : ℂ) * (α : ℂ) * (β : ℂ) + (d : ℂ) * (β : ℂ) ^ 2 else 0) :=
    by
    let γ : ℂ := ((if x = (0 : ZMod d) then (d : ℝ) * β else 0 : ℝ) : ℂ)
    let K : Matrix (ZMod d) (ZMod d) ℂ :=
      (α : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) + γ • Matrix.fourierProj d 0
    have hK2 : K * K = ((α : ℂ) ^ 2) • (1 : Matrix (ZMod d) (ZMod d) ℂ) +
        (2 * (α : ℂ) * γ + γ ^ 2) • Matrix.fourierProj d 0 := by
      simp only [K, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, (Matrix.isSharpPOVM_fourierProj d).mul_self 0]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [stdFourierMeasure, Matrix.trace_smul, smul_eq_mul]
    change (d : ℂ)⁻¹ * (K * Matrix.stdProj d (y x) * K).trace = _
    rw [Matrix.trace_mul_comm (K * Matrix.stdProj d (y x)) K, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (K * K) (Matrix.stdProj d (y x)), hK2, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      (Matrix.isSharpPOVM_stdProj d).trace_eq_one, hQP0, smul_eq_mul, smul_eq_mul, mul_one]
    by_cases hx : x = 0
    · simp only [hx, ↓reduceIte, γ, Complex.ofReal_mul, Complex.ofReal_natCast]; field_simp [hd_ne]
    · simp [hx, γ]
  simp_rw [htr, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ZMod.card d, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, Finset.sum_ite_eq']
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h]
  have hhellC : (d : ℂ) * ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) + 2 * (α : ℂ) * (β : ℂ) = (d : ℂ) := by
    have hc : (α : ℂ) ^ 2 + (β : ℂ) ^ 2 + (2 / (d : ℂ)) * (α : ℂ) * (β : ℂ) = 1 := by
      simpa [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_mul,
        Complex.ofReal_div] using congrArg ((↑) : ℝ → ℂ) hhell
    have h1 := congrArg ((d : ℂ) * ·) hc; field_simp [hd_ne] at h1; linear_combination h1
  field_simp [hd_ne]; linear_combination hhellC

private lemma weylCovariantInstrumentOfMeasure_cov_pos (d : ℕ) [NeZero d]
    (α β : ℝ) (z : ZMod d) (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    Matrix.weylCovariantInstrumentOfMeasure d
        (stdFourierMeasure d (fun _ ↦ 0) α ((d : ℝ) * β)) z ρ = ((d : ℂ)⁻¹) •
      (((α ^ 2 : ℝ) : ℂ) • ((ρ * Matrix.stdProj d z).trace • (1 : Matrix (ZMod d) (ZMod d) ℂ)) +
        ((α * β : ℝ) : ℂ) • (ρ * Matrix.stdProj d z + Matrix.stdProj d z * ρ) +
        ((β ^ 2 : ℝ) : ℂ) • ρ) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hterm_entry (x u : ZMod d) : ((α : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) +
      (((if x = (0 : ZMod d) then (d : ℝ) * β else 0 : ℝ) : ℂ)) • Matrix.fourierProj d 0) u 0 =
      (if u = 0 then (α : ℂ) else 0) + (if x = 0 then (β : ℂ) else 0) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, fourierProj_zero_apply,
      smul_eq_mul]; by_cases hx : x = 0 <;> simp [hx, mul_assoc]; field_simp [hd_ne]
  have hent (x u v : ZMod d) : stdFourierMeasure d (fun _ ↦ 0) α ((d : ℝ) * β) x u v =
      (d : ℂ)⁻¹ * (((if u = 0 then (α : ℂ) else 0) + (if x = 0 then (β : ℂ) else 0)) *
        ((if v = 0 then (α : ℂ) else 0) + (if x = 0 then (β : ℂ) else 0))) := by
    rw [stdFourierMeasure, Matrix.smul_apply, smul_eq_mul, mul_stdProj_mul_apply]
    have hsymm : ((α : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) + (((if x = (0 : ZMod d)
        then (d : ℝ) * β else 0 : ℝ) : ℂ)) • Matrix.fourierProj d 0) 0 v =
        ((α : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) + (((if x = (0 : ZMod d)
        then (d : ℝ) * β else 0 : ℝ) : ℂ)) • Matrix.fourierProj d 0) v 0 := by
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, fourierProj_zero_apply,
        eq_comm (a := (0 : ZMod d))]
    rw [hsymm, hterm_entry x u, hterm_entry x v]
  ext a b; rw [Matrix.weylCovariantInstrumentOfMeasure_entry]
  simp only [hent, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    trace_mul_stdProj, stdProj_mul_apply, mul_stdProj_apply]
  have h1 : ∑ x : ZMod d, ρ (a + x) (b + x) *
      ((if z - a - x = 0 then (α : ℂ) else 0) * (if z - b - x = 0 then (α : ℂ) else 0)) =
      (α : ℂ) ^ 2 * (ρ z z * if a = b then 1 else 0) := by
    rw [Finset.sum_eq_single (z - a) (fun x _ hx ↦ by
        simp [show z - a - x ≠ 0 from fun h ↦ hx (by linear_combination -h)]) (by simp)]
    rw [show z - a - (z - a) = 0 by ring, show z - b - (z - a) = a - b by ring]
    by_cases hab : a = b <;> simp [hab, sub_eq_zero, sq]; ring
  have h2 : ∑ x : ZMod d, ρ (a + x) (b + x) *
      ((if z - a - x = 0 then (α : ℂ) else 0) * (if x = 0 then (β : ℂ) else 0)) =
      (α : ℂ) * (β : ℂ) * if z = a then ρ z b else 0 := by
    rw [Finset.sum_eq_single 0 (fun x _ hx ↦ by simp [hx]) (by simp)]
    by_cases ha : z = a <;> simp [ha, sub_eq_zero]; ring
  have h3 : ∑ x : ZMod d, ρ (a + x) (b + x) *
      ((if x = 0 then (β : ℂ) else 0) * (if z - b - x = 0 then (α : ℂ) else 0)) =
      (α : ℂ) * (β : ℂ) * if z = b then ρ a z else 0 := by
    rw [Finset.sum_eq_single 0 (fun x _ hx ↦ by simp [hx]) (by simp)]
    by_cases hb : z = b <;> simp [hb, sub_eq_zero]; ring
  have h4 : ∑ x : ZMod d, ρ (a + x) (b + x) *
      ((if x = 0 then (β : ℂ) else 0) * (if x = 0 then (β : ℂ) else 0)) = (β : ℂ) ^ 2 * ρ a b := by
    rw [Finset.sum_eq_single 0 (fun x _ hx ↦ by simp [hx]) (by simp)]; simp [sq]; ring
  have hexp (x : ZMod d) : ρ (a + x) (b + x) * ((d : ℂ)⁻¹ *
      (((if z - a - x = 0 then (α : ℂ) else 0) + (if x = 0 then (β : ℂ) else 0)) *
        ((if z - b - x = 0 then (α : ℂ) else 0) + (if x = 0 then (β : ℂ) else 0)))) =
      (d : ℂ)⁻¹ * (ρ (a + x) (b + x) *
          ((if z - a - x = 0 then (α : ℂ) else 0) * (if z - b - x = 0 then (α : ℂ) else 0)) +
        ρ (a + x) (b + x) *
          ((if z - a - x = 0 then (α : ℂ) else 0) * (if x = 0 then (β : ℂ) else 0)) +
        ρ (a + x) (b + x) *
          ((if x = 0 then (β : ℂ) else 0) * (if z - b - x = 0 then (α : ℂ) else 0)) +
        ρ (a + x) (b + x) *
          ((if x = 0 then (β : ℂ) else 0) * (if x = 0 then (β : ℂ) else 0))) := by ring
  simp_rw [hexp, ← Finset.mul_sum, Finset.sum_add_distrib, h1, h2, h3, h4]; push_cast; ring

/-- Weyl–Heisenberg covariant vector measure `S^{(s)}` representing
`optJointInstrument (stdProj d) s` (line 1425). -/
def optVectorMeasure (d : ℕ) [NeZero d] (s : ℝ) (x : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  stdFourierMeasure d (fun _ ↦ 0) (paramA 2 d s) ((d : ℝ) * paramB s) x

/-- Definitional expansion of `optVectorMeasure`. -/
theorem optVectorMeasure_def (d : ℕ) [NeZero d] (s : ℝ) : optVectorMeasure d s =
    fun x ↦ ((d : ℂ)⁻¹) • (((paramA 2 d s : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) +
      (((if x = (0 : ZMod d) then (d : ℝ) * paramB s else 0 : ℝ) : ℂ)) • Matrix.fourierProj d 0) *
      Matrix.stdProj d 0 * ((paramA 2 d s : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) +
      (((if x = (0 : ZMod d) then (d : ℝ) * paramB s else 0 : ℝ) : ℂ)) •
        Matrix.fourierProj d 0)) := by rfl

/-- Pointwise evaluation of `optVectorMeasure d s x`. -/
@[simp, grind =]
theorem optVectorMeasure_apply (d : ℕ) [NeZero d] (s : ℝ) (x : ZMod d) :
    optVectorMeasure d s x = ((d : ℂ)⁻¹) •
      (((paramA 2 d s : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) +
      (((if x = (0 : ZMod d) then (d : ℝ) * paramB s else 0 : ℝ) : ℂ)) • Matrix.fourierProj d 0) *
      Matrix.stdProj d 0 * ((paramA 2 d s : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) +
      (((if x = (0 : ZMod d) then (d : ℝ) * paramB s else 0 : ℝ) : ℂ)) •
        Matrix.fourierProj d 0)) := by rfl

/-- Every matrix `optVectorMeasure d s x` is positive semidefinite. -/
theorem optVectorMeasure_posSemidef (d : ℕ) [NeZero d] (s : ℝ) (x : ZMod d) :
    (optVectorMeasure d s x).PosSemidef :=
  stdFourierMeasure_posSemidef d (fun _ ↦ 0) (paramA 2 d s) ((d : ℝ) * paramB s) x

/-- For `2 ≤ d` and `m₂ d ≤ s ≤ 1`, `∑ x, (optVectorMeasure d s x).trace = 1`. -/
theorem sum_trace_optVectorMeasure {d : ℕ} [NeZero d] (hd : 2 ≤ d) {s : ℝ}
    (hm : m₂ d ≤ s) (hs : s ≤ 1) : ∑ x : ZMod d, (optVectorMeasure d s x).trace = 1 :=
  sum_trace_stdFourierMeasure d (fun _ ↦ 0) (paramA 2 d s) (paramB s) (ell_two_eq hd hm hs)

/-- `weylCovariantInstrumentOfMeasure d (optVectorMeasure d s) = optJointInstrument (stdProj d) s`.
-/
theorem weylCovariantInstrumentOfMeasure_optVectorMeasure (d : ℕ) [NeZero d] (s : ℝ) :
    Matrix.weylCovariantInstrumentOfMeasure d (optVectorMeasure d s) =
      optJointInstrument (Matrix.stdProj d) s := by
  funext z; ext ρ a b
  rw [show optVectorMeasure d s = stdFourierMeasure d (fun _ ↦ 0) (paramA 2 d s)
      ((d : ℝ) * paramB s) from rfl, weylCovariantInstrumentOfMeasure_cov_pos,
    optJointInstrument_eq (Matrix.isSharpPOVM_stdProj d) s z ρ, ZMod.card d]

/-- Weyl–Heisenberg covariant vector measure `\tilde{S}^{(t)}` representing
`tildeJointInstrument (stdProj d) t` (line 1426). -/
def tildeVectorMeasure (d : ℕ) [NeZero d] (t : ℝ) (x : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  stdFourierMeasure d (fun _ ↦ 0) (paramB t) ((d : ℝ) * paramA 2 d t) x

/-- Definitional expansion of `tildeVectorMeasure`. -/
theorem tildeVectorMeasure_def (d : ℕ) [NeZero d] (t : ℝ) : tildeVectorMeasure d t =
    fun x ↦ ((d : ℂ)⁻¹) • (((paramB t : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) +
      (((if x = (0 : ZMod d) then (d : ℝ) * paramA 2 d t else 0 : ℝ) : ℂ)) •
        Matrix.fourierProj d 0) * Matrix.stdProj d 0 *
      ((paramB t : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) +
      (((if x = (0 : ZMod d) then (d : ℝ) * paramA 2 d t else 0 : ℝ) : ℂ)) •
        Matrix.fourierProj d 0)) := by rfl

/-- Pointwise evaluation of `tildeVectorMeasure d t x`. -/
@[simp, grind =]
theorem tildeVectorMeasure_apply (d : ℕ) [NeZero d] (t : ℝ) (x : ZMod d) :
    tildeVectorMeasure d t x = ((d : ℂ)⁻¹) • (((paramB t : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) +
      (((if x = (0 : ZMod d) then (d : ℝ) * paramA 2 d t else 0 : ℝ) : ℂ)) •
        Matrix.fourierProj d 0) * Matrix.stdProj d 0 *
      ((paramB t : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) +
      (((if x = (0 : ZMod d) then (d : ℝ) * paramA 2 d t else 0 : ℝ) : ℂ)) •
        Matrix.fourierProj d 0)) := by rfl

/-- Every matrix `tildeVectorMeasure d t x` is positive semidefinite. -/
theorem tildeVectorMeasure_posSemidef (d : ℕ) [NeZero d] (t : ℝ) (x : ZMod d) :
    (tildeVectorMeasure d t x).PosSemidef :=
  stdFourierMeasure_posSemidef d (fun _ ↦ 0) (paramB t) ((d : ℝ) * paramA 2 d t) x

/-- For `2 ≤ d` and `m₂ d ≤ t ≤ 1`, `∑ x, (tildeVectorMeasure d t x).trace = 1`. -/
theorem sum_trace_tildeVectorMeasure {d : ℕ} [NeZero d] (hd : 2 ≤ d) {t : ℝ}
    (hm : m₂ d ≤ t) (ht : t ≤ 1) : ∑ x : ZMod d, (tildeVectorMeasure d t x).trace = 1 :=
  sum_trace_stdFourierMeasure d (fun _ ↦ 0) (paramB t) (paramA 2 d t)
    (by have := ell_two_eq hd hm ht; linarith)

/-- `weylCovariantInstrumentOfMeasure d (tildeVectorMeasure d t) =`
`tildeJointInstrument (stdProj d) t`. -/
theorem weylCovariantInstrumentOfMeasure_tildeVectorMeasure (d : ℕ) [NeZero d] (t : ℝ) :
    Matrix.weylCovariantInstrumentOfMeasure d (tildeVectorMeasure d t) =
      tildeJointInstrument (Matrix.stdProj d) t := by
  funext z; ext ρ a b
  rw [show tildeVectorMeasure d t = stdFourierMeasure d (fun _ ↦ 0) (paramB t)
      ((d : ℝ) * paramA 2 d t) from rfl, weylCovariantInstrumentOfMeasure_cov_pos,
    tildeJointInstrument_eq (Matrix.isSharpPOVM_stdProj d) t z ρ, ZMod.card d, mul_comm (paramB t)]

/-- Weyl–Heisenberg covariant vector measure `\tilde{S}_-^{(t)}` representing
`minusJointInstrument (stdProj d) t` (lines 1427–1428). -/
def minusVectorMeasure (d : ℕ) [NeZero d] (t : ℝ) (x : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  ((d : ℂ)⁻¹) • (((paramB t : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) -
      (((if x = (0 : ZMod d) then (d : ℝ) * paramA 2 d t + 2 * paramB t else 0 : ℝ) : ℂ)) •
        Matrix.fourierProj d 0) * Matrix.stdProj d (-x) *
    ((paramB t : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) -
      (((if x = (0 : ZMod d) then (d : ℝ) * paramA 2 d t + 2 * paramB t else 0 : ℝ) : ℂ)) •
        Matrix.fourierProj d 0))

/-- Definitional expansion of `minusVectorMeasure`. -/
theorem minusVectorMeasure_def (d : ℕ) [NeZero d] (t : ℝ) : minusVectorMeasure d t =
    fun x ↦ ((d : ℂ)⁻¹) • (((paramB t : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) -
      (((if x = (0 : ZMod d) then (d : ℝ) * paramA 2 d t + 2 * paramB t else 0 : ℝ) : ℂ)) •
        Matrix.fourierProj d 0) * Matrix.stdProj d (-x) *
      ((paramB t : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) -
      (((if x = (0 : ZMod d) then (d : ℝ) * paramA 2 d t + 2 * paramB t else 0 : ℝ) : ℂ)) •
        Matrix.fourierProj d 0)) := by rfl

/-- Pointwise evaluation of `minusVectorMeasure d t x`. -/
@[simp, grind =]
theorem minusVectorMeasure_apply (d : ℕ) [NeZero d] (t : ℝ) (x : ZMod d) :
    minusVectorMeasure d t x = ((d : ℂ)⁻¹) • (((paramB t : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) -
      (((if x = (0 : ZMod d) then (d : ℝ) * paramA 2 d t + 2 * paramB t else 0 : ℝ) : ℂ)) •
        Matrix.fourierProj d 0) * Matrix.stdProj d (-x) *
      ((paramB t : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) -
      (((if x = (0 : ZMod d) then (d : ℝ) * paramA 2 d t + 2 * paramB t else 0 : ℝ) : ℂ)) •
        Matrix.fourierProj d 0)) := by rfl

private lemma minusVectorMeasure_eq_stdFourier (d : ℕ) [NeZero d] (t : ℝ) (x : ZMod d) :
    minusVectorMeasure d t x = stdFourierMeasure d (fun y ↦ -y) (paramB t)
      ((d : ℝ) * -(paramA 2 d t + (2 / (d : ℝ)) * paramB t)) x := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hK : ((paramB t : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) -
        (((if x = (0 : ZMod d) then (d : ℝ) * paramA 2 d t + 2 * paramB t else 0 : ℝ) : ℂ)) •
          Matrix.fourierProj d 0) = (paramB t : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) +
        (((if x = (0 : ZMod d) then (d : ℝ) * -(paramA 2 d t + 2 / (d : ℝ) * paramB t)
          else 0 : ℝ) : ℂ)) • Matrix.fourierProj d 0 := by
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hx : x = 0 <;> simp [hx]; field_simp [hd_ne]; ring
  rw [minusVectorMeasure_apply, stdFourierMeasure, hK]

/-- Every matrix `minusVectorMeasure d t x` is positive semidefinite. -/
theorem minusVectorMeasure_posSemidef (d : ℕ) [NeZero d] (t : ℝ) (x : ZMod d) :
    (minusVectorMeasure d t x).PosSemidef := by
  rw [minusVectorMeasure_eq_stdFourier]; exact stdFourierMeasure_posSemidef _ _ _ _ _

/-- For `2 ≤ d` and `m₂ d ≤ t ≤ 1`, `∑ x, (minusVectorMeasure d t x).trace = 1`. -/
theorem sum_trace_minusVectorMeasure {d : ℕ} [NeZero d] (hd : 2 ≤ d) {t : ℝ}
    (hm : m₂ d ≤ t) (ht : t ≤ 1) : ∑ x : ZMod d, (minusVectorMeasure d t x).trace = 1 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp_rw [minusVectorMeasure_eq_stdFourier]
  refine sum_trace_stdFourierMeasure d _ (paramB t) (-(paramA 2 d t + (2 / (d : ℝ)) * paramB t)) ?_
  have h1 := congrArg ((d : ℝ) * ·) (ell_two_eq hd hm ht)
  field_simp [hd_ne] at h1 ⊢; linear_combination (d : ℝ) * h1

/-- `weylCovariantInstrumentOfMeasure d (minusVectorMeasure d t) =`
`minusJointInstrument (stdProj d) t`. -/
theorem weylCovariantInstrumentOfMeasure_minusVectorMeasure (d : ℕ) [NeZero d] (t : ℝ) :
    Matrix.weylCovariantInstrumentOfMeasure d (minusVectorMeasure d t) =
      minusJointInstrument (Matrix.stdProj d) t := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hd_rne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  let c : ℝ := paramA 2 d t + (2 / (d : ℝ)) * paramB t; let b : ℝ := paramB t
  have hγ : ((d : ℝ) * paramA 2 d t + 2 * b : ℝ) = (d : ℝ) * c := by
    dsimp only [b, c]; field_simp [hd_rne]
  have hent (x u v : ZMod d) : minusVectorMeasure d t x u v = (d : ℂ)⁻¹ *
      (((if u = -x then (b : ℂ) else 0) - (if x = 0 then (c : ℂ) else 0)) *
        ((if v = -x then (b : ℂ) else 0) - (if x = 0 then (c : ℂ) else 0))) := by
    rw [minusVectorMeasure_apply, Matrix.smul_apply, smul_eq_mul, mul_stdProj_mul_apply]
    have hF (w : ZMod d) : ((b : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) -
        (((if x = (0 : ZMod d) then (d : ℝ) * paramA 2 d t + 2 * b else 0 : ℝ) : ℂ)) •
          Matrix.fourierProj d 0) w (-x) =
        (if w = -x then (b : ℂ) else 0) - (if x = 0 then (c : ℂ) else 0) := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, fourierProj_zero_apply,
        smul_eq_mul, hγ]; by_cases hx : x = 0 <;> simp [hx, mul_assoc]; field_simp [hd_ne]
    have hsymm : ((b : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) -
        (((if x = (0 : ZMod d) then (d : ℝ) * paramA 2 d t + 2 * b else 0 : ℝ) : ℂ)) •
          Matrix.fourierProj d 0) (-x) v =
        ((b : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) -
        (((if x = (0 : ZMod d) then (d : ℝ) * paramA 2 d t + 2 * b else 0 : ℝ) : ℂ)) •
          Matrix.fourierProj d 0) v (-x) := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, fourierProj_zero_apply,
        eq_comm (a := -x)]
    rw [hsymm, hF u, hF v]
  funext z; ext ρ a b'
  rw [Matrix.weylCovariantInstrumentOfMeasure_entry, minusJointInstrument_apply, ZMod.card d]
  have hQρQ : (Matrix.stdProj d z * ρ * Matrix.stdProj d z) a b' =
      if z = a ∧ z = b' then ρ z z else 0 := by
    rw [Matrix.mul_assoc, stdProj_mul_apply, mul_stdProj_apply]
    by_cases ha : z = a <;> by_cases hb : z = b' <;> simp [ha, hb]
  have hK : (((c : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) - (b : ℂ) • Matrix.stdProj d z) * ρ *
      ((c : ℂ) • (1 : Matrix (ZMod d) (ZMod d) ℂ) - (b : ℂ) • Matrix.stdProj d z)) a b' =
      (c : ℂ) ^ 2 * ρ a b' - (c : ℂ) * (b : ℂ) * (if z = a then ρ z b' else 0) -
        (c : ℂ) * (b : ℂ) * (if z = b' then ρ a z else 0) +
        (b : ℂ) ^ 2 * (if z = a ∧ z = b' then ρ z z else 0) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, stdProj_mul_apply,
      mul_stdProj_apply, hQρQ]; ring
  change _ = ((d : ℂ)⁻¹ • (_ + (((c : ℂ) • 1 - (b : ℂ) • Matrix.stdProj d z) * ρ *
    ((c : ℂ) • 1 - (b : ℂ) • Matrix.stdProj d z)))) a b'
  rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    trace_mul_one_sub_stdProj, hK, Matrix.stdProj_apply]
  have hza (x : ZMod d) : (z - a - x = -x) ↔ z = a :=
    ⟨fun h ↦ by linear_combination h, fun h ↦ by subst h; ring⟩
  have hzb (x : ZMod d) : (z - b' - x = -x) ↔ z = b' :=
    ⟨fun h ↦ by linear_combination h, fun h ↦ by subst h; ring⟩
  set p : ℂ := if z = a then (b : ℂ) else 0; set q : ℂ := if z = b' then (b : ℂ) else 0
  have hexp (x : ZMod d) : ρ (a + x) (b' + x) * ((d : ℂ)⁻¹ *
      (((if z - a - x = -x then (b : ℂ) else 0) - (if x = 0 then (c : ℂ) else 0)) *
        ((if z - b' - x = -x then (b : ℂ) else 0) - (if x = 0 then (c : ℂ) else 0)))) =
      (d : ℂ)⁻¹ * (ρ (a + x) (b' + x) * (p * q) +
        if x = 0 then ρ a b' * ((c : ℂ) ^ 2 - (c : ℂ) * p - (c : ℂ) * q) else 0) := by
    simp only [hza, hzb]
    by_cases hx : x = 0 <;> simp only [hx, ↓reduceIte, p, q, sub_zero, add_zero] <;> ring
  simp_rw [hent, hexp, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]; congr 1
  by_cases ha : z = a <;> by_cases hb : z = b'
  · have hab : a = b' := ha.symm.trans hb; subst ha hab
    rw [← Finset.sum_mul, sum_diag_addLeft]; simp [p, q]; ring
  · subst ha; simp [p, q, hb]; ring
  · subst hb; simp [p, q, ha]; ring
  · simp [p, q, ha, hb, mul_comm]

/-- Weyl–Heisenberg covariant vector measure `S_\Lcorner` representing
`cornerJointInstrument (stdProj d)` for `3 ≤ d` (lines 1429–1430). -/
def cornerVectorMeasure (d : ℕ) [NeZero d] (x : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  ((1 / ((d : ℝ) + 1) : ℝ) : ℂ) •
    ((if x = 0 then ((1 / ((d : ℝ) - 2) : ℝ) : ℂ) else 0) •
        (1 - ((d / ((d : ℝ) - 1) : ℝ) : ℂ) • (Matrix.stdProj d 0 - Matrix.fourierProj d 0) ^ 2) +
      (if x = 0 then 0 else (((d : ℝ) / ((d : ℝ) - 1) ^ 2 : ℝ) : ℂ)) • (1 - Matrix.stdProj d 0))

/-- Definitional expansion of `cornerVectorMeasure`. -/
theorem cornerVectorMeasure_def (d : ℕ) [NeZero d] : cornerVectorMeasure d =
    fun x ↦ ((1 / ((d : ℝ) + 1) : ℝ) : ℂ) •
      ((if x = 0 then ((1 / ((d : ℝ) - 2) : ℝ) : ℂ) else 0) •
          (1 - ((d / ((d : ℝ) - 1) : ℝ) : ℂ) •
            (Matrix.stdProj d 0 - Matrix.fourierProj d 0) ^ 2) +
        (if x = 0 then 0 else (((d : ℝ) / ((d : ℝ) - 1) ^ 2 : ℝ) : ℂ)) •
          (1 - Matrix.stdProj d 0)) := by rfl

/-- Pointwise evaluation of `cornerVectorMeasure d x`. -/
@[simp, grind =]
theorem cornerVectorMeasure_apply (d : ℕ) [NeZero d] (x : ZMod d) :
    cornerVectorMeasure d x = ((1 / ((d : ℝ) + 1) : ℝ) : ℂ) •
      ((if x = 0 then ((1 / ((d : ℝ) - 2) : ℝ) : ℂ) else 0) •
          (1 - ((d / ((d : ℝ) - 1) : ℝ) : ℂ) •
            (Matrix.stdProj d 0 - Matrix.fourierProj d 0) ^ 2) +
        (if x = 0 then 0 else (((d : ℝ) / ((d : ℝ) - 1) ^ 2 : ℝ) : ℂ)) •
          (1 - Matrix.stdProj d 0)) := by rfl

/-- For `3 ≤ d`, every matrix `cornerVectorMeasure d x` is positive semidefinite. -/
theorem cornerVectorMeasure_posSemidef {d : ℕ} [NeZero d] (hd : 3 ≤ d) (x : ZMod d) :
    (cornerVectorMeasure d x).PosSemidef := by
  obtain ⟨hd_ne, hdm1, _, _, _⟩ := corner_dim_ne_zero hd
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hQPQ : Matrix.stdProj d 0 * Matrix.fourierProj d 0 * Matrix.stdProj d 0 =
      (d : ℂ)⁻¹ • Matrix.stdProj d 0 := by
    ext i j; rw [mul_stdProj_apply]; by_cases hj : 0 = j
    · subst hj; rw [stdProj_mul_apply, fourierProj_zero_apply]
      by_cases hi : 0 = i <;> simp [hi, Matrix.stdProj_apply]
    · simp [hj, Matrix.stdProj_apply]
  have hPQP : Matrix.fourierProj d 0 * Matrix.stdProj d 0 * Matrix.fourierProj d 0 =
      (d : ℂ)⁻¹ • Matrix.fourierProj d 0 := by ext i j; simp [mul_stdProj_mul_apply]
  let D : Matrix (ZMod d) (ZMod d) ℂ := Matrix.stdProj d 0 - Matrix.fourierProj d 0
  have hD3 : D * (D * D) = (1 - (d : ℂ)⁻¹) • D := by
    simp only [D, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
      (Matrix.isSharpPOVM_stdProj d).mul_self 0, (Matrix.isSharpPOVM_fourierProj d).mul_self 0,
      hQPQ, hPQP]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  let R : Matrix (ZMod d) (ZMod d) ℂ := ((d / ((d : ℝ) - 1) : ℝ) : ℂ) • (D ^ 2)
  have hR_idem : R * R = R := by
    have h4 : D ^ 2 * D ^ 2 = (1 - (d : ℂ)⁻¹) • D ^ 2 := by
      calc (D ^ 2) * (D ^ 2) = D * (D * (D * D)) := by simp only [sq, Matrix.mul_assoc]
        _ = (1 - (d : ℂ)⁻¹) • D ^ 2 := by rw [hD3, Matrix.mul_smul, sq D]
    simp only [R, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h4]
    congr 1; push_cast; field_simp [hd_ne, hdm1]
  have hR_herm : Rᴴ = R := by
    have hQH := ((Matrix.isSharpPOVM_stdProj d).isPOVM.posSemidef 0).isHermitian.eq
    simp [R, D, sq, hQH, (Matrix.posSemidef_fourierProj d 0).isHermitian.eq]
  have h1R_psd : (1 - R).PosSemidef := by
    have hidem : (1 - R)ᴴ * (1 - R) = 1 - R := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hR_herm]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hR_idem]; abel
    rw [← hidem]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have h1Q_psd : (1 - Matrix.stdProj d 0).PosSemidef := by
    rw [← Matrix.le_iff]; exact (Matrix.isSharpPOVM_stdProj d).isPOVM.le_one 0
  rw [cornerVectorMeasure_apply]; by_cases hx : x = 0
  · simp only [hx, ↓reduceIte, zero_smul, add_zero, ofReal_smul_matrix]
    exact (h1R_psd.smul (div_nonneg zero_le_one (by linarith))).smul (by positivity)
  · simp only [hx, ↓reduceIte, zero_smul, zero_add, ofReal_smul_matrix]
    exact (h1Q_psd.smul (by positivity)).smul (by positivity)

/-- For `3 ≤ d`, `∑ x, (cornerVectorMeasure d x).trace = 1`. -/
theorem sum_trace_cornerVectorMeasure {d : ℕ} [NeZero d] (hd : 3 ≤ d) :
    ∑ x : ZMod d, (cornerVectorMeasure d x).trace = 1 := by
  obtain ⟨hd_ne, hdm1, hdm2, hdp1, _⟩ := corner_dim_ne_zero hd
  have hQtr := (Matrix.isSharpPOVM_stdProj d).trace_eq_one 0
  have hQPtr : (Matrix.stdProj d 0 * Matrix.fourierProj d 0).trace = (d : ℂ)⁻¹ := by
    rw [(Matrix.areMutuallyUnbiasedPOVMs_iff _ _).mp
      (Matrix.areMutuallyUnbiasedPOVMs_stdProj_fourierProj d) 0 0, ZMod.card d]
  have h1tr : (1 : Matrix (ZMod d) (ZMod d) ℂ).trace = d := by simp [ZMod.card d]
  have hRtr : (1 - ((d / ((d : ℝ) - 1) : ℝ) : ℂ) •
      (Matrix.stdProj d 0 - Matrix.fourierProj d 0) ^ 2).trace = (d : ℂ) - 2 := by
    have hsq : ((Matrix.stdProj d 0 - Matrix.fourierProj d 0) ^ 2).trace = 2 - 2 * (d : ℂ)⁻¹ := by
      rw [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        (Matrix.isSharpPOVM_stdProj d).mul_self 0, (Matrix.isSharpPOVM_fourierProj d).mul_self 0,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, hQtr,
        (Matrix.isSharpPOVM_fourierProj d).trace_eq_one 0, hQPtr,
        Matrix.trace_mul_comm (Matrix.fourierProj d 0) (Matrix.stdProj d 0), hQPtr]; ring
    rw [Matrix.trace_sub, Matrix.trace_smul, h1tr, hsq, smul_eq_mul]
    push_cast; field_simp [hd_ne, hdm1]
  have htr (x : ZMod d) : (cornerVectorMeasure d x).trace = ((1 / ((d : ℝ) + 1) : ℝ) : ℂ) *
      ((if x = 0 then ((1 / ((d : ℝ) - 2) : ℝ) : ℂ) * ((d : ℂ) - 2) else 0) +
        (if x = 0 then 0 else (((d : ℝ) / ((d : ℝ) - 1) ^ 2 : ℝ) : ℂ) * ((d : ℂ) - 1))) := by
    rw [cornerVectorMeasure_apply, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, hRtr, Matrix.trace_sub, h1tr, hQtr, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    by_cases hx : x = 0 <;> simp [hx]
  have hs1 : ∑ x : ZMod d, (if x = 0 then ((1 / ((d : ℝ) - 2) : ℝ) : ℂ) * ((d : ℂ) - 2) else 0) =
      1 := by
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h]
    push_cast; field_simp [hdm2]
  have hs2 : ∑ x : ZMod d,
      (if x = 0 then (0 : ℂ) else (((d : ℝ) / ((d : ℝ) - 1) ^ 2 : ℝ) : ℂ) * ((d : ℂ) - 1)) =
      (d : ℂ) := by
    have hconst (x : ZMod d) :
        (if x = 0 then (0 : ℂ) else (((d : ℝ) / ((d : ℝ) - 1) ^ 2 : ℝ) : ℂ) * ((d : ℂ) - 1)) =
          (d : ℂ) / ((d : ℂ) - 1) - (if x = 0 then (d : ℂ) / ((d : ℂ) - 1) else 0) := by
      by_cases hx : x = 0 <;> simp [hx]; field_simp [hdm1]
    simp_rw [hconst, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card d,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    field_simp [hdm1]
  simp_rw [htr]; rw [← Finset.mul_sum, Finset.sum_add_distrib, hs1, hs2]
  push_cast; field_simp [hdp1]; ring

private lemma cornerVectorMeasure_sq_entry (d : ℕ) [NeZero d] (u v : ZMod d) :
    ((Matrix.stdProj d 0 - Matrix.fourierProj d 0) ^ 2) u v =
      (if u = 0 ∧ v = 0 then (1 : ℂ) else 0) + (d : ℂ)⁻¹ -
        (if u = 0 then (d : ℂ)⁻¹ else 0) - (if v = 0 then (d : ℂ)⁻¹ else 0) := by
  rw [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    (Matrix.isSharpPOVM_stdProj d).mul_self 0, (Matrix.isSharpPOVM_fourierProj d).mul_self 0]
  have hQP : (Matrix.stdProj d 0 * Matrix.fourierProj d 0) u v =
      if u = 0 then (d : ℂ)⁻¹ else 0 := by
    rw [stdProj_mul_apply, fourierProj_zero_apply]; by_cases hu : u = 0 <;> simp [hu, eq_comm]
  have hPQ : (Matrix.fourierProj d 0 * Matrix.stdProj d 0) u v =
      if v = 0 then (d : ℂ)⁻¹ else 0 := by
    rw [mul_stdProj_apply, fourierProj_zero_apply]; by_cases hv : v = 0 <;> simp [hv, eq_comm]
  simp only [Matrix.sub_apply, Matrix.stdProj_apply, fourierProj_zero_apply, hQP, hPQ]
  by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> simp [hu, hv, eq_comm]

/-- For `3 ≤ d`, `weylCovariantInstrumentOfMeasure d (cornerVectorMeasure d) =`
`cornerJointInstrument (stdProj d)`. -/
theorem weylCovariantInstrumentOfMeasure_cornerVectorMeasure {d : ℕ} [NeZero d] (hd : 3 ≤ d) :
    Matrix.weylCovariantInstrumentOfMeasure d (cornerVectorMeasure d) =
      cornerJointInstrument (Matrix.stdProj d) := by
  obtain ⟨hd_ne, hdm1, hdm2, hdp1, hd2m1⟩ := corner_dim_ne_zero hd
  funext z; ext ρ a b
  rw [Matrix.weylCovariantInstrumentOfMeasure_entry, cornerJointInstrument_apply, ZMod.card d]
  have hsumQ : (∑ w : ZMod d, (ρ * Matrix.stdProj d w).trace • Matrix.stdProj d w) a b =
      if a = b then ρ a a else 0 := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, trace_mul_stdProj,
      Matrix.stdProj_apply]
    by_cases hab : a = b
    · subst hab; rw [Finset.sum_eq_single a (fun w _ hw ↦ by simp [hw]) (by simp)]; simp
    · simp only [hab, ↓reduceIte]
      exact Finset.sum_eq_zero fun w _ ↦ by by_cases hw : w = a <;> simp [hw, hab]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
    stdProj_mul_apply, mul_stdProj_apply, trace_mul_stdProj, trace_mul_one_sub_stdProj,
    Matrix.stdProj_apply, show (∑ w : ZMod d, ρ w w • Matrix.stdProj d w) a b =
      if a = b then ρ a a else 0 from by simpa [trace_mul_stdProj] using hsumQ]
  let c₀ : ℂ := 1 / (((d : ℂ) + 1) * ((d : ℂ) - 1))
  let c₁ : ℂ := (d : ℂ) / (((d : ℂ) + 1) * ((d : ℂ) - 1) ^ 2)
  have hdiag (x u : ZMod d) : cornerVectorMeasure d x u u =
      if x = 0 then (if u = 0 then 0 else c₀) else (if u = 0 then 0 else c₁) := by
    rw [cornerVectorMeasure_apply]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, ↓reduceIte,
      cornerVectorMeasure_sq_entry, Matrix.stdProj_apply, smul_eq_mul]
    by_cases hx : x = 0 <;> by_cases hu : u = 0 <;>
      simp only [hx, hu, ↓reduceIte, and_self, add_zero, zero_add, zero_mul, sub_zero, mul_one,
        c₀, c₁, eq_comm (a := (0 : ZMod d))]
    · push_cast; field_simp [hd_ne, hdm1, hdm2, hdp1]; ring
    · push_cast; field_simp [hd_ne, hdm1, hdm2, hdp1]; ring
    · push_cast; field_simp [hd_ne, hdm1, hdm2, hdp1]; ring
    · push_cast; field_simp [hd_ne, hdm1, hdm2, hdp1]
  by_cases hab : a = b
  · subst hab; by_cases haz : a = z
    · subst haz
      have hterm (x : ZMod d) :
          ρ (a + x) (a + x) * cornerVectorMeasure d x (a - a - x) (a - a - x) =
            c₁ * ρ (a + x) (a + x) - (if x = 0 then c₁ * ρ a a else 0) := by
        rw [sub_self, zero_sub, hdiag]; by_cases hx : x = 0 <;> simp [hx, neg_eq_zero, mul_comm]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]; rw [sum_diag_addLeft]
      simp only [↓reduceIte, c₁, and_self]; push_cast; field_simp [hd_ne, hdm1, hdm2, hdp1, hd2m1]
      ring
    · have hza : z - a ≠ 0 := sub_ne_zero.mpr (Ne.symm haz)
      have hterm (x : ZMod d) :
          ρ (a + x) (a + x) * cornerVectorMeasure d x (z - a - x) (z - a - x) =
            c₁ * ρ (a + x) (a + x) + (if x = 0 then (c₀ - c₁) * ρ a a else 0) -
              (if x = z - a then c₁ * ρ z z else 0) := by
        rw [hdiag]; by_cases hx0 : x = 0
        · subst hx0; simp [hza, hza.symm]; ring
        · by_cases hxza : x = z - a
          · subst hxza; simp [hx0, mul_comm]
          · simp [hx0, hxza, show z - a - x ≠ 0 from fun h ↦ hxza (by linear_combination -h),
              mul_comm]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]; rw [sum_diag_addLeft]
      simp only [Ne.symm haz, ↓reduceIte, c₀, c₁, and_self]
      push_cast; field_simp [hd_ne, hdm1, hdm2, hdp1, hd2m1]; ring
  · simp only [hab, ↓reduceIte]
    have hzero (x : ZMod d) (hx : x ≠ 0) :
        cornerVectorMeasure d x (z - a - x) (z - b - x) = 0 := by
      have hne1 : z - a - x ≠ z - b - x := fun h ↦ hab (by linear_combination -h)
      have hne2 : ¬(z - a - x = 0 ∧ z - b - x = 0) :=
        fun ⟨h1, h2⟩ ↦ hab (by linear_combination -h1 + h2)
      simp [cornerVectorMeasure_apply, hx, hne1, hne2, eq_comm]
    rw [Finset.sum_eq_single 0 (fun x _ hx ↦ by rw [hzero x hx, mul_zero]) (by simp),
      cornerVectorMeasure_apply]
    simp only [↓reduceIte, zero_smul, add_zero, sub_zero, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, cornerVectorMeasure_sq_entry, smul_eq_mul,
      show z - a ≠ z - b from fun h ↦ hab (by linear_combination -h),
      show z - a = 0 ↔ z = a from sub_eq_zero, show z - b = 0 ↔ z = b from sub_eq_zero]
    by_cases ha : z = a <;> by_cases hb : z = b
    · exact absurd (ha.symm.trans hb) hab
    · subst ha; simp only [hb, ↓reduceIte, true_and, mul_zero, sub_zero]
      push_cast; field_simp [hd_ne, hdm1, hdm2, hdp1, hd2m1]; ring
    · subst hb; simp only [ha, ↓reduceIte, false_and, mul_zero, sub_zero]
      push_cast; field_simp [hd_ne, hdm1, hdm2, hdp1, hd2m1]; ring
    · simp only [ha, hb, ↓reduceIte, false_and, mul_zero, add_zero, sub_zero]
      push_cast; field_simp [hd_ne, hdm1, hdm2, hdp1, hd2m1]; ring

/-- For `3 ≤ Fintype.card n` and any sharp meter `Q : X → Matrix n n ℂ`,
`cornerJointInstrument Q` is a quantum instrument. -/
theorem isQuantumInstrument_cornerJointInstrument {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (hcard : 3 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) : Matrix.IsQuantumInstrument (cornerJointInstrument Q) := by
  have : NeZero (Fintype.card n) := ⟨by omega⟩
  obtain ⟨e, U, _, hUU2, hQeq⟩ := exists_unitary_conj_eq_stdProj hQ
  have hCP_std (w : ZMod (Fintype.card n)) :
      Matrix.IsCompletelyPositiveMap
        (cornerJointInstrument (Matrix.stdProj (Fintype.card n)) w) := by
    rw [← weylCovariantInstrumentOfMeasure_cornerVectorMeasure hcard]
    exact (Matrix.isQuantumInstrument_weylCovariantInstrumentOfMeasure_of
      (cornerVectorMeasure_posSemidef hcard)
      (sum_trace_cornerVectorMeasure hcard)).isCompletelyPositiveMap w
  have hconj (x : X) : cornerJointInstrument Q x = Matrix.unitaryChannel U ∘ₗ
      cornerJointInstrument (Matrix.stdProj (Fintype.card n)) (e x) ∘ₗ
      Matrix.unitaryChannel Uᴴ := by
    ext ρ i j
    simp only [LinearMap.comp_apply, Matrix.unitaryChannel_apply,
      Matrix.conjTranspose_conjTranspose, cornerJointInstrument_apply, ZMod.card]
    have hmul (A : Matrix (ZMod (Fintype.card n)) (ZMod (Fintype.card n)) ℂ) :
        U * (A * (Uᴴ * ρ * U)) * Uᴴ = (U * A * Uᴴ) * ρ := by
      simp only [← Matrix.mul_assoc]; rw [Matrix.mul_assoc _ U Uᴴ, hUU2, Matrix.mul_one]
    have hmulR (A : Matrix (ZMod (Fintype.card n)) (ZMod (Fintype.card n)) ℂ) :
        U * ((Uᴴ * ρ * U) * A) * Uᴴ = ρ * (U * A * Uᴴ) := by
      rw [show U * ((Uᴴ * ρ * U) * A) * Uᴴ = (U * Uᴴ) * ρ * (U * A * Uᴴ) by
        simp only [Matrix.mul_assoc], hUU2, Matrix.one_mul]
    have hid : U * (Uᴴ * ρ * U) * Uᴴ = ρ := by
      rw [← Matrix.mul_assoc U, ← Matrix.mul_assoc U, hUU2, Matrix.one_mul, Matrix.mul_assoc, hUU2,
        Matrix.mul_one]
    have htr (w : X) :
        ((Uᴴ * ρ * U) * Matrix.stdProj (Fintype.card n) (e w)).trace = (ρ * Q w).trace := by
      rw [show (Uᴴ * ρ * U) * Matrix.stdProj (Fintype.card n) (e w) =
          Uᴴ * (ρ * (U * Matrix.stdProj (Fintype.card n) (e w))) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm Uᴴ, Matrix.mul_assoc ρ _ Uᴴ, ← hQeq w]
    have htrU : (Uᴴ * ρ * U).trace = ρ.trace := by
      rw [Matrix.mul_assoc Uᴴ, Matrix.trace_mul_comm Uᴴ, Matrix.mul_assoc, hUU2, Matrix.mul_one]
    have hsum : U * (∑ w : ZMod (Fintype.card n),
        ((Uᴴ * ρ * U) * Matrix.stdProj (Fintype.card n) w).trace •
          Matrix.stdProj (Fintype.card n) w) * Uᴴ = ∑ z : X, (ρ * Q z).trace • Q z := by
      rw [Matrix.mul_sum, Matrix.sum_mul, ← Equiv.sum_comp e]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, htr w, hQeq w]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_one, Matrix.trace_sub, hmul, hmulR, hid, htr, htrU, hsum,
      hQeq x, hUU2]
  refine (Matrix.isQuantumInstrument_iff _).mpr ⟨fun x ↦ ?_, ?_⟩
  · rw [hconj x]
    exact (Matrix.IsCompletelyPositiveMap.unitaryChannel U).comp
      ((hCP_std (e x)).comp (Matrix.IsCompletelyPositiveMap.unitaryChannel Uᴴ))
  · rw [sum_cornerJointInstrument hcard hQ]
    exact Matrix.isTracePreservingMap_depolarizingMap n (m₂ (Fintype.card n))

/-- For `3 ≤ Fintype.card n` and any sharp meter `Q : X → Matrix n n ℂ`,
`cornerJointInstrument Q` is a joint instrument for
`(uniformNoisyMeter Q (m₁ d), depolarizingMap n (m₂ d))`. -/
theorem isJointInstrument_cornerJointInstrument {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (hcard : 3 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) :
    Matrix.IsJointInstrument (cornerJointInstrument Q)
      (Matrix.uniformNoisyMeter Q (m₁ (Fintype.card n)))
      (Matrix.depolarizingMap n (m₂ (Fintype.card n))) :=
  (Matrix.isJointInstrument_iff _ _ _).mpr ⟨isQuantumInstrument_cornerJointInstrument hcard hQ,
    fun x ↦ adjointMap_cornerJointInstrument_one hcard hQ x,
    sum_cornerJointInstrument hcard hQ⟩

end JointInstrumentsAndMeasures

end Papers.arxiv_2502_19871
