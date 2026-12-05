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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Joint Meters and Sequential Lüders Realizations

Explicit square roots of uniformly noisy sharp meters, optimal and corner joint meters for
mutually unbiased sharp meters (`\Go^{(s)}`, `\tilde{\Go}^{(t)}`, `\Go^{(s)}_-`, `\Go_\Lcorner`),
and their sequential realizations via Lüders instruments and conditional state postprocessings for
`Papers/arxiv-2502.19871` (Carmeli, Heinosaari, Toigo, *Postponing the choice: advantage of
deferred measurements in quantum information processing*, `arXiv:2502.19871v1`).

## Main declarations

- Square root of uniformly noisy sharp meters: `sqrtUniformNoisySharpMeter`,
  `posSemidef_sqrtUniformNoisySharpMeter`, `sqrtUniformNoisySharpMeter_mul_self`,
  `sqrtUniformNoisySharpMeter_at_m₁`.
- Extremal joint meters: `optJointMeter`, `tildeJointMeter`, `minusJointMeter`,
  `cornerJointMeter`, `spanProjMUB`, their expansions, marginals, and `Matrix.IsJointMeter`
  theorems across nonnegative, negative, qubit (`d = 2`), and corner (`d ≥ 3`) regimes.
- Sequential realizations & Lüders instruments: `sharpLudersInstrument`,
  `reflectionPostprocess`, `reflectionLudersInstrument`, `paperCornerPostprocess`,
  `cornerPostprocess`, `cornerLudersInstrument`, together with their channel/instrument proofs and
  sequential joint-meter realizations.

## Source correspondence

Corresponds to `CHT_postponing_choice.tex`:
- Section 2.2 (`\eqref{eq:Q1/2}`, `\eqref{eq:optGo}`, `\eqref{eq:optGo_margins}`):
  `sqrtUniformNoisySharpMeter`, `optJointMeter`.
- Section 3.2 (`\eqref{eq:Luders}`, `\eqref{eq:Luders+P}`, and line 894):
  `sharpLudersInstrument`, `sequentialMeter_sharpLudersInstrument`,
  `isJointInstrument_sharpLudersInstrument_of_qp_eq`.
- Section 4.2 (`\eqref{eq:tildeGo}`, `\eqref{eq:Gominus}`, `\eqref{eq:Gocorner}`, and lines
  1274–1311): `tildeJointMeter`, `minusJointMeter`, `cornerJointMeter`, `reflectionPostprocess`,
  `reflectionLudersInstrument`, `cornerPostprocess`, `cornerLudersInstrument`.

## Formalization Notes

1. **Section 3.2 (line 894)**: The paper states that when `(s, t)` attains equality in
   `\eqref{eq:QI_comp}` (`k = 2`, factor `2 / d`), the Lüders instrument `\eqref{eq:Luders}` is a
   joint instrument for `\Qo_s` and `I'_t`. In fact, `\eqref{eq:Luders}` sums to
   `I'_{1 - a_1(s)^2}` (not `I'_{1 - a_2(s)^2}`), so it realizes `(\Qo_s, I'_t)` iff `(s, t)`
   attains equality in `\eqref{eq:QP_comp}` (`k = 1`, factor `2 / √d`). We formalize both the
   counterexample at `(2/3, 2/3)` in dimension `2`
   (`not_isJointInstrument_sharpLudersInstrument_of_qi_eq`) and the repaired theorem
   (`isJointInstrument_sharpLudersInstrument_of_qp_eq`).
2. **Section 4.2 (lines 1306–1310)**: For `d ≥ 3`, the paper defines the conditional
   postprocessing `\Pi(\cdot | x)` at line 1306 with prefactor `1 / (d - 2)` and Kraus-like
   operators `(1 / (d - 1)) \id - \Qo(z)` (`z ≠ x`). That map fails trace preservation on every
   input (`\Pi^\dag(\id | x) = (d - 1)^{-1} (\id - \Qo(x)) + ((d - 1)(d - 2))^{-1} \Qo(x)`),
   even in `d = 3` where it equals `(1 / 2) \id`, and yields `(d - 1)^{-1} \Go_\Lcorner` instead
   of `\Go_\Lcorner`. We formalize the counterexample in `d = 3`
   (`not_isQuantumChannel_paperCornerPostprocess`) and the repaired quantum channel
   `cornerPostprocess` obtained by multiplying the `z ≠ x` sum by `(d - 1) / (d - 2)` and adding
   `((d - 3) / (d - 2)) \Qo(x) \rho \Qo(x)`, which is TP and CP for all `d ≥ 3` and strictly
   realizes `\Go_\Lcorner` (`sequentialMeter_cornerLudersInstrument`).
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2502_19871

/-! ### 1. Explicit Square Root of Uniformly Noisy Sharp Meters -/

section SqrtSharpMeter

private lemma sharp_mul_matrix_mul_sharp {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) (x : X) (A : Matrix n n ℂ) :
    Q x * A * Q x = (A * Q x).trace • Q x := by
  classical
  obtain ⟨b, hb⟩ := (Matrix.isSharpPOVM_iff_exists_orthonormalBasis Q).mp hQ
  rw [hb x]; ext i j
  simp only [Matrix.mul_apply, Matrix.ketBraProj_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma sharp_conjTranspose {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) (x : X) : (Q x)ᴴ = Q x :=
  (hQ.isPOVM.posSemidef x).isHermitian.eq

private lemma sharp_mul_of_ne {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) {x z : X} (hxz : x ≠ z) :
    Q x * Q z = 0 := by
  classical
  obtain ⟨b, hb⟩ := (Matrix.isSharpPOVM_iff_exists_orthonormalBasis Q).mp hQ
  rw [hb x, hb z, Matrix.ketBraProj_mul_ketBraProj,
    orthonormal_iff_ite.mp b.orthonormal x z, ite_eq_right_iff.mpr fun h ↦ absurd h hxz,
    zero_smul]

private lemma sharp_mub_sharp {X Y n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ}
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) (x : X) (y : Y) :
    Q x * P y * Q x = ((Fintype.card n : ℂ)⁻¹) • Q x := by
  rw [sharp_mul_matrix_mul_sharp hQ x (P y), Matrix.trace_mul_comm,
    (Matrix.areMutuallyUnbiasedPOVMs_iff Q P).mp hMUB x y]

private lemma paramA_sq_add_cross {n : Type*} [Fintype n] (hcard : 2 ≤ Fintype.card n) {s : ℝ}
    (hms : m₁ (Fintype.card n) ≤ s) (hs1 : s ≤ 1) :
    paramA 1 (Fintype.card n) s ^ 2 +
      (2 / Real.sqrt (Fintype.card n)) * paramA 1 (Fintype.card n) s * paramB s = s := by
  have hms' : -(1 / (((Fintype.card n : ℝ) ^ 1) - 1)) ≤ s := by simpa [m₁_def, pow_one] using hms
  have hell := paramA_sq_add_paramB_sq_add (by decide : 1 ≤ 1) hcard hms' hs1
  simp only [pow_one] at hell; have := paramB_sq hs1; linarith

private lemma paramB_div_sqrt_sq {n : Type*} [Fintype n] (s : ℝ) :
    (paramB s / Real.sqrt (Fintype.card n)) * (paramB s / Real.sqrt (Fintype.card n)) =
      paramB s ^ 2 / Fintype.card n := by
  rw [← sq, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

private lemma corner_denom_ne {n : Type*} [Fintype n] (hcard : 3 ≤ Fintype.card n) :
    (Fintype.card n : ℂ) ≠ 0 ∧ (Fintype.card n : ℂ) - 1 ≠ 0 ∧ (Fintype.card n : ℂ) - 2 ≠ 0 :=
  ⟨Nat.cast_ne_zero.mpr (by omega),
    sub_ne_zero.mpr (by exact_mod_cast (by omega : Fintype.card n ≠ 1)),
    sub_ne_zero.mpr (by exact_mod_cast (by omega : Fintype.card n ≠ 2))⟩

/-- Explicit matrix square root `\Qo_s(x)^{1/2} = a_1(s) \Qo(x) + (b(s) / √d) \id` of a uniformly
noisy sharp meter (`\eqref{eq:Q1/2}`). -/
def sqrtUniformNoisySharpMeter {X n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (s : ℝ) (x : X) : Matrix n n ℂ :=
  (paramA 1 (Fintype.card n) s : ℂ) • Q x +
    ((paramB s / Real.sqrt (Fintype.card n) : ℝ) : ℂ) • (1 : Matrix n n ℂ)

/-- Definitional expansion of `sqrtUniformNoisySharpMeter`. -/
theorem sqrtUniformNoisySharpMeter_def {X n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (s : ℝ) :
    sqrtUniformNoisySharpMeter Q s = fun x ↦ (paramA 1 (Fintype.card n) s : ℂ) • Q x +
      ((paramB s / Real.sqrt (Fintype.card n) : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by rfl

/-- Pointwise evaluation of `sqrtUniformNoisySharpMeter`. -/
@[simp, grind =]
theorem sqrtUniformNoisySharpMeter_apply {X n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (s : ℝ) (x : X) :
    sqrtUniformNoisySharpMeter Q s x = (paramA 1 (Fintype.card n) s : ℂ) • Q x +
      ((paramB s / Real.sqrt (Fintype.card n) : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by rfl

/-- For a sharp meter `Q`, `sqrtUniformNoisySharpMeter Q s x` is Hermitian. -/
theorem isHermitian_sqrtUniformNoisySharpMeter {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) (s : ℝ) (x : X) :
    (sqrtUniformNoisySharpMeter Q s x).IsHermitian := by
  rw [sqrtUniformNoisySharpMeter_apply]
  exact .add (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, sharp_conjTranspose hQ x,
      Complex.star_def, Complex.conj_ofReal])
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal])

/-- Conjugate transpose of `sqrtUniformNoisySharpMeter Q s x` is itself when `Q` is sharp. -/
theorem conjTranspose_sqrtUniformNoisySharpMeter {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) (s : ℝ) (x : X) :
    (sqrtUniformNoisySharpMeter Q s x)ᴴ = sqrtUniformNoisySharpMeter Q s x :=
  (isHermitian_sqrtUniformNoisySharpMeter hQ s x).eq

/-- For a sharp meter `Q`, `sqrtUniformNoisySharpMeter Q s x` is positive semidefinite for all
`s`. -/
theorem posSemidef_sqrtUniformNoisySharpMeter {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) (s : ℝ) (x : X) :
    (sqrtUniformNoisySharpMeter Q s x).PosSemidef := by
  have hc1 : 0 ≤ paramA 1 (Fintype.card n) s + paramB s / Real.sqrt (Fintype.card n) := by
    simpa [pow_one, one_div, inv_mul_eq_div] using
      paramA_add_inv_sqrt_mul_paramB_nonneg 1 (Fintype.card n) s
  have hc2 : 0 ≤ paramB s / Real.sqrt (Fintype.card n) :=
    div_nonneg (paramB_nonneg s) (Real.sqrt_nonneg _)
  have hdecomp : sqrtUniformNoisySharpMeter Q s x =
      (paramA 1 (Fintype.card n) s + paramB s / Real.sqrt (Fintype.card n)) • Q x +
        (paramB s / Real.sqrt (Fintype.card n)) • (1 - Q x) := by
    ext i j; simp only [sqrtUniformNoisySharpMeter_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; push_cast; ring
  have h1Q : (1 - Q x).PosSemidef := by rw [← Matrix.le_iff]; exact hQ.isPOVM.le_one x
  rw [hdecomp]; exact ((hQ.isPOVM.posSemidef x).smul hc1).add (h1Q.smul hc2)

/-- Squaring `sqrtUniformNoisySharpMeter Q s x` recovers `Matrix.uniformNoisyMeter Q s x` for all
`2 ≤ Fintype.card n` and `s ∈ [m₁ d, 1]`. -/
theorem sqrtUniformNoisySharpMeter_mul_self {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {s : ℝ} (hms : m₁ (Fintype.card n) ≤ s) (hs1 : s ≤ 1)
    (x : X) :
    sqrtUniformNoisySharpMeter Q s x * sqrtUniformNoisySharpMeter Q s x =
      Matrix.uniformNoisyMeter Q s x := by
  have hc1' := congrArg ((↑) : ℝ → ℂ) (paramA_sq_add_cross hcard hms hs1)
  have hc2 : (paramB s / Real.sqrt (Fintype.card n)) * (paramB s / Real.sqrt (Fintype.card n)) =
      (1 - s) / Fintype.card n := by rw [paramB_div_sqrt_sq s, paramB_sq hs1]
  have hc2' := congrArg ((↑) : ℝ → ℂ) hc2; push_cast at hc1' hc2'
  rw [sqrtUniformNoisySharpMeter_apply, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, hQ.mul_self x, Matrix.uniformNoisyMeter_apply, hQ.card_eq]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast
  calc _ = ((paramA 1 (Fintype.card n) s : ℂ) ^ 2 + 2 / (Real.sqrt (Fintype.card n) : ℂ) *
          (paramA 1 (Fintype.card n) s : ℂ) * (paramB s : ℂ)) * Q x i j +
        ((paramB s : ℂ) / (Real.sqrt (Fintype.card n) : ℂ) *
          ((paramB s : ℂ) / (Real.sqrt (Fintype.card n) : ℂ))) * (1 : Matrix n n ℂ) i j := by ring
    _ = _ := by rw [hc1', hc2']

/-- At the minimal visibility `s = m₁ d`, `sqrtUniformNoisySharpMeter Q (m₁ d) x` equals
`(1 / √(d - 1)) • (1 - Q x)`. -/
theorem sqrtUniformNoisySharpMeter_at_m₁ {X n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) (Q : X → Matrix n n ℂ) (x : X) :
    sqrtUniformNoisySharpMeter Q (m₁ (Fintype.card n)) x =
      ((1 / Real.sqrt ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) • (1 - Q x) := by
  let d : ℕ := Fintype.card n
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hcard
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by linarith
  have hsd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hrad : m₁ d * ((d : ℝ) - 1) + 1 = 0 := by rw [m₁_def]; field_simp [hd1_ne]; ring
  have h1m : 1 - m₁ d = (d : ℝ) / ((d : ℝ) - 1) := by rw [m₁_def]; field_simp [hd1_ne]; ring
  have hb_div : paramB (m₁ d) / Real.sqrt d = 1 / Real.sqrt ((d : ℝ) - 1) := by
    rw [paramB_def, h1m, Real.sqrt_div (by linarith)]; field_simp [hsd]
  have ha_eq : paramA 1 d (m₁ d) = -(1 / Real.sqrt ((d : ℝ) - 1)) := by
    rw [paramA_def, pow_one, hrad, Real.sqrt_zero, zero_sub, neg_div, ← paramB_def, hb_div]
  rw [sqrtUniformNoisySharpMeter_apply, ha_eq, hb_div]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_neg]; ring

end SqrtSharpMeter

/-! ### 2. Extremal Joint Meters -/

section ExtremalJointMeters

/-- Optimal approximate joint meter `\Go^{(s)}(x, y) = \Qo_s(x)^{1/2} \Po(y) \Qo_s(x)^{1/2}`
(`\eqref{eq:optGo}`). -/
def optJointMeter {X Y n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (P : Y → Matrix n n ℂ) (s : ℝ) (xy : X × Y) : Matrix n n ℂ :=
  sqrtUniformNoisySharpMeter Q s xy.1 * P xy.2 * sqrtUniformNoisySharpMeter Q s xy.1

/-- Definitional expansion of `optJointMeter`. -/
theorem optJointMeter_def {X Y n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (P : Y → Matrix n n ℂ) (s : ℝ) :
    optJointMeter Q P s = fun xy ↦
      sqrtUniformNoisySharpMeter Q s xy.1 * P xy.2 * sqrtUniformNoisySharpMeter Q s xy.1 := by
  rfl

/-- Pointwise evaluation of `optJointMeter`. -/
@[simp, grind =]
theorem optJointMeter_apply {X Y n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (P : Y → Matrix n n ℂ) (s : ℝ) (xy : X × Y) :
    optJointMeter Q P s xy =
      sqrtUniformNoisySharpMeter Q s xy.1 * P xy.2 * sqrtUniformNoisySharpMeter Q s xy.1 := by
  rfl

/-- Expansion `\eqref{eq:optGo}` of `optJointMeter Q P s (x, y)` for a sharp meter `Q`. -/
theorem optJointMeter_eq_expansion {X Y n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q)
    (P : Y → Matrix n n ℂ) (s : ℝ) (x : X) (y : Y) :
    optJointMeter Q P s (x, y) =
      (paramA 1 (Fintype.card n) s ^ 2 : ℝ) • ((Q x * P y).trace • Q x) +
        ((paramB s ^ 2 / (Fintype.card n : ℝ) : ℝ) : ℂ) • P y +
        ((paramA 1 (Fintype.card n) s * paramB s / Real.sqrt (Fintype.card n) : ℝ) : ℂ) •
          (Q x * P y + P y * Q x) := by
  have hsd' := congrArg ((↑) : ℝ → ℂ) (paramB_div_sqrt_sq (n := n) s); push_cast at hsd'
  rw [optJointMeter_apply, sqrtUniformNoisySharpMeter_apply]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, sharp_mul_matrix_mul_sharp hQ x (P y), Matrix.trace_mul_comm (P y) (Q x)]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast; rw [← hsd']; ring

/-- Each effect `optJointMeter Q P s xy` is positive semidefinite for sharp `Q` and POVM `P`. -/
theorem posSemidef_optJointMeter {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n]
    [DecidableEq n] {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q)
    {P : Y → Matrix n n ℂ} (hP : Matrix.IsPOVM P) (s : ℝ) (xy : X × Y) :
    (optJointMeter Q P s xy).PosSemidef := by
  rw [optJointMeter_apply]
  have h := (hP.posSemidef xy.2).mul_mul_conjTranspose_same (sqrtUniformNoisySharpMeter Q s xy.1)
  rwa [conjTranspose_sqrtUniformNoisySharpMeter hQ] at h

/-- Summing `optJointMeter Q P s (x, y)` over `y` yields `uniformNoisyMeter Q s x`
(`\eqref{eq:optGo_margins}`). -/
theorem sum_snd_optJointMeter {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q)
    {P : Y → Matrix n n ℂ} (hP : Matrix.IsPOVM P) {s : ℝ}
    (hms : m₁ (Fintype.card n) ≤ s) (hs1 : s ≤ 1) (x : X) :
    ∑ y : Y, optJointMeter Q P s (x, y) = Matrix.uniformNoisyMeter Q s x := by
  simp only [optJointMeter_apply, ← Finset.mul_sum, ← Finset.sum_mul, hP.sum_eq_one,
    Matrix.mul_one]
  exact sqrtUniformNoisySharpMeter_mul_self hcard hQ hms hs1 x

/-- Summing `optJointMeter Q P s (x, y)` over `x` yields `uniformNoisyMeter P (1 - a_1(s)^2) y`
when `Q` and `P` are mutually unbiased (`\eqref{eq:optGo_margins}`). -/
theorem sum_fst_optJointMeter {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q)
    {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) {s : ℝ} (hms : m₁ (Fintype.card n) ≤ s)
    (hs1 : s ≤ 1) (y : Y) :
    ∑ x : X, optJointMeter Q P s (x, y) =
      Matrix.uniformNoisyMeter P (1 - paramA 1 (Fintype.card n) s ^ 2) y := by
  have hd_pos : (0 : ℝ) < Fintype.card n := by positivity
  have hP_c : (paramB s ^ 2 / (Fintype.card n : ℝ)) * (Fintype.card n : ℝ) +
      (paramA 1 (Fintype.card n) s * paramB s / Real.sqrt (Fintype.card n)) * 2 =
      1 - paramA 1 (Fintype.card n) s ^ 2 := by
    have h1 := paramA_sq_add_cross hcard hms hs1; have h2 := paramB_sq hs1
    rw [div_mul_cancel₀ _ hd_pos.ne']; linarith [show paramA 1 (Fintype.card n) s * paramB s /
      Real.sqrt (Fintype.card n) * 2 = 2 / Real.sqrt (Fintype.card n) *
        paramA 1 (Fintype.card n) s * paramB s by ring]
  have hP_c' := congrArg ((↑) : ℝ → ℂ) hP_c; push_cast at hP_c'
  have hsum_tr : ∑ x : X, (Q x * P y).trace • Q x =
      ((Fintype.card n : ℂ)⁻¹) • (1 : Matrix n n ℂ) := by
    simp_rw [(Matrix.areMutuallyUnbiasedPOVMs_iff Q P).mp hMUB _ y, ← Finset.smul_sum,
      hQ.isPOVM.sum_eq_one]
  have hsum_P : ∑ _x : X, P y = (Fintype.card n : ℂ) • P y := by
    rw [Finset.sum_const, Finset.card_univ, hQ.card_eq, Nat.cast_smul_eq_nsmul]
  have hsum_ac : ∑ x : X, (Q x * P y + P y * Q x) = (2 : ℂ) • P y := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hQ.isPOVM.sum_eq_one,
      Matrix.one_mul, Matrix.mul_one, two_smul]
  simp_rw [optJointMeter_eq_expansion hQ P s, Finset.sum_add_distrib, ← Finset.smul_sum,
    hsum_tr, hsum_P, hsum_ac]
  rw [Matrix.uniformNoisyMeter_apply, hP.card_eq]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; push_cast
  calc _ = ((paramB s : ℂ) ^ 2 / (Fintype.card n : ℂ) * (Fintype.card n : ℂ) +
          (paramA 1 (Fintype.card n) s : ℂ) * (paramB s : ℂ) /
            (Real.sqrt (Fintype.card n) : ℂ) * 2) * P y i j +
        (paramA 1 (Fintype.card n) s : ℂ) ^ 2 / (Fintype.card n : ℂ) *
          (1 : Matrix n n ℂ) i j := by ring
    _ = _ := by rw [hP_c']; ring

/-- For mutually unbiased sharp meters `Q, P`, `2 ≤ d`, and `s ∈ [m₁ d, 1]`, `optJointMeter Q P s`
is a joint meter for `(Q_s, P_{1 - a_1(s)^2})`. -/
theorem isJointMeter_optJointMeter {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) {s : ℝ} (hms : m₁ (Fintype.card n) ≤ s)
    (hs1 : s ≤ 1) :
    Matrix.IsJointMeter (optJointMeter Q P s) (Matrix.uniformNoisyMeter Q s)
      (Matrix.uniformNoisyMeter P (1 - paramA 1 (Fintype.card n) s ^ 2)) := by
  refine (Matrix.isJointMeter_iff _ _ _).mpr ⟨(Matrix.isPOVM_iff).mpr
    ⟨fun xy ↦ posSemidef_optJointMeter hQ hP.isPOVM s xy, ?_⟩,
    sum_snd_optJointMeter hcard hQ hP.isPOVM hms hs1,
    sum_fst_optJointMeter hcard hQ hP hMUB hms hs1⟩
  rw [Fintype.sum_prod_type]
  simp_rw [sum_snd_optJointMeter hcard hQ hP.isPOVM hms hs1]
  exact ((Matrix.isPOVM_uniformNoisyMeter_sharp_iff hcard hQ s).mpr
    ⟨by simpa [m₁_def] using hms, hs1⟩).sum_eq_one

/-- When `s, t ∈ [0, 1]` attain equality in `\eqref{eq:QP_comp}`, `optJointMeter Q P s` is a
joint meter for `(Q_s, P_t)`. -/
theorem isJointMeter_optJointMeter_of_qp_eq {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht1 : t ≤ 1)
    (heq : s + t - 1 = (2 / Real.sqrt (Fintype.card n)) * Real.sqrt ((1 - s) * (1 - t))) :
    Matrix.IsJointMeter (optJointMeter Q P s) (Matrix.uniformNoisyMeter Q s)
      (Matrix.uniformNoisyMeter P t) := by
  have hms : m₁ (Fintype.card n) ≤ s := (m₁_lt_zero hcard).le.trans hs0
  have hab := (paramA_eq_paramB_iff (by decide : 1 ≤ 1) hcard hs0 hs1 ht1).mpr
    (by simpa [pow_one] using heq)
  simpa [hab, one_sub_paramB_sq ht1] using isJointMeter_optJointMeter hcard hQ hP hMUB hms hs1

/-- Symmetric boundary corollary: at `s = symmNoiseParam 1 d`, `optJointMeter Q P s` is a joint
meter for `(Q_s, P_s)`. -/
theorem isJointMeter_optJointMeter_symm {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) :
    let s := symmNoiseParam 1 (Fintype.card n)
    Matrix.IsJointMeter (optJointMeter Q P s) (Matrix.uniformNoisyMeter Q s)
      (Matrix.uniformNoisyMeter P s) := by
  intro s
  obtain ⟨hs0, hs1⟩ := symmNoiseParam_mem_Icc 1 (Fintype.card n)
  have hms : m₁ (Fintype.card n) ≤ s := (m₁_lt_zero hcard).le.trans hs0
  have hab := (paramA_eq_paramB_symm_iff (by decide : 1 ≤ 1) hcard
    (by simpa [m₁_def, pow_one] using hms) hs1).mpr rfl
  have hs_eq : 1 - paramA 1 (Fintype.card n) s ^ 2 = s := by rw [hab, one_sub_paramB_sq hs1]
  simpa [hs_eq] using isJointMeter_optJointMeter hcard hQ hP hMUB hms hs1

/-- Dual optimal joint meter `\tilde{\Go}^{(t)}(x, y) = \Po_t(y)^{1/2} \Qo(x) \Po_t(y)^{1/2}`
(`\eqref{eq:tildeGo}`). -/
def tildeJointMeter {X Y n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (P : Y → Matrix n n ℂ) (t : ℝ) (xy : X × Y) : Matrix n n ℂ :=
  sqrtUniformNoisySharpMeter P t xy.2 * Q xy.1 * sqrtUniformNoisySharpMeter P t xy.2

/-- Definitional expansion of `tildeJointMeter`. -/
theorem tildeJointMeter_def {X Y n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (P : Y → Matrix n n ℂ) (t : ℝ) :
    tildeJointMeter Q P t = fun xy ↦
      sqrtUniformNoisySharpMeter P t xy.2 * Q xy.1 * sqrtUniformNoisySharpMeter P t xy.2 := by
  rfl

/-- Pointwise evaluation of `tildeJointMeter`. -/
@[simp, grind =]
theorem tildeJointMeter_apply {X Y n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (P : Y → Matrix n n ℂ) (t : ℝ) (xy : X × Y) :
    tildeJointMeter Q P t xy =
      sqrtUniformNoisySharpMeter P t xy.2 * Q xy.1 * sqrtUniformNoisySharpMeter P t xy.2 := by
  rfl

/-- `tildeJointMeter Q P t` is the coordinate swap of `optJointMeter P Q t`. -/
theorem tildeJointMeter_eq_optJointMeter_swap {X Y n : Type*} [Fintype n]
    [DecidableEq n] (Q : X → Matrix n n ℂ) (P : Y → Matrix n n ℂ) (t : ℝ) (xy : X × Y) :
    tildeJointMeter Q P t xy = optJointMeter P Q t xy.swap := by rfl

/-- Expansion `\eqref{eq:tildeGo}` of `tildeJointMeter Q P t (x, y)` for mutually unbiased sharp
meters `Q` and `P`. -/
theorem tildeJointMeter_eq_expansion {X Y n : Type*} [Fintype Y] [Fintype n]
    [DecidableEq n] {Q : X → Matrix n n ℂ} {P : Y → Matrix n n ℂ}
    (hP : Matrix.IsSharpPOVM P) (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) (t : ℝ)
    (x : X) (y : Y) :
    tildeJointMeter Q P t (x, y) =
      ((paramA 1 (Fintype.card n) t ^ 2 / (Fintype.card n : ℝ) : ℝ) : ℂ) • P y +
        ((paramB t ^ 2 / (Fintype.card n : ℝ) : ℝ) : ℂ) • Q x +
        ((paramA 1 (Fintype.card n) t * paramB t / Real.sqrt (Fintype.card n) : ℝ) : ℂ) •
          (Q x * P y + P y * Q x) := by
  rw [tildeJointMeter_eq_optJointMeter_swap, Prod.swap_prod_mk,
    optJointMeter_eq_expansion hP Q t y x, Matrix.trace_mul_comm (P y) (Q x),
    (Matrix.areMutuallyUnbiasedPOVMs_iff Q P).mp hMUB x y]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast; ring

/-- For mutually unbiased sharp meters `Q, P`, `2 ≤ d`, and `t ∈ [m₁ d, 1]`,
`tildeJointMeter Q P t` is a joint meter for `(Q_{1 - a_1(t)^2}, P_t)`. -/
theorem isJointMeter_tildeJointMeter {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) {t : ℝ} (hmt : m₁ (Fintype.card n) ≤ t)
    (ht1 : t ≤ 1) :
    Matrix.IsJointMeter (tildeJointMeter Q P t)
      (Matrix.uniformNoisyMeter Q (1 - paramA 1 (Fintype.card n) t ^ 2))
      (Matrix.uniformNoisyMeter P t) :=
  (isJointMeter_optJointMeter hcard hP hQ hMUB.symm hmt ht1).swap

/-- Coincidence `optJointMeter Q P s = tildeJointMeter Q P t` when `(s, t) ∈ [0, 1]²` attains
equality in `\eqref{eq:QP_comp}`. -/
theorem optJointMeter_eq_tildeJointMeter_of_qp_eq {X Y n : Type*} [Fintype X] [Fintype Y]
    [Fintype n] [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (heq : s + t - 1 = (2 / Real.sqrt (Fintype.card n)) * Real.sqrt ((1 - s) * (1 - t))) :
    optJointMeter Q P s = tildeJointMeter Q P t := by
  have hs_ab := (paramA_eq_paramB_iff (by decide : 1 ≤ 1) hcard hs0 hs1 ht1).mpr
    (by simpa [pow_one] using heq)
  have ht_ab :=
    (paramA_eq_paramB_iff_symm (by decide : 1 ≤ 1) hcard hs0 hs1 ht0 ht1).mp hs_ab
  ext ⟨x, y⟩ i j
  rw [optJointMeter_eq_expansion hQ P s x y, tildeJointMeter_eq_expansion hP hMUB t x y,
    (Matrix.areMutuallyUnbiasedPOVMs_iff Q P).mp hMUB x y, hs_ab, ht_ab]
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast; ring

/-- Qubit negative-branch joint meter
`\Go_-^{(s)}(x, y) = \Qo_s(x)^{1/2} \Po_{-1}(y) \Qo_s(x)^{1/2}` (`\eqref{eq:Gominus}`). -/
def minusJointMeter {X Y n : Type*} [Fintype Y] [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (P : Y → Matrix n n ℂ) (s : ℝ) (xy : X × Y) : Matrix n n ℂ :=
  sqrtUniformNoisySharpMeter Q s xy.1 * Matrix.uniformNoisyMeter P (-1) xy.2 *
    sqrtUniformNoisySharpMeter Q s xy.1

/-- Definitional expansion of `minusJointMeter`. -/
theorem minusJointMeter_def {X Y n : Type*} [Fintype Y] [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (P : Y → Matrix n n ℂ) (s : ℝ) :
    minusJointMeter Q P s = fun xy ↦ sqrtUniformNoisySharpMeter Q s xy.1 *
      Matrix.uniformNoisyMeter P (-1) xy.2 * sqrtUniformNoisySharpMeter Q s xy.1 := by rfl

/-- Pointwise evaluation of `minusJointMeter`. -/
@[simp, grind =]
theorem minusJointMeter_apply {X Y n : Type*} [Fintype Y] [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (P : Y → Matrix n n ℂ) (s : ℝ) (xy : X × Y) :
    minusJointMeter Q P s xy = sqrtUniformNoisySharpMeter Q s xy.1 *
      Matrix.uniformNoisyMeter P (-1) xy.2 * sqrtUniformNoisySharpMeter Q s xy.1 := by rfl

/-- In dimension `2`, the reverse sharp meter `P_{-1}` equals `1 - P y`. -/
theorem uniformNoisyMeter_neg_one_of_card_two {Y n : Type*} [Fintype Y] [Fintype n]
    [DecidableEq n] (hcard : Fintype.card n = 2) {P : Y → Matrix n n ℂ}
    (hP : Matrix.IsSharpPOVM P) (y : Y) :
    Matrix.uniformNoisyMeter P (-1) y = 1 - P y := by
  rw [Matrix.uniformNoisyMeter_apply, hP.card_eq, hcard]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num; ring

/-- In dimension `2` with `s ∈ [-1, 1]`, `minusJointMeter Q P s (x, y) = Q_s(x) - \Go^{(s)}(x, y)`
(`\eqref{eq:Gominus}`). -/
theorem minusJointMeter_eq_sub {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n] [DecidableEq n]
    (hcard : Fintype.card n = 2) {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q)
    {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P) {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1)
    (x : X) (y : Y) :
    minusJointMeter Q P s (x, y) =
      Matrix.uniformNoisyMeter Q s x - optJointMeter Q P s (x, y) := by
  have hms : m₁ (Fintype.card n) ≤ s := by rw [m₁_def, hcard]; norm_num; exact hs1
  rw [minusJointMeter_apply, uniformNoisyMeter_neg_one_of_card_two hcard hP y, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_one, sqrtUniformNoisySharpMeter_mul_self (by omega) hQ hms hs2 x,
    optJointMeter_apply]

/-- Each effect of `minusJointMeter` is positive semidefinite in dimension `2`. -/
theorem posSemidef_minusJointMeter {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n]
    [DecidableEq n] (hcard : Fintype.card n = 2) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P) (s : ℝ)
    (xy : X × Y) :
    (minusJointMeter Q P s xy).PosSemidef := by
  rw [minusJointMeter_apply, uniformNoisyMeter_neg_one_of_card_two hcard hP xy.2]
  have h1P : (1 - P xy.2).PosSemidef := by rw [← Matrix.le_iff]; exact hP.isPOVM.le_one _
  have h := h1P.mul_mul_conjTranspose_same (sqrtUniformNoisySharpMeter Q s xy.1)
  rwa [conjTranspose_sqrtUniformNoisySharpMeter hQ] at h

/-- In dimension `2`, for `s ∈ [-1, 1]`, `minusJointMeter Q P s` is a joint meter for
`(Q_s, P_{-(1 - a_1(s)^2)})`. -/
theorem isJointMeter_minusJointMeter {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n]
    [DecidableEq n] (hcard : Fintype.card n = 2) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    Matrix.IsJointMeter (minusJointMeter Q P s) (Matrix.uniformNoisyMeter Q s)
      (Matrix.uniformNoisyMeter P (-(1 - paramA 1 2 s ^ 2))) := by
  have hms : m₁ (Fintype.card n) ≤ s := by rw [m₁_def, hcard]; norm_num; exact hs1
  have hQ_qm := (Matrix.isPOVM_uniformNoisyMeter_sharp_iff (by omega) hQ s).mpr
    ⟨by simpa [m₁_def] using hms, hs2⟩
  have hfst : ∀ x, ∑ y : Y, minusJointMeter Q P s (x, y) = Matrix.uniformNoisyMeter Q s x :=
    fun x ↦ by
      simp_rw [minusJointMeter_eq_sub hcard hQ hP hs1 hs2 x, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, hP.card_eq, hcard,
        sum_snd_optJointMeter (by omega) hQ hP.isPOVM hms hs2 x, two_smul]
      abel
  have hsnd : ∀ y, ∑ x : X, minusJointMeter Q P s (x, y) =
      Matrix.uniformNoisyMeter P (-(1 - paramA 1 2 s ^ 2)) y := fun y ↦ by
    have hopt := sum_fst_optJointMeter (by omega) hQ hP hMUB hms hs2 y; rw [hcard] at hopt
    simp_rw [minusJointMeter_eq_sub hcard hQ hP hs1 hs2 _ y, Finset.sum_sub_distrib,
      hQ_qm.sum_eq_one, hopt, Matrix.uniformNoisyMeter_apply, hP.card_eq, hcard]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_neg]; push_cast; ring
  refine (Matrix.isJointMeter_iff _ _ _).mpr ⟨(Matrix.isPOVM_iff).mpr
    ⟨fun xy ↦ posSemidef_minusJointMeter hcard hQ hP s xy, ?_⟩, hfst, hsnd⟩
  rw [Fintype.sum_prod_type]; simp_rw [hfst]; exact hQ_qm.sum_eq_one

/-- Qubit circle boundary: when `s^2 + t^2 = 1` and `t ≤ 0`, `minusJointMeter Q P s` is a joint
meter for `(Q_s, P_t)`. -/
theorem isJointMeter_minusJointMeter_of_sq_add_sq {X Y n : Type*} [Fintype X] [Fintype Y]
    [Fintype n] [DecidableEq n] (hcard : Fintype.card n = 2) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) {s t : ℝ} (ht0 : t ≤ 0)
    (hst : s ^ 2 + t ^ 2 = 1) :
    Matrix.IsJointMeter (minusJointMeter Q P s) (Matrix.uniformNoisyMeter Q s)
      (Matrix.uniformNoisyMeter P t) := by
  have hs_sq : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
  have hs1 : -1 ≤ s := by nlinarith
  have hs2 : s ≤ 1 := by nlinarith
  have h1a := one_sub_paramA_sq_eq (by decide : 1 ≤ 1) (by decide : 2 ≤ 2)
    (by norm_num; exact hs1 : -(1 / (((2 : ℕ) : ℝ) ^ 1 - 1)) ≤ s) hs2
  simp only [pow_one, Nat.cast_ofNat] at h1a
  rw [show (1 - (2 : ℝ)) * s ^ 2 + ((2 : ℝ) - 2) * s + 1 = (-t) ^ 2 by linarith,
    Real.sqrt_sq (neg_nonneg.mpr ht0)] at h1a
  have ht_eq : -(1 - paramA 1 2 s ^ 2) = t := by linarith
  simpa [ht_eq] using isJointMeter_minusJointMeter hcard hQ hP hMUB hs1 hs2

/-- Qubit MUB anticommutator identity `Q x * P y + P y * Q x = Q x + P y - (1 / 2) • 1`. -/
theorem qubit_mub_anticomm {X Y n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    (hcard : Fintype.card n = 2) {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q)
    {P : Y → Matrix n n ℂ} (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) (x : X) (y : Y) :
    Q x * P y + P y * Q x = Q x + P y - ((1 / 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  classical
  have hcardX : 1 < Fintype.card X := by rw [hQ.card_eq, hcard]; decide
  obtain ⟨x', hx'⟩ := Fintype.exists_ne_of_one_lt_card hcardX x
  have herase : (Finset.univ.erase x : Finset X).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hQ.card_eq, hcard]
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp herase
  have hx'e : x' ∈ (Finset.univ.erase x : Finset X) :=
    Finset.mem_erase.mpr ⟨hx', Finset.mem_univ _⟩
  rw [hx₀, Finset.mem_singleton] at hx'e; subst hx'e
  have hsum1 : Q x + Q x' = 1 := by
    have hadd := Finset.add_sum_erase Finset.univ Q (Finset.mem_univ x)
    rw [hx₀, Finset.sum_singleton, hQ.isPOVM.sum_eq_one] at hadd; exact hadd
  have hQPQ : ∀ z : X, Q z * P y * Q z = ((1 / 2 : ℝ) : ℂ) • Q z := fun z ↦ by
    rw [sharp_mub_sharp hQ hMUB z y, hcard]; norm_num
  let A : Matrix n n ℂ :=
    Q x * P y + P y * Q x - (Q x + P y - ((1 / 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ))
  have hxx := hQ.mul_self x; have hx'x' := hQ.mul_self x'
  have hxx' := sharp_mul_of_ne hQ hx'.symm; have hx'x := sharp_mul_of_ne hQ hx'
  have hA1 : Q x * A * Q x = 0 := by
    simp only [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Matrix.mul_assoc, hxx]
    rw [hQPQ x, Matrix.smul_mul, hxx]; ext i j; simp; ring
  have hA2 : Q x' * A * Q x' = 0 := by
    simp only [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Matrix.mul_assoc, hx'x,
      Matrix.zero_mul, hQPQ x', hx'x']
    rw [Matrix.mul_assoc (Q x' * P y) (Q x) (Q x'), hxx']; simp
  have hA3 : Q x * A * Q x' = 0 := by
    simp only [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Matrix.mul_assoc, hxx, hxx']
    rw [Matrix.mul_assoc (Q x * P y) (Q x) (Q x'), hxx']; simp
  have hA4 : Q x' * A * Q x = 0 := by
    simp only [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Matrix.mul_assoc, hx'x, Matrix.zero_mul]
    rw [Matrix.mul_assoc (Q x' * P y) (Q x) (Q x), hxx]; simp
  exact sub_eq_zero.mp (by
    calc A = (Q x + Q x') * A * (Q x + Q x') := by rw [hsum1, Matrix.one_mul, Matrix.mul_one]
      _ = Q x * A * Q x + Q x' * A * Q x + (Q x * A * Q x' + Q x' * A * Q x') := by
        simp only [Matrix.add_mul, Matrix.mul_add]
      _ = 0 := by simp only [hA1, hA2, hA3, hA4, add_zero])

/-- Projection `(d / (d - 1)) (Q x - P y)^2` onto `span{φ_x, ψ_y}` for MUB sharp meters. -/
def spanProjMUB {X Y n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (P : Y → Matrix n n ℂ) (x : X) (y : Y) : Matrix n n ℂ :=
  (((Fintype.card n : ℝ) / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) • (Q x - P y) ^ 2

/-- Definitional expansion of `spanProjMUB`. -/
theorem spanProjMUB_def {X Y n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (P : Y → Matrix n n ℂ) (x : X) (y : Y) :
    spanProjMUB Q P x y =
      (((Fintype.card n : ℝ) / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) • (Q x - P y) ^ 2 := by
  rfl

/-- Pointwise evaluation of `spanProjMUB`. -/
@[simp, grind =]
theorem spanProjMUB_apply {X Y n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (P : Y → Matrix n n ℂ) (x : X) (y : Y) :
    spanProjMUB Q P x y =
      (((Fintype.card n : ℝ) / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) • (Q x - P y) ^ 2 := by
  rfl

/-- `spanProjMUB Q P x y` is Hermitian for sharp meters `Q, P`. -/
theorem isHermitian_spanProjMUB {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n]
    [DecidableEq n] {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q)
    {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P) (x : X) (y : Y) :
    (spanProjMUB Q P x y).IsHermitian := by
  rw [spanProjMUB_apply, Matrix.IsHermitian, Matrix.conjTranspose_smul, pow_two,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, sharp_conjTranspose hQ x,
    sharp_conjTranspose hP y, Complex.star_def, Complex.conj_ofReal]

/-- For MUB sharp meters `Q, P`, `(Q x - P y)^4 = ((d - 1) / d) • (Q x - P y)^2`. -/
theorem sub_sharp_pow_four {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n] [DecidableEq n]
    {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ}
    (hP : Matrix.IsSharpPOVM P) (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) (x : X) (y : Y) :
    (Q x - P y) ^ 4 =
      ((((Fintype.card n : ℝ) - 1) / (Fintype.card n : ℝ) : ℝ) : ℂ) • (Q x - P y) ^ 2 := by
  have h3 : (Q x - P y) ^ 3 =
      ((((Fintype.card n : ℝ) - 1) / (Fintype.card n : ℝ) : ℝ) : ℂ) • (Q x - P y) := by
    have h2 : (Q x - P y) ^ 2 = Q x + P y - Q x * P y - P y * Q x := by
      rw [pow_two, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQ.mul_self x, hP.mul_self y]
      abel
    have hmul : (Q x - P y) ^ 2 * (Q x - P y) =
        (1 - ((Fintype.card n : ℂ)⁻¹)) • (Q x - P y) := by
      rw [h2]; simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub]
      rw [hQ.mul_self x, hP.mul_self y, Matrix.mul_assoc (Q x) (P y) (P y), hP.mul_self y,
        Matrix.mul_assoc (P y) (Q x) (Q x), hQ.mul_self x, sharp_mub_sharp hQ hMUB x y,
        sharp_mub_sharp hP hMUB.symm y x]
      ext i j; simp; ring
    rw [pow_succ, hmul]
    have hd_ne : (Fintype.card n : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by rw [← hQ.card_eq]; exact (Fintype.card_pos_iff.mpr ⟨x⟩).ne')
    congr 1; push_cast; field_simp [hd_ne]
  calc (Q x - P y) ^ 4 = (Q x - P y) ^ 3 * (Q x - P y) := pow_succ _ 3
    _ = ((((Fintype.card n : ℝ) - 1) / (Fintype.card n : ℝ) : ℝ) : ℂ) • (Q x - P y) ^ 2 := by
      rw [h3, Matrix.smul_mul, pow_two]

/-- For MUB sharp meters `Q, P` with `2 ≤ Fintype.card n`, `spanProjMUB Q P x y` is idempotent.
-/
theorem spanProjMUB_mul_self {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q)
    {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) (x : X) (y : Y) :
    spanProjMUB Q P x y * spanProjMUB Q P x y = spanProjMUB Q P x y := by
  have hd2 : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hcard
  rw [spanProjMUB_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add,
    show 2 + 2 = 4 from rfl, sub_sharp_pow_four hQ hP hMUB x y, smul_smul]
  congr 1; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
  field_simp [(by linarith : (Fintype.card n : ℝ) ≠ 0),
    (by linarith : (Fintype.card n : ℝ) - 1 ≠ 0)]

/-- Corner joint meter
`\Go_\Lcorner(x, y) = (d (d - 2))⁻¹ (\id - (d / (d - 1)) (\Qo(x) - \Po(y))^2)` for reverse
versions `(\Qo_{m_1}, \Po_{m_1})` in `d ≥ 3` (`\eqref{eq:Gocorner}`). -/
def cornerJointMeter {X Y n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (P : Y → Matrix n n ℂ) (xy : X × Y) : Matrix n n ℂ :=
  ((1 / ((Fintype.card n : ℝ) * ((Fintype.card n : ℝ) - 2)) : ℝ) : ℂ) •
    (1 - (((Fintype.card n : ℝ) / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) • (Q xy.1 - P xy.2) ^ 2)

/-- Definitional expansion of `cornerJointMeter`. -/
theorem cornerJointMeter_def {X Y n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (P : Y → Matrix n n ℂ) :
    cornerJointMeter Q P = fun xy ↦
      ((1 / ((Fintype.card n : ℝ) * ((Fintype.card n : ℝ) - 2)) : ℝ) : ℂ) •
        (1 - spanProjMUB Q P xy.1 xy.2) := by rfl

/-- Pointwise evaluation of `cornerJointMeter`. -/
@[simp, grind =]
theorem cornerJointMeter_apply {X Y n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (P : Y → Matrix n n ℂ) (xy : X × Y) :
    cornerJointMeter Q P xy =
      ((1 / ((Fintype.card n : ℝ) * ((Fintype.card n : ℝ) - 2)) : ℝ) : ℂ) •
        (1 - spanProjMUB Q P xy.1 xy.2) := by rfl

/-- Each effect of `cornerJointMeter Q P` is positive semidefinite for MUB sharp meters in
dimension `d ≥ 3`. -/
theorem posSemidef_cornerJointMeter {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n]
    [DecidableEq n] (hcard : 3 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) (xy : X × Y) :
    (cornerJointMeter Q P xy).PosSemidef := by
  have hd3 : (3 : ℝ) ≤ Fintype.card n := by exact_mod_cast hcard
  have hc : 0 ≤ 1 / ((Fintype.card n : ℝ) * ((Fintype.card n : ℝ) - 2)) :=
    div_nonneg one_pos.le (mul_nonneg (by linarith) (by linarith))
  have h1S : (1 - spanProjMUB Q P xy.1 xy.2).PosSemidef := by
    have hidem : (1 - spanProjMUB Q P xy.1 xy.2)ᴴ * (1 - spanProjMUB Q P xy.1 xy.2) =
        1 - spanProjMUB Q P xy.1 xy.2 := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        (isHermitian_spanProjMUB hQ hP xy.1 xy.2).eq, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_one, spanProjMUB_mul_self (by omega) hQ hP hMUB xy.1 xy.2]
      abel
    rw [← hidem]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hsmul : ∀ (r : ℝ) (M : Matrix n n ℂ), ((r : ℂ) • M) = r • M :=
    fun r M ↦ by ext i j; simp [Complex.real_smul]
  rw [cornerJointMeter_apply, hsmul]; exact h1S.smul hc

private lemma corner_marginal_eq {A B n : Type*} [Fintype A] [Fintype B] [Fintype n]
    [DecidableEq n] (hcard : 3 ≤ Fintype.card n) {M₁ : A → Matrix n n ℂ}
    (hM₁ : Matrix.IsSharpPOVM M₁) {M₂ : B → Matrix n n ℂ} (hM₂ : Matrix.IsSharpPOVM M₂)
    (a : A) :
    ∑ b : B, ((1 / ((Fintype.card n : ℝ) * ((Fintype.card n : ℝ) - 2)) : ℝ) : ℂ) •
        (1 - spanProjMUB M₁ M₂ a b) =
      Matrix.uniformNoisyMeter M₁ (m₁ (Fintype.card n)) a := by
  obtain ⟨hc_ne, hc1_ne, hc2_ne⟩ := corner_denom_ne hcard
  have hpow : ∀ b : B, (M₁ a - M₂ b) ^ 2 = M₁ a + M₂ b - M₁ a * M₂ b - M₂ b * M₁ a := fun b ↦ by
    rw [pow_two, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hM₁.mul_self a, hM₂.mul_self b]
    abel
  have hsum_b : ∑ b : B, (M₁ a - M₂ b) ^ 2 =
      (((Fintype.card n : ℝ) - 2 : ℝ) : ℂ) • M₁ a + (1 : Matrix n n ℂ) := by
    simp_rw [hpow, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, hM₂.card_eq, hM₂.isPOVM.sum_eq_one, ← Finset.mul_sum,
      ← Finset.sum_mul, hM₂.isPOVM.sum_eq_one, Matrix.mul_one, Matrix.one_mul,
      ← Nat.cast_smul_eq_nsmul ℂ]
    ext i j; simp; ring
  simp_rw [spanProjMUB_apply, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, hM₂.card_eq, ← Finset.smul_sum, hsum_b, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [Matrix.uniformNoisyMeter_apply, hM₁.card_eq, m₁_def]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast; field_simp [hc_ne, hc1_ne, hc2_ne]; ring

/-- For MUB sharp meters `Q, P` with `3 ≤ Fintype.card n`, `cornerJointMeter Q P` is a joint
meter for the reverse versions `(Q_{m₁ d}, P_{m₁ d})`. -/
theorem isJointMeter_cornerJointMeter {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n]
    [DecidableEq n] (hcard : 3 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) :
    Matrix.IsJointMeter (cornerJointMeter Q P)
      (Matrix.uniformNoisyMeter Q (m₁ (Fintype.card n)))
      (Matrix.uniformNoisyMeter P (m₁ (Fintype.card n))) := by
  have hd3 : (3 : ℝ) ≤ Fintype.card n := by exact_mod_cast hcard
  have hfst : ∀ x, ∑ y : Y, cornerJointMeter Q P (x, y) =
      Matrix.uniformNoisyMeter Q (m₁ (Fintype.card n)) x := fun x ↦ by
    simpa [cornerJointMeter_apply] using corner_marginal_eq hcard hQ hP x
  have hsnd : ∀ y, ∑ x : X, cornerJointMeter Q P (x, y) =
      Matrix.uniformNoisyMeter P (m₁ (Fintype.card n)) y := fun y ↦ by
    simpa [cornerJointMeter_apply, spanProjMUB_apply,
      show ∀ x : X, (Q x - P y) ^ 2 = (P y - Q x) ^ 2 from fun x ↦ by
        rw [← neg_sub (P y) (Q x), neg_sq]] using corner_marginal_eq hcard hP hQ y
  refine (Matrix.isJointMeter_iff _ _ _).mpr ⟨(Matrix.isPOVM_iff).mpr
    ⟨fun xy ↦ posSemidef_cornerJointMeter hcard hQ hP hMUB xy, ?_⟩, hfst, hsnd⟩
  rw [Fintype.sum_prod_type]; simp_rw [hfst]
  have hinv_pos : 0 < 1 / ((Fintype.card n : ℝ) - 1) := div_pos one_pos (by linarith)
  exact ((Matrix.isPOVM_uniformNoisyMeter_sharp_iff (by omega) hQ _).mpr
    ⟨by rw [m₁_def], by rw [m₁_def]; linarith⟩).sum_eq_one

end ExtremalJointMeters

/-! ### 3. Sequential Realizations via Lüders Instruments and Conditional Postprocessing -/

section SequentialRealizations

/-- Lüders instrument `x ↦ (ρ ↦ Q_s(x)^{1/2} * ρ * Q_s(x)^{1/2})` implementing `Q_s`
(`\eqref{eq:Luders}`). -/
def sharpLudersInstrument {X n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (s : ℝ) (x : X) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  Matrix.unitaryChannel (sqrtUniformNoisySharpMeter Q s x)

/-- Definitional expansion of `sharpLudersInstrument`. -/
theorem sharpLudersInstrument_def {X n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (s : ℝ) :
    sharpLudersInstrument Q s = fun x ↦ Matrix.unitaryChannel (sqrtUniformNoisySharpMeter Q s x) :=
  by rfl

/-- Pointwise evaluation of `sharpLudersInstrument`. -/
@[simp, grind =]
theorem sharpLudersInstrument_apply {X n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (s : ℝ) (x : X) (ρ : Matrix n n ℂ) :
    sharpLudersInstrument Q s x ρ = Matrix.unitaryChannel (sqrtUniformNoisySharpMeter Q s x) ρ :=
  by rfl

/-- For a sharp meter `Q`, each branch of `sharpLudersInstrument Q s` is self-adjoint under
`Matrix.adjointMap`. -/
@[simp]
theorem adjointMap_sharpLudersInstrument {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) (s : ℝ) (x : X) :
    Matrix.adjointMap (sharpLudersInstrument Q s x) = sharpLudersInstrument Q s x := by
  rw [sharpLudersInstrument_def, Matrix.adjointMap_unitaryChannel,
    conjTranspose_sqrtUniformNoisySharpMeter hQ s x]

/-- For sharp `Q`, `2 ≤ Fintype.card n`, and `s ∈ [m₁ d, 1]`, the meter implemented by
`sharpLudersInstrument Q s` is `Matrix.uniformNoisyMeter Q s`. -/
theorem adjointMap_sharpLudersInstrument_one {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {s : ℝ} (hms : m₁ (Fintype.card n) ≤ s) (hs1 : s ≤ 1)
    (x : X) :
    Matrix.adjointMap (sharpLudersInstrument Q s x) 1 = Matrix.uniformNoisyMeter Q s x := by
  rw [adjointMap_sharpLudersInstrument hQ, sharpLudersInstrument_apply,
    Matrix.unitaryChannel_apply, Matrix.mul_one, conjTranspose_sqrtUniformNoisySharpMeter hQ,
    sqrtUniformNoisySharpMeter_mul_self hcard hQ hms hs1 x]

/-- For sharp `Q`, `2 ≤ Fintype.card n`, and `s ∈ [m₁ d, 1]`, `sharpLudersInstrument Q s` is a
quantum instrument. -/
theorem isQuantumInstrument_sharpLudersInstrument {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {s : ℝ} (hms : m₁ (Fintype.card n) ≤ s) (hs1 : s ≤ 1) :
    Matrix.IsQuantumInstrument (sharpLudersInstrument Q s) := by
  refine (Matrix.isQuantumInstrument_iff _).mpr
    ⟨fun x ↦ Matrix.IsCompletelyPositiveMap.unitaryChannel _, ?_⟩
  refine (Matrix.isTracePreservingMap_iff_adjointMap_one _).mpr ?_
  rw [Matrix.adjointMap_sum, LinearMap.sum_apply]
  simp_rw [adjointMap_sharpLudersInstrument_one hcard hQ hms hs1]
  exact ((Matrix.isPOVM_uniformNoisyMeter_sharp_iff hcard hQ s).mpr
    ⟨by simpa [m₁_def] using hms, hs1⟩).sum_eq_one

/-- Sequential composition of `sharpLudersInstrument Q s` followed by `P` yields `optJointMeter`
(`\eqref{eq:Luders+P}`). -/
theorem sequentialMeter_sharpLudersInstrument {X Y n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) (P : Y → Matrix n n ℂ)
    (s : ℝ) :
    Matrix.sequentialMeter (sharpLudersInstrument Q s) P = optJointMeter Q P s := by
  ext ⟨x, y⟩ i j
  rw [Matrix.sequentialMeter_apply, adjointMap_sharpLudersInstrument hQ,
    sharpLudersInstrument_apply, Matrix.unitaryChannel_apply,
    conjTranspose_sqrtUniformNoisySharpMeter hQ, optJointMeter_apply]

/-- Total channel `∑ x, sharpLudersInstrument Q s x` equals
`biasedDepolarizingChannel Q (1 - paramA 1 d s ^ 2)` for `2 ≤ d` and `s ∈ [m₁ d, 1]`. -/
theorem sum_sharpLudersInstrument {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) {s : ℝ}
    (hms : m₁ (Fintype.card n) ≤ s) (hs1 : s ≤ 1) :
    ∑ x : X, sharpLudersInstrument Q s x =
      biasedDepolarizingChannel Q (1 - paramA 1 (Fintype.card n) s ^ 2) := by
  have hd_pos : (0 : ℝ) < Fintype.card n := by positivity
  have hc_id : (2 : ℝ) * (paramA 1 (Fintype.card n) s * (paramB s / Real.sqrt (Fintype.card n))) +
      (Fintype.card n : ℝ) * (paramB s / Real.sqrt (Fintype.card n) *
        (paramB s / Real.sqrt (Fintype.card n))) = 1 - paramA 1 (Fintype.card n) s ^ 2 := by
    have h1 := paramA_sq_add_cross hcard hms hs1
    have h2 : paramB s / Real.sqrt (Fintype.card n) * (paramB s / Real.sqrt (Fintype.card n)) =
        (1 - s) / Fintype.card n := by rw [paramB_div_sqrt_sq s, paramB_sq hs1]
    rw [h2, mul_div_cancel₀ _ hd_pos.ne']; linarith [show 2 * (paramA 1 (Fintype.card n) s *
      (paramB s / Real.sqrt (Fintype.card n))) = 2 / Real.sqrt (Fintype.card n) *
        paramA 1 (Fintype.card n) s * paramB s by ring]
  have hc_id' := congrArg ((↑) : ℝ → ℂ) hc_id; push_cast at hc_id'
  ext ρ i j
  have hterm : ∀ x : X, sharpLudersInstrument Q s x ρ i j =
      ((paramA 1 (Fintype.card n) s : ℂ) ^ 2) * ((ρ * Q x).trace * Q x i j) +
        ((paramA 1 (Fintype.card n) s : ℂ) *
            ((paramB s : ℂ) / (Real.sqrt (Fintype.card n) : ℂ))) *
          ((Q x * ρ) i j + (ρ * Q x) i j) +
        ((paramB s : ℂ) / (Real.sqrt (Fintype.card n) : ℂ) *
          ((paramB s : ℂ) / (Real.sqrt (Fintype.card n) : ℂ))) * ρ i j := fun x ↦ by
    rw [sharpLudersInstrument_apply, Matrix.unitaryChannel_apply,
      conjTranspose_sqrtUniformNoisySharpMeter hQ, sqrtUniformNoisySharpMeter_apply]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, sharp_mul_matrix_mul_sharp hQ x ρ, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]; push_cast; ring
  have hsum_ac : ∑ x : X, ((Q x * ρ) i j + (ρ * Q x) i j) = (2 : ℂ) * ρ i j := by
    have h1 : ∑ x : X, (Q x * ρ + ρ * Q x) = (2 : ℂ) • ρ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        hQ.isPOVM.sum_eq_one, Matrix.one_mul, Matrix.mul_one, two_smul]
    simpa [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun M : Matrix n n ℂ ↦ M i j) h1
  have hsum_mp : ∑ x : X, (ρ * Q x).trace * Q x i j = Matrix.measureAndPrepareMap Q Q ρ i j := by
    rw [Matrix.measureAndPrepareMap_apply, Matrix.sum_apply]; simp only [Matrix.smul_apply,
      smul_eq_mul]
  rw [LinearMap.sum_apply, Matrix.sum_apply]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_mp, hsum_ac, Finset.sum_const,
    Finset.card_univ, hQ.card_eq, nsmul_eq_mul]
  rw [biasedDepolarizingChannel_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
  simp only [smul_eq_mul]; push_cast
  calc _ = (2 * ((paramA 1 (Fintype.card n) s : ℂ) *
            ((paramB s : ℂ) / (Real.sqrt (Fintype.card n) : ℂ))) +
          (Fintype.card n : ℂ) * ((paramB s : ℂ) / (Real.sqrt (Fintype.card n) : ℂ) *
            ((paramB s : ℂ) / (Real.sqrt (Fintype.card n) : ℂ)))) * ρ i j +
        (paramA 1 (Fintype.card n) s : ℂ) ^ 2 * Matrix.measureAndPrepareMap Q Q ρ i j := by ring
    _ = _ := by rw [hc_id']; ring

/-- Repaired joint-instrument theorem (line 894): when `s, t ∈ [0, 1]` attain equality in
`\eqref{eq:QP_comp}` (`k = 1`, factor `2 / √d`), `sharpLudersInstrument Q s` is a joint instrument
for `(Q_s, biasedDepolarizingChannel Q t)`. -/
theorem isJointInstrument_sharpLudersInstrument_of_qp_eq {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht1 : t ≤ 1)
    (heq : s + t - 1 = (2 / Real.sqrt (Fintype.card n)) * Real.sqrt ((1 - s) * (1 - t))) :
    Matrix.IsJointInstrument (sharpLudersInstrument Q s) (Matrix.uniformNoisyMeter Q s)
      (biasedDepolarizingChannel Q t) := by
  have hms : m₁ (Fintype.card n) ≤ s := (m₁_lt_zero hcard).le.trans hs0
  have hab := (paramA_eq_paramB_iff (by decide : 1 ≤ 1) hcard hs0 hs1 ht1).mpr
    (by simpa [pow_one] using heq)
  have ht_eq : 1 - paramA 1 (Fintype.card n) s ^ 2 = t := by rw [hab, one_sub_paramB_sq ht1]
  exact (Matrix.isJointInstrument_iff _ _ _).mpr
    ⟨isQuantumInstrument_sharpLudersInstrument hcard hQ hms hs1,
      fun x ↦ adjointMap_sharpLudersInstrument_one hcard hQ hms hs1 x,
      by rw [sum_sharpLudersInstrument hcard hQ hms hs1, ht_eq]⟩

/-- Erratum #1 counterexample (line 894): for `n = ZMod 2`, `Q = Matrix.stdProj 2`, and
`s = t = 2 / 3`, `(s, t)` attains equality in `\eqref{eq:QI_comp}` (`k = 2`, factor `2 / d`), yet
`sharpLudersInstrument Q s` is not a joint instrument for `(Q_s, biasedDepolarizingChannel Q t)`.
-/
theorem not_isJointInstrument_sharpLudersInstrument_of_qi_eq :
    Matrix.IsSharpPOVM (Matrix.stdProj 2) ∧ (0 : ℝ) ≤ 2 / 3 ∧ (2 / 3 : ℝ) ≤ 1 ∧
      (2 / 3 : ℝ) + (2 / 3 : ℝ) - 1 =
        (2 / (Fintype.card (ZMod 2) : ℝ)) * Real.sqrt ((1 - 2 / 3) * (1 - 2 / 3)) ∧
      ¬ Matrix.IsJointInstrument (sharpLudersInstrument (Matrix.stdProj 2) (2 / 3))
          (Matrix.uniformNoisyMeter (Matrix.stdProj 2) (2 / 3))
          (biasedDepolarizingChannel (Matrix.stdProj 2) (2 / 3)) := by
  refine ⟨Matrix.isSharpPOVM_stdProj 2, by norm_num, by norm_num, ?_, ?_⟩
  · rw [ZMod.card, ← sq (1 - 2 / 3 : ℝ), Real.sqrt_sq (by norm_num)]; norm_num
  · intro h
    have hsum := h.sum_eq
    have hms : m₁ (Fintype.card (ZMod 2)) ≤ 2 / 3 := by rw [m₁_def, ZMod.card]; norm_num
    rw [sum_sharpLudersInstrument (by simp : 2 ≤ Fintype.card (ZMod 2))
        (Matrix.isSharpPOVM_stdProj 2) hms (by norm_num), ZMod.card,
      biasedDepolarizingChannel_eq_iff (by simp : 2 ≤ Fintype.card (ZMod 2))
        (Matrix.isSharpPOVM_stdProj 2)] at hsum
    have ha0 : 0 ≤ paramA 1 2 (2 / 3) :=
      (paramA_nonneg_iff (by decide : 1 ≤ 1) (by decide : 2 ≤ 2) (by norm_num) (by norm_num)).mpr
        (by norm_num)
    have hab : paramA 1 2 (2 / 3) = paramB (2 / 3) := by
      have := paramB_sq (by norm_num : (2 / 3 : ℝ) ≤ 1); nlinarith [paramB_nonneg (2 / 3 : ℝ)]
    have heq := (paramA_eq_paramB_iff (by decide : 1 ≤ 1) (by decide : 2 ≤ 2)
      (by norm_num) (by norm_num) (by norm_num)).mp hab
    simp only [pow_one, Nat.cast_ofNat] at heq
    rw [← sq (1 - 2 / 3 : ℝ), Real.sqrt_sq (by norm_num)] at heq
    have hsr2 : Real.sqrt 2 = 2 := by
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'] at heq; linarith
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Reflection postprocessing `ρ ↦ (1 - 2 Q x) * ρ * (1 - 2 Q x)` used for negative `t`. -/
def reflectionPostprocess {X n : Type*} [Fintype n] [DecidableEq n] (Q : X → Matrix n n ℂ)
    (x : X) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  Matrix.unitaryChannel (1 - (2 : ℂ) • Q x)

/-- Definitional expansion of `reflectionPostprocess`. -/
theorem reflectionPostprocess_def {X n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (x : X) :
    reflectionPostprocess Q x = Matrix.unitaryChannel (1 - (2 : ℂ) • Q x) := by rfl

/-- Pointwise evaluation of `reflectionPostprocess`. -/
@[simp, grind =]
theorem reflectionPostprocess_apply {X n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (x : X) (ρ : Matrix n n ℂ) :
    reflectionPostprocess Q x ρ = Matrix.unitaryChannel (1 - (2 : ℂ) • Q x) ρ := by rfl

/-- Reflection-postprocessed Lüders instrument `x ↦ reflectionPostprocess Q x ∘ₗ J_L^{(s)}(x)`. -/
def reflectionLudersInstrument {X n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (s : ℝ) : X → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :=
  Matrix.postprocessInstrument (sharpLudersInstrument Q s) (reflectionPostprocess Q)

/-- Definitional expansion of `reflectionLudersInstrument`. -/
theorem reflectionLudersInstrument_def {X n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (s : ℝ) :
    reflectionLudersInstrument Q s =
      Matrix.postprocessInstrument (sharpLudersInstrument Q s) (reflectionPostprocess Q) := by
  rfl

/-- Pointwise evaluation of `reflectionLudersInstrument`. -/
@[simp, grind =]
theorem reflectionLudersInstrument_apply {X n : Type*} [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (s : ℝ) (x : X) (ρ : Matrix n n ℂ) :
    reflectionLudersInstrument Q s x ρ =
      reflectionPostprocess Q x (sharpLudersInstrument Q s x ρ) := by
  rw [reflectionLudersInstrument_def, Matrix.postprocessInstrument_apply]

private lemma reflection_conjTranspose {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) (x : X) :
    (1 - (2 : ℂ) • Q x)ᴴ = 1 - (2 : ℂ) • Q x := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    sharp_conjTranspose hQ x, Complex.star_def, Complex.conj_ofNat]

/-- For a sharp meter `Q`, `reflectionPostprocess Q x` is a quantum channel. -/
theorem isQuantumChannel_reflectionPostprocess {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) (x : X) :
    Matrix.IsQuantumChannel (reflectionPostprocess Q x) := by
  rw [reflectionPostprocess_def]
  refine Matrix.isQuantumChannel_unitaryChannel ?_
  rw [reflection_conjTranspose hQ x]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, hQ.mul_self x]; ext i j; simp; ring

/-- For sharp `Q`, `2 ≤ Fintype.card n`, and `s ∈ [m₁ d, 1]`, `reflectionLudersInstrument Q s` is
a quantum instrument. -/
theorem isQuantumInstrument_reflectionLudersInstrument {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {s : ℝ} (hms : m₁ (Fintype.card n) ≤ s) (hs1 : s ≤ 1) :
    Matrix.IsQuantumInstrument (reflectionLudersInstrument Q s) :=
  Matrix.isQuantumInstrument_postprocessInstrument
    (isQuantumInstrument_sharpLudersInstrument hcard hQ hms hs1)
    fun x ↦ isQuantumChannel_reflectionPostprocess hQ x

/-- For sharp `Q`, `2 ≤ Fintype.card n`, and `s ∈ [m₁ d, 1]`, `reflectionLudersInstrument Q s`
implements `Matrix.uniformNoisyMeter Q s`. -/
theorem adjointMap_reflectionLudersInstrument_one {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {s : ℝ} (hms : m₁ (Fintype.card n) ≤ s) (hs1 : s ≤ 1)
    (x : X) :
    Matrix.adjointMap (reflectionLudersInstrument Q s x) 1 =
      Matrix.uniformNoisyMeter Q s x := by
  rw [reflectionLudersInstrument_def, Matrix.adjointMap_postprocessInstrument_one
    fun z ↦ (isQuantumChannel_reflectionPostprocess hQ z).isTracePreservingMap,
    adjointMap_sharpLudersInstrument_one hcard hQ hms hs1 x]

/-- Sequential formula (lines 1285–1286) for `reflectionLudersInstrument Q s` followed by `P` when
`Q` and `P` are mutually unbiased and `Q` is sharp. -/
theorem sequentialMeter_reflectionLudersInstrument_eq {X Y n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) (P : Y → Matrix n n ℂ)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) (s : ℝ) (x : X) (y : Y) :
    Matrix.sequentialMeter (reflectionLudersInstrument Q s) P (x, y) =
      (((paramA 1 (Fintype.card n) s + 2 / Real.sqrt (Fintype.card n) * paramB s) ^ 2 /
          (Fintype.card n : ℝ) : ℝ) : ℂ) • Q x +
        ((paramB s ^ 2 / (Fintype.card n : ℝ) : ℝ) : ℂ) • P y -
        (((paramA 1 (Fintype.card n) s + 2 / Real.sqrt (Fintype.card n) * paramB s) *
            paramB s / Real.sqrt (Fintype.card n) : ℝ) : ℂ) • (Q x * P y + P y * Q x) := by
  have hsd' := congrArg ((↑) : ℝ → ℂ) (paramB_div_sqrt_sq (n := n) s); push_cast at hsd'
  have hSU : sqrtUniformNoisySharpMeter Q s x * (1 - (2 : ℂ) • Q x) =
      ((-(paramA 1 (Fintype.card n) s + 2 / Real.sqrt (Fintype.card n) * paramB s) : ℝ) : ℂ) •
          Q x + ((paramB s / Real.sqrt (Fintype.card n) : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    rw [sqrtUniformNoisySharpMeter_apply]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hQ.mul_self x]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hUS : (1 - (2 : ℂ) • Q x) * sqrtUniformNoisySharpMeter Q s x =
      ((-(paramA 1 (Fintype.card n) s + 2 / Real.sqrt (Fintype.card n) * paramB s) : ℝ) : ℂ) •
          Q x + ((paramB s / Real.sqrt (Fintype.card n) : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    rw [sqrtUniformNoisySharpMeter_apply]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hQ.mul_self x]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  rw [Matrix.sequentialMeter_apply, reflectionLudersInstrument_def,
    Matrix.postprocessInstrument_def, Matrix.adjointMap_comp, LinearMap.comp_apply,
    adjointMap_sharpLudersInstrument hQ, sharpLudersInstrument_apply, reflectionPostprocess_def,
    Matrix.adjointMap_unitaryChannel, reflection_conjTranspose hQ x,
    Matrix.unitaryChannel_apply, Matrix.unitaryChannel_apply, reflection_conjTranspose hQ x,
    conjTranspose_sqrtUniformNoisySharpMeter hQ]
  dsimp only
  have hLassoc : sqrtUniformNoisySharpMeter Q s x *
        ((1 - (2 : ℂ) • Q x) * P y * (1 - (2 : ℂ) • Q x)) * sqrtUniformNoisySharpMeter Q s x =
      (sqrtUniformNoisySharpMeter Q s x * (1 - (2 : ℂ) • Q x)) * P y *
        ((1 - (2 : ℂ) • Q x) * sqrtUniformNoisySharpMeter Q s x) := by
    simp only [Matrix.mul_assoc]
  rw [hLassoc, hSU, hUS]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, sharp_mub_sharp hQ hMUB x y]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  calc _ = ((paramA 1 (Fintype.card n) s : ℂ) +
            2 / (Real.sqrt (Fintype.card n) : ℂ) * (paramB s : ℂ)) ^ 2 /
          (Fintype.card n : ℂ) * Q x i j +
        ((paramB s : ℂ) / (Real.sqrt (Fintype.card n) : ℂ) *
          ((paramB s : ℂ) / (Real.sqrt (Fintype.card n) : ℂ))) * P y i j -
        ((paramA 1 (Fintype.card n) s : ℂ) +
            2 / (Real.sqrt (Fintype.card n) : ℂ) * (paramB s : ℂ)) *
          (paramB s : ℂ) / (Real.sqrt (Fintype.card n) : ℂ) *
          ((Q x * P y) i j + (P y * Q x) i j) := by ring
    _ = _ := by rw [hsd']

/-- For MUB sharp meters `Q, P`, `2 ≤ d`, `s ∈ [0, 1]`, and `t ∈ [m₁ d, 0]` attaining equality in
`\eqref{eq:QP_comp_neg_2}`, `reflectionLudersInstrument Q s` followed by `P` equals
`tildeJointMeter Q P t` (line 1290). -/
theorem sequentialMeter_reflectionLudersInstrument_eq_tildeJointMeter {X Y n : Type*} [Fintype X]
    [Fintype Y] [Fintype n] [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hmt : m₁ (Fintype.card n) ≤ t) (ht0 : t ≤ 0)
    (heq : s + t - 1 = (2 / (Fintype.card n : ℝ)) * (t - 1 + Real.sqrt
      (t ^ 2 * (1 - (Fintype.card n : ℝ)) + t * ((Fintype.card n : ℝ) - 2) + 1))) :
    Matrix.sequentialMeter (reflectionLudersInstrument Q s) P = tildeJointMeter Q P t := by
  have hts : t ≤ s := ht0.trans hs0
  have hm_t : -(1 / (((Fintype.card n : ℝ) ^ 1) - 1)) ≤ t := by simpa [m₁_def, pow_one] using hmt
  have hm_s : -(1 / (((Fintype.card n : ℝ) ^ 1) - 1)) ≤ s := hm_t.trans hts
  have heq_min : s + t - 1 = (2 / (Fintype.card n : ℝ) ^ 1) * (min s t - 1 + Real.sqrt
      ((min s t) ^ 2 * (1 - (Fintype.card n : ℝ) ^ 1) +
        min s t * ((Fintype.card n : ℝ) ^ 1 - 2) + 1)) := by
    simpa [min_eq_right hts, pow_one] using heq
  have habs := (abs_paramA_min_eq_paramB_max_iff (by decide : 1 ≤ 1) hcard hm_s hs1 hm_t
    (ht0.trans zero_le_one)).mpr heq_min
  rw [min_eq_right hts, max_eq_left hts] at habs
  have hat_le : paramA 1 (Fintype.card n) t ≤ 0 := by
    by_contra hpos; push Not at hpos
    have ht_ge : 0 ≤ t := (paramA_nonneg_iff (by decide : 1 ≤ 1) hcard hm_t
      (ht0.trans zero_le_one)).mp hpos.le
    rw [le_antisymm ht0 ht_ge, paramA_def, pow_one] at hpos; simp at hpos
  have hneg_eq : -paramA 1 (Fintype.card n) t = paramB s := by rwa [abs_of_nonpos hat_le] at habs
  have himp := neg_paramA_min_eq_paramB_max_imp (by decide : 1 ≤ 1) hcard hm_s hs1 hm_t
    (ht0.trans zero_le_one)
  rw [min_eq_right hts, max_eq_left hts, pow_one] at himp
  have hbt := himp hneg_eq
  ext ⟨x, y⟩ i j
  rw [sequentialMeter_reflectionLudersInstrument_eq hQ P hMUB s x y,
    tildeJointMeter_eq_expansion hP hMUB t x y, hbt, ← hneg_eq]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring

/-- In dimension `2`, reflection around `Q x` maps `P y` to `Matrix.uniformNoisyMeter P (-1) y`
(line 1296). -/
theorem reflectionPostprocess_qubit_apply {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n]
    [DecidableEq n] (hcard : Fintype.card n = 2) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) (x : X) (y : Y) :
    (1 - (2 : ℂ) • Q x) * P y * (1 - (2 : ℂ) • Q x) = Matrix.uniformNoisyMeter P (-1) y := by
  have hQPQ : Q x * P y * Q x = ((1 / 2 : ℝ) : ℂ) • Q x := by
    rw [sharp_mub_sharp hQ hMUB x y, hcard]; norm_num
  have hac := qubit_mub_anticomm hcard hQ hMUB x y
  rw [uniformNoisyMeter_neg_one_of_card_two hcard hP y]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hQPQ]
  rw [show P y - (2 : ℂ) • (Q x * P y) - (2 : ℂ) • (P y * Q x - ((2 : ℂ) * ((1 / 2 : ℝ) : ℂ)) •
      Q x) = P y - (2 : ℂ) • (Q x * P y + P y * Q x) + (2 : ℂ) • Q x from by ext i j; simp; ring,
    hac]
  ext i j; simp; ring

/-- In dimension `2`, `reflectionLudersInstrument Q s` followed by `P` equals
`minusJointMeter Q P s` for all `s` (line 1300). -/
theorem sequentialMeter_reflectionLudersInstrument_eq_minusJointMeter {X Y n : Type*} [Fintype X]
    [Fintype Y] [Fintype n] [DecidableEq n] (hcard : Fintype.card n = 2) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) (s : ℝ) :
    Matrix.sequentialMeter (reflectionLudersInstrument Q s) P = minusJointMeter Q P s := by
  ext ⟨x, y⟩ i j
  rw [Matrix.sequentialMeter_apply, reflectionLudersInstrument_def,
    Matrix.postprocessInstrument_def, Matrix.adjointMap_comp, LinearMap.comp_apply,
    adjointMap_sharpLudersInstrument hQ, sharpLudersInstrument_apply, reflectionPostprocess_def,
    Matrix.adjointMap_unitaryChannel, reflection_conjTranspose hQ x,
    Matrix.unitaryChannel_apply, Matrix.unitaryChannel_apply, reflection_conjTranspose hQ x,
    conjTranspose_sqrtUniformNoisySharpMeter hQ,
    reflectionPostprocess_qubit_apply hcard hQ hP hMUB x y, minusJointMeter_apply]

/-- Qubit negative-branch coincidence: for `d = 2`, `0 ≤ s`, `t ≤ 0`, `s^2 + t^2 = 1`,
`minusJointMeter Q P s = tildeJointMeter Q P t`. -/
theorem minusJointMeter_eq_tildeJointMeter {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n]
    [DecidableEq n] (hcard : Fintype.card n = 2) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) {s t : ℝ} (hs0 : 0 ≤ s) (ht0 : t ≤ 0)
    (hst : s ^ 2 + t ^ 2 = 1) :
    minusJointMeter Q P s = tildeJointMeter Q P t := by
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg t]
  have hmt : m₁ (Fintype.card n) ≤ t := by rw [m₁_def, hcard]; norm_num; nlinarith [sq_nonneg s]
  have heq : s + t - 1 = (2 / (Fintype.card n : ℝ)) * (t - 1 + Real.sqrt
      (t ^ 2 * (1 - (Fintype.card n : ℝ)) + t * ((Fintype.card n : ℝ) - 2) + 1)) := by
    rw [hcard]; norm_num; rw [show -t ^ 2 + 1 = s ^ 2 by linarith, Real.sqrt_sq hs0]; linarith
  rw [← sequentialMeter_reflectionLudersInstrument_eq_minusJointMeter hcard hQ hP hMUB s,
    sequentialMeter_reflectionLudersInstrument_eq_tildeJointMeter (by omega) hQ hP hMUB hs0 hs1
      hmt ht0 heq]

/-- Unnormalized conditional postprocessing map defined at line 1306 of the paper. -/
def paperCornerPostprocess {X n : Type*} [Fintype X] [DecidableEq X] [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (x : X) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  ((1 / ((Fintype.card n : ℝ) - 2) : ℝ) : ℂ) • ∑ z ∈ Finset.univ.erase x,
    Matrix.unitaryChannel
      ((((1 / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) • (1 : Matrix n n ℂ)) - Q z)

/-- Definitional expansion of `paperCornerPostprocess`. -/
theorem paperCornerPostprocess_def {X n : Type*} [Fintype X] [DecidableEq X] [Fintype n]
    [DecidableEq n] (Q : X → Matrix n n ℂ) (x : X) :
    paperCornerPostprocess Q x = ((1 / ((Fintype.card n : ℝ) - 2) : ℝ) : ℂ) •
      ∑ z ∈ Finset.univ.erase x, Matrix.unitaryChannel
        ((((1 / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) • (1 : Matrix n n ℂ)) - Q z) := by rfl

/-- Pointwise evaluation of `paperCornerPostprocess`. -/
@[simp, grind =]
theorem paperCornerPostprocess_apply {X n : Type*} [Fintype X] [DecidableEq X] [Fintype n]
    [DecidableEq n] (Q : X → Matrix n n ℂ) (x : X) (ρ : Matrix n n ℂ) :
    paperCornerPostprocess Q x ρ = (((1 / ((Fintype.card n : ℝ) - 2) : ℝ) : ℂ) •
      ∑ z ∈ Finset.univ.erase x, Matrix.unitaryChannel
        ((((1 / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) • (1 : Matrix n n ℂ)) - Q z)) ρ := by rfl

/-- Repaired conditional postprocessing channel for `cornerJointMeter` in `d ≥ 3`: scales the
`z ≠ x` sum by `(d - 1) / (d - 2)` and adds `((d - 3) / (d - 2)) • unitaryChannel (Q x)`. -/
def cornerPostprocess {X n : Type*} [Fintype X] [DecidableEq X] [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (x : X) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  ((((Fintype.card n : ℝ) - 1) / ((Fintype.card n : ℝ) - 2) : ℝ) : ℂ) •
      ∑ z ∈ Finset.univ.erase x, Matrix.unitaryChannel
        ((((1 / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) • (1 : Matrix n n ℂ)) - Q z) +
    ((((Fintype.card n : ℝ) - 3) / ((Fintype.card n : ℝ) - 2) : ℝ) : ℂ) •
      Matrix.unitaryChannel (Q x)

/-- Definitional expansion of `cornerPostprocess`. -/
theorem cornerPostprocess_def {X n : Type*} [Fintype X] [DecidableEq X] [Fintype n]
    [DecidableEq n] (Q : X → Matrix n n ℂ) (x : X) :
    cornerPostprocess Q x =
      ((((Fintype.card n : ℝ) - 1) / ((Fintype.card n : ℝ) - 2) : ℝ) : ℂ) •
          ∑ z ∈ Finset.univ.erase x, Matrix.unitaryChannel
            ((((1 / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) • (1 : Matrix n n ℂ)) - Q z) +
        ((((Fintype.card n : ℝ) - 3) / ((Fintype.card n : ℝ) - 2) : ℝ) : ℂ) •
          Matrix.unitaryChannel (Q x) := by rfl

/-- Pointwise evaluation of `cornerPostprocess`. -/
@[simp, grind =]
theorem cornerPostprocess_apply {X n : Type*} [Fintype X] [DecidableEq X] [Fintype n]
    [DecidableEq n] (Q : X → Matrix n n ℂ) (x : X) (ρ : Matrix n n ℂ) :
    cornerPostprocess Q x ρ =
      (((((Fintype.card n : ℝ) - 1) / ((Fintype.card n : ℝ) - 2) : ℝ) : ℂ) •
          ∑ z ∈ Finset.univ.erase x, Matrix.unitaryChannel
            ((((1 / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) • (1 : Matrix n n ℂ)) - Q z) +
        ((((Fintype.card n : ℝ) - 3) / ((Fintype.card n : ℝ) - 2) : ℝ) : ℂ) •
          Matrix.unitaryChannel (Q x)) ρ := by rfl

/-- Corner postprocessed Lüders instrument implementing `cornerJointMeter Q P` in `d ≥ 3`. -/
def cornerLudersInstrument {X n : Type*} [Fintype X] [DecidableEq X] [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) : X → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :=
  Matrix.postprocessInstrument (sharpLudersInstrument Q (m₁ (Fintype.card n)))
    (cornerPostprocess Q)

/-- Definitional expansion of `cornerLudersInstrument`. -/
theorem cornerLudersInstrument_def {X n : Type*} [Fintype X] [DecidableEq X] [Fintype n]
    [DecidableEq n] (Q : X → Matrix n n ℂ) :
    cornerLudersInstrument Q = Matrix.postprocessInstrument
      (sharpLudersInstrument Q (m₁ (Fintype.card n))) (cornerPostprocess Q) := by rfl

/-- Pointwise evaluation of `cornerLudersInstrument`. -/
@[simp, grind =]
theorem cornerLudersInstrument_apply {X n : Type*} [Fintype X] [DecidableEq X] [Fintype n]
    [DecidableEq n] (Q : X → Matrix n n ℂ) (x : X) (ρ : Matrix n n ℂ) :
    cornerLudersInstrument Q x ρ =
      cornerPostprocess Q x (sharpLudersInstrument Q (m₁ (Fintype.card n)) x ρ) := by
  rw [cornerLudersInstrument_def, Matrix.postprocessInstrument_apply]

private def cornerKraus {X n : Type*} [Fintype n] [DecidableEq n] (Q : X → Matrix n n ℂ)
    (z : X) : Matrix n n ℂ :=
  (((1 / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) • (1 : Matrix n n ℂ)) - Q z

private lemma cornerKraus_herm {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) (z : X) :
    (cornerKraus Q z)ᴴ = cornerKraus Q z := by
  rw [cornerKraus, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    sharp_conjTranspose hQ z, Complex.star_def, Complex.conj_ofReal]

private lemma corner_er_card_sum {X n : Type*} [Fintype X] [DecidableEq X] [Fintype n]
    [DecidableEq n] (hcard : 1 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) (x : X) :
    ((Finset.univ.erase x : Finset X).card : ℂ) = (Fintype.card n : ℂ) - 1 ∧
      ∑ z ∈ Finset.univ.erase x, Q z = (1 : Matrix n n ℂ) - Q x :=
  ⟨by rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hQ.card_eq,
      Nat.cast_sub hcard, Nat.cast_one],
   eq_sub_of_add_eq' ((Finset.add_sum_erase Finset.univ Q (Finset.mem_univ x)).trans
     hQ.isPOVM.sum_eq_one)⟩

private lemma sum_erase_cornerKraus_sq {X n : Type*} [Fintype X] [DecidableEq X] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) (x : X) :
    ∑ z ∈ Finset.univ.erase x, cornerKraus Q z * (cornerKraus Q z)ᴴ =
      ((((Fintype.card n : ℝ) - 2) / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) •
          (1 : Matrix n n ℂ) +
        (((3 - (Fintype.card n : ℝ)) / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) • Q x := by
  have hc1_ne : (Fintype.card n : ℂ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by omega : Fintype.card n ≠ 1))
  obtain ⟨hcard_er, hsum_er⟩ := corner_er_card_sum (by omega : 1 ≤ Fintype.card n) hQ x
  have hterm : ∀ z : X, cornerKraus Q z * (cornerKraus Q z)ᴴ =
      (((1 / ((Fintype.card n : ℝ) - 1)) ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) +
        ((1 - 2 / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) • Q z := fun z ↦ by
    rw [cornerKraus_herm hQ z, cornerKraus]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hQ.mul_self z]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
    hcard_er, ← Finset.smul_sum, hsum_er]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast; field_simp [hc1_ne]; ring

/-- For `3 ≤ Fintype.card n` and sharp `Q`, `cornerPostprocess Q x` is a quantum channel. -/
theorem isQuantumChannel_cornerPostprocess {X n : Type*} [Fintype X] [DecidableEq X] [Fintype n]
    [DecidableEq n] (hcard : 3 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) (x : X) :
    Matrix.IsQuantumChannel (cornerPostprocess Q x) := by
  have hd3 : (3 : ℝ) ≤ Fintype.card n := by exact_mod_cast hcard
  obtain ⟨_, hc1_ne, hc2_ne⟩ := corner_denom_ne hcard
  have hsmul : ∀ (r : ℝ) (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ),
      ((r : ℂ) • Φ) = r • Φ := fun r Φ ↦ by ext ρ i j; simp [Complex.real_smul]
  refine (Matrix.isQuantumChannel_iff).mpr ⟨?_, ?_⟩
  · rw [cornerPostprocess_def, hsmul, hsmul]
    exact ((Matrix.IsCompletelyPositiveMap.sum fun z _ ↦
      Matrix.IsCompletelyPositiveMap.unitaryChannel _).smul
        (div_nonneg (by linarith) (by linarith))).add
      ((Matrix.IsCompletelyPositiveMap.unitaryChannel _).smul
        (div_nonneg (by linarith) (by linarith)))
  · refine (Matrix.isTracePreservingMap_iff_adjointMap_one _).mpr ?_
    rw [cornerPostprocess_def, Matrix.adjointMap_add, Matrix.adjointMap_smul,
      Matrix.adjointMap_smul, Matrix.adjointMap_sum, Matrix.adjointMap_unitaryChannel,
      sharp_conjTranspose hQ x]
    simp_rw [Matrix.adjointMap_unitaryChannel]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      Matrix.unitaryChannel_apply, Matrix.mul_one]
    have hK_eq : (∑ z ∈ Finset.univ.erase x,
        (((1 / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Q z)ᴴ *
          (((1 / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Q z)ᴴᴴ) =
        ∑ z ∈ Finset.univ.erase x, cornerKraus Q z * (cornerKraus Q z)ᴴ :=
      Finset.sum_congr rfl fun z _ ↦ by
        rw [Matrix.conjTranspose_conjTranspose]; change (cornerKraus Q z)ᴴ * cornerKraus Q z = _
        rw [cornerKraus_herm hQ z]
    rw [hK_eq, sum_erase_cornerKraus_sq (by omega) hQ x, sharp_conjTranspose hQ x, hQ.mul_self x]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; field_simp [hc1_ne, hc2_ne]; ring

/-- For `3 ≤ Fintype.card n` and sharp `Q`, `cornerLudersInstrument Q` is a quantum instrument. -/
theorem isQuantumInstrument_cornerLudersInstrument {X n : Type*} [Fintype X] [DecidableEq X]
    [Fintype n] [DecidableEq n] (hcard : 3 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) :
    Matrix.IsQuantumInstrument (cornerLudersInstrument Q) := by
  have hd3 : (3 : ℝ) ≤ Fintype.card n := by exact_mod_cast hcard
  have hinv : 0 < 1 / ((Fintype.card n : ℝ) - 1) := div_pos one_pos (by linarith)
  exact Matrix.isQuantumInstrument_postprocessInstrument
    (isQuantumInstrument_sharpLudersInstrument (by omega) hQ le_rfl (by rw [m₁_def]; linarith))
    fun x ↦ isQuantumChannel_cornerPostprocess hcard hQ x

/-- For `3 ≤ Fintype.card n` and sharp `Q`, `cornerLudersInstrument Q` implements
`Matrix.uniformNoisyMeter Q (m₁ d)`. -/
theorem adjointMap_cornerLudersInstrument_one {X n : Type*} [Fintype X] [DecidableEq X]
    [Fintype n] [DecidableEq n] (hcard : 3 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) (x : X) :
    Matrix.adjointMap (cornerLudersInstrument Q x) 1 =
      Matrix.uniformNoisyMeter Q (m₁ (Fintype.card n)) x := by
  have hd3 : (3 : ℝ) ≤ Fintype.card n := by exact_mod_cast hcard
  have hinv : 0 < 1 / ((Fintype.card n : ℝ) - 1) := div_pos one_pos (by linarith)
  rw [cornerLudersInstrument_def, Matrix.adjointMap_postprocessInstrument_one
    fun z ↦ (isQuantumChannel_cornerPostprocess hcard hQ z).isTracePreservingMap,
    adjointMap_sharpLudersInstrument_one (by omega) hQ le_rfl (by rw [m₁_def]; linarith) x]

private lemma sandwich_sum_erase_cornerKraus {X Y n : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [Fintype n] [DecidableEq n] (hcard : 3 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) (x : X) (y : Y) :
    (1 - Q x) * (∑ z ∈ Finset.univ.erase x, (cornerKraus Q z)ᴴ * P y * cornerKraus Q z) *
        (1 - Q x) =
      (((Fintype.card n : ℝ) - 2 : ℝ) : ℂ) • cornerJointMeter Q P (x, y) := by
  obtain ⟨hc_ne, hc1_ne, hc2_ne⟩ := corner_denom_ne hcard
  obtain ⟨hcard_er, hsum_er⟩ := corner_er_card_sum (by omega : 1 ≤ Fintype.card n) hQ x
  have hterm : ∀ z : X, (cornerKraus Q z)ᴴ * P y * cornerKraus Q z =
      (((1 / ((Fintype.card n : ℝ) - 1)) ^ 2 : ℝ) : ℂ) • P y -
        ((1 / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) • (Q z * P y + P y * Q z) +
        ((Fintype.card n : ℂ)⁻¹) • Q z := fun z ↦ by
    rw [cornerKraus_herm hQ z, cornerKraus]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, sharp_mub_sharp hQ hMUB z y]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hsum_K : ∑ z ∈ Finset.univ.erase x, (cornerKraus Q z)ᴴ * P y * cornerKraus Q z =
      ((-1 / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) • P y +
        ((1 / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) • (Q x * P y + P y * Q x) +
        ((Fintype.card n : ℂ)⁻¹) • (1 - Q x) := by
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.smul_sum, hsum_er, ← Nat.cast_smul_eq_nsmul ℂ,
      hcard_er, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; field_simp [hc1_ne]; ring
  have h1Q_sq : (1 - Q x) * (1 - Q x) = 1 - Q x := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hQ.mul_self x]
    abel
  have h1QQ : (1 - Q x) * Q x = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hQ.mul_self x, sub_self]
  have hQ1Q : Q x * (1 - Q x) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hQ.mul_self x, sub_self]
  have h1Q_ac1 : (1 - Q x) * (Q x * P y) * (1 - Q x) = 0 := by
    rw [← Matrix.mul_assoc, h1QQ, Matrix.zero_mul, Matrix.zero_mul]
  have h1Q_ac2 : (1 - Q x) * (P y * Q x) * (1 - Q x) = 0 := by
    rw [Matrix.mul_assoc (1 - Q x), Matrix.mul_assoc (P y), hQ1Q, Matrix.mul_zero,
      Matrix.mul_zero]
  have h1Q_P : (1 - Q x) * P y * (1 - Q x) =
      P y - Q x * P y - P y * Q x + ((Fintype.card n : ℂ)⁻¹) • Q x := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      sharp_mub_sharp hQ hMUB x y]; abel
  have hPQ_sq : (Q x - P y) ^ 2 = Q x + P y - Q x * P y - P y * Q x := by
    rw [pow_two, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQ.mul_self x, hP.mul_self y]
    abel
  rw [hsum_K]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, h1Q_ac1, h1Q_ac2,
    add_zero, smul_zero, h1Q_P, h1Q_sq, cornerJointMeter_apply, spanProjMUB_apply, hPQ_sq]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast; field_simp [hc_ne, hc1_ne, hc2_ne]; ring

/-- Repaired sequential realization (line 1310): for MUB sharp meters `Q, P` with
`3 ≤ Fintype.card n`, `cornerLudersInstrument Q` followed by `P` equals `cornerJointMeter Q P`. -/
theorem sequentialMeter_cornerLudersInstrument {X Y n : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [Fintype n] [DecidableEq n] (hcard : 3 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) :
    Matrix.sequentialMeter (cornerLudersInstrument Q) P = cornerJointMeter Q P := by
  have hd3 : (3 : ℝ) ≤ Fintype.card n := by exact_mod_cast hcard
  obtain ⟨_, hc1_ne, hc2_ne⟩ := corner_denom_ne hcard
  have hs1 : (1 / Real.sqrt ((Fintype.card n : ℝ) - 1) : ℝ) ^ 2 =
      1 / ((Fintype.card n : ℝ) - 1) := by rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
  have hs1' := congrArg ((↑) : ℝ → ℂ) hs1; push_cast at hs1'
  ext ⟨x, y⟩ i j
  have hQ1Q : Q x * (1 - Q x) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hQ.mul_self x, sub_self]
  rw [Matrix.sequentialMeter_apply, cornerLudersInstrument_def, Matrix.postprocessInstrument_def,
    Matrix.adjointMap_comp, LinearMap.comp_apply, adjointMap_sharpLudersInstrument hQ,
    sharpLudersInstrument_apply, Matrix.unitaryChannel_apply,
    conjTranspose_sqrtUniformNoisySharpMeter hQ, sqrtUniformNoisySharpMeter_at_m₁ (by omega) Q x,
    cornerPostprocess_def, Matrix.adjointMap_add, Matrix.adjointMap_smul,
    Matrix.adjointMap_smul, Matrix.adjointMap_sum, Matrix.adjointMap_unitaryChannel,
    sharp_conjTranspose hQ x]
  simp_rw [Matrix.adjointMap_unitaryChannel]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Matrix.unitaryChannel_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul]
  have hvanish : (1 - Q x) * (Q x * P y * (Q x)ᴴ) * (1 - Q x) = 0 := by
    rw [Matrix.mul_assoc (1 - Q x), sharp_conjTranspose hQ x, Matrix.mul_assoc (Q x * P y), hQ1Q,
      Matrix.mul_zero, Matrix.mul_zero]
  have hK_eq : (∑ z ∈ Finset.univ.erase x,
      (((1 / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Q z)ᴴ * P y *
        (((1 / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Q z)ᴴᴴ) =
      ∑ z ∈ Finset.univ.erase x, (cornerKraus Q z)ᴴ * P y * cornerKraus Q z :=
    Finset.sum_congr rfl fun z _ ↦ by rw [Matrix.conjTranspose_conjTranspose]; rfl
  rw [hvanish, smul_zero, smul_zero, add_zero, hK_eq, Matrix.mul_assoc (1 - Q x),
    ← Matrix.mul_assoc (1 - Q x) _ (1 - Q x),
    sandwich_sum_erase_cornerKraus hcard hQ hP hMUB x y]
  simp only [Matrix.smul_apply, smul_eq_mul]; push_cast
  calc _ = ((1 / (Real.sqrt ((Fintype.card n : ℝ) - 1) : ℂ)) ^ 2 *
          (((Fintype.card n : ℂ) - 1) / ((Fintype.card n : ℂ) - 2) *
            ((Fintype.card n : ℂ) - 2))) * cornerJointMeter Q P (x, y) i j := by ring
    _ = cornerJointMeter Q P (x, y) i j := by rw [hs1']; field_simp [hc1_ne, hc2_ne]

/-- Erratum #2 counterexample (lines 1306–1310): in dimension `3` (`n = ZMod 3`, `Q = stdProj 3`,
`P = fourierProj 3`), `paperCornerPostprocess Q 0` is not a quantum channel and fails to realize
`cornerJointMeter Q P`. -/
theorem not_isQuantumChannel_paperCornerPostprocess :
    Matrix.IsSharpPOVM (Matrix.stdProj 3) ∧ Matrix.IsSharpPOVM (Matrix.fourierProj 3) ∧
      Matrix.AreMutuallyUnbiasedPOVMs (Matrix.stdProj 3) (Matrix.fourierProj 3) ∧
      ¬ Matrix.IsQuantumChannel (paperCornerPostprocess (Matrix.stdProj 3) 0) ∧
      Matrix.sequentialMeter
          (Matrix.postprocessInstrument (sharpLudersInstrument (Matrix.stdProj 3) (m₁ 3))
            (paperCornerPostprocess (Matrix.stdProj 3)))
          (Matrix.fourierProj 3) ≠
        cornerJointMeter (Matrix.stdProj 3) (Matrix.fourierProj 3) := by
  have hQ := Matrix.isSharpPOVM_stdProj 3; have hP := Matrix.isSharpPOVM_fourierProj 3
  have hMUB := Matrix.areMutuallyUnbiasedPOVMs_stdProj_fourierProj 3
  have hhalf : ∀ x : ZMod 3, paperCornerPostprocess (Matrix.stdProj 3) x =
      ((1 / 2 : ℝ) : ℂ) • cornerPostprocess (Matrix.stdProj 3) x := fun x ↦ by
    ext ρ i j; rw [paperCornerPostprocess_def, cornerPostprocess_def]
    simp only [LinearMap.smul_apply, LinearMap.add_apply, ZMod.card, Nat.cast_ofNat,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  refine ⟨hQ, hP, hMUB, ?_, ?_⟩
  · intro hchan
    have htr := (Matrix.isTracePreservingMap_iff_adjointMap_one _).mp hchan.isTracePreservingMap
    rw [hhalf 0, Matrix.adjointMap_smul, LinearMap.smul_apply,
      (Matrix.isTracePreservingMap_iff_adjointMap_one _).mp
        (isQuantumChannel_cornerPostprocess (by simp : 3 ≤ Fintype.card (ZMod 3)) hQ
          0).isTracePreservingMap] at htr
    simpa using congrArg (fun M : Matrix (ZMod 3) (ZMod 3) ℂ ↦ M 0 0) htr
  · intro heq
    have hseq_c := sequentialMeter_cornerLudersInstrument
      (by simp : 3 ≤ Fintype.card (ZMod 3)) hQ hP hMUB
    have hseq_half : Matrix.sequentialMeter
          (Matrix.postprocessInstrument (sharpLudersInstrument (Matrix.stdProj 3) (m₁ 3))
            (paperCornerPostprocess (Matrix.stdProj 3)))
          (Matrix.fourierProj 3) =
        fun xy ↦ ((1 / 2 : ℝ) : ℂ) •
          cornerJointMeter (Matrix.stdProj 3) (Matrix.fourierProj 3) xy := by
      ext ⟨x, y⟩ i j
      have hxy := congrArg (fun G : ZMod 3 × ZMod 3 → Matrix (ZMod 3) (ZMod 3) ℂ ↦ G (x, y) i j)
        hseq_c
      rw [Matrix.sequentialMeter_apply, Matrix.postprocessInstrument_def,
        Matrix.adjointMap_comp, LinearMap.comp_apply, hhalf x, Matrix.adjointMap_smul,
        LinearMap.smul_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
      rw [Matrix.sequentialMeter_apply, cornerLudersInstrument_def,
        Matrix.postprocessInstrument_def, Matrix.adjointMap_comp, LinearMap.comp_apply,
        show sharpLudersInstrument (Matrix.stdProj 3) (m₁ (Fintype.card (ZMod 3))) x =
          sharpLudersInstrument (Matrix.stdProj 3) (m₁ 3) x from by rw [ZMod.card]] at hxy
      rw [hxy, Matrix.smul_apply, smul_eq_mul]
    have hsum1 : ∑ xy : ZMod 3 × ZMod 3,
        cornerJointMeter (Matrix.stdProj 3) (Matrix.fourierProj 3) xy = 1 :=
      (isJointMeter_cornerJointMeter (by simp : 3 ≤ Fintype.card (ZMod 3)) hQ hP
        hMUB).isPOVM.sum_eq_one
    have hsum := congrArg (fun G : ZMod 3 × ZMod 3 → Matrix (ZMod 3) (ZMod 3) ℂ ↦ ∑ xy, G xy)
      (hseq_half.symm.trans heq)
    simp_rw [← Finset.smul_sum, hsum1] at hsum
    simpa using congrArg (fun M : Matrix (ZMod 3) (ZMod 3) ℂ ↦ M 0 0) hsum

end SequentialRealizations

end Papers.arxiv_2502_19871
