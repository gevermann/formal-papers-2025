/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Müller, "On Euler's magic matrices
   of sizes $3$ and $8$", arXiv:2504.16260, https://arxiv.org/abs/2504.16260, DOI:
   https://doi.org/10.4064/aa250422-2-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2504_16260.Defs
public import TauCeti.Algebra.CayleyDickson.Quaternion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Octonion Multiplication Matrices and $8 \times 8$ Proper Euler's Magic Matrices

This module formalizes Sections 1 and 3 of Peter Müller, *On Euler's magic matrices of sizes
$3$ and $8$* (`arXiv:2504.16260v2`), including:
- the left and right octonion multiplication matrices $L(a,b,\dots,h)$ and $R(p,q,\dots,w)$ and
  their identification with left and right multiplication in the Cayley–Dickson octonions
  `TauCeti.CayleyDickson (Quaternion R)`;
- the quadratic forms $A(a,b,\dots,w)$ and $B(a,b,\dots,w)$, structural obstructions when
  $a = h = 0$ or $a = \dots = h = 1$, the naive-search integer example, and the degree-$1$
  elimination criteria in Section 3.4 (`eq:w1`);
- the explicit $8 \times 8$ integer proper Euler's magic matrix (Theorem 1.3) and the
  $4$-parameter rational-function family over $\mathbb{Q}(q,r,t,u)$ (`t:8x8`).

## Main declarations

- `octLeft` and `octRight`: the $8 \times 8$ octonion left and right multiplication matrices
  $L(a,b,\dots,h)$ and $R(p,q,\dots,w)$.
- `octFromVec` and `octToVec`: coordinate identification between `Fin 8 → R` and
  `TauCeti.CayleyDickson (Quaternion R)`, with `octFromVec_mulVec_octLeft` and
  `octFromVec_mulVec_octRight`.
- `octLeft_mul_octRight_mul_transpose`: $M M^T = (a^2+\dots+h^2)(p^2+\dots+w^2) I_8$.
- `formA` and `formB`: the diagonal-difference and diagonal-sum quadratic forms.
- `isProperEulerMagicMatrix_naiveSearchExample`: the $8 \times 8$ integer solution from
  Section 3.2.
- `exampleEightMatrix` and `isProperEulerMagicMatrix_exampleEight`: the explicit $8 \times 8$
  integer proper Euler's magic matrix (Theorem 1.3).
- `paramEightMatrix` and `isProperEulerMagicMatrix_paramEight`: the $4$-parameter family of
  proper Euler's magic matrices over $\mathbb{Q}(q,r,t,u)$ (`t:8x8`), together with its
  specialization at $(q,r,t,u) = (-55,-11,-27,-148)$ recovering `exampleEightMatrix`.

## Source correspondence

- Section 1 & 3 definitions (`euler_magic_matrices_v2.tex`, lines 138–178, 372–378):
  `octLeft`, `octRight`, `octFromVec_mulVec_octLeft`, `octFromVec_mulVec_octRight`,
  `octLeft_mul_octRight_mul_transpose`, `formA`, `formB`.
- Theorem 1.3 (`euler_magic_matrices_v2.tex`, lines 184–205):
  `exampleEightMatrix`, `octLeft_mul_octRight_eq_exampleEightMatrix`,
  `isProperEulerMagicMatrix_exampleEight`.
- `t:8x8` (`euler_magic_matrices_v2.tex`, lines 206–225):
  `polyEightX`, `paramEightMatrix`, `isProperEulerMagicMatrix_paramEight`.
- Section 3.1–3.4 analysis (`euler_magic_matrices_v2.tex`, lines 396–536):
  `octMul_entry_07_sub_70`, `formA_ones`, `isProperEulerMagicMatrix_naiveSearchExample`,
  `formA_formB_linear_in_w`.
-/

@[expose] public section

namespace Papers.arxiv_2504_16260

open Matrix MvPolynomial

/-- Left multiplication matrix $L(a, b, c, d, e, f, g, h)$ for the octonions. -/
def octLeft {R : Type*} [Neg R] (a b c d e f g h : R) : Matrix (Fin 8) (Fin 8) R :=
  ![![a, -b, -c, -d, -e, -f, -g, -h],
    ![b,  a, -d,  c, -f,  e,  h, -g],
    ![c,  d,  a, -b, -g, -h,  e,  f],
    ![d, -c,  b,  a, -h,  g, -f,  e],
    ![e,  f,  g,  h,  a, -b, -c, -d],
    ![f, -e,  h, -g,  b,  a,  d, -c],
    ![g, -h, -e,  f,  c, -d,  a,  b],
    ![h,  g, -f, -e,  d,  c, -b,  a]]

/-- Right multiplication matrix $R(p, q, r, s, t, u, v, w)$ for the octonions. -/
def octRight {R : Type*} [Neg R] (p q r s t u v w : R) : Matrix (Fin 8) (Fin 8) R :=
  ![![p, -q, -r, -s, -t, -u, -v, -w],
    ![q,  p,  s, -r,  u, -t, -w,  v],
    ![r, -s,  p,  q,  v,  w, -t, -u],
    ![s,  r, -q,  p,  w, -v,  u, -t],
    ![t, -u, -v, -w,  p,  q,  r,  s],
    ![u,  t, -w,  v, -q,  p, -s,  r],
    ![v,  w,  t, -u, -r,  s,  p, -q],
    ![w, -v,  u,  t, -s, -r,  q,  p]]

private lemma sum_fin8 {M : Type*} [AddCommMonoid M] (f : Fin 8 → M) :
    ∑ i : Fin 8, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  abel

private lemma vec8_0 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 : α) :
    (![x0, x1, x2, x3, x4, x5, x6, x7] : Fin 8 → α) 0 = x0 := rfl
private lemma vec8_1 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 : α) :
    (![x0, x1, x2, x3, x4, x5, x6, x7] : Fin 8 → α) 1 = x1 := rfl
private lemma vec8_2 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 : α) :
    (![x0, x1, x2, x3, x4, x5, x6, x7] : Fin 8 → α) 2 = x2 := rfl
private lemma vec8_3 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 : α) :
    (![x0, x1, x2, x3, x4, x5, x6, x7] : Fin 8 → α) 3 = x3 := rfl
private lemma vec8_4 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 : α) :
    (![x0, x1, x2, x3, x4, x5, x6, x7] : Fin 8 → α) 4 = x4 := rfl
private lemma vec8_5 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 : α) :
    (![x0, x1, x2, x3, x4, x5, x6, x7] : Fin 8 → α) 5 = x5 := rfl
private lemma vec8_6 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 : α) :
    (![x0, x1, x2, x3, x4, x5, x6, x7] : Fin 8 → α) 6 = x6 := rfl
private lemma vec8_7 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 : α) :
    (![x0, x1, x2, x3, x4, x5, x6, x7] : Fin 8 → α) 7 = x7 := rfl

private lemma vec4_0 {α : Type*} (x0 x1 x2 x3 : α) : (![x0, x1, x2, x3] : Fin 4 → α) 0 = x0 := rfl
private lemma vec4_1 {α : Type*} (x0 x1 x2 x3 : α) : (![x0, x1, x2, x3] : Fin 4 → α) 1 = x1 := rfl
private lemma vec4_2 {α : Type*} (x0 x1 x2 x3 : α) : (![x0, x1, x2, x3] : Fin 4 → α) 2 = x2 := rfl
private lemma vec4_3 {α : Type*} (x0 x1 x2 x3 : α) : (![x0, x1, x2, x3] : Fin 4 → α) 3 = x3 := rfl

private lemma rev8_0 : Fin.rev (0 : Fin 8) = 7 := rfl
private lemma rev8_1 : Fin.rev (1 : Fin 8) = 6 := rfl
private lemma rev8_2 : Fin.rev (2 : Fin 8) = 5 := rfl
private lemma rev8_3 : Fin.rev (3 : Fin 8) = 4 := rfl
private lemma rev8_4 : Fin.rev (4 : Fin 8) = 3 := rfl
private lemma rev8_5 : Fin.rev (5 : Fin 8) = 2 := rfl
private lemma rev8_6 : Fin.rev (6 : Fin 8) = 1 := rfl
private lemma rev8_7 : Fin.rev (7 : Fin 8) = 0 := rfl

private lemma forall_fin8 {P : Fin 8 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

/-- Coordinate map from `Fin 8 → R` to the Cayley–Dickson octonions
`TauCeti.CayleyDickson (Quaternion R)`. -/
def octFromVec {R : Type*} [Ring R] (v : Fin 8 → R) : TauCeti.CayleyDickson (Quaternion R) :=
  ⟨⟨v 0, v 1, v 2, v 3⟩, ⟨v 4, v 5, v 6, v 7⟩⟩

/-- Inverse coordinate map from `TauCeti.CayleyDickson (Quaternion R)` to `Fin 8 → R`. -/
def octToVec {R : Type*} [Ring R] (z : TauCeti.CayleyDickson (Quaternion R)) : Fin 8 → R :=
  ![z.fst.re, z.fst.imI, z.fst.imJ, z.fst.imK, z.snd.re, z.snd.imI, z.snd.imJ, z.snd.imK]

@[simp]
theorem octFromVec_octToVec {R : Type*} [Ring R] (z : TauCeti.CayleyDickson (Quaternion R)) :
    octFromVec (octToVec z) = z := by
  ext <;> rfl

@[simp]
theorem octToVec_octFromVec {R : Type*} [Ring R] (v : Fin 8 → R) :
    octToVec (octFromVec v) = v := by
  ext i
  fin_cases i <;> rfl

/-- `octLeft a b c d e f g h` represents left multiplication by
$x = \langle (a,b,c,d), (e,f,g,h) \rangle$ in `TauCeti.CayleyDickson (Quaternion R)`. -/
theorem octFromVec_mulVec_octLeft {R : Type*} [CommRing R]
    (a b c d e f g h : R) (z : Fin 8 → R) :
    octFromVec (octLeft a b c d e f g h *ᵥ z) =
      (⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ : TauCeti.CayleyDickson (Quaternion R)) * octFromVec z := by
  ext <;>
    (simp [octFromVec, octLeft, Matrix.mulVec, dotProduct, sum_fin8,
      vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7]
     ring)

/-- `octRight p q r s t u v w` represents right multiplication by
$y = \langle (p,q,r,s), (t,u,v,w) \rangle$ in `TauCeti.CayleyDickson (Quaternion R)`. -/
theorem octFromVec_mulVec_octRight {R : Type*} [CommRing R]
    (p q r s t u v w : R) (z : Fin 8 → R) :
    octFromVec (octRight p q r s t u v w *ᵥ z) =
      octFromVec z * (⟨⟨p, q, r, s⟩, ⟨t, u, v, w⟩⟩ : TauCeti.CayleyDickson (Quaternion R)) := by
  ext <;>
    (simp [octFromVec, octRight, Matrix.mulVec, dotProduct, sum_fin8,
      vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7]
     ring)

/-- $L(a,\dots,h) \cdot L(a,\dots,h)^T = (a^2 + b^2 + c^2 + d^2 + e^2 + f^2 + g^2 + h^2) I_8$. -/
theorem octLeft_mul_transpose {R : Type*} [CommRing R] (a b c d e f g h : R) :
    octLeft a b c d e f g h * (octLeft a b c d e f g h)ᵀ =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2) •
        (1 : Matrix (Fin 8) (Fin 8) R) := by
  ext i j
  revert i j
  apply forall_fin8 <;> apply forall_fin8 <;>
    (simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
       Matrix.one_apply, sum_fin8]
     simp only [octLeft, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7]
     first | rw [ite_true] | rw [ite_eq_right (fun h ↦ absurd h (by decide))]
     ring)

/-- $R(p,\dots,w) \cdot R(p,\dots,w)^T = (p^2 + q^2 + r^2 + s^2 + t^2 + u^2 + v^2 + w^2) I_8$. -/
theorem octRight_mul_transpose {R : Type*} [CommRing R] (p q r s t u v w : R) :
    octRight p q r s t u v w * (octRight p q r s t u v w)ᵀ =
      (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 + t ^ 2 + u ^ 2 + v ^ 2 + w ^ 2) •
        (1 : Matrix (Fin 8) (Fin 8) R) := by
  ext i j
  revert i j
  apply forall_fin8 <;> apply forall_fin8 <;>
    (simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
       Matrix.one_apply, sum_fin8]
     simp only [octRight, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7]
     first | rw [ite_true] | rw [ite_eq_right (fun h ↦ absurd h (by decide))]
     ring)

/-- For $M = L(a,\dots,h) \cdot R(p,\dots,w)$,
$M M^T = (a^2 + \dots + h^2)(p^2 + \dots + w^2) I_8$. -/
theorem octLeft_mul_octRight_mul_transpose {R : Type*} [CommRing R]
    (a b c d e f g h p q r s t u v w : R) :
    let M := octLeft a b c d e f g h * octRight p q r s t u v w
    M * Mᵀ =
      ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2) *
       (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 + t ^ 2 + u ^ 2 + v ^ 2 + w ^ 2)) •
        (1 : Matrix (Fin 8) (Fin 8) R) := by
  dsimp only
  calc
    (octLeft a b c d e f g h * octRight p q r s t u v w) *
        (octLeft a b c d e f g h * octRight p q r s t u v w)ᵀ
      = octLeft a b c d e f g h *
          (octRight p q r s t u v w * (octRight p q r s t u v w)ᵀ) *
          (octLeft a b c d e f g h)ᵀ := by
          rw [Matrix.transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = octLeft a b c d e f g h *
          ((p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 + t ^ 2 + u ^ 2 + v ^ 2 + w ^ 2) • 1) *
          (octLeft a b c d e f g h)ᵀ := by
          rw [octRight_mul_transpose]
    _ = (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 + t ^ 2 + u ^ 2 + v ^ 2 + w ^ 2) •
          (octLeft a b c d e f g h * (octLeft a b c d e f g h)ᵀ) := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    _ = ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2) *
         (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 + t ^ 2 + u ^ 2 + v ^ 2 + w ^ 2)) • 1 := by
          rw [octLeft_mul_transpose, smul_smul, mul_comm]

/-- The diagonal-difference quadratic form $A(a,b,\dots,w)$ in Section 3. -/
def formA {R : Type*} [CommRing R] (a b c d e f g h p q r s t u v w : R) : R :=
  let M := octLeft a b c d e f g h * octRight p q r s t u v w
  (∑ i : Fin 8, M i i ^ 2) - (∑ i : Fin 8, M i (Fin.rev i) ^ 2)

/-- The diagonal-sum quadratic form $B(a,b,\dots,w)$ in Section 3. -/
def formB {R : Type*} [CommRing R] (a b c d e f g h p q r s t u v w : R) : R :=
  let M := octLeft a b c d e f g h * octRight p q r s t u v w
  (∑ i : Fin 8, M i i ^ 2) + (∑ i : Fin 8, M i (Fin.rev i) ^ 2) -
    2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2) *
      (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 + t ^ 2 + u ^ 2 + v ^ 2 + w ^ 2)

/-- Over an integral domain with $2 \neq 0$, when
$\gamma = (a^2 + \dots + h^2)(p^2 + \dots + w^2) \neq 0$, $M = L \cdot R$ is an Euler's magic
matrix if and only if $A = 0$ and $B = 0$. -/
theorem isEulerMagicMatrix_octLeft_mul_octRight_iff
    {R : Type*} [CommRing R] [IsDomain R] (h2 : (2 : R) ≠ 0)
    (a b c d e f g h p q r s t u v w : R)
    (hγ : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2) *
      (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 + t ^ 2 + u ^ 2 + v ^ 2 + w ^ 2) ≠ 0) :
    IsEulerMagicMatrix (octLeft a b c d e f g h * octRight p q r s t u v w) ↔
      formA a b c d e f g h p q r s t u v w = 0 ∧
      formB a b c d e f g h p q r s t u v w = 0 := by
  set M := octLeft a b c d e f g h * octRight p q r s t u v w
  set γ := (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2) *
    (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 + t ^ 2 + u ^ 2 + v ^ 2 + w ^ 2)
  have horth : M * Mᵀ = γ • (1 : Matrix (Fin 8) (Fin 8) R) :=
    octLeft_mul_octRight_mul_transpose a b c d e f g h p q r s t u v w
  constructor
  · rintro ⟨γ', _, hmul', hdiag', hanti'⟩
    have hγγ' : γ' = γ := by
      rw [horth] at hmul'
      have h00 := congr_fun (congr_fun hmul' 0) 0
      simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at h00
      exact h00.symm
    subst hγγ'
    refine ⟨?_, ?_⟩
    · dsimp [formA, M]
      rw [hdiag', hanti', sub_self]
    · dsimp [formB, M, γ]
      rw [hdiag', hanti']
      ring
  · rintro ⟨hA, hB⟩
    dsimp [formA, formB, M, γ] at hA hB
    set S1 := ∑ i : Fin 8, M i i ^ 2
    set S2 := ∑ i : Fin 8, M i (Fin.rev i) ^ 2
    have hS1 : S1 = γ := by
      have h2s : (2 : R) * (S1 - γ) = 0 := by linear_combination hA + hB
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2s).resolve_left h2)
    have hS2 : S2 = γ := by
      linear_combination hS1 - hA
    exact ⟨γ, hγ, horth, hS1, hS2⟩

section Section3Analysis

/-- In $M = L(a,\dots,h) \cdot R(p,\dots,w)$, $m_{1,8} - m_{8,1} = -2(aw + hp)$, so $a = h = 0$
forces $m_{1,8} = m_{8,1}$ and $M$ cannot be proper (Section 3.1). -/
theorem octMul_entry_07_sub_70 {R : Type*} [CommRing R]
    (a b c d e f g h p q r s t u v w : R) :
    let M := octLeft a b c d e f g h * octRight p q r s t u v w
    M 0 7 - M 7 0 = -2 * (a * w + h * p) := by
  simp only [Matrix.mul_apply, sum_fin8]
  simp only [octLeft, octRight, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7]
  ring

/-- When $a = \dots = h = 1$, $A = 16(p+q+t+u)(r+s+v+w)$, while $m_{3,3} - m_{3,6} = 2(p+q+t+u)$
and $m_{2,2} - m_{2,7} = 2(r+s+v+w)$, so $A = 0$ precludes properness (Section 3.1). -/
theorem formA_ones {R : Type*} [CommRing R] (p q r s t u v w : R) :
    let M := octLeft 1 1 1 1 1 1 1 1 * octRight p q r s t u v w
    formA 1 1 1 1 1 1 1 1 p q r s t u v w = 16 * (p + q + t + u) * (r + s + v + w) ∧
    M 2 2 - M 2 5 = 2 * (p + q + t + u) ∧
    M 1 1 - M 1 6 = 2 * (r + s + v + w) := by
  simp only [formA, Matrix.mul_apply, sum_fin8,
    rev8_0, rev8_1, rev8_2, rev8_3, rev8_4, rev8_5, rev8_6, rev8_7]
  simp only [octLeft, octRight,
    vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7]
  refine ⟨by ring, by ring, by ring⟩

/-- Naive-search integer solution in Section 3.2:
$L(0, 1, 1, 1, 1, 1, -1, 5) \cdot R(45, -30, -60, 75, 90, 13, -14, -69)$ is a proper Euler's
magic matrix over $\mathbb{Z}$ ($\gamma = 786656$). -/
theorem isProperEulerMagicMatrix_naiveSearchExample :
    IsProperEulerMagicMatrix
      (octLeft (0 : ℤ) 1 1 1 1 1 (-1) 5 * octRight 45 (-30) (-60) 75 90 13 (-14) (-69)) := by
  refine ⟨⟨786656, by decide, ?_, by decide, by decide⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · rw [isProperMatrix_iff]
    intro i₁ j₁
    fin_cases i₁ <;> fin_cases j₁ <;> decide

private lemma formA_linear_in_w {R : Type*} [CommRing R]
    (a b c d e f g h p q r s t u v w : R)
    (hh : h = a ∨ h = -a) :
    formA a b c d e f g h p q r s t u v w =
      formA a b c d e f g h p q r s t u v 0 +
        w * (formA a b c d e f g h p q r s t u v 1 -
             formA a b c d e f g h p q r s t u v 0) := by
  rcases hh with rfl | h_eq
  · simp only [formA, Matrix.mul_apply, sum_fin8,
      rev8_0, rev8_1, rev8_2, rev8_3, rev8_4, rev8_5, rev8_6, rev8_7]
    simp only [octLeft, octRight,
      vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7]
    ring
  · rw [h_eq]
    set h' := -a
    simp only [formA, Matrix.mul_apply, sum_fin8,
      rev8_0, rev8_1, rev8_2, rev8_3, rev8_4, rev8_5, rev8_6, rev8_7]
    simp only [octLeft, octRight,
      vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7]
    ring

private lemma formB_linear_in_w {R : Type*} [CommRing R]
    (a b c d e f g h p q r s t u v w : R)
    (hh : h = a ∨ h = -a)
    (hsum : b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 = 6 * a ^ 2) :
    formB a b c d e f g h p q r s t u v w =
      formB a b c d e f g h p q r s t u v 0 +
        w * (formB a b c d e f g h p q r s t u v 1 -
             formB a b c d e f g h p q r s t u v 0) := by
  apply sub_eq_zero.mp
  have h2 : b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 - 6 * a ^ 2 = 0 :=
    sub_eq_zero.mpr hsum
  rcases hh with rfl | h_eq
  · simp only [formB, Matrix.mul_apply, sum_fin8,
      rev8_0, rev8_1, rev8_2, rev8_3, rev8_4, rev8_5, rev8_6, rev8_7]
    simp only [octLeft, octRight,
      vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7]
    calc
      _ = -2 * (w ^ 2 - w) *
            (b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 - 6 * h ^ 2) := by ring
      _ = 0 := by rw [h2, mul_zero]
  · obtain ⟨a', rfl⟩ : ∃ a', a = -a' := ⟨-a, (neg_neg a).symm⟩
    subst h_eq
    have h2' : b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 - 6 * a' ^ 2 = 0 := by
      linear_combination h2
    simp only [formB, Matrix.mul_apply, sum_fin8,
      rev8_0, rev8_1, rev8_2, rev8_3, rev8_4, rev8_5, rev8_6, rev8_7]
    simp only [octLeft, octRight,
      vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7]
    calc
      _ = -2 * (w ^ 2 - w) *
            (b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 - 6 * a' ^ 2) := by ring
      _ = 0 := by rw [h2', mul_zero]

/-- Under the Section 3.4 condition $h = \pm a$ and $b^2 + c^2 + d^2 + e^2 + f^2 + g^2 = 6a^2$,
the $w^2$ terms in $A$ and $B$ vanish, so $A$ and $B$ are affine-linear in $w$. -/
theorem formA_formB_linear_in_w {R : Type*} [CommRing R]
    (a b c d e f g h p q r s t u v w : R)
    (hh : h = a ∨ h = -a)
    (hsum : b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 = 6 * a ^ 2) :
    formA a b c d e f g h p q r s t u v w =
      formA a b c d e f g h p q r s t u v 0 +
        w * (formA a b c d e f g h p q r s t u v 1 -
             formA a b c d e f g h p q r s t u v 0) ∧
    formB a b c d e f g h p q r s t u v w =
      formB a b c d e f g h p q r s t u v 0 +
        w * (formB a b c d e f g h p q r s t u v 1 -
             formB a b c d e f g h p q r s t u v 0) :=
  ⟨formA_linear_in_w a b c d e f g h p q r s t u v w hh,
   formB_linear_in_w a b c d e f g h p q r s t u v w hh hsum⟩

end Section3Analysis

/-- The explicit $8 \times 8$ integer proper Euler's magic matrix in Theorem 1.3
($\gamma = 143072$). -/
def exampleEightMatrix : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![ 142, 197, -225,   30,   16,   57,  -13, -170],
    ![ -37, -60,  136,  201,  177,   98,  -32, -193],
    ![-283,  -4, -148,  -95,   71,  164,   10,   -1],
    ![ -22, 237,  181, -178,  138,  -29,  -45,   -8],
    ![-120,  97,   27,   74,  -62, -129,  293,  -82],
    ![  -9,  38, -116,  131,  235, -144,    0,  187],
    ![-103, 180,   50,  195, -163,   64, -132,  107],
    ![-126, -35,  -51,  -20,  -42, -247, -191, -154]]

/-- **Theorem 1.3 (matrix product identity)**:
$L(2, 1, 1, 4, 2, 1, 1, -2) \cdot R(-7, -55, -11, 1, -27, -13, -19, 4)$ equals
`exampleEightMatrix`. -/
theorem octLeft_mul_octRight_eq_exampleEightMatrix :
    octLeft (2 : ℤ) 1 1 4 2 1 1 (-2) * octRight (-7) (-55) (-11) 1 (-27) (-13) (-19) 4 =
      exampleEightMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- **Theorem 1.3**: `exampleEightMatrix` is a proper Euler's magic matrix over $\mathbb{Z}$
(with $\gamma = 143072$). -/
theorem isProperEulerMagicMatrix_exampleEight :
    IsProperEulerMagicMatrix exampleEightMatrix := by
  refine ⟨⟨143072, by decide, ?_, by decide, by decide⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · rw [isProperMatrix_iff]
    intro i₁ j₁
    fin_cases i₁ <;> fin_cases j₁ <;> decide

section ParametricFamily

/-- The rational function field $\mathbb{Q}(q, r, t, u)$ in four indeterminates. -/
abbrev RatFunc4 := FractionRing (MvPolynomial (Fin 4) ℚ)

/-- The denominator polynomial $X(q, r, t, u)$ in Theorem 1.4 (`t:8x8`). -/
noncomputable def polyEightX : MvPolynomial (Fin 4) ℚ :=
  let q : MvPolynomial (Fin 4) ℚ := X 0
  let r : MvPolynomial (Fin 4) ℚ := X 1
  let t : MvPolynomial (Fin 4) ℚ := X 2
  let u : MvPolynomial (Fin 4) ℚ := X 3
  7 * q ^ 2 + 7 * r ^ 2 + 21 * q * t - 7 * r * t + 34 * t ^ 2 -
    7 * q * u - 21 * t * u + 4 * u ^ 2 + 7 * q + 21 * r - 7 * u + 34

/-- Cleared-denominator polynomial matrix $(2 X u) \cdot M(q, r, t, u)$ over
$\mathbb{Q}[q, r, t, u]$. -/
noncomputable def paramEightPolyMatrix : Matrix (Fin 8) (Fin 8) (MvPolynomial (Fin 4) ℚ) :=
  let q : MvPolynomial (Fin 4) ℚ := X 0
  let r : MvPolynomial (Fin 4) ℚ := X 1
  let t : MvPolynomial (Fin 4) ℚ := X 2
  let u : MvPolynomial (Fin 4) ℚ := X 3
  let Xp := polyEightX
  octLeft (2 : MvPolynomial (Fin 4) ℚ) 1 1 4 2 1 1 (-2) *
    octRight (3 * (t ^ 2 - 1) * u ^ 2) (2 * Xp * u * q) (2 * Xp * u * r)
      (2 * Xp * u) (2 * Xp * u * t) (2 * Xp * u * (u - q - 3 * t - 1))
      (2 * Xp * u * (t - r - 3)) (Xp * (u ^ 2 - Xp))

/-- The $4$-parameter matrix $M = L \cdot R$ over $\mathbb{Q}(q, r, t, u)$ in Theorem 1.4
(`t:8x8`). -/
noncomputable def paramEightMatrix : Matrix (Fin 8) (Fin 8) RatFunc4 :=
  let f : MvPolynomial (Fin 4) ℚ →+* RatFunc4 := algebraMap _ _
  let q : RatFunc4 := f (X 0)
  let r : RatFunc4 := f (X 1)
  let t : RatFunc4 := f (X 2)
  let u : RatFunc4 := f (X 3)
  let Xf : RatFunc4 := f polyEightX
  octLeft (2 : RatFunc4) 1 1 4 2 1 1 (-2) *
    octRight (3 * (t ^ 2 - 1) * u / (2 * Xf)) q r 1 t
      (u - q - 3 * t - 1) (t - r - 3) ((u ^ 2 - Xf) / (2 * u))

private lemma octRight_smul_eq {R : Type*} [CommRing R] (c p q r s t u v w : R) :
    c • octRight p q r s t u v w =
      octRight (c * p) (c * q) (c * r) (c * s) (c * t) (c * u) (c * v) (c * w) := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  revert i j
  apply forall_fin8 <;> apply forall_fin8 <;>
    simp only [octRight, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7]
  all_goals exact mul_neg c _

private lemma octRight_map_eq {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (p q r s t u v w : R) :
    (octRight p q r s t u v w).map f =
      octRight (f p) (f q) (f r) (f s) (f t) (f u) (f v) (f w) := by
  ext i j
  rw [Matrix.map_apply]
  revert i j
  apply forall_fin8 <;> apply forall_fin8 <;>
    simp only [octRight, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7]
  all_goals exact map_neg f _

private lemma octLeft_map_eq {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (a b c d e f' g h : R) :
    (octLeft a b c d e f' g h).map f =
      octLeft (f a) (f b) (f c) (f d) (f e) (f f') (f g) (f h) := by
  ext i j
  rw [Matrix.map_apply]
  revert i j
  apply forall_fin8 <;> apply forall_fin8 <;>
    simp only [octLeft, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7]
  all_goals exact map_neg f _

/-- Evaluating `paramEightPolyMatrix` at $(q, r, t, u) = (-55, -11, -27, -148)$ yields
$-6834048 \cdot \mathrm{exampleEightMatrix}$ (recovering Theorem 1.3). -/
theorem eval_paramEightPolyMatrix_spec :
    let pt : Fin 4 → ℚ := ![-55, -11, -27, -148]
    paramEightPolyMatrix.map (MvPolynomial.eval pt) =
      (-6834048 : ℚ) • exampleEightMatrix.map (algebraMap ℤ ℚ) := by
  dsimp only
  let pt : Fin 4 → ℚ := ![-55, -11, -27, -148]
  let ev := MvPolynomial.eval pt
  have hevX : ev polyEightX = 23088 := by
    simp only [ev, polyEightX, pt, vec4_0, vec4_1, vec4_2, vec4_3,
      map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X]
    norm_num
  have hevq : ev (X 0) = -55 := by simp [ev, pt]
  have hevr : ev (X 1) = -11 := by simp [ev, pt]
  have hevt : ev (X 2) = -27 := by simp [ev, pt, vec4_2]
  have hevu : ev (X 3) = -148 := by simp [ev, pt, vec4_3]
  have hL : (octLeft (2 : MvPolynomial (Fin 4) ℚ) 1 1 4 2 1 1 (-2)).map ev =
      (octLeft (2 : ℤ) 1 1 4 2 1 1 (-2)).map (algebraMap ℤ ℚ) := by
    rw [octLeft_map_eq, octLeft_map_eq]
    simp only [map_neg, map_one, map_ofNat]
  have hR :
      (let q : MvPolynomial (Fin 4) ℚ := X 0
       let r : MvPolynomial (Fin 4) ℚ := X 1
       let t : MvPolynomial (Fin 4) ℚ := X 2
       let u : MvPolynomial (Fin 4) ℚ := X 3
       let Xp := polyEightX
       octRight (3 * (t ^ 2 - 1) * u ^ 2) (2 * Xp * u * q) (2 * Xp * u * r)
         (2 * Xp * u) (2 * Xp * u * t) (2 * Xp * u * (u - q - 3 * t - 1))
         (2 * Xp * u * (t - r - 3)) (Xp * (u ^ 2 - Xp))).map ev =
      (-6834048 : ℚ) •
        (octRight (-7 : ℤ) (-55) (-11) 1 (-27) (-13) (-19) 4).map (algebraMap ℤ ℚ) := by
    dsimp only
    rw [octRight_map_eq, octRight_map_eq, octRight_smul_eq]
    simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
      hevX, hevq, hevr, hevt, hevu]
    norm_num
  have hprod :
      ((octLeft (2 : ℤ) 1 1 4 2 1 1 (-2) * octRight (-7) (-55) (-11) 1 (-27) (-13) (-19) 4).map
        (algebraMap ℤ ℚ)) = exampleEightMatrix.map (algebraMap ℤ ℚ) := by
    rw [octLeft_mul_octRight_eq_exampleEightMatrix]
  calc
    paramEightPolyMatrix.map ev
      = (octLeft (2 : MvPolynomial (Fin 4) ℚ) 1 1 4 2 1 1 (-2)).map ev *
          (octRight (3 * ((X 2 : MvPolynomial (Fin 4) ℚ) ^ 2 - 1) * (X 3) ^ 2)
            (2 * polyEightX * X 3 * X 0) (2 * polyEightX * X 3 * X 1)
            (2 * polyEightX * X 3) (2 * polyEightX * X 3 * X 2)
            (2 * polyEightX * X 3 * (X 3 - X 0 - 3 * X 2 - 1))
            (2 * polyEightX * X 3 * (X 2 - X 1 - 3))
            (polyEightX * ((X 3) ^ 2 - polyEightX))).map ev := by
          simp only [paramEightPolyMatrix, Matrix.map_mul]
    _ = (octLeft (2 : ℤ) 1 1 4 2 1 1 (-2)).map (algebraMap ℤ ℚ) *
          ((-6834048 : ℚ) •
            (octRight (-7 : ℤ) (-55) (-11) 1 (-27) (-13) (-19) 4).map (algebraMap ℤ ℚ)) := by
          rw [hL, hR]
    _ = (-6834048 : ℚ) •
          ((octLeft (2 : ℤ) 1 1 4 2 1 1 (-2) *
            octRight (-7) (-55) (-11) 1 (-27) (-13) (-19) 4).map (algebraMap ℤ ℚ)) := by
          rw [Matrix.mul_smul, Matrix.map_mul]
    _ = (-6834048 : ℚ) • exampleEightMatrix.map (algebraMap ℤ ℚ) := by
          rw [hprod]

/-- For any $(q, r, t, u, x)$ over a commutative ring, the $8 \times 8$ octonion ansatz with
$L(2,1,1,4,2,1,1,-2)$ and $R(3(t^2-1)u^2, 2xuq, 2xur, 2xu, 2xut, 2xu(u-q-3t-1), 2xu(t-r-3),
x(u^2-x))$ satisfies $A = 0$ identically and $B = 64 u^2 x^2 (x - X(q, r, t, u))$
(Section 3.4). -/
theorem formA_formB_octEight_param {R : Type*} [CommRing R] (q r t u x : R) :
    let X0 : R :=
      7 * q ^ 2 + 7 * r ^ 2 + 21 * q * t - 7 * r * t + 34 * t ^ 2 -
        7 * q * u - 21 * t * u + 4 * u ^ 2 + 7 * q + 21 * r - 7 * u + 34
    formA 2 1 1 4 2 1 1 (-2)
        (3 * (t ^ 2 - 1) * u ^ 2) (2 * x * u * q) (2 * x * u * r)
        (2 * x * u) (2 * x * u * t) (2 * x * u * (u - q - 3 * t - 1))
        (2 * x * u * (t - r - 3)) (x * (u ^ 2 - x)) = 0 ∧
      formB 2 1 1 4 2 1 1 (-2)
        (3 * (t ^ 2 - 1) * u ^ 2) (2 * x * u * q) (2 * x * u * r)
        (2 * x * u) (2 * x * u * t) (2 * x * u * (u - q - 3 * t - 1))
        (2 * x * u * (t - r - 3)) (x * (u ^ 2 - x)) =
        64 * u ^ 2 * x ^ 2 * (x - X0) := by
  dsimp only
  constructor
  · simp only [formA, Matrix.mul_apply, sum_fin8,
      rev8_0, rev8_1, rev8_2, rev8_3, rev8_4, rev8_5, rev8_6, rev8_7]
    simp only [octLeft, octRight,
      vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7]
    ring
  · simp only [formB, Matrix.mul_apply, sum_fin8,
      rev8_0, rev8_1, rev8_2, rev8_3, rev8_4, rev8_5, rev8_6, rev8_7]
    simp only [octLeft, octRight,
      vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7]
    ring

/-- The cleared-denominator polynomial matrix `paramEightPolyMatrix` is a proper Euler's magic
matrix over $\mathbb{Q}[q, r, t, u]$. -/
theorem isProperEulerMagicMatrix_paramEightPolyMatrix :
    IsProperEulerMagicMatrix paramEightPolyMatrix := by
  let pt : Fin 4 → ℚ := ![-55, -11, -27, -148]
  let q : MvPolynomial (Fin 4) ℚ := X 0
  let r : MvPolynomial (Fin 4) ℚ := X 1
  let t : MvPolynomial (Fin 4) ℚ := X 2
  let u : MvPolynomial (Fin 4) ℚ := X 3
  let Xp := polyEightX
  let γ : MvPolynomial (Fin 4) ℚ :=
    (2 ^ 2 + 1 ^ 2 + 1 ^ 2 + 4 ^ 2 + 2 ^ 2 + 1 ^ 2 + 1 ^ 2 + (-2) ^ 2) *
      ((3 * (t ^ 2 - 1) * u ^ 2) ^ 2 + (2 * Xp * u * q) ^ 2 + (2 * Xp * u * r) ^ 2 +
       (2 * Xp * u) ^ 2 + (2 * Xp * u * t) ^ 2 + (2 * Xp * u * (u - q - 3 * t - 1)) ^ 2 +
       (2 * Xp * u * (t - r - 3)) ^ 2 + (Xp * (u ^ 2 - Xp)) ^ 2)
  have hγ : γ ≠ 0 := by
    intro h0
    have hev := congr_arg (MvPolynomial.eval pt) h0
    simp only [γ, Xp, polyEightX, q, r, t, u, pt,
      vec4_0, vec4_1, vec4_2, vec4_3,
      map_zero, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, eval_X] at hev
    norm_num at hev
  obtain ⟨hA, hB⟩ := formA_formB_octEight_param q r t u Xp
  have hB0 :
      formB (2 : MvPolynomial (Fin 4) ℚ) 1 1 4 2 1 1 (-2)
        (3 * (t ^ 2 - 1) * u ^ 2) (2 * Xp * u * q) (2 * Xp * u * r)
        (2 * Xp * u) (2 * Xp * u * t) (2 * Xp * u * (u - q - 3 * t - 1))
        (2 * Xp * u * (t - r - 3)) (Xp * (u ^ 2 - Xp)) = 0 := by
    rw [hB]
    have hXsub : Xp - (7 * q ^ 2 + 7 * r ^ 2 + 21 * q * t - 7 * r * t + 34 * t ^ 2 -
        7 * q * u - 21 * t * u + 4 * u ^ 2 + 7 * q + 21 * r - 7 * u + 34) = 0 :=
      sub_self polyEightX
    rw [hXsub, mul_zero]
  have h2poly : (2 : MvPolynomial (Fin 4) ℚ) ≠ 0 :=
    C_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)
  have hemm : IsEulerMagicMatrix paramEightPolyMatrix := by
    rw [paramEightPolyMatrix,
      isEulerMagicMatrix_octLeft_mul_octRight_iff h2poly _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hγ]
    exact ⟨hA, hB0⟩
  refine ⟨hemm, ?_⟩
  rw [isProperMatrix_iff]
  intro i₁ j₁ i₂ j₂ hsq
  have hev := congr_arg (MvPolynomial.eval pt) hsq
  simp only [map_pow] at hev
  have hspec := eval_paramEightPolyMatrix_spec
  have he1 : MvPolynomial.eval pt (paramEightPolyMatrix i₁ j₁) =
      (-6834048 : ℚ) * (exampleEightMatrix i₁ j₁ : ℚ) := by
    simpa using congr_fun (congr_fun hspec i₁) j₁
  have he2 : MvPolynomial.eval pt (paramEightPolyMatrix i₂ j₂) =
      (-6834048 : ℚ) * (exampleEightMatrix i₂ j₂ : ℚ) := by
    simpa using congr_fun (congr_fun hspec i₂) j₂
  rw [he1, he2] at hev
  have hsqQ : (exampleEightMatrix i₁ j₁ : ℚ) ^ 2 = (exampleEightMatrix i₂ j₂ : ℚ) ^ 2 := by
    have hc : ((-6834048 : ℚ) ^ 2) * (exampleEightMatrix i₁ j₁ : ℚ) ^ 2 =
        ((-6834048 : ℚ) ^ 2) * (exampleEightMatrix i₂ j₂ : ℚ) ^ 2 := by
      linear_combination hev
    exact mul_left_cancel₀ (by norm_num) hc
  have hsqZ : exampleEightMatrix i₁ j₁ ^ 2 = exampleEightMatrix i₂ j₂ ^ 2 := by
    exact_mod_cast hsqQ
  exact (isProperMatrix_iff exampleEightMatrix).mp
    isProperEulerMagicMatrix_exampleEight.2 i₁ j₁ i₂ j₂ hsqZ

/-- **Theorem 1.4 (`t:8x8`)**: Over the rational function field $\mathbb{Q}(q, r, t, u)$, the
$4$-parameter matrix $M = L \cdot R$ is a proper Euler's magic matrix. -/
theorem isProperEulerMagicMatrix_paramEight :
    IsProperEulerMagicMatrix paramEightMatrix := by
  let f : MvPolynomial (Fin 4) ℚ →+* RatFunc4 := algebraMap _ _
  have hinj : Function.Injective f := IsFractionRing.injective (MvPolynomial (Fin 4) ℚ) RatFunc4
  have hpoly : IsProperEulerMagicMatrix (paramEightPolyMatrix.map f) := by
    rcases isProperEulerMagicMatrix_paramEightPolyMatrix with ⟨⟨γ, hγ, hmul, hdiag, hanti⟩, hprop⟩
    refine ⟨⟨f γ, fun h ↦ hγ (hinj (h.trans (map_zero f).symm)), ?_, ?_, ?_⟩, ?_⟩
    · ext i j
      have hij := congr_arg f (congr_fun (congr_fun hmul i) j)
      simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, map_sum, map_mul,
        apply_ite] using hij
    · have hd := congr_arg f hdiag
      simpa [map_sum, map_pow] using hd
    · have ha := congr_arg f hanti
      simpa [map_sum, map_pow] using ha
    · intro p₁ p₂ hsq
      simp only [Matrix.map_apply, ← map_pow] at hsq
      exact hprop (hinj hsq)
  let q : RatFunc4 := f (X 0)
  let r : RatFunc4 := f (X 1)
  let t : RatFunc4 := f (X 2)
  let u : RatFunc4 := f (X 3)
  let Xf : RatFunc4 := f polyEightX
  have hX0 : Xf ≠ 0 := by
    intro h0
    have hpx : polyEightX = 0 := hinj (h0.trans (map_zero f).symm)
    have hev := congr_arg (MvPolynomial.eval 0) hpx
    simp only [polyEightX, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X,
      Pi.zero_apply] at hev
    norm_num at hev
  have hu0 : u ≠ 0 := by
    intro h0
    have hux : (X 3 : MvPolynomial (Fin 4) ℚ) = 0 := hinj (h0.trans (map_zero f).symm)
    exact MvPolynomial.X_ne_zero 3 hux
  have h2 : (2 : RatFunc4) ≠ 0 := by
    have h2p : (2 : MvPolynomial (Fin 4) ℚ) ≠ 0 :=
      C_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)
    intro h0
    apply h2p
    apply hinj
    simpa [map_ofNat] using h0
  have hscale : (2 * Xf * u) ≠ 0 := mul_ne_zero (mul_ne_zero h2 hX0) hu0
  have he1 : (2 * Xf * u) * (3 * (t ^ 2 - 1) * u / (2 * Xf)) = 3 * (t ^ 2 - 1) * u ^ 2 := by
    have h2X : 2 * Xf ≠ 0 := mul_ne_zero h2 hX0
    calc
      (2 * Xf * u) * (3 * (t ^ 2 - 1) * u / (2 * Xf))
        = ((2 * Xf) * (3 * (t ^ 2 - 1) * u / (2 * Xf))) * u := by ring
      _ = (3 * (t ^ 2 - 1) * u) * u := by rw [mul_div_cancel₀ _ h2X]
      _ = 3 * (t ^ 2 - 1) * u ^ 2 := by ring
  have he8 : (2 * Xf * u) * ((u ^ 2 - Xf) / (2 * u)) = Xf * (u ^ 2 - Xf) := by
    have h2u : 2 * u ≠ 0 := mul_ne_zero h2 hu0
    calc
      (2 * Xf * u) * ((u ^ 2 - Xf) / (2 * u))
        = Xf * ((2 * u) * ((u ^ 2 - Xf) / (2 * u))) := by ring
      _ = Xf * (u ^ 2 - Xf) := by rw [mul_div_cancel₀ _ h2u]
  have hRscale :
      (2 * Xf * u) •
        octRight (3 * (t ^ 2 - 1) * u / (2 * Xf)) q r 1 t
          (u - q - 3 * t - 1) (t - r - 3) ((u ^ 2 - Xf) / (2 * u)) =
      (octRight (3 * ((X 2 : MvPolynomial (Fin 4) ℚ) ^ 2 - 1) * (X 3) ^ 2)
        (2 * polyEightX * X 3 * X 0) (2 * polyEightX * X 3 * X 1)
        (2 * polyEightX * X 3) (2 * polyEightX * X 3 * X 2)
        (2 * polyEightX * X 3 * (X 3 - X 0 - 3 * X 2 - 1))
        (2 * polyEightX * X 3 * (X 2 - X 1 - 3))
        (polyEightX * ((X 3) ^ 2 - polyEightX))).map f := by
    rw [octRight_smul_eq, octRight_map_eq]
    simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, mul_one]
    dsimp only [q, r, t, u, Xf]
    rw [he1, he8]
  have hLmap :
      (octLeft (2 : MvPolynomial (Fin 4) ℚ) 1 1 4 2 1 1 (-2)).map f =
        octLeft (2 : RatFunc4) 1 1 4 2 1 1 (-2) := by
    rw [octLeft_map_eq]
    simp only [map_ofNat, map_one, map_neg]
  have heq : paramEightMatrix = (2 * Xf * u)⁻¹ • paramEightPolyMatrix.map f := by
    rw [eq_inv_smul_iff₀ hscale]
    calc
      (2 * Xf * u) • paramEightMatrix
        = octLeft (2 : RatFunc4) 1 1 4 2 1 1 (-2) *
            ((2 * Xf * u) •
              octRight (3 * (t ^ 2 - 1) * u / (2 * Xf)) q r 1 t
                (u - q - 3 * t - 1) (t - r - 3) ((u ^ 2 - Xf) / (2 * u))) := by
            unfold paramEightMatrix
            rw [Matrix.mul_smul]
      _ = (octLeft (2 : MvPolynomial (Fin 4) ℚ) 1 1 4 2 1 1 (-2)).map f *
            (octRight (3 * ((X 2 : MvPolynomial (Fin 4) ℚ) ^ 2 - 1) * (X 3) ^ 2)
              (2 * polyEightX * X 3 * X 0) (2 * polyEightX * X 3 * X 1)
              (2 * polyEightX * X 3) (2 * polyEightX * X 3 * X 2)
              (2 * polyEightX * X 3 * (X 3 - X 0 - 3 * X 2 - 1))
              (2 * polyEightX * X 3 * (X 2 - X 1 - 3))
              (polyEightX * ((X 3) ^ 2 - polyEightX))).map f := by
            rw [hLmap, hRscale]
      _ = paramEightPolyMatrix.map f := by
            simp only [paramEightPolyMatrix, Matrix.map_mul]
  rw [heq]
  exact hpoly.smul (inv_ne_zero hscale)

end ParametricFamily

end Papers.arxiv_2504_16260
