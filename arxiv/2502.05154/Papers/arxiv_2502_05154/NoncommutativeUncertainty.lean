module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Noncommutative
   Heisenberg-Robertson-Schrodinger Uncertainty Principles", arXiv:2502.05154 (v1),
   https://arxiv.org/abs/2502.05154. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Papers.arxiv_2502_05154.UnboundedMorphisms

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Noncommutative Heisenberg–Robertson–Schrödinger Uncertainty Principles

This module formalizes Theorem 2.1 (including Abstract Inequalities (1) and (2))
and Corollary 2.2 of K. Mahesh Krishna, *Noncommutative Heisenberg-Robertson-Schrodinger
Uncertainty Principles* (`arXiv:2502.05154v1`).

## Main declarations

* `Papers.arxiv_2502_05154.theorem_2_1_i_first`,
  `Papers.arxiv_2502_05154.theorem_2_1_i_second_of_commute`,
  `Papers.arxiv_2502_05154.theorem_2_1_i_second_comm`: Theorem 2.1(i), including the
  commutativity condition required for the lower bound
  `-(1/4) • (⟪[A,B]x, x⟫ + [⟪Ax,x⟫, ⟪Bx,x⟫])^2`.
* `Papers.arxiv_2502_05154.commutator_sq_eq_mul_adj`: algebraic identity relating
  `-(⟪[A,B]x, x⟫ + [⟪Ax,x⟫, ⟪Bx,x⟫])^2` to `(⟪[A,B]x, x⟫ + [⟪Ax,x⟫, ⟪Bx,x⟫]) *
  (⟪x, [A,B]x⟫ - [⟪Ax,x⟫, ⟪Bx,x⟫])`.
* `Papers.arxiv_2502_05154.theorem_2_1_ii_first`,
  `Papers.arxiv_2502_05154.theorem_2_1_ii_second_comm`,
  `Papers.arxiv_2502_05154.theorem_2_1_iii_first`,
  `Papers.arxiv_2502_05154.theorem_2_1_iii_second_comm`,
  `Papers.arxiv_2502_05154.theorem_2_1_iv_first`,
  `Papers.arxiv_2502_05154.theorem_2_1_iv_second_comm`: Theorem 2.1(ii)–(iv).
* `Papers.arxiv_2502_05154.theorem_2_1_v_first`,
  `Papers.arxiv_2502_05154.theorem_2_1_v_second`: Theorem 2.1(v).
* `Papers.arxiv_2502_05154.theorem_2_1_vi`, `Papers.arxiv_2502_05154.theorem_2_1_vii`:
  Theorem 2.1(vi) and (vii) (Abstract Inequalities (1) and (2)), proved unconditionally for
  arbitrary noncommutative unital C*-algebras.
* `Papers.arxiv_2502_05154.theorem_2_1_viii`, `Papers.arxiv_2502_05154.theorem_2_1_ix`:
  Theorem 2.1(viii) and (ix) in the commutative C*-algebra case.
* `Papers.arxiv_2502_05154.corollary_2_2_i`, `Papers.arxiv_2502_05154.corollary_2_2_ii`,
  `Papers.arxiv_2502_05154.corollary_2_2_iii`, `Papers.arxiv_2502_05154.corollary_2_2_iv`:
  Corollary 2.2(i)–(iv) (Noncommutative Heisenberg–Robertson Uncertainty Principles).

## Source correspondence

* `NON_HEISENBERG.tex` (`arXiv:2502.05154v1`):
  - Abstract (1) and (2) (lines 83–87) and Theorem 2.1 (lines 164–216):
    `theorem_2_1_i_first` through `theorem_2_1_ix`.
  - Corollary 2.2 (lines 272–293): `corollary_2_2_i` through `corollary_2_2_iv`.

## Formalization notes

1. In Theorem 2.1(i)–(iv), the second inequality `c * star c ≥ -(c - star c)^2 / 4` holds when
   `A` is commutative (or when `c + star c` and `c - star c` commute), but fails in general for
   noncommutative C*-algebras such as `M_2(ℂ)` (see `README.md#formalization-notes`).
2. In the rewritten commutator products in Theorem 2.1(i)–(vii) and Corollary 2.2(i),
   `star [⟪Ax, x⟫, ⟪Bx, x⟫] = -[⟪Ax, x⟫, ⟪Bx, x⟫]`, so the second factor carries a minus sign
   `- [⟪Ax, x⟫, ⟪Bx, x⟫]` rather than `+ [⟪Ax, x⟫, ⟪Bx, x⟫]`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace LinearPMap

namespace Papers.arxiv_2502_05154

section CStarAlgebraHelpers

/-- For any element `c` in a `StarAddMonoid`, `c + star c` is self-adjoint. -/
private lemma isSelfAdjoint_add_star {A : Type*} [AddCommMonoid A] [StarAddMonoid A] (c : A) :
    IsSelfAdjoint (c + star c) := by
  rw [IsSelfAdjoint, star_add, star_star, add_comm]

/-- In a C*-algebra `A`, `(c + star c) ^ 2` is nonnegative for every `c : A`. -/
lemma sq_add_star_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (c : A) :
    0 ≤ (c + star c) ^ 2 := by
  have h := star_mul_self_nonneg (c + star c)
  rwa [(isSelfAdjoint_add_star c).star_eq, ← sq] at h

/-- Algebraic polarization identity
`2 • (c * star c + star c * c) = (c + star c)^2 - (c - star c)^2`
valid in every noncommutative `*-ring`. -/
lemma two_nsmul_mul_star_add_star_mul {A : Type*} [Ring A] [StarRing A] (c : A) :
    2 • (c * star c + star c * c) = (c + star c) ^ 2 - (c - star c) ^ 2 := by
  simp only [sq, add_mul, mul_add, sub_mul, mul_sub, two_nsmul]
  abel

/-- In any C*-algebra `A`, `-(c - star c)^2 ≤ 2 • (c * star c + star c * c)`. -/
lemma neg_sq_sub_star_le_two_nsmul_anticomm {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (c : A) :
    -(c - star c) ^ 2 ≤ 2 • (c * star c + star c * c) := by
  rw [two_nsmul_mul_star_add_star_mul]
  conv_rhs => rw [sub_eq_add_neg]
  exact le_add_of_nonneg_left (sq_add_star_nonneg c)

/-- When `c + star c` and `c - star c` commute in a C*-algebra `A`,
`-(1 / 4 : ℝ) • (c - star c) ^ 2 ≤ c * star c`. -/
lemma neg_quarter_sq_sub_star_le_mul_star_of_commute {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {c : A} (hcomm : Commute (c + star c) (c - star c)) :
    -(1 / 4 : ℝ) • (c - star c) ^ 2 ≤ c * star c := by
  have hcomm_mul : c * star c = star c * c := by
    have h1 : (c + star c) * (c - star c) - (c - star c) * (c + star c) = 0 :=
      sub_eq_zero.mpr hcomm.eq
    have h2 : (c + star c) * (c - star c) - (c - star c) * (c + star c) =
        2 • (star c * c - c * star c) := by
      simp only [add_mul, mul_add, sub_mul, mul_sub, two_nsmul]
      abel
    rw [h2] at h1
    have h3 : (2 : ℝ) • (star c * c - c * star c) = 0 := by
      rw [two_smul, ← two_nsmul]
      exact h1
    have h4 := congrArg ((2 : ℝ)⁻¹ • ·) h3
    simp only [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul, smul_zero,
      sub_eq_zero] at h4
    exact h4.symm
  have hle : -(c - star c) ^ 2 ≤ (4 : ℝ) • (c * star c) := by
    calc -(c - star c) ^ 2 ≤ 2 • (c * star c + star c * c) :=
          neg_sq_sub_star_le_two_nsmul_anticomm c
      _ = 2 • (c * star c + c * star c) := by rw [hcomm_mul]
      _ = (4 : ℝ) • (c * star c) := by
          have h4 : (4 : ℝ) = (1 + 1) + (1 + 1) := by norm_num
          rw [two_nsmul, h4, add_smul, add_smul, one_smul]
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) := by norm_num
  have hmul := smul_le_smul_of_nonneg_left hle hpos.le
  rw [smul_neg, smul_smul] at hmul
  norm_num at hmul
  simpa [neg_smul] using hmul

/-- Square root of a real-scalar multiple of a square in a C*-algebra:
`CFC.sqrt ((r ^ 2) • (b ^ 2)) = r • b` for `0 ≤ r` and `0 ≤ b`. -/
lemma cfc_sqrt_sq_smul_sq {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {r : ℝ} (hr : 0 ≤ r) {b : A} (hb : 0 ≤ b) :
    CFC.sqrt ((r ^ 2) • (b ^ 2)) = r • b := by
  have hsq : (r ^ 2) • (b ^ 2) = (r • b) ^ 2 := by
    conv_rhs => rw [sq, smul_mul_smul_comm]
    rw [sq, sq]
  rw [hsq]
  exact CFC.sqrt_sq (r • b) (smul_nonneg hr hb)

end CStarAlgebraHelpers

section MainTheorems

variable (A : Type*) {E : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [AddCommGroup E] [Module ℂ E] [Module A E] [Norm E] [LeftCStarModule A E]

local notation "⟪" x ", " y "⟫" => inner A x y

omit [StarOrderedRing A] in
private lemma inner_centeredVec_add_star {T S : E →ₗ.[A] E}
    (hT : IsModuleSymmetric A T) (hS : IsModuleSymmetric A S)
    {x : E} (hx : x ∈ (opComm T S).domain) (hx1 : ⟪x, x⟫ = 1) :
    ⟪centeredVec A T x (OpMulMem.ofMem hx.2).mem_right,
        centeredVec A S x (OpMulMem.ofMem hx.1).mem_right⟫ +
      star ⟪centeredVec A T x (OpMulMem.ofMem hx.2).mem_right,
        centeredVec A S x (OpMulMem.ofMem hx.1).mem_right⟫ =
      ⟪opAntiComm T S ⟨x, hx⟩, x⟫ -
        ringAntiComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
          ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫ := by
  rw [LeftCStarModule.star_inner]
  exact inner_centeredVec_add_swap A hT hS hx hx1

omit [StarOrderedRing A] in
private lemma inner_centeredVec_sub_star {T S : E →ₗ.[A] E}
    (hT : IsModuleSymmetric A T) (hS : IsModuleSymmetric A S)
    {x : E} (hx : x ∈ (opComm T S).domain) (hx1 : ⟪x, x⟫ = 1) :
    ⟪centeredVec A T x (OpMulMem.ofMem hx.2).mem_right,
        centeredVec A S x (OpMulMem.ofMem hx.1).mem_right⟫ -
      star ⟪centeredVec A T x (OpMulMem.ofMem hx.2).mem_right,
        centeredVec A S x (OpMulMem.ofMem hx.1).mem_right⟫ =
      -(⟪opComm T S ⟨x, hx⟩, x⟫ +
        ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
          ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) := by
  rw [LeftCStarModule.star_inner]
  exact inner_centeredVec_sub_swap A hT hS hx hx1

/-- **Theorem 2.1(i), first inequality**: for symmetric/self-adjoint morphisms `T, S` on `E` and
`x ∈ 𝒟(TS) ∩ 𝒟(ST)` with `⟪x, x⟫_A = 1`,
`(⟪Tx, Sx⟫_A - ⟪Tx, x⟫_A ⟪Sx, x⟫_A)(⟪Sx, Tx⟫_A - ⟪Sx, x⟫_A ⟪Tx, x⟫_A) ≤ Δ_x(S)^2 • d_x(T)^2`. -/
theorem theorem_2_1_i_first {T S : E →ₗ.[A] E}
    (hT : IsModuleSymmetric A T) (hS : IsModuleSymmetric A S)
    {x : E} (hx : x ∈ (opComm T S).domain) (hx1 : ⟪x, x⟫ = 1) :
    (⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩⟫ -
        ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫ *
          ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) *
      (⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩⟫ -
        ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫ *
          ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫) ≤
      normUncertainty A S x (OpMulMem.ofMem hx.1).mem_right ^ 2 •
        modularUncertainty A T x (OpMulMem.ofMem hx.2).mem_right ^ 2 := by
  rw [← inner_centeredVec_cross A hS (OpMulMem.ofMem hx.2).mem_right
      (OpMulMem.ofMem hx.1).mem_right hx1,
    ← inner_centeredVec_cross A hT (OpMulMem.ofMem hx.1).mem_right
      (OpMulMem.ofMem hx.2).mem_right hx1,
    modularUncertainty_sq A hT (OpMulMem.ofMem hx.2).mem_right hx1,
    ← inner_centeredVec_self A hT (OpMulMem.ofMem hx.2).mem_right hx1,
    normUncertainty_def, LeftCStarModule.norm_sq_eq A]
  exact LeftCStarModule.inner_mul_inner_swap_le

/-- **Theorem 2.1(i), second inequality (commuting real/imaginary parts)**: when the real and
imaginary parts of `⟪Tx, Sx⟫_A - ⟪Tx, x⟫_A ⟪Sx, x⟫_A` commute (in particular when `A` is
commutative),
`-(1/4) • (⟪[T, S]x, x⟫_A + [⟪Tx, x⟫_A, ⟪Sx, x⟫_A])^2 ≤
  (⟪Tx, Sx⟫_A - ⟪Tx, x⟫_A ⟪Sx, x⟫_A)(⟪Sx, Tx⟫_A - ⟪Sx, x⟫_A ⟪Tx, x⟫_A)`. -/
theorem theorem_2_1_i_second_of_commute {T S : E →ₗ.[A] E}
    (hT : IsModuleSymmetric A T) (hS : IsModuleSymmetric A S)
    {x : E} (hx : x ∈ (opComm T S).domain) (hx1 : ⟪x, x⟫ = 1)
    (hcomm : Commute
      (⟪opAntiComm T S ⟨x, hx⟩, x⟫ -
        ringAntiComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
          ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫)
      (-(⟪opComm T S ⟨x, hx⟩, x⟫ +
        ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
          ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫))) :
    -(1 / 4 : ℝ) •
        (⟪opComm T S ⟨x, hx⟩, x⟫ +
          ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
            ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) ^ 2 ≤
      (⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩⟫ -
          ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫ *
            ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) *
        (⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩⟫ -
          ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫ *
            ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫) := by
  have hadd := inner_centeredVec_add_star A hT hS hx hx1
  have hsub := inner_centeredVec_sub_star A hT hS hx hx1
  rw [← hadd, ← hsub] at hcomm
  have hle := neg_quarter_sq_sub_star_le_mul_star_of_commute hcomm
  rw [hsub, neg_sq] at hle
  rw [← inner_centeredVec_cross A hS (OpMulMem.ofMem hx.2).mem_right
      (OpMulMem.ofMem hx.1).mem_right hx1,
    ← inner_centeredVec_cross A hT (OpMulMem.ofMem hx.1).mem_right
      (OpMulMem.ofMem hx.2).mem_right hx1,
    ← LeftCStarModule.star_inner (centeredVec A T x (OpMulMem.ofMem hx.2).mem_right)
      (centeredVec A S x (OpMulMem.ofMem hx.1).mem_right)]
  exact hle

/-- **Theorem 2.1(i), second inequality when `A` is commutative**. -/
theorem theorem_2_1_i_second_comm (hcommA : ∀ a b : A, Commute a b)
    {T S : E →ₗ.[A] E}
    (hT : IsModuleSymmetric A T) (hS : IsModuleSymmetric A S)
    {x : E} (hx : x ∈ (opComm T S).domain) (hx1 : ⟪x, x⟫ = 1) :
    -(1 / 4 : ℝ) • (⟪opComm T S ⟨x, hx⟩, x⟫) ^ 2 ≤
      (⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩⟫ -
          ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫ *
            ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) *
        (⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩⟫ -
          ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫ *
            ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫) := by
  have h := theorem_2_1_i_second_of_commute A hT hS hx hx1 (hcommA _ _)
  simpa [ringComm_of_commute (hcommA _ _)] using h

omit [StarOrderedRing A] in
/-- **Repaired commutator square identity** (Theorem 2.1(i)–(vii) and Corollary 2.2(i)):
`-(⟪[T, S]x, x⟫_A + [⟪Tx, x⟫_A, ⟪Sx, x⟫_A])^2 =
  (⟪[T, S]x, x⟫_A + [⟪Tx, x⟫_A, ⟪Sx, x⟫_A]) * (⟪x, [T, S]x⟫_A - [⟪Tx, x⟫_A, ⟪Sx, x⟫_A])`. -/
theorem commutator_sq_eq_mul_adj {T S : E →ₗ.[A] E}
    (hT : IsModuleSymmetric A T) (hS : IsModuleSymmetric A S)
    {x : E} (hx : x ∈ (opComm T S).domain) (hx1 : ⟪x, x⟫ = 1) :
    -(⟪opComm T S ⟨x, hx⟩, x⟫ +
        ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
          ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) ^ 2 =
      (⟪opComm T S ⟨x, hx⟩, x⟫ +
        ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
          ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) *
      (⟪x, opComm T S ⟨x, hx⟩⟫ -
        ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
          ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) := by
  set c : A :=
    ⟪centeredVec A T x (OpMulMem.ofMem hx.2).mem_right,
      centeredVec A S x (OpMulMem.ofMem hx.1).mem_right⟫
  have hsub : c - star c =
      -(⟪opComm T S ⟨x, hx⟩, x⟫ +
        ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
          ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) :=
    inner_centeredVec_sub_star A hT hS hx hx1
  have hstar_k :
      star (⟪opComm T S ⟨x, hx⟩, x⟫ +
        ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
          ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) =
        -(⟪opComm T S ⟨x, hx⟩, x⟫ +
          ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
            ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) := by
    have h1 := congrArg star hsub
    simp only [star_sub, star_star, star_neg] at h1
    have h2 : star c - c = -(c - star c) := by abel
    rw [h2, hsub, neg_neg] at h1
    have h3 := congrArg Neg.neg h1
    simp only [neg_neg] at h3
    exact h3.symm
  have hstar_expand :
      star (⟪opComm T S ⟨x, hx⟩, x⟫ +
        ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
          ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) =
        ⟪x, opComm T S ⟨x, hx⟩⟫ -
          ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
            ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫ := by
    rw [star_add, LeftCStarModule.star_inner, ringComm_def, star_sub, star_mul, star_mul,
      (isSelfAdjoint_inner_apply_self A hT (OpMulMem.ofMem hx.2).mem_right).star_eq,
      (isSelfAdjoint_inner_apply_self A hS (OpMulMem.ofMem hx.1).mem_right).star_eq]
    abel
  rw [← hstar_expand, hstar_k, sq, mul_neg]

/-- **Theorem 2.1(ii), first inequality**:
`√((⟪Tx, Sx⟫_A - ⟪Tx, x⟫_A ⟪Sx, x⟫_A)(⟪Sx, Tx⟫_A - ⟪Sx, x⟫_A ⟪Tx, x⟫_A)) ≤ Δ_x(S) • d_x(T)`. -/
theorem theorem_2_1_ii_first {T S : E →ₗ.[A] E}
    (hT : IsModuleSymmetric A T) (hS : IsModuleSymmetric A S)
    {x : E} (hx : x ∈ (opComm T S).domain) (hx1 : ⟪x, x⟫ = 1) :
    CFC.sqrt
        ((⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩⟫ -
            ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫ *
              ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) *
          (⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩⟫ -
            ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫ *
              ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫)) ≤
      normUncertainty A S x (OpMulMem.ofMem hx.1).mem_right •
        modularUncertainty A T x (OpMulMem.ofMem hx.2).mem_right :=
  (CFC.sqrt_le_sqrt _ _ (theorem_2_1_i_first A hT hS hx hx1)).trans_eq
    (cfc_sqrt_sq_smul_sq (LeftCStarModule.norm_nonneg A)
      (modularUncertainty_nonneg A T x (OpMulMem.ofMem hx.2).mem_right))

/-- **Theorem 2.1(ii), second inequality when `A` is commutative**. -/
theorem theorem_2_1_ii_second_comm (hcommA : ∀ a b : A, Commute a b)
    {T S : E →ₗ.[A] E}
    (hT : IsModuleSymmetric A T) (hS : IsModuleSymmetric A S)
    {x : E} (hx : x ∈ (opComm T S).domain) (hx1 : ⟪x, x⟫ = 1) :
    (1 / 2 : ℝ) •
        CFC.sqrt (⟪opComm T S ⟨x, hx⟩, x⟫ * ⟪x, opComm T S ⟨x, hx⟩⟫) ≤
      CFC.sqrt
        ((⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩⟫ -
            ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫ *
              ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) *
          (⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩⟫ -
            ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫ *
              ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫)) := by
  have h1 := theorem_2_1_i_second_comm A hcommA hT hS hx hx1
  have hsq_eq : -(1 / 4 : ℝ) • (⟪opComm T S ⟨x, hx⟩, x⟫) ^ 2 =
      ((1 / 2 : ℝ) ^ 2) • (⟪opComm T S ⟨x, hx⟩, x⟫ * ⟪x, opComm T S ⟨x, hx⟩⟫) := by
    have hadj := commutator_sq_eq_mul_adj A hT hS hx hx1
    simp only [ringComm_of_commute (hcommA _ _), add_zero, sub_zero] at hadj
    rw [neg_smul, ← hadj, smul_neg]
    norm_num
  rw [hsq_eq] at h1
  have hnonneg : 0 ≤ ⟪opComm T S ⟨x, hx⟩, x⟫ * ⟪x, opComm T S ⟨x, hx⟩⟫ := by
    rw [← LeftCStarModule.star_inner (opComm T S ⟨x, hx⟩) x]
    exact mul_star_self_nonneg _
  set prod : A := ⟪opComm T S ⟨x, hx⟩, x⟫ * ⟪x, opComm T S ⟨x, hx⟩⟫
  set rhs : A :=
    (⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩⟫ -
        ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫ *
          ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) *
      (⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩⟫ -
        ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫ *
          ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫)
  calc (1 / 2 : ℝ) • CFC.sqrt prod
      = CFC.sqrt (((1 / 2 : ℝ) ^ 2) • (CFC.sqrt prod) ^ 2) :=
        (cfc_sqrt_sq_smul_sq (by norm_num) (CFC.sqrt_nonneg _)).symm
    _ = CFC.sqrt (((1 / 2 : ℝ) ^ 2) • prod) := by rw [CFC.sq_sqrt _ hnonneg]
    _ ≤ CFC.sqrt rhs := CFC.sqrt_le_sqrt _ _ h1

/-- **Theorem 2.1(iii), first inequality** (symmetrized in `T, S`). -/
theorem theorem_2_1_iii_first {T S : E →ₗ.[A] E}
    (hT : IsModuleSymmetric A T) (hS : IsModuleSymmetric A S)
    {x : E} (hx : x ∈ (opComm T S).domain) (hx1 : ⟪x, x⟫ = 1) :
    (⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩⟫ -
        ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫ *
          ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫) *
      (⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩⟫ -
        ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫ *
          ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) ≤
      normUncertainty A T x (OpMulMem.ofMem hx.2).mem_right ^ 2 •
        modularUncertainty A S x (OpMulMem.ofMem hx.1).mem_right ^ 2 :=
  theorem_2_1_i_first A hS hT ⟨hx.2, hx.1⟩ hx1

/-- **Theorem 2.1(iii), second inequality when `A` is commutative**. -/
theorem theorem_2_1_iii_second_comm (hcommA : ∀ a b : A, Commute a b)
    {T S : E →ₗ.[A] E}
    (hT : IsModuleSymmetric A T) (hS : IsModuleSymmetric A S)
    {x : E} (hx : x ∈ (opComm T S).domain) (hx1 : ⟪x, x⟫ = 1) :
    -(1 / 4 : ℝ) • (⟪opComm S T ⟨x, ⟨hx.2, hx.1⟩⟩, x⟫) ^ 2 ≤
      (⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩⟫ -
          ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫ *
            ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫) *
        (⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩⟫ -
          ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫ *
            ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) :=
  theorem_2_1_i_second_comm A hcommA hS hT ⟨hx.2, hx.1⟩ hx1

/-- **Theorem 2.1(iv), first inequality** (symmetrized in `T, S`). -/
theorem theorem_2_1_iv_first {T S : E →ₗ.[A] E}
    (hT : IsModuleSymmetric A T) (hS : IsModuleSymmetric A S)
    {x : E} (hx : x ∈ (opComm T S).domain) (hx1 : ⟪x, x⟫ = 1) :
    CFC.sqrt
        ((⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩⟫ -
            ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫ *
              ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫) *
          (⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩⟫ -
            ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫ *
              ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫)) ≤
      normUncertainty A T x (OpMulMem.ofMem hx.2).mem_right •
        modularUncertainty A S x (OpMulMem.ofMem hx.1).mem_right :=
  theorem_2_1_ii_first A hS hT ⟨hx.2, hx.1⟩ hx1

/-- **Theorem 2.1(iv), second inequality when `A` is commutative**. -/
theorem theorem_2_1_iv_second_comm (hcommA : ∀ a b : A, Commute a b)
    {T S : E →ₗ.[A] E}
    (hT : IsModuleSymmetric A T) (hS : IsModuleSymmetric A S)
    {x : E} (hx : x ∈ (opComm T S).domain) (hx1 : ⟪x, x⟫ = 1) :
    (1 / 2 : ℝ) •
        CFC.sqrt (⟪opComm S T ⟨x, ⟨hx.2, hx.1⟩⟩, x⟫ * ⟪x, opComm S T ⟨x, ⟨hx.2, hx.1⟩⟩⟫) ≤
      CFC.sqrt
        ((⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩⟫ -
            ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫ *
              ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫) *
          (⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩⟫ -
            ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫ *
              ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫)) :=
  theorem_2_1_ii_second_comm A hcommA hS hT ⟨hx.2, hx.1⟩ hx1

/-- **Theorem 2.1(v), first inequality** (unconditional for noncommutative `A`):
`‖⟪Tx, Sx⟫_A - ⟪Tx, x⟫_A ⟪Sx, x⟫_A‖ ≤ Δ_x(T) * Δ_x(S)`. -/
theorem theorem_2_1_v_first {T S : E →ₗ.[A] E}
    (hS : IsModuleSymmetric A S)
    {x : E} (hxT : x ∈ T.domain) (hxS : x ∈ S.domain) (hx1 : ⟪x, x⟫ = 1) :
    ‖⟪T ⟨x, hxT⟩, S ⟨x, hxS⟩⟫ - ⟪T ⟨x, hxT⟩, x⟫ * ⟪S ⟨x, hxS⟩, x⟫‖ ≤
      normUncertainty A T x hxT * normUncertainty A S x hxS := by
  rw [← inner_centeredVec_cross A hS hxT hxS hx1, normUncertainty_def, normUncertainty_def]
  exact LeftCStarModule.norm_inner_le

omit [StarOrderedRing A] in
/-- **Theorem 2.1(v), second inequality** (unconditional for noncommutative `A`):
`(1/2) * ‖⟪[T, S]x, x⟫_A + [⟪Tx, x⟫_A, ⟪Sx, x⟫_A]‖ ≤ ‖⟪Tx, Sx⟫_A - ⟪Tx, x⟫_A ⟪Sx, x⟫_A‖`. -/
theorem theorem_2_1_v_second {T S : E →ₗ.[A] E}
    (hT : IsModuleSymmetric A T) (hS : IsModuleSymmetric A S)
    {x : E} (hx : x ∈ (opComm T S).domain) (hx1 : ⟪x, x⟫ = 1) :
    (1 / 2 : ℝ) *
        ‖⟪opComm T S ⟨x, hx⟩, x⟫ +
          ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
            ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫‖ ≤
      ‖⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩⟫ -
        ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫ *
          ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫‖ := by
  set c : A :=
    ⟪centeredVec A T x (OpMulMem.ofMem hx.2).mem_right,
      centeredVec A S x (OpMulMem.ofMem hx.1).mem_right⟫
  have hc_eq : c =
      ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩⟫ -
        ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫ *
          ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫ :=
    inner_centeredVec_cross A hS (OpMulMem.ofMem hx.2).mem_right
      (OpMulMem.ofMem hx.1).mem_right hx1
  have hc_star : star c =
      ⟪centeredVec A S x (OpMulMem.ofMem hx.1).mem_right,
        centeredVec A T x (OpMulMem.ofMem hx.2).mem_right⟫ :=
    LeftCStarModule.star_inner _ _
  have hsub :
      -(⟪opComm T S ⟨x, hx⟩, x⟫ +
        ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
          ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) =
      c - star c := by
    rw [hc_star]
    exact (inner_centeredVec_sub_swap A hT hS hx hx1).symm
  have hnorm :
      ‖⟪opComm T S ⟨x, hx⟩, x⟫ +
        ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
          ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫‖ ≤
      2 * ‖c‖ := by
    calc ‖⟪opComm T S ⟨x, hx⟩, x⟫ +
          ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
            ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫‖
        = ‖-(⟪opComm T S ⟨x, hx⟩, x⟫ +
            ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
              ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫)‖ :=
          (norm_neg _).symm
      _ = ‖c - star c‖ := by rw [hsub]
      _ ≤ ‖c‖ + ‖star c‖ := norm_sub_le _ _
      _ = 2 * ‖c‖ := by rw [norm_star, two_mul]
  rw [← hc_eq]
  linarith

/-- **Theorem 2.1(vi) (Noncommutative Heisenberg–Robertson–Schrödinger Uncertainty Principle,
Abstract Inequality (1))**: unconditionally for any noncommutative unital C*-algebra `A`,
`Δ_x(S)^2 • d_x(T)^2 + Δ_x(T)^2 • d_x(S)^2 ≥
  (1/2) • ((⟪{T, S}x, x⟫_A - {⟪Tx, x⟫_A, ⟪Sx, x⟫_A})^2 -
    (⟪[T, S]x, x⟫_A + [⟪Tx, x⟫_A, ⟪Sx, x⟫_A])^2)`. -/
theorem theorem_2_1_vi {T S : E →ₗ.[A] E}
    (hT : IsModuleSymmetric A T) (hS : IsModuleSymmetric A S)
    {x : E} (hx : x ∈ (opComm T S).domain) (hx1 : ⟪x, x⟫ = 1) :
    (1 / 2 : ℝ) •
        ((⟪opAntiComm T S ⟨x, hx⟩, x⟫ -
            ringAntiComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
              ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) ^ 2 -
          (⟪opComm T S ⟨x, hx⟩, x⟫ +
            ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
              ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) ^ 2) ≤
      normUncertainty A S x (OpMulMem.ofMem hx.1).mem_right ^ 2 •
          modularUncertainty A T x (OpMulMem.ofMem hx.2).mem_right ^ 2 +
        normUncertainty A T x (OpMulMem.ofMem hx.2).mem_right ^ 2 •
          modularUncertainty A S x (OpMulMem.ofMem hx.1).mem_right ^ 2 := by
  set c : A :=
    ⟪centeredVec A T x (OpMulMem.ofMem hx.2).mem_right,
      centeredVec A S x (OpMulMem.ofMem hx.1).mem_right⟫
  have h1 := theorem_2_1_i_first A hT hS hx hx1
  have h3 := theorem_2_1_iii_first A hT hS hx hx1
  rw [← inner_centeredVec_cross A hS (OpMulMem.ofMem hx.2).mem_right
      (OpMulMem.ofMem hx.1).mem_right hx1,
    ← inner_centeredVec_cross A hT (OpMulMem.ofMem hx.1).mem_right
      (OpMulMem.ofMem hx.2).mem_right hx1,
    ← LeftCStarModule.star_inner (centeredVec A T x (OpMulMem.ofMem hx.2).mem_right)
      (centeredVec A S x (OpMulMem.ofMem hx.1).mem_right)] at h1 h3
  have hsum : c * star c + star c * c ≤
      normUncertainty A S x (OpMulMem.ofMem hx.1).mem_right ^ 2 •
          modularUncertainty A T x (OpMulMem.ofMem hx.2).mem_right ^ 2 +
        normUncertainty A T x (OpMulMem.ofMem hx.2).mem_right ^ 2 •
          modularUncertainty A S x (OpMulMem.ofMem hx.1).mem_right ^ 2 :=
    add_le_add h1 h3
  have hadd := inner_centeredVec_add_star A hT hS hx hx1
  have hsub := inner_centeredVec_sub_star A hT hS hx hx1
  have hpol : (1 / 2 : ℝ) • ((c + star c) ^ 2 - (c - star c) ^ 2) = c * star c + star c * c := by
    rw [← two_nsmul_mul_star_add_star_mul c, two_nsmul, ← two_smul ℝ, smul_smul]
    norm_num
  rw [← neg_sq (⟪opComm T S ⟨x, hx⟩, x⟫ +
      ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
        ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫), ← hadd, ← hsub, hpol]
  exact hsum

/-- **Theorem 2.1(vii) (Noncommutative Heisenberg–Robertson–Schrödinger Uncertainty Principle,
Abstract Inequality (2))**: unconditionally for any noncommutative unital C*-algebra `A`,
`Δ_x(T) * Δ_x(S) ≥
  (1/2) * √‖(⟪{T, S}x, x⟫_A - {⟪Tx, x⟫_A, ⟪Sx, x⟫_A})^2 -
    (⟪[T, S]x, x⟫_A + [⟪Tx, x⟫_A, ⟪Sx, x⟫_A])^2‖`. -/
theorem theorem_2_1_vii {T S : E →ₗ.[A] E}
    (hT : IsModuleSymmetric A T) (hS : IsModuleSymmetric A S)
    {x : E} (hx : x ∈ (opComm T S).domain) (hx1 : ⟪x, x⟫ = 1) :
    (1 / 2 : ℝ) *
        √‖(⟪opAntiComm T S ⟨x, hx⟩, x⟫ -
            ringAntiComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
              ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) ^ 2 -
          (⟪opComm T S ⟨x, hx⟩, x⟫ +
            ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
              ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) ^ 2‖ ≤
      normUncertainty A T x (OpMulMem.ofMem hx.2).mem_right *
        normUncertainty A S x (OpMulMem.ofMem hx.1).mem_right := by
  set c : A :=
    ⟪centeredVec A T x (OpMulMem.ofMem hx.2).mem_right,
      centeredVec A S x (OpMulMem.ofMem hx.1).mem_right⟫
  have hadd := inner_centeredVec_add_star A hT hS hx hx1
  have hsub := inner_centeredVec_sub_star A hT hS hx hx1
  have hnorm_bound :
      ‖(⟪opAntiComm T S ⟨x, hx⟩, x⟫ -
          ringAntiComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
            ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) ^ 2 -
        (⟪opComm T S ⟨x, hx⟩, x⟫ +
          ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
            ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) ^ 2‖ ≤
        4 * ‖c‖ ^ 2 := by
    rw [← neg_sq (⟪opComm T S ⟨x, hx⟩, x⟫ +
        ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
          ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫), ← hadd, ← hsub,
      ← two_nsmul_mul_star_add_star_mul c, two_nsmul, ← two_smul ℝ, norm_smul]
    norm_num
    calc 2 * ‖c * star c + star c * c‖
        ≤ 2 * (‖c * star c‖ + ‖star c * c‖) := by gcongr; exact norm_add_le _ _
      _ = 2 * (‖c‖ ^ 2 + ‖c‖ ^ 2) := by
          rw [CStarRing.norm_self_mul_star, CStarRing.norm_star_mul_self, sq]
      _ = 4 * ‖c‖ ^ 2 := by ring
  have hcs : ‖c‖ ≤
      normUncertainty A T x (OpMulMem.ofMem hx.2).mem_right *
        normUncertainty A S x (OpMulMem.ofMem hx.1).mem_right :=
    LeftCStarModule.norm_inner_le
  have hsqrt :
      √‖(⟪opAntiComm T S ⟨x, hx⟩, x⟫ -
          ringAntiComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
            ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) ^ 2 -
        (⟪opComm T S ⟨x, hx⟩, x⟫ +
          ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
            ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) ^ 2‖ ≤
        2 * ‖c‖ := by
    calc √_ ≤ √(4 * ‖c‖ ^ 2) := Real.sqrt_le_sqrt hnorm_bound
      _ = √((2 * ‖c‖) ^ 2) := by ring_nf
      _ = 2 * ‖c‖ := Real.sqrt_sq (by positivity)
  linarith

/-- **Theorem 2.1(viii)**: commutative C*-algebra specialization of Theorem 2.1(vi). -/
theorem theorem_2_1_viii (hcommA : ∀ a b : A, Commute a b)
    {T S : E →ₗ.[A] E}
    (hT : IsModuleSymmetric A T) (hS : IsModuleSymmetric A S)
    {x : E} (hx : x ∈ (opComm T S).domain) (hx1 : ⟪x, x⟫ = 1) :
    (1 / 2 : ℝ) •
        ((⟪opAntiComm T S ⟨x, hx⟩, x⟫ -
            2 * (⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫ *
              ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫)) ^ 2 -
          (⟪opComm T S ⟨x, hx⟩, x⟫) ^ 2) ≤
      normUncertainty A S x (OpMulMem.ofMem hx.1).mem_right ^ 2 •
          modularUncertainty A T x (OpMulMem.ofMem hx.2).mem_right ^ 2 +
        normUncertainty A T x (OpMulMem.ofMem hx.2).mem_right ^ 2 •
          modularUncertainty A S x (OpMulMem.ofMem hx.1).mem_right ^ 2 := by
  have h := theorem_2_1_vi A hT hS hx hx1
  simpa [ringAntiComm_of_commute (hcommA _ _), ringComm_of_commute (hcommA _ _)] using h

/-- **Theorem 2.1(ix)**: commutative C*-algebra specialization of Theorem 2.1(vii). -/
theorem theorem_2_1_ix (hcommA : ∀ a b : A, Commute a b)
    {T S : E →ₗ.[A] E}
    (hT : IsModuleSymmetric A T) (hS : IsModuleSymmetric A S)
    {x : E} (hx : x ∈ (opComm T S).domain) (hx1 : ⟪x, x⟫ = 1) :
    (1 / 2 : ℝ) *
        √‖(⟪opAntiComm T S ⟨x, hx⟩, x⟫ -
            2 * (⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫ *
              ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫)) ^ 2 -
          (⟪opComm T S ⟨x, hx⟩, x⟫) ^ 2‖ ≤
      normUncertainty A T x (OpMulMem.ofMem hx.2).mem_right *
        normUncertainty A S x (OpMulMem.ofMem hx.1).mem_right := by
  have h := theorem_2_1_vii A hT hS hx hx1
  simpa [ringAntiComm_of_commute (hcommA _ _), ringComm_of_commute (hcommA _ _)] using h

/-- **Corollary 2.2(i) (Noncommutative Heisenberg–Robertson Uncertainty Principle, modular
squared form)** (with repaired commutator sign): unconditionally for any noncommutative unital
C*-algebra `A`,
`Δ_x(S)^2 • d_x(T)^2 + Δ_x(T)^2 • d_x(S)^2 ≥
  (1/2) • (⟪[T, S]x, x⟫_A + [⟪Tx, x⟫_A, ⟪Sx, x⟫_A])(⟪x, [T, S]x⟫_A - [⟪Tx, x⟫_A, ⟪Sx, x⟫_A])`. -/
theorem corollary_2_2_i {T S : E →ₗ.[A] E}
    (hT : IsModuleSymmetric A T) (hS : IsModuleSymmetric A S)
    {x : E} (hx : x ∈ (opComm T S).domain) (hx1 : ⟪x, x⟫ = 1) :
    (1 / 2 : ℝ) •
        ((⟪opComm T S ⟨x, hx⟩, x⟫ +
            ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
              ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) *
          (⟪x, opComm T S ⟨x, hx⟩⟫ -
            ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
              ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫)) ≤
      normUncertainty A S x (OpMulMem.ofMem hx.1).mem_right ^ 2 •
          modularUncertainty A T x (OpMulMem.ofMem hx.2).mem_right ^ 2 +
        normUncertainty A T x (OpMulMem.ofMem hx.2).mem_right ^ 2 •
          modularUncertainty A S x (OpMulMem.ofMem hx.1).mem_right ^ 2 := by
  set c : A :=
    ⟪centeredVec A T x (OpMulMem.ofMem hx.2).mem_right,
      centeredVec A S x (OpMulMem.ofMem hx.1).mem_right⟫
  have hc_star : star c =
      ⟪centeredVec A S x (OpMulMem.ofMem hx.1).mem_right,
        centeredVec A T x (OpMulMem.ofMem hx.2).mem_right⟫ :=
    LeftCStarModule.star_inner _ _
  have hadd : c + star c =
      ⟪opAntiComm T S ⟨x, hx⟩, x⟫ -
        ringAntiComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
          ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫ := by
    rw [hc_star]
    exact inner_centeredVec_add_swap A hT hS hx hx1
  have hnonneg :
      0 ≤ (⟪opAntiComm T S ⟨x, hx⟩, x⟫ -
        ringAntiComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
          ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) ^ 2 := by
    rw [← hadd]
    exact sq_add_star_nonneg c
  calc (1 / 2 : ℝ) •
          ((⟪opComm T S ⟨x, hx⟩, x⟫ +
              ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
                ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) *
            (⟪x, opComm T S ⟨x, hx⟩⟫ -
              ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
                ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫))
      = (1 / 2 : ℝ) •
          (-(⟪opComm T S ⟨x, hx⟩, x⟫ +
            ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
              ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) ^ 2) := by
        rw [commutator_sq_eq_mul_adj A hT hS hx hx1]
    _ ≤ (1 / 2 : ℝ) •
          ((⟪opAntiComm T S ⟨x, hx⟩, x⟫ -
              ringAntiComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
                ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) ^ 2 -
            (⟪opComm T S ⟨x, hx⟩, x⟫ +
              ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
                ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫) ^ 2) := by
        gcongr
        rw [sub_eq_add_neg]
        exact le_add_of_nonneg_left hnonneg
    _ ≤ normUncertainty A S x (OpMulMem.ofMem hx.1).mem_right ^ 2 •
            modularUncertainty A T x (OpMulMem.ofMem hx.2).mem_right ^ 2 +
          normUncertainty A T x (OpMulMem.ofMem hx.2).mem_right ^ 2 •
            modularUncertainty A S x (OpMulMem.ofMem hx.1).mem_right ^ 2 :=
        theorem_2_1_vi A hT hS hx hx1

/-- **Corollary 2.2(ii) (Noncommutative Heisenberg–Robertson Uncertainty Principle, norm form)**:
unconditionally for any noncommutative unital C*-algebra `A`,
`Δ_x(T) * Δ_x(S) ≥ (1/2) * ‖⟪[T, S]x, x⟫_A + [⟪Tx, x⟫_A, ⟪Sx, x⟫_A]‖`. -/
theorem corollary_2_2_ii {T S : E →ₗ.[A] E}
    (hT : IsModuleSymmetric A T) (hS : IsModuleSymmetric A S)
    {x : E} (hx : x ∈ (opComm T S).domain) (hx1 : ⟪x, x⟫ = 1) :
    (1 / 2 : ℝ) *
        ‖⟪opComm T S ⟨x, hx⟩, x⟫ +
          ringComm ⟪T ⟨x, (OpMulMem.ofMem hx.2).mem_right⟩, x⟫
            ⟪S ⟨x, (OpMulMem.ofMem hx.1).mem_right⟩, x⟫‖ ≤
      normUncertainty A T x (OpMulMem.ofMem hx.2).mem_right *
        normUncertainty A S x (OpMulMem.ofMem hx.1).mem_right :=
  (theorem_2_1_v_second A hT hS hx hx1).trans
    (theorem_2_1_v_first A hS (OpMulMem.ofMem hx.2).mem_right
      (OpMulMem.ofMem hx.1).mem_right hx1)

/-- **Corollary 2.2(iii)**: commutative C*-algebra specialization of Corollary 2.2(i). -/
theorem corollary_2_2_iii (hcommA : ∀ a b : A, Commute a b)
    {T S : E →ₗ.[A] E}
    (hT : IsModuleSymmetric A T) (hS : IsModuleSymmetric A S)
    {x : E} (hx : x ∈ (opComm T S).domain) (hx1 : ⟪x, x⟫ = 1) :
    (1 / 2 : ℝ) • (⟪opComm T S ⟨x, hx⟩, x⟫ * ⟪x, opComm T S ⟨x, hx⟩⟫) ≤
      normUncertainty A S x (OpMulMem.ofMem hx.1).mem_right ^ 2 •
          modularUncertainty A T x (OpMulMem.ofMem hx.2).mem_right ^ 2 +
        normUncertainty A T x (OpMulMem.ofMem hx.2).mem_right ^ 2 •
          modularUncertainty A S x (OpMulMem.ofMem hx.1).mem_right ^ 2 := by
  have h := corollary_2_2_i A hT hS hx hx1
  simpa [ringComm_of_commute (hcommA _ _)] using h

/-- **Corollary 2.2(iv)**: commutative C*-algebra specialization of Corollary 2.2(ii). -/
theorem corollary_2_2_iv (hcommA : ∀ a b : A, Commute a b)
    {T S : E →ₗ.[A] E}
    (hT : IsModuleSymmetric A T) (hS : IsModuleSymmetric A S)
    {x : E} (hx : x ∈ (opComm T S).domain) (hx1 : ⟪x, x⟫ = 1) :
    (1 / 2 : ℝ) * ‖⟪opComm T S ⟨x, hx⟩, x⟫‖ ≤
      normUncertainty A T x (OpMulMem.ofMem hx.2).mem_right *
        normUncertainty A S x (OpMulMem.ofMem hx.1).mem_right := by
  have h := corollary_2_2_ii A hT hS hx hx1
  simpa [ringComm_of_commute (hcommA _ _)] using h

end MainTheorems

end Papers.arxiv_2502_05154
