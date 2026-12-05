module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. H. M. Rashid, "Certain Upper Bounds on
the A-Numerical Radius of Operators in Semi-Hilbertian Spaces and Their Applications",
arXiv:2507.05398 (v1), https://arxiv.org/abs/2507.05398v1. Original paper copyright (c) 2025
M. H. M. Rashid, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See Papers/arxiv_2507_05398/README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SemiHilbert

import PaperLib.Analysis.InnerProductSpace.HolderMcCarthy
import Papers.arxiv_2507_05398.Preliminaries

/-!
# Upper Bounds on the A-Numerical Radius

This module formalizes the core `A`-numerical radius upper bounds from Section 3 of
M. H. M. Rashid, *Certain Upper Bounds on the A-Numerical Radius of Operators in Semi-Hilbertian
Spaces and Their Applications* (`arXiv:2507.05398v1`). The background inequalities
`(IN-3)`--`(IN-8)`, remark comparison inequalities, and concrete two-dimensional matrix witnesses
and counterexamples are formalized in `Papers.arxiv_2507_05398.UpperBoundsWitnesses`.

For a positive operator `0 ≤ A` on a complete complex Hilbert space `H` and `A`-adjointable
operators `T, S : H →L[ℂ] H`, the Gram operators `A.semiAdjoint T ∘L T` and `T ∘L A.semiAdjoint T`
are `A`-positive (`0 ≤ A ∘L _`), though not self-adjoint or positive in the ambient `C^*`-algebra
`H →L[ℂ] H`. Passing to the canonical induced operators `A.semiInduced hA _ _` on `EnergySpace A`
produces genuine positive Hilbert-space operators to which the continuous functional calculus real
power `· ^ r` (`1 ≤ r`) applies isometrically. Every real-exponent bound (`1 ≤ r : ℝ`) is proved on
`EnergySpace A` and paired with its direct `H →L[ℂ] H` integer-exponent specialization (`1 ≤ n : ℕ`)
expressed in terms of `A.deformedOpSeminorm`.

## Main declarations

* `Papers.arxiv_2507_05398.semiNumericalRadius_pow_four_le_add_mul`: two-parameter `(α, β)`
  fourth-power upper bound on `A.semiNumericalRadius T`.
* `Papers.arxiv_2507_05398.semiNumericalRadius_four_mul_rpow_le`,
  `Papers.arxiv_2507_05398.semiNumericalRadius_four_mul_pow_le`: real-exponent (`1 ≤ r`) and
  integer-exponent (`1 ≤ n`) pure `4r`-power upper bounds on `A.semiNumericalRadius T`.
* `Papers.arxiv_2507_05398.semiNumericalRadius_semiAdjoint_comp_four_mul_rpow_le`,
  `Papers.arxiv_2507_05398.semiNumericalRadius_semiAdjoint_comp_four_mul_pow_le`:
  real-exponent and integer-exponent mixed `4r`-power upper bounds on
  `A.semiNumericalRadius (A.semiAdjoint S ∘L T)`.
* `Papers.arxiv_2507_05398.semiNumericalRadius_gram_comp_rpow_le`,
  `Papers.arxiv_2507_05398.semiNumericalRadius_gram_comp_pow_le`: real-exponent and
  integer-exponent upper bounds on
  `A.semiNumericalRadius (A.semiAdjoint S ∘L S ∘L A.semiAdjoint T ∘L T) ^ r`.
* `Papers.arxiv_2507_05398.semiNumericalRadius_semiAdjoint_comp_four_mul_rpow_le_pure`,
  `Papers.arxiv_2507_05398.semiNumericalRadius_semiAdjoint_comp_four_mul_pow_le_pure`:
  real-exponent and integer-exponent pure `4r`-power upper bounds on
  `A.semiNumericalRadius (A.semiAdjoint S ∘L T)`.
* `Papers.arxiv_2507_05398.norm_two_mul_natCast_semiInduced_gram_add`: norm identity relating the
  `2n`-power sum of the induced Gram operators on `EnergySpace A` to `A.deformedOpSeminorm`.

## Source correspondence

Cites `arXiv:2507.05398v1` (`MOHD-2.tex`, Section 3; see
`Papers.arxiv_2507_05398.UpperBoundsWitnesses` for Section 1 `(IN-3)`--`(IN-8)`, Remarks 3.2,
3.5, and 3.12 `(CF1)`, Examples 3.3 and 3.6, and the counterexample to `Rahma1`):
* Theorem 3.1 (`Thm-3.1`, eq. `Ineq3.1`):
  `Papers.arxiv_2507_05398.semiNumericalRadius_pow_four_le_add_mul`.
* Theorem 3.4 (`Thm3.2`, eq. `Ineq3.2`):
  `Papers.arxiv_2507_05398.semiNumericalRadius_four_mul_rpow_le`,
  `Papers.arxiv_2507_05398.semiNumericalRadius_four_mul_pow_le`.
* Theorem 3.8 (unlabelled theorem, lines 554--560):
  `Papers.arxiv_2507_05398.semiNumericalRadius_semiAdjoint_comp_four_mul_rpow_le`,
  `Papers.arxiv_2507_05398.semiNumericalRadius_semiAdjoint_comp_four_mul_pow_le`.
* Corollary 3.9 (`Cor-AQ`, eq. `product-A1`):
  `Papers.arxiv_2507_05398.semiNumericalRadius_gram_comp_rpow_le`,
  `Papers.arxiv_2507_05398.semiNumericalRadius_gram_comp_pow_le`.
* Theorem 3.10 (`Rahma1`, lines 625--667):
  `Papers.arxiv_2507_05398.semiNumericalRadius_semiAdjoint_comp_four_mul_rpow_le_pure`,
  `Papers.arxiv_2507_05398.semiNumericalRadius_semiAdjoint_comp_four_mul_pow_le_pure`.

## Formalization Notes

* In `arXiv:2507.05398v1`, Theorem 3.10 (`\label{Rahma1}`, line 629) prints `w_A^{4r}(T)` on the
  left-hand side, whereas its proof establishes the bound for `w_A^{4r}(S^{\sharp_A} T)` (explicitly
  concluded on line 663). Because `S` can be scaled independently of `T`, the literal inequality
  with `w_A^{4r}(T)` fails for nonzero operators (for instance `A = 1`, `T = S = (1 / 2) • 1`,
  `α = 1`, `r = 1`, `β = 0` on `ℂ^2`, where `1 / 16 > 1 / 256`), as certified by
  `Papers.arxiv_2507_05398.exists_counterexample_rahma1_literal_lhs` in
  `Papers.arxiv_2507_05398.UpperBoundsWitnesses`. The intended inequality for
  `w_A^{4r}(S^{\sharp_A} T)` is proved in
  `Papers.arxiv_2507_05398.semiNumericalRadius_semiAdjoint_comp_four_mul_rpow_le_pure` and
  `Papers.arxiv_2507_05398.semiNumericalRadius_semiAdjoint_comp_four_mul_pow_le_pure`.
* Minor typographical slips in display formulas (resolved from the accompanying proofs): Theorem 3.4
  (`\label{Thm3.2}`, eq. `\label{Ineq3.2}`) writes `w_A^{4r}` for `w_A^{4r}(T)`, and Corollary 3.9
  (`\label{Cor-AQ}`, eq. `\label{product-A1}`) writes `(S^{\sharp_A} S x)^{2r}` for
  `(S^{\sharp_A} S)^{2r}`.
-/

public section

namespace Papers.arxiv_2507_05398

open ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace

private lemma two_mul_rpow_mul_le_quarter_sq {a b r N : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ r * b ^ r ≤ (1 / 2) * N) :
    a ^ (2 * r) * b ^ (2 * r) ≤ (1 / 4) * N ^ 2 := by
  calc a ^ (2 * r) * b ^ (2 * r)
      = (a ^ r * b ^ r) ^ 2 := by
        rw [mul_pow, ← Real.rpow_two (a ^ r), ← Real.rpow_two (b ^ r),
          ← Real.rpow_mul ha, ← Real.rpow_mul hb, mul_comm r 2]
    _ ≤ ((1 / 2) * N) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg ha r) (Real.rpow_nonneg hb r)) h 2
    _ = (1 / 4) * N ^ 2 := by ring

section SeminormHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma semiNumericalRadius_rpow_le_of_unit {A B : H →L[ℂ] H} (hA : 0 ≤ A)
    (hB : A.IsSemiBounded B) {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (h : ∀ x : H, A.deformedNorm x = 1 → ‖⟪x, A (B x)⟫_ℂ‖ ^ p ≤ C) :
    A.semiNumericalRadius B ^ p ≤ C := by
  have hle : A.semiNumericalRadius B ≤ C ^ p⁻¹ := by
    rw [semiNumericalRadius_le_iff hA hB (Real.rpow_nonneg hC p⁻¹)]
    intro x hx
    calc ‖⟪x, A (B x)⟫_ℂ‖
        = (‖⟪x, A (B x)⟫_ℂ‖ ^ p) ^ p⁻¹ := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp.ne', Real.rpow_one]
      _ ≤ C ^ p⁻¹ := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) (h x hx)
          (inv_nonneg.mpr hp.le)
  calc A.semiNumericalRadius B ^ p
      ≤ (C ^ p⁻¹) ^ p := Real.rpow_le_rpow (semiNumericalRadius_nonneg A B) hle hp.le
    _ = C := by rw [← Real.rpow_mul hC, inv_mul_cancel₀ hp.ne', Real.rpow_one]

private lemma semiNumericalRadius_pow_le_of_unit {A B : H →L[ℂ] H} (hA : 0 ≤ A)
    (hB : A.IsSemiBounded B) {n : ℕ} (hn : 1 ≤ n) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : H, A.deformedNorm x = 1 → ‖⟪x, A (B x)⟫_ℂ‖ ^ n ≤ C) :
    A.semiNumericalRadius B ^ n ≤ C := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [← Real.rpow_natCast]
  refine semiNumericalRadius_rpow_le_of_unit hA hB hn_pos hC fun x hx ↦ ?_
  rw [Real.rpow_natCast]
  exact h x hx

private lemma re_inner_add_le_opNorm (P Q : H →L[ℂ] H) {u : H} (hu : ‖u‖ = 1) :
    RCLike.re ⟪u, P u⟫_ℂ + RCLike.re ⟪u, Q u⟫_ℂ ≤ ‖P + Q‖ := by
  calc RCLike.re ⟪u, P u⟫_ℂ + RCLike.re ⟪u, Q u⟫_ℂ
      = RCLike.re ⟪u, (P + Q) u⟫_ℂ := by rw [add_apply, inner_add_right, map_add]
    _ ≤ ‖⟪u, (P + Q) u⟫_ℂ‖ := RCLike.re_le_norm _
    _ ≤ ‖u‖ * ‖(P + Q) u‖ := norm_inner_le_norm u ((P + Q) u)
    _ ≤ 1 * (‖P + Q‖ * 1) := by
        rw [hu]
        exact mul_le_mul_of_nonneg_left (by simpa [hu] using (P + Q).le_opNorm u) zero_le_one
    _ = ‖P + Q‖ := by ring

end SeminormHelpers

section AbstractHilbertHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma sq_norm_rpow_le_re_two_mul_rpow {P : E →L[ℂ] E} (hP : 0 ≤ P) {r : ℝ}
    (hr : 1 ≤ r) {u : E} (hu : ‖u‖ = 1) :
    (‖P u‖ ^ r) ^ 2 ≤ RCLike.re ⟪u, (P ^ (2 * r)) u⟫_ℂ := by
  have hPsa : IsSelfAdjoint P := (nonneg_iff_isPositive.mp hP).isSelfAdjoint
  have hnorm_sq : ‖P u‖ ^ 2 = RCLike.re ⟪u, (P ^ (2 : ℝ)) u⟫_ℂ := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, CFC.rpow_natCast P 2 hP,
      ← inner_self_eq_norm_sq (𝕜 := ℂ), ← adjoint_inner_right, hPsa.adjoint_eq,
      ← comp_apply, ← mul_def, ← sq]
  have hhm := re_inner_rpow_le (P := P ^ (2 : ℝ)) CFC.rpow_nonneg hr hu
  have hlhs : (‖P u‖ ^ 2) ^ r = (‖P u‖ ^ r) ^ 2 := by
    rw [← Real.rpow_two (‖P u‖), ← Real.rpow_mul (norm_nonneg (P u)),
      mul_comm (2 : ℝ) r, Real.rpow_mul (norm_nonneg (P u)), Real.rpow_two]
  rwa [← hnorm_sq, hlhs,
    CFC.rpow_rpow_of_exponent_nonneg P 2 r (by norm_num) (zero_le_one.trans hr) hP] at hhm

end AbstractHilbertHelpers

section GeneralBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Semi-Hilbertian & Energy-Space Bridges -/

private lemma norm_rpow_natCast_semiInduced_add {A X Y : H →L[ℂ] H} (hA : 0 ≤ A)
    (hX : A.IsSemiBounded X) (hY : A.IsSemiBounded Y)
    (hXpos : A.IsSemiPositive X) (hYpos : A.IsSemiPositive Y) (m : ℕ) :
    ‖(A.semiInduced hA X hX) ^ (m : ℝ) + (A.semiInduced hA Y hY) ^ (m : ℝ)‖ =
      A.deformedOpSeminorm (X ^ m + Y ^ m) := by
  have hPX : 0 ≤ A.semiInduced hA X hX := (nonneg_semiInduced_iff hA hX).mpr hXpos
  have hPY : 0 ≤ A.semiInduced hA Y hY := (nonneg_semiInduced_iff hA hY).mpr hYpos
  rw [CFC.rpow_natCast _ m hPX, CFC.rpow_natCast _ m hPY,
    ← semiInduced_pow hA hX m (hX.pow m), ← semiInduced_pow hA hY m (hY.pow m),
    ← semiInduced_add hA (hX.pow m) (hY.pow m) ((hX.pow m).add hA (hY.pow m)),
    norm_semiInduced]

/-- Norm identity relating the `2n`-power sum of the induced Gram operators on `EnergySpace A`
to `A.deformedOpSeminorm ((A.semiAdjoint T ∘L T) ^ (2 * n) + (A.semiAdjoint S ∘L S) ^ (2 * n))`. -/
theorem norm_two_mul_natCast_semiInduced_gram_add {A T S : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) (n : ℕ) :
    ‖(A.semiInduced hA (A.semiAdjoint T ∘L T)
          (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA)) ^ (2 * (n : ℝ)) +
        (A.semiInduced hA (A.semiAdjoint S ∘L S)
          (((hasSemiAdjoint_semiAdjoint hA hS).comp hS).isSemiBounded hA)) ^ (2 * (n : ℝ))‖ =
      A.deformedOpSeminorm ((A.semiAdjoint T ∘L T) ^ (2 * n) +
        (A.semiAdjoint S ∘L S) ^ (2 * n)) := by
  rw [show (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring]
  exact norm_rpow_natCast_semiInduced_add hA
    (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA)
    (((hasSemiAdjoint_semiAdjoint hA hS).comp hS).isSemiBounded hA)
    (isSemiPositive_semiAdjoint_comp_self hA hT)
    (isSemiPositive_semiAdjoint_comp_self hA hS) (2 * n)

private lemma norm_deformedInner_mul_semiAdjoint_self {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (x : H) :
    ‖A.deformedInner (T x) x * A.deformedInner x (A.semiAdjoint T x)‖ = ‖⟪x, A (T x)⟫_ℂ‖ ^ 2 := by
  have h1 : A.deformedInner (T x) x = conj ⟪x, A (T x)⟫_ℂ := by
    rw [← deformedInner_apply, deformedInner_conj hA x (T x)]
  have h2 : A.deformedInner x (A.semiAdjoint T x) = conj ⟪x, A (T x)⟫_ℂ := by
    rw [deformedInner_apply, deformedInner_semiAdjoint_right hA hT x x, ← deformedInner_apply,
      ← deformedInner_conj hA x (T x), deformedInner_apply]
  rw [h1, h2, norm_mul, RCLike.norm_conj, sq]

private lemma norm_deformedInner_apply_semiAdjoint_apply {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (x : H) :
    ‖A.deformedInner (T x) (A.semiAdjoint T x)‖ = ‖⟪x, A ((T ^ 2) x)⟫_ℂ‖ := by
  rw [deformedInner_apply, deformedInner_semiAdjoint_right hA hT (T x) x, ← comp_apply, ← mul_def,
    ← sq, ← deformedInner_apply, ← deformedInner_conj hA x ((T ^ 2) x), RCLike.norm_conj,
    deformedInner_apply]

private lemma deformedNorm_rpow_mul_semiAdjoint_le {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) {r : ℝ} (hr : 1 ≤ r) {x : H} (hx : A.deformedNorm x = 1) :
    A.deformedNorm (T x) ^ r * A.deformedNorm (A.semiAdjoint T x) ^ r ≤
      (1 / 2) *
        ‖(A.semiInduced hA (A.semiAdjoint T ∘L T)
            (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA)) ^ r +
          (A.semiInduced hA (T ∘L A.semiAdjoint T)
            ((hT.comp (hasSemiAdjoint_semiAdjoint hA hT)).isSemiBounded hA)) ^ r‖ := by
  set Q₁ := A.semiInduced hA (A.semiAdjoint T ∘L T)
    (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA)
  set Q₂ := A.semiInduced hA (T ∘L A.semiAdjoint T)
    ((hT.comp (hasSemiAdjoint_semiAdjoint hA hT)).isSemiBounded hA)
  set u := energyEmbedding A x
  have hu : ‖u‖ = 1 := (norm_energyEmbedding_eq_deformedNorm hA x).trans hx
  have h1 := re_deformedInner_rpow_le_semiInduced hA
    (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA)
    (isSemiPositive_semiAdjoint_comp_self hA hT) hr hx
  rw [deformedInner_apply, re_deformedInner_semiAdjoint_comp_self hA hT x,
    ← Real.rpow_two (A.deformedNorm (T x)), ← Real.rpow_mul (deformedNorm_nonneg A (T x)),
    mul_comm (2 : ℝ) r, Real.rpow_mul (deformedNorm_nonneg A (T x)), Real.rpow_two] at h1
  have h2 := re_deformedInner_rpow_le_semiInduced hA
    ((hT.comp (hasSemiAdjoint_semiAdjoint hA hT)).isSemiBounded hA)
    (isSemiPositive_self_comp_semiAdjoint hA hT) hr hx
  rw [deformedInner_apply, re_deformedInner_self_comp_semiAdjoint hA hT x,
    ← Real.rpow_two (A.deformedNorm (A.semiAdjoint T x)),
    ← Real.rpow_mul (deformedNorm_nonneg A (A.semiAdjoint T x)),
    mul_comm (2 : ℝ) r, Real.rpow_mul (deformedNorm_nonneg A (A.semiAdjoint T x)),
    Real.rpow_two] at h2
  have hamgm : 2 * (A.deformedNorm (T x) ^ r * A.deformedNorm (A.semiAdjoint T x) ^ r) ≤
      (A.deformedNorm (T x) ^ r) ^ 2 + (A.deformedNorm (A.semiAdjoint T x) ^ r) ^ 2 := by
    nlinarith [sq_nonneg (A.deformedNorm (T x) ^ r - A.deformedNorm (A.semiAdjoint T x) ^ r)]
  have hsum := re_inner_add_le_opNorm (Q₁ ^ r) (Q₂ ^ r) hu
  linarith

private lemma sq_deformedNorm_rpow_le_re_two_mul_rpow {A B : H →L[ℂ] H} (hA : 0 ≤ A)
    (hB : A.IsSemiBounded B) (hpos : A.IsSemiPositive B) {r : ℝ} (hr : 1 ≤ r) {x : H}
    (hx : A.deformedNorm x = 1) :
    (A.deformedNorm (B x) ^ r) ^ 2 ≤
      RCLike.re ⟪energyEmbedding A x,
        ((A.semiInduced hA B hB) ^ (2 * r)) (energyEmbedding A x)⟫_ℂ := by
  have hu : ‖energyEmbedding A x‖ = 1 := (norm_energyEmbedding_eq_deformedNorm hA x).trans hx
  have hP : 0 ≤ A.semiInduced hA B hB := (nonneg_semiInduced_iff hA hB).mpr hpos
  rw [← norm_energyEmbedding_eq_deformedNorm hA (B x), ← semiInduced_energyEmbedding hA B hB x]
  exact sq_norm_rpow_le_re_two_mul_rpow hP hr hu

private lemma deformedNorm_gram_rpow_mul_le {A T S : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) {r : ℝ} (hr : 1 ≤ r) {x : H}
    (hx : A.deformedNorm x = 1) :
    A.deformedNorm ((A.semiAdjoint T ∘L T) x) ^ r *
        A.deformedNorm ((A.semiAdjoint S ∘L S) x) ^ r ≤
      (1 / 2) *
        ‖(A.semiInduced hA (A.semiAdjoint T ∘L T)
            (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA)) ^ (2 * r) +
          (A.semiInduced hA (A.semiAdjoint S ∘L S)
            (((hasSemiAdjoint_semiAdjoint hA hS).comp hS).isSemiBounded hA)) ^ (2 * r)‖ := by
  have h1 := sq_deformedNorm_rpow_le_re_two_mul_rpow hA
    (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA)
    (isSemiPositive_semiAdjoint_comp_self hA hT) hr hx
  have h2 := sq_deformedNorm_rpow_le_re_two_mul_rpow hA
    (((hasSemiAdjoint_semiAdjoint hA hS).comp hS).isSemiBounded hA)
    (isSemiPositive_semiAdjoint_comp_self hA hS) hr hx
  have hu : ‖energyEmbedding A x‖ = 1 := (norm_energyEmbedding_eq_deformedNorm hA x).trans hx
  have hsum := re_inner_add_le_opNorm
    ((A.semiInduced hA (A.semiAdjoint T ∘L T)
        (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA)) ^ (2 * r))
    ((A.semiInduced hA (A.semiAdjoint S ∘L S)
        (((hasSemiAdjoint_semiAdjoint hA hS).comp hS).isSemiBounded hA)) ^ (2 * r)) hu
  have hamgm : 2 * (A.deformedNorm ((A.semiAdjoint T ∘L T) x) ^ r *
        A.deformedNorm ((A.semiAdjoint S ∘L S) x) ^ r) ≤
      (A.deformedNorm ((A.semiAdjoint T ∘L T) x) ^ r) ^ 2 +
        (A.deformedNorm ((A.semiAdjoint S ∘L S) x) ^ r) ^ 2 := by
    nlinarith [sq_nonneg (A.deformedNorm ((A.semiAdjoint T ∘L T) x) ^ r -
      A.deformedNorm ((A.semiAdjoint S ∘L S) x) ^ r)]
  linarith

private lemma norm_deformedInner_gram_apply {A T S : H →L[ℂ] H} (hA : 0 ≤ A)
    (hS : A.HasSemiAdjoint S) (x : H) :
    ‖A.deformedInner ((A.semiAdjoint T ∘L T) x) ((A.semiAdjoint S ∘L S) x)‖ =
      ‖⟪x, A ((A.semiAdjoint S ∘L S ∘L A.semiAdjoint T ∘L T) x)⟫_ℂ‖ := by
  have hZ : A.HasSemiAdjoint (A.semiAdjoint S ∘L S) := (hasSemiAdjoint_semiAdjoint hA hS).comp hS
  have hZeq : A.semiAdjoint (A.semiAdjoint S ∘L S) = A.semiAdjoint S ∘L S :=
    semiAdjoint_semiAdjoint_comp_self hA hS
  rw [deformedInner_apply, ← hZeq,
    deformedInner_semiAdjoint_right hA hZ ((A.semiAdjoint T ∘L T) x) x,
    ← deformedInner_apply, ← deformedInner_conj hA x _, RCLike.norm_conj, deformedInner_apply]
  rfl

private lemma norm_deformedInner_semiAdjoint_comp_rpow_le {A T S : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) {r : ℝ} (hr : 0 ≤ r) (x : H) :
    ‖⟪x, A ((A.semiAdjoint S ∘L T) x)⟫_ℂ‖ ^ (4 * r) ≤
      ‖A.deformedInner ((A.semiAdjoint T ∘L T) x) x *
        A.deformedInner x ((A.semiAdjoint S ∘L S) x)‖ ^ (2 * r) := by
  have hcs : ‖⟪x, A ((A.semiAdjoint S ∘L T) x)⟫_ℂ‖ ≤
      A.deformedNorm (T x) * A.deformedNorm (S x) := by
    rw [comp_apply, deformedInner_semiAdjoint_right hA hS x (T x), mul_comm]
    exact norm_deformedInner_le hA (S x) (T x)
  have hT2 : A.deformedNorm (T x) ^ 2 ≤ ‖A.deformedInner ((A.semiAdjoint T ∘L T) x) x‖ := by
    rw [← deformedInner_conj hA x ((A.semiAdjoint T ∘L T) x), RCLike.norm_conj, deformedInner_apply,
      ← re_deformedInner_semiAdjoint_comp_self hA hT x]
    exact RCLike.re_le_norm _
  have hS2 : A.deformedNorm (S x) ^ 2 ≤ ‖A.deformedInner x ((A.semiAdjoint S ∘L S) x)‖ := by
    rw [deformedInner_apply, ← re_deformedInner_semiAdjoint_comp_self hA hS x]
    exact RCLike.re_le_norm _
  have hsq : ‖⟪x, A ((A.semiAdjoint S ∘L T) x)⟫_ℂ‖ ^ 2 ≤
      ‖A.deformedInner ((A.semiAdjoint T ∘L T) x) x *
        A.deformedInner x ((A.semiAdjoint S ∘L S) x)‖ := by
    calc ‖⟪x, A ((A.semiAdjoint S ∘L T) x)⟫_ℂ‖ ^ 2
        ≤ (A.deformedNorm (T x) * A.deformedNorm (S x)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hcs 2
      _ = A.deformedNorm (T x) ^ 2 * A.deformedNorm (S x) ^ 2 := mul_pow _ _ 2
      _ ≤ ‖A.deformedInner ((A.semiAdjoint T ∘L T) x) x‖ *
            ‖A.deformedInner x ((A.semiAdjoint S ∘L S) x)‖ :=
          mul_le_mul hT2 hS2 (sq_nonneg _) (norm_nonneg _)
      _ = ‖A.deformedInner ((A.semiAdjoint T ∘L T) x) x *
            A.deformedInner x ((A.semiAdjoint S ∘L S) x)‖ := (norm_mul _ _).symm
  calc ‖⟪x, A ((A.semiAdjoint S ∘L T) x)⟫_ℂ‖ ^ (4 * r)
      = (‖⟪x, A ((A.semiAdjoint S ∘L T) x)⟫_ℂ‖ ^ 2) ^ (2 * r) := by
        rw [← Real.rpow_two (‖⟪x, A ((A.semiAdjoint S ∘L T) x)⟫_ℂ‖),
          ← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * (2 * r) = 4 * r by ring]
    _ ≤ ‖A.deformedInner ((A.semiAdjoint T ∘L T) x) x *
          A.deformedInner x ((A.semiAdjoint S ∘L S) x)‖ ^ (2 * r) :=
        Real.rpow_le_rpow (sq_nonneg _) hsq (by positivity)

/-! ### Main Upper Bounds on `A`-Numerical Radius -/

/-- Two-parameter `(α, β)` fourth-power upper bound on `A.semiNumericalRadius T` for a positive
operator `0 ≤ A`, an `A`-adjointable operator `T`, `α ∈ [0, 1]`, and `0 ≤ β`. -/
theorem semiNumericalRadius_pow_four_le_add_mul {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) {α β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : 0 ≤ β) :
    A.semiNumericalRadius T ^ 4 ≤
      ((2 * β + 1) * (1 + α ^ 2) + 2 * α) / (16 * (1 + β)) *
        A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) ^ 2 +
      (1 - α) * (2 + (1 + α) * (1 + 2 * β)) / (8 * (1 + β)) *
        A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) *
        A.semiNumericalRadius (T ^ 2) := by
  set B := A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T
  set X := A.deformedOpSeminorm B
  set Y := A.semiNumericalRadius (T ^ 2)
  have hB : A.IsSemiBounded B :=
    (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).add
      (hT.comp (hasSemiAdjoint_semiAdjoint hA hT))).isSemiBounded hA
  have hX : 0 ≤ X := deformedOpSeminorm_nonneg A B
  have hY : 0 ≤ Y := semiNumericalRadius_nonneg A (T ^ 2)
  have hα0 : 0 ≤ α := hα.1
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have h1pα : 0 ≤ 1 + α := by linarith
  have hβ1 : 0 < 1 + β := by linarith
  have hc1 : 0 ≤ ((2 * β + 1) * (1 + α ^ 2) + 2 * α) / (1 + β) := by positivity
  have hc2 : 0 ≤ (1 - α) * (2 + (1 + α) * (1 + 2 * β)) / (1 + β) := by positivity
  refine semiNumericalRadius_pow_le_of_unit hA (hT.isSemiBounded hA) (by norm_num)
    (by positivity) fun x hx ↦ ?_
  have hmul_le : A.deformedNorm (T x) * A.deformedNorm (A.semiAdjoint T x) ≤ (1 / 2) * X := by
    have h1 := deformedNorm_rpow_mul_semiAdjoint_le hA hT le_rfl hx
    have hnorm := norm_rpow_natCast_semiInduced_add hA
      (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA)
      ((hT.comp (hasSemiAdjoint_semiAdjoint hA hT)).isSemiBounded hA)
      (isSemiPositive_semiAdjoint_comp_self hA hT)
      (isSemiPositive_self_comp_semiAdjoint hA hT) 1
    simp only [Nat.cast_one, pow_one, Real.rpow_one] at hnorm h1
    exact h1.trans_eq (by rw [hnorm])
  have hsq_le : A.deformedNorm (T x) ^ 2 * A.deformedNorm (A.semiAdjoint T x) ^ 2 ≤
      (1 / 4) * X ^ 2 := by
    calc A.deformedNorm (T x) ^ 2 * A.deformedNorm (A.semiAdjoint T x) ^ 2
        = (A.deformedNorm (T x) * A.deformedNorm (A.semiAdjoint T x)) ^ 2 := (mul_pow _ _ 2).symm
      _ ≤ ((1 / 2) * X) ^ 2 := pow_le_pow_left₀
          (mul_nonneg (deformedNorm_nonneg A _) (deformedNorm_nonneg A _)) hmul_le 2
      _ = (1 / 4) * X ^ 2 := by ring
  have hT2_le : ‖A.deformedInner (T x) (A.semiAdjoint T x)‖ ≤ Y := by
    rw [norm_deformedInner_apply_semiAdjoint_apply hA hT x]
    exact norm_deformedInner_self_le_semiNumericalRadius hA ((hT.pow 2).isSemiBounded hA) hx
  have hprod_le : A.deformedNorm (T x) * A.deformedNorm (A.semiAdjoint T x) *
      ‖A.deformedInner (T x) (A.semiAdjoint T x)‖ ≤ (1 / 2) * X * Y := by
    calc A.deformedNorm (T x) * A.deformedNorm (A.semiAdjoint T x) *
          ‖A.deformedInner (T x) (A.semiAdjoint T x)‖
        ≤ ((1 / 2) * X) * Y := mul_le_mul hmul_le hT2_le (norm_nonneg _) (by positivity)
      _ = (1 / 2) * X * Y := by ring
  have hlem := sq_norm_deformedInner_mul_le hA (T x) (A.semiAdjoint T x) hx hα hβ
  rw [norm_deformedInner_mul_semiAdjoint_self hA hT x, ← pow_mul] at hlem
  refine hlem.trans ?_
  have hstep1 := mul_le_mul_of_nonneg_left hsq_le hc1
  have hstep2 := mul_le_mul_of_nonneg_left hprod_le hc2
  have hrw1 : (1 / 4) * (((2 * β + 1) * (1 + α ^ 2) + 2 * α) / (1 + β) * ((1 / 4) * X ^ 2) +
      (1 - α) * (2 + (1 + α) * (1 + 2 * β)) / (1 + β) * ((1 / 2) * X * Y)) =
      ((2 * β + 1) * (1 + α ^ 2) + 2 * α) / (16 * (1 + β)) * X ^ 2 +
      (1 - α) * (2 + (1 + α) * (1 + 2 * β)) / (8 * (1 + β)) * X * Y := by
    field_simp [hβ1.ne']; ring
  rw [← hrw1]
  linarith [show ((2 * β + 1) * (1 + α ^ 2) + 2 * α) / (1 + β) * A.deformedNorm (T x) ^ 2 *
      A.deformedNorm (A.semiAdjoint T x) ^ 2 =
      ((2 * β + 1) * (1 + α ^ 2) + 2 * α) / (1 + β) *
        (A.deformedNorm (T x) ^ 2 * A.deformedNorm (A.semiAdjoint T x) ^ 2) by ring,
    show (1 - α) * (2 + (1 + α) * (1 + 2 * β)) / (1 + β) * A.deformedNorm (T x) *
      A.deformedNorm (A.semiAdjoint T x) * ‖A.deformedInner (T x) (A.semiAdjoint T x)‖ =
      (1 - α) * (2 + (1 + α) * (1 + 2 * β)) / (1 + β) *
        (A.deformedNorm (T x) * A.deformedNorm (A.semiAdjoint T x) *
          ‖A.deformedInner (T x) (A.semiAdjoint T x)‖) by ring]

/-- Real-exponent (`1 ≤ r`) two-parameter `(α, β)` upper bound on
`A.semiNumericalRadius T ^ (4 * r)` via the positive induced Gram operators on `EnergySpace A`. -/
theorem semiNumericalRadius_four_mul_rpow_le {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) {α r β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hr : 1 ≤ r)
    (hβ : 0 ≤ β) :
    A.semiNumericalRadius T ^ (4 * r) ≤
      (1 + α + 2 * β) / (8 * (1 + β)) *
        ‖(A.semiInduced hA (A.semiAdjoint T ∘L T)
            (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA)) ^ r +
          (A.semiInduced hA (T ∘L A.semiAdjoint T)
            ((hT.comp (hasSemiAdjoint_semiAdjoint hA hT)).isSemiBounded hA)) ^ r‖ ^ 2 +
      (1 - α) / (2 * (1 + β)) * A.semiNumericalRadius (T ^ 2) ^ (2 * r) := by
  set N := ‖(A.semiInduced hA (A.semiAdjoint T ∘L T)
      (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA)) ^ r +
    (A.semiInduced hA (T ∘L A.semiAdjoint T)
      ((hT.comp (hasSemiAdjoint_semiAdjoint hA hT)).isSemiBounded hA)) ^ r‖
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hβ1 : 0 < 1 + β := by linarith
  have hc1 : 0 ≤ (1 + α + 2 * β) / (2 * (1 + β)) := by have := hα.1; positivity
  have hc2 : 0 ≤ (1 - α) / (2 * (1 + β)) := by positivity
  have hY : 0 ≤ A.semiNumericalRadius (T ^ 2) := semiNumericalRadius_nonneg A (T ^ 2)
  refine semiNumericalRadius_rpow_le_of_unit hA (hT.isSemiBounded hA) (by positivity)
    (by have := hα.1; positivity) fun x hx ↦ ?_
  have hlem := norm_deformedInner_mul_two_mul_rpow_le_pure hA (T x) (A.semiAdjoint T x) hx hα hr hβ
  rw [norm_deformedInner_mul_semiAdjoint_self hA hT x,
    ← Real.rpow_two (‖⟪x, A (T x)⟫_ℂ‖), ← Real.rpow_mul (norm_nonneg _),
    show (2 : ℝ) * (2 * r) = 4 * r by ring] at hlem
  have hmul_le := deformedNorm_rpow_mul_semiAdjoint_le hA hT hr hx
  have hsq_le := two_mul_rpow_mul_le_quarter_sq (deformedNorm_nonneg A _)
    (deformedNorm_nonneg A _) hmul_le
  have hT2_le : ‖A.deformedInner (T x) (A.semiAdjoint T x)‖ ^ (2 * r) ≤
      A.semiNumericalRadius (T ^ 2) ^ (2 * r) := by
    rw [norm_deformedInner_apply_semiAdjoint_apply hA hT x]
    exact Real.rpow_le_rpow (norm_nonneg _)
      (norm_deformedInner_self_le_semiNumericalRadius hA ((hT.pow 2).isSemiBounded hA) hx)
      (by positivity)
  have hstep1 := mul_le_mul_of_nonneg_left hsq_le hc1
  have hstep2 := mul_le_mul_of_nonneg_left hT2_le hc2
  refine hlem.trans ?_
  have hrw : (1 + α + 2 * β) / (2 * (1 + β)) * ((1 / 4) * N ^ 2) =
      (1 + α + 2 * β) / (8 * (1 + β)) * N ^ 2 := by field_simp [hβ1.ne']; ring
  linarith [show (1 + α + 2 * β) / (2 * (1 + β)) * A.deformedNorm (T x) ^ (2 * r) *
      A.deformedNorm (A.semiAdjoint T x) ^ (2 * r) =
      (1 + α + 2 * β) / (2 * (1 + β)) *
        (A.deformedNorm (T x) ^ (2 * r) * A.deformedNorm (A.semiAdjoint T x) ^ (2 * r)) by ring]

/-- Integer-exponent (`1 ≤ n`) two-parameter `(α, β)` upper bound on
`A.semiNumericalRadius T ^ (4 * n)` directly in terms of `A.deformedOpSeminorm`. -/
theorem semiNumericalRadius_four_mul_pow_le {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n)
    {β : ℝ} (hβ : 0 ≤ β) :
    A.semiNumericalRadius T ^ (4 * n) ≤
      (1 + α + 2 * β) / (8 * (1 + β)) *
        A.deformedOpSeminorm ((A.semiAdjoint T ∘L T) ^ n + (T ∘L A.semiAdjoint T) ^ n) ^ 2 +
      (1 - α) / (2 * (1 + β)) * A.semiNumericalRadius (T ^ 2) ^ (2 * n) := by
  have hr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h := semiNumericalRadius_four_mul_rpow_le hA hT hα hr hβ
  rw [norm_rpow_natCast_semiInduced_add hA
      (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA)
      ((hT.comp (hasSemiAdjoint_semiAdjoint hA hT)).isSemiBounded hA)
      (isSemiPositive_semiAdjoint_comp_self hA hT)
      (isSemiPositive_self_comp_semiAdjoint hA hT) n,
    show (4 : ℝ) * (n : ℝ) = ((4 * n : ℕ) : ℝ) by push_cast; ring,
    show (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, Real.rpow_natCast] at h
  exact h

/-- Real-exponent (`1 ≤ r`) two-parameter `(α, β)` mixed upper bound on
`A.semiNumericalRadius (A.semiAdjoint S ∘L T) ^ (4 * r)` via `EnergySpace A`. -/
theorem semiNumericalRadius_semiAdjoint_comp_four_mul_rpow_le {A T S : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) {α r β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hr : 1 ≤ r) (hβ : 0 ≤ β) :
    A.semiNumericalRadius (A.semiAdjoint S ∘L T) ^ (4 * r) ≤
      ((2 * β + 1) * (1 + α ^ 2) + 2 * α) / (16 * (1 + β)) *
        ‖(A.semiInduced hA (A.semiAdjoint T ∘L T)
            (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA)) ^ (2 * r) +
          (A.semiInduced hA (A.semiAdjoint S ∘L S)
            (((hasSemiAdjoint_semiAdjoint hA hS).comp hS).isSemiBounded hA)) ^ (2 * r)‖ ^ 2 +
      (1 - α) * (2 + (1 + α) * (1 + 2 * β)) / (8 * (1 + β)) *
        ‖(A.semiInduced hA (A.semiAdjoint T ∘L T)
            (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA)) ^ (2 * r) +
          (A.semiInduced hA (A.semiAdjoint S ∘L S)
            (((hasSemiAdjoint_semiAdjoint hA hS).comp hS).isSemiBounded hA)) ^ (2 * r)‖ *
        A.semiNumericalRadius (A.semiAdjoint S ∘L S ∘L A.semiAdjoint T ∘L T) ^ r := by
  set M := A.semiAdjoint T ∘L T
  set Z := A.semiAdjoint S ∘L S
  set N := ‖(A.semiInduced hA M
      (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA)) ^ (2 * r) +
    (A.semiInduced hA Z
      (((hasSemiAdjoint_semiAdjoint hA hS).comp hS).isSemiBounded hA)) ^ (2 * r)‖
  set W := A.semiNumericalRadius (A.semiAdjoint S ∘L S ∘L A.semiAdjoint T ∘L T)
  have hZM : A.IsSemiBounded (A.semiAdjoint S ∘L S ∘L A.semiAdjoint T ∘L T) :=
    (((hasSemiAdjoint_semiAdjoint hA hS).comp hS).comp
      ((hasSemiAdjoint_semiAdjoint hA hT).comp hT)).isSemiBounded hA
  have hα0 : 0 ≤ α := hα.1
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have h1pα : 0 ≤ 1 + α := by linarith
  have hβ1 : 0 < 1 + β := by linarith
  have hc1 : 0 ≤ ((2 * β + 1) * (1 + α ^ 2) + 2 * α) / (1 + β) := by positivity
  have hc2 : 0 ≤ (1 - α) * (2 + (1 + α) * (1 + 2 * β)) / (1 + β) := by positivity
  have hWr : 0 ≤ W ^ r := Real.rpow_nonneg (semiNumericalRadius_nonneg A _) r
  refine semiNumericalRadius_rpow_le_of_unit hA
    (((hasSemiAdjoint_semiAdjoint hA hS).comp hT).isSemiBounded hA) (by positivity)
    (by positivity) fun x hx ↦ ?_
  have hcs := norm_deformedInner_semiAdjoint_comp_rpow_le hA hT hS (zero_le_one.trans hr) x
  have hlem := norm_deformedInner_mul_two_mul_rpow_le hA (M x) (Z x) hx hα hr hβ
  have hmul_le := deformedNorm_gram_rpow_mul_le hA hT hS hr hx
  have hsq_le := two_mul_rpow_mul_le_quarter_sq (deformedNorm_nonneg A _)
    (deformedNorm_nonneg A _) hmul_le
  have hinner_le : ‖A.deformedInner (M x) (Z x)‖ ^ r ≤ W ^ r := by
    rw [norm_deformedInner_gram_apply hA hS x]
    exact Real.rpow_le_rpow (norm_nonneg _)
      (norm_deformedInner_self_le_semiNumericalRadius hA hZM hx) (zero_le_one.trans hr)
  have hprod_le : A.deformedNorm (M x) ^ r * A.deformedNorm (Z x) ^ r *
      ‖A.deformedInner (M x) (Z x)‖ ^ r ≤ (1 / 2) * N * W ^ r := by
    calc A.deformedNorm (M x) ^ r * A.deformedNorm (Z x) ^ r *
          ‖A.deformedInner (M x) (Z x)‖ ^ r
        ≤ ((1 / 2) * N) * W ^ r :=
          mul_le_mul hmul_le hinner_le (Real.rpow_nonneg (norm_nonneg _) r) (by positivity)
      _ = (1 / 2) * N * W ^ r := by ring
  have hstep1 := mul_le_mul_of_nonneg_left hsq_le hc1
  have hstep2 := mul_le_mul_of_nonneg_left hprod_le hc2
  refine (hcs.trans hlem).trans ?_
  have hrw1 : (1 / 4) * (((2 * β + 1) * (1 + α ^ 2) + 2 * α) / (1 + β) * ((1 / 4) * N ^ 2) +
      (1 - α) * (2 + (1 + α) * (1 + 2 * β)) / (1 + β) * ((1 / 2) * N * W ^ r)) =
      ((2 * β + 1) * (1 + α ^ 2) + 2 * α) / (16 * (1 + β)) * N ^ 2 +
      (1 - α) * (2 + (1 + α) * (1 + 2 * β)) / (8 * (1 + β)) * N * W ^ r := by
    field_simp [hβ1.ne']; ring
  rw [← hrw1]
  linarith [show ((2 * β + 1) * (1 + α ^ 2) + 2 * α) / (1 + β) * A.deformedNorm (M x) ^ (2 * r) *
      A.deformedNorm (Z x) ^ (2 * r) =
      ((2 * β + 1) * (1 + α ^ 2) + 2 * α) / (1 + β) *
        (A.deformedNorm (M x) ^ (2 * r) * A.deformedNorm (Z x) ^ (2 * r)) by ring,
    show (1 - α) * (2 + (1 + α) * (1 + 2 * β)) / (1 + β) * A.deformedNorm (M x) ^ r *
      A.deformedNorm (Z x) ^ r * ‖A.deformedInner (M x) (Z x)‖ ^ r =
      (1 - α) * (2 + (1 + α) * (1 + 2 * β)) / (1 + β) *
        (A.deformedNorm (M x) ^ r * A.deformedNorm (Z x) ^ r *
          ‖A.deformedInner (M x) (Z x)‖ ^ r) by ring]

/-- Integer-exponent (`1 ≤ n`) two-parameter `(α, β)` mixed upper bound on
`A.semiNumericalRadius (A.semiAdjoint S ∘L T) ^ (4 * n)` directly via `A.deformedOpSeminorm`. -/
theorem semiNumericalRadius_semiAdjoint_comp_four_mul_pow_le {A T S : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : 0 ≤ β) :
    A.semiNumericalRadius (A.semiAdjoint S ∘L T) ^ (4 * n) ≤
      ((2 * β + 1) * (1 + α ^ 2) + 2 * α) / (16 * (1 + β)) *
        A.deformedOpSeminorm ((A.semiAdjoint T ∘L T) ^ (2 * n) +
          (A.semiAdjoint S ∘L S) ^ (2 * n)) ^ 2 +
      (1 - α) * (2 + (1 + α) * (1 + 2 * β)) / (8 * (1 + β)) *
        A.deformedOpSeminorm ((A.semiAdjoint T ∘L T) ^ (2 * n) +
          (A.semiAdjoint S ∘L S) ^ (2 * n)) *
        A.semiNumericalRadius (A.semiAdjoint S ∘L S ∘L A.semiAdjoint T ∘L T) ^ n := by
  have hr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h := semiNumericalRadius_semiAdjoint_comp_four_mul_rpow_le hA hT hS hα hr hβ
  rw [norm_two_mul_natCast_semiInduced_gram_add hA hT hS n,
    show (4 : ℝ) * (n : ℝ) = ((4 * n : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, Real.rpow_natCast] at h
  exact h

/-- Real-exponent (`1 ≤ r`) upper bound on the `A`-numerical radius power of the product of
`A`-Gram operators `A.semiAdjoint S ∘L S ∘L A.semiAdjoint T ∘L T` via `EnergySpace A`. -/
theorem semiNumericalRadius_gram_comp_rpow_le {A T S : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) {r : ℝ} (hr : 1 ≤ r) :
    A.semiNumericalRadius (A.semiAdjoint S ∘L S ∘L A.semiAdjoint T ∘L T) ^ r ≤
      (1 / 2) *
        ‖(A.semiInduced hA (A.semiAdjoint T ∘L T)
            (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA)) ^ (2 * r) +
          (A.semiInduced hA (A.semiAdjoint S ∘L S)
            (((hasSemiAdjoint_semiAdjoint hA hS).comp hS).isSemiBounded hA)) ^ (2 * r)‖ := by
  have hZM : A.IsSemiBounded (A.semiAdjoint S ∘L S ∘L A.semiAdjoint T ∘L T) :=
    (((hasSemiAdjoint_semiAdjoint hA hS).comp hS).comp
      ((hasSemiAdjoint_semiAdjoint hA hT).comp hT)).isSemiBounded hA
  refine semiNumericalRadius_rpow_le_of_unit hA hZM (zero_lt_one.trans_le hr)
    (by positivity) fun x hx ↦ ?_
  rw [← norm_deformedInner_gram_apply hA hS x, deformedInner_apply]
  calc ‖⟪(A.semiAdjoint T ∘L T) x, A ((A.semiAdjoint S ∘L S) x)⟫_ℂ‖ ^ r
      ≤ (A.deformedNorm ((A.semiAdjoint T ∘L T) x) *
          A.deformedNorm ((A.semiAdjoint S ∘L S) x)) ^ r :=
        Real.rpow_le_rpow (norm_nonneg _) (norm_deformedInner_le hA _ _) (zero_le_one.trans hr)
    _ = A.deformedNorm ((A.semiAdjoint T ∘L T) x) ^ r *
          A.deformedNorm ((A.semiAdjoint S ∘L S) x) ^ r :=
        Real.mul_rpow (deformedNorm_nonneg A _) (deformedNorm_nonneg A _)
    _ ≤ (1 / 2) *
          ‖(A.semiInduced hA (A.semiAdjoint T ∘L T)
              (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA)) ^ (2 * r) +
            (A.semiInduced hA (A.semiAdjoint S ∘L S)
              (((hasSemiAdjoint_semiAdjoint hA hS).comp hS).isSemiBounded hA)) ^ (2 * r)‖ :=
        deformedNorm_gram_rpow_mul_le hA hT hS hr hx

/-- Integer-exponent (`1 ≤ n`) upper bound on the `A`-numerical radius power of
`A.semiAdjoint S ∘L S ∘L A.semiAdjoint T ∘L T` directly via `A.deformedOpSeminorm`. -/
theorem semiNumericalRadius_gram_comp_pow_le {A T S : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) {n : ℕ} (hn : 1 ≤ n) :
    A.semiNumericalRadius (A.semiAdjoint S ∘L S ∘L A.semiAdjoint T ∘L T) ^ n ≤
      (1 / 2) * A.deformedOpSeminorm ((A.semiAdjoint T ∘L T) ^ (2 * n) +
        (A.semiAdjoint S ∘L S) ^ (2 * n)) := by
  have hr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h := semiNumericalRadius_gram_comp_rpow_le hA hT hS hr
  rw [norm_two_mul_natCast_semiInduced_gram_add hA hT hS n, Real.rpow_natCast] at h
  exact h

/-- Real-exponent (`1 ≤ r`) pure `4r`-power upper bound on
`A.semiNumericalRadius (A.semiAdjoint S ∘L T)` via `EnergySpace A`. -/
theorem semiNumericalRadius_semiAdjoint_comp_four_mul_rpow_le_pure {A T S : H →L[ℂ] H}
    (hA : 0 ≤ A) (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) {α r β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hr : 1 ≤ r) (hβ : 0 ≤ β) :
    A.semiNumericalRadius (A.semiAdjoint S ∘L T) ^ (4 * r) ≤
      (1 + α + 2 * β) / (8 * (1 + β)) *
        ‖(A.semiInduced hA (A.semiAdjoint T ∘L T)
            (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA)) ^ (2 * r) +
          (A.semiInduced hA (A.semiAdjoint S ∘L S)
            (((hasSemiAdjoint_semiAdjoint hA hS).comp hS).isSemiBounded hA)) ^ (2 * r)‖ ^ 2 +
      (1 - α) / (2 * (1 + β)) *
        A.semiNumericalRadius (A.semiAdjoint S ∘L S ∘L A.semiAdjoint T ∘L T) ^ (2 * r) := by
  set M := A.semiAdjoint T ∘L T
  set Z := A.semiAdjoint S ∘L S
  set N := ‖(A.semiInduced hA M
      (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA)) ^ (2 * r) +
    (A.semiInduced hA Z
      (((hasSemiAdjoint_semiAdjoint hA hS).comp hS).isSemiBounded hA)) ^ (2 * r)‖
  set W := A.semiNumericalRadius (A.semiAdjoint S ∘L S ∘L A.semiAdjoint T ∘L T)
  have hZM : A.IsSemiBounded (A.semiAdjoint S ∘L S ∘L A.semiAdjoint T ∘L T) :=
    (((hasSemiAdjoint_semiAdjoint hA hS).comp hS).comp
      ((hasSemiAdjoint_semiAdjoint hA hT).comp hT)).isSemiBounded hA
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hβ1 : 0 < 1 + β := by linarith
  have hc1 : 0 ≤ (1 + α + 2 * β) / (2 * (1 + β)) := by have := hα.1; positivity
  have hc2 : 0 ≤ (1 - α) / (2 * (1 + β)) := by positivity
  have hW : 0 ≤ W := semiNumericalRadius_nonneg A _
  refine semiNumericalRadius_rpow_le_of_unit hA
    (((hasSemiAdjoint_semiAdjoint hA hS).comp hT).isSemiBounded hA) (by positivity)
    (by have := hα.1; positivity) fun x hx ↦ ?_
  have hcs := norm_deformedInner_semiAdjoint_comp_rpow_le hA hT hS (zero_le_one.trans hr) x
  have hlem := norm_deformedInner_mul_two_mul_rpow_le_pure hA (M x) (Z x) hx hα hr hβ
  have hmul_le := deformedNorm_gram_rpow_mul_le hA hT hS hr hx
  have hsq_le := two_mul_rpow_mul_le_quarter_sq (deformedNorm_nonneg A _)
    (deformedNorm_nonneg A _) hmul_le
  have hinner_le : ‖A.deformedInner (M x) (Z x)‖ ^ (2 * r) ≤ W ^ (2 * r) := by
    rw [norm_deformedInner_gram_apply hA hS x]
    exact Real.rpow_le_rpow (norm_nonneg _)
      (norm_deformedInner_self_le_semiNumericalRadius hA hZM hx) (by positivity)
  have hstep1 := mul_le_mul_of_nonneg_left hsq_le hc1
  have hstep2 := mul_le_mul_of_nonneg_left hinner_le hc2
  refine (hcs.trans hlem).trans ?_
  have hrw : (1 + α + 2 * β) / (2 * (1 + β)) * ((1 / 4) * N ^ 2) =
      (1 + α + 2 * β) / (8 * (1 + β)) * N ^ 2 := by field_simp [hβ1.ne']; ring
  linarith [show (1 + α + 2 * β) / (2 * (1 + β)) * A.deformedNorm (M x) ^ (2 * r) *
      A.deformedNorm (Z x) ^ (2 * r) =
      (1 + α + 2 * β) / (2 * (1 + β)) *
        (A.deformedNorm (M x) ^ (2 * r) * A.deformedNorm (Z x) ^ (2 * r)) by ring]

/-- Integer-exponent (`1 ≤ n`) pure `4n`-power upper bound on
`A.semiNumericalRadius (A.semiAdjoint S ∘L T)` directly via `A.deformedOpSeminorm`. -/
theorem semiNumericalRadius_semiAdjoint_comp_four_mul_pow_le_pure {A T S : H →L[ℂ] H}
    (hA : 0 ≤ A) (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : 0 ≤ β) :
    A.semiNumericalRadius (A.semiAdjoint S ∘L T) ^ (4 * n) ≤
      (1 + α + 2 * β) / (8 * (1 + β)) *
        A.deformedOpSeminorm ((A.semiAdjoint T ∘L T) ^ (2 * n) +
          (A.semiAdjoint S ∘L S) ^ (2 * n)) ^ 2 +
      (1 - α) / (2 * (1 + β)) *
        A.semiNumericalRadius (A.semiAdjoint S ∘L S ∘L A.semiAdjoint T ∘L T) ^ (2 * n) := by
  have hr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h := semiNumericalRadius_semiAdjoint_comp_four_mul_rpow_le_pure hA hT hS hα hr hβ
  rw [norm_two_mul_natCast_semiInduced_gram_add hA hT hS n,
    show (4 : ℝ) * (n : ℝ) = ((4 * n : ℕ) : ℝ) by push_cast; ring,
    show (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, Real.rpow_natCast] at h
  exact h

end GeneralBounds

end Papers.arxiv_2507_05398
