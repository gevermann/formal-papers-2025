module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Noncommutative
   Equiangular Lines: van Lint-Seidel Relative and Gerzon Universal Bounds", arXiv:2507.18635,
   https://arxiv.org/abs/2507.18635. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18635.Defs
public import Mathlib.Algebra.Algebra.StrictPositivity

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order

/-!
# Modular Relative Bounds for Noncommutative and Commutative Equiangular Lines

Formalization (under standard Lean axioms) of the modular van Lint–Seidel relative bounds in
Section 2 of K. Mahesh Krishna's paper, including:

- the norm-equiangularity bridge for modular `a`-equiangular lines (`2 ≤ n` or `‖a‖ ≤ 1`);
- the commutative modular `a`-equiangular van Lint–Seidel bound, plus a counterexample showing
  that invertibility of `1 - d • a` alone without `0 ≤ 1 - d • a` is insufficient for the
  fractional inequality, and its sharp repair via `IsStrictlyPositive (1 - d • a)`;
- the commutative modular `γ`-norm-equiangular van Lint–Seidel bound;
- the noncommutative van Lint–Seidel relative bound for special modular `γ`-norm-equiangular
  lines;
- the commutative modular `(a, b)`-equiangular van Lint–Seidel bound, with disproofs of the
  literal `d • (b - a)` right-hand side and unguarded invertibility, and the sharp repair using
  `d • (b ^ 2 - a)` and `IsStrictlyPositive (b ^ 2 - d • a)`;
- genuinely noncommutative witnesses for special modular `γ`-norm-equiangular lines and modular
  `(a, b)`-equiangular lines.

## Main declarations

- `Papers.arxiv_2507_18635.IsModularEquiangular.isModularNormEquiangular`: bridge from modular
  `a`-equiangular lines (`2 ≤ n`) to modular `√‖a‖`-norm-equiangular lines.
- `Papers.arxiv_2507_18635.modularVanLintSeidel_bound`: commutative modular `a`-equiangular
  bound `n • (1 - d • a) ≤ d • (1 - a)`.
- `Papers.arxiv_2507_18635.not_modularVanLintSeidel_div_of_isUnit`: counterexample showing
  `IsUnit (1 - d • a)` without `0 ≤ 1 - d • a` does not imply `n ≤ d(1 - a)/(1 - da)`.
- `Papers.arxiv_2507_18635.modularVanLintSeidel_bound_inv`: repaired fractional and norm bounds
  under `IsStrictlyPositive (1 - d • a)`.
- `Papers.arxiv_2507_18635.comm_modularNorm_vanLintSeidel_bound` and
  `Papers.arxiv_2507_18635.comm_modularNorm_vanLintSeidel_bound_div`: commutative
  `γ`-norm-equiangular relative bounds.
- `Papers.arxiv_2507_18635.noncomm_vanLintSeidel_bound` and
  `Papers.arxiv_2507_18635.noncomm_vanLintSeidel_bound_div`: noncommutative van Lint–Seidel
  relative bounds for special modular `γ`-norm-equiangular lines.
- `Papers.arxiv_2507_18635.not_modularAB_vanLintSeidel_literal`,
  `Papers.arxiv_2507_18635.modularAB_vanLintSeidel_bound`, and
  `Papers.arxiv_2507_18635.modularAB_vanLintSeidel_bound_inv`: disproof of the literal
  `d(b - a)` formula and sharp `(a, b)` repairs with `d(b ^ 2 - a)`.
- `Papers.arxiv_2507_18635.exists_specialModularNorm_noncomm` and
  `Papers.arxiv_2507_18635.exists_modularAB_noncomm`: noncommutative non-vacuity witnesses.

## Source correspondence

From `MODEQU.tex` (`arXiv:2507.18635`):

- `MODEQU.tex:174`: `IsModularEquiangular.isModularNormEquiangular`.
- `MODEQU.tex:175-185`: `modularVanLintSeidel_bound`,
  `not_modularVanLintSeidel_div_of_isUnit`, `modularVanLintSeidel_bound_inv`,
  `modularVanLintSeidel_bound_norm_inv`.
- `MODEQU.tex:206-219`: `comm_modularNorm_vanLintSeidel_bound`,
  `comm_modularNorm_vanLintSeidel_bound_div`.
- `MODEQU.tex:241-255`: `noncomm_vanLintSeidel_bound`, `noncomm_vanLintSeidel_bound_div`.
- `MODEQU.tex:309-319`: `not_modularAB_vanLintSeidel_literal`,
  `not_modularAB_vanLintSeidel_div_of_isUnit`, `modularAB_vanLintSeidel_bound`,
  `modularAB_vanLintSeidel_bound_inv`, `modularAB_vanLintSeidel_bound_norm_inv`.

## Formalization Notes

1. In `MODEQU.tex:181-184`, the fractional bound assumes only invertibility of
   `1 - d • a` and omits `0 ≤ 1 - d • a` (`IsStrictlyPositive (1 - d • a)`), refuted by
   `not_modularVanLintSeidel_div_of_isUnit`.
2. In `MODEQU.tex:309-319`, the `(a, b)` relative bound prints `d(b - a)` instead of
   `d(b ^ 2 - a)` in both parts and again omits positivity of `b ^ 2 - d • a`, refuted by
   `not_modularAB_vanLintSeidel_literal` and `not_modularAB_vanLintSeidel_div_of_isUnit`.
-/

public section

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder WithCStarModule

namespace Papers.arxiv_2507_18635

/-! ### Private `C*`-algebra order and Cauchy–Schwarz helpers -/

private lemma smul_one_le_smul_one_iff {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Nontrivial A] {r₁ r₂ : ℝ} :
    r₁ • (1 : A) ≤ r₂ • (1 : A) ↔ r₁ ≤ r₂ := by
  constructor
  · intro h
    by_contra hlt
    have hgt : 0 < r₁ - r₂ := sub_pos.mpr (lt_of_not_ge hlt)
    have hneg : 0 ≤ (r₂ - r₁) • (1 : A) := by
      simpa [sub_smul] using sub_nonneg.mpr h
    have hpos : 0 ≤ (r₁ - r₂) • (1 : A) := smul_nonneg hgt.le zero_le_one
    have hzero : (r₁ - r₂) • (1 : A) = 0 := by
      refine le_antisymm ?_ hpos
      have hadd : (r₁ - r₂) • (1 : A) + (r₂ - r₁) • (1 : A) = 0 := by
        rw [← add_smul]
        simp
      exact (eq_neg_of_add_eq_zero_left hadd).trans_le (neg_nonpos.mpr hneg)
    have hnorm := congrArg norm hzero
    rw [norm_smul, Real.norm_eq_abs, norm_one, mul_one, norm_zero, abs_eq_zero] at hnorm
    linarith
  · intro h
    have hsub : 0 ≤ (r₂ - r₁) • (1 : A) := smul_nonneg (sub_nonneg.mpr h) zero_le_one
    rw [sub_smul] at hsub
    exact sub_nonneg.mp hsub

private lemma sum_sq_le_card_mul_sum_sq_of_commCStar {A : Type*} [CommCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {d : ℕ} {x : Fin d → A}
    (hx : ∀ r, IsSelfAdjoint (x r)) :
    (∑ r : Fin d, x r) ^ 2 ≤ d • ∑ r : Fin d, x r ^ 2 := by
  have hid :
      ∑ r : Fin d, ∑ s : Fin d, (x r - x s) ^ 2 =
        (2 : ℕ) • (d • ∑ r : Fin d, x r ^ 2 - (∑ r : Fin d, x r) ^ 2) := by
    have hexp :
        ∑ r : Fin d, ∑ s : Fin d, (x r - x s) ^ 2 =
          ∑ r : Fin d, ∑ s : Fin d, (x r ^ 2 - 2 * (x r * x s) + x s ^ 2) := by
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    have h1 : (∑ r : Fin d, ∑ _s : Fin d, x r ^ 2) = (d : A) * ∑ r : Fin d, x r ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
    have h2 : (∑ r : Fin d, ∑ s : Fin d, 2 * (x r * x s)) = 2 * (∑ r : Fin d, x r) ^ 2 := by
      simp_rw [← Finset.mul_sum, sq, Finset.sum_mul]
    have h3 : (∑ _r : Fin d, ∑ s : Fin d, x s ^ 2) = (d : A) * ∑ s : Fin d, x s ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h1, h2, h3]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hnonneg : 0 ≤ ∑ r : Fin d, ∑ s : Fin d, (x r - x s) ^ 2 := by
    refine Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ ?_
    have hsa : IsSelfAdjoint (x r - x s) := (hx r).sub (hx s)
    calc
      (0 : A) ≤ (x r - x s) * star (x r - x s) := mul_star_self_nonneg _
      _ = (x r - x s) ^ 2 := by rw [hsa.star_eq, sq]
  have hcast :
      (2 : ℕ) • (d • ∑ r : Fin d, x r ^ 2 - (∑ r : Fin d, x r) ^ 2) =
        ((2 : ℕ) : ℝ) • (d • ∑ r : Fin d, x r ^ 2 - (∑ r : Fin d, x r) ^ 2) :=
    (Nat.cast_smul_eq_nsmul ℝ 2 _).symm
  rw [hid, hcast] at hnonneg
  have hhalf :
      0 ≤ (1 / 2 : ℝ) •
        (((2 : ℕ) : ℝ) • (d • ∑ r : Fin d, x r ^ 2 - (∑ r : Fin d, x r) ^ 2)) :=
    smul_nonneg (by norm_num) hnonneg
  rw [smul_smul, show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, one_smul] at hhalf
  exact sub_nonneg.mp hhalf

private lemma sum_modInner_mul_swap_eq_commCStar {A : Type*} [CommCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {d n : ℕ} (τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)) :
    (∑ j : Fin n, ∑ k : Fin n, modInner (τ j) (τ k) * modInner (τ k) (τ j)) =
      ∑ r : Fin d, ∑ s : Fin d,
        (∑ j : Fin n, τ j r * star (τ j s)) * star (∑ k : Fin n, τ k r * star (τ k s)) := by
  simp_rw [modInner_apply]
  have hprod_lhs :
      (∑ j : Fin n, ∑ k : Fin n,
        (∑ r : Fin d, τ j r * star (τ k r)) * ∑ s : Fin d, τ k s * star (τ j s)) =
      ∑ p : Fin n × Fin n, ∑ q : Fin d × Fin d,
        (τ p.1 q.1 * star (τ p.1 q.2)) * star (τ p.2 q.1 * star (τ p.2 q.2)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [star_mul', star_star]
    ring
  have hprod_rhs :
      (∑ r : Fin d, ∑ s : Fin d,
        (∑ j : Fin n, τ j r * star (τ j s)) * star (∑ k : Fin n, τ k r * star (τ k s))) =
      ∑ q : Fin d × Fin d, ∑ p : Fin n × Fin n,
        (τ p.1 q.1 * star (τ p.1 q.2)) * star (τ p.2 q.1 * star (τ p.2 q.2)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hprod_lhs, hprod_rhs, Finset.sum_comm]

private lemma card_sq_mul_inner_self_sq_le {A : Type*} [CommCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {d n : ℕ} {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {b : A}
    (hb : ∀ j, modInner (τ j) (τ j) = b) :
    (n ^ 2 : ℕ) • b ^ 2 ≤
      d • ∑ j : Fin n, ∑ k : Fin n, modInner (τ j) (τ k) * modInner (τ k) (τ j) := by
  let S : Fin d → Fin d → A := fun r s ↦ ∑ j : Fin n, τ j r * star (τ j s)
  let x : Fin d → A := fun r ↦ S r r
  have hx_sa (r : Fin d) : IsSelfAdjoint (x r) := by
    change star (∑ j : Fin n, τ j r * star (τ j r)) = ∑ j : Fin n, τ j r * star (τ j r)
    rw [star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_mul', star_star]
    exact mul_comm _ _
  have hdiag_le :
      (∑ r : Fin d, x r ^ 2) ≤
        ∑ j : Fin n, ∑ k : Fin n, modInner (τ j) (τ k) * modInner (τ k) (τ j) := by
    rw [sum_modInner_mul_swap_eq_commCStar]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hdiag_term : x r ^ 2 = S r r * star (S r r) := by
      rw [sq, (hx_sa r).star_eq]
    rw [hdiag_term]
    exact Finset.single_le_sum (f := fun s ↦ S r s * star (S r s))
      (fun s _ ↦ mul_star_self_nonneg (S r s)) (Finset.mem_univ r)
  have hcs := sum_sq_le_card_mul_sum_sq_of_commCStar hx_sa
  have hsum_x : ∑ r : Fin d, x r = n • b := by
    calc
      (∑ r : Fin d, x r) = ∑ j : Fin n, ∑ r : Fin d, τ j r * star (τ j r) := Finset.sum_comm
      _ = ∑ j : Fin n, modInner (τ j) (τ j) :=
          Finset.sum_congr rfl fun j _ ↦ (modInner_apply (τ j) (τ j)).symm
      _ = n • b := by
          simp_rw [hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hsq_eq : (∑ r : Fin d, x r) ^ 2 = (n ^ 2 : ℕ) • b ^ 2 := by
    rw [hsum_x, nsmul_eq_mul, mul_pow, ← Nat.cast_pow, nsmul_eq_mul]
  rw [hsq_eq] at hcs
  exact hcs.trans (nsmul_le_nsmul_right hdiag_le d)

private lemma n_mul_div_bound_of_sq_le {d n : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hsq : (n : ℝ) ^ 2 ≤ (d : ℝ) * ((n : ℝ) + ((n : ℝ) ^ 2 - n) * γ ^ 2)) :
    (n : ℝ) * (1 - d * γ ^ 2) ≤ d * (1 - γ ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : 0 ≤ 1 - γ ^ 2 := sub_nonneg.mpr (by nlinarith)
    simpa using mul_nonneg (Nat.cast_nonneg d) hsub
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmul : (n : ℝ) * ((n : ℝ) * (1 - d * γ ^ 2)) ≤ (n : ℝ) * (d * (1 - γ ^ 2)) := by
      linarith
    exact le_of_mul_le_mul_left hmul hn_pos

private lemma div_bound_of_rel_bound {d n : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hrel : (n : ℝ) * (1 - d * γ ^ 2) ≤ d * (1 - γ ^ 2)) (hγ : γ < 1 / Real.sqrt d) :
    (n : ℝ) ≤ d * (1 - γ ^ 2) / (1 - d * γ ^ 2) := by
  have hinv_pos : 0 < 1 / Real.sqrt d := lt_of_le_of_lt hγ0 hγ
  have hsqrt_pos : 0 < Real.sqrt d := by
    rw [one_div, inv_pos] at hinv_pos
    exact hinv_pos
  have hgamma_sq : γ ^ 2 < (1 / Real.sqrt d) ^ 2 := by nlinarith
  have hd_sq : (1 / Real.sqrt d) ^ 2 = 1 / (d : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  have hd_pos : (0 : ℝ) < d := by
    by_contra hd0
    have hd_eq : (d : ℝ) = 0 := le_antisymm (le_of_not_gt hd0) (Nat.cast_nonneg d)
    rw [hd_eq, Real.sqrt_zero] at hsqrt_pos
    exact lt_irrefl 0 hsqrt_pos
  have hden_pos : 0 < 1 - (d : ℝ) * γ ^ 2 := by
    rw [hd_sq] at hgamma_sq
    have hmul : (d : ℝ) * γ ^ 2 < (d : ℝ) * (1 / (d : ℝ)) :=
      mul_lt_mul_of_pos_left hgamma_sq hd_pos
    rw [mul_one_div_cancel hd_pos.ne'] at hmul
    linarith
  exact (le_div_iff₀ hden_pos).mpr hrel

private lemma cstar_inv_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {u : Aˣ} (hu : (0 : A) ≤ u) : (0 : A) ≤ ((u⁻¹ : Aˣ) : A) := by
  have hconj : (0 : A) ≤ star ((u⁻¹ : Aˣ) : A) * (u : A) * ((u⁻¹ : Aˣ) : A) :=
    star_left_conjugate_nonneg hu ((u⁻¹ : Aˣ) : A)
  have hu_sa : IsSelfAdjoint (u : A) := hu.isSelfAdjoint
  have hstar_mul : star ((u⁻¹ : Aˣ) : A) * (u : A) = 1 := by
    have h1 := congrArg star u.mul_inv
    rw [star_mul, hu_sa.star_eq, star_one] at h1
    exact h1
  rw [hstar_mul, one_mul] at hconj
  exact hconj

private lemma sum_norm_inner_sq_le {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {d n : ℕ} {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {γ : ℝ}
    (h : IsModularNormEquiangular τ γ) :
    (∑ j : Fin n, ∑ k : Fin n, modInner (τ j) (τ k) * modInner (τ k) (τ j)) ≤
      ((n : ℝ) + ((n : ℝ) ^ 2 - n) * γ ^ 2) • (1 : A) := by
  have hterm (j k : Fin n) :
      modInner (τ j) (τ k) * modInner (τ k) (τ j) ≤
        (if j = k then (1 : ℝ) else γ ^ 2) • (1 : A) := by
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, one_smul, h.inner_self j, mul_one, le_refl]
    · simp only [hjk, ↓reduceIte]
      have hle := CStarAlgebra.mul_star_le_algebraMap_norm_sq (modInner (τ j) (τ k))
      rw [star_modInner, h.norm_inner_of_ne hjk, Algebra.algebraMap_eq_smul_one] at hle
      exact hle
  have hsum_le :
      (∑ j : Fin n, ∑ k : Fin n, modInner (τ j) (τ k) * modInner (τ k) (τ j)) ≤
        ∑ j : Fin n, ∑ k : Fin n, (if j = k then (1 : ℝ) else γ ^ 2) • (1 : A) :=
    Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hterm j k
  have hcoeff :
      (∑ j : Fin n, ∑ k : Fin n, (if j = k then (1 : ℝ) else γ ^ 2) • (1 : A)) =
        ((n : ℝ) + ((n : ℝ) ^ 2 - n) * γ ^ 2) • (1 : A) := by
    simp_rw [← Finset.sum_smul]
    congr 1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hrow (j : Fin n) :
          (∑ k : Fin n, if j = k then (1 : ℝ) else γ ^ 2) = 1 + ((n : ℝ) - 1) * γ ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [↓reduceIte]
        have hoff :
            ∑ k ∈ Finset.univ.erase j, (if j = k then (1 : ℝ) else γ ^ 2) =
              ∑ _k ∈ Finset.univ.erase j, γ ^ 2 :=
          Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.ne_of_mem_erase hk).symm]
        rw [hoff, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
      rw [Finset.sum_congr rfl fun j _ ↦ hrow j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
  exact hsum_le.trans_eq hcoeff

/-! ### Norm-equiangularity bridge for modular `a`-equiangular lines -/

section Bridge

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {d n : ℕ}

/-- For modular `a`-equiangular lines, every off-diagonal inner product has norm `√‖a‖`. -/
theorem IsModularEquiangular.norm_modInner_of_ne {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {a : A}
    (h : IsModularEquiangular τ a) {j k : Fin n} (hjk : j ≠ k) :
    ‖modInner (τ j) (τ k)‖ = Real.sqrt ‖a‖ := by
  have hsq : ‖modInner (τ j) (τ k)‖ ^ 2 = ‖a‖ := by
    rw [sq, ← CStarRing.norm_self_mul_star, star_modInner, h.inner_mul_swap_of_ne hjk]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- When `2 ≤ n`, modular `a`-equiangularity forces `‖a‖ ≤ 1`. -/
theorem IsModularEquiangular.norm_le_one_of_two_le {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {a : A}
    (h : IsModularEquiangular τ a) (hn : 2 ≤ n) : ‖a‖ ≤ 1 := by
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  have hne : j₀ ≠ j₁ := by
    intro heq
    have hv := congrArg Fin.val heq
    simp only [j₀, j₁] at hv
    omega
  have hnorm_one_le : ‖(1 : A)‖ ≤ 1 := by
    by_cases hnt : Nontrivial A
    · rw [norm_one]
    · rw [not_nontrivial_iff_subsingleton] at hnt
      rw [Subsingleton.elim (1 : A) 0, norm_zero]
      exact zero_le_one
  have hτ (j : Fin n) : ‖τ j‖ ≤ 1 := by
    have hsq : ‖τ j‖ ^ 2 = ‖(1 : A)‖ := by
      rw [norm_sq_eq_norm_modInner_self, h.inner_self j]
    nlinarith [norm_nonneg (τ j)]
  have hcs : ‖modInner (τ j₀) (τ j₁)‖ ≤ 1 := by
    calc ‖modInner (τ j₀) (τ j₁)‖ ≤ ‖τ j₀‖ * ‖τ j₁‖ := norm_modInner_le _ _
      _ ≤ 1 * 1 := mul_le_mul (hτ j₀) (hτ j₁) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have ha_sq : ‖a‖ = ‖modInner (τ j₀) (τ j₁)‖ ^ 2 := by
    rw [sq, ← CStarRing.norm_self_mul_star, star_modInner, h.inner_mul_swap_of_ne hne]
  rw [ha_sq]
  nlinarith [norm_nonneg (modInner (τ j₀) (τ j₁))]

/-- Modular `a`-equiangular lines with `‖a‖ ≤ 1` are modular `√‖a‖`-norm-equiangular. -/
theorem IsModularEquiangular.isModularNormEquiangular_of_norm_le_one
    {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {a : A} (h : IsModularEquiangular τ a) (ha : ‖a‖ ≤ 1) :
    IsModularNormEquiangular τ (Real.sqrt ‖a‖) :=
  (isModularNormEquiangular_iff).mpr
    ⟨Real.sqrt_nonneg _, (Real.sqrt_le_one).mpr ha, h.inner_self,
      fun _ _ hjk ↦ h.norm_modInner_of_ne hjk⟩

/-- Modular `a`-equiangular lines (`2 ≤ n`) are modular `√‖a‖`-norm-equiangular. -/
theorem IsModularEquiangular.isModularNormEquiangular
    {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {a : A} (h : IsModularEquiangular τ a) (hn : 2 ≤ n) :
    IsModularNormEquiangular τ (Real.sqrt ‖a‖) :=
  h.isModularNormEquiangular_of_norm_le_one (h.norm_le_one_of_two_le hn)

end Bridge

/-! ### Commutative modular `(a, b)`- and `a`-equiangular relative bounds -/

section CommModularAB

variable {A : Type*} [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {d n : ℕ}

/-- **Repaired modular `(a, b)` van Lint–Seidel relative bound**: over any commutative unital
`C*`-algebra `A`, modular `(a, b)`-equiangular lines (`1 ≤ n`) satisfy
`n • (b ^ 2 - d • a) ≤ d • (b ^ 2 - a)` (repairing the source's `d • (b - a)`). -/
theorem modularAB_vanLintSeidel_bound (hn : 1 ≤ n) {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {a b : A}
    (h : IsModularABEquiangular τ a b) :
    (n : ℕ) • (b ^ 2 - d • a) ≤ d • (b ^ 2 - a) := by
  have hsum_inner :
      ∑ j : Fin n, ∑ k : Fin n, modInner (τ j) (τ k) * modInner (τ k) (τ j) =
        n • b ^ 2 + (n * (n - 1)) • a := by
    have hrow (j : Fin n) :
        ∑ k : Fin n, modInner (τ j) (τ k) * modInner (τ k) (τ j) = b ^ 2 + (n - 1) • a := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hdiag : modInner (τ j) (τ j) * modInner (τ j) (τ j) = b ^ 2 := by
        rw [h.inner_self j, sq]
      have hoff :
          ∑ k ∈ Finset.univ.erase j, modInner (τ j) (τ k) * modInner (τ k) (τ j) =
            (n - 1) • a := by
        have hconst :
            ∑ k ∈ Finset.univ.erase j, modInner (τ j) (τ k) * modInner (τ k) (τ j) =
              ∑ _k ∈ Finset.univ.erase j, a :=
          Finset.sum_congr rfl fun k hk ↦ h.inner_mul_swap_of_ne (Finset.ne_of_mem_erase hk).symm
        rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_univ, Fintype.card_fin]
      rw [hdiag, hoff]
    rw [Finset.sum_congr rfl fun j _ ↦ hrow j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_add, smul_smul]
  have hcs := card_sq_mul_inner_self_sq_le h.inner_self
  rw [hsum_inner, nsmul_add, smul_smul d n (b ^ 2), smul_smul d (n * (n - 1)) a] at hcs
  have hlhs : (n ^ 2 : ℕ) • b ^ 2 = (n : ℝ) • ((n : ℕ) • b ^ 2) := by
    rw [sq, mul_nsmul', Nat.cast_smul_eq_nsmul ℝ]
  have hrhs :
      (d * n) • b ^ 2 + (d * (n * (n - 1))) • a =
        (n : ℝ) • (d • b ^ 2 + (d * (n - 1)) • a) := by
    rw [smul_add, Nat.cast_smul_eq_nsmul ℝ, Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
    congr 2 <;> ring
  rw [hlhs, hrhs] at hcs
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiv := smul_le_smul_of_nonneg_left hcs (inv_nonneg.mpr hn_pos.le)
  rw [smul_smul, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul, one_smul] at hdiv
  rw [← sub_nonneg] at hdiv ⊢
  have hid :
      d • (b ^ 2 - a) - n • (b ^ 2 - d • a) =
        d • b ^ 2 + (d * (n - 1)) • a - n • b ^ 2 := by
    simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
    ring
  rw [hid]
  exact hdiv

/-- **Repaired modular `(a, b)` van Lint–Seidel fractional bound**: when `b ^ 2 - d • a` is
strictly positive (`0 ≤ b ^ 2 - d • a` and invertible),
`n • 1 ≤ d • ((b ^ 2 - a) * u⁻¹) ≤ (d * ‖(b ^ 2 - a) * u⁻¹‖) • 1`. -/
theorem modularAB_vanLintSeidel_bound_inv (hn : 1 ≤ n) {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)}
    {a b : A} (h : IsModularABEquiangular τ a b) (hpos : IsStrictlyPositive (b ^ 2 - d • a)) :
    (n : ℕ) • (1 : A) ≤ d • ((b ^ 2 - a) * ((hpos.isUnit.unit⁻¹ : Aˣ) : A)) ∧
      d • ((b ^ 2 - a) * ((hpos.isUnit.unit⁻¹ : Aˣ) : A)) ≤
        ((d : ℝ) * ‖(b ^ 2 - a) * ((hpos.isUnit.unit⁻¹ : Aˣ) : A)‖) • (1 : A) := by
  let u := hpos.isUnit.unit
  have hu_inv_nonneg : (0 : A) ≤ ((u⁻¹ : Aˣ) : A) := cstar_inv_nonneg hpos.nonneg
  have hrel := modularAB_vanLintSeidel_bound hn h
  have h1 : (n : ℕ) • (1 : A) ≤ d • ((b ^ 2 - a) * ((u⁻¹ : Aˣ) : A)) := by
    have hsub : 0 ≤ d • (b ^ 2 - a) - n • (u : A) := by
      rw [hpos.isUnit.unit_spec]
      exact sub_nonneg.mpr hrel
    have hmul : 0 ≤ (d • (b ^ 2 - a) - n • (u : A)) * ((u⁻¹ : Aˣ) : A) :=
      Commute.mul_nonneg hsub hu_inv_nonneg (Commute.all _ _)
    have heq :
        (d • (b ^ 2 - a) - n • (u : A)) * ((u⁻¹ : Aˣ) : A) =
          d • ((b ^ 2 - a) * ((u⁻¹ : Aˣ) : A)) - n • (1 : A) := by
      simp only [sub_mul, nsmul_eq_mul, mul_assoc, Units.mul_inv, mul_one]
    rw [heq] at hmul
    exact sub_nonneg.mp hmul
  have hsa : IsSelfAdjoint ((b ^ 2 - a) * ((u⁻¹ : Aˣ) : A)) := by
    have hba_sa : IsSelfAdjoint (b ^ 2 - a) :=
      (h.b_nonneg.isSelfAdjoint.pow 2).sub h.a_nonneg.isSelfAdjoint
    have hinv_sa : IsSelfAdjoint ((u⁻¹ : Aˣ) : A) := hu_inv_nonneg.isSelfAdjoint
    change star ((b ^ 2 - a) * ((u⁻¹ : Aˣ) : A)) = (b ^ 2 - a) * ((u⁻¹ : Aˣ) : A)
    rw [star_mul, hinv_sa.star_eq, hba_sa.star_eq, mul_comm]
  have hle_norm :
      (b ^ 2 - a) * ((u⁻¹ : Aˣ) : A) ≤ ‖(b ^ 2 - a) * ((u⁻¹ : Aˣ) : A)‖ • (1 : A) := by
    simpa [Algebra.algebraMap_eq_smul_one] using hsa.le_algebraMap_norm_self
  have h2 :
      d • ((b ^ 2 - a) * ((u⁻¹ : Aˣ) : A)) ≤
        ((d : ℝ) * ‖(b ^ 2 - a) * ((u⁻¹ : Aˣ) : A)‖) • (1 : A) := by
    calc d • ((b ^ 2 - a) * ((u⁻¹ : Aˣ) : A))
        ≤ d • (‖(b ^ 2 - a) * ((u⁻¹ : Aˣ) : A)‖ • (1 : A)) := nsmul_le_nsmul_right hle_norm d
      _ = ((d : ℝ) * ‖(b ^ 2 - a) * ((u⁻¹ : Aˣ) : A)‖) • (1 : A) := by
          rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  exact ⟨h1, h2⟩

/-- Real scalar norm corollary of `modularAB_vanLintSeidel_bound_inv` over nontrivial
commutative unital `C*`-algebras. -/
theorem modularAB_vanLintSeidel_bound_norm_inv [Nontrivial A] (hn : 1 ≤ n)
    {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {a b : A} (h : IsModularABEquiangular τ a b)
    (hpos : IsStrictlyPositive (b ^ 2 - d • a)) :
    (n : ℝ) ≤ (d : ℝ) * ‖(b ^ 2 - a) * ((hpos.isUnit.unit⁻¹ : Aˣ) : A)‖ := by
  obtain ⟨h1, h2⟩ := modularAB_vanLintSeidel_bound_inv hn h hpos
  have hcomb := h1.trans h2
  rw [← Nat.cast_smul_eq_nsmul ℝ] at hcomb
  exact smul_one_le_smul_one_iff.mp hcomb

/-- **Modular van Lint–Seidel relative bound**: over a commutative unital `C*`-algebra `A`,
modular `a`-equiangular lines (`1 ≤ n`) satisfy `n • (1 - d • a) ≤ d • (1 - a)`. -/
theorem modularVanLintSeidel_bound (hn : 1 ≤ n) {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {a : A}
    (h : IsModularEquiangular τ a) :
    (n : ℕ) • (1 - d • a) ≤ d • (1 - a) := by
  simpa [one_pow] using modularAB_vanLintSeidel_bound hn h.isModularABEquiangular

/-- **Repaired modular van Lint–Seidel fractional bound**: when `1 - d • a` is strictly positive
(`0 ≤ 1 - d • a` and invertible),
`n • 1 ≤ d • ((1 - a) * u⁻¹) ≤ (d * ‖(1 - a) * u⁻¹‖) • 1`. -/
theorem modularVanLintSeidel_bound_inv (hn : 1 ≤ n) {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {a : A}
    (h : IsModularEquiangular τ a) (hpos : IsStrictlyPositive (1 - d • a)) :
    (n : ℕ) • (1 : A) ≤ d • ((1 - a) * ((hpos.isUnit.unit⁻¹ : Aˣ) : A)) ∧
      d • ((1 - a) * ((hpos.isUnit.unit⁻¹ : Aˣ) : A)) ≤
        ((d : ℝ) * ‖(1 - a) * ((hpos.isUnit.unit⁻¹ : Aˣ) : A)‖) • (1 : A) := by
  simpa [one_pow] using
    modularAB_vanLintSeidel_bound_inv hn h.isModularABEquiangular (by simpa [one_pow] using hpos)

/-- Real scalar norm corollary of `modularVanLintSeidel_bound_inv` over nontrivial commutative
unital `C*`-algebras. -/
theorem modularVanLintSeidel_bound_norm_inv [Nontrivial A] (hn : 1 ≤ n)
    {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {a : A} (h : IsModularEquiangular τ a)
    (hpos : IsStrictlyPositive (1 - d • a)) :
    (n : ℝ) ≤ (d : ℝ) * ‖(1 - a) * ((hpos.isUnit.unit⁻¹ : Aˣ) : A)‖ := by
  simpa [one_pow] using
    modularAB_vanLintSeidel_bound_norm_inv hn h.isModularABEquiangular
      (by simpa [one_pow] using hpos)

end CommModularAB

/-! ### Counterexamples for `MODEQU.tex:181-184` and `MODEQU.tex:309-319` -/

section RelativeErrata

/-- **Counterexample to unguarded fractional modular van Lint–Seidel bound**: assuming only
`IsUnit (1 - d • a)` without `0 ≤ 1 - d • a` does not yield
`n • 1 ≤ d • ((1 - a) * (1 - d • a)⁻¹)`, even for two distinct unit vectors in `ℂ²` (`d = 2`,
`n = 2`, `a = 16 / 25`). -/
theorem not_modularVanLintSeidel_div_of_isUnit :
    ¬ ∀ (A : Type) [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
        (d n : ℕ), 1 ≤ d → 1 ≤ n →
        ∀ (a : A) (τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)),
          IsModularEquiangular τ a →
          ∀ (hu : IsUnit (1 - d • a)),
            (n : ℕ) • (1 : A) ≤ d • ((1 - a) * ((hu.unit⁻¹ : Aˣ) : A)) := by
  intro h
  let τ : Fin 2 → C⋆ᵐᵒᵈ(ℂ, Fin 2 → ℂ) := fun j ↦
    (WithCStarModule.equiv ℂ (Fin 2 → ℂ)).symm fun i ↦
      if j = 0 then (if i = 0 then (1 : ℂ) else 0)
      else (if i = 0 then (4 / 5 : ℂ) else (3 / 5 : ℂ))
  let a : ℂ := 16 / 25
  have ha_nonneg : (0 : ℂ) ≤ a := by
    rw [Complex.le_def]
    simp [a]
    norm_num
  have hmod : IsModularEquiangular τ a := by
    refine (isModularEquiangular_iff).mpr ⟨ha_nonneg, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
    · rw [modInner_apply, Fin.sum_univ_two]
      fin_cases j
      · simp [τ, WithCStarModule.equiv_symm_pi_apply]
      · simp [τ, WithCStarModule.equiv_symm_pi_apply]; norm_num
    · rw [modInner_apply, modInner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases j <;> fin_cases k
      · exact absurd rfl hjk
      · simp [τ, WithCStarModule.equiv_symm_pi_apply, a]; norm_num
      · simp [τ, WithCStarModule.equiv_symm_pi_apply, a]; norm_num
      · exact absurd rfl hjk
  have hu : IsUnit ((1 : ℂ) - (2 : ℕ) • a) := by
    refine isUnit_iff_ne_zero.mpr ?_
    simp [a]
    norm_num
  have hle := h ℂ 2 2 (by decide) (by decide) a τ hmod hu
  have hle_re : ((2 : ℕ) • (1 : ℂ)).re ≤ ((2 : ℕ) • ((1 - a) * ((hu.unit⁻¹ : ℂˣ) : ℂ))).re :=
    (Complex.le_def.mp hle).1
  have hinv_eq : ((hu.unit⁻¹ : ℂˣ) : ℂ) = (-25 / 7 : ℂ) := by
    have hu_val : ((hu.unit : ℂˣ) : ℂ) = (-7 / 25 : ℂ) := by
      rw [hu.unit_spec]
      simp [a]
      norm_num
    have hmul : (-7 / 25 : ℂ) * ((hu.unit⁻¹ : ℂˣ) : ℂ) = 1 := by
      rw [← hu_val]
      exact hu.unit.mul_inv
    linear_combination (-25 / 7 : ℂ) * hmul
  rw [hinv_eq] at hle_re
  simp [a] at hle_re
  norm_num at hle_re

/-- **Counterexample to the literal `(a, b)` relative bound**: over `A = ℂ` with `d = 2`,
`n = 2`, `a = 0`, `b = 4`, and `IsStrictlyPositive (b ^ 2 - d • a)`, both
`n • (b ^ 2 - d • a) ≤ d • (b - a)` and `n • 1 ≤ d • ((b - a) * (b ^ 2 - d • a)⁻¹)` fail,
because the right-hand side requires `b ^ 2 - a` rather than `b - a`. -/
theorem not_modularAB_vanLintSeidel_literal :
    ∃ (d n : ℕ) (a b : ℂ) (τ : Fin n → C⋆ᵐᵒᵈ(ℂ, Fin d → ℂ))
      (hpos : IsStrictlyPositive (b ^ 2 - d • a)),
      1 ≤ d ∧ 1 ≤ n ∧ IsModularABEquiangular τ a b ∧
        ¬ ((n : ℕ) • (b ^ 2 - d • a) ≤ d • (b - a)) ∧
        ¬ ((n : ℕ) • (1 : ℂ) ≤ d • ((b - a) * ((hpos.isUnit.unit⁻¹ : ℂˣ) : ℂ))) := by
  let τ : Fin 2 → C⋆ᵐᵒᵈ(ℂ, Fin 2 → ℂ) := fun j ↦
    (WithCStarModule.equiv ℂ (Fin 2 → ℂ)).symm fun i ↦
      if j = i then (2 : ℂ) else 0
  have ha0 : (0 : ℂ) ≤ 0 := le_rfl
  have hb4 : (0 : ℂ) ≤ (4 : ℂ) := by
    rw [Complex.le_def]
    norm_num
  have hmod : IsModularABEquiangular τ 0 4 := by
    refine (isModularABEquiangular_iff).mpr ⟨ha0, hb4, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
    · rw [modInner_apply, Fin.sum_univ_two]
      fin_cases j <;> simp [τ, WithCStarModule.equiv_symm_pi_apply] <;> norm_num
    · rw [modInner_apply, modInner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases j <;> fin_cases k
      · exact absurd rfl hjk
      · simp [τ, WithCStarModule.equiv_symm_pi_apply]
      · simp [τ, WithCStarModule.equiv_symm_pi_apply]
      · exact absurd rfl hjk
  have hpos : IsStrictlyPositive ((4 : ℂ) ^ 2 - (2 : ℕ) • (0 : ℂ)) := by
    refine (isUnit_iff_ne_zero.mpr (by norm_num)).isStrictlyPositive ?_
    rw [Complex.le_def]
    norm_num
  refine ⟨2, 2, 0, 4, τ, hpos, by decide, by decide, hmod, ?_, ?_⟩
  · intro hle
    have hre := (Complex.le_def.mp hle).1
    simp at hre
    norm_num at hre
  · intro hle
    have hre := (Complex.le_def.mp hle).1
    have hinv : ((hpos.isUnit.unit⁻¹ : ℂˣ) : ℂ) = (1 / 16 : ℂ) := by
      have hu_val : ((hpos.isUnit.unit : ℂˣ) : ℂ) = (16 : ℂ) := by
        rw [hpos.isUnit.unit_spec]
        norm_num
      have hmul : (16 : ℂ) * ((hpos.isUnit.unit⁻¹ : ℂˣ) : ℂ) = 1 := by
        rw [← hu_val]
        exact hpos.isUnit.unit.mul_inv
      linear_combination (1 / 16 : ℂ) * hmul
    rw [hinv] at hre
    simp at hre
    norm_num at hre

/-- Even after replacing `b - a` with `b ^ 2 - a`, the fractional `(a, b)` relative bound fails
under mere invertibility `IsUnit (b ^ 2 - d • a)` without `0 ≤ b ^ 2 - d • a`. -/
theorem not_modularAB_vanLintSeidel_div_of_isUnit :
    ¬ ∀ (A : Type) [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
        (d n : ℕ), 1 ≤ d → 1 ≤ n →
        ∀ (a b : A) (τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)),
          IsModularABEquiangular τ a b → IsUnit b →
          ∀ (hu : IsUnit (b ^ 2 - d • a)),
            (n : ℕ) • (1 : A) ≤ d • ((b ^ 2 - a) * ((hu.unit⁻¹ : Aˣ) : A)) := by
  intro h
  apply not_modularVanLintSeidel_div_of_isUnit
  intro A _ _ _ _ d n hd hn a τ hmod hu
  have hu' : IsUnit ((1 : A) ^ 2 - d • a) := by simpa [one_pow] using hu
  simpa [one_pow] using h A d n hd hn a 1 τ hmod.isModularABEquiangular isUnit_one hu'

end RelativeErrata

/-! ### Commutative and noncommutative `γ`-norm-equiangular relative bounds -/

section NormRelative

/-- **Commutative modular `γ`-norm-equiangular van Lint–Seidel relative bound**: over a
nontrivial commutative unital `C*`-algebra `A`, modular `γ`-norm-equiangular lines satisfy
`n * (1 - d * γ ^ 2) ≤ d * (1 - γ ^ 2)`. -/
theorem comm_modularNorm_vanLintSeidel_bound {A : Type*} [CommCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Nontrivial A] {d n : ℕ} {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {γ : ℝ}
    (h : IsModularNormEquiangular τ γ) :
    (n : ℝ) * (1 - d * γ ^ 2) ≤ d * (1 - γ ^ 2) := by
  have hcs := card_sq_mul_inner_self_sq_le h.inner_self
  rw [one_pow] at hcs
  have hsum := nsmul_le_nsmul_right (sum_norm_inner_sq_le h) d
  have hineq :
      ((n : ℝ) ^ 2) • (1 : A) ≤ ((d : ℝ) * ((n : ℝ) + ((n : ℝ) ^ 2 - n) * γ ^ 2)) • (1 : A) := by
    calc ((n : ℝ) ^ 2) • (1 : A)
        = (n ^ 2 : ℕ) • (1 : A) := by
          rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow]
      _ ≤ d • ((n : ℝ) + ((n : ℝ) ^ 2 - n) * γ ^ 2) • (1 : A) := hcs.trans hsum
      _ = ((d : ℝ) * ((n : ℝ) + ((n : ℝ) ^ 2 - n) * γ ^ 2)) • (1 : A) := by
          rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hsq := smul_one_le_smul_one_iff.mp hineq
  exact n_mul_div_bound_of_sq_le h.gamma_nonneg h.gamma_le_one hsq

/-- **Commutative modular `γ`-norm-equiangular fractional relative bound**: when `γ < 1 / √d`,
`n ≤ d * (1 - γ ^ 2) / (1 - d * γ ^ 2)`. -/
theorem comm_modularNorm_vanLintSeidel_bound_div {A : Type*} [CommCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [Nontrivial A] {d n : ℕ}
    {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {γ : ℝ} (h : IsModularNormEquiangular τ γ)
    (hγ : γ < 1 / Real.sqrt d) :
    (n : ℝ) ≤ d * (1 - γ ^ 2) / (1 - d * γ ^ 2) :=
  div_bound_of_rel_bound h.gamma_nonneg (comm_modularNorm_vanLintSeidel_bound h) hγ

/-- **Noncommutative van Lint–Seidel relative bound**: over any nontrivial unital `C*`-algebra
`A`, special modular `γ`-norm-equiangular lines satisfy
`n * (1 - d * γ ^ 2) ≤ d * (1 - γ ^ 2)`. -/
theorem noncomm_vanLintSeidel_bound {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Nontrivial A] {d n : ℕ} {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {γ : ℝ}
    (h : IsSpecialModularNormEquiangular τ γ) :
    (n : ℝ) * (1 - d * γ ^ 2) ≤ d * (1 - γ ^ 2) := by
  have hsum := nsmul_le_nsmul_right (sum_norm_inner_sq_le h.isModularNormEquiangular) d
  have hineq :
      ((n : ℝ) ^ 2) • (1 : A) ≤ ((d : ℝ) * ((n : ℝ) + ((n : ℝ) ^ 2 - n) * γ ^ 2)) • (1 : A) := by
    calc ((n : ℝ) ^ 2) • (1 : A)
        = (n ^ 2 : ℕ) • (1 : A) := by
          rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow]
      _ ≤ d • ((n : ℝ) + ((n : ℝ) ^ 2 - n) * γ ^ 2) • (1 : A) := h.trace_ineq.trans hsum
      _ = ((d : ℝ) * ((n : ℝ) + ((n : ℝ) ^ 2 - n) * γ ^ 2)) • (1 : A) := by
          rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hsq := smul_one_le_smul_one_iff.mp hineq
  exact n_mul_div_bound_of_sq_le h.isModularNormEquiangular.gamma_nonneg
    h.isModularNormEquiangular.gamma_le_one hsq

/-- **Noncommutative van Lint–Seidel fractional relative bound**: when `γ < √(d⁻¹)`,
`n ≤ d * (1 - γ ^ 2) / (1 - d * γ ^ 2)`. -/
theorem noncomm_vanLintSeidel_bound_div {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Nontrivial A] {d n : ℕ} {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {γ : ℝ}
    (h : IsSpecialModularNormEquiangular τ γ) (hγ : γ < Real.sqrt (d : ℝ)⁻¹) :
    (n : ℝ) ≤ d * (1 - γ ^ 2) / (1 - d * γ ^ 2) := by
  rw [Real.sqrt_inv, ← one_div] at hγ
  exact div_bound_of_rel_bound h.isModularNormEquiangular.gamma_nonneg
    (noncomm_vanLintSeidel_bound h) hγ

end NormRelative

/-! ### Noncommutative non-vacuity witnesses for special norm- and `(a, b)`-equiangular lines -/

section NoncommWitnesses

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

private def pauli1Rel : Mat2 :=
  Matrix.of fun i j ↦ if i ≠ j then (1 : ℂ) else 0

private def pauli2Rel : Mat2 :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -Complex.I else if i = 1 ∧ j = 0 then Complex.I else 0

private def pauli3Rel : Mat2 :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (1 : ℂ) else if i = 1 ∧ j = 1 then -1 else 0

private lemma pauli1Rel_herm : pauli1Relᴴ = pauli1Rel := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1Rel]

private lemma pauli2Rel_herm : pauli2Relᴴ = pauli2Rel := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli2Rel]

private lemma pauli3Rel_herm : pauli3Relᴴ = pauli3Rel := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3Rel]

private lemma pauli1Rel_sq : pauli1Rel * pauli1Rel = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1Rel, Matrix.mul_apply]

private lemma pauli2Rel_sq : pauli2Rel * pauli2Rel = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli2Rel, Matrix.mul_apply, Complex.I_mul_I]

private lemma pauli3Rel_sq : pauli3Rel * pauli3Rel = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3Rel, Matrix.mul_apply]

private lemma pauli12Rel_ne_comm : pauli1Rel * pauli2Rel ≠ pauli2Rel * pauli1Rel := by
  intro heq
  have h00 : (pauli1Rel * pauli2Rel) 0 0 = (pauli2Rel * pauli1Rel) 0 0 :=
    congrFun (congrFun heq 0) 0
  have hval1 : (pauli1Rel * pauli2Rel) 0 0 = Complex.I := by
    simp [pauli1Rel, pauli2Rel, Matrix.mul_apply]
  have hval2 : (pauli2Rel * pauli1Rel) 0 0 = -Complex.I := by
    simp [pauli1Rel, pauli2Rel, Matrix.mul_apply]
  rw [hval1, hval2] at h00
  have hI : (Complex.I : ℂ) = 0 := by linear_combination h00 / 2
  exact Complex.I_ne_zero hI

private lemma pauli23_mul_32 : pauli2Rel * pauli3Rel * (pauli3Rel * pauli2Rel) = 1 := by
  calc pauli2Rel * pauli3Rel * (pauli3Rel * pauli2Rel)
      = pauli2Rel * ((pauli3Rel * pauli3Rel) * pauli2Rel) := by simp only [mul_assoc]
    _ = pauli2Rel * pauli2Rel := by rw [pauli3Rel_sq, one_mul]
    _ = 1 := pauli2Rel_sq

private lemma pauli32_mul_23 : pauli3Rel * pauli2Rel * (pauli2Rel * pauli3Rel) = 1 := by
  calc pauli3Rel * pauli2Rel * (pauli2Rel * pauli3Rel)
      = pauli3Rel * ((pauli2Rel * pauli2Rel) * pauli3Rel) := by simp only [mul_assoc]
    _ = pauli3Rel * pauli3Rel := by rw [pauli2Rel_sq, one_mul]
    _ = 1 := pauli3Rel_sq

private noncomputable def twoPauliLines (c₁ c₂ : ℝ) :
    Fin 2 → C⋆ᵐᵒᵈ(Mat2, Fin 3 → Mat2)
  | 0 => (WithCStarModule.equiv Mat2 (Fin 3 → Mat2)).symm
      ![(c₁ : ℂ) • pauli1Rel, (c₂ : ℂ) • pauli2Rel, 0]
  | 1 => (WithCStarModule.equiv Mat2 (Fin 3 → Mat2)).symm
      ![0, (c₁ : ℂ) • pauli3Rel, (c₂ : ℂ) • pauli1Rel]

private lemma twoPauliLines_00 (c₁ c₂ : ℝ) :
    twoPauliLines c₁ c₂ 0 0 = (c₁ : ℂ) • pauli1Rel := by
  simp [twoPauliLines, WithCStarModule.equiv_symm_pi_apply]

private lemma twoPauliLines_01 (c₁ c₂ : ℝ) :
    twoPauliLines c₁ c₂ 0 1 = (c₂ : ℂ) • pauli2Rel := by
  simp [twoPauliLines, WithCStarModule.equiv_symm_pi_apply]

private lemma twoPauliLines_02 (c₁ c₂ : ℝ) :
    twoPauliLines c₁ c₂ 0 2 = 0 := by
  simp [twoPauliLines, WithCStarModule.equiv_symm_pi_apply]

private lemma twoPauliLines_10 (c₁ c₂ : ℝ) :
    twoPauliLines c₁ c₂ 1 0 = 0 := by
  simp [twoPauliLines, WithCStarModule.equiv_symm_pi_apply]

private lemma twoPauliLines_11 (c₁ c₂ : ℝ) :
    twoPauliLines c₁ c₂ 1 1 = (c₁ : ℂ) • pauli3Rel := by
  simp [twoPauliLines, WithCStarModule.equiv_symm_pi_apply]

private lemma twoPauliLines_12 (c₁ c₂ : ℝ) :
    twoPauliLines c₁ c₂ 1 2 = (c₂ : ℂ) • pauli1Rel := by
  simp [twoPauliLines, WithCStarModule.equiv_symm_pi_apply]

private lemma twoPauliLines_inner_self (c₁ c₂ : ℝ) (j : Fin 2) :
    modInner (twoPauliLines c₁ c₂ j) (twoPauliLines c₁ c₂ j) =
      (c₁ ^ 2 + c₂ ^ 2 : ℝ) • (1 : Mat2) := by
  rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
  · rw [modInner_apply, Fin.sum_univ_three]
    rw [twoPauliLines_00, twoPauliLines_01, twoPauliLines_02, zero_mul, add_zero]
    simp only [star_smul, Complex.star_def, Complex.conj_ofReal]
    change (c₁ : ℂ) • pauli1Rel * ((c₁ : ℂ) • pauli1Relᴴ) +
        (c₂ : ℂ) • pauli2Rel * ((c₂ : ℂ) • pauli2Relᴴ) = (c₁ ^ 2 + c₂ ^ 2 : ℝ) • (1 : Mat2)
    rw [pauli1Rel_herm, pauli2Rel_herm, smul_mul_smul_comm, smul_mul_smul_comm,
      pauli1Rel_sq, pauli2Rel_sq, ← add_smul, ← Complex.coe_smul]
    push_cast [sq]
    rfl
  · rw [modInner_apply, Fin.sum_univ_three]
    rw [twoPauliLines_10, twoPauliLines_11, twoPauliLines_12, zero_mul, zero_add]
    simp only [star_smul, Complex.star_def, Complex.conj_ofReal]
    change (c₁ : ℂ) • pauli3Rel * ((c₁ : ℂ) • pauli3Relᴴ) +
        (c₂ : ℂ) • pauli1Rel * ((c₂ : ℂ) • pauli1Relᴴ) = (c₁ ^ 2 + c₂ ^ 2 : ℝ) • (1 : Mat2)
    rw [pauli3Rel_herm, pauli1Rel_herm, smul_mul_smul_comm, smul_mul_smul_comm,
      pauli3Rel_sq, pauli1Rel_sq, ← add_smul, ← Complex.coe_smul]
    push_cast [sq]
    rfl

private lemma twoPauliLines_inner_01 (c₁ c₂ : ℝ) :
    modInner (twoPauliLines c₁ c₂ 0) (twoPauliLines c₁ c₂ 1) =
      ((c₁ * c₂ : ℝ) : ℂ) • (pauli2Rel * pauli3Rel) := by
  rw [modInner_apply, Fin.sum_univ_three]
  rw [twoPauliLines_00, twoPauliLines_01, twoPauliLines_02,
    twoPauliLines_10, twoPauliLines_11, twoPauliLines_12]
  simp only [star_zero, mul_zero, zero_mul, zero_add, add_zero, star_smul,
    Complex.star_def, Complex.conj_ofReal]
  change (c₂ : ℂ) • pauli2Rel * ((c₁ : ℂ) • pauli3Relᴴ) =
    ((c₁ * c₂ : ℝ) : ℂ) • (pauli2Rel * pauli3Rel)
  rw [pauli3Rel_herm, smul_mul_smul_comm]
  push_cast
  rw [mul_comm (c₂ : ℂ) (c₁ : ℂ)]

private lemma twoPauliLines_inner_10 (c₁ c₂ : ℝ) :
    modInner (twoPauliLines c₁ c₂ 1) (twoPauliLines c₁ c₂ 0) =
      ((c₁ * c₂ : ℝ) : ℂ) • (pauli3Rel * pauli2Rel) := by
  rw [← star_modInner, twoPauliLines_inner_01, star_smul, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_mul]
  change star ((c₁ * c₂ : ℝ) : ℂ) • (pauli3Relᴴ * pauli2Relᴴ) =
    ((c₁ * c₂ : ℝ) : ℂ) • (pauli3Rel * pauli2Rel)
  rw [pauli3Rel_herm, pauli2Rel_herm, Complex.star_def, Complex.conj_ofReal]

/-- Non-vacuity witness for `IsSpecialModularNormEquiangular` over the noncommutative unital
`C*`-algebra `M₂(ℂ)`: `2` lines in `M₂(ℂ)³` (`d = 3`, `n = 2`, `γ = 12 / 25 < √(3⁻¹)`) with
non-central inner product `(12 / 25) • (pauli2 * pauli3)`. -/
theorem exists_specialModularNorm_noncomm :
    ∃ (A : Type) (_ : CStarAlgebra A) (_ : PartialOrder A) (_ : StarOrderedRing A)
      (_ : Nontrivial A) (d n : ℕ) (γ : ℝ) (τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)),
      (¬ ∀ x y : A, x * y = y * x) ∧ 1 ≤ d ∧ 2 ≤ n ∧ 0 < γ ∧ γ < Real.sqrt (d : ℝ)⁻¹ ∧
        IsSpecialModularNormEquiangular τ γ := by
  let τ := twoPauliLines (3 / 5) (4 / 5)
  have hinner01 : modInner (τ 0) (τ 1) = (12 / 25 : ℂ) • (pauli2Rel * pauli3Rel) := by
    dsimp only [τ]
    rw [twoPauliLines_inner_01]
    norm_num
  have hinner10 : modInner (τ 1) (τ 0) = (12 / 25 : ℂ) • (pauli3Rel * pauli2Rel) := by
    dsimp only [τ]
    rw [twoPauliLines_inner_10]
    norm_num
  have hunit_norm : ‖pauli2Rel * pauli3Rel‖ = 1 := by
    have hmul : (pauli2Rel * pauli3Rel) * star (pauli2Rel * pauli3Rel) = 1 := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, pauli3Rel_herm, pauli2Rel_herm,
        pauli23_mul_32]
    have hsq : ‖pauli2Rel * pauli3Rel‖ ^ 2 = 1 := by
      rw [sq, ← CStarRing.norm_self_mul_star, hmul, norm_one]
    nlinarith [norm_nonneg (pauli2Rel * pauli3Rel)]
  have hnorm01 : ‖modInner (τ 0) (τ 1)‖ = 12 / 25 := by
    rw [hinner01, norm_smul, hunit_norm, mul_one]
    norm_num
  have hnorm10 : ‖modInner (τ 1) (τ 0)‖ = 12 / 25 := by
    rw [← star_modInner, norm_star, hnorm01]
  have hself (j : Fin 2) : modInner (τ j) (τ j) = 1 := by
    rw [twoPauliLines_inner_self]
    norm_num
  have hspec : IsSpecialModularNormEquiangular τ (12 / 25) := by
    refine (isSpecialModularNormEquiangular_iff).mpr ⟨(isModularNormEquiangular_iff).mpr
      ⟨by norm_num, by norm_num, hself, fun j k hjk ↦ ?_⟩, ?_⟩
    · rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl <;>
        rcases (show k = 0 ∨ k = 1 from by fin_cases k <;> simp) with rfl | rfl
      · exact absurd rfl hjk
      · exact hnorm01
      · exact hnorm10
      · exact absurd rfl hjk
    · have hmul01 :
          modInner (τ 0) (τ 1) * modInner (τ 1) (τ 0) = (144 / 625 : ℝ) • (1 : Mat2) := by
        rw [hinner01, hinner10, smul_mul_smul_comm, pauli23_mul_32,
          show (12 / 25 : ℂ) * (12 / 25 : ℂ) = ((144 / 625 : ℝ) : ℂ) by norm_num,
          Complex.coe_smul]
      have hmul10 :
          modInner (τ 1) (τ 0) * modInner (τ 0) (τ 1) = (144 / 625 : ℝ) • (1 : Mat2) := by
        rw [hinner10, hinner01, smul_mul_smul_comm, pauli32_mul_23,
          show (12 / 25 : ℂ) * (12 / 25 : ℂ) = ((144 / 625 : ℝ) : ℂ) by norm_num,
          Complex.coe_smul]
      have hsum :
          (∑ j : Fin 2, ∑ k : Fin 2, modInner (τ j) (τ k) * modInner (τ k) (τ j)) =
            (1538 / 625 : ℝ) • (1 : Mat2) := by
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Fin.isValue, hself, mul_one, hmul01, hmul10]
        rw [show (1538 / 625 : ℝ) = 1 + 144 / 625 + (144 / 625 + 1) by norm_num]
        simp only [add_smul, one_smul]
      rw [hsum, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      exact smul_one_le_smul_one_iff.mpr (by norm_num)
  have hsqrt : (12 / 25 : ℝ) < Real.sqrt (3 : ℝ)⁻¹ := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  refine ⟨Mat2, inferInstance, inferInstance, inferInstance, inferInstance, 3, 2, 12 / 25, τ,
    ?_, by decide, by decide, by norm_num, hsqrt, hspec⟩
  intro hcomm
  exact pauli12Rel_ne_comm (hcomm pauli1Rel pauli2Rel)

/-- Non-vacuity witness for modular `(a, b)`-equiangular lines over the noncommutative unital
`C*`-algebra `M₂(ℂ)` with `b ≠ 1`, `a ≠ 0`, and `IsStrictlyPositive (b ^ 2 - a)`. -/
theorem exists_modularAB_noncomm :
    ∃ (A : Type) (_ : CStarAlgebra A) (_ : PartialOrder A) (_ : StarOrderedRing A)
      (_ : Nontrivial A) (d n : ℕ) (a b : A) (τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)),
      (¬ ∀ x y : A, x * y = y * x) ∧ 1 ≤ d ∧ 2 ≤ n ∧ a ≠ 0 ∧ b ≠ 1 ∧
        IsModularABEquiangular τ a b ∧ IsStrictlyPositive (b ^ 2 - a) := by
  let τ := twoPauliLines (6 / 5) (8 / 5)
  let a : Mat2 := (2304 / 625 : ℝ) • (1 : Mat2)
  let b : Mat2 := (4 : ℝ) • (1 : Mat2)
  have ha_nonneg : (0 : Mat2) ≤ a := smul_nonneg (by norm_num) zero_le_one
  have hb_nonneg : (0 : Mat2) ≤ b := smul_nonneg (by norm_num) zero_le_one
  have hself (j : Fin 2) : modInner (τ j) (τ j) = b := by
    rw [twoPauliLines_inner_self]
    norm_num [b]
  have h01 : modInner (τ 0) (τ 1) = (48 / 25 : ℂ) • (pauli2Rel * pauli3Rel) := by
    dsimp only [τ]
    rw [twoPauliLines_inner_01]
    norm_num
  have h10 : modInner (τ 1) (τ 0) = (48 / 25 : ℂ) • (pauli3Rel * pauli2Rel) := by
    dsimp only [τ]
    rw [twoPauliLines_inner_10]
    norm_num
  have hmod : IsModularABEquiangular τ a b := by
    refine (isModularABEquiangular_iff).mpr ⟨ha_nonneg, hb_nonneg, hself, fun j k hjk ↦ ?_⟩
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl <;>
      rcases (show k = 0 ∨ k = 1 from by fin_cases k <;> simp) with rfl | rfl
    · exact absurd rfl hjk
    · rw [h01, h10, smul_mul_smul_comm, pauli23_mul_32,
        show (48 / 25 : ℂ) * (48 / 25 : ℂ) = ((2304 / 625 : ℝ) : ℂ) by norm_num,
        Complex.coe_smul]
    · rw [h10, h01, smul_mul_smul_comm, pauli32_mul_23,
        show (48 / 25 : ℂ) * (48 / 25 : ℂ) = ((2304 / 625 : ℝ) : ℂ) by norm_num,
        Complex.coe_smul]
    · exact absurd rfl hjk
  have hdiff_eq : b ^ 2 - a = (7696 / 625 : ℝ) • (1 : Mat2) := by
    calc b ^ 2 - a
        = (16 : ℝ) • (1 : Mat2) - (2304 / 625 : ℝ) • (1 : Mat2) := by
          simp only [b, a, sq, smul_mul_smul_comm, mul_one]
          norm_num
      _ = (7696 / 625 : ℝ) • (1 : Mat2) := by rw [← sub_smul]; norm_num
  have hpos : IsStrictlyPositive (b ^ 2 - a) := by
    rw [hdiff_eq]
    refine IsUnit.isStrictlyPositive ⟨⟨(7696 / 625 : ℝ) • 1, (625 / 7696 : ℝ) • 1,
      by rw [smul_mul_smul_comm, mul_one]; norm_num,
      by rw [smul_mul_smul_comm, mul_one]; norm_num⟩, rfl⟩ ?_
    exact smul_nonneg (by norm_num) zero_le_one
  refine ⟨Mat2, inferInstance, inferInstance, inferInstance, inferInstance, 3, 2, a, b, τ,
    ?_, by decide, by decide, ?_, ?_, hmod, hpos⟩
  · intro hcomm
    exact pauli12Rel_ne_comm (hcomm pauli1Rel pauli2Rel)
  · intro ha0
    have h00 := congrFun (congrFun ha0 0) 0
    simp only [a, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply] at h00
    norm_num at h00
  · intro hb1
    have h00 := congrFun (congrFun hb1 0) 0
    simp only [b, Matrix.smul_apply, Matrix.one_apply_eq] at h00
    norm_num at h00

end NoncommWitnesses

end Papers.arxiv_2507_18635
