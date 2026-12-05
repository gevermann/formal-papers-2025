module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsz Ho Chan,
   "Numbers with three close factorizations and central lattice points on hyperbolas",
   arXiv:2507.07094 (v1), https://arxiv.org/abs/2507.07094. Original paper copyright (c) 2025
   Tsz Ho Chan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2507_07094.CloseFactorizations

import Mathlib.Tactic.Positivity
import Papers.arxiv_2507_07094.CentralLatticePoints

/-!
# General Three-Close-Factorization Bounds

Formalization of the general upper bound $A, B \le \frac{1}{4}\max(a_2, b_2)(\max(a_2, b_2) - 1)^2$
for three close factorizations with $\max(a_2, b_2) \ge 5$, the $\max(a_2, b_2) = 4$ classification,
and the unconditional cubic lattice-point bound $2^{2/3} N^{1/6} \le (4 \max(A, B))^{1/3} <
\max(a_2, b_2)$ from Tsz Ho Chan, *"Numbers with three close factorizations and central lattice
points on hyperbolas"* (`arXiv:2507.07094v1`).

## Main declarations

* `Papers.«arxiv-2507.07094».isThreeCloseFactorization_and_eq_quarter_iff`:
  unconditional standalone equivalence for equality in the $B \le \sqrt{N} \le A$ bound.
* `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.four_mul_le_max_of_le`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.le_quarter_max_of_le`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.swap_of_add_le_sub`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.sub_b₂_le_quarter_of_add_le_sub`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.le_quarter_max_of_add_le_sub`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.sqrt_bounds_of_lt_of_sub_lt_add`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.floor_two_sqrt_le_max_of_lt_of_sub_lt_add`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.A_le_max_sq_sub_one_of_lt_of_sub_lt_add`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.le_quarter_max_of_seven_le`:
  intermediate center-straddling bounds and proof of the general bound for $\max(a_2, b_2) \ge 7$.
* `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.add_a₂_lt_quarter_b₂_of_lt_sub_b₁`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.B_lt_quarter_b₂_of_lt_sub_b₁`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.B_lt_quarter_sq_add_of_sub_b₁_lt`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.B_le_quarter_sq_add_of_le_add_of_lt`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.sub_b₂_eq_and_mul_eq_of_sub_b₁_eq`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.eq_mul_and_succ_of_sub_b₁_eq`,
  `Papers.«arxiv-2507.07094».isThreeCloseFactorization_consec_prod`,
  `Papers.«arxiv-2507.07094».isThreeCloseFactorization_240`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.four_mul_le_max_mul_sub_one_sq`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.le_quarter_max_mul_sub_one_sq`,
  `Papers.«arxiv-2507.07094».le_quarter_max_mul_sub_one_sq`:
  center-straddling case bounds, consecutive-product sharpness family at $\max(a_2, b_2) = 5$,
  and general upper bound for $\max(a_2, b_2) \ge 5$.
* `Papers.«arxiv-2507.07094».isThreeCloseFactorization_90`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.le_quarter_max_iff_of_four_le`:
  $\max(a_2, b_2) \ge 4$ classification showing $(72, 6, 12, 2, 3, 3, 4)$ is the sole exception.
* `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.three_le_max`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.four_mul_max_lt_max_cube`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.sixth_root_le_cube_root_and_lt_max`,
  `Papers.«arxiv-2507.07094».two_rpow_two_thirds_mul_rpow_sixth_le_and_lt_max`:
  unconditional cubic upper bound $4 \max(A, B) < \max(a_2, b_2)^3$ and hyperbola lattice-point
  bounds.

## Source correspondence

* `New3CloseFactor.tex`:
  * Section 1 (`\label{thm1}`, lines 59–67):
    `Papers.«arxiv-2507.07094».isThreeCloseFactorization_and_eq_quarter_iff`.
  * Section 3 (lines 185–221, `\eqref{basic-ineq}`): `four_mul_le_max_of_le`,
    `le_quarter_max_of_le`, `swap_of_add_le_sub`, `sub_b₂_le_quarter_of_add_le_sub`,
    `le_quarter_max_of_add_le_sub`, `sqrt_bounds_of_lt_of_sub_lt_add`,
    `floor_two_sqrt_le_max_of_lt_of_sub_lt_add`, `A_le_max_sq_sub_one_of_lt_of_sub_lt_add`,
    `le_quarter_max_of_seven_le`.
  * Section 4 (lines 224–311, `\eqref{til}`) and Section 1 (`\label{thm0.5}`, lines 51–57):
    `add_a₂_lt_quarter_b₂_of_lt_sub_b₁`, `B_lt_quarter_b₂_of_lt_sub_b₁`,
    `B_lt_quarter_sq_add_of_sub_b₁_lt`, `B_le_quarter_sq_add_of_le_add_of_lt`,
    `sub_b₂_eq_and_mul_eq_of_sub_b₁_eq`, `eq_mul_and_succ_of_sub_b₁_eq`,
    `isThreeCloseFactorization_consec_prod`, `isThreeCloseFactorization_240`,
    `four_mul_le_max_mul_sub_one_sq`, `le_quarter_max_mul_sub_one_sq`.
  * Section 4 Remark (lines 314–327): `Papers.«arxiv-2507.07094».isThreeCloseFactorization_90`
    and `IsThreeCloseFactorization.le_quarter_max_iff_of_four_le`.
  * Section 1 (`\eqref{lattice1}`, lines 74–77): `three_le_max`, `four_mul_max_lt_max_cube`,
    `sixth_root_le_cube_root_and_lt_max`,
    `Papers.«arxiv-2507.07094».two_rpow_two_thirds_mul_rpow_sixth_le_and_lt_max`.
-/

public section

namespace Papers.arxiv_2507_07094

/-! ### Unconditional Equality Characterization for $B \le \sqrt{N} \le A$ -/

/-- Unconditional equivalence characterizing equality in $A \le \frac{1}{4} a_2 (a_2 - 3)(a_2 + 1)$
together with $B \le \sqrt{N} \le A$ for three close factorizations. -/
theorem isThreeCloseFactorization_and_eq_quarter_iff {N A B a₁ a₂ b₁ b₂ : ℕ} :
    (IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂ ∧
        (B : ℝ) ≤ Real.sqrt N ∧ Real.sqrt N ≤ A ∧
        (A : ℝ) = (1 / 4 : ℝ) * a₂ * ((a₂ : ℝ) - 3) * (a₂ + 1)) ↔
      3 < a₂ ∧ Odd a₂ ∧ N = A * B ∧
        (A : ℝ) = a₂ * (a₂ + 1) * ((a₂ : ℝ) - 3) / 4 ∧
        (B : ℝ) = ((a₂ : ℝ) - 2) * ((a₂ : ℝ) - 1) ^ 2 / 4 ∧
        (a₁ : ℝ) = (a₂ + 1 : ℝ) / 2 ∧
        (b₁ : ℝ) = ((a₂ : ℝ) - 1) / 2 ∧
        (b₂ : ℝ) = (a₂ : ℝ) - 2 := by
  constructor
  · rintro ⟨hcf, hB, hA, hEq⟩
    have hN : N = A * B := (isThreeCloseFactorization_iff.1 hcf).2.2.2.2.2.2.2.1
    obtain ⟨ha₂, hOdd, hAr, hBr, ha₁r, hb₁r, hb₂r⟩ := (hcf.A_eq_quarter_iff hB hA).1 hEq
    exact ⟨ha₂, hOdd, hN, hAr, hBr, ha₁r, hb₁r, hb₂r⟩
  · rintro ⟨ha₂, hOdd, hN, hAr, hBr, ha₁r, hb₁r, hb₂r⟩
    rcases hOdd with ⟨K, rfl⟩
    have hK : 2 ≤ K := by omega
    obtain ⟨hcf, hB, hA, hEq⟩ := isThreeCloseFactorization_extremal hK
    have hK1 : 1 ≤ K := by omega
    have hA_eq : A = (2 * K + 1) * (K + 1) * (K - 1) := by
      have hr : (A : ℝ) = (((2 * K + 1) * (K + 1) * (K - 1) : ℕ) : ℝ) := by
        have hz : (((2 * K + 1) * (K + 1) * (K - 1) : ℕ) : ℤ) =
            (2 * (K : ℤ) + 1) * ((K : ℤ) + 1) * ((K : ℤ) - 1) := by
          zify [hK1]
        have hr' : (((2 * K + 1) * (K + 1) * (K - 1) : ℕ) : ℝ) =
            (2 * (K : ℝ) + 1) * ((K : ℝ) + 1) * ((K : ℝ) - 1) := by exact_mod_cast hz
        rw [hr', hAr]
        push_cast
        ring
      exact_mod_cast hr
    have hB_eq : B = (2 * K - 1) * K ^ 2 := by
      have hr : (B : ℝ) = (((2 * K - 1) * K ^ 2 : ℕ) : ℝ) := by
        have hz : (((2 * K - 1) * K ^ 2 : ℕ) : ℤ) = (2 * (K : ℤ) - 1) * (K : ℤ) ^ 2 := by
          zify [show 1 ≤ 2 * K by omega]
        have hr' : (((2 * K - 1) * K ^ 2 : ℕ) : ℝ) =
            (2 * (K : ℝ) - 1) * (K : ℝ) ^ 2 := by exact_mod_cast hz
        rw [hr', hBr]
        push_cast
        ring
      exact_mod_cast hr
    have ha₁_eq : a₁ = K + 1 := by
      have hr : (a₁ : ℝ) = ((K + 1 : ℕ) : ℝ) := by
        rw [ha₁r]
        push_cast
        ring
      exact_mod_cast hr
    have hb₁_eq : b₁ = K := by
      have hr : (b₁ : ℝ) = (K : ℝ) := by
        rw [hb₁r]
        push_cast
        ring
      exact_mod_cast hr
    have hb₂_eq : b₂ = 2 * K - 1 := by
      have hr : (b₂ : ℝ) = ((2 * K - 1 : ℕ) : ℝ) := by
        have hz : ((2 * K - 1 : ℕ) : ℤ) = 2 * (K : ℤ) - 1 := by
          zify [show 1 ≤ 2 * K by omega]
        have hr' : ((2 * K - 1 : ℕ) : ℝ) = 2 * (K : ℝ) - 1 := by exact_mod_cast hz
        rw [hr', hb₂r]
        push_cast
        ring
      exact_mod_cast hr
    subst hA_eq hB_eq ha₁_eq hb₁_eq hb₂_eq hN
    exact ⟨hcf, hB, hA, hEq⟩

/-! ### Proof of the General Bound for $\max(a_2, b_2) \ge 7$ -/

private lemma four_mul_le_of_le_aux {A B m : ℕ} (hBA : B ≤ A) (hm : 4 ≤ m)
    (h4A : 4 * (A : ℤ) ≤ m * ((m : ℤ) - 3) * (m + 1)) :
    4 * A ≤ m * (m - 1) ^ 2 ∧ 4 * B ≤ m * (m - 1) ^ 2 := by
  have hlt_z : (m : ℤ) * ((m : ℤ) - 3) * (m + 1) ≤ m * (m - 1) ^ 2 := by
    have hm0 : (0 : ℤ) ≤ m := by omega
    nlinarith
  have h4A_z : 4 * (A : ℤ) ≤ m * (m - 1) ^ 2 := h4A.trans hlt_z
  have h4A_nat : 4 * A ≤ m * (m - 1) ^ 2 := by
    zify [show 1 ≤ m by omega]
    exact h4A_z
  exact ⟨h4A_nat, by omega⟩

private lemma le_quarter_of_four_mul_le {A B a₂ b₂ : ℕ}
    (h4 : 4 * A ≤ max a₂ b₂ * (max a₂ b₂ - 1) ^ 2 ∧
      4 * B ≤ max a₂ b₂ * (max a₂ b₂ - 1) ^ 2)
    (hm : 1 ≤ max a₂ b₂) :
    (A : ℝ) ≤ (1 / 4 : ℝ) * max a₂ b₂ * ((max a₂ b₂ : ℝ) - 1) ^ 2 ∧
      (B : ℝ) ≤ (1 / 4 : ℝ) * max a₂ b₂ * ((max a₂ b₂ : ℝ) - 1) ^ 2 := by
  have h1 := h4.1
  have h2 := h4.2
  zify [hm] at h1 h2
  have h1r : 4 * (A : ℝ) ≤ (max a₂ b₂ : ℝ) * ((max a₂ b₂ : ℝ) - 1) ^ 2 := by exact_mod_cast h1
  have h2r : 4 * (B : ℝ) ≤ (max a₂ b₂ : ℝ) * ((max a₂ b₂ : ℝ) - 1) ^ 2 := by exact_mod_cast h2
  rw [Nat.cast_max]
  exact ⟨by linarith, by linarith⟩

/-- Natural-number upper bound $4 A, 4 B \le \max(a_2, b_2)(\max(a_2, b_2) - 1)^2$
when $B \le A$. -/
theorem IsThreeCloseFactorization.four_mul_le_max_of_le {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) (hBA : B ≤ A) :
    4 * A ≤ max a₂ b₂ * (max a₂ b₂ - 1) ^ 2 ∧ 4 * B ≤ max a₂ b₂ * (max a₂ b₂ - 1) ^ 2 := by
  have hb₂a₂ : b₂ < a₂ := h.b₂_lt_a₂ hBA
  have hmax : max a₂ b₂ = a₂ := max_eq_left hb₂a₂.le
  rw [hmax]
  exact four_mul_le_of_le_aux hBA (h.four_le_a₂ hBA) (h.four_mul_A_le hBA)

/-- Real upper bound $A, B \le \frac{1}{4}\max(a_2, b_2)(\max(a_2, b_2) - 1)^2$ when $B \le A$. -/
theorem IsThreeCloseFactorization.le_quarter_max_of_le {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) (hBA : B ≤ A) :
    (A : ℝ) ≤ (1 / 4 : ℝ) * max a₂ b₂ * ((max a₂ b₂ : ℝ) - 1) ^ 2 ∧
      (B : ℝ) ≤ (1 / 4 : ℝ) * max a₂ b₂ * ((max a₂ b₂ : ℝ) - 1) ^ 2 := by
  have ha₂ : 4 ≤ a₂ := h.four_le_a₂ hBA
  exact le_quarter_of_four_mul_le (h.four_mul_le_max_of_le hBA) (by omega)

/-- When $A + a_2 \le B - b_2$, rearranging a three-close factorization of $N$ as
$(B - b_2)(A + a_2) = (B - b_1)(A + a_1) = B A$ yields a three-close factorization with base
factors $B - b_2$ and $A + a_2$. -/
theorem IsThreeCloseFactorization.swap_of_add_le_sub {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) (hcase1 : A + a₂ ≤ B - b₂) :
    IsThreeCloseFactorization N (B - b₂) (A + a₂) (b₂ - b₁) b₂ (a₂ - a₁) a₂ := by
  rcases isThreeCloseFactorization_iff_nat.1 h with
    ⟨hN, hA, _, ha₁, ha₁₂, hb₁, hb₁₂, hMul, hMul₁, hMul₂⟩
  have hBsub : 0 < B - b₂ := Nat.lt_of_lt_of_le (Nat.add_pos_left hA a₂) hcase1
  have hb₂B : b₂ < B := Nat.lt_of_sub_pos hBsub
  rw [isThreeCloseFactorization_iff_nat]
  refine ⟨hN, hBsub, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · rw [hMul₂, mul_comm]
  · have h1 : (B - b₂) + (b₂ - b₁) = B - b₁ := by omega
    have h2 : (A + a₂) - (a₂ - a₁) = A + a₁ := by omega
    rw [h1, h2, hMul₁, mul_comm]
  · have h1 : (B - b₂) + b₂ = B := by omega
    have h2 : (A + a₂) - a₂ = A := by omega
    rw [h1, h2, hMul, mul_comm]

/-- For any three close factorizations satisfying $A + a_2 \le B - b_2$, we have
$B - b_2 \le \frac{1}{4} b_2 (b_2 - 3)(b_2 + 1)$. -/
theorem IsThreeCloseFactorization.sub_b₂_le_quarter_of_add_le_sub {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) (hcase1 : A + a₂ ≤ B - b₂) :
    (B : ℝ) - b₂ ≤ (1 / 4 : ℝ) * b₂ * ((b₂ : ℝ) - 3) * (b₂ + 1) := by
  have hb₂B : b₂ < B := h.b₂_lt_B
  have hswap := h.swap_of_add_le_sub hcase1
  have hA' := hswap.A_le_quarter_of_le hcase1
  have hcast : ((B - b₂ : ℕ) : ℝ) = (B : ℝ) - b₂ := by
    have hz : ((B - b₂ : ℕ) : ℤ) = (B : ℤ) - b₂ := by zify [hb₂B.le]
    exact_mod_cast hz
  rwa [hcast] at hA'

private lemma four_mul_le_max_of_add_le_sub {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) (hcase1 : A + a₂ ≤ B - b₂) :
    4 * A ≤ max a₂ b₂ * (max a₂ b₂ - 1) ^ 2 ∧ 4 * B ≤ max a₂ b₂ * (max a₂ b₂ - 1) ^ 2 := by
  have hb₂B : b₂ < B := h.b₂_lt_B
  have hswap := h.swap_of_add_le_sub hcase1
  have hb₂4 : 4 ≤ b₂ := hswap.four_le_a₂ hcase1
  have h4sub : 4 * ((B - b₂ : ℕ) : ℤ) ≤ b₂ * ((b₂ : ℤ) - 3) * (b₂ + 1) :=
    hswap.four_mul_A_le hcase1
  have h4B_z : 4 * (B : ℤ) ≤ b₂ * ((b₂ : ℤ) - 1) ^ 2 := by
    have hz : ((B - b₂ : ℕ) : ℤ) = (B : ℤ) - b₂ := by zify [hb₂B.le]
    rw [hz] at h4sub
    linarith
  set m : ℕ := max a₂ b₂
  have hm : b₂ ≤ m := le_max_right a₂ b₂
  have h4B_m : 4 * (B : ℤ) ≤ (m : ℤ) * ((m : ℤ) - 1) ^ 2 := by
    have hm_le : (b₂ : ℤ) * ((b₂ : ℤ) - 1) ^ 2 ≤ (m : ℤ) * ((m : ℤ) - 1) ^ 2 := by
      have h1 : (0 : ℤ) ≤ b₂ := by omega
      have h2 : (0 : ℤ) ≤ (b₂ : ℤ) - 1 := by omega
      have h3 : (b₂ : ℤ) ≤ m := by exact_mod_cast hm
      gcongr
    exact h4B_z.trans hm_le
  have h4B_nat : 4 * B ≤ m * (m - 1) ^ 2 := by
    zify [show 1 ≤ m by omega]
    exact h4B_m
  have hAB : A ≤ B := by omega
  exact ⟨by omega, h4B_nat⟩

/-- For any three close factorizations satisfying $A + a_2 \le B - b_2$, we have
$A, B \le \frac{1}{4}\max(a_2, b_2)(\max(a_2, b_2) - 1)^2$. -/
theorem IsThreeCloseFactorization.le_quarter_max_of_add_le_sub {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) (hcase1 : A + a₂ ≤ B - b₂) :
    (A : ℝ) ≤ (1 / 4 : ℝ) * max a₂ b₂ * ((max a₂ b₂ : ℝ) - 1) ^ 2 ∧
      (B : ℝ) ≤ (1 / 4 : ℝ) * max a₂ b₂ * ((max a₂ b₂ : ℝ) - 1) ^ 2 := by
  have hswap := h.swap_of_add_le_sub hcase1
  have hb₂4 : 4 ≤ b₂ := hswap.four_le_a₂ hcase1
  exact le_quarter_of_four_mul_le (four_mul_le_max_of_add_le_sub h hcase1) (by omega)

/-- For any three close factorizations with $A < B$ and $B - b_2 < A + a_2$, both $(A, B)$ and
$(B - b_2, A + a_2)$ straddle $\sqrt{N}$, and $B - A < a_2 + b_2$. -/
theorem IsThreeCloseFactorization.sqrt_bounds_of_lt_of_sub_lt_add {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂)
    (hAB : A < B) (hcase2 : B - b₂ < A + a₂) :
    (A : ℝ) < Real.sqrt N ∧ Real.sqrt N < B ∧
      (B : ℝ) - b₂ < Real.sqrt N ∧ Real.sqrt N < A + a₂ ∧ B - A < a₂ + b₂ := by
  have hb₂B : b₂ < B := h.b₂_lt_B
  rcases isThreeCloseFactorization_iff_nat.1 h with
    ⟨_, hA, hB, _, _, _, _, hMul, _, hMul₂⟩
  have hApos : (0 : ℝ) < A := by exact_mod_cast hA
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hABr : (A : ℝ) < B := by exact_mod_cast hAB
  have hN_r : (N : ℝ) = (A : ℝ) * B := by exact_mod_cast hMul
  have hlt1 : (A : ℝ) < Real.sqrt N :=
    Real.lt_sqrt_of_sq_lt (by rw [hN_r]; nlinarith)
  have hlt2 : Real.sqrt N < B :=
    (Real.sqrt_lt' hBpos).2 (by rw [hN_r]; nlinarith)
  have hN₂_r : (N : ℝ) = ((A : ℝ) + a₂) * ((B : ℝ) - b₂) := by
    have hz : (N : ℤ) = ((A : ℤ) + a₂) * ((B : ℤ) - b₂) := by
      zify [hb₂B.le] at hMul₂
      exact hMul₂
    exact_mod_cast hz
  have hsub_pos : (0 : ℝ) < (B : ℝ) - b₂ := by
    have : 0 < B - b₂ := by omega
    have hz : (0 : ℤ) < (B : ℤ) - b₂ := by zify [hb₂B.le] at this; exact this
    exact_mod_cast hz
  have hadd_pos : (0 : ℝ) < (A : ℝ) + a₂ := by positivity
  have hcase2_r : (B : ℝ) - b₂ < (A : ℝ) + a₂ := by
    have hz : (B : ℤ) - b₂ < (A : ℤ) + a₂ := by
      zify [hb₂B.le] at hcase2
      exact hcase2
    exact_mod_cast hz
  have hlt3 : (B : ℝ) - b₂ < Real.sqrt N :=
    Real.lt_sqrt_of_sq_lt (by rw [hN₂_r]; nlinarith)
  have hlt4 : Real.sqrt N < (A : ℝ) + a₂ :=
    (Real.sqrt_lt' hadd_pos).2 (by rw [hN₂_r]; nlinarith)
  exact ⟨hlt1, hlt2, hlt3, hlt4, by omega⟩

/-- For any three close factorizations with $A < B$ and $B - b_2 < A + a_2$, we have
$\lfloor 2\sqrt{A} \rfloor \le \lfloor 2 (A B)^{1/4} \rfloor \le
\max(B - A, (a_2 + b_2) - (B - A))$. -/
theorem IsThreeCloseFactorization.floor_two_sqrt_le_max_of_lt_of_sub_lt_add
    {N A B a₁ a₂ b₁ b₂ : ℕ} (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂)
    (hAB : A < B) (hcase2 : B - b₂ < A + a₂) :
    ⌊2 * Real.sqrt A⌋₊ ≤ ⌊2 * ((A * B : ℕ) : ℝ) ^ (1 / 4 : ℝ)⌋₊ ∧
      ⌊2 * ((A * B : ℕ) : ℝ) ^ (1 / 4 : ℝ)⌋₊ ≤ max (B - A) ((a₂ + b₂) - (B - A)) := by
  have hb₁B : b₁ < B := h.b₁_lt_B
  have hb₂B : b₂ < B := h.b₂_lt_B
  rcases isThreeCloseFactorization_iff_nat.1 h with
    ⟨_, hA, hB, ha₁, ha₁₂, hb₁, hb₁₂, hMul, hMul₁, hMul₂⟩
  have hA0 : (0 : ℝ) ≤ A := by positivity
  have hsqrt_le : 2 * Real.sqrt A ≤ 2 * ((A * B : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
    have hAsq : (A : ℝ) ^ 2 ≤ ((A * B : ℕ) : ℝ) := by
      have : A * A ≤ A * B := Nat.mul_le_mul_left A hAB.le
      have hr : ((A * A : ℕ) : ℝ) ≤ ((A * B : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hr ⊢
      nlinarith
    have hq : Real.sqrt A = ((A : ℝ) ^ 2) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (A : ℝ) 2, ← Real.rpow_mul hA0]
      norm_num
    rw [hq]
    have hr := Real.rpow_le_rpow (by positivity) hAsq (by norm_num : (0 : ℝ) ≤ 1 / 4)
    linarith
  have hfloor1 : ⌊2 * Real.sqrt A⌋₊ ≤ ⌊2 * ((A * B : ℕ) : ℝ) ^ (1 / 4 : ℝ)⌋₊ :=
    Nat.floor_mono hsqrt_le
  have hlat := floor_two_mul_rpow_quarter_le_max_abs_sub_nat
    (N := A * B) (x₁ := A) (y₁ := B) (x₂ := A + a₁) (y₂ := B - b₁)
    (x₃ := A + a₂) (y₃ := B - b₂) (Nat.mul_pos hA hB) hA (by omega) (by omega)
    rfl (hMul.symm.trans hMul₁).symm (hMul.symm.trans hMul₂).symm
  have ht1 : ((A : ℤ) - B).natAbs = B - A := by
    have hz : (A : ℤ) - B = -((B - A : ℕ) : ℤ) := by
      zify [hAB.le]
      ring
    rw [hz, Int.natAbs_neg, Int.natAbs_natCast]
  have ht3 : (((A + a₂ : ℕ) : ℤ) - ((B - b₂ : ℕ) : ℕ)).natAbs = (a₂ + b₂) - (B - A) := by
    have hlt : B - A ≤ a₂ + b₂ := by omega
    have hz : ((A + a₂ : ℕ) : ℤ) - ((B - b₂ : ℕ) : ℤ) = (((a₂ + b₂) - (B - A) : ℕ) : ℤ) := by
      zify [hAB.le, hb₂B.le, hlt]
      ring
    rw [hz, Int.natAbs_natCast]
  have ht2 : (((A + a₁ : ℕ) : ℤ) - ((B - b₁ : ℕ) : ℕ)).natAbs ≤
      max (B - A) ((a₂ + b₂) - (B - A)) := by
    by_cases hcmp : B - A ≤ a₁ + b₁
    · have hz : ((A + a₁ : ℕ) : ℤ) - ((B - b₁ : ℕ) : ℤ) =
          (((a₁ + b₁) - (B - A) : ℕ) : ℤ) := by
        zify [hAB.le, hb₁B.le, hcmp]
        ring
      rw [hz, Int.natAbs_natCast]
      have : (a₁ + b₁) - (B - A) ≤ (a₂ + b₂) - (B - A) := by omega
      exact this.trans (le_max_right _ _)
    · have hlt : a₁ + b₁ ≤ B - A := by omega
      have hz : ((A + a₁ : ℕ) : ℤ) - ((B - b₁ : ℕ) : ℤ) =
          -((((B - A) - (a₁ + b₁) : ℕ) : ℤ)) := by
        zify [hAB.le, hb₁B.le, hlt]
        ring
      rw [hz, Int.natAbs_neg, Int.natAbs_natCast]
      have : (B - A) - (a₁ + b₁) ≤ B - A := by omega
      exact this.trans (le_max_left _ _)
  have hmax_le : max (max ((A : ℤ) - B).natAbs (((A + a₁ : ℕ) : ℤ) - ((B - b₁ : ℕ) : ℕ)).natAbs)
      (((A + a₂ : ℕ) : ℤ) - ((B - b₂ : ℕ) : ℕ)).natAbs ≤
      max (B - A) ((a₂ + b₂) - (B - A)) := by
    rw [ht1, ht3]
    exact max_le (max_le (le_max_left _ _) ht2) (le_max_right _ _)
  exact ⟨hfloor1, hlat.trans hmax_le⟩

/-- For any three close factorizations with $A < B$ and $B - b_2 < A + a_2$, we have
$A \le \max(a_2, b_2)^2 - 1$, $B < A + a_2 + b_2$, and
$B \le \max(a_2, b_2)^2 + 2\max(a_2, b_2) - 2$. -/
theorem IsThreeCloseFactorization.A_le_max_sq_sub_one_of_lt_of_sub_lt_add
    {N A B a₁ a₂ b₁ b₂ : ℕ} (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂)
    (hAB : A < B) (hcase2 : B - b₂ < A + a₂) :
    A ≤ max a₂ b₂ ^ 2 - 1 ∧ B < A + a₂ + b₂ ∧ B ≤ max a₂ b₂ ^ 2 + 2 * max a₂ b₂ - 2 := by
  have hb₂B : b₂ < B := h.b₂_lt_B
  have ⟨hfl1, hfl2⟩ := h.floor_two_sqrt_le_max_of_lt_of_sub_lt_add hAB hcase2
  have hflA : ⌊2 * Real.sqrt A⌋₊ ≤ max (B - A) ((a₂ + b₂) - (B - A)) := hfl1.trans hfl2
  have hgap : B - A < a₂ + b₂ := (h.sqrt_bounds_of_lt_of_sub_lt_add hAB hcase2).2.2.2.2
  have hBA_pos : 0 < B - A := by omega
  have hmax_le : max (B - A) ((a₂ + b₂) - (B - A)) ≤ 2 * max a₂ b₂ - 1 := by omega
  have hm_pos : 1 ≤ max a₂ b₂ := by
    rcases h with ⟨_, _, _, ha₁, ha₁₂, _, _, _, _, _⟩
    omega
  have hfl_lt : ⌊2 * Real.sqrt A⌋₊ < 2 * max a₂ b₂ := by omega
  have hlt_r : 2 * Real.sqrt A < ((2 * max a₂ b₂ : ℕ) : ℝ) :=
    (Nat.floor_lt (by positivity)).1 hfl_lt
  have hsqrt_lt : Real.sqrt A < (max a₂ b₂ : ℝ) := by
    push_cast at hlt_r
    linarith
  have hm_rpos : (0 : ℝ) < (max a₂ b₂ : ℝ) := by
    rw [← Nat.cast_max]
    exact_mod_cast hm_pos
  have hA_lt_sq : (A : ℝ) < ((max a₂ b₂ : ℕ) : ℝ) ^ 2 := by
    rw [Nat.cast_max]
    exact (Real.sqrt_lt' hm_rpos).1 hsqrt_lt
  have hA_lt_nat : A < max a₂ b₂ ^ 2 := by exact_mod_cast hA_lt_sq
  have hA_le : A ≤ max a₂ b₂ ^ 2 - 1 := by omega
  have hB_lt : B < A + a₂ + b₂ := by omega
  have hsum : a₂ + b₂ ≤ 2 * max a₂ b₂ := by omega
  have hB_le : B ≤ max a₂ b₂ ^ 2 + 2 * max a₂ b₂ - 2 := by omega
  exact ⟨hA_le, hB_lt, hB_le⟩

/-- For any three close factorizations satisfying $7 \le \max(a_2, b_2)$, both base factors satisfy
$A, B \le \frac{1}{4}\max(a_2, b_2)(\max(a_2, b_2) - 1)^2$. -/
theorem IsThreeCloseFactorization.le_quarter_max_of_seven_le {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) (hmax : 7 ≤ max a₂ b₂) :
    (A : ℝ) ≤ (1 / 4 : ℝ) * max a₂ b₂ * ((max a₂ b₂ : ℝ) - 1) ^ 2 ∧
      (B : ℝ) ≤ (1 / 4 : ℝ) * max a₂ b₂ * ((max a₂ b₂ : ℝ) - 1) ^ 2 := by
  rcases le_or_gt B A with hBA | hAB
  · exact h.le_quarter_max_of_le hBA
  · by_cases hcase1 : A + a₂ ≤ B - b₂
    · exact h.le_quarter_max_of_add_le_sub hcase1
    · push Not at hcase1
      have ⟨_, _, hB_le⟩ := h.A_le_max_sq_sub_one_of_lt_of_sub_lt_add hAB hcase1
      set m : ℕ := max a₂ b₂
      have hm7 : (7 : ℤ) ≤ m := by exact_mod_cast hmax
      have h4B_z : 4 * (B : ℤ) ≤ 4 * ((m : ℤ) ^ 2 + 2 * m - 2) := by
        zify [show 2 ≤ m ^ 2 + 2 * m by nlinarith] at hB_le
        linarith
      have hpoly : 4 * ((m : ℤ) ^ 2 + 2 * m - 2) ≤ (m : ℤ) * ((m : ℤ) - 1) ^ 2 := by
        have hdiff : (m : ℤ) * ((m : ℤ) - 1) ^ 2 - 4 * ((m : ℤ) ^ 2 + 2 * m - 2) =
            (m : ℤ) * ((m : ℤ) - 7) * ((m : ℤ) + 1) + 8 := by ring
        have hpos : 0 ≤ (m : ℤ) * ((m : ℤ) - 7) * ((m : ℤ) + 1) + 8 := by nlinarith
        linarith
      have h4B_nat : 4 * B ≤ m * (m - 1) ^ 2 := by
        zify [show 1 ≤ m by omega]
        exact h4B_z.trans hpoly
      have h4A_nat : 4 * A ≤ m * (m - 1) ^ 2 := by omega
      exact le_quarter_of_four_mul_le ⟨h4A_nat, h4B_nat⟩ (by omega)

/-! ### Fine Analysis of Center-Straddling Cases and the $\max(a_2, b_2) \ge 5$ Bound -/

private lemma mul_sub_three_mul_add_one_lt_of_lt {x y : ℕ} (hx : 4 ≤ x) (hxy : x < y) :
    (x : ℝ) * ((x : ℝ) - 3) * ((x : ℝ) + 1) < (y : ℝ) * ((y : ℝ) - 3) * ((y : ℝ) + 1) := by
  have hxr : (4 : ℝ) ≤ x := by exact_mod_cast hx
  have hxyr : (x : ℝ) < y := by exact_mod_cast hxy
  have h1 : (0 : ℝ) < x := by linarith
  have h2 : (0 : ℝ) < (x : ℝ) - 3 := by linarith
  have h3 : (0 : ℝ) < (x : ℝ) + 1 := by linarith
  gcongr

private lemma add_a₁_lt_sub_b₂_of_lt_sub_b₁ {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) (hsub1 : A + a₂ < B - b₁) :
    A + a₁ < B - b₂ := by
  have hb₂B : b₂ < B := h.b₂_lt_B
  rcases isThreeCloseFactorization_iff_nat.1 h with ⟨_, hA, _, ha₁, _, _, _, _, hMul₁, hMul₂⟩
  by_contra hle
  push Not at hle
  have h1 : (A + a₂) * (B - b₂) < (B - b₁) * (A + a₁) := by nlinarith
  linarith

/-- For any three close factorizations satisfying $B - b_2 < A + a_2 < B - b_1$, we have
$A + a_2 < \frac{1}{4} b_2 (b_2 - 3)(b_2 + 1)$. -/
theorem IsThreeCloseFactorization.add_a₂_lt_quarter_b₂_of_lt_sub_b₁ {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂)
    (hcase2 : B - b₂ < A + a₂) (hsub1 : A + a₂ < B - b₁) :
    (A : ℝ) + a₂ < (1 / 4 : ℝ) * b₂ * ((b₂ : ℝ) - 3) * (b₂ + 1) := by
  have hb₁B : b₁ < B := h.b₁_lt_B
  have hb₂B : b₂ < B := h.b₂_lt_B
  have hlt1 : A + a₁ < B - b₂ := add_a₁_lt_sub_b₂_of_lt_sub_b₁ h hsub1
  rcases isThreeCloseFactorization_iff_nat.1 h with
    ⟨hN, hA, hB, ha₁, ha₁₂, hb₁, hb₁₂, hMul, hMul₁, hMul₂⟩
  have hcf' : IsThreeCloseFactorization N (A + a₂) (B - b₂)
      ((B - b₁) - (A + a₂)) (B - (A + a₂))
      ((B - b₂) - (A + a₁)) ((B - b₂) - A) := by
    rw [isThreeCloseFactorization_iff_nat]
    refine ⟨hN, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · exact hMul₂
    · have h1 : (A + a₂) + ((B - b₁) - (A + a₂)) = B - b₁ := by omega
      have h2 : (B - b₂) - ((B - b₂) - (A + a₁)) = A + a₁ := by omega
      rw [h1, h2, mul_comm, hMul₁]
    · have h1 : (A + a₂) + (B - (A + a₂)) = B := by omega
      have h2 : (B - b₂) - ((B - b₂) - A) = A := by omega
      rw [h1, h2, mul_comm, hMul]
  have hle' : B - b₂ ≤ A + a₂ := hcase2.le
  have ha₂'4 : 4 ≤ B - (A + a₂) := hcf'.four_le_a₂ hle'
  have ha₂'_lt : B - (A + a₂) < b₂ := by omega
  have hbound := hcf'.A_le_quarter_of_le hle'
  have hmono := mul_sub_three_mul_add_one_lt_of_lt ha₂'4 ha₂'_lt
  push_cast at hbound
  linarith

/-- For any three close factorizations satisfying $B - b_2 < A + a_2 < B - b_1$, we have
$B < \frac{1}{4} b_2 (b_2 - 1)^2$. -/
theorem IsThreeCloseFactorization.B_lt_quarter_b₂_of_lt_sub_b₁ {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂)
    (hcase2 : B - b₂ < A + a₂) (hsub1 : A + a₂ < B - b₁) :
    (B : ℝ) < (1 / 4 : ℝ) * b₂ * ((b₂ : ℝ) - 1) ^ 2 := by
  have hb₂B : b₂ < B := h.b₂_lt_B
  have hAadd := h.add_a₂_lt_quarter_b₂_of_lt_sub_b₁ hcase2 hsub1
  have hB_lt : (B : ℝ) < (A : ℝ) + a₂ + b₂ := by
    have : B < A + a₂ + b₂ := by omega
    exact_mod_cast this
  have hid : (1 / 4 : ℝ) * b₂ * ((b₂ : ℝ) - 3) * (b₂ + 1) + b₂ =
      (1 / 4 : ℝ) * b₂ * ((b₂ : ℝ) - 1) ^ 2 := by ring
  linarith

private lemma sub_b₂_lt_add_a₁_of_sub_b₁_lt {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) (hsub2a : B - b₁ < A + a₂) :
    B - b₂ < A + a₁ := by
  have hb₂B : b₂ < B := h.b₂_lt_B
  rcases isThreeCloseFactorization_iff_nat.1 h with ⟨_, hA, _, ha₁, _, _, _, _, hMul₁, hMul₂⟩
  by_contra hle
  push Not at hle
  have h1 : (A + a₁) * (B - b₁) < (A + a₂) * (B - b₂) := by nlinarith
  linarith

private lemma B_lt_quarter_b₂_sq_add_of_sub_b₁_lt {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂)
    (hcase2 : B - b₂ < A + a₂) (hsub2a : B - b₁ < A + a₂) (hsub2b : A + a₂ < B) :
    (B : ℝ) < (b₂ : ℝ) ^ 2 / 4 + b₂ := by
  have hb₁B : b₁ < B := h.b₁_lt_B
  have hb₂B : b₂ < B := h.b₂_lt_B
  have hlt1 : B - b₂ < A + a₁ := sub_b₂_lt_add_a₁_of_sub_b₁_lt h hsub2a
  rcases isThreeCloseFactorization_iff_nat.1 h with
    ⟨hN, hA, hB, ha₁, ha₁₂, hb₁, hb₁₂, hMul, hMul₁, hMul₂⟩
  set c : ℕ := a₂ + b₂ + A - B
  have hcf' : IsThreeCloseFactorization N (B - b₂) (A + a₂) (b₂ - b₁) c (a₂ - a₁) c := by
    rw [isThreeCloseFactorization_iff_nat]
    refine ⟨hN, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · rw [mul_comm, hMul₂]
    · have h1 : (B - b₂) + (b₂ - b₁) = B - b₁ := by omega
      have h2 : (A + a₂) - (a₂ - a₁) = A + a₁ := by omega
      rw [h1, h2, mul_comm, hMul₁]
    · have h1 : (B - b₂) + c = A + a₂ := by omega
      have h2 : (A + a₂) - c = B - b₂ := by omega
      rw [h1, h2, hMul₂]
  have hfl := hcf'.floor_two_sqrt_le_max_of_lt_of_sub_lt_add hcase2 (by omega)
  have hfl1 : ⌊2 * Real.sqrt (B - b₂ : ℕ)⌋₊ ≤
      max ((A + a₂) - (B - b₂)) ((c + c) - ((A + a₂) - (B - b₂))) := hfl.1.trans hfl.2
  have hmax_eq : max ((A + a₂) - (B - b₂)) ((c + c) - ((A + a₂) - (B - b₂))) = c := by omega
  have hfl_lt : ⌊2 * Real.sqrt (B - b₂ : ℕ)⌋₊ < b₂ := by omega
  have hlt_r : 2 * Real.sqrt (B - b₂ : ℕ) < (b₂ : ℝ) :=
    (Nat.floor_lt (by positivity)).1 hfl_lt
  have hsq : (2 * Real.sqrt (B - b₂ : ℕ)) ^ 2 < (b₂ : ℝ) ^ 2 := by
    have h0 : 0 ≤ 2 * Real.sqrt (B - b₂ : ℕ) := by positivity
    nlinarith
  have hsub_nonneg : (0 : ℝ) ≤ (B - b₂ : ℕ) := by positivity
  have hsq_eq : (2 * Real.sqrt (B - b₂ : ℕ)) ^ 2 = 4 * ((B - b₂ : ℕ) : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hsub_nonneg]
    ring
  have hsub_r : ((B - b₂ : ℕ) : ℝ) = (B : ℝ) - b₂ := by
    have hz : ((B - b₂ : ℕ) : ℤ) = (B : ℤ) - b₂ := by zify [hb₂B.le]
    exact_mod_cast hz
  linarith

/-- For any three close factorizations satisfying $B - b_2 < A + a_2$, $B - b_1 < A + a_2$, and
$A + a_2 < B$, we have $B < \frac{(b_2 + 1)^2}{4} + b_2$. -/
theorem IsThreeCloseFactorization.B_lt_quarter_sq_add_of_sub_b₁_lt {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂)
    (hcase2 : B - b₂ < A + a₂) (hsub2a : B - b₁ < A + a₂) (hsub2b : A + a₂ < B) :
    (B : ℝ) < ((b₂ : ℝ) + 1) ^ 2 / 4 + b₂ := by
  have hB := B_lt_quarter_b₂_sq_add_of_sub_b₁_lt h hcase2 hsub2a hsub2b
  have hb₂0 : (0 : ℝ) ≤ b₂ := by positivity
  nlinarith

/-- For any three close factorizations satisfying $A < B \le A + a_2$ and $A + a_1 < B$, we have
$A \le \frac{(a_2 + 1)^2}{4}$ and $B \le \frac{(a_2 + 1)^2}{4} + a_2$. -/
theorem IsThreeCloseFactorization.B_le_quarter_sq_add_of_le_add_of_lt {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂)
    (hAB : A < B) (hsub3 : B ≤ A + a₂) (hlt : A + a₁ < B) :
    (A : ℝ) ≤ ((a₂ : ℝ) + 1) ^ 2 / 4 ∧ (B : ℝ) ≤ ((a₂ : ℝ) + 1) ^ 2 / 4 + a₂ := by
  have hb₁B : b₁ < B := h.b₁_lt_B
  rcases isThreeCloseFactorization_iff_nat.1 h with
    ⟨hN, hA, hB, ha₁, _, hb₁, _, hMul, hMul₁, _⟩
  have hb₁_lt : b₁ < B - A := by
    by_contra hle
    push Not at hle
    have h1 : B - b₁ ≤ A := by omega
    have h2 : (A + a₁) * (B - b₁) < B * A := by nlinarith
    linarith
  have hcf' : IsThreeCloseFactorization N A B a₁ (B - A) b₁ (B - A) := by
    rw [isThreeCloseFactorization_iff_nat]
    refine ⟨hN, hA, hB, ha₁, by omega, hb₁, hb₁_lt, hMul, hMul₁, ?_⟩
    have h1 : A + (B - A) = B := by omega
    have h2 : B - (B - A) = A := by omega
    rw [h1, h2, mul_comm, hMul]
  have hfl := hcf'.floor_two_sqrt_le_max_of_lt_of_sub_lt_add hAB (by omega)
  have hfl1 : ⌊2 * Real.sqrt A⌋₊ ≤ max (B - A) (((B - A) + (B - A)) - (B - A)) :=
    hfl.1.trans hfl.2
  have hfl_lt : ⌊2 * Real.sqrt A⌋₊ < a₂ + 1 := by omega
  have hlt_r : 2 * Real.sqrt A < ((a₂ + 1 : ℕ) : ℝ) :=
    (Nat.floor_lt (by positivity)).1 hfl_lt
  have hsq : (2 * Real.sqrt A) ^ 2 < ((a₂ : ℝ) + 1) ^ 2 := by
    push_cast at hlt_r
    have h0 : 0 ≤ 2 * Real.sqrt A := by positivity
    nlinarith
  have hsq_eq : (2 * Real.sqrt A) ^ 2 = 4 * (A : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hA_le : (A : ℝ) ≤ ((a₂ : ℝ) + 1) ^ 2 / 4 := by linarith
  have hB_r : (B : ℝ) ≤ (A : ℝ) + a₂ := by exact_mod_cast hsub3
  exact ⟨hA_le, by linarith⟩

private lemma four_mul_B_le_of_lt_add_a₁ {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂)
    (hAB : A < B) (hgt : B < A + a₁) :
    4 ≤ A + a₂ - B ∧
      4 * (B : ℤ) ≤
        ((A + a₂ - B : ℕ) : ℤ) * (((A + a₂ - B : ℕ) : ℤ) - 3) *
          (((A + a₂ - B : ℕ) : ℤ) + 1) := by
  have hb₁B : b₁ < B := h.b₁_lt_B
  have hb₂B : b₂ < B := h.b₂_lt_B
  rcases isThreeCloseFactorization_iff_nat.1 h with
    ⟨hN, hA, hB, _, ha₁₂, _, hb₁₂, hMul, hMul₁, hMul₂⟩
  have hBsub1 : B - b₁ < A := by
    by_contra hle
    push Not at hle
    have h1 : B * A < (A + a₁) * (B - b₁) := by nlinarith only [hgt, hle, hA]
    linarith
  have hcf' : IsThreeCloseFactorization N B A
      (A + a₁ - B) (A + a₂ - B) (A - (B - b₁)) (A - (B - b₂)) := by
    rw [isThreeCloseFactorization_iff_nat]
    refine ⟨hN, hB, hA, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · rw [mul_comm, hMul]
    · have h1 : B + (A + a₁ - B) = A + a₁ := by omega
      have h2 : A - (A - (B - b₁)) = B - b₁ := by omega
      rw [h1, h2, hMul₁]
    · have h1 : B + (A + a₂ - B) = A + a₂ := by omega
      have h2 : A - (A - (B - b₂)) = B - b₂ := by omega
      rw [h1, h2, hMul₂]
  exact ⟨hcf'.four_le_a₂ hAB.le, hcf'.four_mul_A_le hAB.le⟩

private lemma four_mul_B_le_of_add_a₁_eq {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) (heq : A + a₁ = B) :
    b₂ < a₂ ∧ B ≤ (a₂ - 1) ^ 2 := by
  have hb₂B : b₂ < B := h.b₂_lt_B
  rcases isThreeCloseFactorization_iff_nat.1 h with
    ⟨_, hA, _, ha₁, _, _, hb₁₂, hMul, hMul₁, hMul₂⟩
  have hb₁_eq : b₁ = a₁ := by
    have h1 : B * (B - b₁) = B * A := by
      calc
        B * (B - b₁) = (A + a₁) * (B - b₁) := by rw [heq]
        _ = N := hMul₁.symm
        _ = A * B := hMul
        _ = B * A := mul_comm A B
    have h2 : B - b₁ = A := Nat.eq_of_mul_eq_mul_left (by omega) h1
    omega
  have hBz : (B : ℤ) = A + a₁ := by exact_mod_cast heq.symm
  have hprod_z : ((a₂ : ℤ) - b₂) * A = a₂ * ((b₂ : ℤ) - a₁) := by
    have hnat : A * (A + a₁) = (A + a₂) * (B - b₂) := by rw [heq, ← hMul, hMul₂]
    zify [hb₂B.le] at hnat
    rw [hBz] at hnat
    linarith
  have hb₂_lt : b₂ < a₂ := by
    have hpos : (0 : ℤ) < a₂ * ((b₂ : ℤ) - a₁) := by
      have ha₂pos : (0 : ℤ) < a₂ := by omega
      have hbdiff : (0 : ℤ) < (b₂ : ℤ) - a₁ := by omega
      exact mul_pos ha₂pos hbdiff
    have hAz : (0 : ℤ) < A := by exact_mod_cast hA
    have : 0 < (a₂ : ℤ) - b₂ := by nlinarith
    omega
  have hB_eq_z : ((a₂ : ℤ) - b₂) * B = b₂ * ((a₂ : ℤ) - a₁) := by
    calc
      ((a₂ : ℤ) - b₂) * B = ((a₂ : ℤ) - b₂) * (A + a₁) := by rw [hBz]
      _ = ((a₂ : ℤ) - b₂) * A + ((a₂ : ℤ) - b₂) * a₁ := by ring
      _ = a₂ * ((b₂ : ℤ) - a₁) + ((a₂ : ℤ) - b₂) * a₁ := by rw [hprod_z]
      _ = b₂ * ((a₂ : ℤ) - a₁) := by ring
  have hB_le_sq : B ≤ (a₂ - 1) ^ 2 := by
    have hle_z : (B : ℤ) ≤ ((a₂ : ℤ) - 1) ^ 2 := by
      have h1 : 1 ≤ (a₂ : ℤ) - b₂ := by omega
      have hBz0 : (0 : ℤ) ≤ B := by positivity
      have h2 : (B : ℤ) ≤ ((a₂ : ℤ) - b₂) * B := by nlinarith
      have h3 : (b₂ : ℤ) ≤ a₂ - 1 := by omega
      have h4 : (a₂ : ℤ) - a₁ ≤ a₂ - 1 := by omega
      have h5 : (b₂ : ℤ) * ((a₂ : ℤ) - a₁) ≤ ((a₂ : ℤ) - 1) ^ 2 := by nlinarith
      linarith
    zify [show 1 ≤ a₂ by omega]
    exact hle_z
  exact ⟨hb₂_lt, hB_le_sq⟩

private lemma four_mul_B_le_of_le_add_a₂ {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂)
    (hAB : A < B) (hsub3 : B ≤ A + a₂) (hmax : 5 ≤ max a₂ b₂) :
    4 * B ≤ max a₂ b₂ * (max a₂ b₂ - 1) ^ 2 := by
  set m : ℕ := max a₂ b₂
  rcases lt_trichotomy (A + a₁) B with hlt | heq | hgt
  · have hB_r := (h.B_le_quarter_sq_add_of_le_add_of_lt hAB hsub3 hlt).2
    have h4B_z : 4 * (B : ℤ) ≤ ((a₂ : ℤ) + 1) ^ 2 + 4 * a₂ := by
      have hr : 4 * (B : ℝ) ≤ ((a₂ : ℝ) + 1) ^ 2 + 4 * a₂ := by linarith
      exact_mod_cast hr
    have ha₂m : (a₂ : ℤ) ≤ m := by exact_mod_cast le_max_left a₂ b₂
    have ha₂0 : (0 : ℤ) ≤ a₂ := by positivity
    have hm5 : (5 : ℤ) ≤ m := by exact_mod_cast hmax
    have hpoly : ((m : ℤ) + 1) ^ 2 + 4 * m ≤ (m : ℤ) * ((m : ℤ) - 1) ^ 2 := by
      have hdiff : (m : ℤ) * ((m : ℤ) - 1) ^ 2 - (((m : ℤ) + 1) ^ 2 + 4 * m) =
          ((m : ℤ) - 5) * ((m : ℤ) ^ 2 + 2 * m + 5) + 24 := by ring
      have hpos : 0 ≤ ((m : ℤ) - 5) * ((m : ℤ) ^ 2 + 2 * m + 5) + 24 := by nlinarith
      linarith
    have h4B_m : 4 * (B : ℤ) ≤ (m : ℤ) * ((m : ℤ) - 1) ^ 2 := by nlinarith
    zify [show 1 ≤ m by omega]
    exact h4B_m
  · obtain ⟨hb₂_lt, hB_le_sq⟩ := four_mul_B_le_of_add_a₁_eq h heq
    have hm_eq : m = a₂ := max_eq_left hb₂_lt.le
    rw [hm_eq]
    have ha₂4 : 4 ≤ a₂ := by omega
    calc
      4 * B ≤ 4 * (a₂ - 1) ^ 2 := Nat.mul_le_mul_left 4 hB_le_sq
      _ ≤ a₂ * (a₂ - 1) ^ 2 := Nat.mul_le_mul_right _ ha₂4
  · obtain ⟨ha₂'4, h4B⟩ := four_mul_B_le_of_lt_add_a₁ h hAB hgt
    set a₂' : ℕ := A + a₂ - B
    have ha₂'_lt : a₂' < m := by
      have : a₂' < a₂ := by omega
      have : a₂ ≤ m := le_max_left a₂ b₂
      omega
    have h4B_z : 4 * (B : ℤ) ≤ (m : ℤ) * ((m : ℤ) - 1) ^ 2 := by
      have hlt_z : (a₂' : ℤ) * ((a₂' : ℤ) - 3) * (a₂' + 1) <
          (m : ℤ) * ((m : ℤ) - 3) * (m + 1) := by
        exact_mod_cast mul_sub_three_mul_add_one_lt_of_lt ha₂'4 ha₂'_lt
      have hm_le : (m : ℤ) * ((m : ℤ) - 3) * (m + 1) ≤ (m : ℤ) * ((m : ℤ) - 1) ^ 2 := by
        have hm0 : (0 : ℤ) ≤ m := by positivity
        nlinarith
      linarith
    zify [show 1 ≤ m by omega]
    exact h4B_z

/-- For any three close factorizations satisfying $A < B$ and $B - b_1 = A + a_2$, we have
$B - b_2 = A + a_1$, $a_2 < b_2$, $(b_2 - a_2) A = a_1 a_2$, and $(b_2 - a_2) B = b_1 b_2$. -/
theorem IsThreeCloseFactorization.sub_b₂_eq_and_mul_eq_of_sub_b₁_eq {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂)
    (hAB : A < B) (hsub4 : B - b₁ = A + a₂) :
    B - b₂ = A + a₁ ∧ a₂ < b₂ ∧ (b₂ - a₂) * A = a₁ * a₂ ∧ (b₂ - a₂) * B = b₁ * b₂ := by
  have hb₂B : b₂ < B := h.b₂_lt_B
  rcases isThreeCloseFactorization_iff_nat.1 h with
    ⟨_, hA, hB, ha₁, ha₁₂, hb₁, _, hMul, hMul₁, hMul₂⟩
  have hsub2 : B - b₂ = A + a₁ := by
    have hmul : (A + a₂) * (B - b₂) = (A + a₂) * (A + a₁) := by
      calc
        (A + a₂) * (B - b₂) = N := hMul₂.symm
        _ = (A + a₁) * (B - b₁) := hMul₁
        _ = (A + a₁) * (A + a₂) := by rw [hsub4]
        _ = (A + a₂) * (A + a₁) := mul_comm _ _
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have hdiff1 : B - A = a₂ + b₁ := by omega
  have hdiff2 : B - A = a₁ + b₂ := by omega
  have heq_mul : (a₂ : ℤ) * B = b₂ * A + a₂ * b₂ := by
    exact_mod_cast closeFactor_mul_eq_add_mul hb₂B (hMul.symm.trans hMul₂)
  have hzA : ((b₂ : ℤ) - a₂) * A = a₁ * a₂ := by
    have hd2 : (B : ℤ) - A = a₁ + b₂ := by
      zify [hAB.le] at hdiff2
      exact hdiff2
    linear_combination -heq_mul + a₂ * hd2
  have ha₂b₂ : a₂ < b₂ := by
    have ha₂pos : 0 < a₂ := by omega
    have hpos : (0 : ℤ) < a₁ * a₂ := by positivity
    have hAz : (0 : ℤ) < A := by exact_mod_cast hA
    have : 0 < (b₂ : ℤ) - a₂ := by nlinarith
    omega
  have hzB : ((b₂ : ℤ) - a₂) * B = b₁ * b₂ := by
    have hd1 : (B : ℤ) - A = a₂ + b₁ := by
      zify [hAB.le] at hdiff1
      exact hdiff1
    linear_combination -heq_mul + b₂ * hd1
  have hA_nat : (b₂ - a₂) * A = a₁ * a₂ := by
    zify [ha₂b₂.le]
    exact hzA
  have hB_nat : (b₂ - a₂) * B = b₁ * b₂ := by
    zify [ha₂b₂.le]
    exact hzB
  exact ⟨hsub2, ha₂b₂, hA_nat, hB_nat⟩

/-- For any three close factorizations satisfying $A < B$, $B - b_1 = A + a_2$, and
$b_2 = a_2 + 1$, we have $A = a_1 a_2$, $b_1 = a_1 + 1$, and $B = (a_1 + 1)(a_2 + 1)$. -/
theorem IsThreeCloseFactorization.eq_mul_and_succ_of_sub_b₁_eq {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂)
    (hAB : A < B) (hsub4 : B - b₁ = A + a₂) (hb₂ : b₂ = a₂ + 1) :
    A = a₁ * a₂ ∧ b₁ = a₁ + 1 ∧ B = (a₁ + 1) * (a₂ + 1) := by
  obtain ⟨hsub2, _, hA_id, hB_id⟩ := h.sub_b₂_eq_and_mul_eq_of_sub_b₁_eq hAB hsub4
  have hb₂B : b₂ < B := h.b₂_lt_B
  have hb₁B : b₁ < B := h.b₁_lt_B
  have hsub1 : b₂ - a₂ = 1 := by omega
  rw [hsub1, one_mul] at hA_id hB_id
  have hb₁_eq : b₁ = a₁ + 1 := by omega
  rw [hb₁_eq, hb₂] at hB_id
  exact ⟨hA_id, hb₁_eq, hB_id⟩

/-- Consecutive-product family of three close factorizations: for any integers $1 \le a_1 < a_2$,
setting $A = a_1 a_2$, $B = (a_1 + 1)(a_2 + 1)$, $b_1 = a_1 + 1$, and $b_2 = a_2 + 1$ yields three
close factorizations of $N = a_1 a_2 (a_1 + 1)(a_2 + 1)$ with $\max(a_2, b_2) = a_2 + 1$. -/
theorem isThreeCloseFactorization_consec_prod {a₁ a₂ : ℕ} (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ < a₂) :
    IsThreeCloseFactorization (a₁ * a₂ * ((a₁ + 1) * (a₂ + 1)))
        (a₁ * a₂) ((a₁ + 1) * (a₂ + 1)) a₁ a₂ (a₁ + 1) (a₂ + 1) ∧
      max a₂ (a₂ + 1) = a₂ + 1 := by
  refine ⟨?_, by omega⟩
  rw [isThreeCloseFactorization_iff_nat]
  have hA : 0 < a₁ * a₂ := Nat.mul_pos ha₁ (by omega)
  have hB : 0 < (a₁ + 1) * (a₂ + 1) := by positivity
  refine ⟨Nat.mul_pos hA hB, hA, hB, ha₁, ha₁₂, by omega, by omega, rfl, ?_, ?_⟩
  · have h1 : (a₁ + 1) * (a₂ + 1) - (a₁ + 1) = (a₁ + 1) * a₂ := by
      rw [mul_add, mul_one, Nat.add_sub_cancel]
    rw [h1]
    ring
  · have h1 : (a₁ + 1) * (a₂ + 1) - (a₂ + 1) = a₁ * (a₂ + 1) := by
      rw [add_mul, one_mul, Nat.add_sub_cancel]
    rw [h1]
    ring

/-- Concrete sharpness witness at $\max(a_2, b_2) = 5$: $240 = 12 \cdot 20 = 15 \cdot 16 =
16 \cdot 15$ with $A = 12$, $B = 20$, $a_1 = 3$, $a_2 = 4$, $b_1 = 4$, $b_2 = 5$, attaining
$B = \frac{1}{4}\max(a_2, b_2)(\max(a_2, b_2) - 1)^2$. -/
theorem isThreeCloseFactorization_240 :
    IsThreeCloseFactorization 240 12 20 3 4 4 5 ∧
      max 4 5 = 5 ∧ (20 : ℝ) = (1 / 4 : ℝ) * 5 * ((5 : ℝ) - 1) ^ 2 := by
  have h := (isThreeCloseFactorization_consec_prod (a₁ := 3) (a₂ := 4) (by decide)
    (by decide)).1
  exact ⟨h, by decide, by norm_num⟩

private lemma four_mul_B_le_of_sub_b₁_eq {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂)
    (hAB : A < B) (hsub4 : B - b₁ = A + a₂) (hmax : 5 ≤ max a₂ b₂) :
    4 * B ≤ max a₂ b₂ * (max a₂ b₂ - 1) ^ 2 := by
  obtain ⟨_, ha₂b₂, _, hB_id⟩ := h.sub_b₂_eq_and_mul_eq_of_sub_b₁_eq hAB hsub4
  have hm_eq : max a₂ b₂ = b₂ := max_eq_right ha₂b₂.le
  rw [hm_eq]
  have hb₂5 : 5 ≤ b₂ := by omega
  have hb₁₂ : b₁ < b₂ := (isThreeCloseFactorization_iff.1 h).2.2.2.2.2.2.1
  by_cases hconsec : b₂ = a₂ + 1
  · obtain ⟨_, _, hB_eq⟩ := h.eq_mul_and_succ_of_sub_b₁_eq hAB hsub4 hconsec
    have h1 : a₁ + 1 ≤ a₂ := by omega
    have hB_le : B ≤ a₂ * (a₂ + 1) := by
      rw [hB_eq]
      exact Nat.mul_le_mul_right (a₂ + 1) h1
    rw [← hconsec] at hB_le
    have hB_le' : B ≤ (b₂ - 1) * b₂ := by
      have : a₂ = b₂ - 1 := by omega
      rwa [← this]
    have h4_le : 4 ≤ b₂ - 1 := by omega
    calc
      4 * B ≤ 4 * ((b₂ - 1) * b₂) := Nat.mul_le_mul_left 4 hB_le'
      _ = b₂ * (4 * (b₂ - 1)) := by ring
      _ ≤ b₂ * ((b₂ - 1) * (b₂ - 1)) := Nat.mul_le_mul_left b₂ (Nat.mul_le_mul_right _ h4_le)
      _ = b₂ * (b₂ - 1) ^ 2 := by ring
  · have h2le : 2 ≤ b₂ - a₂ := by omega
    have h2B : 2 * B ≤ b₁ * b₂ := by
      calc
        2 * B ≤ (b₂ - a₂) * B := Nat.mul_le_mul_right B h2le
        _ = b₁ * b₂ := hB_id
    have hb₁_le : b₁ ≤ b₂ - 1 := by omega
    have h4B_z : 4 * (B : ℤ) ≤ 2 * (b₂ : ℤ) ^ 2 := by
      have h2B_z : 2 * (B : ℤ) ≤ (b₂ : ℤ) ^ 2 := by
        have h1 : 2 * (B : ℤ) ≤ (b₁ : ℤ) * b₂ := by exact_mod_cast h2B
        have h2 : (b₁ : ℤ) ≤ b₂ := by exact_mod_cast hb₁₂.le
        have h3 : (0 : ℤ) ≤ b₂ := by positivity
        nlinarith
      linarith
    have hpoly : 2 * (b₂ : ℤ) ^ 2 ≤ (b₂ : ℤ) * ((b₂ : ℤ) - 1) ^ 2 := by
      have hdiff : (b₂ : ℤ) * ((b₂ : ℤ) - 1) ^ 2 - 2 * (b₂ : ℤ) ^ 2 =
          (b₂ : ℤ) * ((b₂ : ℤ) ^ 2 - 4 * b₂ + 1) := by ring
      have hb₂z : (5 : ℤ) ≤ b₂ := by exact_mod_cast hb₂5
      have hpos : 0 ≤ (b₂ : ℤ) * ((b₂ : ℤ) ^ 2 - 4 * b₂ + 1) := by nlinarith
      linarith
    zify [show 1 ≤ b₂ by omega]
    exact h4B_z.trans hpoly

/-- Integer form of the headline upper bound: for any three close factorizations with
$5 \le \max(a_2, b_2)$, $4 A, 4 B \le \max(a_2, b_2)(\max(a_2, b_2) - 1)^2$. -/
theorem IsThreeCloseFactorization.four_mul_le_max_mul_sub_one_sq {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) (hmax : 5 ≤ max a₂ b₂) :
    4 * A ≤ max a₂ b₂ * (max a₂ b₂ - 1) ^ 2 ∧ 4 * B ≤ max a₂ b₂ * (max a₂ b₂ - 1) ^ 2 := by
  rcases le_or_gt B A with hBA | hAB
  · exact h.four_mul_le_max_of_le hBA
  · by_cases hcase1 : A + a₂ ≤ B - b₂
    · exact four_mul_le_max_of_add_le_sub h hcase1
    · push Not at hcase1
      have h4B : 4 * B ≤ max a₂ b₂ * (max a₂ b₂ - 1) ^ 2 := by
        rcases lt_trichotomy (A + a₂) (B - b₁) with hsub1 | hsub4 | hsub23
        · have hB_lt := h.B_lt_quarter_b₂_of_lt_sub_b₁ hcase1 hsub1
          have h4B_r : 4 * (B : ℝ) < (b₂ : ℝ) * ((b₂ : ℝ) - 1) ^ 2 := by linarith
          have h4B_z : 4 * (B : ℤ) ≤ (b₂ : ℤ) * ((b₂ : ℤ) - 1) ^ 2 := by
            have : (4 * (B : ℤ) : ℝ) < ((b₂ : ℤ) * ((b₂ : ℤ) - 1) ^ 2 : ℝ) := by
              push_cast
              exact h4B_r
            exact_mod_cast this.le
          set m : ℕ := max a₂ b₂
          have hm : (b₂ : ℤ) ≤ m := by exact_mod_cast le_max_right a₂ b₂
          have hb₂1 : 1 ≤ b₂ := by
            rcases h with ⟨_, _, _, _, _, hb₁, hb₁₂, _, _, _⟩
            omega
          have hb₂0 : (0 : ℤ) ≤ b₂ := by positivity
          have hb₂1_z : (0 : ℤ) ≤ (b₂ : ℤ) - 1 := by omega
          have hle_m : (b₂ : ℤ) * ((b₂ : ℤ) - 1) ^ 2 ≤ (m : ℤ) * ((m : ℤ) - 1) ^ 2 := by gcongr
          zify [show 1 ≤ m by omega]
          exact h4B_z.trans hle_m
        · exact four_mul_B_le_of_sub_b₁_eq h hAB hsub4.symm hmax
        · by_cases hsub2b : A + a₂ < B
          · have hB_lt := h.B_lt_quarter_sq_add_of_sub_b₁_lt hcase1 hsub23 hsub2b
            have h4B_z : 4 * (B : ℤ) ≤ ((b₂ : ℤ) + 1) ^ 2 + 4 * b₂ := by
              have : 4 * (B : ℝ) < ((b₂ : ℝ) + 1) ^ 2 + 4 * b₂ := by linarith
              exact_mod_cast this.le
            set m : ℕ := max a₂ b₂
            have hbm : (b₂ : ℤ) ≤ m := by exact_mod_cast le_max_right a₂ b₂
            have hb0 : (0 : ℤ) ≤ b₂ := by positivity
            have hm5 : (5 : ℤ) ≤ m := by exact_mod_cast hmax
            have hpoly : ((m : ℤ) + 1) ^ 2 + 4 * m ≤ (m : ℤ) * ((m : ℤ) - 1) ^ 2 := by
              have hdiff : (m : ℤ) * ((m : ℤ) - 1) ^ 2 - (((m : ℤ) + 1) ^ 2 + 4 * m) =
                  ((m : ℤ) - 5) * ((m : ℤ) ^ 2 + 2 * m + 5) + 24 := by ring
              have hpos : 0 ≤ ((m : ℤ) - 5) * ((m : ℤ) ^ 2 + 2 * m + 5) + 24 := by nlinarith
              linarith
            have h4B_m : 4 * (B : ℤ) ≤ (m : ℤ) * ((m : ℤ) - 1) ^ 2 := by nlinarith
            zify [show 1 ≤ m by omega]
            exact h4B_m
          · have hsub3 : B ≤ A + a₂ := by omega
            exact four_mul_B_le_of_le_add_a₂ h hAB hsub3 hmax
      exact ⟨by omega, h4B⟩

/-- Full general upper bound: for any three close factorizations with $5 \le \max(a_2, b_2)$,
$A, B \le \frac{1}{4}\max(a_2, b_2)(\max(a_2, b_2) - 1)^2$. -/
theorem IsThreeCloseFactorization.le_quarter_max_mul_sub_one_sq {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) (hmax : 5 ≤ max a₂ b₂) :
    (A : ℝ) ≤ (1 / 4 : ℝ) * max a₂ b₂ * ((max a₂ b₂ : ℝ) - 1) ^ 2 ∧
      (B : ℝ) ≤ (1 / 4 : ℝ) * max a₂ b₂ * ((max a₂ b₂ : ℝ) - 1) ^ 2 :=
  le_quarter_of_four_mul_le (h.four_mul_le_max_mul_sub_one_sq hmax) (by omega)

/-- Flat-binder upper bound matching the $k = 3$ close-factorization hypothesis: if positive
integers satisfy $N = A B = (A + a_1)(B - b_1) = (A + a_2)(B - b_2)$ with $0 < a_1 < a_2$,
$0 < b_1 < b_2$, and $5 \le \max(a_2, b_2)$, then
$A, B \le \frac{1}{4}\max(a_2, b_2)(\max(a_2, b_2) - 1)^2$. -/
theorem le_quarter_max_mul_sub_one_sq {N A B a₁ a₂ b₁ b₂ : ℕ}
    (hNpos : 0 < N) (hApos : 0 < A) (hBpos : 0 < B)
    (ha₁pos : 0 < a₁) (ha₁₂ : a₁ < a₂) (hb₁pos : 0 < b₁) (hb₁₂ : b₁ < b₂)
    (hN : N = A * B) (hN₁ : N = (A + a₁) * (B - b₁)) (hN₂ : N = (A + a₂) * (B - b₂))
    (hmax : 5 ≤ max a₂ b₂) :
    (A : ℝ) ≤ (1 / 4 : ℝ) * max a₂ b₂ * ((max a₂ b₂ : ℝ) - 1) ^ 2 ∧
      (B : ℝ) ≤ (1 / 4 : ℝ) * max a₂ b₂ * ((max a₂ b₂ : ℝ) - 1) ^ 2 := by
  have hcf : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂ :=
    isThreeCloseFactorization_iff_nat.2
      ⟨hNpos, hApos, hBpos, ha₁pos, ha₁₂, hb₁pos, hb₁₂, hN, hN₁, hN₂⟩
  exact hcf.le_quarter_max_mul_sub_one_sq hmax

/-! ### The $\max(a_2, b_2) = 4$ Classification -/

/-- Concrete example $90 = 9 \cdot 10 = 10 \cdot 9 = 15 \cdot 6$ with $A = 9$, $B = 10$,
$a_1 = 1$, $a_2 = 6$, $b_1 = 1$, $b_2 = 4$. -/
theorem isThreeCloseFactorization_90 :
    IsThreeCloseFactorization 90 9 10 1 6 1 4 := by
  rw [isThreeCloseFactorization_iff]
  norm_num

/-- Complete classification for $4 \le \max(a_2, b_2)$: the bound
$A, B \le \frac{1}{4}\max(a_2, b_2)(\max(a_2, b_2) - 1)^2$ holds if and only if the tuple is not
$(72, 6, 12, 2, 3, 3, 4)$. -/
theorem IsThreeCloseFactorization.le_quarter_max_iff_of_four_le {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) (hmax : 4 ≤ max a₂ b₂) :
    ((A : ℝ) ≤ (1 / 4 : ℝ) * max a₂ b₂ * ((max a₂ b₂ : ℝ) - 1) ^ 2 ∧
        (B : ℝ) ≤ (1 / 4 : ℝ) * max a₂ b₂ * ((max a₂ b₂ : ℝ) - 1) ^ 2) ↔
      ¬ (N = 72 ∧ A = 6 ∧ B = 12 ∧ a₁ = 2 ∧ a₂ = 3 ∧ b₁ = 3 ∧ b₂ = 4) := by
  constructor
  · rintro ⟨_, hB⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    norm_num at hB
  · intro hne
    by_cases h5 : 5 ≤ max a₂ b₂
    · exact h.le_quarter_max_mul_sub_one_sq h5
    · have hm4 : max a₂ b₂ = 4 := by omega
      rcases le_or_gt B A with hBA | hAB
      · exact h.le_quarter_max_of_le hBA
      · by_cases hcase1 : A + a₂ ≤ B - b₂
        · exact h.le_quarter_max_of_add_le_sub hcase1
        · push Not at hcase1
          suffices hB9 : B ≤ 9 by
            have h4 : 4 * A ≤ 4 * 9 ∧ 4 * B ≤ 4 * 9 := ⟨by omega, by omega⟩
            have h4m : 4 * A ≤ max a₂ b₂ * (max a₂ b₂ - 1) ^ 2 ∧
                4 * B ≤ max a₂ b₂ * (max a₂ b₂ - 1) ^ 2 := by
              rw [hm4]
              norm_num
              omega
            exact le_quarter_of_four_mul_le h4m (by omega)
          rcases lt_trichotomy (A + a₂) (B - b₁) with hsub1 | hsub4 | hsub23
          · have hB_lt := h.B_lt_quarter_b₂_of_lt_sub_b₁ hcase1 hsub1
            have hb₂4 : b₂ ≤ 4 := by omega
            have hb₂r : (b₂ : ℝ) ≤ 4 := by exact_mod_cast hb₂4
            have hb₂1 : 1 ≤ b₂ := by
              have := (isThreeCloseFactorization_iff.1 h).2.2.2.2.2.1
              have := (isThreeCloseFactorization_iff.1 h).2.2.2.2.2.2.1
              omega
            have hb₂r1 : (0 : ℝ) ≤ (b₂ : ℝ) - 1 := by
              have : (1 : ℝ) ≤ b₂ := by exact_mod_cast hb₂1
              linarith
            have hBr : (B : ℝ) < 9 := by
              have hmono : (1 / 4 : ℝ) * b₂ * ((b₂ : ℝ) - 1) ^ 2 ≤
                  (1 / 4 : ℝ) * 4 * (4 - 1) ^ 2 := by nlinarith
              linarith
            have hBz : (B : ℤ) < 9 := by exact_mod_cast hBr
            omega
          · obtain ⟨_, ha₂b₂, hA_id, hB_id⟩ := h.sub_b₂_eq_and_mul_eq_of_sub_b₁_eq hAB hsub4.symm
            rcases isThreeCloseFactorization_iff_nat.1 h with
              ⟨_, _, _, ha₁, _, _, _, hMul, _, _⟩
            have hb₂_le : b₂ ≤ 4 := by omega
            by_cases hconsec : b₂ = a₂ + 1
            · obtain ⟨hA_eq, hb₁_eq, hB_eq⟩ :=
                h.eq_mul_and_succ_of_sub_b₁_eq hAB hsub4.symm hconsec
              have ha₂_rng : a₂ = 2 ∨ a₂ = 3 := by omega
              rcases ha₂_rng with ha₂2 | ha₂3
              · have ha₁1 : a₁ = 1 := by omega
                rw [ha₁1, ha₂2] at hB_eq
                omega
              · have ha₁_rng : a₁ = 1 ∨ a₁ = 2 := by omega
                rcases ha₁_rng with ha₁1 | ha₁2
                · rw [ha₁1, ha₂3] at hB_eq
                  omega
                · exfalso
                  apply hne
                  have hb₂4 : b₂ = 4 := by omega
                  have hA6 : A = 6 := by rw [hA_eq, ha₁2, ha₂3]
                  have hB12 : B = 12 := by rw [hB_eq, ha₁2, ha₂3]
                  have hb₁3 : b₁ = 3 := by rw [hb₁_eq, ha₁2]
                  have hN72 : N = 72 := by rw [hMul, hA6, hB12]
                  exact ⟨hN72, hA6, hB12, ha₁2, ha₂3, hb₁3, hb₂4⟩
            · have h2le : 2 ≤ b₂ - a₂ := by omega
              have h2B : 2 * B ≤ b₁ * b₂ := by
                calc
                  2 * B ≤ (b₂ - a₂) * B := Nat.mul_le_mul_right B h2le
                  _ = b₁ * b₂ := hB_id
              have : b₁ < b₂ := (isThreeCloseFactorization_iff.1 h).2.2.2.2.2.2.1
              have hb₁_le : b₁ ≤ 3 := by omega
              have hmul_le : b₁ * b₂ ≤ 3 * 4 := Nat.mul_le_mul hb₁_le hb₂_le
              omega
          · by_cases hsub2b : A + a₂ < B
            · have hBr := B_lt_quarter_b₂_sq_add_of_sub_b₁_lt h hcase1 hsub23 hsub2b
              have hb₂4 : b₂ ≤ 4 := by omega
              have hb₂r : (b₂ : ℝ) ≤ 4 := by exact_mod_cast hb₂4
              have hb₂0 : (0 : ℝ) ≤ b₂ := by positivity
              have hBr8 : (B : ℝ) < 8 := by nlinarith
              have hBz : (B : ℤ) < 8 := by exact_mod_cast hBr8
              omega
            · have hsub3 : B ≤ A + a₂ := by omega
              rcases lt_trichotomy (A + a₁) B with hlt | heq | hgt
              · have hB_r := (h.B_le_quarter_sq_add_of_le_add_of_lt hAB hsub3 hlt).2
                by_cases ha₂3 : a₂ ≤ 3
                · have ha₂r : (a₂ : ℝ) ≤ 3 := by exact_mod_cast ha₂3
                  have ha₂0 : (0 : ℝ) ≤ a₂ := by positivity
                  have hB7 : (B : ℝ) ≤ 7 := by nlinarith
                  have hBz : (B : ℤ) ≤ 7 := by exact_mod_cast hB7
                  omega
                · have ha₂4 : a₂ = 4 := by omega
                  have hB10 : B ≤ 10 := by
                    have ha₂r : (a₂ : ℝ) = 4 := by exact_mod_cast ha₂4
                    rw [ha₂r] at hB_r
                    have hB11 : (B : ℝ) < 11 := by linarith
                    have hBz : (B : ℤ) < 11 := by exact_mod_cast hB11
                    omega
                  by_cases hB9' : B ≤ 9
                  · exact hB9'
                  · have hB10eq : B = 10 := by omega
                    rcases isThreeCloseFactorization_iff_nat.1 h with
                      ⟨_, _, _, ha₁, ha₁₂, hb₁, hb₁₂, hMul, hMul₁, hMul₂⟩
                    rw [hB10eq] at hMul hMul₁ hMul₂
                    rw [ha₂4] at hMul₂
                    have h10_2 : A * 10 = (A + 4) * (10 - b₂) := hMul.symm.trans hMul₂
                    have h10_1 : A * 10 = (A + a₁) * (10 - b₁) := hMul.symm.trans hMul₁
                    have hb₂_rng : b₂ = 2 ∨ b₂ = 3 ∨ b₂ = 4 := by omega
                    rcases hb₂_rng with rfl | rfl | rfl
                    · omega
                    · omega
                    · have hA6 : A = 6 := by omega
                      rw [hA6] at h10_1
                      have ha₁_rng : a₁ = 1 ∨ a₁ = 2 ∨ a₁ = 3 := by omega
                      have hb₁_rng : b₁ = 1 ∨ b₁ = 2 ∨ b₁ = 3 := by omega
                      rcases ha₁_rng with rfl | rfl | rfl <;>
                        rcases hb₁_rng with rfl | rfl | rfl <;> omega
              · obtain ⟨hb₂_lt, hB_le_sq⟩ := four_mul_B_le_of_add_a₁_eq h heq
                have ha₂4 : a₂ ≤ 4 := by omega
                have h1 : (a₂ - 1) ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left (by omega) 2
                omega
              · obtain ⟨ha₂'4, _⟩ := four_mul_B_le_of_lt_add_a₁ h hAB hgt
                omega

/-! ### Unconditional Cubic Bound and Hyperbola Lattice-Point Bounds -/

/-- Unconditionally, any three close factorizations satisfy $3 \le \max(a_2, b_2)$. -/
theorem IsThreeCloseFactorization.three_le_max {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) :
    3 ≤ max a₂ b₂ := by
  have hdet := h.det_pos
  rcases h with ⟨_, _, _, ha₁, ha₁₂, hb₁, hb₁₂, _, _, _⟩
  by_contra hlt
  have h2 : a₂ = 2 ∧ b₂ = 2 ∧ a₁ = 1 ∧ b₁ = 1 := by omega
  rcases h2 with ⟨rfl, rfl, rfl, rfl⟩
  norm_num at hdet

/-- Unconditionally, any three close factorizations satisfy $4\max(A, B) < \max(a_2, b_2)^3$. -/
theorem IsThreeCloseFactorization.four_mul_max_lt_max_cube {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) :
    4 * max A B < max a₂ b₂ ^ 3 := by
  have hm3 : 3 ≤ max a₂ b₂ := h.three_le_max
  by_cases hm5 : 5 ≤ max a₂ b₂
  · obtain ⟨hA, hB⟩ := h.four_mul_le_max_mul_sub_one_sq hm5
    set m : ℕ := max a₂ b₂
    have h4max : 4 * max A B ≤ m * (m - 1) ^ 2 := by omega
    have hlt : m * (m - 1) ^ 2 < m ^ 3 := by
      have hm_pos : 0 < m := by omega
      have hm1 : m - 1 < m := by omega
      have hsq : (m - 1) ^ 2 < m ^ 2 := Nat.pow_lt_pow_left hm1 (by norm_num)
      calc
        m * (m - 1) ^ 2 < m * m ^ 2 := Nat.mul_lt_mul_of_pos_left hsq hm_pos
        _ = m ^ 3 := by ring
    exact h4max.trans_lt hlt
  · have hm34 : max a₂ b₂ = 3 ∨ max a₂ b₂ = 4 := by omega
    rcases hm34 with hm3' | hm4'
    · rw [hm3']
      have hdet := h.det_pos
      have hdetA := h.det_mul_A_eq
      have hdetB := h.det_mul_B_eq
      rcases h with ⟨_, _, _, ha₁, ha₁₂, hb₁, hb₁₂, _, _, _⟩
      have ha₂_rng : a₂ = 2 ∨ a₂ = 3 := by omega
      have hb₂_rng : b₂ = 2 ∨ b₂ = 3 := by omega
      have ha₁_rng : a₁ = 1 ∨ a₁ = 2 := by omega
      have hb₁_rng : b₁ = 1 ∨ b₁ = 2 := by omega
      rcases ha₂_rng with rfl | rfl <;> rcases hb₂_rng with rfl | rfl <;>
        rcases ha₁_rng with rfl | rfl <;> rcases hb₁_rng with rfl | rfl <;>
        omega
    · have hiff := h.le_quarter_max_iff_of_four_le (by omega)
      have hmaxr : max (a₂ : ℝ) b₂ = 4 := by
        rw [← Nat.cast_max, hm4']
        norm_num
      rw [hm4'] at hiff ⊢
      by_cases hex : N = 72 ∧ A = 6 ∧ B = 12 ∧ a₁ = 2 ∧ a₂ = 3 ∧ b₁ = 3 ∧ b₂ = 4
      · rcases hex with ⟨_, rfl, rfl, _, _, _, _⟩
        norm_num
      · have hABr := hiff.2 hex
        rw [hmaxr] at hABr
        have hAz : (A : ℝ) ≤ 9 := by linarith
        have hBz : (B : ℝ) ≤ 9 := by linarith
        have hA9 : A ≤ 9 := by exact_mod_cast hAz
        have hB9 : B ≤ 9 := by exact_mod_cast hBz
        omega

/-- Unconditionally for any three close factorizations of $N = A B$, we have
$2^{2/3} N^{1/6} \le (4\max(A, B))^{1/3} < \max(a_2, b_2)$. -/
theorem IsThreeCloseFactorization.sixth_root_le_cube_root_and_lt_max {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) :
    (2 : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) ≤ (4 * (max A B : ℝ)) ^ (1 / 3 : ℝ) ∧
      (4 * (max A B : ℝ)) ^ (1 / 3 : ℝ) < max a₂ b₂ := by
  have hN_eq : N = A * B := (isThreeCloseFactorization_iff.1 h).2.2.2.2.2.2.2.1
  have hN_le_sq : 16 * N ≤ (4 * max A B) ^ 2 := by
    have h1 : A ≤ max A B := le_max_left A B
    have h2 : B ≤ max A B := le_max_right A B
    have hAB : A * B ≤ max A B * max A B := Nat.mul_le_mul h1 h2
    nlinarith
  have hN_le_r : 16 * (N : ℝ) ≤ (4 * (max A B : ℝ)) ^ 2 := by
    have hr : ((16 * N : ℕ) : ℝ) ≤ (((4 * max A B) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hN_le_sq
    push_cast at hr
    exact hr
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have h16_pos : (0 : ℝ) ≤ 1 / 6 := by norm_num
  have hpow6 : (16 * (N : ℝ)) ^ (1 / 6 : ℝ) ≤ ((4 * (max A B : ℝ)) ^ 2) ^ (1 / 6 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hN_le_r h16_pos
  have hlhs_id : (16 * (N : ℝ)) ^ (1 / 6 : ℝ) =
      (2 : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, Real.mul_rpow (by positivity) hN0,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hmax_nonneg : (0 : ℝ) ≤ 4 * (max A B : ℝ) := by positivity
  have hrhs_id : ((4 * (max A B : ℝ)) ^ 2) ^ (1 / 6 : ℝ) =
      (4 * (max A B : ℝ)) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast (4 * (max A B : ℝ)) 2, ← Real.rpow_mul hmax_nonneg]
    norm_num
  have hleft : (2 : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) ≤
      (4 * (max A B : ℝ)) ^ (1 / 3 : ℝ) := by
    rw [← hlhs_id, ← hrhs_id]
    exact hpow6
  have hcube_nat := h.four_mul_max_lt_max_cube
  have hcube_r : 4 * (max A B : ℝ) < (max (a₂ : ℝ) b₂) ^ (3 : ℝ) := by
    have hr : ((4 * max A B : ℕ) : ℝ) < ((max a₂ b₂ ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast hcube_nat
    push_cast at hr
    simpa [Real.rpow_natCast] using hr
  have h13_pos : (0 : ℝ) < 1 / 3 := by norm_num
  have hrpow3 := Real.rpow_lt_rpow hmax_nonneg hcube_r h13_pos
  have hm_nonneg : (0 : ℝ) ≤ max (a₂ : ℝ) b₂ := by positivity
  rw [← Real.rpow_mul hm_nonneg, show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num,
    Real.rpow_one] at hrpow3
  refine ⟨hleft, ?_⟩
  rwa [Nat.cast_max]

/-- Flat-binder hyperbola lattice-point bound: if positive integers satisfy
$N = A B = (A + a_1)(B - b_1) = (A + a_2)(B - b_2)$ with $0 < a_1 < a_2$ and $0 < b_1 < b_2$,
then $2^{2/3} N^{1/6} \le (4 \max(A, B))^{1/3} < \max(a_2, b_2)$. -/
theorem two_rpow_two_thirds_mul_rpow_sixth_le_and_lt_max {N A B a₁ a₂ b₁ b₂ : ℕ}
    (hNpos : 0 < N) (hApos : 0 < A) (hBpos : 0 < B)
    (ha₁pos : 0 < a₁) (ha₁₂ : a₁ < a₂) (hb₁pos : 0 < b₁) (hb₁₂ : b₁ < b₂)
    (hN : N = A * B) (hN₁ : N = (A + a₁) * (B - b₁)) (hN₂ : N = (A + a₂) * (B - b₂)) :
    (2 : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) ≤ (4 * (max A B : ℝ)) ^ (1 / 3 : ℝ) ∧
      (4 * (max A B : ℝ)) ^ (1 / 3 : ℝ) < max a₂ b₂ := by
  have hcf : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂ :=
    isThreeCloseFactorization_iff_nat.2
      ⟨hNpos, hApos, hBpos, ha₁pos, ha₁₂, hb₁pos, hb₁₂, hN, hN₁, hN₂⟩
  exact hcf.sixth_root_le_cube_root_and_lt_max

end Papers.arxiv_2507_07094
