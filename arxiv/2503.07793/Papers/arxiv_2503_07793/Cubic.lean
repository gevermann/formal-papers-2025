module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Nguyen Cung, Son Duong Hong, "On the
   largest prime divisor of polynomial and related problem", arXiv:2503.07793,
   https://arxiv.org/abs/2503.07793. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2503_07793.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_07793.CubicNonSquare
import Papers.arxiv_2503_07793.DivisibilityLemmas
import Papers.arxiv_2503_07793.PellDivisibility

/-!
# Cubic Polynomials in $\mathcal{P}$ (Section 3.2)

This module formalizes Section 3.2 of Cung and Duong Hong (`arXiv:2503.07793v1`) under standard
Lean axioms:

1. **Theorem 3.4** (`cubic_inFactorialSet`): every cubic polynomial $P(x) \in \mathbb{Z}[x]$
   belongs to $\mathcal{P}$.
2. **Asymptotic $P^+$ bound** (`cubic_maxPrimeFac_lt_rpow`): for every cubic polynomial
   $P(x) \in \mathbb{Z}[x]$ and every $\varepsilon > 0$, there exist infinitely many positive
   integers $n \ge 1$ with $P(n) \ne 0$ and $P^+(|P(n)|) < n^{3/4 + \varepsilon}$.
3. **Power closure** (`cubic_pow_inFactorialSet`): for every cubic polynomial
   $P(x) \in \mathbb{Z}[x]$ and every integer $m \ge 1$, $P(x)^m \in \mathcal{P}$.

## Main declarations

- `Papers.arxiv_2503_07793.cubic_inFactorialSet`: Theorem 3.4 ($P \in \mathcal{P}$ for
  $\deg P = 3$).
- `Papers.arxiv_2503_07793.cubic_maxPrimeFac_lt_rpow`: $P^+(|P(n)|) < n^{3/4 + \varepsilon}$
  infinitely often.
- `Papers.arxiv_2503_07793.cubic_pow_inFactorialSet`: $P^m \in \mathcal{P}$ for $\deg P = 3$
  and $m \ge 1$.

## Source correspondence

- `main.tex`, Section 3.2, Theorem 3.4 & remarks
  (lines 153–218): `cubic_inFactorialSet`, `cubic_maxPrimeFac_lt_rpow`,
  `cubic_pow_inFactorialSet`.

## Formalization notes

Uses the exact scaled Schinzel composition identities of `DivisibilityLemmas` and the
non-square discriminant construction of `CubicNonSquare`.
-/

open scoped BigOperators Polynomial
open Polynomial Finset Filter

namespace Papers.arxiv_2503_07793

private lemma eval_ne_zero_of_cubic_large {F : ℤ[X]} (hdeg : F.natDegree = 3)
    (hlead : 0 < F.leadingCoeff) {x : ℤ}
    (hx : ∑ j ∈ Finset.range 3, (F.coeff j).natAbs + 1 ≤ x.natAbs) :
    F.eval x ≠ 0 := by
  intro h0
  set B : ℕ := ∑ j ∈ Finset.range 3, (F.coeff j).natAbs
  have hm1 : 1 ≤ x.natAbs := by omega
  have hB_lt : (B : ℤ) < |x| := by
    rw [← Int.natCast_natAbs x]
    exact_mod_cast (by omega : B < x.natAbs)
  have hx1 : (1 : ℤ) ≤ |x| := by
    rw [← Int.natCast_natAbs x]
    exact_mod_cast hm1
  have hx_pos : (0 : ℤ) < |x| := by linarith
  have hsum_le : |∑ j ∈ Finset.range 3, F.coeff j * x ^ j| ≤ (B : ℤ) * |x| ^ 2 := by
    calc |∑ j ∈ Finset.range 3, F.coeff j * x ^ j|
      _ ≤ ∑ j ∈ Finset.range 3, |F.coeff j * x ^ j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range 3, |F.coeff j| * |x| ^ j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_pow]
      _ ≤ ∑ j ∈ Finset.range 3, |F.coeff j| * |x| ^ 2 :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hx1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (abs_nonneg _)
      _ = (B : ℤ) * |x| ^ 2 := by
        rw [← Finset.sum_mul]; congr 1; simp only [B, Nat.cast_sum, Int.natCast_natAbs]
  have hlt : |∑ j ∈ Finset.range 3, F.coeff j * x ^ j| < |x| ^ 3 :=
    hsum_le.trans_lt
      (by simpa [pow_succ'] using mul_lt_mul_of_pos_right hB_lt (sq_pos_of_pos hx_pos))
  have hlead3 : (1 : ℤ) ≤ F.coeff 3 := by rwa [leadingCoeff, hdeg] at hlead
  have htop_le : |x| ^ 3 ≤ |F.coeff 3 * x ^ 3| := by
    rw [abs_mul, abs_pow, abs_of_pos (by omega : 0 < F.coeff 3)]
    nlinarith [pow_pos hx_pos 3]
  rw [eval_eq_sum_range, hdeg, Finset.sum_range_succ] at h0
  have heq : ∑ j ∈ Finset.range 3, F.coeff j * x ^ j = -(F.coeff 3 * x ^ 3) := by linarith
  have habs_eq : |∑ j ∈ Finset.range 3, F.coeff j * x ^ j| = |F.coeff 3 * x ^ 3| := by
    rw [heq, abs_neg]
  linarith

private lemma natAbs_cubic_eval_le {F : ℤ[X]} (hdeg : F.natDegree = 3)
    {K w : ℕ} (hK : 1 ≤ K) (hw : 1 ≤ w) {x : ℤ} (hx : x.natAbs ≤ K * w ^ 2) :
    (F.eval x).natAbs ≤ ((∑ j ∈ Finset.range 4, (F.coeff j).natAbs) * K ^ 3) * w ^ 6 := by
  set M : ℕ := K * w ^ 2
  have hM1 : 1 ≤ M := Nat.mul_pos hK (Nat.pow_pos hw)
  have habs_le_M : |x| ≤ (M : ℤ) := by rw [← Int.natCast_natAbs x]; exact_mod_cast hx
  have hM_ge1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM1
  have heval_abs : |F.eval x| ≤ (∑ j ∈ Finset.range 4, |F.coeff j|) * (M : ℤ) ^ 3 := by
    rw [eval_eq_sum_range, hdeg]
    calc |∑ j ∈ Finset.range 4, F.coeff j * x ^ j|
      _ ≤ ∑ j ∈ Finset.range 4, |F.coeff j * x ^ j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range 4, |F.coeff j| * |x| ^ j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_pow]
      _ ≤ ∑ j ∈ Finset.range 4, |F.coeff j| * (M : ℤ) ^ j :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) habs_le_M j) (abs_nonneg _)
      _ ≤ ∑ j ∈ Finset.range 4, |F.coeff j| * (M : ℤ) ^ 3 :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hM_ge1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (abs_nonneg _)
      _ = (∑ j ∈ Finset.range 4, |F.coeff j|) * (M : ℤ) ^ 3 := by rw [← Finset.sum_mul]
  have hcast : ((F.eval x).natAbs : ℤ) ≤
      ((((∑ j ∈ Finset.range 4, (F.coeff j).natAbs) * K ^ 3) * w ^ 6 : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    refine heval_abs.trans (le_of_eq ?_)
    simp only [M]; push_cast; ring
  exact Int.ofNat_le.mp hcast

private lemma two_le_cubicSchinzelLeadCoeff {a b c d k : ℤ}
    (hpos : 0 < cubicSchinzelLeadCoeff a b c d k) :
    2 ≤ cubicSchinzelLeadCoeff a b c d k := by
  have heq : cubicSchinzelLeadCoeff a b c d k =
      2 * (8 * a ^ 4 * k ^ 3 + 4 * a ^ 3 * b * k ^ 2 + 8 * a ^ 3 * c * k -
        2 * a ^ 2 * b ^ 2 * k - 8 * a ^ 3 * d + 4 * a ^ 2 * b * c - a * b ^ 3) := by
    rw [cubicSchinzelLeadCoeff_def]; ring
  rw [heq] at hpos ⊢; omega

private lemma sq_le_quad_eval_of_two_le_lead {Q : ℤ[X]} (hdeg : Q.natDegree = 2)
    (hlead : 2 ≤ Q.leadingCoeff) {t : ℤ} (ht : |Q.coeff 1| + |Q.coeff 0| + 1 ≤ t) :
    t ^ 2 ≤ Q.eval t := by
  have ht_pos : 0 < t := by
    have h0 : 0 ≤ |Q.coeff 1| + |Q.coeff 0| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have hq2 : 2 ≤ Q.coeff 2 := by rwa [leadingCoeff, hdeg] at hlead
  have heval : Q.eval t = Q.coeff 2 * t ^ 2 + Q.coeff 1 * t + Q.coeff 0 := by
    rw [eval_eq_sum_range, hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    ring
  have hlin1 : -Q.coeff 1 * t ≤ |Q.coeff 1| * t :=
    mul_le_mul_of_nonneg_right (neg_le_abs _) ht_pos.le
  have hlin0 : -Q.coeff 0 ≤ |Q.coeff 0| * t :=
    (neg_le_abs _).trans (by nlinarith [abs_nonneg (Q.coeff 0)])
  have hquad_ge : 2 * t ^ 2 ≤ Q.coeff 2 * t ^ 2 := by nlinarith [sq_nonneg t]
  have hbound : (|Q.coeff 1| + |Q.coeff 0|) * t ≤ t ^ 2 := by nlinarith
  rw [heval]; linarith

private lemma quad_eval_pell_eq {A B C₀ L D r s : ℤ}
    (hpell : r ^ 2 - A * C₀ * s ^ 2 = 1) :
    let u : ℤ := -(B * C₀ * s ^ 2 + D * r * s)
    let v : ℤ := -(B * r * s + A * D * s ^ 2)
    A * u ^ 2 - B * u + 2 * L = C₀ * v ^ 2 - D * v + 2 * L := by
  intro u v
  linear_combination (A * D ^ 2 * s ^ 2 - B ^ 2 * C₀ * s ^ 2) * hpell

private lemma pell_uv_bounds {A₀ B₀ C₀ D₀ : ℤ} (hA : 0 < A₀) (hB : 0 < B₀)
    (hC : 0 < C₀) (hD : 0 < D₀) (a₁ : Pell.Solution₁ (A₀ * C₀))
    (hax : 0 < a₁.x) (hay : 0 < a₁.y) {n : ℕ} (hn : 1 ≤ n) :
    let r := pellR a₁ n
    let s := pellS a₁ n
    let w := s.natAbs
    let u := -(B₀ * C₀ * s ^ 2 + D₀ * r * s)
    let v := -(B₀ * r * s + A₀ * D₀ * s ^ 2)
    let K_u := (B₀ * C₀ + D₀ * (A₀ * C₀ + 1)).toNat + 1
    let K_v := (B₀ * (A₀ * C₀ + 1) + A₀ * D₀).toNat + 1
    u ≤ -s ^ 2 ∧ v ≤ -s ^ 2 ∧ w ^ 2 ≤ u.natAbs ∧ w ^ 2 ≤ v.natAbs ∧
      u.natAbs ≤ K_u * w ^ 2 ∧ v.natAbs ≤ K_v * w ^ 2 := by
  intro r s w u v K_u K_v
  have hs_pos : 0 < s := pellS_pos hax hay hn
  have hr_pos : 0 < r := pellR_pos hax n
  have hr_le : r ≤ (A₀ * C₀ + 1) * s :=
    pellR_le_mul_pellS (mul_nonneg hA.le hC.le) hax hay hn
  have hw_cast : (w : ℤ) = s := Int.natAbs_of_nonneg hs_pos.le
  have hBC : 1 ≤ B₀ * C₀ := mul_pos hB hC
  have hAD : 1 ≤ A₀ * D₀ := mul_pos hA hD
  have hu_sq : u ≤ -s ^ 2 := by
    have h1 : s ^ 2 ≤ B₀ * C₀ * s ^ 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hBC (sq_nonneg s)
    have h2 : 0 ≤ D₀ * r * s := mul_nonneg (mul_nonneg hD.le hr_pos.le) hs_pos.le
    dsimp only [u]; linarith only [h1, h2]
  have hv_sq : v ≤ -s ^ 2 := by
    have h1 : s ^ 2 ≤ A₀ * D₀ * s ^ 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hAD (sq_nonneg s)
    have h2 : 0 ≤ B₀ * r * s := mul_nonneg (mul_nonneg hB.le hr_pos.le) hs_pos.le
    dsimp only [v]; linarith only [h1, h2]
  have hu_nonpos : u ≤ 0 := le_trans hu_sq (by linarith only [sq_nonneg s])
  have hv_nonpos : v ≤ 0 := le_trans hv_sq (by linarith only [sq_nonneg s])
  have hws_u : w ^ 2 ≤ u.natAbs := Int.ofNat_le.mp <| by
    push_cast; rw [hw_cast, abs_of_nonpos hu_nonpos]; linarith only [hu_sq]
  have hws_v : w ^ 2 ≤ v.natAbs := Int.ofNat_le.mp <| by
    push_cast; rw [hw_cast, abs_of_nonpos hv_nonpos]; linarith only [hv_sq]
  have hu_abs : u.natAbs ≤ K_u * w ^ 2 := by
    have hKu_cast : B₀ * C₀ + D₀ * (A₀ * C₀ + 1) ≤ (K_u : ℤ) := by
      have h := Int.self_le_toNat (B₀ * C₀ + D₀ * (A₀ * C₀ + 1))
      dsimp only [K_u]; push_cast; linarith only [h]
    have hDrs : D₀ * r * s ≤ D₀ * (A₀ * C₀ + 1) * s ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le hD.le) hs_pos.le
      linarith only [h1, show D₀ * ((A₀ * C₀ + 1) * s) * s = D₀ * (A₀ * C₀ + 1) * s ^ 2 by ring]
    have hle_neg : -u ≤ (K_u : ℤ) * s ^ 2 :=
      (show -u = B₀ * C₀ * s ^ 2 + D₀ * r * s by dsimp only [u]; ring) ▸
        (by linarith only [hDrs] :
          B₀ * C₀ * s ^ 2 + D₀ * r * s ≤ (B₀ * C₀ + D₀ * (A₀ * C₀ + 1)) * s ^ 2).trans
          (mul_le_mul_of_nonneg_right hKu_cast (sq_nonneg s))
    exact Int.ofNat_le.mp <| by
      rw [Int.natCast_natAbs, abs_of_nonpos hu_nonpos]; push_cast; rw [hw_cast]; exact hle_neg
  have hv_abs : v.natAbs ≤ K_v * w ^ 2 := by
    have hKv_cast : B₀ * (A₀ * C₀ + 1) + A₀ * D₀ ≤ (K_v : ℤ) := by
      have h := Int.self_le_toNat (B₀ * (A₀ * C₀ + 1) + A₀ * D₀)
      dsimp only [K_v]; push_cast; linarith only [h]
    have hBrs : B₀ * r * s ≤ B₀ * (A₀ * C₀ + 1) * s ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le hB.le) hs_pos.le
      linarith only [h1, show B₀ * ((A₀ * C₀ + 1) * s) * s = B₀ * (A₀ * C₀ + 1) * s ^ 2 by ring]
    have hle_neg : -v ≤ (K_v : ℤ) * s ^ 2 :=
      (show -v = B₀ * r * s + A₀ * D₀ * s ^ 2 by dsimp only [v]; ring) ▸
        (by linarith only [hBrs] :
          B₀ * r * s + A₀ * D₀ * s ^ 2 ≤ (B₀ * (A₀ * C₀ + 1) + A₀ * D₀) * s ^ 2).trans
          (mul_le_mul_of_nonneg_right hKv_cast (sq_nonneg s))
    exact Int.ofNat_le.mp <| by
      rw [Int.natCast_natAbs, abs_of_nonpos hv_nonpos]; push_cast; rw [hw_cast]; exact hle_neg
  exact ⟨hu_sq, hv_sq, hws_u, hws_v, hu_abs, hv_abs⟩

private lemma cubic_core_witnesses {P Q R S g h R₁ R₂ S₁ S₂ : ℤ[X]}
    {A₀ B₀ C₀ D₀ l : ℤ} (hl : 0 ≤ l) (hA : 0 < A₀) (hB : 0 < B₀) (hC : 0 < C₀) (hD : 0 < D₀)
    (hAC_ns : ¬ IsSquare (A₀ * C₀))
    (hQ_deg : Q.natDegree = 2) (hQ_lead2 : 2 ≤ Q.leadingCoeff)
    (hR1_deg : R₁.natDegree = 3) (hR1_lead : 0 < R₁.leadingCoeff)
    (hR2_deg : R₂.natDegree = 3) (hR2_lead : 0 < R₂.leadingCoeff)
    (hS1_deg : S₁.natDegree = 3) (hS1_lead : 0 < S₁.leadingCoeff)
    (hS2_deg : S₂.natDegree = 3) (hS2_lead : 0 < S₂.leadingCoeff)
    (hPQ : P.comp Q = R * S) (hRg : R.comp g = R₁ * R₂) (hSh : S.comp h = S₁ * S₂)
    (hg_eq : g = C A₀ * X ^ 2 - C B₀ * X + C (2 * l))
    (hh_eq : h = C C₀ * X ^ 2 - C D₀ * X + C (2 * l))
    (m_pow : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧ P.eval (n : ℤ) ≠ 0 ∧
      ((P ^ m_pow).eval (n : ℤ)) ∣ (n.factorial : ℤ) ∧
      (Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 4 + ε) := by
  have hAC_pos : 0 < A₀ * C₀ := mul_pos hA hC
  let a₁ : Pell.Solution₁ (A₀ * C₀) := pellFund (A₀ * C₀) hAC_pos hAC_ns
  have hax : 0 < a₁.x := pellFund_x_pos hAC_pos hAC_ns
  have hax1 : 1 < a₁.x := pellFund_one_lt_x hAC_pos hAC_ns
  have hay : 0 < a₁.y := pellFund_y_pos hAC_pos hAC_ns
  let r : ℕ → ℤ := pellR a₁
  let s : ℕ → ℤ := pellS a₁
  let w : ℕ → ℕ := fun n ↦ (s n).natAbs
  let u : ℕ → ℤ := fun n ↦ -(B₀ * C₀ * (s n) ^ 2 + D₀ * r n * s n)
  let v : ℕ → ℤ := fun n ↦ -(B₀ * r n * s n + A₀ * D₀ * (s n) ^ 2)
  let M : ℕ → ℤ := fun n ↦ Q.eval (g.eval (u n))
  have hgh : ∀ n : ℕ, g.eval (u n) = h.eval (v n) := by
    intro n; rw [hg_eq, hh_eq]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
    exact quad_eval_pell_eq (pellR_sq_sub_mul_pellS_sq a₁ n)
  have hP_eval : ∀ n : ℕ,
      P.eval (M n) = R₁.eval (u n) * R₂.eval (u n) * S₁.eval (v n) * S₂.eval (v n) := by
    intro n
    calc P.eval (M n)
      _ = (P.comp Q).eval (g.eval (u n)) := by simp [M, eval_comp]
      _ = R.eval (g.eval (u n)) * S.eval (g.eval (u n)) := by rw [hPQ, eval_mul]
      _ = (R.comp g).eval (u n) * (S.comp h).eval (v n) := by
        conv_lhs => arg 2; rw [hgh n]
        simp [eval_comp]
      _ = R₁.eval (u n) * R₂.eval (u n) * S₁.eval (v n) * S₂.eval (v n) := by
        rw [hRg, hSh]; simp only [eval_mul]; ring
  have hw_ge_n : ∀ n : ℕ, n ≤ w n := fun n ↦ Int.ofNat_le.mp <| by
    dsimp only [w]; rw [Int.natCast_natAbs]; exact (pellS_ge_nat hax1 hay n).trans (le_abs_self _)
  have hw_cast : ∀ {n : ℕ}, 1 ≤ n → (w n : ℤ) = s n :=
    fun hn ↦ Int.natAbs_of_nonneg (pellS_pos hax hay hn).le
  set K_u : ℕ := (B₀ * C₀ + D₀ * (A₀ * C₀ + 1)).toNat + 1
  set K_v : ℕ := (B₀ * (A₀ * C₀ + 1) + A₀ * D₀).toNat + 1
  have hKu1 : 1 ≤ K_u := Nat.le_add_left 1 _
  have hKv1 : 1 ≤ K_v := Nat.le_add_left 1 _
  set B₁ : ℕ := ∑ j ∈ Finset.range 3, (R₁.coeff j).natAbs + 1
  set B₂ : ℕ := ∑ j ∈ Finset.range 3, (R₂.coeff j).natAbs + 1
  set B₃ : ℕ := ∑ j ∈ Finset.range 3, (S₁.coeff j).natAbs + 1
  set B₄ : ℕ := ∑ j ∈ Finset.range 3, (S₂.coeff j).natAbs + 1
  set B_Q : ℕ := (|Q.coeff 1| + |Q.coeff 0|).toNat + 1
  set N₀ : ℕ := max 1 (max (max (max B₁ B₂) (max B₃ B₄)) B_Q)
  set C₁ : ℕ := max
    (max ((∑ j ∈ Finset.range 4, (R₁.coeff j).natAbs) * K_u ^ 3 + 1)
         ((∑ j ∈ Finset.range 4, (R₂.coeff j).natAbs) * K_u ^ 3 + 1))
    (max ((∑ j ∈ Finset.range 4, (S₁.coeff j).natAbs) * K_v ^ 3 + 1)
         ((∑ j ∈ Finset.range 4, (S₂.coeff j).natAbs) * K_v ^ 3 + 1))
  have hC₁ : 0 < C₁ :=
    lt_of_lt_of_le (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_left _ _))
  let f_fac : ℕ → Fin 4 → ℤ := fun n j ↦ match j with
    | 0 => R₁.eval (u n) | 1 => R₂.eval (u n) | 2 => S₁.eval (v n) | 3 => S₂.eval (v n)
  have hf_bd : ∀ n ≥ N₀, ∀ j : Fin 4, f_fac n j ≠ 0 ∧ (f_fac n j).natAbs ≤ C₁ * (w n) ^ 6 := by
    intro n hn j
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hw1 : 1 ≤ w n := hn1.trans (hw_ge_n n)
    have hwn : N₀ ≤ w n := hn.trans (hw_ge_n n)
    have hw_sq : w n ≤ (w n) ^ 2 := by nlinarith
    obtain ⟨_, _, hwu, hwv, hu_le, hv_le⟩ := pell_uv_bounds hA hB hC hD a₁ hax hay hn1
    have hB_le : max (max B₁ B₂) (max B₃ B₄) ≤ w n :=
      (le_trans (le_max_left _ _) (le_max_right 1 _)).trans hwn
    fin_cases j
    · refine ⟨eval_ne_zero_of_cubic_large hR1_deg hR1_lead
        ((le_trans (le_max_left _ _) (le_max_left _ _)).trans (hB_le.trans (hw_sq.trans hwu))),
        (natAbs_cubic_eval_le hR1_deg hKu1 hw1 hu_le).trans (Nat.mul_le_mul_right _
          (le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_max_left _ _))))⟩
    · refine ⟨eval_ne_zero_of_cubic_large hR2_deg hR2_lead
        ((le_trans (le_max_right _ _) (le_max_left _ _)).trans (hB_le.trans (hw_sq.trans hwu))),
        (natAbs_cubic_eval_le hR2_deg hKu1 hw1 hu_le).trans (Nat.mul_le_mul_right _
          (le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_left _ _))))⟩
    · refine ⟨eval_ne_zero_of_cubic_large hS1_deg hS1_lead
        ((le_trans (le_max_left _ _) (le_max_right _ _)).trans (hB_le.trans (hw_sq.trans hwv))),
        (natAbs_cubic_eval_le hS1_deg hKv1 hw1 hv_le).trans (Nat.mul_le_mul_right _
          (le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_max_right _ _))))⟩
    · refine ⟨eval_ne_zero_of_cubic_large hS2_deg hS2_lead
        ((le_trans (le_max_right _ _) (le_max_right _ _)).trans (hB_le.trans (hw_sq.trans hwv))),
        (natAbs_cubic_eval_le hS2_deg hKv1 hw1 hv_le).trans (Nat.mul_le_mul_right _
          (le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _))))⟩
  have hM_pow8 : ∀ n ≥ N₀, ((w n ^ 8 : ℕ) : ℤ) ≤ M n := by
    intro n hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hw1 : 1 ≤ w n := hn1.trans (hw_ge_n n)
    have hwn : N₀ ≤ w n := hn.trans (hw_ge_n n)
    obtain ⟨hu_sq, _, _, _, _, _⟩ := pell_uv_bounds hA hB hC hD a₁ hax hay hn1
    have hg_ge : (w n : ℤ) ^ 4 ≤ g.eval (u n) := by
      have hu_nonpos : u n ≤ 0 := le_trans hu_sq (by linarith only [sq_nonneg (s n)])
      have hu_sq_ge : (s n) ^ 4 ≤ (u n) ^ 2 := by
        have h1 : (s n) ^ 2 ≤ -u n := by linarith only [hu_sq]
        have h2 : ((s n) ^ 2) ^ 2 ≤ (-u n) ^ 2 := by nlinarith only [h1, sq_nonneg (s n)]
        linarith only [h2, show ((s n) ^ 2) ^ 2 = (s n) ^ 4 by ring,
          show (-u n) ^ 2 = (u n) ^ 2 by ring]
      have hg_eval : g.eval (u n) = A₀ * (u n) ^ 2 - B₀ * (u n) + 2 * l := by
        rw [hg_eq]; simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
      have hA1 : (u n) ^ 2 ≤ A₀ * (u n) ^ 2 := by
        have h1 : (1 : ℤ) ≤ A₀ := hA
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (sq_nonneg (u n))
      have hBu : 0 ≤ -B₀ * (u n) := mul_nonneg_of_nonpos_of_nonpos (by linarith only [hB]) hu_nonpos
      have h2l : 0 ≤ 2 * l := by linarith only [hl]
      rw [hg_eval, hw_cast hn1]; linarith only [hu_sq_ge, hA1, hBu, h2l]
    have ht_ge : |Q.coeff 1| + |Q.coeff 0| + 1 ≤ g.eval (u n) := by
      have hBQ : B_Q ≤ w n := (le_trans (le_max_right _ _) (le_max_right 1 _)).trans hwn
      have h1 : |Q.coeff 1| + |Q.coeff 0| + 1 ≤ (B_Q : ℤ) := by
        have h := Int.self_le_toNat (|Q.coeff 1| + |Q.coeff 0|)
        dsimp only [B_Q]; push_cast; linarith only [h]
      have hw_le_pow4 : (w n : ℤ) ≤ (w n : ℤ) ^ 4 := by
        have hwz : (1 : ℤ) ≤ (w n : ℤ) := by exact_mod_cast hw1
        calc (w n : ℤ) = (w n : ℤ) * 1 := (mul_one _).symm
          _ ≤ (w n : ℤ) * (w n : ℤ) ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hwz) (by omega)
          _ = (w n : ℤ) ^ 4 := by ring
      linarith only [h1, (by exact_mod_cast hBQ : (B_Q : ℤ) ≤ (w n : ℤ)), hw_le_pow4, hg_ge]
    have hQ_ge := sq_le_quad_eval_of_two_le_lead hQ_deg hQ_lead2 ht_ge
    have hpow8 : (w n : ℤ) ^ 8 ≤ (g.eval (u n)) ^ 2 := by
      have h1 : ((w n : ℤ) ^ 4) ^ 2 ≤ (g.eval (u n)) ^ 2 := by
        nlinarith only [show (0 : ℤ) ≤ (w n : ℤ) ^ 4 by positivity, hg_ge]
      linarith only [h1, show ((w n : ℤ) ^ 4) ^ 2 = (w n : ℤ) ^ 8 by ring]
    push_cast; exact hpow8.trans hQ_ge
  have hM_pow7 : ∀ n ≥ N₀, ((1 * w n ^ (6 + 1) : ℕ) : ℤ) ≤ M n := by
    intro n hn
    have hw1 : 1 ≤ w n := (le_trans (le_max_left _ _) hn).trans (hw_ge_n n)
    have h78 : 1 * w n ^ (6 + 1) ≤ w n ^ 8 := by
      rw [one_mul]; exact Nat.pow_le_pow_right hw1 (by omega)
    exact (Int.ofNat_le.mpr h78).trans (hM_pow8 n hn)
  let m_seq : ℕ → Fin 4 × Fin m_pow → ℤ := fun n i ↦ f_fac n i.1
  obtain ⟨N_dvd, hN_dvd⟩ := prod_seq_dvd_factorial_of_poly_bound
    (Finset.univ : Finset (Fin 4 × Fin m_pow)) m_seq M w N₀ 6 C₁ 1 hC₁ Nat.one_pos
    (fun B ↦ ⟨B, fun n hn ↦ hn.trans (hw_ge_n n)⟩)
    (fun n hn i _ ↦ hf_bd n hn i.1) hM_pow7
  obtain ⟨b_r, hb_r⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop hε) ((C₁ : ℝ) + 1)
  set N_eps : ℕ := Nat.ceil (max b_r 1)
  intro N_req
  set n₀ : ℕ := max N_req (max N₀ (max N_dvd N_eps))
  have hn₀_N₀ : N₀ ≤ n₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn₀_dvd : N_dvd ≤ n₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hn₀_eps : N_eps ≤ n₀ :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hn₀_1 : 1 ≤ n₀ := le_trans (le_max_left _ _) hn₀_N₀
  have hw_1 : 1 ≤ w n₀ := hn₀_1.trans (hw_ge_n n₀)
  obtain ⟨hM_pos, hdvd_raw⟩ := hN_dvd n₀ hn₀_dvd
  set m_out : ℕ := (M n₀).natAbs
  have hm_cast : (m_out : ℤ) = M n₀ := Int.natAbs_of_nonneg hM_pos.le
  have hpow8_nat : w n₀ ^ 8 ≤ m_out :=
    Int.ofNat_le.mp (by rw [hm_cast]; exact hM_pow8 n₀ hn₀_N₀)
  have hw_le_m : w n₀ ≤ m_out :=
    (show w n₀ ≤ w n₀ ^ 8 by simpa using Nat.pow_le_pow_right hw_1 (by omega : 1 ≤ 8)).trans
      hpow8_nat
  have hm_ge_1 : 1 ≤ m_out := hn₀_1.trans ((hw_ge_n n₀).trans hw_le_m)
  have hprod_eq : (∏ i : Fin 4, f_fac n₀ i) = P.eval (M n₀) := by
    rw [Fin.prod_univ_four, hP_eval n₀]
  have hP_ne : P.eval (m_out : ℤ) ≠ 0 := by
    rw [hm_cast, ← hprod_eq]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hf_bd n₀ hn₀_N₀ j).1
  have hprod_m : (∏ i ∈ (Finset.univ : Finset (Fin 4 × Fin m_pow)), m_seq n₀ i) =
      (P ^ m_pow).eval (m_out : ℤ) := by
    rw [← Finset.univ_product_univ, Finset.prod_product]
    simp only [m_seq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_pow, hprod_eq, hm_cast, eval_pow]
  have hmax_lt_w : (Nat.maxPrimeFac (P.eval (m_out : ℤ)).natAbs : ℝ) <
      ((C₁ : ℝ) + 1) * (w n₀ : ℝ) ^ 6 :=
    maxPrimeFac_mul_prod_seq_lt_const_mul_pow (Finset.univ : Finset (Fin 4))
      (f_fac n₀) (by rw [hm_cast, hprod_eq]) hC₁ hw_1 (fun j _ ↦ hf_bd n₀ hn₀_N₀ j)
  have hw_rpow : (w n₀ : ℝ) ^ 6 ≤ (m_out : ℝ) ^ ((3 : ℝ) / 4) := by
    have hpow8_real : (w n₀ : ℝ) ^ ((8 : ℕ) : ℝ) ≤ (m_out : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hpow8_nat
    calc (w n₀ : ℝ) ^ 6
      _ = (w n₀ : ℝ) ^ (((8 : ℕ) : ℝ) * ((3 : ℝ) / 4)) := by
        rw [show ((8 : ℕ) : ℝ) * ((3 : ℝ) / 4) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ = ((w n₀ : ℝ) ^ ((8 : ℕ) : ℝ)) ^ ((3 : ℝ) / 4) :=
        Real.rpow_mul (Nat.cast_nonneg _) _ _
      _ ≤ (m_out : ℝ) ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) hpow8_real (by norm_num)
  have hm_real_pos : (0 : ℝ) < (m_out : ℝ) := by exact_mod_cast hm_ge_1
  have hC_le_eps : (C₁ : ℝ) + 1 ≤ (m_out : ℝ) ^ ε := hb_r (m_out : ℝ) <|
    (le_max_left b_r 1).trans ((Nat.le_ceil _).trans
      (by exact_mod_cast hn₀_eps.trans ((hw_ge_n n₀).trans hw_le_m)))
  have hmax_lt_rpow :
      (Nat.maxPrimeFac (P.eval (m_out : ℤ)).natAbs : ℝ) < (m_out : ℝ) ^ ((3 : ℝ) / 4 + ε) := by
    calc (Nat.maxPrimeFac (P.eval (m_out : ℤ)).natAbs : ℝ)
      _ < ((C₁ : ℝ) + 1) * (w n₀ : ℝ) ^ 6 := hmax_lt_w
      _ ≤ ((C₁ : ℝ) + 1) * (m_out : ℝ) ^ ((3 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left hw_rpow (by positivity)
      _ ≤ (m_out : ℝ) ^ ε * (m_out : ℝ) ^ ((3 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right hC_le_eps (Real.rpow_pos_of_pos hm_real_pos _).le
      _ = (m_out : ℝ) ^ ((3 : ℝ) / 4 + ε) := by
        rw [← Real.rpow_add hm_real_pos]; ring_nf
  exact ⟨m_out, (le_max_left _ _).trans ((hw_ge_n n₀).trans hw_le_m), hm_ge_1, hP_ne,
    by rwa [← hprod_m], hmax_lt_rpow⟩

private lemma cubic_posCoeffs_witnesses {P : ℤ[X]} (hdeg : P.natDegree = 3)
    (hpos : HasPositiveCoeffs P) (m_pow : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧ P.eval (n : ℤ) ≠ 0 ∧
      ((P ^ m_pow).eval (n : ℤ)) ∣ (n.factorial : ℤ) ∧
      (Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 4 + ε) := by
  set a : ℤ := P.coeff 3
  set b : ℤ := P.coeff 2
  set c : ℤ := P.coeff 1
  set d : ℤ := P.coeff 0
  have ha : 0 < a := hpos.2 3 (by omega)
  have hP_eq : P = C a * X ^ 3 + C b * X ^ 2 + C c * X + C d := by
    ext i
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rcases i with _ | _ | _ | _ | i
    · simp [d]
    · simp [c]
    · simp [b]
    · simp [a]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  obtain ⟨k, _, l, _, _, _, hAC_ns, hA, hB, hC, hD, _, hQ_deg, hQ_lead,
    _, _, _, _, hR1_deg, hR1_lead, hR2_deg, hR2_lead, hS1_deg, hS1_lead, hS2_deg, hS2_lead⟩ :=
    exists_cubic_schinzel_nonSquare (b := b) (c := c) (d := d) ha 1 1 0
  set Q : ℤ[X] := cubicSchinzelInner a b c d (k : ℤ)
  set R : ℤ[X] := cubicSchinzelFactor a b c d (k : ℤ)
  set S : ℤ[X] := cubicSchinzelCofactor a b c d (k : ℤ)
  have hQ_lead2 : 2 ≤ Q.leadingCoeff := by
    have hlead_eq : Q.leadingCoeff = cubicSchinzelLeadCoeff a b c d (k : ℤ) := by
      rw [leadingCoeff, hQ_deg, cubicSchinzelInner_coeff_two]
    rw [hlead_eq] at hQ_lead ⊢
    exact two_le_cubicSchinzelLeadCoeff hQ_lead
  have hPQ : P.comp Q = R * S := by
    conv_lhs => rw [hP_eq]
    exact cubic_comp_schinzel_eq_mul a b c d (k : ℤ)
  exact cubic_core_witnesses (Int.natCast_nonneg l) hA hB hC hD hAC_ns hQ_deg hQ_lead2
    hR1_deg hR1_lead hR2_deg hR2_lead hS1_deg hS1_lead hS2_deg hS2_lead hPQ
    (cubicSchinzelFactor_comp_inner_eq_mul a b c d (k : ℤ) (l : ℤ))
    (cubicSchinzelCofactor_comp_inner_eq_mul a b c d (k : ℤ) (l : ℤ)) rfl rfl m_pow hε

private lemma cubic_posLead_witnesses {P : ℤ[X]} (hdeg : P.natDegree = 3)
    (hlead : 0 < P.leadingCoeff) (m_pow : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧ P.eval (n : ℤ) ≠ 0 ∧
      ((P ^ m_pow).eval (n : ℤ)) ∣ (n.factorial : ℤ) ∧
      (Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 4 + ε) := by
  obtain ⟨y, hy⟩ := exists_shift_hasPositiveCoeffs hlead
  set P' : ℤ[X] := P.comp (X + C (y : ℤ))
  have hdeg' : P'.natDegree = 3 := by rw [natDegree_comp, natDegree_X_add_C, mul_one, hdeg]
  intro N
  obtain ⟨k, hkN, hk1, hk_ne, hk_dvd, hk_lt⟩ := cubic_posCoeffs_witnesses hdeg' hy m_pow hε N
  refine ⟨k + y, by omega, by omega, ?_, ?_, ?_⟩
  · simpa [P', eval_comp, eval_add, eval_X, Nat.cast_add] using hk_ne
  · simp only [P', eval_pow, eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add] at hk_dvd
    rw [eval_pow]
    exact dvd_trans hk_dvd (Int.ofNat_dvd.mpr (Nat.factorial_dvd_factorial (by omega)))
  · have hev : P.eval ((k + y : ℕ) : ℤ) = P'.eval (k : ℤ) := by
      simp [P', eval_comp, eval_add, eval_X, Nat.cast_add]
    have hrpow : (k : ℝ) ^ ((3 : ℝ) / 4 + ε) ≤ ((k + y : ℕ) : ℝ) ^ ((3 : ℝ) / 4 + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast (by omega : k ≤ k + y))
        (by linarith)
    rw [hev]; exact hk_lt.trans_le hrpow

private lemma cubic_witnesses {P : ℤ[X]} (hdeg : P.natDegree = 3) (m_pow : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧ P.eval (n : ℤ) ≠ 0 ∧
      ((P ^ m_pow).eval (n : ℤ)) ∣ (n.factorial : ℤ) ∧
      (Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 4 + ε) := by
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  by_cases hlead : 0 < P.leadingCoeff
  · exact cubic_posLead_witnesses hdeg hlead m_pow hε
  · have hlead_neg : 0 < (-P).leadingCoeff := by
      have hne : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
      rw [leadingCoeff_neg]; omega
    intro N
    obtain ⟨n, hnN, hn1, hne, hdvd, hlt⟩ :=
      cubic_posLead_witnesses (by rw [natDegree_neg, hdeg]) hlead_neg m_pow hε N
    refine ⟨n, hnN, hn1, by simpa [eval_neg] using hne, ?_,
      by simpa [eval_neg, Int.natAbs_neg] using hlt⟩
    have hdvd_pow : ((P ^ m_pow).eval (n : ℤ)) ∣ ((-P) ^ m_pow).eval (n : ℤ) := by
      rw [eval_pow, eval_pow, eval_neg, neg_pow]; exact dvd_mul_left _ _
    exact dvd_trans hdvd_pow hdvd

public section

/-- **Theorem 3.4**: every cubic polynomial `P : ℤ[X]` belongs to `𝒫`. -/
theorem cubic_inFactorialSet {P : ℤ[X]} (hdeg : P.natDegree = 3) :
    InFactorialSet P := by
  rw [inFactorialSet_iff_forall_exists]
  intro N
  obtain ⟨n, hnN, _, _, hdvd, _⟩ := cubic_witnesses hdeg 1 zero_lt_one N
  exact ⟨n, hnN, by simpa using hdvd⟩

/-- For every cubic polynomial `P : ℤ[X]` and every `ε > 0`, there exist infinitely many
positive integers `n ≥ 1` such that `P.eval (n : ℤ) ≠ 0` and
`Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs < n ^ (3 / 4 + ε)`. -/
theorem cubic_maxPrimeFac_lt_rpow {P : ℤ[X]} (hdeg : P.natDegree = 3) {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ P.eval (n : ℤ) ≠ 0 ∧
      (Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 4 + ε)} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨n, hnN, hn1, hne, _, hlt⟩ := cubic_witnesses hdeg 1 hε (N + 1)
  exact ⟨n, ⟨hn1, hne, hlt⟩, by omega⟩

/-- For every cubic polynomial `P : ℤ[X]` and every positive integer `m ≥ 1`, the power
`P ^ m` belongs to `𝒫`. -/
theorem cubic_pow_inFactorialSet {P : ℤ[X]} (hdeg : P.natDegree = 3) {m : ℕ} (hm : 1 ≤ m) :
    InFactorialSet (P ^ m) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [inFactorialSet_iff_forall_exists]
  intro N
  obtain ⟨n, hnN, _, _, hdvd, _⟩ := cubic_witnesses hdeg (m' + 1) zero_lt_one N
  exact ⟨n, hnN, hdvd⟩

end

end Papers.arxiv_2503_07793
