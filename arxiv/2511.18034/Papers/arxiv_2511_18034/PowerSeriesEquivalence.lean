module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roberto Tauraso, "A q-analogue of the Koecher-Leshchiner generating function of odd zeta values",
arXiv:2511.18034 (2025-11-22), https://arxiv.org/abs/2511.18034. Original paper copyright (c) 2025
Roberto Tauraso, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2511_18034.InfiniteIdentity

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Power-Series Expansion and Equivalence of the $q$-Koecher--Leshchiner Identity

Formalization of the $x^{2r}$ power-series equivalence in Section 1 of Roberto Tauraso's preprint
*A $q$-analogue of the Koecher-Leshchiner generating function of odd zeta values*
(`qKLgf.tex`, `arXiv:2511.18034`, lines 111–119) over any
complete normed field `𝕜` on the open unit disk `‖q‖ < 1`:

1. **LHS power-series expansion**: for `‖x‖ < (1 - ‖q‖) / (1 + ‖q‖)`, expanding
   $([k]_q^2 - x^2 q^k)^{-1}$ as a geometric series and interchanging summation via `tsum_comm'`
   gives
   $$\sum_{r=0}^\infty \left(\sum_{k=1}^\infty \frac{q^{(r+1)k} + q^{(r+2)k}}{[k]_q^{2r+3}}\right)
     x^{2r} = \sum_{k=1}^\infty \frac{q^k + q^{2k}}{[k]_q ([k]_q^2 - x^2 q^k)}.$$
2. **RHS power-series expansion**: for `‖x‖ < (1 - ‖q‖) / (1 + ‖q‖)`, expanding each $k$-term
   as the Cauchy product of its rational factor and $\prod_{m=1}^{k-1} (1 - x^2 q^m / [m]_q^2)$
   and interchanging summation gives the $x^{2r}$ generating series of the RHS of
   `\eqref{qMarkovAperyr}`.
3. **Coefficient extraction and equivalence**: over any nontrivial complete normed field `𝕜`,
   uniqueness of even power-series coefficients on a positive-radius ball establishes that the
   $q$-Koecher--Leshchiner generating function identity holds on `‖x‖ < (1 - ‖q‖) / (1 + ‖q‖)`
   if and only if `\eqref{qMarkovAperyr}` holds for every $r \in \mathbb{N}$.

## Main declarations

- `Papers.arxiv_2511_18034.hasSum_qKoecherLeshchinerLHS_pow`: power-series expansion in $x^{2r}$
  of the LHS of the $q$-Koecher--Leshchiner generating function.
- `Papers.arxiv_2511_18034.hasSum_qKoecherLeshchinerRHS_pow`: power-series expansion in $x^{2r}$
  of the RHS of the $q$-Koecher--Leshchiner generating function.
- `Papers.arxiv_2511_18034.eq_of_hasSum_mul_pow_two_mul_normed`: uniqueness of even power-series
  coefficients on a positive-radius ball in a nontrivial complete normed field.
- `Papers.arxiv_2511_18034.tsum_qKoecherLeshchiner_iff_forall_qMarkovApery`: equivalence between
  the $q$-Koecher--Leshchiner generating function identity and the $r$-indexed
  $q$-Markov--Apéry family.

## Source correspondence

- `qKLgf.tex`:
  - lines 111–119 (expansion of `\eqref{qKL}` in powers $x^{2r}$ and equivalence with
    `\eqref{qMarkovAperyr}`):
    `Papers.arxiv_2511_18034.hasSum_qKoecherLeshchinerLHS_pow`,
    `Papers.arxiv_2511_18034.hasSum_qKoecherLeshchinerRHS_pow`,
    `Papers.arxiv_2511_18034.tsum_qKoecherLeshchiner_iff_forall_qMarkovApery`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_18034

open Filter Finset QAnalogue
open scoped Topology

section PowerSeriesEquivalence

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma norm_natCast_le_coe' (n : ℕ) : ‖(n : 𝕜)‖ ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    calc ‖(n : 𝕜) + 1‖ ≤ ‖(n : 𝕜)‖ + ‖(1 : 𝕜)‖ := norm_add_le _ _
      _ ≤ (n : ℝ) + 1 := by rw [norm_one]; gcongr

private lemma norm_one_add_three_mul_add_le' {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖1 + 3 * q ^ k + q ^ (2 * k)‖ ≤ 5 := by
  have hqk : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  have hq2k : ‖q‖ ^ (2 * k) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  have h3 : ‖(3 : 𝕜)‖ ≤ 3 := by simpa using norm_natCast_le_coe' (𝕜 := 𝕜) 3
  calc ‖1 + 3 * q ^ k + q ^ (2 * k)‖
      ≤ ‖1 + 3 * q ^ k‖ + ‖q ^ (2 * k)‖ := norm_add_le _ _
    _ ≤ (‖(1 : 𝕜)‖ + ‖3 * q ^ k‖) + ‖q ^ (2 * k)‖ := by gcongr; exact norm_add_le _ _
    _ = 1 + ‖(3 : 𝕜)‖ * ‖q‖ ^ k + ‖q‖ ^ (2 * k) := by rw [norm_one, norm_mul, norm_pow, norm_pow]
    _ ≤ 1 + 3 * 1 + 1 := by gcongr
    _ = 5 := by norm_num

private lemma norm_one_add_pow_sq_le' {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖(1 + q ^ k) ^ 2‖ ≤ 4 := by
  have hqk : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  have h1qk : ‖1 + q ^ k‖ ≤ 2 := by
    calc ‖1 + q ^ k‖ ≤ ‖(1 : 𝕜)‖ + ‖q ^ k‖ := norm_add_le _ _
      _ = 1 + ‖q‖ ^ k := by rw [norm_one, norm_pow]
      _ ≤ 1 + 1 := by gcongr
      _ = 2 := by norm_num
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1qk 2).trans_eq (by norm_num)

private lemma norm_sq_mul_pow_div_qInt_sq_lt_one {q x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ‖x‖ < (1 - ‖q‖) / (1 + ‖q‖)) (k : ℕ) :
    ‖x ^ 2 * q ^ k / qInt q k ^ 2‖ < 1 := by
  cases k with
  | zero => simp
  | succ k =>
    have h1q : 0 < (1 - ‖q‖) / (1 + ‖q‖) := div_pos (sub_pos.mpr hq) (by positivity)
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_pow]
    have hden_pos : 0 < ((1 - ‖q‖) / (1 + ‖q‖)) ^ 2 := pow_pos h1q 2
    have hden_le : ((1 - ‖q‖) / (1 + ‖q‖)) ^ 2 ≤ ‖qInt q (k + 1)‖ ^ 2 :=
      pow_le_pow_left₀ h1q.le (norm_qInt_ge_of_norm_lt_one hq (Nat.succ_pos k)) 2
    have hnum_lt : ‖x‖ ^ 2 * ‖q‖ ^ (k + 1) < ((1 - ‖q‖) / (1 + ‖q‖)) ^ 2 := by
      calc ‖x‖ ^ 2 * ‖q‖ ^ (k + 1)
          ≤ ‖x‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le)
              (sq_nonneg _)
        _ = ‖x‖ ^ 2 := mul_one _
        _ < ((1 - ‖q‖) / (1 + ‖q‖)) ^ 2 := pow_lt_pow_left₀ hx (norm_nonneg x) two_ne_zero
    exact (div_lt_one (lt_of_lt_of_le hden_pos hden_le)).mpr (lt_of_lt_of_le hnum_lt hden_le)

private lemma norm_geom_ratio_le {q x : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    let u : ℝ := (‖x‖ * ((1 + ‖q‖) / (1 - ‖q‖))) ^ 2
    ‖x ^ 2 * q ^ k / qInt q k ^ 2‖ ≤ u * ‖q‖ ^ k := by
  intro u
  cases k with
  | zero =>
    simp only [pow_zero, qInt_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      div_zero, norm_zero, mul_one, u]
    positivity
  | succ k =>
    have h1q : 0 < (1 - ‖q‖) / (1 + ‖q‖) := div_pos (sub_pos.mpr hq) (by positivity)
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_pow]
    have hden_le : ((1 - ‖q‖) / (1 + ‖q‖)) ^ 2 ≤ ‖qInt q (k + 1)‖ ^ 2 :=
      pow_le_pow_left₀ h1q.le (norm_qInt_ge_of_norm_lt_one hq (Nat.succ_pos k)) 2
    calc ‖x‖ ^ 2 * ‖q‖ ^ (k + 1) / ‖qInt q (k + 1)‖ ^ 2
        ≤ (‖x‖ ^ 2 * ‖q‖ ^ (k + 1)) / ((1 - ‖q‖) / (1 + ‖q‖)) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos h1q 2) hden_le
      _ = u * ‖q‖ ^ (k + 1) := by
          dsimp only [u]; rw [mul_pow, div_pow, div_pow]; field_simp

private lemma qMarkovAperyLHS_succ_mul_pow {q x : 𝕜} {k : ℕ} (hq : qInt q (k + 1) ≠ 0) (r : ℕ) :
    qMarkovAperyLHS q r (k + 1) * x ^ (2 * r) =
      ((q ^ (k + 1) + q ^ (2 * (k + 1))) / qInt q (k + 1) ^ 3) *
        (x ^ 2 * q ^ (k + 1) / qInt q (k + 1) ^ 2) ^ r := by
  rw [qMarkovAperyLHS_succ, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  have hpow1 : q ^ ((r + 1) * (k + 1)) = q ^ (k + 1) * q ^ ((k + 1) * r) := by
    rw [← pow_add]; congr 1; ring
  have hpow2 : q ^ ((r + 2) * (k + 1)) = q ^ (2 * (k + 1)) * q ^ ((k + 1) * r) := by
    rw [← pow_add]; congr 1; ring
  have hden : qInt q (k + 1) ^ (2 * r + 3) =
      qInt q (k + 1) ^ 3 * (qInt q (k + 1) ^ 2) ^ r := by
    rw [← pow_mul, ← pow_add, add_comm 3 (2 * r)]
  rw [hpow1, hpow2, hden, mul_comm (2 : ℕ) r]
  field_simp [hq]
  ring

/-- Power-series expansion in $x^{2r}$ of the LHS of Tauraso's $q$-Koecher--Leshchiner generating
function (`qKLgf.tex` lines 107–119) for `‖q‖ < 1` and `‖x‖ < (1 - ‖q‖) / (1 + ‖q‖)`. -/
theorem hasSum_qKoecherLeshchinerLHS_pow [CompleteSpace 𝕜] {q x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ‖x‖ < (1 - ‖q‖) / (1 + ‖q‖)) :
    HasSum (fun r : ℕ ↦ (∑' k : ℕ, qMarkovAperyLHS q r k) * x ^ (2 * r))
      (∑' k : ℕ, qKoecherLeshchinerLHS q x k) := by
  let u : ℝ := (‖x‖ * ((1 + ‖q‖) / (1 - ‖q‖))) ^ 2
  have hu_lt : u < 1 := by
    dsimp only [u]
    have hmul : ‖x‖ * ((1 + ‖q‖) / (1 - ‖q‖)) < 1 := by
      calc ‖x‖ * ((1 + ‖q‖) / (1 - ‖q‖)) < ((1 - ‖q‖) / (1 + ‖q‖)) * ((1 + ‖q‖) / (1 - ‖q‖)) :=
            mul_lt_mul_of_pos_right hx (by positivity)
        _ = 1 := by field_simp [(sub_pos.mpr hq).ne', (by positivity : 0 < 1 + ‖q‖).ne']
    exact pow_lt_one₀ (by positivity) hmul two_ne_zero
  let F : ℕ → ℕ → 𝕜 := fun k r ↦ qMarkovAperyLHS q r k * x ^ (2 * r)
  have hF_col : ∀ k : ℕ, HasSum (F k) (qKoecherLeshchinerLHS q x k) := fun k ↦ by
    cases k with
    | zero =>
      simp only [F, qMarkovAperyLHS_zero, zero_mul, qKoecherLeshchinerLHS_zero]
      exact hasSum_zero
    | succ k =>
      have hqk := qInt_ne_zero_of_norm_lt_one hq (Nat.succ_pos k)
      have hratio : ‖x ^ 2 * q ^ (k + 1) / qInt q (k + 1) ^ 2‖ < 1 :=
        norm_sq_mul_pow_div_qInt_sq_lt_one hq hx (k + 1)
      have hgeom := (hasSum_geometric_of_norm_lt_one hratio).mul_left
        ((q ^ (k + 1) + q ^ (2 * (k + 1))) / qInt q (k + 1) ^ 3)
      have hsum_eq : (q ^ (k + 1) + q ^ (2 * (k + 1))) / qInt q (k + 1) ^ 3 *
            (1 - x ^ 2 * q ^ (k + 1) / qInt q (k + 1) ^ 2)⁻¹ =
          qKoecherLeshchinerLHS q x (k + 1) := by
        have hne := qInt_sq_sub_mul_pow_ne_zero_of_norm_lt hq hx (Nat.succ_pos k)
        rw [qKoecherLeshchinerLHS_succ]
        field_simp [hqk, hne]
      rw [hsum_eq] at hgeom
      exact hgeom.congr_fun fun r ↦ qMarkovAperyLHS_succ_mul_pow (x := x) hqk r
  have hF_norm : Summable (fun p : ℕ × ℕ ↦ ‖Function.uncurry F p‖) := by
    let B : ℝ := 2 * ((1 + ‖q‖) / (1 - ‖q‖)) ^ 3
    have hprod_bound : Summable fun p : ℕ × ℕ ↦ B * ‖q‖ ^ p.1 * u ^ p.2 := by
      have hq_sum : Summable fun k : ℕ ↦ B * ‖q‖ ^ k :=
        (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left B
      have hu_sum : Summable fun r : ℕ ↦ u ^ r :=
        summable_geometric_of_lt_one (by dsimp only [u]; positivity) hu_lt
      exact hq_sum.mul_of_nonneg hu_sum (fun _ ↦ by positivity)
        (fun _ ↦ by dsimp only [u]; positivity)
    refine hprod_bound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨k, r⟩ ↦ ?_
    dsimp only [Function.uncurry, F]
    cases k with
    | zero =>
      simp only [qMarkovAperyLHS_zero, zero_mul, norm_zero]
      positivity
    | succ k =>
      have hqk := qInt_ne_zero_of_norm_lt_one hq (Nat.succ_pos k)
      rw [qMarkovAperyLHS_succ_mul_pow hqk r, norm_mul, norm_pow]
      have hlead : ‖(q ^ (k + 1) + q ^ (2 * (k + 1))) / qInt q (k + 1) ^ 3‖ ≤
          B * ‖q‖ ^ (k + 1) := by
        simpa only [qMarkovAperyLHS_succ, mul_zero, zero_add, one_mul, pow_one, mul_one,
          pow_zero, B] using norm_qMarkovAperyLHS_le hq 0 (k + 1)
      have hratio_le : ‖x ^ 2 * q ^ (k + 1) / qInt q (k + 1) ^ 2‖ ^ r ≤ u ^ r := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ r
        exact (norm_geom_ratio_le hq (k + 1)).trans (mul_le_of_le_one_right
          (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le))
      calc _ ≤ (B * ‖q‖ ^ (k + 1)) * u ^ r :=
            mul_le_mul hlead hratio_le (by positivity) (by positivity)
        _ = B * ‖q‖ ^ (k + 1) * u ^ r := by ring
  have hF_sum : Summable (Function.uncurry F) := hF_norm.of_norm
  have hF_row : ∀ r : ℕ, Summable (fun k : ℕ ↦ F k r) := fun r ↦
    (summable_qMarkovAperyLHS hq r).mul_right _
  have hcomm := hF_sum.tsum_comm' (fun k ↦ (hF_col k).summable) hF_row
  have hsum_r : Summable (fun r : ℕ ↦ ∑' k : ℕ, F k r) := hF_sum.prod_symm.prod
  have hsum_r' : Summable (fun r : ℕ ↦ (∑' k : ℕ, qMarkovAperyLHS q r k) * x ^ (2 * r)) :=
    hsum_r.congr fun _ ↦ tsum_mul_right
  have heq_val : (∑' r : ℕ, (∑' k : ℕ, qMarkovAperyLHS q r k) * x ^ (2 * r)) =
      ∑' k : ℕ, qKoecherLeshchinerLHS q x k := by
    calc (∑' r : ℕ, (∑' k : ℕ, qMarkovAperyLHS q r k) * x ^ (2 * r))
        = ∑' r : ℕ, ∑' k : ℕ, F k r := tsum_congr fun _ ↦ (tsum_mul_right).symm
      _ = ∑' k : ℕ, ∑' r : ℕ, F k r := hcomm
      _ = ∑' k : ℕ, qKoecherLeshchinerLHS q x k := tsum_congr fun k ↦ (hF_col k).tsum_eq
  exact heq_val ▸ hsum_r'.hasSum

private lemma qKoecherLeshchinerRHS_term_hasSum_pow {q x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ‖x‖ < (1 - ‖q‖) / (1 + ‖q‖)) (k : ℕ) :
    HasSum (fun r : ℕ ↦ qMarkovAperyRHS q r k * x ^ (2 * r)) (qKoecherLeshchinerRHS q x k) := by
  cases k with
  | zero =>
    simp only [qMarkovAperyRHS_zero, zero_mul, qKoecherLeshchinerRHS_zero]
    exact hasSum_zero
  | succ k =>
    have hqk := qInt_ne_zero_of_norm_lt_one hq (Nat.succ_pos k)
    have hratio : ‖x ^ 2 * q ^ (k + 1) / qInt q (k + 1) ^ 2‖ < 1 :=
      norm_sq_mul_pow_div_qInt_sq_lt_one hq hx (k + 1)
    let C : 𝕜 := ((-1 : 𝕜) ^ k * q ^ (k + 2).choose 2) /
      (qInt q (k + 1) ^ 3 * qBinom q (2 * (k + 1)) (k + 1))
    let rTerm : ℕ → 𝕜 := fun r ↦
      if r ≤ k then (-1 : 𝕜) ^ r * qHarmonicTwo q k r else 0
    let bTerm : ℕ → 𝕜 := fun j ↦
      if j = 0 then 1 + 3 * q ^ (k + 1) + q ^ (2 * (k + 1))
      else (1 + q ^ (k + 1)) ^ 2 * (q ^ (k + 1) / qInt q (k + 1) ^ 2) ^ j
    have hb_hasSum : HasSum (fun j : ℕ ↦ bTerm j * x ^ (2 * j))
        (((1 + 3 * q ^ (k + 1) + q ^ (2 * (k + 1))) * qInt q (k + 1) ^ 2 -
            x ^ 2 * q ^ (2 * (k + 1))) /
          (qInt q (k + 1) ^ 2 - x ^ 2 * q ^ (k + 1))) := by
      have hgeom := (hasSum_geometric_of_norm_lt_one hratio).mul_left ((1 + q ^ (k + 1)) ^ 2)
      have hgeom_shift : HasSum (fun j : ℕ ↦
          if j = 0 then (0 : 𝕜)
          else (1 + q ^ (k + 1)) ^ 2 * (x ^ 2 * q ^ (k + 1) / qInt q (k + 1) ^ 2) ^ j)
          ((1 + q ^ (k + 1)) ^ 2 * (1 - x ^ 2 * q ^ (k + 1) / qInt q (k + 1) ^ 2)⁻¹ -
            (1 + q ^ (k + 1)) ^ 2) := by
        have hgeom1 : HasSum (fun n : ℕ ↦
            (1 + q ^ (k + 1)) ^ 2 * (x ^ 2 * q ^ (k + 1) / qInt q (k + 1) ^ 2) ^ (n + 1))
            ((1 + q ^ (k + 1)) ^ 2 * (1 - x ^ 2 * q ^ (k + 1) / qInt q (k + 1) ^ 2)⁻¹ -
              (1 + q ^ (k + 1)) ^ 2) := by
          simpa only [Finset.sum_range_one, pow_zero, mul_one] using
            (hasSum_nat_add_iff' 1).mpr hgeom
        rw [← hasSum_nat_add_iff' 1]
        have hsum0 : (∑ i ∈ range 1, if i = 0 then (0 : 𝕜)
            else (1 + q ^ (k + 1)) ^ 2 * (x ^ 2 * q ^ (k + 1) / qInt q (k + 1) ^ 2) ^ i) = 0 := by
          simp
        rw [hsum0, sub_zero]
        exact hgeom1.congr_fun fun n ↦ by simp
      have hadd := (hasSum_ite_eq 0 (1 + 3 * q ^ (k + 1) + q ^ (2 * (k + 1)))).add hgeom_shift
      have hsum_val : (1 + 3 * q ^ (k + 1) + q ^ (2 * (k + 1))) +
            ((1 + q ^ (k + 1)) ^ 2 * (1 - x ^ 2 * q ^ (k + 1) / qInt q (k + 1) ^ 2)⁻¹ -
              (1 + q ^ (k + 1)) ^ 2) =
          ((1 + 3 * q ^ (k + 1) + q ^ (2 * (k + 1))) * qInt q (k + 1) ^ 2 -
              x ^ 2 * q ^ (2 * (k + 1))) /
            (qInt q (k + 1) ^ 2 - x ^ 2 * q ^ (k + 1)) := by
        have hne := qInt_sq_sub_mul_pow_ne_zero_of_norm_lt hq hx (Nat.succ_pos k)
        have h2k : q ^ (2 * (k + 1)) = (q ^ (k + 1)) ^ 2 := by rw [mul_comm 2 (k + 1), pow_mul]
        rw [h2k]
        set Q : 𝕜 := q ^ (k + 1)
        set I : 𝕜 := qInt q (k + 1)
        have hI : I ≠ 0 := hqk
        have hQne : I ^ 2 - x ^ 2 * Q ≠ 0 := hne
        have hdiv : (1 - x ^ 2 * Q / I ^ 2)⁻¹ = I ^ 2 / (I ^ 2 - x ^ 2 * Q) := by
          rw [inv_eq_iff_eq_inv, inv_div]
          field_simp [hI]
        rw [hdiv, eq_div_iff hQne, add_mul, sub_mul, mul_assoc ((1 + Q) ^ 2),
          div_mul_cancel₀ _ hQne]
        ring
      rw [hsum_val] at hadd
      refine hadd.congr_fun fun j ↦ ?_
      cases j with
      | zero => simp [bTerm]
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, bTerm]
        rw [div_pow, div_pow, mul_pow, ← pow_mul, mul_comm 2 (j + 1)]
        ring
    have hr_hasSum : HasSum (fun s : ℕ ↦ rTerm s * x ^ (2 * s))
        (∏ m ∈ Icc 1 k, (1 - x ^ 2 * q ^ m / qInt q m ^ 2)) := by
      rw [prod_one_sub_sq_mul_qInt_sq q x k]
      have hfin : (∑ s ∈ range (k + 1), (-1 : 𝕜) ^ s * qHarmonicTwo q k s * x ^ (2 * s)) =
          ∑ s ∈ range (k + 1), rTerm s * x ^ (2 * s) :=
        sum_congr rfl fun s hs ↦ by
          dsimp only [rTerm]
          rw [ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hs))]
      rw [hfin]
      exact hasSum_sum_of_ne_finset_zero fun s hs ↦ by
        dsimp only [rTerm]
        rw [ite_eq_right (by simpa [mem_range, Nat.lt_succ_iff] using hs), zero_mul]
    have hb_norm : Summable fun j : ℕ ↦ ‖bTerm j * x ^ (2 * j)‖ := by
      have hnorm : Summable fun j : ℕ ↦
          ‖(1 + q ^ (k + 1)) ^ 2‖ * ‖x ^ 2 * q ^ (k + 1) / qInt q (k + 1) ^ 2‖ ^ j :=
        (summable_geometric_of_lt_one (norm_nonneg _) hratio).mul_left _
      have hev : ∀ j : ℕ, 1 ≤ j →
          ‖bTerm j * x ^ (2 * j)‖ =
            ‖(1 + q ^ (k + 1)) ^ 2‖ * ‖x ^ 2 * q ^ (k + 1) / qInt q (k + 1) ^ 2‖ ^ j := by
        intro j hj
        dsimp only [bTerm]
        rw [ite_eq_right (by omega), norm_mul, norm_mul, mul_assoc]
        congr 1
        rw [← norm_pow _ j, ← norm_mul]
        congr 1
        rw [div_pow, div_pow, mul_pow, ← pow_mul, mul_comm 2 j]
        ring
      rw [← summable_nat_add_iff 1] at hnorm ⊢
      exact hnorm.congr fun j ↦ (hev (j + 1) (Nat.succ_pos j)).symm
    have hr_norm : Summable fun s : ℕ ↦ ‖rTerm s * x ^ (2 * s)‖ :=
      summable_of_ne_finset_zero (s := range (k + 1)) fun s hs ↦ by
        dsimp only [rTerm]
        rw [ite_eq_right (by simpa [mem_range, Nat.lt_succ_iff] using hs), zero_mul, norm_zero]
    have hmul := (hasSum_sum_range_mul_of_summable_norm'
      hb_norm hb_hasSum.summable hr_norm hr_hasSum.summable).mul_left C
    have hprod_eq : C * ((∑' j : ℕ, bTerm j * x ^ (2 * j)) *
          (∑' s : ℕ, rTerm s * x ^ (2 * s))) = qKoecherLeshchinerRHS q x (k + 1) := by
      rw [hb_hasSum.tsum_eq, hr_hasSum.tsum_eq]
      dsimp only [C]
      rw [qKoecherLeshchinerRHS_succ, mul_assoc]
    rw [hprod_eq] at hmul
    refine hmul.congr_fun fun r ↦ ?_
    rw [Finset.mul_sum]
    have hterm_eq : ∀ j ∈ range (r + 1),
        C * ((bTerm j * x ^ (2 * j)) * (rTerm (r - j) * x ^ (2 * (r - j)))) =
          (C * (bTerm j * rTerm (r - j))) * x ^ (2 * r) := fun j hj ↦ by
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hexp : 2 * j + 2 * (r - j) = 2 * r := by omega
      calc C * ((bTerm j * x ^ (2 * j)) * (rTerm (r - j) * x ^ (2 * (r - j))))
          = (C * (bTerm j * rTerm (r - j))) * (x ^ (2 * j) * x ^ (2 * (r - j))) := by ring
        _ = (C * (bTerm j * rTerm (r - j))) * x ^ (2 * r) := by rw [← pow_add, hexp]
    rw [sum_congr rfl hterm_eq, ← sum_mul, ← mul_sum]
    congr 1
    rw [sum_range_succ']
    have h0 : bTerm 0 * rTerm (r - 0) =
        (-1 : 𝕜) ^ r * ((1 + 3 * q ^ (k + 1) + q ^ (2 * (k + 1))) * qHarmonicTwo q k r) := by
      dsimp only [bTerm, rTerm]
      rw [ite_eq_left rfl, Nat.sub_zero]
      by_cases hrk : r ≤ k
      · rw [ite_eq_left hrk]; ring
      · rw [ite_eq_right hrk, qHarmonicTwo_eq_zero_of_lt q (by omega : k < r), mul_zero, mul_zero]
    have htail : ∑ j ∈ range r, bTerm (j + 1) * rTerm (r - (j + 1)) =
        (-1 : 𝕜) ^ r * ((1 + q ^ (k + 1)) ^ 2 * ∑ j ∈ Icc 1 r,
          (-1 : 𝕜) ^ j * q ^ ((k + 1) * j) / qInt q (k + 1) ^ (2 * j) *
            qHarmonicTwo q k (r - j)) := by
      rw [show Icc 1 r = Ico 1 (r + 1) by ext j; simp only [mem_Icc, mem_Ico]; omega,
        Finset.sum_Ico_eq_sum_range, show r + 1 - 1 = r by omega, mul_sum, mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjr : j < r := mem_range.mp hj
      dsimp only [bTerm, rTerm]
      rw [ite_eq_right (Nat.succ_ne_zero j), show 1 + j = j + 1 by ring]
      have hsign : (-1 : 𝕜) ^ r * (-1 : 𝕜) ^ (j + 1) = (-1 : 𝕜) ^ (r - (j + 1)) := by
        rw [← pow_add, show r + (j + 1) = (r - (j + 1)) + 2 * (j + 1) by omega,
          pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      by_cases hsub : r - (j + 1) ≤ k
      · rw [ite_eq_left hsub, div_pow, ← pow_mul, ← hsign]
        ring
      · rw [ite_eq_right hsub, qHarmonicTwo_eq_zero_of_lt q (by omega : k < r - (j + 1))]
        ring
    rw [h0, htail, qMarkovAperyRHS_succ]
    dsimp only [C]
    rw [pow_add (-1 : 𝕜) k r]
    ring

/-- Power-series expansion in $x^{2r}$ of the RHS of Tauraso's $q$-Koecher--Leshchiner generating
function (`qKLgf.tex` lines 107–119) for `‖q‖ < 1` and `‖x‖ < (1 - ‖q‖) / (1 + ‖q‖)`. -/
theorem hasSum_qKoecherLeshchinerRHS_pow [CompleteSpace 𝕜] {q x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ‖x‖ < (1 - ‖q‖) / (1 + ‖q‖)) :
    HasSum (fun r : ℕ ↦ (∑' k : ℕ, qMarkovAperyRHS q r k) * x ^ (2 * r))
      (∑' k : ℕ, qKoecherLeshchinerRHS q x k) := by
  let u : ℝ := (‖x‖ * ((1 + ‖q‖) / (1 - ‖q‖))) ^ 2
  have hu_lt : u < 1 := by
    dsimp only [u]
    have hmul : ‖x‖ * ((1 + ‖q‖) / (1 - ‖q‖)) < 1 := by
      calc ‖x‖ * ((1 + ‖q‖) / (1 - ‖q‖)) < ((1 - ‖q‖) / (1 + ‖q‖)) * ((1 + ‖q‖) / (1 - ‖q‖)) :=
            mul_lt_mul_of_pos_right hx (by positivity)
        _ = 1 := by field_simp [(sub_pos.mpr hq).ne', (by positivity : 0 < 1 + ‖q‖).ne']
    exact pow_lt_one₀ (by positivity) hmul two_ne_zero
  obtain ⟨c, hc, hbin⟩ := exists_pos_le_norm_qBinom_of_norm_lt_one hq
  have h1q : 0 < (1 - ‖q‖) / (1 + ‖q‖) := div_pos (sub_pos.mpr hq) (by positivity)
  let E : ℝ := Real.exp (((1 + ‖q‖) / (1 - ‖q‖)) ^ 2 / (1 - ‖q‖))
  let C₀ : ℝ := ((1 + ‖q‖) / (1 - ‖q‖)) ^ 3 / c * E
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀, E]; positivity
  let G : ℕ → ℕ → 𝕜 := fun k r ↦ qMarkovAperyRHS q r k * x ^ (2 * r)
  have hG_col : ∀ k : ℕ, HasSum (G k) (qKoecherLeshchinerRHS q x k) :=
    qKoecherLeshchinerRHS_term_hasSum_pow hq hx
  let v : ℝ := max (‖x‖ ^ 2) u
  have hv_nn : 0 ≤ v := le_max_of_le_left (sq_nonneg _)
  have hv_lt : v < 1 := max_lt (by
    have hlt1 : (1 - ‖q‖) / (1 + ‖q‖) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [norm_nonneg q]
    exact pow_lt_one₀ (norm_nonneg x) (hx.trans_le hlt1) two_ne_zero) hu_lt
  have hG_norm : Summable (fun p : ℕ × ℕ ↦ ‖Function.uncurry G p‖) := by
    have hq_sum : Summable fun k : ℕ ↦ (5 * C₀) * ‖q‖ ^ k :=
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (5 * C₀)
    have hv_sum : Summable fun r : ℕ ↦ ((r : ℝ) + 1) * v ^ r := by
      have hv_norm : ‖v‖ < 1 := by simpa only [Real.norm_of_nonneg hv_nn] using hv_lt
      have h1 : Summable fun r : ℕ ↦ (r : ℝ) * v ^ r := by
        simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hv_norm
      have h2 : Summable fun r : ℕ ↦ v ^ r := summable_geometric_of_lt_one hv_nn hv_lt
      exact (h1.add h2).congr fun r ↦ by ring
    have hprod_bound : Summable fun p : ℕ × ℕ ↦
        (5 * C₀ * ‖q‖ ^ p.1) * (((p.2 : ℝ) + 1) * v ^ p.2) :=
      hq_sum.mul_of_nonneg hv_sum (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine hprod_bound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨k, r⟩ ↦ ?_
    dsimp only [Function.uncurry, G]
    cases k with
    | zero =>
      simp only [qMarkovAperyRHS_zero, zero_mul, norm_zero]
      positivity
    | succ k =>
      have hpref : ‖((-1 : 𝕜) ^ (k + r) * q ^ (k + 2).choose 2) /
            (qInt q (k + 1) ^ 3 * qBinom q (2 * (k + 1)) (k + 1))‖ ≤
          (((1 + ‖q‖) / (1 - ‖q‖)) ^ 3 / c) * ‖q‖ ^ (k + 1) := by
        rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
          norm_mul, norm_pow]
        exact norm_qMarkovApery_prefix_le hq hc hbin k
      have h13 : ‖1 + 3 * q ^ (k + 1) + q ^ (2 * (k + 1))‖ ≤ 5 :=
        norm_one_add_three_mul_add_le' hq (k + 1)
      have hpref2 : ‖(1 + q ^ (k + 1)) ^ 2‖ ≤ 4 := norm_one_add_pow_sq_le' hq (k + 1)
      have hterm1 : ‖(1 + 3 * q ^ (k + 1) + q ^ (2 * (k + 1))) * qHarmonicTwo q k r‖ *
            ‖x‖ ^ (2 * r) ≤ 5 * E * v ^ r := by
        rw [norm_mul, pow_mul ‖x‖ 2 r]
        exact mul_le_mul
          (mul_le_mul h13 (norm_qHarmonicTwo_le_exp_of_norm_lt_one hq k r) (norm_nonneg _)
            (by positivity))
          (pow_le_pow_left₀ (sq_nonneg _) (le_max_left _ _) r) (by positivity) (by positivity)
      have hsum_j : ‖∑ j ∈ Icc 1 r, (-1 : 𝕜) ^ j * q ^ ((k + 1) * j) /
            qInt q (k + 1) ^ (2 * j) * qHarmonicTwo q k (r - j)‖ * ‖x‖ ^ (2 * r) ≤
          E * (r : ℝ) * v ^ r := by
        have hmul_j : ∀ j ∈ Icc 1 r,
            ‖(-1 : 𝕜) ^ j * q ^ ((k + 1) * j) / qInt q (k + 1) ^ (2 * j) *
                qHarmonicTwo q k (r - j)‖ * ‖x‖ ^ (2 * r) ≤
              E * v ^ r := fun j hj ↦ by
          have hjr := (mem_Icc.mp hj).2
          rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
            norm_pow, norm_pow]
          have hhexp : 2 * r = 2 * j + 2 * (r - j) := by omega
          have hpow_x : ‖x‖ ^ (2 * r) = (‖x‖ ^ 2) ^ j * (‖x‖ ^ 2) ^ (r - j) := by
            rw [hhexp, pow_add, pow_mul, pow_mul]
          have hfrac_x : ‖q‖ ^ ((k + 1) * j) / ‖qInt q (k + 1)‖ ^ (2 * j) *
                (‖x‖ ^ 2) ^ j ≤ u ^ j := by
            have hden : ((1 - ‖q‖) / (1 + ‖q‖)) ^ (2 * j) ≤ ‖qInt q (k + 1)‖ ^ (2 * j) :=
              pow_le_pow_left₀ h1q.le (norm_qInt_ge_of_norm_lt_one hq (Nat.succ_pos k)) _
            have hqpow : ‖q‖ ^ ((k + 1) * j) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
            calc _ ≤ 1 / ((1 - ‖q‖) / (1 + ‖q‖)) ^ (2 * j) * (‖x‖ ^ 2) ^ j :=
                  mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hqpow
                    (pow_pos h1q _) hden) (by positivity)
              _ = u ^ j := by
                  dsimp only [u]
                  rw [← pow_mul, ← pow_mul, mul_pow, div_pow, div_pow]
                  field_simp
          have huv_le : u ^ j * (‖x‖ ^ 2) ^ (r - j) ≤ v ^ r := by
            calc u ^ j * (‖x‖ ^ 2) ^ (r - j)
                ≤ v ^ j * v ^ (r - j) := mul_le_mul
                    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) j)
                    (pow_le_pow_left₀ (sq_nonneg _) (le_max_left _ _) (r - j))
                    (by positivity) (pow_nonneg hv_nn j)
              _ = v ^ (j + (r - j)) := (pow_add v j (r - j)).symm
              _ = v ^ r := by rw [Nat.add_sub_cancel' hjr]
          calc _ = ‖qHarmonicTwo q k (r - j)‖ *
                  (‖q‖ ^ ((k + 1) * j) / ‖qInt q (k + 1)‖ ^ (2 * j) * (‖x‖ ^ 2) ^ j) *
                  (‖x‖ ^ 2) ^ (r - j) := by rw [hpow_x]; ring
            _ ≤ E * u ^ j * (‖x‖ ^ 2) ^ (r - j) :=
                mul_le_mul
                  (mul_le_mul (norm_qHarmonicTwo_le_exp_of_norm_lt_one hq k (r - j)) hfrac_x
                    (by positivity) (Real.exp_pos _).le)
                  (le_refl _) (by positivity) (by positivity)
            _ = E * (u ^ j * (‖x‖ ^ 2) ^ (r - j)) := by ring
            _ ≤ E * v ^ r := mul_le_mul_of_nonneg_left huv_le (Real.exp_pos _).le
        calc _ ≤ (∑ j ∈ Icc 1 r, ‖(-1 : 𝕜) ^ j * q ^ ((k + 1) * j) /
                qInt q (k + 1) ^ (2 * j) * qHarmonicTwo q k (r - j)‖) * ‖x‖ ^ (2 * r) :=
              mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
          _ = ∑ j ∈ Icc 1 r, ‖(-1 : 𝕜) ^ j * q ^ ((k + 1) * j) /
                qInt q (k + 1) ^ (2 * j) * qHarmonicTwo q k (r - j)‖ * ‖x‖ ^ (2 * r) :=
              sum_mul _ _ _
          _ ≤ ∑ _j ∈ Icc 1 r, E * v ^ r := sum_le_sum hmul_j
          _ = E * (r : ℝ) * v ^ r := by
              rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
      have hterm2 : ‖(1 + q ^ (k + 1)) ^ 2 * ∑ j ∈ Icc 1 r,
            (-1 : 𝕜) ^ j * q ^ ((k + 1) * j) / qInt q (k + 1) ^ (2 * j) *
              qHarmonicTwo q k (r - j)‖ * ‖x‖ ^ (2 * r) ≤
          4 * E * (r : ℝ) * v ^ r := by
        rw [norm_mul, mul_assoc ‖(1 + q ^ (k + 1)) ^ 2‖]
        calc _ ≤ 4 * (E * (r : ℝ) * v ^ r) :=
              mul_le_mul hpref2 hsum_j (by positivity) (by positivity)
          _ = 4 * E * (r : ℝ) * v ^ r := by ring
      have hinn : ‖(1 + 3 * q ^ (k + 1) + q ^ (2 * (k + 1))) * qHarmonicTwo q k r +
            (1 + q ^ (k + 1)) ^ 2 * ∑ j ∈ Icc 1 r,
              (-1 : 𝕜) ^ j * q ^ ((k + 1) * j) / qInt q (k + 1) ^ (2 * j) *
                qHarmonicTwo q k (r - j)‖ * ‖x‖ ^ (2 * r) ≤
          5 * E * ((r : ℝ) + 1) * v ^ r := by
        have htri : ‖(1 + 3 * q ^ (k + 1) + q ^ (2 * (k + 1))) * qHarmonicTwo q k r +
              (1 + q ^ (k + 1)) ^ 2 * ∑ j ∈ Icc 1 r,
                (-1 : 𝕜) ^ j * q ^ ((k + 1) * j) / qInt q (k + 1) ^ (2 * j) *
                  qHarmonicTwo q k (r - j)‖ * ‖x‖ ^ (2 * r) ≤
            5 * E * v ^ r + 4 * E * (r : ℝ) * v ^ r := by
          calc _ ≤ (‖(1 + 3 * q ^ (k + 1) + q ^ (2 * (k + 1))) * qHarmonicTwo q k r‖ +
                ‖(1 + q ^ (k + 1)) ^ 2 * ∑ j ∈ Icc 1 r,
                  (-1 : 𝕜) ^ j * q ^ ((k + 1) * j) / qInt q (k + 1) ^ (2 * j) *
                    qHarmonicTwo q k (r - j)‖) * ‖x‖ ^ (2 * r) :=
                mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
            _ = ‖(1 + 3 * q ^ (k + 1) + q ^ (2 * (k + 1))) * qHarmonicTwo q k r‖ * ‖x‖ ^ (2 * r) +
                ‖(1 + q ^ (k + 1)) ^ 2 * ∑ j ∈ Icc 1 r,
                  (-1 : 𝕜) ^ j * q ^ ((k + 1) * j) / qInt q (k + 1) ^ (2 * j) *
                    qHarmonicTwo q k (r - j)‖ * ‖x‖ ^ (2 * r) := add_mul _ _ _
            _ ≤ 5 * E * v ^ r + 4 * E * (r : ℝ) * v ^ r := add_le_add hterm1 hterm2
        have hr1 : 5 * E * v ^ r + 4 * E * (r : ℝ) * v ^ r ≤ 5 * E * ((r : ℝ) + 1) * v ^ r := by
          have : 0 ≤ E * (r : ℝ) * v ^ r := by positivity
          linarith
        exact htri.trans hr1
      rw [qMarkovAperyRHS_succ, mul_assoc, norm_mul, norm_mul, norm_pow x (2 * r)]
      calc _ ≤ ((((1 + ‖q‖) / (1 - ‖q‖)) ^ 3 / c) * ‖q‖ ^ (k + 1)) *
              (5 * E * ((r : ℝ) + 1) * v ^ r) :=
            mul_le_mul hpref hinn (by positivity) (by positivity)
        _ = 5 * C₀ * ‖q‖ ^ (k + 1) * (((r : ℝ) + 1) * v ^ r) := by dsimp only [C₀]; ring
  have hG_sum : Summable (Function.uncurry G) := hG_norm.of_norm
  have hG_row : ∀ r : ℕ, Summable (fun k : ℕ ↦ G k r) := fun r ↦
    (summable_qMarkovAperyRHS hq r).mul_right _
  have hcomm := hG_sum.tsum_comm' (fun k ↦ (hG_col k).summable) hG_row
  have hsum_r : Summable (fun r : ℕ ↦ ∑' k : ℕ, G k r) := hG_sum.prod_symm.prod
  have hsum_r' : Summable (fun r : ℕ ↦ (∑' k : ℕ, qMarkovAperyRHS q r k) * x ^ (2 * r)) :=
    hsum_r.congr fun _ ↦ tsum_mul_right
  have heq_val : (∑' r : ℕ, (∑' k : ℕ, qMarkovAperyRHS q r k) * x ^ (2 * r)) =
      ∑' k : ℕ, qKoecherLeshchinerRHS q x k := by
    calc (∑' r : ℕ, (∑' k : ℕ, qMarkovAperyRHS q r k) * x ^ (2 * r))
        = ∑' r : ℕ, ∑' k : ℕ, G k r := tsum_congr fun _ ↦ (tsum_mul_right).symm
      _ = ∑' k : ℕ, ∑' r : ℕ, G k r := hcomm
      _ = ∑' k : ℕ, qKoecherLeshchinerRHS q x k := tsum_congr fun k ↦ (hG_col k).tsum_eq
  exact heq_val ▸ hsum_r'.hasSum

end PowerSeriesEquivalence

section PowerSeriesNontrivial

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- Uniqueness of even power-series coefficients on a nontrivial complete normed field `𝕜`:
if two series $\sum_{r=0}^\infty a_r x^{2r}$ and $\sum_{r=0}^\infty b_r x^{2r}$ converge to the
same value $g(x)$ on an open ball $\lVert x \rVert < R$ ($R > 0$), then $a_r = b_r$ for every
$r \in \mathbb{N}$. -/
theorem eq_of_hasSum_mul_pow_two_mul_normed
    {a b : ℕ → 𝕜} {g : 𝕜 → 𝕜} {R : ℝ} (hR : 0 < R)
    (ha : ∀ {x : 𝕜}, ‖x‖ < R → HasSum (fun r : ℕ ↦ a r * x ^ (2 * r)) (g x))
    (hb : ∀ {x : 𝕜}, ‖x‖ < R → HasSum (fun r : ℕ ↦ b r * x ^ (2 * r)) (g x))
    (r : ℕ) : a r = b r := by
  let c : ℕ → 𝕜 := fun k ↦ a k - b k
  have hc : ∀ {x : 𝕜}, ‖x‖ < R → HasSum (fun k : ℕ ↦ c k * x ^ (2 * k)) 0 :=
    fun hx ↦ by simpa only [c, sub_mul, sub_self] using (ha hx).sub (hb hx)
  obtain ⟨x₁, hx₁_pos, hx₁_lt⟩ := NormedField.exists_norm_lt 𝕜 hR
  have hx₁_ne : x₁ ≠ 0 := norm_pos_iff.mp hx₁_pos
  have hten₁ : Tendsto (fun k : ℕ ↦ c k * x₁ ^ (2 * k)) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact (hc hx₁_lt).summable.tendsto_cofinite_zero
  have hten₁_norm : Tendsto (fun k : ℕ ↦ ‖c k * x₁ ^ (2 * k)‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hten₁.norm
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hten₁_norm.eventually (gt_mem_nhds (one_pos : (0 : ℝ) < 1)))
  let M : ℝ := 1 + ∑ i ∈ range K, ‖c i * x₁ ^ (2 * i)‖
  have hM_bound : ∀ k : ℕ, ‖c k * x₁ ^ (2 * k)‖ ≤ M := fun k ↦ by
    by_cases hk : k < K
    · exact (single_le_sum (fun i _ ↦ norm_nonneg (c i * x₁ ^ (2 * i)))
        (mem_range.mpr hk)).trans (le_add_of_nonneg_left zero_le_one)
    · exact (hK k (Nat.le_of_not_lt hk)).le.trans
        (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ norm_nonneg _))
  obtain ⟨y, hy⟩ := NormedField.exists_lt_norm 𝕜 2
  have hy_pos : 0 < ‖y‖ := by linarith
  let w : 𝕜 := y⁻¹
  have hw_pos : 0 < ‖w‖ := by rw [norm_inv]; exact inv_pos.mpr hy_pos
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
  have hw_le : ‖w‖ ≤ 1 / 2 := by
    rw [norm_inv, one_div]
    exact (inv_le_inv₀ hy_pos (by norm_num)).mpr hy.le
  have hw_lt : ‖w‖ < 1 := hw_le.trans_lt (by norm_num)
  let xSeq : ℕ → 𝕜 := fun N ↦ x₁ * w ^ (N + 1)
  have hxSeq_ne : ∀ N : ℕ, xSeq N ≠ 0 := fun N ↦ mul_ne_zero hx₁_ne (pow_ne_zero _ hw_ne)
  have hxSeq_lt : ∀ N : ℕ, ‖xSeq N‖ < R := fun N ↦ by
    dsimp only [xSeq]
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right hx₁_pos.le (pow_le_one₀ hw_pos.le hw_lt.le)).trans_lt
      (by linarith [hx₁_lt])
  have hxSeq_tendsto : Tendsto xSeq atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow : Tendsto (fun N : ℕ ↦ ‖x₁‖ * ‖w‖ ^ (N + 1)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hw_pos.le hw_lt).comp
          (tendsto_add_atTop_nat 1)).const_mul ‖x₁‖
    exact hpow.congr fun N ↦ by dsimp only [xSeq]; rw [norm_mul, norm_pow]
  suffices hzero : ∀ k : ℕ, c k = 0 by exact sub_eq_zero.mp (hzero r)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have htail_zero : ∀ {x : 𝕜}, x ≠ 0 → ‖x‖ < R →
        (∑' j : ℕ, c (j + k) * x ^ (2 * j)) = 0 := by
      intro x hx0 hxR
      have hsplit := (hc hxR).summable.sum_add_tsum_nat_add k
      rw [(hc hxR).tsum_eq,
        sum_eq_zero (fun i hi ↦ by simp [ih i (mem_range.mp hi)]), zero_add] at hsplit
      have hfactor : (∑' j : ℕ, c (j + k) * x ^ (2 * (j + k))) =
          x ^ (2 * k) * ∑' j : ℕ, c (j + k) * x ^ (2 * j) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        have hexp : 2 * (j + k) = 2 * k + 2 * j := by omega
        rw [hexp, pow_add]; ring
      rw [hfactor] at hsplit
      exact (mul_eq_zero.mp hsplit).resolve_left (pow_ne_zero (2 * k) hx0)
    have hdom : Summable fun j : ℕ ↦ (M / ‖x₁‖ ^ (2 * k)) * (1 / 4 : ℝ) ^ j :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have htannery : Tendsto (fun N : ℕ ↦ ∑' j : ℕ, c (j + k) * xSeq N ^ (2 * j))
        atTop (𝓝 (∑' j : ℕ, c (j + k) * (0 : 𝕜) ^ (2 * j))) := by
      refine tendsto_tsum_of_dominated_convergence hdom
        (fun j ↦ (hxSeq_tendsto.pow (2 * j)).const_mul (c (j + k))) ?_
      refine Eventually.of_forall fun N j ↦ ?_
      have hx1_pow_ne : ‖x₁‖ ^ (2 * (j + k)) ≠ 0 := pow_ne_zero _ hx₁_pos.ne'
      have hx1_split : ‖x₁‖ ^ (2 * (j + k)) = ‖x₁‖ ^ (2 * k) * ‖x₁‖ ^ (2 * j) := by
        rw [← pow_add, show 2 * k + 2 * j = 2 * (j + k) by omega]
      have hsplit_norm : ‖c (j + k) * xSeq N ^ (2 * j)‖ =
          (‖c (j + k) * x₁ ^ (2 * (j + k))‖ / ‖x₁‖ ^ (2 * k)) * ‖w‖ ^ (2 * (N + 1) * j) := by
        dsimp only [xSeq]
        rw [norm_mul, norm_pow, norm_mul, norm_pow, mul_pow, ← pow_mul, norm_mul, norm_pow]
        rw [hx1_split]
        field_simp [hx₁_pos.ne']
        ring
      have hpow_w : ‖w‖ ^ (2 * (N + 1) * j) ≤ (1 / 4 : ℝ) ^ j := by
        calc ‖w‖ ^ (2 * (N + 1) * j)
            ≤ (1 / 2 : ℝ) ^ (2 * (N + 1) * j) := pow_le_pow_left₀ hw_pos.le hw_le _
          _ ≤ (1 / 2 : ℝ) ^ (2 * j) := pow_le_pow_of_le_one (by norm_num) (by norm_num)
                (by nlinarith)
          _ = (1 / 4 : ℝ) ^ j := by rw [pow_mul]; norm_num
      rw [hsplit_norm]
      exact mul_le_mul (div_le_div_of_nonneg_right (hM_bound (j + k)) (by positivity)) hpow_w
        (by positivity) (by positivity)
    have hconst : Tendsto (fun N : ℕ ↦ ∑' j : ℕ, c (j + k) * xSeq N ^ (2 * j)) atTop (𝓝 0) := by
      simp_rw [fun N ↦ htail_zero (hxSeq_ne N) (hxSeq_lt N)]
      exact tendsto_const_nhds
    have hlim_eq := tendsto_nhds_unique htannery hconst
    have htsum_zero : (∑' j : ℕ, c (j + k) * (0 : 𝕜) ^ (2 * j)) = c k := by
      rw [tsum_eq_single 0]
      · simp
      · intro j hj
        have h2j : 2 * j ≠ 0 := by omega
        simp [zero_pow h2j]
    rwa [htsum_zero] at hlim_eq

/-- Equivalence (`qKLgf.tex` lines 107–119): over any nontrivial complete normed field `𝕜` and any
`q` with `‖q‖ < 1`, the $q$-Koecher--Leshchiner generating function identity holds on the disk
`‖x‖ < (1 - ‖q‖) / (1 + ‖q‖)` if and only if the $q$-Markov--Apéry identity
`\eqref{qMarkovAperyr}` holds for every $r \in \mathbb{N}$. -/
theorem tsum_qKoecherLeshchiner_iff_forall_qMarkovApery {q : 𝕜} (hq : ‖q‖ < 1) :
    (∀ x : 𝕜, ‖x‖ < (1 - ‖q‖) / (1 + ‖q‖) →
        ∑' k : ℕ, qKoecherLeshchinerLHS q x k = ∑' k : ℕ, qKoecherLeshchinerRHS q x k) ↔
      ∀ r : ℕ, ∑' k : ℕ, qMarkovAperyLHS q r k = ∑' k : ℕ, qMarkovAperyRHS q r k := by
  constructor
  · intro hKL r
    have hR : 0 < (1 - ‖q‖) / (1 + ‖q‖) := div_pos (sub_pos.mpr hq) (by positivity)
    exact eq_of_hasSum_mul_pow_two_mul_normed hR
      (g := fun x ↦ ∑' k : ℕ, qKoecherLeshchinerLHS q x k)
      (fun hx ↦ hasSum_qKoecherLeshchinerLHS_pow hq hx)
      (fun hx ↦ (hKL _ hx).symm ▸ hasSum_qKoecherLeshchinerRHS_pow hq hx) r
  · intro hMA x hx
    have hL := hasSum_qKoecherLeshchinerLHS_pow hq hx
    have hR := hasSum_qKoecherLeshchinerRHS_pow hq hx
    simp_rw [hMA] at hL
    exact hL.unique hR

end PowerSeriesNontrivial

end Papers.arxiv_2511_18034
