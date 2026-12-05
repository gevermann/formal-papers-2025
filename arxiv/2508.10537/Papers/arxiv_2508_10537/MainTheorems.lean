module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacobus Conradi, Ivor van der Hoog, Thijs
   van der Horst, Tim Ophelders, "Computing the Fréchet Distance When Just One Curve is
   $c$-Packed: A Simple Almost-Tight Algorithm", arXiv:2508.10537,
   https://arxiv.org/abs/2508.10537. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10537.Algorithms
public import Papers.arxiv_2508_10537.ExponentialApprox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Main Theorems: Almost-Tight Fréchet Approximation Under One-Sided $c$-Packedness

This module assembles Algorithm 2 (`ApproxFréchetDistance`) from `ExponentialApprox` and
`RefineUpperBound`, and proves the headline theorems of Conradi, van der Hoog, van der Horst,
and Ophelders (`arXiv:2508.10537`):

## Main definitions
* `Papers.arxiv_2508_10537.approxFrechetDistanceM` — the packedness-oblivious
  `(1 + ε)`-approximation algorithm `ApproxFréchetDistance(P, Q, ε)` (`main.tex` lines 666–670).

## Main results
* `Papers.arxiv_2508_10537.thm_main` — **Theorem 1** (`thm:main`, `main.tex` lines 208–215 &
  656): `ApproxFréchetDistance(P, Q, ε)` computes `Δ` with `d_F(P, Q) ≤ Δ ≤ (1 + ε) * d_F(P, Q)`
  in `O(d * c * ((n + m) / ε) * log((n + m) / ε))` time without knowing `c` or which curve is
  `c`-packed.
* `Papers.arxiv_2508_10537.approxFrechetPolynomialM_of_linear_bound` — Section 4.1 corollary of
  Lemma 7 (`main.tex` lines 539–541): given any linear upper bound `Δ⁺ ≤ C₁ * (n + m) * d_F(P, Q)`,
  Algorithm 1 runs in `O(d * c * ((n + m) / ε) * log((n + m) / ε))` time.
* `Papers.arxiv_2508_10537.thm_weaker_main` — **Theorem 3** (`thm:weaker_main`, `main.tex`
  lines 544–549): the Section 4.1 weaker-dimensional bound.

## References
* J. Conradi, I. van der Hoog, T. van der Horst, T. Ophelders,
  *Computing the Fréchet Distance When Just One Curve is $c$-Packed: A Simple Almost-Tight
  Algorithm*, `arXiv:2508.10537` (2025).
-/

namespace Papers.arxiv_2508_10537

open Cslib.Algorithms.Lean

public section

private theorem half_le_log_two_main : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h
  exact h

private theorem log_two_le_one_main : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private theorem log_ten_le_four_main : Real.log 10 ≤ 4 := by
  have h : Real.log 10 ≤ Real.log ((2 : ℝ) ^ 4) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h
  norm_num at h
  linarith [log_two_le_one_main]

/-- The main `(1 + ε)`-approximation algorithm `ApproxFréchetDistance(P, Q, ε)` from Algorithm 2
(`main.tex` lines 666–670). Takes only the two curves `P, Q` and precision `ε ∈ (0, 1]` — it is
completely oblivious to the packedness parameter `c` and to which curve is `c`-packed. -/
noncomputable def approxFrechetDistanceM {d : ℕ} (P Q : PolygonalCurve d) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) : TimeM ℕ ℝ := by
  classical
  let expRes := exponentialApproxM P Q
  let Δplus := expRes.ret
  exact if h0 : Δplus = 0 then
    ⟨0, expRes.time⟩
  else
    have hpos : 0 < frechetDist P Q := by
      have hne : frechetDist P Q ≠ 0 := by
        intro hzero
        exact h0 ((exponentialApprox_eq_zero_iff P Q).mpr hzero)
      exact lt_of_le_of_ne (frechetDist_nonneg P Q) hne.symm
    have hle : frechetDist P Q ≤ Δplus := frechetDist_le_exponentialApprox P Q
    let refRes := refineUpperBoundM P Q Δplus (ε / 3) hpos hle (by positivity) (by linarith)
    ⟨refRes.ret, expRes.time + refRes.time⟩

/-- **Theorem 1 (`thm:main`, `main.tex` L208–215 & L656)**: Let `P` and `Q` be polygonal curves in
`ℝ^d` (`d ≥ 1`) with `n` and `m` vertices, and suppose `P` or `Q` is `c`-packed for some unknown
`c ≥ 1`. For any `ε ∈ (0, 1]`, `ApproxFréchetDistance(P, Q, ε)` computes a value `Δ` with
`d_F(P, Q) ≤ Δ ≤ (1 + ε) * d_F(P, Q)` in
`O(d * c * ((n + m) / ε) * log((n + m) / ε))` time (with explicit universal constant `8 * 10^7`). -/
theorem thm_main {d : ℕ} (hd : 1 ≤ d) {P Q : PolygonalCurve d} {c ε : ℝ}
    (hc : 1 ≤ c) (hPQ : IsPacked P c ∨ IsPacked Q c) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let res := approxFrechetDistanceM P Q ε hε0 hε1
    frechetDist P Q ≤ res.ret ∧
    res.ret ≤ (1 + ε) * frechetDist P Q ∧
    (res.time : ℝ) ≤
      80000000 * (d : ℝ) * c * (((P.numVertices : ℝ) + (Q.numVertices : ℝ)) / ε) *
        Real.log (((P.numVertices : ℝ) + (Q.numVertices : ℝ)) / ε) := by
  classical
  intro res
  set nm : ℝ := (P.numVertices : ℝ) + (Q.numVertices : ℝ)
  have hnm2 : 2 ≤ nm := by
    have h := Nat.add_le_add P.numVertices_pos Q.numVertices_pos
    dsimp [nm]; exact_mod_cast h
  have hratio2 : 2 ≤ nm / ε := by
    rw [le_div_iff₀ hε0]; nlinarith
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (nm / ε) :=
    le_trans half_le_log_two_main (Real.log_le_log (by norm_num) hratio2)
  have hexp_time : ((exponentialApproxM P Q).time : ℝ) ≤ 65 * (d : ℝ) * nm := by
    have ht := exponentialApproxM_time_le hd P Q
    dsimp [nm]
    exact_mod_cast ht
  have hexp_absorb : ((exponentialApproxM P Q).time : ℝ) ≤
      130 * (d : ℝ) * c * (nm / ε) * Real.log (nm / ε) := by
    have hnm_le : nm ≤ c * (nm / ε) := by
      have h1 : (1 : ℝ) ≤ c / ε := by rw [one_le_div hε0]; linarith
      have hEq : c * (nm / ε) = (c / ε) * nm := by ring
      rw [hEq]; nlinarith
    have hdR : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hbase : 0 ≤ (d : ℝ) * c * (nm / ε) := by positivity
    nlinarith
  dsimp only [res, approxFrechetDistanceM]
  set Δplus := (exponentialApproxM P Q).ret
  by_cases h0 : Δplus = 0
  · rw [dite_eq_left h0]
    dsimp only
    have hd0 : frechetDist P Q = 0 := (exponentialApprox_eq_zero_iff P Q).mp h0
    rw [hd0, mul_zero]
    refine ⟨le_rfl, le_rfl, ?_⟩
    have hbase : 0 ≤ (d : ℝ) * c * (nm / ε) * Real.log (nm / ε) := by positivity
    nlinarith
  · rw [dite_eq_right h0]
    dsimp only
    have hpos : 0 < frechetDist P Q := by
      have hne : frechetDist P Q ≠ 0 := by
        intro hzero
        exact h0 ((exponentialApprox_eq_zero_iff P Q).mpr hzero)
      exact lt_of_le_of_ne (frechetDist_nonneg P Q) hne.symm
    have hle : frechetDist P Q ≤ Δplus := frechetDist_le_exponentialApprox P Q
    have hε'0 : 0 < ε / 3 := by positivity
    have hε'1 : ε / 3 ≤ 1 := by linarith
    have href := lem_refineUpperBound hd hc hPQ hpos hle hε'0 hε'1
    dsimp only at href
    refine ⟨href.1, ?_, ?_⟩
    · have hsq : (1 + ε / 3) ^ 2 ≤ 1 + ε := by nlinarith
      have hmul : (1 + ε / 3) ^ 2 * frechetDist P Q ≤ (1 + ε) * frechetDist P Q :=
        mul_le_mul_of_nonneg_right hsq hpos.le
      linarith [href.2.1]
    · have hup : Δplus ≤ (2 : ℝ) ^ (3 * (P.numVertices + Q.numVertices)) * frechetDist P Q :=
        exponentialApprox_le_two_pow_mul_frechetDist P Q
      have hrat_le : Δplus / frechetDist P Q ≤ (2 : ℝ) ^ (3 * (P.numVertices + Q.numVertices)) :=
        (div_le_iff₀ hpos).mpr hup
      have hlog_rat : Real.log (Δplus / frechetDist P Q) ≤ 3 * nm := by
        have h1 := Real.log_le_log (div_pos (lt_of_lt_of_le hpos hle) hpos) hrat_le
        rw [Real.log_pow] at h1
        have hcast : ((3 * (P.numVertices + Q.numVertices) : ℕ) : ℝ) = 3 * nm := by
          dsimp [nm]; push_cast; ring
        rw [hcast] at h1
        have hnm_nn : 0 ≤ 3 * nm := by linarith
        nlinarith [log_two_le_one_main]
      have hinner : 1 + (1 / (ε / 3)) * Real.log (Δplus / frechetDist P Q) ≤ 10 * (nm / ε) := by
        have hEq : (1 / (ε / 3)) * (3 * nm) = 9 * (nm / ε) := by
          field_simp [ne_of_gt hε0]; ring
        have h1 : (1 / (ε / 3)) * Real.log (Δplus / frechetDist P Q) ≤ 9 * (nm / ε) := by
          rw [← hEq]
          exact mul_le_mul_of_nonneg_left hlog_rat (by positivity)
        linarith
      have hlog_rat_nn : 0 ≤ Real.log (Δplus / frechetDist P Q) :=
        Real.log_nonneg ((one_le_div hpos).mpr hle)
      have hinner_pos : 0 < 1 + (1 / (ε / 3)) * Real.log (Δplus / frechetDist P Q) := by
        have : 0 ≤ (1 / (ε / 3)) * Real.log (Δplus / frechetDist P Q) := by positivity
        linarith
      have hlog_outer :
          1 + Real.log (1 + (1 / (ε / 3)) * Real.log (Δplus / frechetDist P Q)) ≤
            11 * Real.log (nm / ε) := by
        have h1 := Real.log_le_log hinner_pos hinner
        rw [Real.log_mul (by norm_num) (by linarith)] at h1
        linarith [log_ten_le_four_main]
      have hdiv_eq : nm / (ε / 3) = 3 * (nm / ε) := by field_simp [ne_of_gt hε0]
      have href_time :
          ((refineUpperBoundM P Q Δplus (ε / 3) hpos hle hε'0 hε'1).time : ℝ) ≤
            79200000 * (d : ℝ) * c * (nm / ε) * Real.log (nm / ε) := by
        have h1 := href.2.2
        have hnmEq : (P.numVertices : ℝ) + (Q.numVertices : ℝ) = nm := rfl
        rw [hnmEq, hdiv_eq] at h1
        have hcoef_nn : 0 ≤ 2400000 * (d : ℝ) * c * (3 * (nm / ε)) := by positivity
        have h2 := mul_le_mul_of_nonneg_left hlog_outer hcoef_nn
        linarith
      rw [Nat.cast_add]
      have hbase : 0 ≤ (d : ℝ) * c * (nm / ε) * Real.log (nm / ε) := by positivity
      linarith

/-- Section 4.1 application of Lemma 7 (`main.tex` lines 539–541): when `approxFrechetPolynomialM`
is supplied with any linear over-estimate `d_F(P, Q) ≤ Δ⁺ ≤ C₁ * (n + m) * d_F(P, Q)` (for
example from Colombe and Fox's algorithm), it computes a `(1 + ε)`-approximation in
`O(d * c * ((n + m) / ε) * log((n + m) / ε))` time. -/
theorem approxFrechetPolynomialM_of_linear_bound {d : ℕ} (hd : 1 ≤ d)
    {P Q : PolygonalCurve d} {c Δplus C₁ ε : ℝ}
    (hc : 1 ≤ c) (hPQ : IsPacked P c ∨ IsPacked Q c)
    (hpos : 0 < frechetDist P Q) (hle : frechetDist P Q ≤ Δplus)
    (hC₁ : 1 ≤ C₁) (hlin : Δplus ≤ C₁ * ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) *
      frechetDist P Q)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let res := approxFrechetPolynomialM P Q Δplus ε hpos hle hε0
    frechetDist P Q ≤ res.ret ∧
    res.ret ≤ (1 + ε) * frechetDist P Q ∧
    (res.time : ℝ) ≤
      (10 : ℝ) ^ 9 * (3 + 2 * Real.log C₁) * (d : ℝ) * c *
        (((P.numVertices : ℝ) + (Q.numVertices : ℝ)) / ε) *
        Real.log (((P.numVertices : ℝ) + (Q.numVertices : ℝ)) / ε) := by
  intro res
  have hlem := lemm_with_polynomial_estimate hd hc hPQ hpos hle hε0 hε1
  dsimp only at hlem
  refine ⟨hlem.1, hlem.2.1.le, ?_⟩
  set nm : ℝ := (P.numVertices : ℝ) + (Q.numVertices : ℝ)
  have hnm2 : 2 ≤ nm := by
    have h := Nat.add_le_add P.numVertices_pos Q.numVertices_pos
    dsimp [nm]; exact_mod_cast h
  have hratio2 : 2 ≤ nm / ε := by
    rw [le_div_iff₀ hε0]; nlinarith
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (nm / ε) :=
    le_trans half_le_log_two_main (Real.log_le_log (by norm_num) hratio2)
  have hrat_le : Δplus / (ε * frechetDist P Q) ≤ C₁ * (nm / ε) := by
    rw [div_le_iff₀ (by positivity)]
    have hEq : C₁ * (nm / ε) * (ε * frechetDist P Q) = C₁ * nm * frechetDist P Q := by
      field_simp [ne_of_gt hε0]
    rw [hEq]
    exact hlin
  have hlog_le : Real.log (Δplus / (ε * frechetDist P Q)) ≤ Real.log C₁ + Real.log (nm / ε) := by
    have h1 := Real.log_le_log (div_pos (lt_of_lt_of_le hpos hle) (by positivity)) hrat_le
    rwa [Real.log_mul (by linarith) (by linarith)] at h1
  have hlogC_nn : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁
  have hfac : 1 + Real.log (Δplus / (ε * frechetDist P Q)) ≤
      (3 + 2 * Real.log C₁) * Real.log (nm / ε) := by
    nlinarith
  have hbase_nn : 0 ≤ (10 : ℝ) ^ 9 * (d : ℝ) * c * (nm / ε) := by positivity
  calc
    (res.time : ℝ) ≤ (10 : ℝ) ^ 9 * (d : ℝ) * c * (nm / ε) *
        (1 + Real.log (Δplus / (ε * frechetDist P Q))) := hlem.2.2.2
    _ ≤ (10 : ℝ) ^ 9 * (d : ℝ) * c * (nm / ε) * ((3 + 2 * Real.log C₁) * Real.log (nm / ε)) :=
        mul_le_mul_of_nonneg_left hfac hbase_nn
    _ = (10 : ℝ) ^ 9 * (3 + 2 * Real.log C₁) * (d : ℝ) * c * (nm / ε) * Real.log (nm / ε) := by
        ring

/-- **Theorem 3 (`thm:weaker_main`, `main.tex` L544–549)**: For polygonal curves `P, Q` in `ℝ^d`
(`d ≥ 1`) with `n, m` vertices, at least one of which is `c`-packed for some unknown `c ≥ 1`, and
any `ε ∈ (0, 1]`, there exists a packedness-oblivious algorithm computing `Δ` with
`d_F(P, Q) ≤ Δ ≤ (1 + ε) * d_F(P, Q)` in
`O(d * c * ((n + m) / ε) * log((n + m) / ε) + d^2 * (n + m) * log(n + m)) + 2^(O(d)) * (n + m)`
time. (Strictly dominated by `thm_main`, witnessed directly by `approxFrechetDistanceM`.) -/
theorem thm_weaker_main {d : ℕ} (hd : 1 ≤ d) :
    ∃ alg : PolygonalCurve d → PolygonalCurve d → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → TimeM ℕ ℝ,
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
        ∀ (P Q : PolygonalCurve d) (c ε : ℝ),
          1 ≤ c → (IsPacked P c ∨ IsPacked Q c) →
          (hε0 : 0 < ε) → (hε1 : ε ≤ 1) →
          let res := alg P Q ε hε0 hε1
          frechetDist P Q ≤ res.ret ∧
          res.ret ≤ (1 + ε) * frechetDist P Q ∧
          (res.time : ℝ) ≤
            C₁ * ((d : ℝ) * c * (((P.numVertices : ℝ) + (Q.numVertices : ℝ)) / ε) *
                Real.log (((P.numVertices : ℝ) + (Q.numVertices : ℝ)) / ε) +
              (d : ℝ) ^ 2 * ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) *
                Real.log ((P.numVertices : ℝ) + (Q.numVertices : ℝ))) +
            (2 : ℝ) ^ (C₂ * (d : ℝ)) * ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) := by
  refine ⟨fun P Q ε hε0 hε1 => approxFrechetDistanceM P Q ε hε0 hε1, 80000000, 1,
    by norm_num, by norm_num, fun P Q c ε hc hPQ hε0 hε1 => ?_⟩
  have hmain := thm_main hd hc hPQ hε0 hε1
  dsimp only at hmain ⊢
  refine ⟨hmain.1, hmain.2.1, ?_⟩
  have hnm2 : (2 : ℝ) ≤ (P.numVertices : ℝ) + (Q.numVertices : ℝ) := by
    exact_mod_cast Nat.add_le_add P.numVertices_pos Q.numVertices_pos
  have hlog_nm_nn : 0 ≤ Real.log ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) :=
    Real.log_nonneg (by linarith)
  have hextra1 : 0 ≤ (d : ℝ) ^ 2 * ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) *
      Real.log ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) := by positivity
  have hextra2 : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) * (d : ℝ)) *
      ((P.numVertices : ℝ) + (Q.numVertices : ℝ)) := by positivity
  nlinarith [hmain.2.2]

end

end Papers.arxiv_2508_10537
