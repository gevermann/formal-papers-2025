module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-Hang Yang, "Extension of a complete
   monotonicity theorem with applications", arXiv:2507.10954, https://arxiv.org/abs/2507.10954v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import PaperLib.NumberTheory.LSeries.DirichletBeta.Basic
public import PaperLib.NumberTheory.LSeries.DirichletBeta.Values
public import PaperLib.NumberTheory.LSeries.DirichletEta.Basic
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import Papers.arxiv_2507_10954.AltHurwitzZetaApp
import PaperLib.NumberTheory.LSeries.DirichletEta.Series
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Dirichlet Eta and Beta Functions and Ratios of Euler Numbers

This module formalizes the second part of Section 4.2 (lines 1056–1174) of Zhen-Hang Yang,
*Extension of a complete monotonicity theorem with applications* (`arXiv:2507.10954v1`), under
standard Lean axioms:

1. **Dirichlet eta and beta bridges** (lines 1056–1075): specialization of `altHurwitzZeta` at
   `x = 1` to the canonical Dirichlet eta function `(dirichletEta p).re` and its Riemann/Hurwitz
   zeta factorizations; specialization of `altHurwitzZeta` at `x = 1 / 2` to the canonical
   Dirichlet beta function `(DirichletBeta.dirichletBeta p).re` via
   `(DirichletBeta.dirichletBeta p).re = 2 ^ (-p) * altHurwitzZeta p (1 / 2)` for `p > 0`, and its
   Hurwitz zeta difference identity
   `(DirichletBeta.dirichletBeta p).re = (1 / 4 ^ p) * (ζ(p, 1 / 4) - ζ(p, 3 / 4))` on `p > 1`.
2. **Remarks 6 & 7** (`\label{R1-CP2}`, lines 1086–1102): strict log-concavity
   of `p ↦ (dirichletEta p).re`, `p ↦ x ^ (p * a + b) * altHurwitzZeta p x`,
   `p ↦ x ^ p * altHurwitzZeta p x`, and `p ↦ (DirichletBeta.dirichletBeta p).re` on `(0, ∞)`,
   together with strict log-convexity of `p ↦ Γ(p) * x ^ p * altHurwitzZeta p x / Γ(p - thetaZero)`
   and `p ↦ Γ(p) * (DirichletBeta.dirichletBeta p).re / Γ(p - thetaZero)` on `(0, ∞)`.
3. **Odd values of Dirichlet beta and Euler numbers** (`\label{b2n+1=}`, lines 1104–1116):
   nonvanishing and alternating sign of even-indexed classical Euler numbers `eulerNumber (2 * n)`,
   and the exact evaluation
   `(DirichletBeta.dirichletBeta (2 * n + 1)).re =
     (π / 2) ^ (2 * n + 1) / (2 * (2 * n)!) * |E_{2n}|`
   for all `n ∈ ℕ`.
4. **Bounds for ratios of neighboring even Euler numbers** (Corollary 5, lines 1122–1174):
   `Tendsto (fun p ↦ (DirichletBeta.dirichletBeta p).re) atTop (𝓝 1)`, strict ratio bounds for
   `(DirichletBeta.dirichletBeta (2 * n + 1)).re / (DirichletBeta.dirichletBeta (2 * n - 1)).re`,
   sharp `thetaZero`-dependent Euler-number ratio bounds, all four strict inequalities of
   Corollary 5 for `n ≥ 2` (`eulerNumber_ratio_bounds_ge_two`), and the corresponding `n ≥ 1`
   inequalities (`eulerNumber_ratio_bounds_ge_one`).

## Main declarations

* `altHurwitzZeta_one_eq_dirichletEta`, `dirichletEta_re_eq_riemannZeta`,
  `dirichletEta_re_eq_hurwitzZeta_one`, `altHurwitzZeta_one_eq_riemannZeta`
* `dirichletBeta_re_eq_half_rpow_mul`, `dirichletBeta_re_eq_half_rpow_mul'`,
  `dirichletBeta_eq_hurwitzZeta_diff`, `dirichletBeta_eq_tsum_hurwitz_diff`,
  `two_rpow_mul_altHurwitzZeta_half_ne_dirichletBeta_one`
* `strictLogConcaveOnSet_dirichletEta`, `strictLogConcaveOnSet_rpow_mul_altHurwitzZeta`,
  `strictLogConvexOnSet_gamma_div_gamma_mul_rpow_altHurwitzZeta`,
  `strictLogConcaveOnSet_dirichletBeta`,
  `strictLogConvexOnSet_gamma_div_gamma_mul_dirichletBeta`
* `even_eulerNumber_sign_pos`, `abs_eulerNumber_two_mul`, `eulerNumber_two_mul_ne_zero`,
  `dirichletBeta_odd_eq_eulerNumber`
* `dirichletBeta_bounds`, `tendsto_dirichletBeta_atTop`,
  `dirichletBeta_odd_div_eq_eulerNumber_ratio`, `dirichletBeta_odd_div_bounds`,
  `not_eulerNumber_ratio_strict_one`, `eulerNumber_ratio_bounds_thetaZero_ge_two`,
  `eulerNumber_ratio_bounds_ge_two`, `eulerNumber_ratio_bounds_ge_one`

## Source correspondence

Read against `An_extension_of_the_complete_monotonicity_theorem.tex`
(`arXiv:2507.10954v1`), Section 4.2 (lines 1056–1174):
* Lines 1056–1075 (`\eta(p)` and `\beta(p)` special cases and Hurwitz zeta relations)
* `\label{R1-CP2}` (Remark 6), `\label{R2-CP2}` (Remark 7)
* `\label{b2n+1=}` (odd Dirichlet beta values via `eulerNumber`)
* Lines 1122–1174 (Corollary 5 and proof)

## Formalization notes

1. Line 1061 writes `2^p \zeta^*(p, 1/2) = \sum_{k=0}^\infty (-1)^k / (2k + 1)^p = \beta(p)`,
   omitting the minus sign in the exponent `2^{-p}` (whereas lines 1081–1082 and Remark 7 /
   Corollary 5 use `(1 / 2)^p \zeta^*(p, 1/2) = 2^{-p} \zeta^*(p, 1/2) = \beta(p)`). See
   `two_rpow_mul_altHurwitzZeta_half_ne_dirichletBeta_one` and `Papers/arxiv_2507_10954/README.md`
   (`## Formalization Notes`).
2. Lines 1122–1132 state strict inequalities `<` in Corollary 5 for all `n ∈ ℕ` (`n ≥ 1`), but at
   `n = 1` we have `|E_2| / |E_0| = |-1| / |1| = 1 = 1 * (2 * 1 - 1) = (1 / 15) * 5 * 3`, so the
   second and third strict inequalities are equalities at `n = 1`
   (`not_eulerNumber_ratio_strict_one`) and hold strictly for all `n ≥ 2`
   (`eulerNumber_ratio_bounds_ge_two`).
-/

public section

namespace Papers.arxiv_2507_10954

open Filter Finset PaperLib PaperLib.DirichletEta
open scoped Topology

/-! ### Part 1: Dirichlet eta and beta bridges (lines 1056–1075) -/

private lemma sum_range_two_mul {R : Type*} [AddCommMonoid R] (f : ℕ → R) (M : ℕ) :
    (∑ k ∈ Finset.range (2 * M), f k) =
      ∑ m ∈ Finset.range M, (f (2 * m) + f (2 * m + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

private lemma tendsto_two_mul_atTop :
    Filter.Tendsto (fun M : ℕ ↦ 2 * M) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun M ↦ by simp only [id_eq]; omega) Filter.tendsto_id

private lemma re_dirichletEtaTerm_ofReal (p : ℝ) (k : ℕ) :
    (dirichletEtaTerm (p : ℂ) k).re = (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ p := by
  have h := re_dirichletEtaTerm p 0 k
  simp only [Complex.ofReal_zero, mul_zero, add_zero, zero_mul, Real.cos_zero, mul_one] at h
  exact h

/-- Specialization `ζ*(p, 1) = η(p)` (line 1059): for all `p > 0`, `altHurwitzZeta p 1` equals
the real part of the canonical Dirichlet eta function `dirichletEta p`. -/
theorem altHurwitzZeta_one_eq_dirichletEta {p : ℝ} (hp : 0 < p) :
    altHurwitzZeta p 1 = (dirichletEta (p : ℂ)).re := by
  have hL := tendsto_sum_range_altHurwitzZeta hp zero_lt_one
  have hsum_re : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, dirichletEtaTerm (p : ℂ) k).re =
        ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ p := fun N ↦ by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ ↦ re_dirichletEtaTerm_ofReal p k
  by_cases hp1 : p = 1
  · subst hp1
    have hR := (Complex.continuous_re.tendsto _).comp tendsto_sum_dirichletEtaTerm_one
    simp only [Complex.ofReal_one, Complex.ofReal_re] at hL hsum_re hR ⊢
    rw [dirichletEta_one_re]
    exact tendsto_nhds_unique hL (hR.congr hsum_re)
  · have hp1C : (p : ℂ) ≠ 1 := by exact_mod_cast hp1
    have hp_re : 0 < (p : ℂ).re := by simpa using hp
    have hR := (Complex.continuous_re.tendsto _).comp
      (tendsto_sum_dirichletEtaTerm_of_ne_one hp_re hp1C)
    rw [← dirichletEta_eq_of_ne_one hp1C] at hR
    exact tendsto_nhds_unique hL (hR.congr hsum_re)

/-- Relation `η(p) = (1 - 2 ^ (1 - p)) * ζ(p)` (line 1070) for real `p ≠ 1`. -/
theorem dirichletEta_re_eq_riemannZeta {p : ℝ} (hp1 : p ≠ 1) :
    (dirichletEta (p : ℂ)).re = (1 - (2 : ℝ) ^ (1 - p)) * (riemannZeta (p : ℂ)).re := by
  have hp1C : (p : ℂ) ≠ 1 := by exact_mod_cast hp1
  rw [dirichletEta_eq_of_ne_one hp1C]
  have hcast : (1 - (2 : ℂ) ^ (1 - (p : ℂ))) = (((1 - (2 : ℝ) ^ (1 - p)) : ℝ) : ℂ) := by
    have h2 : ((((2 : ℝ) ^ (1 - p)) : ℝ) : ℂ) = ((2 : ℝ) : ℂ) ^ ((1 - p : ℝ) : ℂ) :=
      Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2) (1 - p)
    push_cast at h2 ⊢
    rw [h2]
  rw [hcast, Complex.re_ofReal_mul]

/-- Relation `η(p) = (1 - 2 ^ (1 - p)) * ζ(p, 1)` (line 1069) via `HurwitzZeta.hurwitzZeta`. -/
theorem dirichletEta_re_eq_hurwitzZeta_one {p : ℝ} (hp1 : p ≠ 1) :
    (dirichletEta (p : ℂ)).re =
      (1 - (2 : ℝ) ^ (1 - p)) * (HurwitzZeta.hurwitzZeta (1 : ℝ) (p : ℂ)).re := by
  have h1 : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period (p := (1 : ℝ))
  rw [h1, HurwitzZeta.hurwitzZeta_zero, dirichletEta_re_eq_riemannZeta hp1]

/-- Combined identity `ζ*(p, 1) = (1 - 2 ^ (1 - p)) * ζ(p)` for `p > 0` with `p ≠ 1`. -/
theorem altHurwitzZeta_one_eq_riemannZeta {p : ℝ} (hp : 0 < p) (hp1 : p ≠ 1) :
    altHurwitzZeta p 1 = (1 - (2 : ℝ) ^ (1 - p)) * (riemannZeta (p : ℂ)).re := by
  rw [altHurwitzZeta_one_eq_dirichletEta hp, dirichletEta_re_eq_riemannZeta hp1]

private lemma two_rpow_neg_mul_half_shift (p : ℝ) (k : ℕ) :
    (2 : ℝ) ^ (-p) * ((-1 : ℝ) ^ k / ((k : ℝ) + 1 / 2) ^ p) =
      (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ p := by
  have hk_pos : 0 < (k : ℝ) + 1 / 2 := by positivity
  have hmul : (2 : ℝ) ^ p * ((k : ℝ) + 1 / 2) ^ p = (2 * (k : ℝ) + 1) ^ p := by
    rw [← Real.mul_rpow zero_le_two hk_pos.le]
    congr 1; ring
  rw [Real.rpow_neg zero_le_two, inv_eq_one_div, div_mul_div_comm, one_mul, hmul]

/-- Bridge `β(p) = 2 ^ (-p) * ζ*(p, 1 / 2)` for all `p > 0` (lines 1061–1062, with the
corrected `2 ^ (-p)` prefactor), connecting the canonical `DirichletBeta.dirichletBeta` to
`altHurwitzZeta p (1 / 2)`. -/
theorem dirichletBeta_re_eq_half_rpow_mul {p : ℝ} (hp : 0 < p) :
    (DirichletBeta.dirichletBeta (p : ℂ)).re = (2 : ℝ) ^ (-p) * altHurwitzZeta p (1 / 2) := by
  have hL := DirichletBeta.tendsto_sum_dirichletBetaTerm_real_of_pos hp
  have hR := (tendsto_sum_range_altHurwitzZeta hp (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    ((2 : ℝ) ^ (-p))
  refine tendsto_nhds_unique hL (hR.congr fun N ↦ ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ two_rpow_neg_mul_half_shift p k

/-- Equivalent `(1 / 2) ^ p` scaling form of `dirichletBeta_re_eq_half_rpow_mul` for `p > 0`. -/
theorem dirichletBeta_re_eq_half_rpow_mul' {p : ℝ} (hp : 0 < p) :
    (DirichletBeta.dirichletBeta (p : ℂ)).re = (1 / 2 : ℝ) ^ p * altHurwitzZeta p (1 / 2) := by
  rw [dirichletBeta_re_eq_half_rpow_mul hp, one_div, Real.inv_rpow zero_le_two,
    Real.rpow_neg zero_le_two]

private lemma hasSum_one_div_add_rpow_eq_hurwitzZeta_re {a p : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hp : 1 < p) :
    HasSum (fun m : ℕ ↦ 1 / ((m : ℝ) + a) ^ p)
      ((HurwitzZeta.hurwitzZeta a (p : ℂ)).re) := by
  have hc := Complex.hasSum_re
    (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨ha0.le, ha1⟩ (s := (p : ℂ)) (by simpa using hp))
  refine hc.congr_fun fun m ↦ ?_
  have hm_pos : 0 < (m : ℝ) + a := by positivity
  have hcast : (1 / ((m : ℂ) + (a : ℂ)) ^ (p : ℂ)) =
      (((1 / ((m : ℝ) + a) ^ p) : ℝ) : ℂ) := by
    have hrpow : ((((m : ℝ) + a) ^ p : ℝ) : ℂ) = (((m : ℝ) + a : ℝ) : ℂ) ^ (p : ℂ) :=
      Complex.ofReal_cpow hm_pos.le p
    push_cast at hrpow ⊢
    rw [hrpow]
  rw [hcast, Complex.ofReal_re]

/-- Hurwitz zeta difference identity `β(p) = (1 / 4 ^ p) * (ζ(p, 1 / 4) - ζ(p, 3 / 4))`
(lines 1071–1072) on `p > 1` in terms of `HurwitzZeta.hurwitzZeta`. -/
theorem dirichletBeta_eq_hurwitzZeta_diff {p : ℝ} (hp : 1 < p) :
    (DirichletBeta.dirichletBeta (p : ℂ)).re =
      1 / (4 : ℝ) ^ p *
        ((HurwitzZeta.hurwitzZeta (1 / 4 : ℝ) (p : ℂ)).re -
          (HurwitzZeta.hurwitzZeta (3 / 4 : ℝ) (p : ℂ)).re) := by
  have hs1 := hasSum_one_div_add_rpow_eq_hurwitzZeta_re
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hp
  have hs3 := hasSum_one_div_add_rpow_eq_hurwitzZeta_re
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) hp
  have hsub := (hs1.sub hs3).mul_left (1 / (4 : ℝ) ^ p)
  have htR := hsub.tendsto_sum_nat
  have hsum : Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ p) :=
    (DirichletBeta.hasSum_dirichletBeta_real hp).summable
  have htL : Filter.Tendsto
      (fun M : ℕ ↦ ∑ n ∈ Finset.range (2 * M), (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ p)
      Filter.atTop (𝓝 (DirichletBeta.dirichletBeta (p : ℂ)).re) := by
    rw [← DirichletBeta.tsum_dirichletBeta_real hp]
    exact hsum.tendsto_sum_tsum_nat.comp tendsto_two_mul_atTop
  refine tendsto_nhds_unique htL (htR.congr fun M ↦ ?_)
  rw [sum_range_two_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : (4 : ℝ) ^ p * ((m : ℝ) + 1 / 4) ^ p = (4 * (m : ℝ) + 1) ^ p := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
  have h3 : (4 : ℝ) ^ p * ((m : ℝ) + 3 / 4) ^ p = (4 * (m : ℝ) + 3) ^ p := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
  have heven : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, heven, one_mul]
  rw [mul_sub, div_mul_div_comm, div_mul_div_comm, one_mul, h1, h3, heven, hodd,
    show 2 * ((2 * m : ℕ) : ℝ) + 1 = 4 * (m : ℝ) + 1 by push_cast; ring,
    show 2 * ((2 * m + 1 : ℕ) : ℝ) + 1 = 4 * (m : ℝ) + 3 by push_cast; ring]
  ring

/-- Real `tsum` Hurwitz difference identity for `(DirichletBeta.dirichletBeta (p : ℂ)).re` on
`p > 1`. -/
theorem dirichletBeta_eq_tsum_hurwitz_diff {p : ℝ} (hp : 1 < p) :
    (DirichletBeta.dirichletBeta (p : ℂ)).re =
      1 / (4 : ℝ) ^ p *
        ((∑' k : ℕ, 1 / ((k : ℝ) + 1 / 4) ^ p) -
          ∑' k : ℕ, 1 / ((k : ℝ) + 3 / 4) ^ p) := by
  have hs1 := hasSum_one_div_add_rpow_eq_hurwitzZeta_re
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hp
  have hs3 := hasSum_one_div_add_rpow_eq_hurwitzZeta_re
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) hp
  rw [dirichletBeta_eq_hurwitzZeta_diff hp, ← hs1.tsum_eq, ← hs3.tsum_eq]

/-! ### Part 2: Remarks 6 & 7 (`\label{R1-CP2}`, lines 1086–1102) -/

/-- **Remark 6**: `p ↦ (dirichletEta p).re` is strictly log-concave on
`(0, ∞)`. -/
theorem strictLogConcaveOnSet_dirichletEta :
    StrictLogConcaveOnSet (Set.Ioi 0) (fun p ↦ (dirichletEta (p : ℂ)).re) := by
  have h := strictLogConcaveOnSet_altHurwitzZeta zero_lt_one
  refine ⟨fun p hp ↦ by simpa only [← altHurwitzZeta_one_eq_dirichletEta hp] using h.1 p hp,
    h.2.congr fun p hp ↦ ?_⟩
  simp only [altHurwitzZeta_one_eq_dirichletEta hp]

/-- **Remark 6**: `p ↦ (Γ(p) / Γ(p - thetaZero)) * (dirichletEta p).re` is
strictly log-convex on `(0, ∞)`. -/
theorem strictLogConvexOnSet_gamma_div_gamma_mul_dirichletEta :
    StrictLogConvexOnSet (Set.Ioi 0)
      (fun p ↦ (Real.Gamma p / Real.Gamma (p - thetaZero)) * (dirichletEta (p : ℂ)).re) := by
  have h := strictLogConvexOnSet_gamma_div_gamma_mul_altHurwitzZeta zero_lt_one
  refine ⟨fun p hp ↦ by simpa only [← altHurwitzZeta_one_eq_dirichletEta hp] using h.1 p hp,
    h.2.congr fun p hp ↦ ?_⟩
  simp only [altHurwitzZeta_one_eq_dirichletEta hp]

/-- **Remark 7 (`\label{R2-CP2}`, general affine-exponent log-concavity)**: for fixed `x > 0` and
`a, b ∈ ℝ`, `p ↦ x ^ (p * a + b) * ζ*(p, x)` is strictly log-concave on `(0, ∞)`. -/
theorem strictLogConcaveOnSet_rpow_mul_altHurwitzZeta {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    StrictLogConcaveOnSet (Set.Ioi 0) (fun p ↦ x ^ (p * a + b) * altHurwitzZeta p x) := by
  have h := (strictLogConcaveOnSet_altHurwitzZeta hx).rpow_mul hx a b
  have heq : (fun p : ℝ ↦ x ^ (a * p + b) * altHurwitzZeta p x) =
      (fun p : ℝ ↦ x ^ (p * a + b) * altHurwitzZeta p x) := by
    ext p; rw [mul_comm a p]
  simpa only [heq] using h

/-- **Remark 7 (`\label{R2-CP2}`, `x ^ p` specialization)**: for fixed `x > 0`,
`p ↦ x ^ p * ζ*(p, x)` is strictly log-concave on `(0, ∞)`. -/
theorem strictLogConcaveOnSet_rpow_self_mul_altHurwitzZeta {x : ℝ} (hx : 0 < x) :
    StrictLogConcaveOnSet (Set.Ioi 0) (fun p ↦ x ^ p * altHurwitzZeta p x) := by
  simpa using strictLogConcaveOnSet_rpow_mul_altHurwitzZeta hx 1 0

/-- **Remark 7 (`\label{R2-CP2}`, log-convexity)**: for fixed `x > 0`,
`p ↦ Γ(p) * x ^ p * ζ*(p, x) / Γ(p - thetaZero)` is strictly log-convex on `(0, ∞)`. -/
theorem strictLogConvexOnSet_gamma_div_gamma_mul_rpow_altHurwitzZeta {x : ℝ} (hx : 0 < x) :
    StrictLogConvexOnSet (Set.Ioi 0)
      (fun p ↦ Real.Gamma p * x ^ p * altHurwitzZeta p x / Real.Gamma (p - thetaZero)) := by
  have h := (strictLogConvexOnSet_gamma_div_gamma_mul_altHurwitzZeta hx).rpow_mul hx 1 0
  have heq : (fun p : ℝ ↦
        x ^ (1 * p + 0) * (Real.Gamma p / Real.Gamma (p - thetaZero) * altHurwitzZeta p x)) =
      (fun p : ℝ ↦ Real.Gamma p * x ^ p * altHurwitzZeta p x / Real.Gamma (p - thetaZero)) := by
    ext p; rw [one_mul, add_zero]; ring
  simpa only [heq] using h

/-- Strict log-concavity of `p ↦ (DirichletBeta.dirichletBeta p).re` on `(0, ∞)`
(Remark 7 at `x = 1 / 2`). -/
theorem strictLogConcaveOnSet_dirichletBeta :
    StrictLogConcaveOnSet (Set.Ioi 0) (fun p ↦ (DirichletBeta.dirichletBeta (p : ℂ)).re) := by
  have h := strictLogConcaveOnSet_rpow_self_mul_altHurwitzZeta (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨fun p hp ↦ DirichletBeta.dirichletBeta_pos_of_pos hp, ?_⟩
  exact h.2.congr fun p hp ↦ by simp only [← dirichletBeta_re_eq_half_rpow_mul' hp]

/-- Strict log-convexity of `p ↦ Γ(p) * (DirichletBeta.dirichletBeta p).re / Γ(p - thetaZero)` on
`(0, ∞)` (Remark 7 at `x = 1 / 2`). -/
theorem strictLogConvexOnSet_gamma_div_gamma_mul_dirichletBeta :
    StrictLogConvexOnSet (Set.Ioi 0)
      (fun p ↦ Real.Gamma p * (DirichletBeta.dirichletBeta (p : ℂ)).re /
        Real.Gamma (p - thetaZero)) := by
  have h := strictLogConvexOnSet_gamma_div_gamma_mul_rpow_altHurwitzZeta
    (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨fun p (hp : 0 < p) ↦ ?_, h.2.congr fun p (hp : 0 < p) ↦ ?_⟩
  · have hth0 : thetaZero < 0 := neg_half_lt_thetaZero_and_lt_zero.2
    exact div_pos
      (mul_pos (Real.Gamma_pos_of_pos hp) (DirichletBeta.dirichletBeta_pos_of_pos hp))
      (Real.Gamma_pos_of_pos (by linarith))
  · dsimp only
    rw [dirichletBeta_re_eq_half_rpow_mul' hp, ← mul_assoc]

/-! ### Part 3: Odd values of Dirichlet beta and Euler numbers -/

/-- Counterexample for `arXiv:2507.10954v1` line 1061 (`2^p ζ*(p, 1/2) = β(p)`): at
`p = 1`, `(2 : ℝ) ^ (1 : ℝ) * altHurwitzZeta 1 (1 / 2) = π`, whereas
`(DirichletBeta.dirichletBeta 1).re = π / 4`, so the displayed `+p` exponent on `2` fails. -/
theorem two_rpow_mul_altHurwitzZeta_half_ne_dirichletBeta_one :
    (2 : ℝ) ^ (1 : ℝ) * altHurwitzZeta 1 (1 / 2) = Real.pi ∧
      (2 : ℝ) ^ (1 : ℝ) * altHurwitzZeta 1 (1 / 2) ≠ (DirichletBeta.dirichletBeta 1).re := by
  have hb := dirichletBeta_re_eq_half_rpow_mul zero_lt_one
  rw [Complex.ofReal_one, DirichletBeta.dirichletBeta_one_re, Real.rpow_neg zero_le_two,
    Real.rpow_one] at hb
  have halt : altHurwitzZeta 1 (1 / 2) = Real.pi / 2 := by linarith
  refine ⟨by rw [Real.rpow_one, halt]; ring, ?_⟩
  rw [Real.rpow_one, halt, DirichletBeta.dirichletBeta_one_re]
  linarith [Real.pi_pos]

/-- Alternating sign positivity `0 < (-1)^n * E_{2n}` for all `n ∈ ℕ`. -/
theorem even_eulerNumber_sign_pos (n : ℕ) :
    0 < (-1 : ℝ) ^ n * (eulerNumber (2 * n) : ℝ) := by
  have hb : 0 < (DirichletBeta.dirichletBeta ((2 * (n : ℝ) + 1 : ℝ) : ℂ)).re :=
    DirichletBeta.dirichletBeta_pos_of_pos (by positivity)
  have hcast : ((2 * (n : ℝ) + 1 : ℝ) : ℂ) = 2 * (n : ℂ) + 1 := by push_cast; rfl
  rw [hcast, DirichletBeta.dirichletBeta_two_mul_add_one_re, mul_div_assoc] at hb
  have hc : 0 < Real.pi ^ (2 * n + 1) / (2 ^ (2 * n + 2) * ((2 * n).factorial : ℝ)) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hfac : 0 < ((2 * n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  exact pos_of_mul_pos_left hb hc.le

/-- Absolute value of `eulerNumber (2 * n)` on `ℝ`: `|E_{2n}| = (-1)^n * E_{2n}`. -/
theorem abs_eulerNumber_two_mul (n : ℕ) :
    |(eulerNumber (2 * n) : ℝ)| = (-1 : ℝ) ^ n * (eulerNumber (2 * n) : ℝ) := by
  calc |(eulerNumber (2 * n) : ℝ)|
      = |(-1 : ℝ) ^ n| * |(eulerNumber (2 * n) : ℝ)| := by simp
    _ = |(-1 : ℝ) ^ n * (eulerNumber (2 * n) : ℝ)| := (abs_mul _ _).symm
    _ = (-1 : ℝ) ^ n * (eulerNumber (2 * n) : ℝ) :=
        abs_of_pos (even_eulerNumber_sign_pos n)

/-- Every even-indexed classical Euler number is nonzero: `E_{2n} ≠ 0`. -/
theorem eulerNumber_two_mul_ne_zero (n : ℕ) : eulerNumber (2 * n) ≠ 0 := by
  intro h
  have hpos := even_eulerNumber_sign_pos n
  simp [h] at hpos

/-- **Odd values of Dirichlet beta**: for every `n ∈ ℕ`,
`β(2n + 1) = (π / 2) ^ (2n + 1) / (2 * (2n)!) * |E_{2n}|`. -/
theorem dirichletBeta_odd_eq_eulerNumber (n : ℕ) :
    (DirichletBeta.dirichletBeta ((2 * (n : ℝ) + 1 : ℝ) : ℂ)).re =
      (Real.pi / 2) ^ (2 * n + 1) / (2 * ((2 * n).factorial : ℝ)) *
        |(eulerNumber (2 * n) : ℝ)| := by
  have hcast : ((2 * (n : ℝ) + 1 : ℝ) : ℂ) = 2 * (n : ℂ) + 1 := by push_cast; rfl
  rw [hcast, DirichletBeta.dirichletBeta_two_mul_add_one_re, abs_eulerNumber_two_mul, div_pow,
    show 2 * n + 2 = (2 * n + 1) + 1 by omega, pow_succ (2 : ℝ) (2 * n + 1)]
  ring

/-! ### Part 4: Asymptotics of `DirichletBeta.dirichletBeta` and Corollary 5 (lines 1122–1174) -/

/-- Two-sided enclosure `1 - 3 ^ (-p) < β(p) < 1` for all `p > 0`. -/
theorem dirichletBeta_bounds {p : ℝ} (hp : 0 < p) :
    1 - (3 : ℝ) ^ (-p) < (DirichletBeta.dirichletBeta (p : ℂ)).re ∧
      (DirichletBeta.dirichletBeta (p : ℂ)).re < 1 := by
  have h1 := altHurwitzZeta_add_altHurwitzZeta_add_one hp (by norm_num : (0 : ℝ) < 1 / 2)
  have h2 := altHurwitzZeta_add_altHurwitzZeta_add_one hp (by norm_num : (0 : ℝ) < 3 / 2)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h1
  rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] at h2
  have hz3 : 0 < altHurwitzZeta p (3 / 2) := altHurwitzZeta_pos hp (by norm_num)
  have hz5 : 0 < altHurwitzZeta p (5 / 2) := altHurwitzZeta_pos hp (by norm_num)
  have h2p : 0 < (2 : ℝ) ^ (-p) := Real.rpow_pos_of_pos two_pos (-p)
  have hprod1 : (2 : ℝ) ^ (-p) * (1 / 2 : ℝ) ^ (-p) = 1 := by
    rw [← Real.mul_rpow zero_le_two (by positivity)]
    norm_num
  have hprod3 : (2 : ℝ) ^ (-p) * (3 / 2 : ℝ) ^ (-p) = (3 : ℝ) ^ (-p) := by
    rw [← Real.mul_rpow zero_le_two (by positivity)]
    congr 1; norm_num
  have hsum1 : (DirichletBeta.dirichletBeta (p : ℂ)).re +
      (2 : ℝ) ^ (-p) * altHurwitzZeta p (3 / 2) = 1 := by
    rw [dirichletBeta_re_eq_half_rpow_mul hp, ← mul_add, h1, hprod1]
  have hlt3 : (2 : ℝ) ^ (-p) * altHurwitzZeta p (3 / 2) < (3 : ℝ) ^ (-p) := by
    calc (2 : ℝ) ^ (-p) * altHurwitzZeta p (3 / 2)
        < (2 : ℝ) ^ (-p) * (3 / 2 : ℝ) ^ (-p) :=
          mul_lt_mul_of_pos_left (by linarith) h2p
      _ = (3 : ℝ) ^ (-p) := hprod3
  exact ⟨by linarith, by linarith [mul_pos h2p hz3]⟩

/-- Asymptotic limit `lim_{p → ∞} β(p) = 1`. -/
theorem tendsto_dirichletBeta_atTop :
    Filter.Tendsto (fun p : ℝ ↦ (DirichletBeta.dirichletBeta (p : ℂ)).re) Filter.atTop (𝓝 1) := by
  have h3 : Filter.Tendsto (fun p : ℝ ↦ (3 : ℝ) ^ (-p)) Filter.atTop (𝓝 0) := by
    refine (tendsto_rpow_atTop_of_base_lt_one (1 / 3 : ℝ) (by norm_num)
      (by norm_num)).congr fun p ↦ ?_
    rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
  have hlow : Filter.Tendsto (fun p : ℝ ↦ 1 - (3 : ℝ) ^ (-p)) Filter.atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    ((Filter.eventually_gt_atTop 0).mono fun p hp ↦ (dirichletBeta_bounds hp).1.le)
    ((Filter.eventually_gt_atTop 0).mono fun p hp ↦ (dirichletBeta_bounds hp).2.le)

private lemma lt_of_strictAntiOn_Ioi_tendsto {φ : ℝ → ℝ} {L : ℝ}
    (hanti : StrictAntiOn φ (Set.Ioi 0))
    (htend : Filter.Tendsto φ Filter.atTop (𝓝 L)) {p : ℝ} (hp : 0 < p) :
    L < φ p := by
  have hp1 : 0 < p + 1 := by linarith
  have hlt : φ (p + 1) < φ p := hanti hp hp1 (lt_add_one p)
  have hle : L ≤ φ (p + 1) :=
    le_of_tendsto htend ((Filter.eventually_gt_atTop (p + 1)).mono fun r hr ↦
      (hanti hp1 (hp1.trans hr) hr).le)
  exact hle.trans_lt hlt

private lemma lt_of_strictMonoOn_Ioi_tendsto {φ : ℝ → ℝ} {L : ℝ}
    (hmono : StrictMonoOn φ (Set.Ioi 0))
    (htend : Filter.Tendsto φ Filter.atTop (𝓝 L)) {p : ℝ} (hp : 0 < p) :
    φ p < L := by
  have hp1 : 0 < p + 1 := by linarith
  have hlt : φ p < φ (p + 1) := hmono hp hp1 (lt_add_one p)
  have hle : φ (p + 1) ≤ L :=
    ge_of_tendsto htend ((Filter.eventually_gt_atTop (p + 1)).mono fun r hr ↦
      (hmono hp1 (hp1.trans hr) hr).le)
  exact hlt.trans_le hle

private lemma tendsto_beta_shift_div_atTop :
    Filter.Tendsto
      (fun p : ℝ ↦
        (DirichletBeta.dirichletBeta ((p + 2 : ℝ) : ℂ)).re /
          (DirichletBeta.dirichletBeta (p : ℂ)).re)
      Filter.atTop (𝓝 1) := by
  have h := (tendsto_dirichletBeta_atTop.comp
    (tendsto_atTop_add_const_right _ 2 tendsto_id)).div tendsto_dirichletBeta_atTop one_ne_zero
  rwa [div_self one_ne_zero] at h

private noncomputable def gammaBetaAux (p : ℝ) : ℝ :=
  Real.Gamma p * (DirichletBeta.dirichletBeta (p : ℂ)).re / Real.Gamma (p - thetaZero)

private lemma gammaBetaAux_shift_div_eq {p : ℝ} (hp : 0 < p) :
    gammaBetaAux (p + 2) / gammaBetaAux p =
      ((p + 1) * p / ((p + 1 - thetaZero) * (p - thetaZero))) *
        ((DirichletBeta.dirichletBeta ((p + 2 : ℝ) : ℂ)).re /
          (DirichletBeta.dirichletBeta (p : ℂ)).re) := by
  dsimp only [gammaBetaAux]
  have hth0 : thetaZero < 0 := neg_half_lt_thetaZero_and_lt_zero.2
  have hgp : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  have hgt : Real.Gamma (p - thetaZero) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hb : (DirichletBeta.dirichletBeta (p : ℂ)).re ≠ 0 :=
    (DirichletBeta.dirichletBeta_pos_of_pos hp).ne'
  have hg1 : Real.Gamma (p + 2) = (p + 1) * (p * Real.Gamma p) := by
    rw [show p + 2 = (p + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
      Real.Gamma_add_one hp.ne']
  have hg2 : Real.Gamma (p + 2 - thetaZero) =
      (p + 1 - thetaZero) * ((p - thetaZero) * Real.Gamma (p - thetaZero)) := by
    rw [show p + 2 - thetaZero = (p + 1 - thetaZero) + 1 by ring,
      Real.Gamma_add_one (by linarith),
      show p + 1 - thetaZero = (p - thetaZero) + 1 by ring,
      Real.Gamma_add_one (by linarith)]
  have hp1_ne : p + 1 - thetaZero ≠ 0 := by linarith
  have hp0_ne : p - thetaZero ≠ 0 := by linarith
  rw [hg1, hg2]
  field_simp [hgp, hgt, hb, hp1_ne, hp0_ne]

private lemma tendsto_gammaBetaAux_shift_div_atTop :
    Filter.Tendsto (fun p : ℝ ↦ gammaBetaAux (p + 2) / gammaBetaAux p)
      Filter.atTop (𝓝 1) := by
  have h0 : ∀ c : ℝ, Filter.Tendsto (fun p : ℝ ↦ c / p) Filter.atTop (𝓝 0) :=
    fun c ↦ tendsto_const_nhds.div_atTop (tendsto_id (α := ℝ))
  have h1p : Filter.Tendsto (fun p : ℝ ↦ 1 + (1 : ℝ) / p) Filter.atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (h0 1)
  have h2p : Filter.Tendsto (fun p : ℝ ↦ 1 + (1 - thetaZero) / p) Filter.atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (h0 (1 - thetaZero))
  have h3p : Filter.Tendsto (fun p : ℝ ↦ 1 - thetaZero / p) Filter.atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (h0 thetaZero)
  rw [add_zero] at h1p h2p
  rw [sub_zero] at h3p
  have hrat : Filter.Tendsto
      (fun p : ℝ ↦ (p + 1) * p / ((p + 1 - thetaZero) * (p - thetaZero)))
      Filter.atTop (𝓝 1) := by
    have hq := h1p.div (h2p.mul h3p) (by norm_num)
    rw [mul_one, div_one] at hq
    refine hq.congr' ((Filter.eventually_gt_atTop 0).mono fun p (hp : 0 < p) ↦ ?_)
    dsimp only
    have hth0 : thetaZero < 0 := neg_half_lt_thetaZero_and_lt_zero.2
    have hpos1 : 0 < (1 - thetaZero) / p := div_pos (by linarith) hp
    have hneg2 : thetaZero / p < 0 := div_neg_of_neg_of_pos hth0 hp
    have hdL : (1 + (1 - thetaZero) / p) * (1 - thetaZero / p) ≠ 0 :=
      mul_ne_zero (by linarith) (by linarith)
    have hdR : (p + 1 - thetaZero) * (p - thetaZero) ≠ 0 :=
      mul_ne_zero (by linarith) (by linarith)
    rw [Pi.div_apply, div_eq_div_iff hdL hdR]
    field_simp [hp.ne']
    ring
  have hmul := hrat.mul tendsto_beta_shift_div_atTop
  rw [mul_one] at hmul
  exact hmul.congr' ((Filter.eventually_gt_atTop 0).mono fun p hp ↦
    (gammaBetaAux_shift_div_eq hp).symm)

/-- Ratio bridge between consecutive odd values of `(DirichletBeta.dirichletBeta p).re` and
neighboring even Euler numbers (`n ≥ 1`). -/
theorem dirichletBeta_odd_div_eq_eulerNumber_ratio {n : ℕ} (hn : 1 ≤ n) :
    (DirichletBeta.dirichletBeta ((2 * (n : ℝ) + 1 : ℝ) : ℂ)).re /
        (DirichletBeta.dirichletBeta ((2 * (n : ℝ) - 1 : ℝ) : ℂ)).re =
      (Real.pi ^ 2 / (8 * (n : ℝ) * (2 * (n : ℝ) - 1))) *
        (|(eulerNumber (2 * n) : ℝ)| / |(eulerNumber (2 * n - 2) : ℝ)|) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 := dirichletBeta_odd_eq_eulerNumber (m + 1)
  have h0 := dirichletBeta_odd_eq_eulerNumber m
  have harg : 2 * ((m + 1 : ℕ) : ℝ) - 1 = 2 * (m : ℝ) + 1 := by push_cast; ring
  have hsub : 2 * (m + 1) - 2 = 2 * m := by omega
  have hfac : ((2 * (m + 1)).factorial : ℝ) =
      (2 * ((m + 1 : ℕ) : ℝ)) * (2 * ((m + 1 : ℕ) : ℝ) - 1) * ((2 * m).factorial : ℝ) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hpow : (Real.pi / 2) ^ (2 * (m + 1) + 1) =
      (Real.pi ^ 2 / 4) * (Real.pi / 2) ^ (2 * m + 1) := by
    rw [show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by omega, pow_add]
    congr 1; ring
  have hpi_ne : (Real.pi / 2) ^ (2 * m + 1) ≠ 0 :=
    pow_ne_zero _ (div_pos Real.pi_pos two_pos).ne'
  have hfac0_ne : ((2 * m).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have heul_ne : |(eulerNumber (2 * m) : ℝ)| ≠ 0 := by
    rw [abs_eulerNumber_two_mul]; exact (even_eulerNumber_sign_pos m).ne'
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2_ne : 2 * ((m + 1 : ℕ) : ℝ) - 1 ≠ 0 := by rw [harg]; positivity
  rw [harg, hsub, h1, h0, hfac, hpow]
  push_cast at hm2_ne ⊢
  field_simp [hpi_ne, hfac0_ne, heul_ne, hm1_ne, hm2_ne]
  ring

/-- Odd Dirichlet beta ratio bounds (lines 1147–1149): for `n ≥ 2`,
`1 < β(2n + 1) / β(2n - 1) < β(3) / β(1) = π ^ 2 / 8`. -/
theorem dirichletBeta_odd_div_bounds {n : ℕ} (hn : 2 ≤ n) :
    1 < (DirichletBeta.dirichletBeta ((2 * (n : ℝ) + 1 : ℝ) : ℂ)).re /
          (DirichletBeta.dirichletBeta ((2 * (n : ℝ) - 1 : ℝ) : ℂ)).re ∧
      (DirichletBeta.dirichletBeta ((2 * (n : ℝ) + 1 : ℝ) : ℂ)).re /
          (DirichletBeta.dirichletBeta ((2 * (n : ℝ) - 1 : ℝ) : ℂ)).re <
        Real.pi ^ 2 / 8 := by
  have hanti := strictLogConcaveOnSet_dirichletBeta.strictAntiOn_div_shift two_pos
  set p : ℝ := 2 * (n : ℝ) - 1
  have hp1 : 1 < p := by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [p]; linarith
  have hp_add : p + 2 = 2 * (n : ℝ) + 1 := by dsimp only [p]; ring
  have hlow : 1 < (DirichletBeta.dirichletBeta ((p + 2 : ℝ) : ℂ)).re /
      (DirichletBeta.dirichletBeta (p : ℂ)).re :=
    lt_of_strictAntiOn_Ioi_tendsto hanti tendsto_beta_shift_div_atTop (zero_lt_one.trans hp1)
  have hhigh : (DirichletBeta.dirichletBeta ((p + 2 : ℝ) : ℂ)).re /
        (DirichletBeta.dirichletBeta (p : ℂ)).re <
      (DirichletBeta.dirichletBeta (((1 : ℝ) + 2 : ℝ) : ℂ)).re /
        (DirichletBeta.dirichletBeta ((1 : ℝ) : ℂ)).re :=
    hanti zero_lt_one (zero_lt_one.trans hp1) hp1
  rw [hp_add] at hlow hhigh
  refine ⟨hlow, hhigh.trans_eq ?_⟩
  have h3 : (((1 : ℝ) + 2 : ℝ) : ℂ) = 3 := by norm_num
  rw [h3, Complex.ofReal_one, DirichletBeta.dirichletBeta_three_re,
    DirichletBeta.dirichletBeta_one_re]
  field_simp [Real.pi_ne_zero]
  ring

/-- Counterexample for Corollary 5 (`arXiv:2507.10954v1` lines 1122–1132) at `n = 1`:
`|E_2| / |E_0| = 1`, so both strict bounds `< n * (2 * n - 1)` and
`(1 / 15) * (4 * n + 1) * (4 * n - 1) <` become equalities at `n = 1`. -/
theorem not_eulerNumber_ratio_strict_one :
    |(eulerNumber 2 : ℝ)| / |(eulerNumber 0 : ℝ)| = 1 ∧
      ¬(|(eulerNumber (2 * 1) : ℝ)| / |(eulerNumber (2 * 1 - 2) : ℝ)| <
          (1 : ℝ) * (2 * (1 : ℝ) - 1)) ∧
      ¬((1 / 15 : ℝ) * (4 * (1 : ℝ) + 1) * (4 * (1 : ℝ) - 1) <
          |(eulerNumber (2 * 1) : ℝ)| / |(eulerNumber (2 * 1 - 2) : ℝ)|) := by
  norm_num [eulerNumber_two, eulerNumber_zero]

/-- Sharp `thetaZero`-dependent Euler-number ratio bounds from the proof of Corollary 5
(lines 1158–1163) for all `n ≥ 2`. -/
theorem eulerNumber_ratio_bounds_thetaZero_ge_two {n : ℕ} (hn : 2 ≤ n) :
    (8 / Real.pi ^ 2) * (n : ℝ) * (2 * (n : ℝ) - 1) <
        |(eulerNumber (2 * n) : ℝ)| / |(eulerNumber (2 * n - 2) : ℝ)| ∧
      |(eulerNumber (2 * n) : ℝ)| / |(eulerNumber (2 * n - 2) : ℝ)| <
        (n : ℝ) * (2 * (n : ℝ) - 1) ∧
      ((2 * (n : ℝ) - thetaZero - 1) * (2 * (n : ℝ) - thetaZero)) /
          ((thetaZero - 1) * (thetaZero - 2)) <
        |(eulerNumber (2 * n) : ℝ)| / |(eulerNumber (2 * n - 2) : ℝ)| ∧
      |(eulerNumber (2 * n) : ℝ)| / |(eulerNumber (2 * n - 2) : ℝ)| <
        (4 / Real.pi ^ 2) * (2 * (n : ℝ) - thetaZero - 1) * (2 * (n : ℝ) - thetaZero) := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hd8_pos : 0 < 8 * (n : ℝ) * (2 * (n : ℝ) - 1) :=
    mul_pos (by linarith) (by linarith)
  have hc_pos : 0 < Real.pi ^ 2 / (8 * (n : ℝ) * (2 * (n : ℝ) - 1)) :=
    div_pos hpi2_pos hd8_pos
  have hrel := dirichletBeta_odd_div_eq_eulerNumber_ratio hn1
  obtain ⟨hb1, hb2⟩ := dirichletBeta_odd_div_bounds hn
  rw [hrel] at hb1 hb2
  set R : ℝ := |(eulerNumber (2 * n) : ℝ)| / |(eulerNumber (2 * n - 2) : ℝ)|
  have he1 : (8 / Real.pi ^ 2) * (n : ℝ) * (2 * (n : ℝ) - 1) < R := by
    refine lt_of_mul_lt_mul_left ?_ hc_pos.le
    have h1 : (Real.pi ^ 2 / (8 * (n : ℝ) * (2 * (n : ℝ) - 1))) *
        ((8 / Real.pi ^ 2) * (n : ℝ) * (2 * (n : ℝ) - 1)) = 1 := by
      rw [div_mul_eq_mul_div (Real.pi ^ 2), div_eq_one_iff_eq hd8_pos.ne']
      field_simp [hpi2_pos.ne']
    rwa [h1]
  have he2 : R < (n : ℝ) * (2 * (n : ℝ) - 1) := by
    refine lt_of_mul_lt_mul_left ?_ hc_pos.le
    have h2 : (Real.pi ^ 2 / (8 * (n : ℝ) * (2 * (n : ℝ) - 1))) *
        ((n : ℝ) * (2 * (n : ℝ) - 1)) = Real.pi ^ 2 / 8 := by
      rw [div_mul_eq_mul_div, div_eq_div_iff hd8_pos.ne' (by norm_num)]
      ring
    rwa [h2]
  have hmono := strictLogConvexOnSet_gamma_div_gamma_mul_dirichletBeta.strictMonoOn_div_shift
    two_pos
  set p : ℝ := 2 * (n : ℝ) - 1
  have hp1 : 1 < p := by dsimp only [p]; linarith
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hg_low : gammaBetaAux (1 + 2) / gammaBetaAux 1 <
      gammaBetaAux (p + 2) / gammaBetaAux p := hmono zero_lt_one hp_pos hp1
  have hg_high : gammaBetaAux (p + 2) / gammaBetaAux p < 1 :=
    lt_of_strictMonoOn_Ioi_tendsto hmono tendsto_gammaBetaAux_shift_div_atTop hp_pos
  rw [gammaBetaAux_shift_div_eq zero_lt_one, gammaBetaAux_shift_div_eq hp_pos] at hg_low
  rw [gammaBetaAux_shift_div_eq hp_pos] at hg_high
  have hth0 : thetaZero < 0 := neg_half_lt_thetaZero_and_lt_zero.2
  have hd4_pos : 0 < 4 * (2 * (n : ℝ) - thetaZero - 1) * (2 * (n : ℝ) - thetaZero) :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hc'_pos :
      0 < Real.pi ^ 2 / (4 * (2 * (n : ℝ) - thetaZero - 1) * (2 * (n : ℝ) - thetaZero)) :=
    div_pos hpi2_pos hd4_pos
  have hp_eval : ((p + 1) * p / ((p + 1 - thetaZero) * (p - thetaZero))) *
      ((DirichletBeta.dirichletBeta ((p + 2 : ℝ) : ℂ)).re /
        (DirichletBeta.dirichletBeta (p : ℂ)).re) =
      (Real.pi ^ 2 / (4 * (2 * (n : ℝ) - thetaZero - 1) * (2 * (n : ℝ) - thetaZero))) * R := by
    have hp_add : p + 2 = 2 * (n : ℝ) + 1 := by dsimp only [p]; ring
    rw [hp_add,
      show (DirichletBeta.dirichletBeta ((2 * (n : ℝ) + 1 : ℝ) : ℂ)).re /
          (DirichletBeta.dirichletBeta (p : ℂ)).re =
        (DirichletBeta.dirichletBeta ((2 * (n : ℝ) + 1 : ℝ) : ℂ)).re /
          (DirichletBeta.dirichletBeta ((2 * (n : ℝ) - 1 : ℝ) : ℂ)).re from rfl,
      hrel, ← mul_assoc]
    congr 1
    dsimp only [p]
    have hdL : ((2 * (n : ℝ) - 1 + 1 - thetaZero) * (2 * (n : ℝ) - 1 - thetaZero)) *
        (8 * (n : ℝ) * (2 * (n : ℝ) - 1)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) hd8_pos.ne'
    rw [div_mul_div_comm, div_eq_div_iff hdL hd4_pos.ne']
    ring
  have h1_eval : (((1 : ℝ) + 1) * 1 / ((1 + 1 - thetaZero) * (1 - thetaZero))) *
      ((DirichletBeta.dirichletBeta (((1 : ℝ) + 2 : ℝ) : ℂ)).re /
        (DirichletBeta.dirichletBeta ((1 : ℝ) : ℂ)).re) =
      Real.pi ^ 2 / (4 * (thetaZero - 1) * (thetaZero - 2)) := by
    have h3 : (((1 : ℝ) + 2 : ℝ) : ℂ) = 3 := by norm_num
    rw [h3, Complex.ofReal_one, DirichletBeta.dirichletBeta_three_re,
      DirichletBeta.dirichletBeta_one_re]
    have h31 : (Real.pi ^ 3 / 32) / (Real.pi / 4) = Real.pi ^ 2 / 8 := by
      field_simp [Real.pi_ne_zero]; ring
    rw [h31, div_mul_div_comm]
    have hdL : ((1 + 1 - thetaZero) * (1 - thetaZero)) * 8 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by norm_num)
    have hdR : 4 * (thetaZero - 1) * (thetaZero - 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by linarith)
    rw [div_eq_div_iff hdL hdR]
    ring
  rw [h1_eval, hp_eval] at hg_low
  rw [hp_eval] at hg_high
  have he3 : ((2 * (n : ℝ) - thetaZero - 1) * (2 * (n : ℝ) - thetaZero)) /
      ((thetaZero - 1) * (thetaZero - 2)) < R := by
    refine lt_of_mul_lt_mul_left ?_ hc'_pos.le
    have h3 : (Real.pi ^ 2 / (4 * (2 * (n : ℝ) - thetaZero - 1) * (2 * (n : ℝ) - thetaZero))) *
        (((2 * (n : ℝ) - thetaZero - 1) * (2 * (n : ℝ) - thetaZero)) /
          ((thetaZero - 1) * (thetaZero - 2))) =
        Real.pi ^ 2 / (4 * (thetaZero - 1) * (thetaZero - 2)) := by
      have ht_ne : (thetaZero - 1) * (thetaZero - 2) ≠ 0 :=
        mul_ne_zero (by linarith) (by linarith)
      have ht4_ne : 4 * (thetaZero - 1) * (thetaZero - 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by linarith)
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hd4_pos.ne' ht_ne) ht4_ne]
      ring
    rwa [h3]
  have he4 :
      R < (4 / Real.pi ^ 2) * (2 * (n : ℝ) - thetaZero - 1) * (2 * (n : ℝ) - thetaZero) := by
    refine lt_of_mul_lt_mul_left ?_ hc'_pos.le
    have h4 : (Real.pi ^ 2 / (4 * (2 * (n : ℝ) - thetaZero - 1) * (2 * (n : ℝ) - thetaZero))) *
        ((4 / Real.pi ^ 2) * (2 * (n : ℝ) - thetaZero - 1) * (2 * (n : ℝ) - thetaZero)) = 1 := by
      rw [div_mul_eq_mul_div (Real.pi ^ 2), div_eq_one_iff_eq hd4_pos.ne']
      field_simp [hpi2_pos.ne']
    rwa [h4]
  exact ⟨he1, he2, he3, he4⟩

/-- **Corollary 5 (all four strict inequalities for `n ≥ 2`)**: for every integer `n ≥ 2`,
* `(8 / π ^ 2) * n * (2n - 1) < |E_{2n}| / |E_{2n - 2}| < n * (2n - 1)`, and
* `(1 / 15) * (4n + 1) * (4n - 1) < |E_{2n}| / |E_{2n - 2}| < (1 / π ^ 2) * (4n + 1) * (4n - 1)`.
-/
theorem eulerNumber_ratio_bounds_ge_two {n : ℕ} (hn : 2 ≤ n) :
    (8 / Real.pi ^ 2) * (n : ℝ) * (2 * (n : ℝ) - 1) <
        |(eulerNumber (2 * n) : ℝ)| / |(eulerNumber (2 * n - 2) : ℝ)| ∧
      |(eulerNumber (2 * n) : ℝ)| / |(eulerNumber (2 * n - 2) : ℝ)| <
        (n : ℝ) * (2 * (n : ℝ) - 1) ∧
      (1 / 15 : ℝ) * (4 * (n : ℝ) + 1) * (4 * (n : ℝ) - 1) <
        |(eulerNumber (2 * n) : ℝ)| / |(eulerNumber (2 * n - 2) : ℝ)| ∧
      |(eulerNumber (2 * n) : ℝ)| / |(eulerNumber (2 * n - 2) : ℝ)| <
        (1 / Real.pi ^ 2) * (4 * (n : ℝ) + 1) * (4 * (n : ℝ) - 1) := by
  obtain ⟨he1, he2, he3, he4⟩ := eulerNumber_ratio_bounds_thetaZero_ge_two hn
  obtain ⟨hth_gt, hth_lt⟩ := neg_half_lt_thetaZero_and_lt_zero
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set s : ℝ := -thetaZero
  have hs0 : 0 < s := by dsimp only [s]; linarith
  have hs_half : s < 1 / 2 := by dsimp only [s]; linarith
  have hlow_alg : (1 / 15 : ℝ) * (4 * (n : ℝ) + 1) * (4 * (n : ℝ) - 1) <
      ((2 * (n : ℝ) - thetaZero - 1) * (2 * (n : ℝ) - thetaZero)) /
        ((thetaZero - 1) * (thetaZero - 2)) := by
    have hden_pos : 0 < (thetaZero - 1) * (thetaZero - 2) :=
      mul_pos_of_neg_of_neg (by linarith) (by linarith)
    rw [show (1 / 15 : ℝ) * (4 * (n : ℝ) + 1) * (4 * (n : ℝ) - 1) =
          (16 * (n : ℝ) ^ 2 - 1) / 15 by ring,
      div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 15) hden_pos]
    have hid : 15 * ((2 * (n : ℝ) - thetaZero - 1) * (2 * (n : ℝ) - thetaZero)) -
        (16 * (n : ℝ) ^ 2 - 1) * ((thetaZero - 1) * (thetaZero - 2)) =
        2 * ((n : ℝ) - 1) * (1 - 2 * s) * (4 * ((n : ℝ) + 1) * s + 14 * (n : ℝ) - 1) := by
      dsimp only [s]; ring
    have hpos : 0 < 2 * ((n : ℝ) - 1) * (1 - 2 * s) *
        (4 * ((n : ℝ) + 1) * s + 14 * (n : ℝ) - 1) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by nlinarith)
    linarith
  have hhigh_alg : (4 / Real.pi ^ 2) * (2 * (n : ℝ) - thetaZero - 1) *
      (2 * (n : ℝ) - thetaZero) <
      (1 / Real.pi ^ 2) * (4 * (n : ℝ) + 1) * (4 * (n : ℝ) - 1) := by
    have hprod_lt : (2 * (n : ℝ) - thetaZero - 1) * (2 * (n : ℝ) - thetaZero) <
        (2 * (n : ℝ) - 1 / 2) * (2 * (n : ℝ) + 1 / 2) :=
      mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
    have hpi_pos : 0 < 4 / Real.pi ^ 2 := div_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)
    calc (4 / Real.pi ^ 2) * (2 * (n : ℝ) - thetaZero - 1) * (2 * (n : ℝ) - thetaZero)
        = (4 / Real.pi ^ 2) *
            ((2 * (n : ℝ) - thetaZero - 1) * (2 * (n : ℝ) - thetaZero)) := by ring
      _ < (4 / Real.pi ^ 2) * ((2 * (n : ℝ) - 1 / 2) * (2 * (n : ℝ) + 1 / 2)) :=
          mul_lt_mul_of_pos_left hprod_lt hpi_pos
      _ = (1 / Real.pi ^ 2) * (4 * (n : ℝ) + 1) * (4 * (n : ℝ) - 1) := by ring
  exact ⟨he1, he2, hlow_alg.trans he3, he4.trans hhigh_alg⟩

/-- **Corollary 5 on `n ≥ 1`**: for every integer `n ≥ 1`, the outer Euler-number ratio bounds hold
strictly (`<`), while the inner bounds `≤ n * (2n - 1)` and `(1 / 15) * (4n + 1) * (4n - 1) ≤`
hold non-strictly across all `n ≥ 1` (with equality at `n = 1`). -/
theorem eulerNumber_ratio_bounds_ge_one {n : ℕ} (hn : 1 ≤ n) :
    (8 / Real.pi ^ 2) * (n : ℝ) * (2 * (n : ℝ) - 1) <
        |(eulerNumber (2 * n) : ℝ)| / |(eulerNumber (2 * n - 2) : ℝ)| ∧
      |(eulerNumber (2 * n) : ℝ)| / |(eulerNumber (2 * n - 2) : ℝ)| ≤
        (n : ℝ) * (2 * (n : ℝ) - 1) ∧
      (1 / 15 : ℝ) * (4 * (n : ℝ) + 1) * (4 * (n : ℝ) - 1) ≤
        |(eulerNumber (2 * n) : ℝ)| / |(eulerNumber (2 * n - 2) : ℝ)| ∧
      |(eulerNumber (2 * n) : ℝ)| / |(eulerNumber (2 * n - 2) : ℝ)| <
        (1 / Real.pi ^ 2) * (4 * (n : ℝ) + 1) * (4 * (n : ℝ) - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    have hlow1 : 1 <
        (DirichletBeta.dirichletBeta (((1 : ℝ) + 2 : ℝ) : ℂ)).re /
          (DirichletBeta.dirichletBeta ((1 : ℝ) : ℂ)).re :=
      lt_of_strictAntiOn_Ioi_tendsto
        (strictLogConcaveOnSet_dirichletBeta.strictAntiOn_div_shift two_pos)
        tendsto_beta_shift_div_atTop zero_lt_one
    have h3 : (((1 : ℝ) + 2 : ℝ) : ℂ) = 3 := by norm_num
    have h31 :
        (DirichletBeta.dirichletBeta (((1 : ℝ) + 2 : ℝ) : ℂ)).re /
          (DirichletBeta.dirichletBeta ((1 : ℝ) : ℂ)).re = Real.pi ^ 2 / 8 := by
      rw [h3, Complex.ofReal_one, DirichletBeta.dirichletBeta_three_re,
        DirichletBeta.dirichletBeta_one_re]
      field_simp [Real.pi_ne_zero]; ring
    rw [h31] at hlow1
    have h8_lt_pi2 : 8 < Real.pi ^ 2 := by linarith
    have hhigh1 : gammaBetaAux (1 + 2) / gammaBetaAux 1 < 1 :=
      lt_of_strictMonoOn_Ioi_tendsto
        (strictLogConvexOnSet_gamma_div_gamma_mul_dirichletBeta.strictMonoOn_div_shift two_pos)
        tendsto_gammaBetaAux_shift_div_atTop zero_lt_one
    rw [gammaBetaAux_shift_div_eq zero_lt_one, h31] at hhigh1
    obtain ⟨hth_gt, hth_lt⟩ := neg_half_lt_thetaZero_and_lt_zero
    have hden_pos : 0 < (1 + 1 - thetaZero) * (1 - thetaZero) :=
      mul_pos (by linarith) (by linarith)
    have hden_lt : 4 * ((1 + 1 - thetaZero) * (1 - thetaZero)) < 15 := by
      have hm : (1 + 1 - thetaZero) * (1 - thetaZero) < (5 / 2 : ℝ) * (3 / 2) :=
        mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
      linarith
    have hpi2_lt : Real.pi ^ 2 < 4 * ((1 + 1 - thetaZero) * (1 - thetaZero)) := by
      have hm := mul_lt_mul_of_pos_left hhigh1 (mul_pos (by norm_num : (0 : ℝ) < 4) hden_pos)
      have hlhs : 4 * ((1 + 1 - thetaZero) * (1 - thetaZero)) *
          (((1 : ℝ) + 1) * 1 / ((1 + 1 - thetaZero) * (1 - thetaZero)) * (Real.pi ^ 2 / 8)) =
          Real.pi ^ 2 := by
        rw [div_mul_div_comm, mul_div_assoc',
          div_eq_iff (mul_ne_zero hden_pos.ne' (by norm_num))]
        ring
      rwa [hlhs, mul_one] at hm
    have h8 : 8 / Real.pi ^ 2 < 1 := (div_lt_one hpi2_pos).mpr h8_lt_pi2
    have h15 : 1 < (1 / Real.pi ^ 2) * 5 * 3 := by
      rw [show (1 / Real.pi ^ 2) * 5 * 3 = 15 / Real.pi ^ 2 by ring]
      exact (one_lt_div hpi2_pos).mpr (hpi2_lt.trans hden_lt)
    norm_num [eulerNumber_two, eulerNumber_zero] at h8 h15 ⊢
    exact ⟨h8, h15⟩
  · obtain ⟨h1, h2, h3, h4⟩ := eulerNumber_ratio_bounds_ge_two hn2
    exact ⟨h1, h2.le, h3.le, h4⟩

end Papers.arxiv_2507_10954
