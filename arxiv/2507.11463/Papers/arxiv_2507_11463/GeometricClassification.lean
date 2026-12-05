module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajrudin Fejzić, "The
   Marcinkiewicz-Zygmund Property for Riemann Differences with Geometric Nodes",
   arXiv:2507.11463, https://arxiv.org/abs/2507.11463. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11463.Recurrence
public import Papers.arxiv_2507_11463.RiemannDiff

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Classification of Geometric-Node Differences and Explicit Examples

Formalizes Section 4 of `arXiv:2507.11463` (`Th8.tex`, lines
526–663): polynomial factorization of geometric-node difference operators, critical-annulus
MZ classification (complex, real, and symmetric geometric nodes), and two fourth-order five-node
Riemann difference examples.

## Main declarations

* `Papers.arxiv_2507_11463.geoDiffOpNoZero_factor`, `geoDiffOp_factor`,
  `geoDiffOp_factor_of_apply_zero`, `lemma_4_1_literal_false`
* `Papers.arxiv_2507_11463.geoDiffOpNoZero_eval_eigenfn`, `geoDiffOp_eval_eigenfn`,
  `geoDiffOp_hasMZProperty_iff`, `theorem_4_2_literal_annulus_false`
* `Papers.arxiv_2507_11463.geoDiffOpReal_hasRealMZProperty_iff`
* `Papers.arxiv_2507_11463.symmGeoDiffOp_add_neg`, `symmGeoDiffOp_sub_neg`,
  `symmGeoDiffOp_hasMZProperty_iff`, `symmGeoDiffOpReal_hasRealMZProperty_iff`
* `Papers.arxiv_2507_11463.example_4_4`, `example_4_5`

## Source correspondence

* Lemma 4.1 (`\label{ll1}`, `Th8.tex:546-551`): `geoDiffOpNoZero_factor`, `geoDiffOp_factor`,
  `geoDiffOp_factor_of_apply_zero`, and `lemma_4_1_literal_false`.
* Theorem 4.2 (`\label{m}`, `Th8.tex:566-571`): `geoDiffOpNoZero_eval_eigenfn`,
  `geoDiffOp_eval_eigenfn`, `geoDiffOp_hasMZProperty_iff`, `theorem_4_2_literal_annulus_false`.
* Remark 4.3 (`Th8.tex:585-587`): `geoDiffOpReal_hasRealMZProperty_iff`.
* Corollary 4.3 (`\label{cor:symmetric-geo}`, `Th8.tex:589-602`):
  `symmGeoDiffOp_hasMZProperty_iff`, `symmGeoDiffOpReal_hasRealMZProperty_iff`.
* Examples 4.4 and 4.5 (`Th8.tex:633-659`): `example_4_4` and `example_4_5`.

## Formalization Notes

* Lemma 4.1 (`Th8.tex:546-551`) omits `(-p(1)) * f(0)` in `Df(h) = Rf(qh) - A Rf(h)`; proved
  sharply in `geoDiffOp_factor` and refuted literally in `lemma_4_1_literal_false`.
* Theorem 4.2 (`Th8.tex:566-571`, and Corollary 4.3 at `Th8.tex:600`) states only
  `|q|^(n-1) < |z| ≤ |q|^n` for all `q ∈ ℝ \ {0, ±1}`, which is empty for `0 < |q| < 1`.
  We use `criticalAnnulus q n` and refute the literal statement in
  `theorem_4_2_literal_annulus_false`.
-/

public section

namespace Papers.arxiv_2507_11463

open Asymptotics Filter Topology
open scoped Nat Polynomial

/-! ### 1. Polynomial Factorization of Geometric-Node Operators -/

section Factorization

private lemma sum_range_coeff_eq {p : ℂ[X]} {M : ℕ} (hM : p.natDegree ≤ M)
    (q : ℝ) (f : ℝ → ℂ) (h : ℝ) :
    ∑ k ∈ Finset.range (M + 1), p.coeff k * f (q ^ k * h) =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * f (q ^ k * h) := by
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hM)) fun k _ hk ↦ ?_).symm
  have hlt : p.natDegree < k := by rw [Finset.mem_range, not_lt] at hk; omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]

/-- Factoring out a linear factor `(X - C A)` from a geometric-node difference operator without
the `0`-node term yields the recurrence `R(q * h) - A * R(h)`. -/
theorem geoDiffOpNoZero_factor (A : ℂ) (r : ℂ[X]) (q : ℝ) (f : ℝ → ℂ) (h : ℝ) :
    geoDiffOpNoZero ((Polynomial.X - Polynomial.C A) * r) q f h =
      geoDiffOpNoZero r q f (q * h) - A * geoDiffOpNoZero r q f h := by
  have hdeg_le : ((Polynomial.X - Polynomial.C A) * r).natDegree ≤ r.natDegree + 1 :=
    (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_X_sub_C]; omega)
  rw [geoDiffOpNoZero_apply, ← sum_range_coeff_eq hdeg_le]
  have hcoeff0 : ((Polynomial.X - Polynomial.C A) * r).coeff 0 = -A * r.coeff 0 := by
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul]; ring
  rw [Finset.sum_range_succ', hcoeff0, pow_zero, one_mul]
  have hsplit : ∑ k ∈ Finset.range (r.natDegree + 1),
      ((Polynomial.X - Polynomial.C A) * r).coeff (k + 1) * f (q ^ (k + 1) * h) =
      (∑ k ∈ Finset.range (r.natDegree + 1), r.coeff k * f (q ^ k * (q * h))) -
        ∑ k ∈ Finset.range (r.natDegree + 1), A * (r.coeff (k + 1) * f (q ^ (k + 1) * h)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
      show q ^ (k + 1) * h = q ^ k * (q * h) by rw [pow_succ']; ring]; ring
  have htail : geoDiffOpNoZero r q f h =
      (∑ k ∈ Finset.range (r.natDegree + 1), r.coeff (k + 1) * f (q ^ (k + 1) * h)) +
        r.coeff 0 * f h := by
    rw [geoDiffOpNoZero_apply, ← sum_range_coeff_eq (Nat.le_succ r.natDegree),
      Finset.sum_range_succ']; simp only [pow_zero, one_mul]
  rw [hsplit, geoDiffOpNoZero_apply, htail, mul_add, Finset.mul_sum]; ring

/-- Exact polynomial factorization identity for `geoDiffOp`, retaining the `0`-node boundary
contribution `(-p.eval 1) * f 0`. -/
theorem geoDiffOp_factor {p r : ℂ[X]} {A : ℂ}
    (hp : p = (Polynomial.X - Polynomial.C A) * r) (q : ℝ) (f : ℝ → ℂ) (h : ℝ) :
    geoDiffOp p q f h =
      (-p.eval 1) * f 0 + (geoDiffOpNoZero r q f (q * h) - A * geoDiffOpNoZero r q f h) := by
  rw [geoDiffOp_apply, ← geoDiffOpNoZero_apply, hp, geoDiffOpNoZero_factor]

/-- When `f 0 = 0`, the polynomial factorization identity for `geoDiffOp` reduces to the
homogeneous recurrence `geoDiffOpNoZero r q f (q * h) - A * geoDiffOpNoZero r q f h`. -/
theorem geoDiffOp_factor_of_apply_zero {p r : ℂ[X]} {A : ℂ}
    (hp : p = (Polynomial.X - Polynomial.C A) * r) (q : ℝ) {f : ℝ → ℂ} (hf0 : f 0 = 0)
    (h : ℝ) :
    geoDiffOp p q f h = geoDiffOpNoZero r q f (q * h) - A * geoDiffOpNoZero r q f h := by
  rw [geoDiffOp_factor hp q f h, hf0, mul_zero, zero_add]

/-- Refutation of the literal omission of `(-p.eval 1) * f 0` in the geometric factorization
lemma: witnessed at `q = 2`, `p = X - C 2`, `r = 1`, `A = 2`, `f = fun _ ↦ 1`, `h = 1`. -/
theorem lemma_4_1_literal_false :
    ¬ (∀ (q : ℝ), q ≠ 0 → |q| ≠ 1 → ∀ (p r : ℂ[X]), p ≠ 0 → ∀ (A : ℂ),
      p.eval A = 0 → p = (Polynomial.X - Polynomial.C A) * r →
      ∀ (f : ℝ → ℂ) (h : ℝ),
        geoDiffOp p q f h =
          geoDiffOpNoZero r q f (q * h) - A * geoDiffOpNoZero r q f h) := by
  intro hall; let p : ℂ[X] := Polynomial.X - Polynomial.C 2
  have heq := hall 2 (by norm_num) (by norm_num) p 1 (Polynomial.X_sub_C_ne_zero 2) 2
    (by simp [p]) (by simp [p]) (fun _ ↦ 1) 1
  have hlhs : geoDiffOp p 2 (fun _ ↦ 1) 1 = 0 := by
    rw [geoDiffOp_apply, Polynomial.natDegree_X_sub_C, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [p, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.coeff_sub,
      Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, Polynomial.coeff_X_one,
      Polynomial.coeff_C_succ, mul_one]; ring
  have hrhs : geoDiffOpNoZero (1 : ℂ[X]) 2 (fun _ ↦ 1) (2 * 1) -
      2 * geoDiffOpNoZero (1 : ℂ[X]) 2 (fun _ ↦ 1) 1 = -1 := by
    simp [geoDiffOpNoZero_apply]; norm_num
  rw [hlhs, hrhs] at heq; norm_num at heq

end Factorization

/-! ### 2. Geometric-Node MZ Classification and Real Counterparts -/

section GeometricClassification

private lemma geoDiffOp_eq_add_geoDiffOpNoZero (p : ℂ[X]) (q : ℝ) (f : ℝ → ℂ) (h : ℝ) :
    geoDiffOp p q f h = (-p.eval 1) * f 0 + geoDiffOpNoZero p q f h := by
  rw [geoDiffOp_apply, geoDiffOpNoZero_apply]

private lemma eigenfn_iterate {q : ℝ} {A : ℂ} {R : ℝ → ℂ}
    (hrec : ∀ h : ℝ, R (q * h) = A * R h) (k : ℕ) (h : ℝ) :
    R (q ^ k * h) = A ^ k * R h := by
  induction k generalizing h with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, hrec (q ^ k * h), ih h, pow_succ', mul_assoc]

/-- Action of `geoDiffOpNoZero p q` on a scaling eigenfunction `R (q * h) = A * R h`. -/
theorem geoDiffOpNoZero_eval_eigenfn (p : ℂ[X]) (q : ℝ) (A : ℂ) (R : ℝ → ℂ)
    (hrec : ∀ h : ℝ, R (q * h) = A * R h) (h : ℝ) :
    geoDiffOpNoZero p q R h = p.eval A * R h := by
  rw [geoDiffOpNoZero_apply]
  have hterm : ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * R (q ^ k * h) =
      (∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * A ^ k) * R h := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [eigenfn_iterate hrec k h, mul_assoc]
  rw [hterm, Polynomial.eval_eq_sum_range]

/-- Action of `geoDiffOp p q` on a scaling eigenfunction `R (q * h) = A * R h` satisfying
`R 0 = 0`. -/
theorem geoDiffOp_eval_eigenfn (p : ℂ[X]) (q : ℝ) (A : ℂ) (R : ℝ → ℂ)
    (hrec : ∀ h : ℝ, R (q * h) = A * R h) (hR0 : R 0 = 0) (h : ℝ) :
    geoDiffOp p q R h = p.eval A * R h := by
  rw [geoDiffOp_eq_add_geoDiffOpNoZero, hR0, mul_zero, zero_add,
    geoDiffOpNoZero_eval_eigenfn p q A R hrec h]

private lemma geoDiffOpNoZero_isLittleO_of_geoDiffOp {n : ℕ} {q : ℝ} (hq0 : q ≠ 0)
    (p : ℂ[X]) {f : ℝ → ℂ} (hf : f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ (n - 1))
    (hDf : geoDiffOp p q f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) :
    geoDiffOpNoZero p q f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n := by
  have hR_prev : geoDiffOpNoZero p q f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ (n - 1) := by
    rw [show geoDiffOpNoZero p q f = diffOp (Finset.range (p.natDegree + 1)) p.coeff
        (fun k ↦ q ^ k) f from funext fun h ↦ by rw [diffOp_apply, geoDiffOpNoZero_apply]]
    exact diffOp_isLittleO_of_ne_zero _ _ _ hf fun k _ ↦ pow_ne_zero k hq0
  have hsub : Tendsto (fun h ↦ geoDiffOp p q f h - geoDiffOpNoZero p q f h) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [sub_zero] using (tendsto_zero_of_isLittleO_nhdsWithin_ne_pow hDf).sub
      (tendsto_zero_of_isLittleO_nhdsWithin_ne_pow hR_prev)
  have hconst0 : (-p.eval 1) * f 0 = 0 := tendsto_nhds_unique tendsto_const_nhds
    (hsub.congr fun h ↦ by rw [geoDiffOp_eq_add_geoDiffOpNoZero, add_sub_cancel_right])
  exact hDf.congr' (Eventually.of_forall fun h ↦ by
    rw [geoDiffOp_eq_add_geoDiffOpNoZero, hconst0, zero_add]) EventuallyEq.rfl

private lemma geoDiffOpNoZero_decay_of_no_annulus_roots {n : ℕ} (hn : 1 ≤ n) {q : ℝ}
    (hq0 : q ≠ 0) (hq1 : |q| ≠ 1) {f : ℝ → ℂ} (hf : f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ (n - 1)) :
    ∀ (d : ℕ) (p : ℂ[X]), p.natDegree ≤ d → p ≠ 0 →
      (∀ z ∈ criticalAnnulus q n, p.eval z ≠ 0) →
      (geoDiffOpNoZero p q f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) →
      (f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) := by
  intro d
  induction d with
  | zero =>
    intro p hdeg hp0 _ hDp
    have hdeg0 : p.natDegree = 0 := Nat.le_zero.mp hdeg
    have hc0 : p.coeff 0 ≠ 0 := fun h0 ↦ hp0 (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, h0, map_zero])
    have hmul : (fun h : ℝ ↦ p.coeff 0 * f h) =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n :=
      hDp.congr' (Eventually.of_forall fun h ↦ by
        rw [geoDiffOpNoZero_apply, hdeg0, Finset.sum_range_one, pow_zero, one_mul]) EventuallyEq.rfl
    exact ((Asymptotics.isBigO_const_mul_self (p.coeff 0)⁻¹ _ _).trans_isLittleO hmul).congr'
      (Eventually.of_forall fun h ↦ by simp [inv_mul_cancel_left₀ hc0]) EventuallyEq.rfl
  | succ d ih =>
    intro p hdeg hp0 hroots hDp
    by_cases hle : p.natDegree ≤ d
    · exact ih p hle hp0 hroots hDp
    · obtain ⟨A, hA_root⟩ := IsAlgClosed.exists_root p
        ((Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)).ne')
      obtain ⟨r, hp_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hA_root
      have hr0 : r ≠ 0 := right_ne_zero_of_mul (hp_eq ▸ hp0)
      have hr_deg : r.natDegree ≤ d := by
        have := (Polynomial.monic_X_sub_C A).natDegree_mul' hr0
        rw [← hp_eq, Polynomial.natDegree_X_sub_C] at this; omega
      have hR_prev : geoDiffOpNoZero r q f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ (n - 1) := by
        rw [show geoDiffOpNoZero r q f = diffOp (Finset.range (r.natDegree + 1)) r.coeff
            (fun k ↦ q ^ k) f from funext fun h ↦ by rw [diffOp_apply, geoDiffOpNoZero_apply]]
        exact diffOp_isLittleO_of_ne_zero _ _ _ hf fun k _ ↦ pow_ne_zero k hq0
      exact ih r hr_deg hr0
        (fun z hz hrz ↦ hroots z hz (by rw [hp_eq, Polynomial.eval_mul, hrz, mul_zero]))
        (recurrence_trichotomy_decay hn hq0 hq1 (fun hm ↦ hroots A hm hA_root)
          (fun h _ ↦ by rw [hp_eq, geoDiffOpNoZero_factor]) hDp hR_prev)

/-- Complete root-location classification of `HasMZProperty` for geometric-node difference
operators `geoDiffOp p q`: the MZ property of order `n ≥ 1` holds if and only if `p` has no
roots in `criticalAnnulus q n`. -/
theorem geoDiffOp_hasMZProperty_iff {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : q ≠ 0) (hq1 : |q| ≠ 1)
    (p : ℂ[X]) :
    HasMZProperty (geoFinset p) (geoCoeffs p) (geoNodes q) n ↔
      ∀ z ∈ criticalAnnulus q n, p.eval z ≠ 0 := by
  constructor
  · intro hmz A hA hroot
    obtain ⟨R, hrec, hR0, _, hR_prev, hR_not⟩ := exists_annulus_eigenfn hn hq0 hq1 hA
    exact hR_not ((hasMZProperty_iff _ _ _ _).mp hmz R hR_prev (by
      rw [show diffOp (geoFinset p) (geoCoeffs p) (geoNodes q) R = 0 from funext fun h ↦ by
        rw [← geoDiffOp_eq_diffOp, geoDiffOp_eval_eigenfn p q A R hrec hR0 h, hroot, zero_mul]; rfl]
      exact isLittleO_zero _ _))
  · intro hroots; rw [hasMZProperty_iff]; intro f hf hDf
    obtain ⟨z₀, hz₀⟩ := criticalAnnulus_nonempty hq0 hq1 hn
    have hp0 : p ≠ 0 := fun hp ↦ hroots z₀ hz₀ (by rw [hp, Polynomial.eval_zero])
    have hDp : geoDiffOp p q f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n := hDf.congr'
      (Eventually.of_forall fun h ↦ (geoDiffOp_eq_diffOp p q f h).symm) EventuallyEq.rfl
    exact geoDiffOpNoZero_decay_of_no_annulus_roots hn hq0 hq1 hf p.natDegree p le_rfl hp0
      hroots (geoDiffOpNoZero_isLittleO_of_geoDiffOp hq0 p hf hDp)

/-- Refutation of the unbranched literal annulus `|q| ^ (n - 1) < ‖z‖ ≤ |q| ^ n` when
`0 < |q| < 1`: witnessed at `q = 1 / 2`, `n = 2`, `p = Polynomial.X - Polynomial.C (1 / 3)`. -/
theorem theorem_4_2_literal_annulus_false :
    ¬ (∀ (n : ℕ), 1 ≤ n → ∀ (q : ℝ), q ≠ 0 → |q| ≠ 1 → ∀ (p : ℂ[X]), p ≠ 0 →
      (HasMZProperty (geoFinset p) (geoCoeffs p) (geoNodes q) n ↔
        ∀ z ∈ ({z : ℂ | |q| ^ (n - 1) < ‖z‖ ∧ ‖z‖ ≤ |q| ^ n} : Set ℂ),
          p.eval z ≠ 0)) := by
  intro hall; let p : ℂ[X] := Polynomial.X - Polynomial.C (1 / 3 : ℂ)
  have hiff := hall 2 (by norm_num) (1 / 2) (by norm_num) (by norm_num) p
    (Polynomial.X_sub_C_ne_zero _)
  have hvac : ∀ z ∈ ({z : ℂ | |(1 / 2 : ℝ)| ^ (2 - 1) < ‖z‖ ∧
      ‖z‖ ≤ |(1 / 2 : ℝ)| ^ 2} : Set ℂ), p.eval z ≠ 0 := fun z hz ↦ by norm_num at hz; linarith
  have hmem : (1 / 3 : ℂ) ∈ criticalAnnulus (1 / 2) 2 := by
    rw [mem_criticalAnnulus_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)]
    rw [show ‖(1 / 3 : ℂ)‖ = 1 / 3 by norm_num]; norm_num
  exact ((geoDiffOp_hasMZProperty_iff (by norm_num) (by norm_num) (by norm_num) p).mp
    (hiff.mpr hvac) (1 / 3 : ℂ) hmem) (by simp [p])

private lemma diffOp_ofReal_re {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (f : ℝ → ℂ) (h : ℝ) :
    (diffOp s (fun k ↦ (a k : ℂ)) b f h).re = realDiffOp s a b (fun x ↦ (f x).re) h := by
  simp only [diffOp_apply, realDiffOp_apply, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma diffOp_ofReal_im {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (f : ℝ → ℂ) (h : ℝ) :
    (diffOp s (fun k ↦ (a k : ℂ)) b f h).im = realDiffOp s a b (fun x ↦ (f x).im) h := by
  simp only [diffOp_apply, realDiffOp_apply, Complex.im_sum, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

private lemma realDiffOp_congr_coeffs {ι : Type*} (s : Finset ι) {a₁ a₂ : ι → ℝ}
    (ha : ∀ x, a₁ x = a₂ x) (b : ι → ℝ) (f : ℝ → ℝ) (h : ℝ) :
    realDiffOp s a₁ b f h = realDiffOp s a₂ b f h := by
  simp only [realDiffOp_apply]; exact Finset.sum_congr rfl fun k _ ↦ by rw [ha k]

private lemma ofReal_poly_coeff (p : ℝ[X]) (k : ℕ) :
    (p.map Complex.ofRealHom).coeff k = ((p.coeff k : ℝ) : ℂ) := by rw [Polynomial.coeff_map]; rfl

private lemma ofReal_poly_eval_one (p : ℝ[X]) :
    (p.map Complex.ofRealHom).eval 1 = ((p.eval 1 : ℝ) : ℂ) := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
    Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
  simp only [ofReal_poly_coeff, one_pow, mul_one]; push_cast; rfl

private lemma hasRealMZProperty_iff_hasMZProperty {ι : Type*} (s : Finset ι) (aR : ι → ℝ)
    (aC : ι → ℂ) (b : ι → ℝ) (n : ℕ)
    (hdiff : ∀ f h, diffOp s (fun x ↦ (aR x : ℂ)) b f h = diffOp s aC b f h) :
    HasRealMZProperty s aR b n ↔ HasMZProperty s aC b n := by
  have hconv : HasMZProperty s (fun x ↦ (aR x : ℂ)) b n ↔ HasMZProperty s aC b n := by
    simp_rw [hasMZProperty_iff]
    exact forall_congr' fun f ↦ imp_congr_right fun _ ↦ imp_congr
      (by simp_rw [show diffOp s (fun x ↦ (aR x : ℂ)) b f = diffOp s aC b f from
        funext (hdiff f)]) Iff.rfl
  rw [← hconv]; refine ⟨fun hmz ↦ ?_, fun hC ↦ hC.hasRealMZProperty⟩
  rw [hasMZProperty_iff]; intro f hf hDf
  have hparts := (isLittleO_nhdsWithin_ne_complex_iff f (n - 1)).mp hf
  have hDparts := (isLittleO_nhdsWithin_ne_complex_iff _ n).mp hDf
  exact (isLittleO_nhdsWithin_ne_complex_iff f n).mpr
    ⟨(hasRealMZProperty_iff _ _ _ _).mp hmz _ hparts.1 (hDparts.1.congr'
      (Eventually.of_forall fun h ↦ diffOp_ofReal_re s aR b f h) EventuallyEq.rfl),
     (hasRealMZProperty_iff _ _ _ _).mp hmz _ hparts.2 (hDparts.2.congr'
      (Eventually.of_forall fun h ↦ diffOp_ofReal_im s aR b f h) EventuallyEq.rfl)⟩

private lemma geoDiffOpReal_eq_realDiffOp' (p : ℝ[X]) (q : ℝ) (f : ℝ → ℝ) (h : ℝ) :
    geoDiffOpReal p q f h =
      realDiffOp (geoFinset (p.map Complex.ofRealHom))
        (fun x ↦ match x with | none => -p.eval 1 | some k => p.coeff k) (geoNodes q) f h := by
  rw [geoDiffOpReal_eq_realDiffOp]
  exact realDiffOp_congr_coeffs _ (fun x ↦ by cases x <;> rfl) _ _ _

private lemma geoDiffOpReal_diffOp_eq (p : ℝ[X]) (q : ℝ) (f : ℝ → ℂ) (h : ℝ) :
    diffOp (geoFinset (p.map Complex.ofRealHom))
        (fun x ↦ ((match x with | none => -p.eval 1 | some k => p.coeff k : ℝ) : ℂ))
        (geoNodes q) f h =
      diffOp (geoFinset (p.map Complex.ofRealHom))
        (geoCoeffs (p.map Complex.ofRealHom)) (geoNodes q) f h := by
  have hdeg : (p.map Complex.ofRealHom).natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective _
  refine Complex.ext ?_ ?_ <;>
  · first | rw [diffOp_ofReal_re] | rw [diffOp_ofReal_im]
    rw [← geoDiffOpReal_eq_realDiffOp', ← geoDiffOp_eq_diffOp]
    simp only [geoDiffOp_apply, geoDiffOpReal_apply, hdeg, ofReal_poly_eval_one, ofReal_poly_coeff,
      ← Complex.ofReal_neg, Complex.add_re, Complex.add_im, Complex.re_sum, Complex.im_sum,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero]

/-- Real-coefficient classification of `HasRealMZProperty` for `geoDiffOpReal`: real MZ
holds of order `n ≥ 1` if and only if the complexified polynomial has no roots in
`criticalAnnulus q n`. -/
theorem geoDiffOpReal_hasRealMZProperty_iff {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : q ≠ 0)
    (hq1 : |q| ≠ 1) (p : ℝ[X]) :
    HasRealMZProperty (geoFinset (p.map Complex.ofRealHom))
      (fun x ↦ match x with | none => -p.eval 1 | some k => p.coeff k) (geoNodes q) n ↔
      ∀ z ∈ criticalAnnulus q n, (p.map Complex.ofRealHom).eval z ≠ 0 :=
  (hasRealMZProperty_iff_hasMZProperty _ _ _ _ _ (geoDiffOpReal_diffOp_eq p q)).trans
    (geoDiffOp_hasMZProperty_iff hn hq0 hq1 (p.map Complex.ofRealHom))

end GeometricClassification

/-! ### 3. Symmetric Geometric-Node Classification -/

section SymmetricGeometric

/-- Even-part identity: `symmGeoDiffOp pPos pNeg q f h + symmGeoDiffOp pPos pNeg q f (-h)`
equals `geoDiffOp (symmPlusPoly pPos pNeg) q (fun x ↦ f x + f (-x)) h`. -/
theorem symmGeoDiffOp_add_neg (pPos pNeg : ℂ[X]) (q : ℝ) (f : ℝ → ℂ) (h : ℝ) :
    symmGeoDiffOp pPos pNeg q f h + symmGeoDiffOp pPos pNeg q f (-h) =
      geoDiffOp (symmPlusPoly pPos pNeg) q (fun x ↦ f x + f (-x)) h := by
  have hdeg : (symmPlusPoly pPos pNeg).natDegree ≤ max pPos.natDegree pNeg.natDegree := by
    rw [symmPlusPoly_def]; exact Polynomial.natDegree_add_le pPos pNeg
  rw [symmGeoDiffOp_apply, symmGeoDiffOp_apply, geoDiffOp_apply,
    ← sum_range_coeff_eq hdeg q (fun x ↦ f x + f (-x)) h, symmPlusPoly_def, Polynomial.eval_add]
  simp_rw [Polynomial.coeff_add, neg_zero]
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  have hsum : ∀ k, (pPos.coeff k * f (q ^ k * h) + pNeg.coeff k * f (-(q ^ k) * h)) +
      (pPos.coeff k * f (q ^ k * -h) + pNeg.coeff k * f (-(q ^ k) * -h)) =
      (pPos.coeff k + pNeg.coeff k) * (f (q ^ k * h) + f (-(q ^ k * h))) := fun k ↦ by
    simp only [neg_mul, mul_neg, neg_neg]; ring
  simp_rw [hsum]; ring

/-- Odd-part identity: `symmGeoDiffOp pPos pNeg q f h - symmGeoDiffOp pPos pNeg q f (-h)`
equals `geoDiffOp (symmMinusPoly pPos pNeg) q (fun x ↦ f x - f (-x)) h`. -/
theorem symmGeoDiffOp_sub_neg (pPos pNeg : ℂ[X]) (q : ℝ) (f : ℝ → ℂ) (h : ℝ) :
    symmGeoDiffOp pPos pNeg q f h - symmGeoDiffOp pPos pNeg q f (-h) =
      geoDiffOp (symmMinusPoly pPos pNeg) q (fun x ↦ f x - f (-x)) h := by
  have hdeg : (symmMinusPoly pPos pNeg).natDegree ≤ max pPos.natDegree pNeg.natDegree := by
    rw [symmMinusPoly_def]; exact Polynomial.natDegree_sub_le pPos pNeg
  rw [symmGeoDiffOp_apply, symmGeoDiffOp_apply, geoDiffOp_apply,
    ← sum_range_coeff_eq hdeg q (fun x ↦ f x - f (-x)) h, symmMinusPoly_def, Polynomial.eval_sub]
  simp_rw [Polynomial.coeff_sub, neg_zero, sub_self, mul_zero, zero_add]
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
  have hsum : ∀ k, (pPos.coeff k * f (q ^ k * h) + pNeg.coeff k * f (-(q ^ k) * h)) -
      (pPos.coeff k * f (q ^ k * -h) + pNeg.coeff k * f (-(q ^ k) * -h)) =
      (pPos.coeff k - pNeg.coeff k) * (f (q ^ k * h) - f (-(q ^ k * h))) := fun k ↦ by
    simp only [neg_mul, mul_neg, neg_neg]; ring
  simp_rw [hsum]; ring

private lemma zpow_ne_neg_zpow {q : ℝ} (hq0 : q ≠ 0) (hq1 : |q| ≠ 1) (k m : ℤ) :
    q ^ k ≠ -(q ^ m) := by
  intro heq
  have habs : |q| ^ k = |q| ^ m := by rw [← abs_zpow, ← abs_zpow, heq, abs_neg]
  have hkm : k = m := by
    rcases lt_or_gt_of_ne hq1 with hlt | hgt
    · exact (zpow_right_strictAnti₀ (abs_pos.mpr hq0) hlt).injective habs
    · exact (zpow_right_strictMono₀ hgt).injective habs
  subst hkm; exact zpow_ne_zero k hq0 (by linarith)

private lemma isLittleO_comp_neg {𝕜 : Type*} [NormedAddCommGroup 𝕜] (g : ℝ → 𝕜) {m : ℕ}
    (hg : g =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ m) :
    (fun h : ℝ ↦ g (-h)) =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ m := by
  simpa only [neg_one_mul] using
    (isLittleO_nhdsWithin_ne_pow_comp_mul_iff g m (by norm_num : (-1 : ℝ) ≠ 0)).mpr hg

private lemma symm_counterexample_of_root {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : q ≠ 0)
    (hq1 : |q| ≠ 1) (pPos pNeg : ℂ[X]) {A : ℂ} (hA : A ∈ criticalAnnulus q n)
    (hroot : (symmPlusPoly pPos pNeg).eval A = 0 ∨
      (symmMinusPoly pPos pNeg).eval A = 0) :
    ∃ f : ℝ → ℂ, (∀ h : ℝ, symmGeoDiffOp pPos pNeg q f h = 0) ∧
      (f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ (n - 1)) ∧ ¬ (f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) := by
  obtain ⟨R, hrec, hR0, hsupp, hR_prev, hR_not⟩ := exists_annulus_eigenfn hn hq0 hq1 hA
  have hdisj : ∀ h : ℝ, R h = 0 ∨ R (-h) = 0 := fun h ↦ by
    by_contra hboth; push Not at hboth
    obtain ⟨k, hk⟩ := hsupp h hboth.1; obtain ⟨m, hm⟩ := hsupp (-h) hboth.2
    exact zpow_ne_neg_zpow hq0 hq1 k m (by linarith)
  have hmk : ∀ sgn : ℂ, let f : ℝ → ℂ := fun h ↦ R h + sgn * R (-h)
      (∀ h : ℝ, f (q * h) = A * f h) ∧ f 0 = 0 ∧
        (f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ (n - 1)) ∧ ¬ (f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) := by
    intro sgn f
    refine ⟨fun h ↦ by dsimp only [f]; rw [hrec h, show -(q * h) = q * -h by ring, hrec (-h)]; ring,
      by simp [f, hR0],
      hR_prev.add ((Asymptotics.isBigO_const_mul_self sgn _ _).trans_isLittleO
        (isLittleO_comp_neg R hR_prev)), fun hf_n ↦ hR_not <|
      (Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun h ↦ by
        rw [one_mul]; rcases hdisj h with h0 | h0
        · simp only [h0, norm_zero]; positivity
        · simp [f, h0]⟩).trans_isLittleO hf_n⟩
  have hkill : ∀ (f : ℝ → ℂ),
      (∀ h, geoDiffOp (symmPlusPoly pPos pNeg) q (fun x ↦ f x + f (-x)) h = 0) →
      (∀ h, geoDiffOp (symmMinusPoly pPos pNeg) q (fun x ↦ f x - f (-x)) h = 0) →
      ∀ h, symmGeoDiffOp pPos pNeg q f h = 0 := fun f h1 h2 h ↦ by
    have he := symmGeoDiffOp_add_neg pPos pNeg q f h
    have ho := symmGeoDiffOp_sub_neg pPos pNeg q f h
    rw [h1 h] at he; rw [h2 h] at ho
    exact (mul_eq_zero.mp (by linear_combination he + ho :
      2 * symmGeoDiffOp pPos pNeg q f h = 0)).resolve_left (by norm_num)
  have h2 : ∀ (P : ℂ[X]) (f : ℝ → ℂ), P.eval A = 0 → (∀ h, f (q * h) = A * f h) → f 0 = 0 →
      ∀ h, geoDiffOp P q (fun x ↦ 2 * f x) h = 0 := fun P f hP hfr hf0 h ↦ by
    rw [geoDiffOp_eq_diffOp, diffOp_const_mul, ← geoDiffOp_eq_diffOp,
      geoDiffOp_eval_eigenfn _ q A _ hfr hf0 h, hP, zero_mul, mul_zero]
  rcases hroot with hplus | hminus
  · obtain ⟨hfr, hf0, ho1, ho2⟩ := hmk 1
    refine ⟨_, hkill _ (fun h ↦ ?_) (fun h ↦ ?_), ho1, ho2⟩
    · simp_rw [show ∀ x : ℝ, (R x + 1 * R (-x)) + (R (-x) + 1 * R (- -x)) =
          2 * (R x + 1 * R (-x)) from fun x ↦ by rw [neg_neg]; ring]
      exact h2 _ _ hplus hfr hf0 h
    · simp_rw [show ∀ x : ℝ, (R x + 1 * R (-x)) - (R (-x) + 1 * R (- -x)) = 0 from
          fun x ↦ by rw [neg_neg]; ring]; simp [geoDiffOp_apply]
  · obtain ⟨hfr, hf0, ho1, ho2⟩ := hmk (-1)
    refine ⟨_, hkill _ (fun h ↦ ?_) (fun h ↦ ?_), ho1, ho2⟩
    · simp_rw [show ∀ x : ℝ, (R x + (-1) * R (-x)) + (R (-x) + (-1) * R (- -x)) = 0 from
          fun x ↦ by rw [neg_neg]; ring]; simp [geoDiffOp_apply]
    · simp_rw [show ∀ x : ℝ, (R x + (-1) * R (-x)) - (R (-x) + (-1) * R (- -x)) =
          2 * (R x + (-1) * R (-x)) from fun x ↦ by rw [neg_neg]; ring]
      exact h2 _ _ hminus hfr hf0 h

/-- Root-location classification of `HasMZProperty` for symmetric geometric-node difference
operators `symmGeoDiffOp pPos pNeg q`: the MZ property of order `n ≥ 1` holds if and only if
neither `symmPlusPoly pPos pNeg` nor `symmMinusPoly pPos pNeg` has roots in `criticalAnnulus q n`.
-/
theorem symmGeoDiffOp_hasMZProperty_iff {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : q ≠ 0)
    (hq1 : |q| ≠ 1) (pPos pNeg : ℂ[X]) :
    HasMZProperty (symmGeoFinset pPos pNeg) (symmGeoCoeffs pPos pNeg) (symmGeoNodes q) n ↔
      (∀ z ∈ criticalAnnulus q n, (symmPlusPoly pPos pNeg).eval z ≠ 0) ∧
        (∀ z ∈ criticalAnnulus q n, (symmMinusPoly pPos pNeg).eval z ≠ 0) := by
  constructor
  · intro hmz
    have hcontra : ∀ {A : ℂ}, A ∈ criticalAnnulus q n →
        ((symmPlusPoly pPos pNeg).eval A = 0 ∨ (symmMinusPoly pPos pNeg).eval A = 0) →
        False := fun hA hroot ↦ by
      obtain ⟨f, hfD, hf_prev, hf_not⟩ := symm_counterexample_of_root hn hq0 hq1 pPos pNeg hA hroot
      exact hf_not ((hasMZProperty_iff _ _ _ _).mp hmz f hf_prev (by
        rw [show diffOp (symmGeoFinset pPos pNeg) (symmGeoCoeffs pPos pNeg) (symmGeoNodes q) f = 0
            from funext fun h ↦ by rw [← symmGeoDiffOp_eq_diffOp, hfD h]; rfl]
        exact isLittleO_zero _ _))
    exact ⟨fun A hA h0 ↦ hcontra hA (Or.inl h0), fun A hA h0 ↦ hcontra hA (Or.inr h0)⟩
  · rintro ⟨hplus, hminus⟩
    have hm_plus := (geoDiffOp_hasMZProperty_iff hn hq0 hq1 (symmPlusPoly pPos pNeg)).mpr hplus
    have hm_minus := (geoDiffOp_hasMZProperty_iff hn hq0 hq1 (symmMinusPoly pPos pNeg)).mpr hminus
    rw [hasMZProperty_iff]; intro f hf hDf
    have hD_symm : symmGeoDiffOp pPos pNeg q f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n := hDf.congr'
      (Eventually.of_forall fun h ↦ (symmGeoDiffOp_eq_diffOp pPos pNeg q f h).symm) EventuallyEq.rfl
    have hf_neg := isLittleO_comp_neg f hf
    have hD_neg := isLittleO_comp_neg (symmGeoDiffOp pPos pNeg q f) hD_symm
    have hfEven_n := (hasMZProperty_iff _ _ _ _).mp hm_plus _ (hf.add hf_neg)
      ((hD_symm.add hD_neg).congr' (Eventually.of_forall fun h ↦ by
        dsimp only; rw [← geoDiffOp_eq_diffOp, symmGeoDiffOp_add_neg]) EventuallyEq.rfl)
    have hfOdd_n := (hasMZProperty_iff _ _ _ _).mp hm_minus _ (hf.sub hf_neg)
      ((hD_symm.sub hD_neg).congr' (Eventually.of_forall fun h ↦ by
        dsimp only; rw [← geoDiffOp_eq_diffOp, symmGeoDiffOp_sub_neg]) EventuallyEq.rfl)
    exact ((Asymptotics.isBigO_const_mul_self (1 / 2 : ℂ) _ _).trans_isLittleO
      (hfEven_n.add hfOdd_n)).congr'
      (Eventually.of_forall fun h ↦ by dsimp only; ring) EventuallyEq.rfl

private lemma symmGeoDiffOpReal_eq_realDiffOp' (pPos pNeg : ℝ[X]) (q : ℝ) (f : ℝ → ℝ) (h : ℝ) :
    symmGeoDiffOpReal pPos pNeg q f h =
      realDiffOp (symmGeoFinset (pPos.map Complex.ofRealHom) (pNeg.map Complex.ofRealHom))
        (fun x ↦ match x with
          | none => -(pPos.eval 1 + pNeg.eval 1)
          | some (k, true) => pPos.coeff k
          | some (k, false) => pNeg.coeff k)
        (symmGeoNodes q) f h := by
  rw [symmGeoDiffOpReal_eq_realDiffOp]
  exact realDiffOp_congr_coeffs _ (fun x ↦ by rcases x with _ | ⟨k, (_ | _)⟩ <;> rfl) _ _ _

private lemma symmGeoDiffOpReal_diffOp_eq (pPos pNeg : ℝ[X]) (q : ℝ) (f : ℝ → ℂ) (h : ℝ) :
    diffOp (symmGeoFinset (pPos.map Complex.ofRealHom) (pNeg.map Complex.ofRealHom))
        (fun x ↦ ((match x with
          | none => -(pPos.eval 1 + pNeg.eval 1)
          | some (k, true) => pPos.coeff k
          | some (k, false) => pNeg.coeff k : ℝ) : ℂ))
        (symmGeoNodes q) f h =
      diffOp (symmGeoFinset (pPos.map Complex.ofRealHom) (pNeg.map Complex.ofRealHom))
        (symmGeoCoeffs (pPos.map Complex.ofRealHom) (pNeg.map Complex.ofRealHom))
        (symmGeoNodes q) f h := by
  have hd1 : (pPos.map Complex.ofRealHom).natDegree = pPos.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective _
  have hd2 : (pNeg.map Complex.ofRealHom).natDegree = pNeg.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective _
  refine Complex.ext ?_ ?_ <;>
  · first | rw [diffOp_ofReal_re] | rw [diffOp_ofReal_im]
    rw [← symmGeoDiffOpReal_eq_realDiffOp', ← symmGeoDiffOp_eq_diffOp]
    simp only [symmGeoDiffOp_apply, symmGeoDiffOpReal_apply, hd1, hd2, ofReal_poly_eval_one,
      ofReal_poly_coeff, ← Complex.ofReal_add, ← Complex.ofReal_neg, Complex.add_re,
      Complex.add_im, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]

/-- Real-coefficient classification of `HasRealMZProperty` for `symmGeoDiffOpReal`. -/
theorem symmGeoDiffOpReal_hasRealMZProperty_iff {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : q ≠ 0)
    (hq1 : |q| ≠ 1) (pPos pNeg : ℝ[X]) :
    HasRealMZProperty
      (symmGeoFinset (pPos.map Complex.ofRealHom) (pNeg.map Complex.ofRealHom))
      (fun x ↦ match x with
        | none => -(pPos.eval 1 + pNeg.eval 1)
        | some (k, true) => pPos.coeff k
        | some (k, false) => pNeg.coeff k)
      (symmGeoNodes q) n ↔
      (∀ z ∈ criticalAnnulus q n,
          ((symmPlusPolyReal pPos pNeg).map Complex.ofRealHom).eval z ≠ 0) ∧
        (∀ z ∈ criticalAnnulus q n,
          ((symmMinusPolyReal pPos pNeg).map Complex.ofRealHom).eval z ≠ 0) := by
  rw [symmPlusPolyReal_def, symmMinusPolyReal_def, Polynomial.map_add, Polynomial.map_sub,
    ← symmPlusPoly_def, ← symmMinusPoly_def]
  exact (hasRealMZProperty_iff_hasMZProperty _ _ _ _ _
    (symmGeoDiffOpReal_diffOp_eq pPos pNeg q)).trans
    (symmGeoDiffOp_hasMZProperty_iff hn hq0 hq1 _ _)

end SymmetricGeometric

/-! ### 4. Explicit Fourth-Order Five-Node Riemann Difference Examples -/

section ExplicitExamples

private lemma strictMono_fin5_injective (b : Fin 5 → ℝ)
    (h0 : b 0 < b 1) (h1 : b 1 < b 2) (h2 : b 2 < b 3) (h3 : b 3 < b 4) :
    Function.Injective b :=
  (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> assumption).injective

private lemma riemannWeights_fin5 (b : Fin 5 → ℝ) (k : Fin 5) :
    riemannWeights b k = (∏ j : Fin 5, if j = k then 1 else b k - b j)⁻¹ := by
  rw [riemannWeights_apply]; congr 1
  rw [← Finset.prod_erase_mul Finset.univ (fun j ↦ if j = k then 1 else b k - b j)
    (Finset.mem_univ k)]
  simp only [↓reduceIte, mul_one]
  exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]

private lemma linear_root_not_mem_annulus24 {c : ℂ} (hc : ‖c‖ ≤ 8) {z : ℂ}
    (hz : z ∈ criticalAnnulus 2 4) (hzc : z - c = 0) : False := by
  rw [mem_criticalAnnulus_of_one_lt_abs (by norm_num : (1 : ℝ) < |(2 : ℝ)|)] at hz
  have h8 : |(2 : ℝ)| ^ (4 - 1) = 8 := by norm_num
  linarith [hz.1, (sub_eq_zero.mp hzc) ▸ hc]

private lemma quad_roots_not_mem_annulus24 {c₁ c₂ : ℂ} (hc₁ : ‖c₁‖ ≤ 8) (hc₂ : ‖c₂‖ ≤ 8)
    {z : ℂ} (hz : z ∈ criticalAnnulus 2 4) (hprod : (z - c₁) * (z - c₂) = 0) : False := by
  rcases mul_eq_zero.mp hprod with h1 | h2
  · exact linear_root_not_mem_annulus24 hc₁ hz h1
  · exact linear_root_not_mem_annulus24 hc₂ hz h2

private lemma hasRealMZ_of_scaled_realDiffOp {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (b_op : ι → ℝ) (b : Fin 5 → ℝ) (c : ℝ) (hmz : HasRealMZProperty s a b_op 4)
    (hscale : ∀ f h, c * realDiffOp Finset.univ (riemannWeights b) b f h =
      realDiffOp s a b_op f h) :
    HasRealMZProperty Finset.univ (riemannWeights b) b 4 := by
  rw [hasRealMZProperty_iff] at hmz ⊢; intro f hf hDf; refine hmz f hf ?_
  rw [show realDiffOp s a b_op f = fun h ↦ c * realDiffOp Finset.univ (riemannWeights b) b f h
      from funext fun h ↦ (hscale f h).symm]
  exact (Asymptotics.isBigO_const_mul_self c _ _).trans_isLittleO hDf

/-- Verification of the fourth-order five-node geometric Riemann difference on
`{0, 1, 2, 8, 32}` (`q = 2`): weight computation, difference order `4`, avoidance of the
critical annulus `8 < ‖z‖ ≤ 16`, and the real and complex MZ properties. -/
theorem example_4_4 :
    let b : Fin 5 → ℝ := ![0, 1, 2, 8, 32]
    let p : ℝ[X] := Polynomial.X ^ 5 - Polynomial.C (620 / 7) * Polynomial.X ^ 3 +
      Polynomial.C 1984 * Polynomial.X - Polynomial.C (23040 / 7)
    Function.Injective b ∧
      IsRealDifferenceOfOrder Finset.univ (riemannWeights b) b 4 ∧
      (∀ f h, 714240 * riemannDiff b f 0 h = geoDiffOpReal p 2 f h) ∧
      (∀ z ∈ criticalAnnulus 2 4, (p.map Complex.ofRealHom).eval z ≠ 0) ∧
      HasRealMZProperty Finset.univ (riemannWeights b) b 4 ∧
      HasMZProperty (geoFinset (p.map Complex.ofRealHom))
        (geoCoeffs (p.map Complex.ofRealHom)) (geoNodes 2) 4 := by
  intro b p
  have hb := strictMono_fin5_injective b (by simp [b]) (by simp [b])
    (by simp [b]; norm_num) (by simp [b]; norm_num)
  have hw : ∀ k : Fin 5, riemannWeights b k = ![1 / 512, -1 / 217, 1 / 360, -1 / 8064,
      1 / 714240] k := fun k ↦ by
    fin_cases k <;> rw [riemannWeights_fin5, Fin.prod_univ_five] <;> simp [b] <;> norm_num
  have hdeg : p.natDegree = 5 := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_mul_le).trans (by simp))))
        ((Polynomial.natDegree_mul_le).trans (by simp)))) (by simp))) (by simp [p])
  have hdiff_eq : ∀ f h, 714240 * riemannDiff b f 0 h = geoDiffOpReal p 2 f h := fun f h ↦ by
    rw [riemannDiff_apply, Fin.sum_univ_five, hw 0, hw 1, hw 2, hw 3, hw 4, geoDiffOpReal_apply,
      hdeg]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, p,
      Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, b,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four]; norm_num; ring
  have hroots : ∀ z ∈ criticalAnnulus 2 4, (p.map Complex.ofRealHom).eval z ≠ 0 := by
    intro z hz hroot
    have hfac : (z - 2) * (z - 4) * (z - 8) * (z ^ 2 + 14 * z + 360 / 7) = 0 := by
      rwa [← show (p.map Complex.ofRealHom).eval z =
        (z - 2) * (z - 4) * (z - 8) * (z ^ 2 + 14 * z + 360 / 7) by simp [p]; ring]
    rcases mul_eq_zero.mp hfac with h123 | hquad
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · exact quad_roots_not_mem_annulus24 (by norm_num) (by norm_num) hz h12
      · exact linear_root_not_mem_annulus24 (by norm_num) hz h3
    · rw [mem_criticalAnnulus_of_one_lt_abs (by norm_num : (1 : ℝ) < |(2 : ℝ)|)] at hz
      have h8 : |(2 : ℝ)| ^ (4 - 1) = 8 := by norm_num
      have hre : z.re ^ 2 - z.im ^ 2 + 14 * z.re + 360 / 7 = 0 := by
        simpa [pow_two, Complex.mul_re, Complex.add_re] using congrArg Complex.re hquad
      have him : 2 * z.im * (z.re + 7) = 0 := by
        have := congrArg Complex.im hquad
        simp [pow_two, Complex.mul_im, Complex.add_im] at this; linarith
      have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, pow_two, pow_two]
      rcases mul_eq_zero.mp him with him2 | hre7
      · have him0 : z.im = 0 := by linarith
        nlinarith [sq_nonneg (z.re + 7)]
      · have hre_val : z.re = -7 := by linarith
        nlinarith [hz.1]
  have hrealMZ : HasRealMZProperty Finset.univ (riemannWeights b) b 4 :=
    hasRealMZ_of_scaled_realDiffOp _ _ _ b 714240
      ((geoDiffOpReal_hasRealMZProperty_iff (by norm_num) (by norm_num) (by norm_num) p).mpr
        hroots) fun f h ↦ by
        rw [← riemannDiff_zero_eq_realDiffOp, hdiff_eq f h, geoDiffOpReal_eq_realDiffOp']
        exact realDiffOp_congr_coeffs _ (fun x ↦ by cases x <;> rfl) _ _ _
  exact ⟨hb, riemann_isRealDifferenceOfOrder hb, hdiff_eq, hroots, hrealMZ,
    (geoDiffOp_hasMZProperty_iff (by norm_num) (by norm_num) (by norm_num)
      (p.map Complex.ofRealHom)).mpr hroots⟩

/-- Verification of the fourth-order five-node symmetric geometric Riemann difference on
`{-1, 0, 1, 2, 4}` (`q = 2`): weight computation, difference order `4`, root avoidance of
`symmPlusPolyReal` and `symmMinusPolyReal` outside `8 < ‖z‖ ≤ 16`, and the real and complex
MZ properties. -/
theorem example_4_5 :
    let b : Fin 5 → ℝ := ![-1, 0, 1, 2, 4]
    let pPos : ℝ[X] := Polynomial.C 20 - Polynomial.C 10 * Polynomial.X + Polynomial.X ^ 2
    let pNeg : ℝ[X] := Polynomial.C 4
    Function.Injective b ∧
      IsRealDifferenceOfOrder Finset.univ (riemannWeights b) b 4 ∧
      (∀ f h, 120 * riemannDiff b f 0 h = symmGeoDiffOpReal pPos pNeg 2 f h) ∧
      (∀ z ∈ criticalAnnulus 2 4,
        ((symmPlusPolyReal pPos pNeg).map Complex.ofRealHom).eval z ≠ 0) ∧
      (∀ z ∈ criticalAnnulus 2 4,
        ((symmMinusPolyReal pPos pNeg).map Complex.ofRealHom).eval z ≠ 0) ∧
      HasRealMZProperty Finset.univ (riemannWeights b) b 4 ∧
      HasMZProperty
        (symmGeoFinset (pPos.map Complex.ofRealHom) (pNeg.map Complex.ofRealHom))
        (symmGeoCoeffs (pPos.map Complex.ofRealHom) (pNeg.map Complex.ofRealHom))
        (symmGeoNodes 2) 4 := by
  intro b pPos pNeg
  have hb := strictMono_fin5_injective b (by simp [b]) (by simp [b])
    (by simp [b]) (by simp [b]; norm_num)
  have hw : ∀ k : Fin 5, riemannWeights b k = ![1 / 30, -1 / 8, 1 / 6, -1 / 12, 1 / 120] k :=
    fun k ↦ by
      fin_cases k <;> rw [riemannWeights_fin5, Fin.prod_univ_five] <;> simp [b] <;> norm_num
  have hdeg_pos : pPos.natDegree = 2 := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_sub_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))) (by simp)))
    (by simp [pPos])
  have hdiff_eq : ∀ f h, 120 * riemannDiff b f 0 h = symmGeoDiffOpReal pPos pNeg 2 f h :=
    fun f h ↦ by
      rw [riemannDiff_apply, Fin.sum_univ_five, hw 0, hw 1, hw 2, hw 3, hw 4,
        symmGeoDiffOpReal_apply, hdeg_pos, Polynomial.natDegree_C 4, show max 2 0 = 2 by decide,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pPos, pNeg, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.coeff_sub,
        Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_C, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four]; norm_num; ring_nf
  have hplus_roots : ∀ z ∈ criticalAnnulus 2 4,
      ((symmPlusPolyReal pPos pNeg).map Complex.ofRealHom).eval z ≠ 0 := fun z hz hroot ↦ by
    have hev : ((symmPlusPolyReal pPos pNeg).map Complex.ofRealHom).eval z = (z - 4) * (z - 6) := by
      rw [symmPlusPolyReal_def]; simp [pPos, pNeg]; ring
    exact quad_roots_not_mem_annulus24 (by norm_num) (by norm_num) hz (hev ▸ hroot)
  have hminus_roots : ∀ z ∈ criticalAnnulus 2 4,
      ((symmMinusPolyReal pPos pNeg).map Complex.ofRealHom).eval z ≠ 0 := fun z hz hroot ↦ by
    have hev : ((symmMinusPolyReal pPos pNeg).map Complex.ofRealHom).eval z =
        (z - 2) * (z - 8) := by rw [symmMinusPolyReal_def]; simp [pPos, pNeg]; ring
    exact quad_roots_not_mem_annulus24 (by norm_num) (by norm_num) hz (hev ▸ hroot)
  have hrealMZ : HasRealMZProperty Finset.univ (riemannWeights b) b 4 :=
    hasRealMZ_of_scaled_realDiffOp _ _ _ b 120
      ((symmGeoDiffOpReal_hasRealMZProperty_iff (by norm_num) (by norm_num) (by norm_num)
        pPos pNeg).mpr ⟨hplus_roots, hminus_roots⟩) fun f h ↦ by
        rw [← riemannDiff_zero_eq_realDiffOp, hdiff_eq f h, symmGeoDiffOpReal_eq_realDiffOp']
        exact realDiffOp_congr_coeffs _ (fun x ↦ by rcases x with _ | ⟨k, (_ | _)⟩ <;> rfl) _ _ _
  have hcpxMZ : HasMZProperty
      (symmGeoFinset (pPos.map Complex.ofRealHom) (pNeg.map Complex.ofRealHom))
      (symmGeoCoeffs (pPos.map Complex.ofRealHom) (pNeg.map Complex.ofRealHom))
      (symmGeoNodes 2) 4 :=
    (symmGeoDiffOp_hasMZProperty_iff (by norm_num) (by norm_num) (by norm_num)
      (pPos.map Complex.ofRealHom) (pNeg.map Complex.ofRealHom)).mpr
      ⟨by rwa [symmPlusPoly_def, ← Polynomial.map_add, ← symmPlusPolyReal_def],
       by rwa [symmMinusPoly_def, ← Polynomial.map_sub, ← symmMinusPolyReal_def]⟩
  exact ⟨hb, riemann_isRealDifferenceOfOrder hb, hdiff_eq, hplus_roots, hminus_roots,
    hrealMZ, hcpxMZ⟩

end ExplicitExamples

end Papers.arxiv_2507_11463
