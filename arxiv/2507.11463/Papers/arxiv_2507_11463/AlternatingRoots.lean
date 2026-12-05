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

public import Papers.arxiv_2507_11463.Defs
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Logic.Equiv.Defs

import Papers.arxiv_2507_11463.Recurrence
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Topology.Order.IntermediateValue

/-!
# Alternating Roots and Moment Symmetry for Geometric Riemann Differences

Formalizes Section 5.1 through Lemma 5.5 of `arXiv:2507.11463`
(`Th8.tex`, lines 665–805): order characterization of geometric
differences, a four-node counterexample failing the MZ property, symmetric symbol roots (with
formal refutation of `j = 0`), Newton-identities polynomial uniqueness, alternating interpolation
zeros, and existence/uniqueness of solutions to the moment symmetry system.

## Main declarations

* `geoDiffOp_isDifferenceOfOrder_iff`, `geoDiffOp_isDifferenceOfOrder_factor_iff`: Lemma 5.1.
* `example_5_2`: Example 5.2 four-node counterexample failing complex and real MZ properties.
* `symmGeoDiffOp_even_roots`, `symmGeoDiffOp_odd_roots`, `symmGeoDiffOp_zero_node_root_iff`,
  `lemma_5_3_counterexample`, `lemma_5_3_literal_false`: Lemma 5.3 (`\label{l5.4}`, with
  zero-node guard and disproof).
* `powerSum_eq_of_coeff_eq_of_splits`, `monic_eq_of_powerSum_eq_of_splits`,
  `monic_eq_of_powerSum_eq`: Newton-identities uniqueness for monic polynomials.
* `alternatingPoly`, `alternatingPoly_natDegree`, `alternatingPoly_zeros`: Lemma 5.4.
* `MomentSymmetrySystem`, `momentSymmetry_exists_strictMono`,
  `momentSymmetry_complex_unique_multiset`, `momentSymmetry_unique_perm`: Lemma 5.5.

## Source correspondence

Corresponds to `Th8.tex:665-805` (`arXiv:2507.11463`): Lemma 5.1 (`\label{l13}`, `673-679`),
Example 5.2 (`699-709`), Lemma 5.3 (`\label{l5.4}`, `726-732`), Lemma 5.4 (`\label{l1}`,
`745-762`), and Lemma 5.5 (`\label{l2}`, `780-804`).

## Formalization Notes

* In Lemma 5.3 (`\label{l5.4}`, `Th8.tex:726-732`), the first bullet claims `q ^ (2j)` is a
  root of `r⁺` for all `2j < n` without excluding `j = 0`. When `a = -(pPos(1) + pNeg(1)) ≠ 0`,
  `D(1) = a + r⁺(1) = 0` holds with `r⁺(1) ≠ 0`. We guard `0 < 2j < n`, characterize `j = 0`,
  and refute the literal claim in `lemma_5_3_literal_false`.
-/

public section

namespace Papers.arxiv_2507_11463

open Asymptotics Filter Topology
open scoped Polynomial

/-! ### 1. Order Characterization of Geometric Differences (Lemma 5.1) -/

section GeometricOrder

private lemma geo_moment_zero (p : ℂ[X]) (q : ℝ) :
    ∑ k ∈ geoFinset p, geoCoeffs p k * (geoNodes q k : ℂ) ^ 0 = 0 := by
  have h := (geoDiffOp_eq_diffOp p q (fun x : ℝ ↦ (x : ℂ) ^ 0) 1).symm
  rw [diffOp_apply, geoDiffOp_apply] at h; simp only [pow_zero, mul_one] at h ⊢
  rw [h, show ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k = p.eval 1 by
    simp [Polynomial.eval_eq_sum_range], neg_add_cancel]

private lemma geo_moment_pos (p : ℂ[X]) (q : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    ∑ k ∈ geoFinset p, geoCoeffs p k * (geoNodes q k : ℂ) ^ j = p.eval ((q ^ j : ℝ) : ℂ) := by
  have h := (geoDiffOp_eq_diffOp p q (fun x : ℝ ↦ (x : ℂ) ^ j) 1).symm
  rw [diffOp_apply, geoDiffOp_apply] at h
  simp only [mul_one, Complex.ofReal_zero, zero_pow (by omega : j ≠ 0), mul_zero,
    zero_add] at h ⊢
  rw [h]; simp_rw [fun k : ℕ ↦ show ((q ^ k : ℝ) : ℂ) ^ j = ((q ^ j : ℝ) : ℂ) ^ k by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← pow_mul, mul_comm k j, pow_mul]]
  exact (Polynomial.eval_eq_sum_range ((q ^ j : ℝ) : ℂ)).symm

private lemma geoPow_injective {q : ℝ} (hq0 : q ≠ 0) (hq1 : |q| ≠ 1) :
    Function.Injective (fun j : ℕ ↦ ((q ^ j : ℝ) : ℂ)) := fun i j hij ↦ by
  have habs : |q| ^ i = |q| ^ j := by rw [← abs_pow, ← abs_pow, Complex.ofReal_injective hij]
  rcases lt_or_gt_of_ne hq1 with hlt | hgt
  · exact (pow_right_strictAnti₀ (abs_pos.mpr hq0) hlt).injective habs
  · exact (pow_right_strictMono₀ hgt).injective habs

private lemma prod_X_sub_C_dvd_of_eval_eq_zero {f : ℕ → ℂ} (hf : Function.Injective f)
    {p : ℂ[X]} (s : Finset ℕ) (hs : ∀ j ∈ s, p.eval (f j) = 0) :
    (∏ j ∈ s, (Polynomial.X - Polynomial.C (f j))) ∣ p := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨u, rfl⟩ := ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
    have hp := hs a (Finset.mem_insert_self a s)
    rw [Polynomial.eval_mul, Polynomial.eval_prod] at hp
    have ha0 : u.eval (f a) = 0 :=
      (mul_eq_zero.mp hp).resolve_left <| Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
        exact hf.ne fun hfa ↦ ha (hfa ▸ hj)
    obtain ⟨t, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr ha0
    exact ⟨t, by rw [Finset.prod_insert ha]; ring⟩

/-- A geometric difference operator of order `n ≥ 1` annihilates `x ^ j` for `j < n` and acts
non-trivially on `x ^ n` if and only if its characteristic polynomial vanishes at `q ^ 1, ...,
q ^ (n - 1)` and does not vanish at `q ^ n`. -/
theorem geoDiffOp_isDifferenceOfOrder_iff {n : ℕ} (hn : 1 ≤ n) (p : ℂ[X]) {q : ℝ} :
    IsDifferenceOfOrder (geoFinset p) (geoCoeffs p) (geoNodes q) n ↔
      (∀ j ∈ Finset.Ico 1 n, p.eval ((q ^ j : ℝ) : ℂ) = 0) ∧
        p.eval ((q ^ n : ℝ) : ℂ) ≠ 0 := by
  rw [isDifferenceOfOrder_iff_sum, geo_moment_pos p q hn]
  refine ⟨fun ⟨h0, hn0⟩ ↦ ⟨fun j hj ↦ ?_, hn0⟩, fun ⟨hroots, hn0⟩ ↦ ⟨fun j hj ↦ ?_, hn0⟩⟩
  · rw [← geo_moment_pos p q (Finset.mem_Ico.mp hj).1]; exact h0 j (Finset.mem_Ico.mp hj).2
  · rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact geo_moment_zero p q
    · rw [geo_moment_pos p q hjpos]; exact hroots j (Finset.mem_Ico.mpr ⟨hjpos, hj⟩)

/-- Factorization criterion for geometric difference operators of order `n ≥ 1` with
`q ≠ 0` and `|q| ≠ 1`. -/
theorem geoDiffOp_isDifferenceOfOrder_factor_iff {n : ℕ} (hn : 1 ≤ n) (p : ℂ[X]) {q : ℝ}
    (hq0 : q ≠ 0) (hq1 : |q| ≠ 1) :
    IsDifferenceOfOrder (geoFinset p) (geoCoeffs p) (geoNodes q) n ↔
      ∃ t : ℂ[X],
        p = (∏ j ∈ Finset.Ico 1 n, (Polynomial.X - Polynomial.C ((q ^ j : ℝ) : ℂ))) * t ∧
          t.eval ((q ^ n : ℝ) : ℂ) ≠ 0 := by
  rw [geoDiffOp_isDifferenceOfOrder_iff hn p]
  have hinj := geoPow_injective hq0 hq1
  constructor
  · rintro ⟨hroots, hne⟩
    obtain ⟨t, rfl⟩ := prod_X_sub_C_dvd_of_eval_eq_zero hinj (Finset.Ico 1 n) hroots
    rw [Polynomial.eval_mul] at hne; exact ⟨t, rfl, (mul_ne_zero_iff.mp hne).2⟩
  · rintro ⟨t, rfl, hne⟩; refine ⟨fun j hj ↦ ?_, ?_⟩
    · have h0 : (Polynomial.X - Polynomial.C ((q ^ j : ℝ) : ℂ)).eval ((q ^ j : ℝ) : ℂ) = 0 :=
        by simp
      rw [Polynomial.eval_mul, Polynomial.eval_prod, Finset.prod_eq_zero hj h0, zero_mul]
    · rw [Polynomial.eval_mul, Polynomial.eval_prod]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_) hne
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      exact hinj.ne (Finset.mem_Ico.mp hj).2.ne'

end GeometricOrder

/-! ### 2. Explicit Counterexample to the Geometric MZ Property (Example 5.2) -/

section Example52

/-- Four-node geometric Riemann difference `3360 * R_h f(0) = f(16h) - 120 f(2h) + 224 f(h)
- 105 f(0)` of order `3` whose characteristic polynomial `x ^ 4 - 120 x + 224` has complex roots
`-3 ± i * √19` inside `criticalAnnulus 2 3`, failing both complex and real MZ properties. -/
theorem example_5_2 :
    let b : Fin 4 → ℝ := ![0, 1, 2, 16]
    let p : ℝ[X] := Polynomial.X ^ 4 - Polynomial.C 120 * Polynomial.X + Polynomial.C 224
    let z : ℂ := -3 + Real.sqrt 19 * Complex.I
    Function.Injective b ∧
    (∀ (f : ℝ → ℝ) (h : ℝ), 3360 * riemannDiff b f 0 h = geoDiffOpReal p 2 f h) ∧
    p = (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 4) *
      (Polynomial.X ^ 2 + Polynomial.C 6 * Polynomial.X + Polynomial.C 28) ∧
    (p.map Complex.ofRealHom).eval z = 0 ∧
    z ∈ criticalAnnulus 2 3 ∧
    ¬ HasMZProperty Finset.univ (fun k ↦ (riemannWeights b k : ℂ)) b 3 ∧
    ¬ HasRealMZProperty Finset.univ (riemannWeights b) b 3 := by
  intro b p z
  have hb_inj : Function.Injective b := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only [b] at hij <;> first | rfl | norm_num at hij
  have hw : riemannWeights b 0 = -1 / 32 ∧ riemannWeights b 1 = 1 / 15 ∧
      riemannWeights b 2 = -1 / 28 ∧ riemannWeights b 3 = 1 / 3360 := by
    simp only [riemannWeights_apply]
    rw [show (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} by decide,
      show (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} by decide,
      show (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} by decide,
      show (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} by decide]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      simp [b]; norm_num
  have hdeg : p.natDegree = 4 := by dsimp only [p]; compute_degree!
  have hp1 : p.eval 1 = 105 := by
    dsimp only [p]; simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]; norm_num
  have hdiff_eq : ∀ (f : ℝ → ℝ) (h : ℝ), 3360 * riemannDiff b f 0 h = geoDiffOpReal p 2 f h :=
    fun f h ↦ by
      rw [riemannDiff_apply, geoDiffOpReal_apply, hdeg, hp1, Fin.sum_univ_four]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
      simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hc : p.coeff 0 = 224 ∧ p.coeff 1 = -120 ∧ p.coeff 2 = 0 ∧ p.coeff 3 = 0 ∧
          p.coeff 4 = 1 := ⟨by simp [p], by simp [p], by simp [p], by simp [p], by simp [p]⟩
      rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2]; norm_num; ring
  have hfac : p = (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 4) *
      (Polynomial.X ^ 2 + Polynomial.C 6 * Polynomial.X + Polynomial.C 28) := by
    dsimp only [p]; simp only [map_ofNat]; ring
  have hz_quad : z ^ 2 + 6 * z + 28 = 0 := by
    have hsq : (Real.sqrt 19 : ℂ) ^ 2 = 19 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    calc z ^ 2 + 6 * z + 28 = 19 + (Real.sqrt 19 : ℂ) ^ 2 * Complex.I ^ 2 := by
          dsimp only [z]; ring
      _ = 0 := by rw [Complex.I_sq, hsq]; norm_num
  have hpz : ∀ w : ℂ, (p.map Complex.ofRealHom).eval w = w ^ 4 - 120 * w + 224 := fun w ↦ by
    simp only [Polynomial.eval_map, p, Polynomial.eval₂_add, Polynomial.eval₂_sub,
      Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]; norm_num
  have hz_root : (p.map Complex.ofRealHom).eval z = 0 := by
    rw [hpz, show z ^ 4 - 120 * z + 224 = (z - 2) * (z - 4) * (z ^ 2 + 6 * z + 28) by ring,
      hz_quad, mul_zero]
  have hz_norm_sq : ‖z‖ ^ 2 = 28 := by
    rw [← Complex.normSq_eq_norm_sq, show z = ((-3 : ℝ) : ℂ) + (Real.sqrt 19 : ℂ) * Complex.I by
      dsimp only [z]; norm_num, Complex.normSq_add_mul_I, Real.sq_sqrt (by norm_num)]; norm_num
  have hz_mem : z ∈ criticalAnnulus 2 3 := by
    rw [mem_criticalAnnulus_of_one_lt_abs (by norm_num : (1 : ℝ) < |(2 : ℝ)|),
      show |(2 : ℝ)| ^ (3 - 1) = 4 by norm_num, show |(2 : ℝ)| ^ 3 = 8 by norm_num]
    have hnn := norm_nonneg z; exact ⟨by nlinarith, by nlinarith⟩
  have hnot_real : ¬ HasRealMZProperty Finset.univ (riemannWeights b) b 3 := by
    intro hmz
    obtain ⟨R, hR_rec, hR0, _, hR_o2, hR_no3⟩ := exists_annulus_eigenfn (by norm_num : 1 ≤ 3)
      (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : |(2 : ℝ)| ≠ 1) hz_mem
    have hR_pow : ∀ (k : ℕ) (h : ℝ), R (2 ^ k * h) = z ^ k * R h := fun k h ↦ by
      induction k with | zero => simp | succ k ih => rw [pow_succ', mul_assoc, hR_rec, ih]; ring
    have hR_ann : ∀ h : ℝ, diffOp Finset.univ (fun k ↦ (riemannWeights b k : ℂ)) b R h = 0 :=
      fun h ↦ (mul_eq_zero.mp <| show (3360 : ℂ) * _ = 0 by
        rw [diffOp_apply, Fin.sum_univ_four]
        simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
        simp only [zero_mul, hR0, mul_zero, zero_add, one_mul]
        rw [show (16 : ℝ) * h = (2 : ℝ) ^ 4 * h by norm_num, hR_pow 4 h,
          show (2 : ℝ) * h = (2 : ℝ) ^ 1 * h by norm_num, hR_pow 1 h, pow_one]
        have hsc : (3360 : ℂ) * (((1 / 15 : ℝ) : ℂ) * R h + ((-1 / 28 : ℝ) : ℂ) * (z * R h) +
            ((1 / 3360 : ℝ) : ℂ) * (z ^ 4 * R h)) = (z ^ 4 - 120 * z + 224) * R h := by
          push_cast; ring
        rw [hsc, show z ^ 4 - 120 * z + 224 = 0 by rw [← hpz z, hz_root], zero_mul]).resolve_left
          (by norm_num)
    have hparts := (isLittleO_nhdsWithin_ne_complex_iff R 2).mp hR_o2
    have hre : ∀ h : ℝ, realDiffOp Finset.univ (riemannWeights b) b (fun t ↦ (R t).re) h = 0 :=
      fun h ↦ by
        simpa only [diffOp_apply, realDiffOp_apply, Complex.re_sum, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] using
            congrArg Complex.re (hR_ann h)
    have him : ∀ h : ℝ, realDiffOp Finset.univ (riemannWeights b) b (fun t ↦ (R t).im) h = 0 :=
      fun h ↦ by
        simpa only [diffOp_apply, realDiffOp_apply, Complex.im_sum, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] using
            congrArg Complex.im (hR_ann h)
    exact hR_no3 ((isLittleO_nhdsWithin_ne_complex_iff R 3).mpr
      ⟨(hasRealMZProperty_iff _ _ _ _).mp hmz _ hparts.1
          ((isLittleO_zero _ (𝓝[≠] 0)).congr_left fun h ↦ (hre h).symm),
        (hasRealMZProperty_iff _ _ _ _).mp hmz _ hparts.2
          ((isLittleO_zero _ (𝓝[≠] 0)).congr_left fun h ↦ (him h).symm)⟩)
  exact ⟨hb_inj, hdiff_eq, hfac, hz_root, hz_mem,
    fun hmz ↦ hnot_real hmz.hasRealMZProperty, hnot_real⟩

end Example52

/-! ### 3. Roots of Symmetric Symbol Polynomials and Zero-Node Guard -/

section SymmetricRoots

private lemma symmGeo_moment_zero (pPos pNeg : ℂ[X]) (q : ℝ) :
    ∑ k ∈ symmGeoFinset pPos pNeg, symmGeoCoeffs pPos pNeg k * (symmGeoNodes q k : ℂ) ^ 0 =
      -(pPos.eval 1 + pNeg.eval 1) + (symmPlusPoly pPos pNeg).eval 1 := by
  have h := (symmGeoDiffOp_eq_diffOp pPos pNeg q (fun x : ℝ ↦ (x : ℂ) ^ 0) 1).symm
  rw [diffOp_apply, symmGeoDiffOp_apply] at h; simp only [pow_zero, mul_one] at h ⊢
  rw [h, Finset.sum_add_distrib,
    show ∑ k ∈ Finset.range (max pPos.natDegree pNeg.natDegree + 1), pPos.coeff k = pPos.eval 1 by
      simpa [Polynomial.eval_eq_sum_range'] using
        (Polynomial.eval_eq_sum_range' (p := pPos) (Nat.lt_succ_of_le (le_max_left _ _)) 1).symm,
    show ∑ k ∈ Finset.range (max pPos.natDegree pNeg.natDegree + 1), pNeg.coeff k = pNeg.eval 1 by
      simpa [Polynomial.eval_eq_sum_range'] using
        (Polynomial.eval_eq_sum_range' (p := pNeg) (Nat.lt_succ_of_le (le_max_right _ _)) 1).symm,
    symmPlusPoly_apply]

private lemma symmGeo_moment_pos (pPos pNeg : ℂ[X]) (q : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ symmGeoFinset pPos pNeg, symmGeoCoeffs pPos pNeg k * (symmGeoNodes q k : ℂ) ^ m =
      pPos.eval ((q ^ m : ℝ) : ℂ) + (-1 : ℂ) ^ m * pNeg.eval ((q ^ m : ℝ) : ℂ) := by
  have h := (symmGeoDiffOp_eq_diffOp pPos pNeg q (fun x : ℝ ↦ (x : ℂ) ^ m) 1).symm
  rw [diffOp_apply, symmGeoDiffOp_apply] at h
  simp only [mul_one, Complex.ofReal_zero, zero_pow (by omega : m ≠ 0), mul_zero, zero_add] at h ⊢
  rw [h, Finset.sum_add_distrib]
  have hpos : ∀ k : ℕ, ((q ^ k : ℝ) : ℂ) ^ m = ((q ^ m : ℝ) : ℂ) ^ k := fun k ↦ by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← pow_mul, mul_comm k m, pow_mul]
  have hneg : ∀ k : ℕ, pNeg.coeff k * ((-(q ^ k) : ℝ) : ℂ) ^ m =
      (-1 : ℂ) ^ m * (pNeg.coeff k * ((q ^ m : ℝ) : ℂ) ^ k) := fun k ↦ by
    rw [Complex.ofReal_neg, neg_eq_neg_one_mul, mul_pow, hpos k]; ring
  rw [show ∑ k ∈ Finset.range (max pPos.natDegree pNeg.natDegree + 1),
      pPos.coeff k * ((q ^ k : ℝ) : ℂ) ^ m = pPos.eval ((q ^ m : ℝ) : ℂ) by
    simp_rw [hpos]; exact (Polynomial.eval_eq_sum_range' (p := pPos)
      (Nat.lt_succ_of_le (le_max_left _ _)) ((q ^ m : ℝ) : ℂ)).symm]
  rw [show ∑ k ∈ Finset.range (max pPos.natDegree pNeg.natDegree + 1),
      pNeg.coeff k * ((-(q ^ k) : ℝ) : ℂ) ^ m = (-1 : ℂ) ^ m * pNeg.eval ((q ^ m : ℝ) : ℂ) by
    simp_rw [hneg, ← Finset.mul_sum]; exact congrArg ((-1 : ℂ) ^ m * ·)
      (Polynomial.eval_eq_sum_range' (p := pNeg)
        (Nat.lt_succ_of_le (le_max_right _ _)) ((q ^ m : ℝ) : ℂ)).symm]

/-- Guarded even-power root property for symmetric geometric operators: if `symmGeoDiffOp` is of
order `n`, then `q ^ (2 * j)` is a root of `r⁺ = symmPlusPoly pPos pNeg` whenever
`0 < 2 * j < n`. -/
theorem symmGeoDiffOp_even_roots {n : ℕ} {pPos pNeg : ℂ[X]} {q : ℝ}
    (hord : IsDifferenceOfOrder (symmGeoFinset pPos pNeg) (symmGeoCoeffs pPos pNeg)
      (symmGeoNodes q) n) (j : ℕ) (hj_pos : 0 < 2 * j) (hj_lt : 2 * j < n) :
    (symmPlusPoly pPos pNeg).eval ((q ^ (2 * j) : ℝ) : ℂ) = 0 := by
  have hsum := ((isDifferenceOfOrder_iff_sum _ _ _ _).mp hord).1 (2 * j) hj_lt
  rw [symmGeo_moment_pos pPos pNeg q hj_pos, (even_two_mul j).neg_one_pow, one_mul] at hsum
  rwa [symmPlusPoly_apply]

/-- Odd-power root property for symmetric geometric operators: if `symmGeoDiffOp` is of order `n`,
then `q ^ (2 * j + 1)` is a root of `r⁻ = symmMinusPoly pPos pNeg` whenever `2 * j + 1 < n`. -/
theorem symmGeoDiffOp_odd_roots {n : ℕ} {pPos pNeg : ℂ[X]} {q : ℝ}
    (hord : IsDifferenceOfOrder (symmGeoFinset pPos pNeg) (symmGeoCoeffs pPos pNeg)
      (symmGeoNodes q) n) (j : ℕ) (hj_lt : 2 * j + 1 < n) :
    (symmMinusPoly pPos pNeg).eval ((q ^ (2 * j + 1) : ℝ) : ℂ) = 0 := by
  have hsum := ((isDifferenceOfOrder_iff_sum _ _ _ _).mp hord).1 (2 * j + 1) hj_lt
  rw [symmGeo_moment_pos pPos pNeg q (by omega),
    (show Odd (2 * j + 1) from ⟨j, rfl⟩).neg_one_pow] at hsum
  rw [symmMinusPoly_apply]; linear_combination hsum

/-- The `j = 0` root condition `(symmPlusPoly pPos pNeg).eval 1 = 0` holds if and only if the
zero-node coefficient `-(pPos.eval 1 + pNeg.eval 1)` vanishes. -/
theorem symmGeoDiffOp_zero_node_root_iff (pPos pNeg : ℂ[X]) :
    (symmPlusPoly pPos pNeg).eval 1 = 0 ↔ -(pPos.eval 1 + pNeg.eval 1) = 0 := by
  rw [symmPlusPoly_apply, neg_eq_zero]

/-- Explicit counterexample on `{-1, 0, 1, 2, 4}` (`q = 2`, `n = 4`) satisfying all standing
and monicity hypotheses for a symmetric geometric difference of order `4`, yet having
`r⁺(1) = 15 ≠ 0`. -/
theorem lemma_5_3_counterexample :
    let pPos : ℂ[X] := Polynomial.C 20 - Polynomial.C 10 * Polynomial.X + Polynomial.X ^ 2
    let pNeg : ℂ[X] := Polynomial.C 4
    let q : ℝ := 2; let n : ℕ := 4
    1 ≤ n ∧ q ≠ 0 ∧ |q| ≠ 1 ∧ max pPos.natDegree pNeg.natDegree < n ∧
      (symmPlusPoly pPos pNeg).Monic ∧ (symmMinusPoly pPos pNeg).Monic ∧
      IsDifferenceOfOrder (symmGeoFinset pPos pNeg) (symmGeoCoeffs pPos pNeg)
        (symmGeoNodes q) n ∧
      (symmPlusPoly pPos pNeg).eval ((q ^ (2 * 0) : ℝ) : ℂ) = 15 := by
  intro pPos pNeg q n
  have hdegPos : pPos.natDegree = 2 := by dsimp only [pPos]; compute_degree!
  have hdegNeg : pNeg.natDegree = 0 := by dsimp only [pNeg]; compute_degree!
  have hm1 : (symmPlusPoly pPos pNeg).Monic := by
    rw [show symmPlusPoly pPos pNeg =
      Polynomial.X ^ 2 + (-Polynomial.C 10 * Polynomial.X + Polynomial.C 24) by
      dsimp only [pPos, pNeg]; rw [symmPlusPoly_def]; simp only [map_ofNat]; ring]
    exact Polynomial.monic_X_pow_add (by compute_degree!)
  have hm2 : (symmMinusPoly pPos pNeg).Monic := by
    rw [show symmMinusPoly pPos pNeg =
      Polynomial.X ^ 2 + (-Polynomial.C 10 * Polynomial.X + Polynomial.C 16) by
      dsimp only [pPos, pNeg]; rw [symmMinusPoly_def]; simp only [map_ofNat]; ring]
    exact Polynomial.monic_X_pow_add (by compute_degree!)
  have hord : IsDifferenceOfOrder (symmGeoFinset pPos pNeg) (symmGeoCoeffs pPos pNeg)
      (symmGeoNodes q) n := by
    rw [isDifferenceOfOrder_iff_sum]; refine ⟨fun j hj ↦ ?_, ?_⟩
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · rw [symmGeo_moment_zero, symmPlusPoly_apply]; ring
      all_goals rw [symmGeo_moment_pos pPos pNeg q (by norm_num)]; simp [pPos, pNeg, q]; norm_num
    · rw [symmGeo_moment_pos pPos pNeg q (by norm_num)]; simp [pPos, pNeg, q]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, hm1, hm2, hord, ?_⟩
  · rw [hdegPos, hdegNeg]; norm_num
  · simp [symmPlusPoly_apply, pPos, pNeg, q]; norm_num

/-- Formal refutation of the literal unguarded `j = 0` root claim for symmetric geometric
difference operators of order `n`: witnessed at `{-1, 0, 1, 2, 4}` (`q = 2`, `n = 4`). -/
theorem lemma_5_3_literal_false :
    ¬ (∀ (n : ℕ) (pPos pNeg : ℂ[X]) (q : ℝ), 1 ≤ n → q ≠ 0 → |q| ≠ 1 →
      max pPos.natDegree pNeg.natDegree < n →
      (symmPlusPoly pPos pNeg).Monic → (symmMinusPoly pPos pNeg).Monic →
      IsDifferenceOfOrder (symmGeoFinset pPos pNeg) (symmGeoCoeffs pPos pNeg)
        (symmGeoNodes q) n →
      ∀ j : ℕ, 2 * j < n → (symmPlusPoly pPos pNeg).eval ((q ^ (2 * j) : ℝ) : ℂ) = 0) := by
  intro hall
  obtain ⟨hn1, hq0, hq1, hdeg, hm1, hm2, hord, heval⟩ := lemma_5_3_counterexample
  have hzero := hall 4 (Polynomial.C 20 - Polynomial.C 10 * Polynomial.X + Polynomial.X ^ 2)
    (Polynomial.C 4) 2 hn1 hq0 hq1 hdeg hm1 hm2 hord 0 (by norm_num)
  rw [heval] at hzero; norm_num at hzero

end SymmetricRoots

/-! ### 4. Newton's Identities and Polynomial Uniqueness -/

section NewtonUniqueness

private lemma multiset_eq_univ_map {R : Type*} (s : Multiset R) :
    ∃ f : Fin s.card → R, Finset.univ.val.map f = s := by
  refine Quotient.inductionOn s fun l ↦ ⟨fun i ↦ l[i], ?_⟩
  change ((List.finRange l.length).map (fun i : Fin l.length ↦ l[i]) : Multiset R) = l
  congr 1; exact List.ext_getElem (by simp) fun i hi _ ↦ by simp

private lemma multiset_sum_pow_eq {R : Type*} [CommRing R] {s : Multiset R}
    {f : Fin s.card → R} (hf : Finset.univ.val.map f = s) (j : ℕ) :
    ∑ i : Fin s.card, f i ^ j = (s.map (· ^ j)).sum := by
  rw [← Finset.sum_map_val (Finset.univ : Finset (Fin s.card)) (fun i ↦ f i ^ j),
    show Finset.univ.val.map (fun i : Fin s.card ↦ f i ^ j) =
      (Finset.univ.val.map f).map (· ^ j) by rw [Multiset.map_map, Function.comp_def], hf]

private lemma multiset_aeval_esymm_psum {R : Type*} [CommRing R] (s : Multiset R) :
    ∃ f : Fin s.card → R,
      (∀ j, MvPolynomial.aeval f (MvPolynomial.esymm (Fin s.card) R j) = s.esymm j) ∧
      (∀ j, MvPolynomial.aeval f (MvPolynomial.psum (Fin s.card) R j) = (s.map (· ^ j)).sum) := by
  obtain ⟨f, hf⟩ := multiset_eq_univ_map s
  refine ⟨f, fun j ↦ by rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, hf], fun j ↦ ?_⟩
  simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
  exact multiset_sum_pow_eq hf j

private lemma multiset_mul_esymm_eq_sum {R : Type*} [CommRing R] (s : Multiset R) (k : ℕ) :
    (k : R) * s.esymm k = (-1 : R) ^ (k + 1) *
      ∑ a ∈ Finset.antidiagonal k with a.1 < k,
        (-1 : R) ^ a.1 * s.esymm a.1 * (s.map (· ^ a.2)).sum := by
  obtain ⟨f, he, hp⟩ := multiset_aeval_esymm_psum s
  simpa [map_mul, map_sum, map_pow, map_neg, map_one, map_natCast, he, hp] using
    congrArg (MvPolynomial.aeval f) (MvPolynomial.mul_esymm_eq_sum (Fin s.card) R k)

private lemma multiset_psum_eq_mul_esymm_sub_sum {R : Type*} [CommRing R] (s : Multiset R)
    {k : ℕ} (hk : 0 < k) :
    (s.map (· ^ k)).sum = (-1 : R) ^ (k + 1) * (k : R) * s.esymm k -
      ∑ a ∈ Finset.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
        (-1 : R) ^ a.1 * s.esymm a.1 * (s.map (· ^ a.2)).sum := by
  obtain ⟨f, he, hp⟩ := multiset_aeval_esymm_psum s
  simpa [map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast, he, hp] using
    congrArg (MvPolynomial.aeval f) (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin s.card) R k hk)

private lemma esymm_eq_of_powerSum_eq {F : Type*} [Field F] [CharZero F]
    {s₁ s₂ : Multiset F} (K : ℕ)
    (hpow : ∀ j ∈ Finset.Icc 1 K, (s₁.map (· ^ j)).sum = (s₂.map (· ^ j)).sum) :
    ∀ k ≤ K, s₁.esymm k = s₂.esymm k := fun k hk ↦ by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · have hsum_eq : ∑ a ∈ Finset.antidiagonal k with a.1 < k,
          (-1 : F) ^ a.1 * s₁.esymm a.1 * (s₁.map (· ^ a.2)).sum =
          ∑ a ∈ Finset.antidiagonal k with a.1 < k,
          (-1 : F) ^ a.1 * s₂.esymm a.1 * (s₂.map (· ^ a.2)).sum :=
        Finset.sum_congr rfl fun a ha ↦ by
          rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
          rw [ih a.1 ha.2 (ha.2.le.trans hk), hpow a.2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hkpos.ne') <| by
        rw [multiset_mul_esymm_eq_sum s₁ k, multiset_mul_esymm_eq_sum s₂ k, hsum_eq]

private lemma powerSum_eq_of_esymm_eq {F : Type*} [CommRing F]
    {s₁ s₂ : Multiset F} (K : ℕ) (hes : ∀ k ≤ K, s₁.esymm k = s₂.esymm k) :
    ∀ j ∈ Finset.Icc 1 K, (s₁.map (· ^ j)).sum = (s₂.map (· ^ j)).sum := fun j hj ↦ by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hj' := Finset.mem_Icc.mp hj
    have hsum_eq : ∑ a ∈ Finset.antidiagonal j with a.1 ∈ Set.Ioo 0 j,
        (-1 : F) ^ a.1 * s₁.esymm a.1 * (s₁.map (· ^ a.2)).sum =
        ∑ a ∈ Finset.antidiagonal j with a.1 ∈ Set.Ioo 0 j,
        (-1 : F) ^ a.1 * s₂.esymm a.1 * (s₂.map (· ^ a.2)).sum :=
      Finset.sum_congr rfl fun a ha ↦ by
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
        have ha' := Set.mem_Ioo.mp ha.2
        rw [hes a.1 (ha'.2.le.trans hj'.2),
          ih a.2 (by omega) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    rw [multiset_psum_eq_mul_esymm_sub_sum s₁ hj'.1,
      multiset_psum_eq_mul_esymm_sub_sum s₂ hj'.1, hes j hj'.2, hsum_eq]

/-- Split-field coefficient equality for the top `K` coefficients implies equality of the first `K`
power sums of roots. -/
theorem powerSum_eq_of_coeff_eq_of_splits {F : Type*} [Field F]
    {P Q : F[X]} (hPs : P.Splits) (hQs : Q.Splits) {N K : ℕ}
    (hPN : P.natDegree = N) (hQN : Q.natDegree = N)
    (hlead : P.leadingCoeff = Q.leadingCoeff) (hlead0 : P.leadingCoeff ≠ 0)
    (hcoeff : ∀ k ∈ Finset.Icc (N - K) N, P.coeff k = Q.coeff k) :
    ∀ j ∈ Finset.Icc 1 K, (P.roots.map (· ^ j)).sum = (Q.roots.map (· ^ j)).sum := by
  refine powerSum_eq_of_esymm_eq K fun k hk ↦ ?_
  by_cases hkN : k ≤ N
  · have hc := hcoeff (N - k) (Finset.mem_Icc.mpr ⟨Nat.sub_le_sub_left hk N, Nat.sub_le N k⟩)
    have hP := P.coeff_eq_esymm_roots_of_splits hPs (hPN ▸ Nat.sub_le N k)
    have hQ := Q.coeff_eq_esymm_roots_of_splits hQs (hQN ▸ Nat.sub_le N k)
    rw [hPN, Nat.sub_sub_self hkN] at hP; rw [hQN, Nat.sub_sub_self hkN] at hQ
    rw [hP, hQ, hlead] at hc
    exact mul_left_cancel₀ (mul_ne_zero (hlead ▸ hlead0) (pow_ne_zero k (by norm_num))) hc
  · rw [Multiset.esymm_of_card_lt
        (by rw [Polynomial.splits_iff_card_roots.mp hPs, hPN]; exact lt_of_not_ge hkN),
      Multiset.esymm_of_card_lt
        (by rw [Polynomial.splits_iff_card_roots.mp hQs, hQN]; exact lt_of_not_ge hkN)]

/-- Uniqueness of split monic polynomials over a characteristic-zero field from equality of
root power sums up to their common degree. -/
theorem monic_eq_of_powerSum_eq_of_splits {F : Type*} [Field F] [CharZero F]
    {P Q : F[X]} (hPm : P.Monic) (hQm : Q.Monic) (hPs : P.Splits) (hQs : Q.Splits)
    {N : ℕ} (hPN : P.natDegree = N) (hQN : Q.natDegree = N)
    (hpow : ∀ j ∈ Finset.Icc 1 N, (P.roots.map (· ^ j)).sum = (Q.roots.map (· ^ j)).sum) :
    P = Q := by
  have hes := esymm_eq_of_powerSum_eq N hpow
  ext k; by_cases hk : k ≤ N
  · have hP := P.coeff_eq_esymm_roots_of_splits hPs (hPN ▸ hk)
    have hQ := Q.coeff_eq_esymm_roots_of_splits hQs (hQN ▸ hk)
    rw [hP, hQ, hPm.leadingCoeff, hQm.leadingCoeff, hPN, hQN, hes (N - k) (Nat.sub_le N k)]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hPN ▸ lt_of_not_ge hk),
      Polynomial.coeff_eq_zero_of_natDegree_lt (hQN ▸ lt_of_not_ge hk)]

/-- Uniqueness of monic complex polynomials of degree `N` from equality of the first `N` root
power sums. -/
theorem monic_eq_of_powerSum_eq {P Q : ℂ[X]} (hPm : P.Monic) (hQm : Q.Monic)
    {N : ℕ} (hPN : P.natDegree = N) (hQN : Q.natDegree = N)
    (hpow : ∀ j ∈ Finset.Icc 1 N, (P.roots.map (· ^ j)).sum = (Q.roots.map (· ^ j)).sum) :
    P = Q :=
  monic_eq_of_powerSum_eq_of_splits hPm hQm (IsAlgClosed.splits P) (IsAlgClosed.splits Q)
    hPN hQN hpow

end NewtonUniqueness

/-! ### 5. Alternating Interpolation Polynomial and Its Zeros (Lemma 5.4) -/

section AlternatingInterpolation

/-- The Lagrange interpolating polynomial of degree at most `m` alternating `0` at even-indexed
nodes and `1` at odd-indexed nodes (`0`-indexed). -/
noncomputable def alternatingPoly {m : ℕ} (c : Fin (m + 1) → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ c fun i ↦ if Even (i : ℕ) then 0 else 1

/-- Definitional unfolding of `alternatingPoly`. -/
theorem alternatingPoly_def {m : ℕ} (c : Fin (m + 1) → ℝ) :
    alternatingPoly c =
      Lagrange.interpolate Finset.univ c fun i ↦ if Even (i : ℕ) then 0 else 1 := by rfl

/-- Evaluation of `alternatingPoly c` at an interpolation node `c i` when `c` is injective. -/
@[simp]
theorem alternatingPoly_eval_node {m : ℕ} {c : Fin (m + 1) → ℝ} (hc : Function.Injective c)
    (i : Fin (m + 1)) :
    (alternatingPoly c).eval (c i) = if Even (i : ℕ) then 0 else 1 := by
  rw [alternatingPoly_def, Lagrange.eval_interpolate_at_node _ hc.injOn (Finset.mem_univ i)]

private lemma exists_val_or_deriv_zero_of_lt {p : ℝ[X]} {a u b t : ℝ}
    (hau : a < u) (hub : u < b) (hpu : p.eval u = t)
    (hpa : p.eval a < t) (hpb : p.eval b < t) :
    ∃ v ∈ Set.Ioo a b, p.eval v = t ∧ (v ≠ u ∨ p.derivative.eval u = 0) := by
  have htend : Tendsto (slope (fun x ↦ p.eval x) u) (𝓝[≠] u) (𝓝 (p.derivative.eval u)) :=
    hasDerivAt_iff_tendsto_slope.mp (p.hasDerivAt u)
  rcases lt_trichotomy (p.derivative.eval u) 0 with hneg | hzero | hpos
  · have hev : ∀ᶠ x in 𝓝[<] u, slope (fun x ↦ p.eval x) u x < 0 :=
      (htend.mono_left (nhdsWithin_mono u fun _ h ↦ ne_of_lt h)).eventually (Iio_mem_nhds hneg)
    obtain ⟨x, hx_slope, hx_mem⟩ := (hev.and (Ioo_mem_nhdsLT hau)).exists
    rw [slope_def_field] at hx_slope
    have hnum := (div_neg_iff.mp hx_slope).resolve_right
      (fun h ↦ not_lt.mpr (sub_neg.mpr hx_mem.2).le h.2) |>.1
    obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Ioo hx_mem.1.le
      p.differentiable.continuous.continuousOn ⟨hpa, by linarith⟩
    exact ⟨v, ⟨hv_mem.1, hv_mem.2.trans (hx_mem.2.trans hub)⟩, hv_eq,
      Or.inl (hv_mem.2.trans hx_mem.2).ne⟩
  · exact ⟨u, ⟨hau, hub⟩, hpu, Or.inr hzero⟩
  · have hev : ∀ᶠ x in 𝓝[>] u, 0 < slope (fun x ↦ p.eval x) u x :=
      (htend.mono_left (nhdsWithin_mono u fun _ h ↦ ne_of_gt h)).eventually (Ioi_mem_nhds hpos)
    obtain ⟨x, hx_slope, hx_mem⟩ := (hev.and (Ioo_mem_nhdsGT hub)).exists
    rw [slope_def_field] at hx_slope
    have hnum := (div_pos_iff.mp hx_slope).resolve_right
      (fun h ↦ not_lt.mpr (sub_pos.mpr hx_mem.1).le h.2) |>.1
    obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Ioo' hx_mem.2.le
      p.differentiable.continuous.continuousOn ⟨hpb, by linarith⟩
    exact ⟨v, ⟨hau.trans (hx_mem.1.trans hv_mem.1), hv_mem.2⟩, hv_eq,
      Or.inl (hx_mem.1.trans hv_mem.1).ne'⟩

private lemma exists_val_or_deriv_zero_of_gt {p : ℝ[X]} {a u b t : ℝ}
    (hau : a < u) (hub : u < b) (hpu : p.eval u = t)
    (hpa : t < p.eval a) (hpb : t < p.eval b) :
    ∃ v ∈ Set.Ioo a b, p.eval v = t ∧ (v ≠ u ∨ p.derivative.eval u = 0) := by
  obtain ⟨v, hv_mem, hv_eq, hcond⟩ := exists_val_or_deriv_zero_of_lt (p := -p) (t := -t)
    hau hub (by simpa using congrArg Neg.neg hpu) (by simpa using hpa) (by simpa using hpb)
  exact ⟨v, hv_mem, by simpa using congrArg Neg.neg hv_eq,
    hcond.elim Or.inl fun h ↦ Or.inr (by simpa using h)⟩

private lemma two_le_count_roots_of_eval_of_derivative {p : ℝ[X]} (hp0 : p ≠ 0) {r : ℝ}
    (hr : p.eval r = 0) (hdr : p.derivative.eval r = 0) : 2 ≤ p.roots.count r := by
  obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hp0
  have hq_eval : q.eval r = 0 := by
    have hd := congrArg (Polynomial.eval r)
      (Polynomial.derivative_mul (f := Polynomial.X - Polynomial.C r) (g := q))
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hd
    rw [← hd, hdr]
  obtain ⟨s, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hq_eval
  rw [Polynomial.roots_mul hp0, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero r) (right_ne_zero_of_mul hq0)),
    Polynomial.roots_X_sub_C]
  simp only [Multiset.count_add, Multiset.count_singleton, ↓reduceIte]; omega

private lemma multiset_add_le_roots {q : ℝ[X]} (hq0 : q ≠ 0) {A B : Multiset ℝ}
    (hA_nd : A.Nodup) (hB_nd : B.Nodup)
    (hA_root : ∀ r ∈ A, q.eval r = 0) (hB_root : ∀ r ∈ B, q.eval r = 0)
    (hAB_deriv : ∀ r ∈ A, r ∈ B → q.derivative.eval r = 0) : A + B ≤ q.roots := by
  rw [Multiset.le_iff_count]; intro r; rw [Multiset.count_add]
  by_cases hrA : r ∈ A <;> by_cases hrB : r ∈ B
  · rw [Multiset.count_eq_one_of_mem hA_nd hrA, Multiset.count_eq_one_of_mem hB_nd hrB]
    exact two_le_count_roots_of_eval_of_derivative hq0 (hA_root r hrA) (hAB_deriv r hrA hrB)
  · rw [Multiset.count_eq_one_of_mem hA_nd hrA, Multiset.count_eq_zero.mpr hrB, add_zero]
    exact Multiset.count_pos.mpr ((Polynomial.mem_roots hq0).mpr (hA_root r hrA))
  · rw [Multiset.count_eq_zero.mpr hrA, zero_add, Multiset.count_eq_one_of_mem hB_nd hrB]
    exact Multiset.count_pos.mpr ((Polynomial.mem_roots hq0).mpr (hB_root r hrB))
  · rw [Multiset.count_eq_zero.mpr hrA, Multiset.count_eq_zero.mpr hrB]; exact Nat.zero_le _

private lemma card_filter_even_add_odd_eq {m : ℕ} (hm : 1 ≤ m) :
    (Finset.univ.filter fun i : Fin (m + 1) ↦ Even (i : ℕ)).card +
        (Finset.univ.filter fun j : Fin (m - 1) ↦ Odd (j : ℕ)).card = m ∧
      (Finset.univ.filter fun i : Fin (m + 1) ↦ Odd (i : ℕ)).card +
        (Finset.univ.filter fun j : Fin (m - 1) ↦ Even (j : ℕ)).card = m := by
  have hs : ∀ (n : ℕ) (P : ℕ → Prop) [DecidablePred P],
      (Finset.univ.filter fun i : Fin (n + 1) ↦ P (i : ℕ)).card =
        (Finset.univ.filter fun i : Fin n ↦ P (i : ℕ)).card + (if P n then 1 else 0) :=
    fun n P _ ↦ by
      simp only [Finset.card_filter, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hpart : (Finset.univ.filter fun i : Fin k ↦ Even (i : ℕ)).card +
      (Finset.univ.filter fun i : Fin k ↦ Odd (i : ℕ)).card = k := by
    rw [show (Finset.univ.filter fun i : Fin k ↦ Odd (i : ℕ)) =
        Finset.univ.filter (fun i : Fin k ↦ ¬ Even (i : ℕ)) by ext i; simp [Nat.not_even_iff_odd],
      Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  change (Finset.univ.filter fun i : Fin (k + 2) ↦ Even (i : ℕ)).card +
      (Finset.univ.filter fun j : Fin (k + 1 - 1) ↦ Odd (j : ℕ)).card = k + 1 ∧
    (Finset.univ.filter fun i : Fin (k + 2) ↦ Odd (i : ℕ)).card +
      (Finset.univ.filter fun j : Fin (k + 1 - 1) ↦ Even (j : ℕ)).card = k + 1
  rw [Nat.add_sub_cancel, hs (k + 1) Even, hs k Even, hs (k + 1) Odd, hs k Odd]
  rcases Nat.even_or_odd k with hk | hk <;>
    simp only [hk, hk.add_one, Nat.not_even_iff_odd.mpr, Nat.not_odd_iff_even.mpr,
      ↓reduceIte] <;> omega

private theorem alternatingPoly_zeros_aux {m : ℕ} (hm : 1 ≤ m) {c : Fin (m + 1) → ℝ}
    (hc : StrictMono c) :
    (alternatingPoly c).natDegree = m ∧
      ∃ d : Fin (m - 1) → ℝ,
        StrictMono d ∧ (∀ j, d j ∈ Set.Ioo (c 0) (c (Fin.last m))) ∧
        (∀ j : Fin (m - 1), (alternatingPoly c).eval (d j) = if Even (j : ℕ) then 1 else 0) ∧
        (alternatingPoly c).Splits ∧ (alternatingPoly c - 1).Splits ∧
        (alternatingPoly c).roots =
          ((Finset.univ.filter fun i : Fin (m + 1) ↦ Even (i : ℕ)).val.map c +
            (Finset.univ.filter fun j : Fin (m - 1) ↦ Odd (j : ℕ)).val.map d) ∧
        (alternatingPoly c - 1).roots =
          ((Finset.univ.filter fun i : Fin (m + 1) ↦ Odd (i : ℕ)).val.map c +
            (Finset.univ.filter fun j : Fin (m - 1) ↦ Even (j : ℕ)).val.map d) := by
  classical
  let p := alternatingPoly c
  have hp_deg_le : p.natDegree ≤ m := by
    have hd := Lagrange.degree_interpolate_le (s := (Finset.univ : Finset (Fin (m + 1))))
      (v := c) (r := fun i ↦ if Even (i : ℕ) then (0 : ℝ) else 1) hc.injective.injOn
    simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hd
    exact Polynomial.natDegree_le_of_degree_le hd
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    have h1 := alternatingPoly_eval_node hc.injective ⟨1, by omega⟩
    rw [show p = alternatingPoly c from rfl] at h0; rw [h0, Polynomial.eval_zero] at h1
    norm_num at h1
  have hp1_ne : p - 1 ≠ 0 := fun h0 ↦ by
    have h0' := alternatingPoly_eval_node hc.injective 0
    have hev : (p - 1).eval (c 0) = 0 := by rw [h0, Polynomial.eval_zero]
    rw [Polynomial.eval_sub, Polynomial.eval_one] at hev
    change (alternatingPoly c).eval (c 0) - 1 = 0 at hev; rw [h0'] at hev; norm_num at hev
  have hp1_deg_le : (p - 1).natDegree ≤ m := by
    have hsub := Polynomial.natDegree_sub_le p 1
    rw [Polynomial.natDegree_one, Nat.max_zero] at hsub; exact hsub.trans hp_deg_le
  have hex_even : ∀ (k : ℕ) (hk : 2 * k < m - 1),
      ∃ v ∈ Set.Ioo (c ⟨2 * k, by omega⟩) (c ⟨2 * k + 2, by omega⟩), p.eval v = 1 ∧
        (v ≠ c ⟨2 * k + 1, by omega⟩ ∨ p.derivative.eval (c ⟨2 * k + 1, by omega⟩) = 0) :=
    fun k hk ↦ exists_val_or_deriv_zero_of_lt (p := p) (t := 1)
      (hc (by simp [Fin.lt_def])) (hc (by simp [Fin.lt_def]))
      (by rw [alternatingPoly_eval_node hc.injective]; simp [Nat.not_even_iff_odd.mpr ⟨k, rfl⟩])
      (by rw [alternatingPoly_eval_node hc.injective]; simp [even_two_mul k])
      (by rw [alternatingPoly_eval_node hc.injective]
          simp [show Even (2 * k + 2) from ⟨k + 1, by ring⟩])
  let dEven : ∀ k : ℕ, 2 * k < m - 1 → ℝ := fun k hk ↦ (hex_even k hk).choose
  have hdEven_spec : ∀ (k : ℕ) (hk : 2 * k < m - 1),
      dEven k hk ∈ Set.Ioo (c ⟨2 * k, by omega⟩) (c ⟨2 * k + 2, by omega⟩) ∧
      p.eval (dEven k hk) = 1 ∧
      (dEven k hk ≠ c ⟨2 * k + 1, by omega⟩ ∨ p.derivative.eval (c ⟨2 * k + 1, by omega⟩) = 0) :=
    fun k hk ↦ (hex_even k hk).choose_spec
  let rightEnd : ∀ k : ℕ, 2 * k + 1 < m - 1 → ℝ := fun k hk ↦
    if h2 : 2 * k + 2 < m - 1 then dEven (k + 1) h2 else c ⟨m, Nat.lt_succ_self m⟩
  have hright_gt : ∀ (k : ℕ) (hk : 2 * k + 1 < m - 1), c ⟨2 * k + 2, by omega⟩ < rightEnd k hk :=
    fun k hk ↦ by
      dsimp only [rightEnd]; split_ifs with h2
      · exact (hdEven_spec (k + 1) h2).1.1
      · exact hc (by simp only [Fin.lt_def]; omega)
  have hright_eval : ∀ (k : ℕ) (hk : 2 * k + 1 < m - 1), p.eval (rightEnd k hk) = 1 :=
    fun k hk ↦ by
      dsimp only [rightEnd]; split_ifs with h2
      · exact (hdEven_spec (k + 1) h2).2.1
      · rw [alternatingPoly_eval_node hc.injective]
        simp [Nat.not_even_iff_odd.mpr (⟨k + 1, by omega⟩ : Odd m)]
  have hex_odd : ∀ (k : ℕ) (hk : 2 * k + 1 < m - 1),
      ∃ v ∈ Set.Ioo (dEven k (by omega)) (rightEnd k hk), p.eval v = 0 ∧
        (v ≠ c ⟨2 * k + 2, by omega⟩ ∨ p.derivative.eval (c ⟨2 * k + 2, by omega⟩) = 0) :=
    fun k hk ↦ exists_val_or_deriv_zero_of_gt (p := p) (t := 0)
      (hdEven_spec k (by omega)).1.2 (hright_gt k hk)
      (by rw [alternatingPoly_eval_node hc.injective]
          simp [show Even (2 * k + 2) from ⟨k + 1, by ring⟩])
      (by rw [(hdEven_spec k (by omega)).2.1]; norm_num) (by rw [hright_eval k hk]; norm_num)
  let dOdd : ∀ k : ℕ, 2 * k + 1 < m - 1 → ℝ := fun k hk ↦ (hex_odd k hk).choose
  have hdOdd_spec : ∀ (k : ℕ) (hk : 2 * k + 1 < m - 1),
      dOdd k hk ∈ Set.Ioo (dEven k (by omega)) (rightEnd k hk) ∧ p.eval (dOdd k hk) = 0 ∧
      (dOdd k hk ≠ c ⟨2 * k + 2, by omega⟩ ∨ p.derivative.eval (c ⟨2 * k + 2, by omega⟩) = 0) :=
    fun k hk ↦ (hex_odd k hk).choose_spec
  let d : Fin (m - 1) → ℝ := fun j ↦
    if hj : (j : ℕ) % 2 = 0 then dEven ((j : ℕ) / 2) (by have := j.isLt; omega)
    else dOdd ((j : ℕ) / 2) (by have := j.isLt; omega)
  have hd_even : ∀ (k : ℕ) (hk : 2 * k < m - 1), d ⟨2 * k, hk⟩ = dEven k hk := fun k hk ↦ by
    simp only [d, show (2 * k) % 2 = 0 by omega, ↓reduceDIte,
      Nat.mul_div_right k (by omega : 0 < 2)]
  have hd_odd : ∀ (k : ℕ) (hk : 2 * k + 1 < m - 1), d ⟨2 * k + 1, hk⟩ = dOdd k hk := fun k hk ↦ by
    simp only [d, show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceDIte, show (2 * k + 1) / 2 = k by omega]
  have hd_mono : StrictMono d := by
    rcases Nat.eq_or_lt_of_le hm with rfl | hm2
    · intro i; exact Fin.elim0 i
    · have hm1 : m - 1 = (m - 2) + 1 := by omega
      have hd' : StrictMono (d ∘ finCongr hm1.symm) := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
        have hj := j.isLt
        rcases Nat.even_or_odd (j : ℕ) with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hj0 : finCongr hm1.symm j.castSucc = ⟨2 * k, by omega⟩ :=
            Fin.ext (by dsimp [finCongr, Fin.cast]; omega)
          have hj1 : finCongr hm1.symm j.succ = ⟨2 * k + 1, by omega⟩ :=
            Fin.ext (by dsimp [finCongr, Fin.cast]; omega)
          change d (finCongr hm1.symm j.castSucc) < d (finCongr hm1.symm j.succ)
          rw [hj0, hj1, hd_even k (by omega), hd_odd k (by omega)]
          exact (hdOdd_spec k (by omega)).1.1
        · have hj0 : finCongr hm1.symm j.castSucc = ⟨2 * k + 1, by omega⟩ :=
            Fin.ext (by dsimp [finCongr, Fin.cast]; omega)
          have hj1 : finCongr hm1.symm j.succ = ⟨2 * (k + 1), by omega⟩ :=
            Fin.ext (by dsimp [finCongr, Fin.cast]; omega)
          change d (finCongr hm1.symm j.castSucc) < d (finCongr hm1.symm j.succ)
          rw [hj0, hj1, hd_odd k (by omega), hd_even (k + 1) (by omega)]
          have hlt := (hdOdd_spec k (by omega)).1.2; dsimp only [rightEnd] at hlt
          split_ifs at hlt with h2 <;> [exact hlt; omega]
      exact fun i₁ i₂ hlt ↦ hd' (show finCongr hm1 i₁ < finCongr hm1 i₂ from hlt)
  have hd_mem : ∀ j : Fin (m - 1), d j ∈ Set.Ioo (c 0) (c (Fin.last m)) := fun j ↦ by
    have hj := j.isLt
    rcases Nat.even_or_odd (j : ℕ) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hjk : (j : ℕ) = 2 * k := by omega
      rw [show j = ⟨2 * k, hjk ▸ hj⟩ from Fin.ext hjk, hd_even k (hjk ▸ hj)]
      have hs := (hdEven_spec k (hjk ▸ hj)).1
      exact ⟨(hc.monotone (Fin.zero_le _)).trans_lt hs.1,
        hs.2.trans_le (hc.monotone (Fin.le_last _))⟩
    · rw [show j = ⟨2 * k + 1, hk ▸ hj⟩ from Fin.ext hk, hd_odd k (hk ▸ hj)]
      have hs := (hdOdd_spec k (hk ▸ hj)).1
      have hhi : rightEnd k (hk ▸ hj) ≤ c (Fin.last m) := by
        dsimp only [rightEnd]; split_ifs with h2
        · exact (hdEven_spec (k + 1) h2).1.2.le.trans (hc.monotone (Fin.le_last _))
        · exact le_rfl
      exact ⟨((hc.monotone (Fin.zero_le _)).trans_lt (hdEven_spec k (by omega)).1.1).trans hs.1,
        hs.2.trans_le hhi⟩
  have hd_eval : ∀ j : Fin (m - 1), p.eval (d j) = if Even (j : ℕ) then 1 else 0 := fun j ↦ by
    have hj := j.isLt
    rcases Nat.even_or_odd (j : ℕ) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hjk : (j : ℕ) = 2 * k := by omega
      rw [show j = ⟨2 * k, hjk ▸ hj⟩ from Fin.ext hjk, hd_even k (hjk ▸ hj)]
      simp only [even_two_mul k, ↓reduceIte]; exact (hdEven_spec k (hjk ▸ hj)).2.1
    · rw [show j = ⟨2 * k + 1, hk ▸ hj⟩ from Fin.ext hk, hd_odd k (hk ▸ hj)]
      simp only [Nat.not_even_iff_odd.mpr ⟨k, rfl⟩, ↓reduceIte]; exact (hdOdd_spec k (hk ▸ hj)).2.1
  let Rplus := (Finset.univ.filter fun i : Fin (m + 1) ↦ Even (i : ℕ)).val.map c +
    (Finset.univ.filter fun j : Fin (m - 1) ↦ Odd (j : ℕ)).val.map d
  let Rminus := (Finset.univ.filter fun i : Fin (m + 1) ↦ Odd (i : ℕ)).val.map c +
    (Finset.univ.filter fun j : Fin (m - 1) ↦ Even (j : ℕ)).val.map d
  have hRplus_le : Rplus ≤ p.roots := by
    refine multiset_add_le_roots hp_ne ((Finset.nodup _).map hc.injective)
      ((Finset.nodup _).map hd_mono.injective) ?_ ?_ ?_
    · intro r hr; obtain ⟨i, hi_ev, rfl⟩ := by simpa using hr
      rw [alternatingPoly_eval_node hc.injective, ite_eq_left_iff.mpr fun h ↦ absurd hi_ev h]
    · intro r hr; obtain ⟨j, hj_od, rfl⟩ := by simpa using hr
      rw [hd_eval j, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hj_od)]
    · intro r hr1 hr2
      obtain ⟨i, ⟨l, hl⟩, rfl⟩ := by simpa using hr1
      obtain ⟨j, ⟨k, hk⟩, hdj⟩ := by simpa using hr2
      have hj := j.isLt
      rw [show j = ⟨2 * k + 1, hk ▸ hj⟩ from Fin.ext hk, hd_odd k (hk ▸ hj)] at hdj
      have hspec := hdOdd_spec k (hk ▸ hj)
      have hlo : 2 * k < (i : ℕ) :=
        hc.lt_iff_lt.mp ((hdEven_spec k (by omega)).1.1.trans (hdj ▸ hspec.1.1))
      have hhi : (i : ℕ) < 2 * k + 4 := by
        have h2 := hspec.1.2; dsimp only [rightEnd] at h2
        split_ifs at h2 with h2'
        · exact hc.lt_iff_lt.mp ((hdj ▸ h2).trans (hdEven_spec (k + 1) h2').1.2)
        · have hi_lt_m : (i : ℕ) < m := hc.lt_iff_lt.mp (hdj ▸ h2); omega
      have hi_val : (i : ℕ) = 2 * k + 2 := by omega
      have hi_eq : (⟨2 * k + 2, hi_val ▸ i.isLt⟩ : Fin (m + 1)) = i := Fin.ext hi_val.symm
      rw [← hi_eq] at hdj ⊢; exact hspec.2.2.resolve_left (not_not.mpr hdj)
  have hRminus_le : Rminus ≤ (p - 1).roots := by
    refine multiset_add_le_roots hp1_ne ((Finset.nodup _).map hc.injective)
      ((Finset.nodup _).map hd_mono.injective) ?_ ?_ ?_
    · intro r hr; obtain ⟨i, hi_od, rfl⟩ := by simpa using hr
      rw [Polynomial.eval_sub, Polynomial.eval_one, alternatingPoly_eval_node hc.injective,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hi_od), sub_self]
    · intro r hr; obtain ⟨j, hj_ev, rfl⟩ := by simpa using hr
      rw [Polynomial.eval_sub, Polynomial.eval_one, hd_eval j,
        ite_eq_left_iff.mpr fun h ↦ absurd hj_ev h, sub_self]
    · intro r hr1 hr2
      obtain ⟨i, _, rfl⟩ := by simpa using hr1
      obtain ⟨j, ⟨k, hk⟩, hdj⟩ := by simpa using hr2
      have hj := j.isLt; have hjk : (j : ℕ) = 2 * k := by omega
      rw [show j = ⟨2 * k, hjk ▸ hj⟩ from Fin.ext hjk, hd_even k (hjk ▸ hj)] at hdj
      have hspec := hdEven_spec k (hjk ▸ hj)
      have hlo : 2 * k < (i : ℕ) := hc.lt_iff_lt.mp (hdj ▸ hspec.1.1)
      have hhi : (i : ℕ) < 2 * k + 2 := hc.lt_iff_lt.mp (hdj ▸ hspec.1.2)
      have hi_val : (i : ℕ) = 2 * k + 1 := by omega
      have hi_eq : (⟨2 * k + 1, hi_val ▸ i.isLt⟩ : Fin (m + 1)) = i := Fin.ext hi_val.symm
      rw [Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero]
      rw [← hi_eq] at hdj ⊢; exact hspec.2.2.resolve_left (not_not.mpr hdj)
  have hcards := card_filter_even_add_odd_eq hm
  have hRp_card : Rplus.card = m := by
    simp only [Rplus, Multiset.card_add, Multiset.card_map]; exact hcards.1
  have hRm_card : Rminus.card = m := by
    simp only [Rminus, Multiset.card_add, Multiset.card_map]; exact hcards.2
  have hp_card : p.roots.card = m :=
    le_antisymm (p.card_roots'.trans hp_deg_le) (hRp_card ▸ Multiset.card_le_card hRplus_le)
  have hp_deg : p.natDegree = m := le_antisymm hp_deg_le (hp_card ▸ p.card_roots')
  have hp1_card : (p - 1).roots.card = m :=
    le_antisymm ((p - 1).card_roots'.trans hp1_deg_le) (hRm_card ▸ Multiset.card_le_card hRminus_le)
  have hp1_deg : (p - 1).natDegree = m := le_antisymm hp1_deg_le (hp1_card ▸ (p - 1).card_roots')
  exact ⟨hp_deg, d, hd_mono, hd_mem, hd_eval,
    Polynomial.splits_iff_card_roots.mpr (hp_card.trans hp_deg.symm),
    Polynomial.splits_iff_card_roots.mpr (hp1_card.trans hp1_deg.symm),
    (Multiset.eq_of_le_of_card_le hRplus_le (by rw [hp_card, hRp_card])).symm,
    (Multiset.eq_of_le_of_card_le hRminus_le (by rw [hp1_card, hRm_card])).symm⟩

/-- The alternating interpolation polynomial `alternatingPoly c` on `m + 1` strictly increasing
nodes (`m ≥ 1`) has exact degree `m`. -/
theorem alternatingPoly_natDegree {m : ℕ} (hm : 1 ≤ m) {c : Fin (m + 1) → ℝ}
    (hc : StrictMono c) : (alternatingPoly c).natDegree = m :=
  (alternatingPoly_zeros_aux hm hc).1

/-- Alternating interpolation zeros: for `m ≥ 1` and strictly increasing `c : Fin (m + 1) → ℝ`,
there exist `m - 1` strictly increasing points `d` in `(c 0, c m)` where `alternatingPoly c`
alternates between `1` and `0`, both `alternatingPoly c` and `alternatingPoly c - 1` split over
`ℝ`, and their root multisets are the corresponding alternating subsets of `c` and `d`. -/
theorem alternatingPoly_zeros {m : ℕ} (hm : 1 ≤ m) {c : Fin (m + 1) → ℝ}
    (hc : StrictMono c) :
    ∃ d : Fin (m - 1) → ℝ,
      StrictMono d ∧ (∀ j, d j ∈ Set.Ioo (c 0) (c (Fin.last m))) ∧
      (∀ j : Fin (m - 1), (alternatingPoly c).eval (d j) = if Even (j : ℕ) then 1 else 0) ∧
      (alternatingPoly c).Splits ∧ (alternatingPoly c - 1).Splits ∧
      (alternatingPoly c).roots =
        ((Finset.univ.filter fun i : Fin (m + 1) ↦ Even (i : ℕ)).val.map c +
          (Finset.univ.filter fun j : Fin (m - 1) ↦ Odd (j : ℕ)).val.map d) ∧
      (alternatingPoly c - 1).roots =
        ((Finset.univ.filter fun i : Fin (m + 1) ↦ Odd (i : ℕ)).val.map c +
          (Finset.univ.filter fun j : Fin (m - 1) ↦ Even (j : ℕ)).val.map d) :=
  (alternatingPoly_zeros_aux hm hc).2

end AlternatingInterpolation

/-! ### 6. Moment Symmetry System (Lemma 5.5) -/

section MomentSymmetry

/-- The moment symmetry system of order `s` relative to nodes `c : Fin (m + 1) → 𝕜`:
for `j = 1, ..., s`, the `j`-th power sums of even-indexed `x` plus odd-indexed `c` equal those
of odd-indexed `x` plus even-indexed `c`. -/
def MomentSymmetrySystem {𝕜 : Type*} [Semiring 𝕜] {m s : ℕ} (c : Fin (m + 1) → 𝕜)
    (x : Fin s → 𝕜) : Prop :=
  ∀ j ∈ Finset.Icc 1 s,
    (∑ i : Fin s, if Even (i : ℕ) then x i ^ j else 0) +
        (∑ i : Fin (m + 1), if Odd (i : ℕ) then c i ^ j else 0) =
      (∑ i : Fin s, if Odd (i : ℕ) then x i ^ j else 0) +
        (∑ i : Fin (m + 1), if Even (i : ℕ) then c i ^ j else 0)

/-- Definitional unfolding of `MomentSymmetrySystem`. -/
theorem momentSymmetrySystem_def {𝕜 : Type*} [Semiring 𝕜] {m s : ℕ} (c : Fin (m + 1) → 𝕜)
    (x : Fin s → 𝕜) :
    MomentSymmetrySystem c x =
      (∀ j ∈ Finset.Icc 1 s,
        (∑ i : Fin s, if Even (i : ℕ) then x i ^ j else 0) +
            (∑ i : Fin (m + 1), if Odd (i : ℕ) then c i ^ j else 0) =
          (∑ i : Fin s, if Odd (i : ℕ) then x i ^ j else 0) +
            (∑ i : Fin (m + 1), if Even (i : ℕ) then c i ^ j else 0)) := by rfl

/-- Characterization of `MomentSymmetrySystem`. -/
@[simp, grind =]
theorem momentSymmetrySystem_iff {𝕜 : Type*} [Semiring 𝕜] {m s : ℕ} (c : Fin (m + 1) → 𝕜)
    (x : Fin s → 𝕜) :
    MomentSymmetrySystem c x ↔
      ∀ j ∈ Finset.Icc 1 s,
        (∑ i : Fin s, if Even (i : ℕ) then x i ^ j else 0) +
            (∑ i : Fin (m + 1), if Odd (i : ℕ) then c i ^ j else 0) =
          (∑ i : Fin s, if Odd (i : ℕ) then x i ^ j else 0) +
            (∑ i : Fin (m + 1), if Even (i : ℕ) then c i ^ j else 0) := by rfl

private lemma sum_ite_parity_eq_multiset_sum {𝕜 : Type*} [CommSemiring 𝕜] {n : ℕ}
    (P : ℕ → Prop) [DecidablePred P] (f : Fin n → 𝕜) (j : ℕ) :
    (∑ i : Fin n, if P (i : ℕ) then f i ^ j else 0) =
      (((Finset.univ.filter fun i : Fin n ↦ P (i : ℕ)).val.map f).map (· ^ j)).sum := by
  rw [← Finset.sum_filter (p := fun i : Fin n ↦ P (i : ℕ)) (f := fun i : Fin n ↦ f i ^ j),
    Multiset.map_map, Function.comp_def]
  exact (Finset.sum_map_val _ _).symm

private lemma momentSymmetry_base {m : ℕ} (hm : 1 ≤ m) {c : Fin (m + 1) → ℝ}
    (hc : StrictMono c) :
    ∃ d : Fin (m - 1) → ℝ,
      StrictMono d ∧ (∀ j, d j ∈ Set.Ioo (c 0) (c (Fin.last m))) ∧ MomentSymmetrySystem c d := by
  obtain ⟨d, hd_mono, hd_mem, _, hp_s, hp1_s, hp_r, hp1_r⟩ := alternatingPoly_zeros hm hc
  refine ⟨d, hd_mono, hd_mem, ?_⟩
  rw [momentSymmetrySystem_iff]
  have hp_deg : (alternatingPoly c).natDegree = m := alternatingPoly_natDegree hm hc
  have hp1_deg : (alternatingPoly c - 1).natDegree = m := by
    rw [show (1 : ℝ[X]) = Polynomial.C 1 from rfl, Polynomial.natDegree_sub_C, hp_deg]
  have hp_lead0 : (alternatingPoly c).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hp_deg; omega
  have hcoeff : ∀ k ∈ Finset.Icc (m - (m - 1)) m,
      (alternatingPoly c).coeff k = (alternatingPoly c - 1).coeff k := fun k hk ↦ by
    have hk' := Finset.mem_Icc.mp hk
    rw [Polynomial.coeff_sub, Polynomial.coeff_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), sub_zero]
  have hlead : (alternatingPoly c).leadingCoeff = (alternatingPoly c - 1).leadingCoeff := by
    rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hp_deg, hp1_deg]
    exact hcoeff m (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hpow := powerSum_eq_of_coeff_eq_of_splits hp_s hp1_s hp_deg hp1_deg hlead hp_lead0 hcoeff
  intro j hj
  have hpow_j := hpow j hj
  rw [hp_r, hp1_r, Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add] at hpow_j
  simp only [← sum_ite_parity_eq_multiset_sum] at hpow_j
  linarith

private lemma sum_ite_finCongr (P : ℕ → Prop) [DecidablePred P] {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (f : Fin n₂ → ℝ) (j : ℕ) :
    (∑ i : Fin n₁, if P (i : ℕ) then f (finCongr h i) ^ j else 0) =
      ∑ i : Fin n₂, if P (i : ℕ) then f i ^ j else 0 :=
  Fintype.sum_equiv (finCongr h) _ _ fun _ ↦ rfl

/-- Existence of a strictly increasing solution `x : Fin (m - 1 - 2 * k) → ℝ` inside
`(c 0, c (Fin.last m))` to the moment symmetry system whenever `1 ≤ m` and `2 * k + 1 ≤ m`. -/
theorem momentSymmetry_exists_strictMono :
    ∀ {k m : ℕ} (_hm : 1 ≤ m) {c : Fin (m + 1) → ℝ} (_hc : StrictMono c) (_hk : 2 * k + 1 ≤ m),
      ∃ x : Fin (m - 1 - 2 * k) → ℝ, StrictMono x ∧
        (∀ i, x i ∈ Set.Ioo (c 0) (c (Fin.last m))) ∧ MomentSymmetrySystem c x := by
  intro k
  induction k with
  | zero => exact fun hm _ hc _ ↦ momentSymmetry_base hm hc
  | succ k ih =>
    intro m hm c hc hk
    obtain ⟨x, hx_mono, hx_mem, hx_sys⟩ := ih hm hc (by omega : 2 * k + 1 ≤ m)
    set s' := m - 1 - 2 * (k + 1)
    have hlen : (s' + 1) + 1 = m - 1 - 2 * k := by omega
    let e : Fin ((s' + 1) + 1) ≃ Fin (m - 1 - 2 * k) := finCongr hlen
    have hx'_mono : StrictMono (x ∘ e) := fun _ _ hij ↦ hx_mono (Fin.lt_def.mpr hij)
    obtain ⟨y, hy_mono, hy_mem, hy_sys⟩ := momentSymmetry_base (m := s' + 1) (by omega) hx'_mono
    refine ⟨y, hy_mono, fun i ↦ ⟨(hx_mem (e 0)).1.trans (hy_mem i).1,
      (hy_mem i).2.trans (hx_mem (e (Fin.last (s' + 1)))).2⟩, ?_⟩
    rw [momentSymmetrySystem_iff] at hy_sys hx_sys ⊢
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have h1 := hy_sys j hj
    have h2 := hx_sys j (Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩)
    dsimp only [Function.comp_apply] at h1
    rw [sum_ite_finCongr Even hlen x j, sum_ite_finCongr Odd hlen x j] at h1
    have h1' : (∑ i : Fin s', if Even (i : ℕ) then y i ^ j else 0) +
        (∑ i : Fin (m - 1 - 2 * k), if Odd (i : ℕ) then x i ^ j else 0) =
        (∑ i : Fin s', if Odd (i : ℕ) then y i ^ j else 0) +
        (∑ i : Fin (m - 1 - 2 * k), if Even (i : ℕ) then x i ^ j else 0) := h1
    linarith

private lemma momentSymmetry_exists_strictMono_len {m s k : ℕ} (hm : 1 ≤ m)
    (hs : s + 2 * k = m - 1) {c : Fin (m + 1) → ℝ} (hc : StrictMono c) :
    ∃ y : Fin s → ℝ,
      StrictMono y ∧ (∀ i, y i ∈ Set.Ioo (c 0) (c (Fin.last m))) ∧ MomentSymmetrySystem c y := by
  obtain ⟨y₀, hy₀_mono, hy₀_mem, hy₀_sys⟩ :=
    momentSymmetry_exists_strictMono hm hc (by omega : 2 * k + 1 ≤ m)
  have hlen : s = m - 1 - 2 * k := by omega
  let e : Fin s ≃ Fin (m - 1 - 2 * k) := finCongr hlen
  refine ⟨y₀ ∘ e, fun _ _ hij ↦ hy₀_mono (Fin.lt_def.mpr hij), fun i ↦ hy₀_mem (e i), ?_⟩
  rw [momentSymmetrySystem_iff] at hy₀_sys ⊢
  intro j hj; have h := hy₀_sys j (hlen ▸ hj); dsimp only [Function.comp_apply]
  rwa [sum_ite_finCongr Even hlen y₀ j, sum_ite_finCongr Odd hlen y₀ j]

private lemma momentSymmetry_ofReal {m s : ℕ} {c : Fin (m + 1) → ℝ} {y : Fin s → ℝ}
    (hy : MomentSymmetrySystem c y) :
    MomentSymmetrySystem (fun i ↦ (c i : ℂ)) (fun i ↦ (y i : ℂ)) := by
  rw [momentSymmetrySystem_iff] at hy ⊢; intro j hj
  simpa only [Complex.ofReal_add, Complex.ofReal_sum, apply_ite Complex.ofReal,
    Complex.ofReal_zero, Complex.ofReal_pow] using congrArg Complex.ofReal (hy j hj)

private lemma momentSymmetry_complex_eq_multiset {m s : ℕ} {c : Fin (m + 1) → ℝ}
    {y : Fin s → ℝ} (hy_mono : StrictMono y) (hy_sys : MomentSymmetrySystem c y)
    {x : Fin s → ℂ} (hx : MomentSymmetrySystem (fun i ↦ (c i : ℂ)) x) :
    (Finset.univ.filter fun i : Fin s ↦ Even (i : ℕ)).val.map x =
        (Finset.univ.filter fun i : Fin s ↦ Even (i : ℕ)).val.map (fun i ↦ (y i : ℂ)) ∧
      (Finset.univ.filter fun i : Fin s ↦ Odd (i : ℕ)).val.map x =
        (Finset.univ.filter fun i : Fin s ↦ Odd (i : ℕ)).val.map (fun i ↦ (y i : ℂ)) := by
  have hyℂ := momentSymmetry_ofReal hy_sys
  let Ex := (Finset.univ.filter fun i : Fin s ↦ Even (i : ℕ)).val.map x
  let Ox := (Finset.univ.filter fun i : Fin s ↦ Odd (i : ℕ)).val.map x
  let Ey := (Finset.univ.filter fun i : Fin s ↦ Even (i : ℕ)).val.map (fun i ↦ (y i : ℂ))
  let Oy := (Finset.univ.filter fun i : Fin s ↦ Odd (i : ℕ)).val.map (fun i ↦ (y i : ℂ))
  let P : ℂ[X] := ((Ex + Oy).map fun r ↦ Polynomial.X - Polynomial.C r).prod
  let Q : ℂ[X] := ((Ox + Ey).map fun r ↦ Polynomial.X - Polynomial.C r).prod
  have hPr : P.roots = Ex + Oy := Polynomial.roots_multiset_prod_X_sub_C _
  have hQr : Q.roots = Ox + Ey := Polynomial.roots_multiset_prod_X_sub_C _
  have hcard_part : (Finset.univ.filter fun i : Fin s ↦ Even (i : ℕ)).card +
      (Finset.univ.filter fun i : Fin s ↦ Odd (i : ℕ)).card = s := by
    rw [show (Finset.univ.filter fun i : Fin s ↦ Odd (i : ℕ)) =
        Finset.univ.filter (fun i : Fin s ↦ ¬ Even (i : ℕ)) by ext i; simp [Nat.not_even_iff_odd],
      Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hPdeg : P.natDegree = s := by
    rw [← Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P), hPr]
    simp only [Ex, Oy, Multiset.card_add, Multiset.card_map]; exact hcard_part
  have hQdeg : Q.natDegree = s := by
    rw [← Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits Q), hQr]
    simp only [Ox, Ey, Multiset.card_add, Multiset.card_map]; rw [add_comm]; exact hcard_part
  have hpow : ∀ j ∈ Finset.Icc 1 s,
      (P.roots.map (· ^ j)).sum = (Q.roots.map (· ^ j)).sum := fun j hj ↦ by
    rw [hPr, hQr, Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add]
    simp only [Ex, Oy, Ox, Ey, ← sum_ite_parity_eq_multiset_sum]
    have h1 := (momentSymmetrySystem_iff _ _).mp hx j hj
    have h2 := (momentSymmetrySystem_iff _ _).mp hyℂ j hj
    linear_combination h1 - h2
  have hroots_eq : Ex + Oy = Ox + Ey := by
    rw [← hPr, ← hQr]
    exact congrArg Polynomial.roots (monic_eq_of_powerSum_eq
      (Polynomial.monic_multiset_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _)
      (Polynomial.monic_multiset_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _)
      hPdeg hQdeg hpow)
  have hdisj : Disjoint Ey Oy := by
    rw [Multiset.disjoint_left]; intro z hz1 hz2
    simp only [Ey, Oy, Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ,
      true_and] at hz1 hz2
    obtain ⟨i, hi_ev, rfl⟩ := hz1; obtain ⟨j, hj_od, hij⟩ := hz2
    exact absurd ((hy_mono.injective (Complex.ofReal_injective hij.symm)) ▸ hi_ev)
      (Nat.not_even_iff_odd.mpr hj_od)
  have hEy_le : Ey ≤ Ex := by
    rw [Multiset.le_iff_count]; intro z
    by_cases hz : z ∈ Ey
    · have h0 := Multiset.count_eq_zero.mpr (Multiset.disjoint_left.mp hdisj hz)
      have hcnt := congrArg (Multiset.count z) hroots_eq
      simp only [Multiset.count_add, h0, add_zero] at hcnt; omega
    · rw [Multiset.count_eq_zero.mpr hz]; exact Nat.zero_le _
  have hEx_eq_Ey : Ex = Ey := (Multiset.eq_of_le_of_card_le hEy_le (by simp [Ex, Ey])).symm
  have hOx_eq_Oy : Ox = Oy := by
    have h' := hroots_eq
    rw [hEx_eq_Ey, add_comm Ey Oy, add_comm Ox Ey, add_comm Oy Ey] at h'
    exact (add_left_cancel h').symm
  exact ⟨hEx_eq_Ey, hOx_eq_Oy⟩

/-- Any complex solution `x : Fin s → ℂ` (`s + 2 * k = m - 1`) to the moment symmetry system
has even-indexed and odd-indexed root multisets matching those of the canonical strictly
increasing real solution `y : Fin s → ℝ` inside `(c 0, c (Fin.last m))`. -/
theorem momentSymmetry_complex_unique_multiset {m s k : ℕ} (hm : 1 ≤ m)
    (hs : s + 2 * k = m - 1) {c : Fin (m + 1) → ℝ} (hc : StrictMono c)
    {x : Fin s → ℂ} (hx : MomentSymmetrySystem (fun i ↦ (c i : ℂ)) x) :
    ∃ y : Fin s → ℝ, StrictMono y ∧ (∀ i, y i ∈ Set.Ioo (c 0) (c (Fin.last m))) ∧
      (Finset.univ.filter fun i : Fin s ↦ Even (i : ℕ)).val.map x =
        (Finset.univ.filter fun i : Fin s ↦ Even (i : ℕ)).val.map (fun i ↦ (y i : ℂ)) ∧
      (Finset.univ.filter fun i : Fin s ↦ Odd (i : ℕ)).val.map x =
        (Finset.univ.filter fun i : Fin s ↦ Odd (i : ℕ)).val.map (fun i ↦ (y i : ℂ)) := by
  obtain ⟨y, hy_mono, hy_mem, hy_sys⟩ := momentSymmetry_exists_strictMono_len hm hs hc
  obtain ⟨heven, hodd⟩ := momentSymmetry_complex_eq_multiset hy_mono hy_sys hx
  exact ⟨y, hy_mono, hy_mem, heven, hodd⟩

private lemma exists_perm_subtype_of_filter_map_eq {s : ℕ} {P : Fin s → Prop} [DecidablePred P]
    {x₁ x₂ : Fin s → ℝ}
    (hmap : (Finset.univ.filter P).val.map x₁ = (Finset.univ.filter P).val.map x₂)
    (hnodup : ((Finset.univ.filter P).val.map x₁).Nodup) :
    ∃ σ : Equiv.Perm {i : Fin s // P i}, ∀ i, x₁ i.1 = x₂ (σ i).1 := by
  classical
  have heq : ∀ f : Fin s → ℝ, (Finset.univ.filter P).val.map f =
      Finset.univ.val.map (fun i : {i : Fin s // P i} ↦ f i.1) := fun f ↦ by
    have hsub : (Finset.univ.filter P).val =
        Finset.univ.val.map (Subtype.val : {i : Fin s // P i} → Fin s) := by
      rw [Multiset.ext]; intro a
      have hnd : (Finset.univ.val.map (Subtype.val : {i : Fin s // P i} → Fin s)).Nodup :=
        (Finset.nodup _).map Subtype.val_injective
      by_cases ha : a ∈ Finset.univ.filter P
      · rw [Multiset.count_eq_one_of_mem (Finset.nodup _) ha,
          Multiset.count_eq_one_of_mem hnd (by simpa using ha)]
      · rw [Multiset.count_eq_zero.mpr ha, Multiset.count_eq_zero.mpr (by simpa using ha)]
    rw [hsub, Multiset.map_map]; rfl
  rw [heq x₁, heq x₂] at hmap; rw [heq x₁] at hnodup
  have hinj : Function.Injective (fun i : {i : Fin s // P i} ↦ x₁ i.1) := fun i j hij ↦
    (Multiset.nodup_map_iff_inj_on (Finset.nodup _)).mp hnodup i (Finset.mem_univ i) j
      (Finset.mem_univ j) hij
  have hmem : ∀ i : {i : Fin s // P i}, ∃ j : {i : Fin s // P i}, x₂ j.1 = x₁ i.1 := fun i ↦ by
    have hfi : x₁ i.1 ∈ Finset.univ.val.map (fun j : {i : Fin s // P i} ↦ x₂ j.1) := by
      rw [← hmap]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    simpa only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] using hfi
  let σfun : {i : Fin s // P i} → {i : Fin s // P i} := fun i ↦ (hmem i).choose
  have hσ_spec : ∀ i, x₂ (σfun i).1 = x₁ i.1 := fun i ↦ (hmem i).choose_spec
  have hσ_inj : Function.Injective σfun := fun i₁ i₂ h ↦
    hinj (by dsimp only; rw [← hσ_spec i₁, ← hσ_spec i₂, h])
  exact ⟨Equiv.ofBijective σfun ((Finite.injective_iff_bijective).mp hσ_inj),
    fun i ↦ (hσ_spec i).symm⟩

/-- Any two real solutions `x₁, x₂ : Fin s → ℝ` (`s + 2 * k = m - 1`) to the moment symmetry
system relative to strictly increasing `c : Fin (m + 1) → ℝ` agree up to a parity-preserving
permutation of indices. -/
theorem momentSymmetry_unique_perm {m s k : ℕ} (hm : 1 ≤ m)
    (hs : s + 2 * k = m - 1) {c : Fin (m + 1) → ℝ} (hc : StrictMono c)
    {x₁ x₂ : Fin s → ℝ} (hx₁ : MomentSymmetrySystem c x₁)
    (hx₂ : MomentSymmetrySystem c x₂) :
    ∃ σ : Equiv.Perm (Fin s),
      (∀ i, Even (σ i : ℕ) ↔ Even (i : ℕ)) ∧ ∀ i, x₁ i = x₂ (σ i) := by
  obtain ⟨y, hy_mono, _, hy_sys⟩ := momentSymmetry_exists_strictMono_len hm hs hc
  obtain ⟨he1, ho1⟩ := momentSymmetry_complex_eq_multiset hy_mono hy_sys (momentSymmetry_ofReal hx₁)
  obtain ⟨he2, ho2⟩ := momentSymmetry_complex_eq_multiset hy_mono hy_sys (momentSymmetry_ofReal hx₂)
  have hpull : ∀ (P : Fin s → Prop) [DecidablePred P] (f g : Fin s → ℝ),
      (Finset.univ.filter P).val.map (fun i ↦ (f i : ℂ)) =
        (Finset.univ.filter P).val.map (fun i ↦ (g i : ℂ)) →
      (Finset.univ.filter P).val.map f = (Finset.univ.filter P).val.map g := fun P _ f g h ↦
    Multiset.map_injective Complex.ofReal_injective
      (by simpa only [Multiset.map_map, Function.comp_def] using h)
  have hEv1 := hpull _ x₁ y he1; have hEv2 := hpull _ x₂ y he2
  have hOd1 := hpull _ x₁ y ho1; have hOd2 := hpull _ x₂ y ho2
  have hEv_nodup : ((Finset.univ.filter fun i : Fin s ↦ Even (i : ℕ)).val.map x₁).Nodup := by
    rw [hEv1]; exact (Finset.nodup _).map hy_mono.injective
  have hOd_nodup : ((Finset.univ.filter fun i : Fin s ↦ Odd (i : ℕ)).val.map x₁).Nodup := by
    rw [hOd1]; exact (Finset.nodup _).map hy_mono.injective
  obtain ⟨ep, hep⟩ := exists_perm_subtype_of_filter_map_eq (hEv1.trans hEv2.symm) hEv_nodup
  have hnotEv : (Finset.univ.filter fun i : Fin s ↦ ¬ Even (i : ℕ)) =
      Finset.univ.filter fun i : Fin s ↦ Odd (i : ℕ) := by ext i; simp [Nat.not_even_iff_odd]
  have hOd1' : (Finset.univ.filter fun i : Fin s ↦ ¬ Even (i : ℕ)).val.map x₁ =
      (Finset.univ.filter fun i : Fin s ↦ ¬ Even (i : ℕ)).val.map x₂ := by
    rw [hnotEv]; exact hOd1.trans hOd2.symm
  have hOd_nodup' : ((Finset.univ.filter fun i : Fin s ↦ ¬ Even (i : ℕ)).val.map x₁).Nodup := by
    rw [hnotEv]; exact hOd_nodup
  obtain ⟨en, hen⟩ := exists_perm_subtype_of_filter_map_eq hOd1' hOd_nodup'
  refine ⟨ep.subtypeCongr en, fun i ↦ ?_, fun i ↦ ?_⟩
  · by_cases hi : Even (i : ℕ)
    · rw [Equiv.Perm.subtypeCongr.left_apply ep en hi]; exact iff_of_true (ep ⟨i, hi⟩).2 hi
    · rw [Equiv.Perm.subtypeCongr.right_apply ep en hi]; exact iff_of_false (en ⟨i, hi⟩).2 hi
  · by_cases hi : Even (i : ℕ)
    · rw [Equiv.Perm.subtypeCongr.left_apply ep en hi]; exact hep ⟨i, hi⟩
    · rw [Equiv.Perm.subtypeCongr.right_apply ep en hi]; exact hen ⟨i, hi⟩

end MomentSymmetry

end Papers.arxiv_2507_11463
