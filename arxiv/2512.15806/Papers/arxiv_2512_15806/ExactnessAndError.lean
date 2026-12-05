module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin R. Putland, "Generalized Gregorian
   quadrature, including end-corrected weights for the midpoint rule", arXiv:2512.15806 (v1),
   https://arxiv.org/abs/2512.15806v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15806.Defs
public import PaperLib.Analysis.Asymptotics.EulerMaclaurin
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Polynomial Exactness, Symmetry Boost, Error Bounds, and Superconvergence

Formalization of polynomial exactness, symmetrical degree boosting, $O(h^{m+2})$ error bounds
(fixed-$n$ for $C^{m+1}$ and uniform-in-$n$ for $C^{m+2}$ via Euler–Maclaurin summation),
half-integer odd-$m$ superconvergence to $O(h^{m+3})$, and the negative-integer terminal-zero
property for Putland's generalized Gregorian quadrature (`arXiv:2512.15806v1`, `midpoint.tex`).

## Main declarations

* `gregorianQuad_poly_exact`: universal degree-`m` polynomial exactness.
* `gregorianQuad_symm_odd_shift_exact`, `gregorianQuad_symm_even_poly_exact`,
  `not_exact_asym_succ`, `not_littleO_symm_even`: symmetry boost and necessity counterexamples.
* `abs_integral_sub_gregorianQuad_le`, `integral_sub_gregorianQuad_isBigO`,
  `abs_integral_sub_gregorianQuad_le_uniform`, `integral_sub_gregorianQuad_isBigO_within`,
  `integral_fixed_sub_gregorianQuad_isBigO_atTop`: fixed-`n` and uniform-in-$n$ $O(h^{m+2})$ bounds.
* `diffCoeff_half_int_vanish`, `endCorrection_half_int_succ`, `gregorianQuad_half_int_eq_succ`,
  `gregorianQuad_half_int_odd_poly_exact`, `integral_sub_gregorianQuad_half_int_odd_isBigO`,
  `abs_integral_sub_gregorianQuad_half_int_odd_le_uniform`,
  `integral_sub_gregorianQuad_half_int_odd_isBigO_within`: half-integer odd-`m` superconvergence.
* `endCorrection_neg_int_symm`, `endCorrection_neg_int_middle`,
  `gregorianWeight_neg_int_trap_zero`: negative-integer antisymmetry and terminal-zero property.

## Source correspondence & errata

`midpoint.tex`: §1 (151–160), §2 (252–263), §3 (290–291),
§4.2 (662–715, 823–833), §4.3 (864–876), §5 (917–921). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2512_15806

open scoped Polynomial

/-! ### Universal Polynomial Exactness (§1–§3) -/

private theorem poly_contDiff (p : ℝ[X]) (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun x : ℝ ↦ p.eval x) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using p.contDiff_aeval (𝕜 := ℝ) k

private theorem poly_continuous (p : ℝ[X]) : Continuous (fun x : ℝ ↦ p.eval x) :=
  (poly_contDiff p 0).continuous

private theorem comp_linear_natDegree_le {p q : ℝ[X]} {m : ℕ} (hp : p.natDegree ≤ m)
    (hq : q.natDegree ≤ 1) : (p.comp q).natDegree ≤ m :=
  Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hq).trans (by simpa using hp))

private theorem interval_split_three {f : ℝ → ℝ} (hf : Continuous f) (a b c d : ℝ) :
    ∫ t in a..d, f t = (∫ t in a..b, f t) + (∫ t in b..c, f t) + (∫ t in c..d, f t) :=
  let hi := fun x y ↦ hf.intervalIntegrable (μ := MeasureTheory.volume) x y
  by linarith [intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b c),
    intervalIntegral.integral_add_adjacent_intervals (hi a c) (hi c d)]

private theorem eval_choosePoly_eq_ring_choose (n : ℕ) (x : ℝ) :
    (Quadrature.choosePoly ℝ n).eval x = Ring.choose x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Ring.choose_smul_choose x (show n ≤ n + 1 by omega)
    rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
      nsmul_eq_mul, ← mul_comm (Ring.choose x (n + 1)), ← eq_div_iff (by positivity)] at h
    rw [h, ← ih, Quadrature.choosePoly_apply, Quadrature.choosePoly_apply,
      descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast, Nat.factorial_succ, Nat.cast_mul]; push_cast; field_simp

private theorem choosePoly_comp_X_add_one (n : ℕ) :
    (Quadrature.choosePoly ℝ (n + 1)).comp (Polynomial.X + 1) -
      Quadrature.choosePoly ℝ (n + 1) = Quadrature.choosePoly ℝ n := Polynomial.funext fun x ↦ by
  simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, eval_choosePoly_eq_ring_choose]; rw [Ring.choose_succ_succ]; ring

private theorem choosePoly_natDegree_le (n : ℕ) : (Quadrature.choosePoly ℝ n).natDegree ≤ n := by
  rw [Quadrature.choosePoly_def]; refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  induction n with
  | zero => simp
  | succ n ih => rw [descPochhammer_succ_right, ← Polynomial.C_eq_natCast]; exact
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add ih (Polynomial.natDegree_X_sub_C _).le)

private theorem poly_eq_of_eval_nat_range {m : ℕ} {p q : ℝ[X]} (hp : p.natDegree ≤ m)
    (hq : q.natDegree ≤ m) (heq : ∀ j ∈ Finset.range (m + 1), p.eval (j : ℝ) = q.eval (j : ℝ)) :
    p = q := by
  by_contra hne
  have hle := (Finset.card_le_card (s := (Finset.range (m + 1)).image (Nat.cast : ℕ → ℝ))
    (t := (p - q).roots.toFinset) fun _ hx ↦ let ⟨j, hj, hje⟩ := Finset.mem_image.mp hx
      hje ▸ Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (sub_ne_zero.mpr hne)).mpr
        (by simp [heq j hj]))).trans ((Multiset.toFinset_card_le _).trans
    (Polynomial.card_roots' _))
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hle
  have := (Polynomial.natDegree_sub_le p q).trans (max_le hp hq); omega

private theorem eq_C_of_comp_X_add_one_eq {q : ℝ[X]} (hq : q.comp (Polynomial.X + 1) = q) :
    q = Polynomial.C (q.eval 0) :=
  have h0 : ∀ k : ℕ, q.eval (k : ℝ) = q.eval 0 := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      simpa [Polynomial.eval_comp, Nat.cast_succ, ih] using congrArg (Polynomial.eval (k : ℝ)) hq
  poly_eq_of_eval_nat_range q.natDegree.le_refl (by simp) fun j _ ↦ by simpa using h0 j

private noncomputable def fwdDiffPoly (q : ℝ[X]) (m : ℕ) : ℝ[X] := ∑ k ∈ Finset.range (m + 1),
  Polynomial.C ((fwdDiff (1 : ℝ))^[k] (fun t ↦ q.eval t) 0) * Quadrature.choosePoly ℝ (k + 1)

private theorem fwdDiffPoly_natDegree_le (q : ℝ[X]) (m : ℕ) :
    (fwdDiffPoly q m).natDegree ≤ m + 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hk ↦
  (Polynomial.natDegree_C_mul_le _ _).trans ((choosePoly_natDegree_le _).trans
    (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))

private theorem fwdDiffPoly_eval_zero (q : ℝ[X]) (m : ℕ) : (fwdDiffPoly q m).eval 0 = 0 := by
  simp [fwdDiffPoly, Polynomial.eval_finsetSum]

private theorem fwdDiffPoly_comp_X_add_one_sub {q : ℝ[X]} {m : ℕ} (hq : q.natDegree ≤ m) :
    (fwdDiffPoly q m).comp (Polynomial.X + 1) - fwdDiffPoly q m = q := by
  rw [show (fwdDiffPoly q m).comp (Polynomial.X + 1) - fwdDiffPoly q m =
      ∑ k ∈ Finset.range (m + 1), Polynomial.C ((fwdDiff (1 : ℝ))^[k] (fun t ↦ q.eval t) 0) *
        Quadrature.choosePoly ℝ k from by simp only [fwdDiffPoly, Polynomial.sum_comp,
      Polynomial.mul_comp, Polynomial.C_comp, ← Finset.sum_sub_distrib, ← mul_sub,
      choosePoly_comp_X_add_one]]
  refine poly_eq_of_eval_nat_range (Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hk ↦
    (Polynomial.natDegree_C_mul_le _ _).trans ((choosePoly_natDegree_le _).trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))) hq fun j hj ↦ ?_
  rw [Polynomial.eval_finsetSum, show q.eval (j : ℝ) = ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ)
      * (fwdDiff (1 : ℝ))^[k] (fun t ↦ q.eval t) 0 from by
      simpa using shift_eq_sum_fwdDiff_iter (1 : ℝ) (fun t ↦ q.eval t) j 0,
    ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_choosePoly_eq_ring_choose,
      Ring.choose_natCast, mul_comm]
  · intro k _ hkn; rw [Polynomial.eval_mul, eval_choosePoly_eq_ring_choose, Ring.choose_natCast,
      Nat.choose_eq_zero_of_lt (by simp only [Finset.mem_range, not_lt] at hkn; omega),
      Nat.cast_zero, mul_zero]

private theorem integral_fwdDiffPoly_eq_neg_sum_endCorrection (α : ℝ) (q : ℝ[X]) (m : ℕ) :
    -∫ v in (-α)..(1 - α), (fwdDiffPoly q m).eval v =
      ∑ i ∈ Finset.range (m + 1), endCorrection α m i * q.eval (i : ℝ) := by
  simp_rw [fwdDiffPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  rw [intervalIntegral.integral_finsetSum (f := fun k v ↦ (fwdDiff (1 : ℝ))^[k]
        (fun t ↦ q.eval t) 0 * (Quadrature.choosePoly ℝ (k + 1)).eval v) fun _ _ ↦
      (continuous_const.mul (poly_continuous _)).intervalIntegrable _ _, ← Finset.sum_neg_distrib,
    Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const_mul, ← mul_neg,
      ← diffCoeff_eq_integral_choosePoly, mul_comm],
    ← sum_endCorrection_eq_sum_diffCoeff_fwdDiff α m 1 (fun t ↦ q.eval t)]; simp only [mul_one]

private theorem shiftInv_zero (m : ℕ) {s : ℝ[X]} (hs : s.natDegree ≤ m) (u : ℝ) :
    ∫ t in (0 : ℝ)..u, s.eval t = (∫ v in u..(u + 1), (fwdDiffPoly s m).eval v) -
      ∫ v in (0 : ℝ)..1, (fwdDiffPoly s m).eval v := by
  let P := fwdDiffPoly s m
  have hi (a b : ℝ) := (poly_continuous P).intervalIntegrable (μ := MeasureTheory.volume) a b
  have hi1 : IntervalIntegrable (fun t ↦ P.eval (t + 1)) MeasureTheory.volume 0 u :=
    ((poly_continuous P).comp (continuous_id.add continuous_const)).intervalIntegrable 0 u
  have hs_eq : ∫ t in (0 : ℝ)..u, s.eval t =
      (∫ t in (0 : ℝ)..u, P.eval (t + 1)) - ∫ t in (0 : ℝ)..u, P.eval t := by
    rw [← intervalIntegral.integral_sub hi1 (hi 0 u)]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      simpa [Polynomial.eval_sub, Polynomial.eval_comp] using
        (congrArg (Polynomial.eval t) (fwdDiffPoly_comp_X_add_one_sub hs)).symm
  have h1 := intervalIntegral.integral_comp_add_right (fun t ↦ P.eval t) 1 (a := (0 : ℝ)) (b := u)
  rw [zero_add] at h1
  linarith [intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 (u + 1)),
    intervalIntegral.integral_add_adjacent_intervals (hi 0 u) (hi u (u + 1))]

private theorem shiftInv_neg (m : ℕ) {s : ℝ[X]} (hs : s.natDegree ≤ m) (γ : ℝ) :
    ∫ t in (-γ)..0, s.eval t = (∫ v in (0 : ℝ)..1, (fwdDiffPoly s m).eval v) -
      ∫ v in (-γ)..(1 - γ), (fwdDiffPoly s m).eval v := by
  have h0 := shiftInv_zero m hs (-γ)
  rw [intervalIntegral.integral_symm (-γ) 0, show (-γ : ℝ) + 1 = 1 - γ by ring] at h0; linarith

private theorem gregorianQuad_poly_exact_one (α β : ℝ) (n m : ℕ) {q : ℝ[X]}
    (hq : q.natDegree ≤ m) :
    gregorianQuad α β n m 1 (fun t ↦ q.eval t) = ∫ t in (-α)..((n : ℝ) + β), q.eval t := by
  let P := fwdDiffPoly q m; let q_ref := q.comp (Polynomial.C (n : ℝ) - Polynomial.X)
  let P_ref := fwdDiffPoly q_ref m
  have hq_ref : q_ref.natDegree ≤ m := comp_linear_natDegree_le hq
    ((Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le))
  have hdiff (s : ℝ[X]) (hs : s.natDegree ≤ m) (u : ℝ) :
      (fwdDiffPoly s m).eval (u + 1) - (fwdDiffPoly s m).eval u = s.eval u := by
    simpa [Polynomial.eval_sub, Polynomial.eval_comp] using
      congrArg (Polynomial.eval u) (fwdDiffPoly_comp_X_add_one_sub hs)
  let R := P.comp (Polynomial.C (n : ℝ) + Polynomial.X) + P_ref.comp (1 - Polynomial.X)
  have hR_shift : R.comp (Polynomial.X + 1) = R := Polynomial.funext fun u ↦ by
    have h1 := hdiff q hq ((n : ℝ) + u); have h2 := hdiff q_ref hq_ref (-u)
    simp only [q_ref, R, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, sub_neg_eq_add] at h2 ⊢
    rw [show (n : ℝ) + (u + 1) = (n : ℝ) + u + 1 by ring, show 1 - (u + 1) = -u by ring,
      show 1 - u = -u + 1 by ring]; linarith
  have hR_val : R.eval 1 = ∑ i ∈ Finset.range (n + 1), q.eval (i : ℝ) := by
    have hs := Finset.sum_range_sub (fun i ↦ P.eval (i : ℝ)) (n + 1)
    rw [Nat.cast_zero, fwdDiffPoly_eval_zero, sub_zero, Nat.cast_add, Nat.cast_one] at hs
    simp only [R, P_ref, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, sub_self,
      fwdDiffPoly_eval_zero, add_zero]
    exact hs.symm.trans (Finset.sum_congr rfl fun i _ ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using hdiff q hq (i : ℝ))
  have hR_int : (∫ v in (n : ℝ)..((n : ℝ) + 1), P.eval v) + (∫ v in (0 : ℝ)..1, P_ref.eval v) =
      ∑ i ∈ Finset.range (n + 1), q.eval (i : ℝ) := by
    have hC := eq_C_of_comp_X_add_one_eq hR_shift
    have h1 := intervalIntegral.integral_comp_add_left P.eval (n : ℝ) (a := 0) (b := 1)
    have h2 := intervalIntegral.integral_comp_sub_left (fun v ↦ P_ref.eval v) 1 (a := 0) (b := 1)
    have hi1 : IntervalIntegrable (fun u ↦ P.eval ((n : ℝ) + u)) MeasureTheory.volume 0 1 :=
      ((poly_continuous P).comp (continuous_const.add continuous_id)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun u ↦ P_ref.eval (1 - u)) MeasureTheory.volume 0 1 :=
      ((poly_continuous P_ref).comp (continuous_const.sub continuous_id)).intervalIntegrable 0 1
    rw [add_zero] at h1; rw [sub_zero, sub_self] at h2
    rw [← h1, ← h2, ← intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_congr (g := fun _ ↦ R.eval 0) fun u _ ↦ by
        simpa [R, Polynomial.eval_comp] using congrArg (Polynomial.eval u) hC]
    simpa [← show R.eval 1 = R.eval 0 by simpa using congrArg (Polynomial.eval 1) hC] using hR_val
  rw [gregorianQuad_def, genQuad_def, one_mul, one_mul, one_mul, interval_split_three
      (poly_continuous q) (-α) 0 (n : ℝ) ((n : ℝ) + β), shiftInv_neg m hq α, shiftInv_zero m hq
      (n : ℝ), show ∫ t in (n : ℝ)..((n : ℝ) + β), q.eval t = ∫ u in (-β)..0, q_ref.eval u from by
      simpa [q_ref, Polynomial.eval_comp, sub_neg_eq_add] using
        (intervalIntegral.integral_comp_sub_left (fun t ↦ q.eval t) (n : ℝ)
          (a := -β) (b := 0)).symm, shiftInv_neg m hq_ref β]
  simp only [mul_one] at *
  rw [show ∑ i ∈ Finset.range (m + 1), endCorrection β m i * q.eval ((n : ℝ) - (i : ℝ)) =
      ∑ i ∈ Finset.range (m + 1), endCorrection β m i * q_ref.eval (i : ℝ) from
      Finset.sum_congr rfl fun i _ ↦ by simp [q_ref, Polynomial.eval_comp],
    ← integral_fwdDiffPoly_eq_neg_sum_endCorrection α q m,
    ← integral_fwdDiffPoly_eq_neg_sum_endCorrection β q_ref m]; linarith

/-- **Universal polynomial exactness (§1, §2, §3)**: for arbitrary `α, β : ℝ`, `n, m : ℕ`,
and `h : ℝ`, `gregorianQuad α β n m h` integrates every polynomial of degree `≤ m` exactly over
`[-α * h, (n + β) * h]`. -/
theorem gregorianQuad_poly_exact (α β : ℝ) (n m : ℕ) (h : ℝ) {p : ℝ[X]}
    (hp : p.natDegree ≤ m) :
    gregorianQuad α β n m h (fun t ↦ p.eval t) =
      ∫ t in (-α * h)..(((n : ℝ) + β) * h), p.eval t := by
  by_cases hh : h = 0
  · subst hh; simp
  · let q := p.comp (Polynomial.C h * Polynomial.X)
    have hq : q.natDegree ≤ m := comp_linear_natDegree_le hp
      ((Polynomial.natDegree_C_mul_le h Polynomial.X).trans Polynomial.natDegree_X_le)
    have hc := intervalIntegral.integral_comp_mul_right (fun t ↦ p.eval t) hh (a := -α)
      (b := (n : ℝ) + β)
    rw [show (fun u ↦ p.eval (u * h)) = (fun u ↦ q.eval u) from funext fun u ↦ by
      simp [q, Polynomial.eval_comp, mul_comm u h], smul_eq_mul] at hc
    rw [show gregorianQuad α β n m h (fun t ↦ p.eval t) = h * gregorianQuad α β n m 1
        (fun u ↦ q.eval u) from by
          simp only [gregorianQuad_def, genQuad_def, q, Polynomial.eval_comp, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, mul_one, mul_comm h _]; ring,
      gregorianQuad_poly_exact_one α β n m hq, hc, ← mul_assoc, mul_inv_cancel₀ hh, one_mul]

/-! ### Symmetrical Degree Boost and Necessity Counterexamples (§2, §4.3) -/

private theorem symm_odd_reflect (n r : ℕ) (h : ℝ) :
    (fun u ↦ ((n : ℝ) * h - u - (n : ℝ) * h / 2) ^ (2 * r + 1)) =
      fun u ↦ -((u - (n : ℝ) * h / 2) ^ (2 * r + 1)) := funext fun u ↦ by
  rw [show (n : ℝ) * h - u - (n : ℝ) * h / 2 = -(u - (n : ℝ) * h / 2) by ring, Odd.neg_pow ⟨r, rfl⟩]

/-- When `β = α`, `gregorianQuad α α n m h` vanishes on any odd power of `t - n * h / 2`. -/
theorem gregorianQuad_symm_odd_shift_eq_zero (α : ℝ) (n m r : ℕ) (h : ℝ) :
    gregorianQuad α α n m h (fun t ↦ (t - (n : ℝ) * h / 2) ^ (2 * r + 1)) = 0 := by
  have hrev := gregorianQuad_rev α α n m h (fun t ↦ (t - (n : ℝ) * h / 2) ^ (2 * r + 1))
  rw [symm_odd_reflect, gregorianQuad_neg] at hrev; linarith

/-- The integral of any odd power of `t - n * h / 2` over `[-α * h, (n + α) * h]` vanishes. -/
theorem integral_symm_odd_shift_eq_zero (α : ℝ) (n r : ℕ) (h : ℝ) :
    ∫ t in (-α * h)..(((n : ℝ) + α) * h), (t - (n : ℝ) * h / 2) ^ (2 * r + 1) = 0 := by
  have hc := intervalIntegral.integral_comp_sub_left (fun t ↦ (t - (n : ℝ) * h / 2) ^ (2 * r + 1))
    ((n : ℝ) * h) (a := -α * h) (b := ((n : ℝ) + α) * h)
  rw [show (n : ℝ) * h - ((n : ℝ) + α) * h = -α * h by ring, show (n : ℝ) * h - (-α * h) =
    ((n : ℝ) + α) * h by ring, symm_odd_reflect, intervalIntegral.integral_neg] at hc; linarith

/-- Symmetric odd-power exactness (`β = α`) around the midpoint `n * h / 2`. -/
theorem gregorianQuad_symm_odd_shift_exact (α : ℝ) (n m r : ℕ) (h : ℝ) :
    gregorianQuad α α n m h (fun t ↦ (t - (n : ℝ) * h / 2) ^ (2 * r + 1)) =
      ∫ t in (-α * h)..(((n : ℝ) + α) * h), (t - (n : ℝ) * h / 2) ^ (2 * r + 1) := by
  rw [gregorianQuad_symm_odd_shift_eq_zero, integral_symm_odd_shift_eq_zero]

/-- **Symmetrical degree boost (§2, lines 252–256)**: when `β = α` and `m` is even,
`gregorianQuad α α n m h` is exact for all polynomials of degree up to `m + 1`. -/
theorem gregorianQuad_symm_even_poly_exact (α : ℝ) (n : ℕ) {m : ℕ} (hm : Even m) (h : ℝ)
    {p : ℝ[X]} (hp : p.natDegree ≤ m + 1) :
    gregorianQuad α α n m h (fun t ↦ p.eval t) =
      ∫ t in (-α * h)..(((n : ℝ) + α) * h), p.eval t := by
  obtain ⟨r, hr⟩ := hm; have hm2 : m = 2 * r := by omega
  let a := (n : ℝ) * h / 2; let c := p.coeff (m + 1)
  let s := (Polynomial.X - Polynomial.C a) ^ (m + 1); let q := p - Polynomial.C c * s
  have hs_deg : s.natDegree = m + 1 := (Polynomial.natDegree_pow _ _).trans (by simp)
  have hq_deg : q.natDegree ≤ m := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hgt | rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : s.natDegree < k), mul_zero, sub_zero]
    · simp [c, show s.coeff (m + 1) = 1 from
        hs_deg ▸ ((Polynomial.monic_X_sub_C a).pow (m + 1)).leadingCoeff]
  rw [show (fun t ↦ p.eval t) = fun t ↦ q.eval t + c * (t - a) ^ (2 * r + 1) from funext fun t ↦
      by simp [q, s, hm2, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow],
    gregorianQuad_add, gregorianQuad_smul, gregorianQuad_poly_exact α α n m h hq_deg,
    gregorianQuad_symm_odd_shift_eq_zero,
    intervalIntegral.integral_add ((poly_continuous q).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t ↦ c * (t - a) ^ (2 * r + 1)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_symm_odd_shift_eq_zero]

private theorem sum_range_pow_three (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 3 =
    ((n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 3 + (n : ℝ) ^ 2) / 4 := by
  induction n with | zero => norm_num | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem sum_range_pow_four (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 4 =
    (6 * (n : ℝ) ^ 5 + 15 * (n : ℝ) ^ 4 + 10 * (n : ℝ) ^ 3 - (n : ℝ)) / 30 := by
  induction n with | zero => norm_num | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem endCorrection_two_eval (α : ℝ) :
    endCorrection α 2 0 = α ^ 3 / 6 + 3 * α ^ 2 / 4 + α - 5 / 8 ∧
      endCorrection α 2 1 = -α ^ 3 / 3 - α ^ 2 + 1 / 6 ∧
      endCorrection α 2 2 = α ^ 3 / 6 + α ^ 2 / 4 - 1 / 24 := by
  have h1 := diffCoeff_recurrence α 1; have h2 := diffCoeff_recurrence α 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    ← eval_choosePoly_eq_ring_choose, Quadrature.choosePoly_apply,
    descPochhammer_eval_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_zero, Nat.sub_zero,
    Nat.sub_self, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, div_one, one_mul,
    diffCoeff_zero_idx] at h1 h2
  have hb1 : diffCoeff α 1 = 1 / 12 - α ^ 2 / 2 := by norm_num at h1; linarith
  have hb2 : diffCoeff α 2 = α ^ 3 / 6 + α ^ 2 / 4 - 1 / 24 := by
    rw [hb1] at h2; norm_num at h2; linarith
  refine ⟨?_, ?_, ?_⟩ <;> rw [endCorrection_of_le α (by omega)] <;>
    simp [Finset.sum_Icc_succ_top, diffCoeff_zero_idx, hb1, hb2] <;> ring

/-- **Necessity of symmetry for even-`m` degree boost (§2, lines 255–257; §4.3, lines 866–869)**:
when `α = 1 / 2`, `β = 0`, `m = 2`, and `h ≠ 0`, exactness fails for `f(t) = t ^ 3`. -/
theorem not_exact_asym_succ (n : ℕ) {h : ℝ} (hh : h ≠ 0) :
    gregorianQuad (1 / 2) 0 n 2 h (fun t ↦ t ^ 3) ≠
      ∫ t in (-(1 / 2 : ℝ) * h)..(((n : ℝ) + 0) * h), t ^ 3 := by
  obtain ⟨hc0, hc1, hc2⟩ := endCorrection_two_eval (1 / 2 : ℝ)
  obtain ⟨hd0, hd1, hd2⟩ := endCorrection_two_eval (0 : ℝ)
  rw [gregorianQuad_def, genQuad_def, show ∑ i ∈ Finset.range (n + 1), ((i : ℝ) * h) ^ 3 =
      (((n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 3 + (n : ℝ) ^ 2) / 4) * h ^ 3 from by
      simp_rw [mul_pow, ← Finset.sum_mul, sum_range_pow_three], integral_pow]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, hc0, hc1, hc2, hd0, hd1, hd2]
  exact fun _ ↦ mul_ne_zero (by norm_num) (pow_ne_zero 4 hh) (by linarith : (25 / 64 : ℝ) * h^4 = 0)

/-- **Necessity of `O(h^{m+2})` rate under symmetry (§2, lines 257–263)**: for `α = β = 1 / 2`,
`m = 2`, `(n + 1) * h = 1`, and `f(t) = t^4`, the error is not `o(h ^ 4)` as `n → ∞`. -/
theorem not_littleO_symm_even :
    ¬ Asymptotics.IsLittleO Filter.atTop
      (fun n : ℕ ↦ (∫ t in (-(1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)))..
          (((n : ℝ) + 1 / 2) * (1 / ((n : ℝ) + 1))), t ^ 4) -
        gregorianQuad (1 / 2) (1 / 2) n 2 (1 / ((n : ℝ) + 1)) (fun t ↦ t ^ 4))
      (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ (2 + 2)) := by
  obtain ⟨hc0, hc1, hc2⟩ := endCorrection_two_eval (1 / 2 : ℝ)
  have herr (n : ℕ) : (∫ t in (-(1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)))..
        (((n : ℝ) + 1 / 2) * (1 / ((n : ℝ) + 1))), t ^ 4) -
        gregorianQuad (1 / 2) (1 / 2) n 2 (1 / ((n : ℝ) + 1)) (fun t ↦ t ^ 4) =
        (223 / 240 - 2 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1)) ^ 4 := by
    set h : ℝ := 1 / ((n : ℝ) + 1)
    have hnh : (n : ℝ) * h = 1 - h := by dsimp [h]; field_simp; ring
    rw [integral_pow, gregorianQuad_def, genQuad_def, show ∑ i ∈ Finset.range (n + 1),
        ((i : ℝ) * h) ^ 4 = ((6 * (n : ℝ) ^ 5 + 15 * (n : ℝ) ^ 4 + 10 * (n : ℝ) ^ 3 - (n : ℝ)) /
          30) * h ^ 4 from by simp_rw [mul_pow, ← Finset.sum_mul, sum_range_pow_four]]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, hc0, hc1, hc2]
    trans (223 / 240 * ((n : ℝ) * h) - 257 / 240 * h) * h ^ 4 <;> [ring; (rw [hnh]; ring)]
  intro ho
  obtain ⟨N, hN⟩ := (Asymptotics.isLittleO_iff.mp ho (by norm_num : (0 : ℝ) < 1 / 2)
    ).exists_forall_of_atTop
  let m := max N 10; have hn := hN m (le_max_left N 10)
  rw [herr _, show (2 + 2 : ℕ) = 4 from rfl, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul] at hn
  have hle := (mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < |(1 / ((m : ℝ) + 1)) ^ 4|)).mp hn
  linarith [(abs_le.mp hle).2, show (2 : ℝ) / ((m : ℝ) + 1) ≤ 2 / 11 by
    gcongr; exact_mod_cast (by omega : 11 ≤ m + 1)]

/-! ### General $O(h^{m+2})$ Error Bounds (§1, §2, §3) -/

/-- Minimum endpoint of the convex hull of `{-α*h, (n+β)*h}` and quadrature nodes. -/
@[expose] noncomputable def gregorianMin (α β : ℝ) (n m : ℕ) (h : ℝ) : ℝ :=
  min (min (-α * h) (((n : ℝ) + β) * h))
    (min (((min 0 ((n : ℤ) - m) : ℤ) : ℝ) * h) (((max (n : ℤ) m : ℤ) : ℝ) * h))

/-- Definitional unfolding of `gregorianMin`. -/
theorem gregorianMin_def (α β : ℝ) (n m : ℕ) (h : ℝ) : gregorianMin α β n m h =
    min (min (-α * h) (((n : ℝ) + β) * h))
      (min (((min 0 ((n : ℤ) - m) : ℤ) : ℝ) * h) (((max (n : ℤ) m : ℤ) : ℝ) * h)) := rfl

/-- Maximum endpoint of the convex hull of `{-α*h, (n+β)*h}` and quadrature nodes. -/
@[expose] noncomputable def gregorianMax (α β : ℝ) (n m : ℕ) (h : ℝ) : ℝ :=
  max (max (-α * h) (((n : ℝ) + β) * h))
    (max (((min 0 ((n : ℤ) - m) : ℤ) : ℝ) * h) (((max (n : ℤ) m : ℤ) : ℝ) * h))

/-- Definitional unfolding of `gregorianMax`. -/
theorem gregorianMax_def (α β : ℝ) (n m : ℕ) (h : ℝ) : gregorianMax α β n m h =
    max (max (-α * h) (((n : ℝ) + β) * h))
      (max (((min 0 ((n : ℤ) - m) : ℤ) : ℝ) * h) (((max (n : ℤ) m : ℤ) : ℝ) * h)) := rfl

private theorem gregorian_endpoints_mem (α β : ℝ) (n m : ℕ) (h : ℝ) :
    -α * h ∈ Set.Icc (gregorianMin α β n m h) (gregorianMax α β n m h) ∧
      ((n : ℝ) + β) * h ∈ Set.Icc (gregorianMin α β n m h) (gregorianMax α β n m h) ∧
      ((min 0 ((n : ℤ) - m) : ℤ) : ℝ) * h ∈ Set.Icc (gregorianMin α β n m h)
        (gregorianMax α β n m h) ∧ ((max (n : ℤ) m : ℤ) : ℝ) * h ∈
        Set.Icc (gregorianMin α β n m h) (gregorianMax α β n m h) := by
  rw [gregorianMin_def, gregorianMax_def]; simp [le_max_iff, min_le_iff]

private theorem gregorian_Icc_subset {α β : ℝ} {n m : ℕ} {h A B : ℝ}
    (h1 : -α * h ∈ Set.Icc A B) (h2 : ((n : ℝ) + β) * h ∈ Set.Icc A B)
    (h3 : ((min 0 ((n : ℤ) - m) : ℤ) : ℝ) * h ∈ Set.Icc A B)
    (h4 : ((max (n : ℤ) m : ℤ) : ℝ) * h ∈ Set.Icc A B) :
    Set.Icc (gregorianMin α β n m h) (gregorianMax α β n m h) ⊆ Set.Icc A B := fun _ ht ↦ by
  rw [gregorianMin_def, gregorianMax_def] at ht
  exact ⟨(le_min (le_min h1.1 h2.1) (le_min h3.1 h4.1)).trans ht.1,
    ht.2.trans (max_le (max_le h1.2 h2.2) (max_le h3.2 h4.2))⟩

private theorem node_mem_Icc_gregorian (α β : ℝ) (n m : ℕ) (h : ℝ) {j : ℤ}
    (hj : j ∈ Finset.Icc (min 0 ((n : ℤ) - m)) (max (n : ℤ) m)) :
    (j : ℝ) * h ∈ Set.Icc (gregorianMin α β n m h) (gregorianMax α β n m h) := by
  obtain ⟨_, _, hlo, hhi⟩ := gregorian_endpoints_mem α β n m h
  have h1 : ((min 0 ((n : ℤ) - m) : ℤ) : ℝ) ≤ j := Int.cast_le.mpr (Finset.mem_Icc.mp hj).1
  have h2 : (j : ℝ) ≤ (max (n : ℤ) m : ℤ) := Int.cast_le.mpr (Finset.mem_Icc.mp hj).2
  rcases le_total 0 h with hh | hh
  · exact ⟨hlo.1.trans (mul_le_mul_of_nonneg_right h1 hh),
      (mul_le_mul_of_nonneg_right h2 hh).trans hhi.2⟩
  · exact ⟨hhi.1.trans (mul_le_mul_of_nonpos_right h2 hh),
      (mul_le_mul_of_nonpos_right h1 hh).trans hlo.2⟩

private theorem zero_mem_Icc_gregorian (α β : ℝ) (n m : ℕ) (h : ℝ) :
    (0 : ℝ) ∈ Set.Icc (gregorianMin α β n m h) (gregorianMax α β n m h) := by
  simpa using node_mem_Icc_gregorian α β n m h
    (Finset.mem_Icc.mpr ⟨min_le_left _ _, le_max_of_le_left (Int.natCast_nonneg n)⟩)

private theorem abs_min_zero_sub_le (n m : ℕ) : |((min 0 ((n : ℤ) - m) : ℤ) : ℝ)| ≤ (m : ℝ) :=
  abs_le.mpr ⟨by exact_mod_cast (by omega : -(m : ℤ) ≤ min 0 ((n : ℤ) - m)),
    (Int.cast_nonpos.mpr (min_le_left _ _)).trans (Nat.cast_nonneg m)⟩

private theorem max_natCast_le_max (n m : ℕ) : ((max (n : ℤ) m : ℤ) : ℝ) ≤ max (n : ℝ) m := by
  rw [Int.cast_max]; simp

private theorem compact_deriv_bound {f : ℝ → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f)
    (k : ℕ) (hk : (k : WithTop ℕ∞) ≤ n) (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc a b, |iteratedDeriv k f t| ≤ M :=
  let ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hf.continuous_iteratedDeriv k hk).abs.continuousOn (s := Set.Icc a b))
  ⟨max M 0, le_max_right _ _, fun t ht ↦ by
    have := hM t ht; rw [Real.norm_eq_abs, abs_abs] at this; exact this.trans (le_max_left _ _)⟩

private theorem abs_integral_const_bound (R : ℝ → ℝ) (a b B : ℝ)
    (hR : ∀ t ∈ Set.uIcc a b, |R t| ≤ B) : |∫ t in a..b, R t| ≤ B * |b - a| := by
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const (f := R)
    (a := a) (b := b) (C := B) fun t ht ↦ (Real.norm_eq_abs _).symm ▸ hR t (Set.uIoc_subset_uIcc ht)

private theorem abs_sum_mul_pow_le {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (R : ℝ → ℝ)
    (C : ℝ) (k : ℕ) (hR : ∀ i ∈ s, |R (x i)| ≤ C * |x i| ^ k) :
    |∑ i ∈ s, w i * R (x i)| ≤ C * ∑ i ∈ s, |w i| * |x i| ^ k :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun i ↦ |w i| * (C * |x i| ^ k))
    fun i hi ↦ by rw [abs_mul]; gcongr; exact hR i hi).trans_eq
    (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring))

/-- Explicit fixed-`n` $C^{m+1}$ error constant for `gregorianQuad α β n m`. -/
@[expose] noncomputable def fixedNErrorConst (α β : ℝ) (n m : ℕ) : ℝ :=
  (|(n : ℝ) + α + β| * (max |α| |(n : ℝ) + β|) ^ (m + 1) +
    ∑ j ∈ Finset.Icc (min 0 ((n : ℤ) - m)) (max (n : ℤ) m),
      |gregorianWeight α β n m j| * |(j : ℝ)| ^ (m + 1)) / ((m + 1).factorial : ℝ)

/-- Definitional unfolding of `fixedNErrorConst`. -/
theorem fixedNErrorConst_def (α β : ℝ) (n m : ℕ) : fixedNErrorConst α β n m =
    (|(n : ℝ) + α + β| * (max |α| |(n : ℝ) + β|) ^ (m + 1) +
      ∑ j ∈ Finset.Icc (min 0 ((n : ℤ) - m)) (max (n : ℤ) m),
        |gregorianWeight α β n m j| * |(j : ℝ)| ^ (m + 1)) / ((m + 1).factorial : ℝ) := rfl

private noncomputable def taylorPolyAtZero (f : ℝ → ℝ) (m : ℕ) : ℝ[X] := ∑ k ∈ Finset.range (m + 1),
  Polynomial.C (iteratedDeriv k f 0 / (k.factorial : ℝ)) * Polynomial.X ^ k

private theorem taylorPolyAtZero_natDegree_le (f : ℝ → ℝ) (m : ℕ) :
    (taylorPolyAtZero f m).natDegree ≤ m :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hk ↦ (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_X_pow_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

private theorem taylorPolyAtZero_eval_zero (f : ℝ → ℝ) (m : ℕ) :
    (taylorPolyAtZero f m).eval 0 = f 0 := by
  rw [taylorPolyAtZero, Polynomial.eval_finsetSum, Finset.sum_range_succ']; simp

private theorem abs_sub_taylorPolyAtZero_le {f : ℝ → ℝ} {m : ℕ} (hf : ContDiff ℝ (m + 1) f)
    {a b M x : ℝ} (hx : x ∈ Set.Icc a b) (ha : a ≤ 0) (hb : 0 ≤ b)
    (hM : ∀ y ∈ Set.Icc a b, |iteratedDeriv (m + 1) f y| ≤ M) :
    |f x - (taylorPolyAtZero f m).eval x| ≤ M / ((m + 1).factorial : ℝ) * |x| ^ (m + 1) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨ha, hb⟩)
  by_cases hx0 : x = 0
  · subst hx0; rw [taylorPolyAtZero_eval_zero, sub_self, abs_zero]; positivity
  · obtain ⟨x', hx'_mem, hx'_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (f := f) (x₀ := 0) (x := x) (n := m) (Ne.symm hx0) hf.contDiffOn
    have hfac : (0 : ℝ) < ((m + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [show (taylorPolyAtZero f m).eval x = taylorWithinEval f m (Set.uIcc 0 x) 0 x from by
        rw [taylor_within_apply, taylorPolyAtZero, Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (Ne.symm hx0))
          (hf.contDiffAt.of_le (by exact_mod_cast (Nat.le_succ_of_le
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))) Set.left_mem_uIcc]
        simp [div_eq_inv_mul, mul_comm, mul_assoc],
      hx'_eq, sub_zero, abs_div, abs_mul, abs_pow, abs_of_pos hfac]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hM x' (Set.uIcc_subset_Icc
      ⟨ha, hb⟩ hx (Set.Ioo_subset_Icc_self hx'_mem))) (by positivity)) hfac.le).trans_eq (by ring)

private theorem abs_le_max_mul_of_mem_uIcc (a b h t : ℝ) (ht : t ∈ Set.uIcc (a * h) (b * h)) :
    |t| ≤ max |a| |b| * |h| := by
  have h1 : |a * h| ≤ max |a| |b| * |h| := (abs_mul a h).le.trans (by gcongr; exact le_max_left _ _)
  have h2 : |b * h| ≤ max |a| |b| * |h| :=
    (abs_mul b h).le.trans (by gcongr; exact le_max_right _ _)
  rcases Set.mem_uIcc.mp ht with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> exact abs_le.mpr
    ⟨by linarith [(abs_le.mp h1).1, (abs_le.mp h2).1],
      by linarith [(abs_le.mp h1).2, (abs_le.mp h2).2]⟩

/-- **Fixed-`n` $C^{m+1}$ error bound (§1, §2, §3)**: if `f ∈ C^{m+1}` and `|f^{(m+1)}| ≤ M` on
`[gregorianMin α β n m h, gregorianMax α β n m h]`, the error is bounded by
`fixedNErrorConst α β n m * M * |h| ^ (m + 2)`. -/
theorem abs_integral_sub_gregorianQuad_le {f : ℝ → ℝ} (n m : ℕ) (α β h M : ℝ)
    (hf : ContDiff ℝ (m + 1) f)
    (hM : ∀ t ∈ Set.Icc (gregorianMin α β n m h) (gregorianMax α β n m h),
      |iteratedDeriv (m + 1) f t| ≤ M) :
    |(∫ t in (-α * h)..(((n : ℝ) + β) * h), f t) - gregorianQuad α β n m h f| ≤
      fixedNErrorConst α β n m * M * |h| ^ (m + 2) := by
  let P := taylorPolyAtZero f m; let R : ℝ → ℝ := fun t ↦ f t - P.eval t
  have h0 := zero_mem_Icc_gregorian α β n m h; have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 h0)
  have hR (t) (ht : t ∈ Set.Icc (gregorianMin α β n m h) (gregorianMax α β n m h)) :
      |R t| ≤ M / ((m + 1).factorial : ℝ) * |t| ^ (m + 1) :=
    abs_sub_taylorPolyAtZero_le hf ht h0.1 h0.2 hM
  obtain ⟨hl, hr, _, _⟩ := gregorian_endpoints_mem α β n m h
  have hint_R : |∫ t in (-α * h)..(((n : ℝ) + β) * h), R t| ≤
      (|(n : ℝ) + α + β| * (max |α| |(n : ℝ) + β|) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        M * |h| ^ (m + 2) :=
    (abs_integral_const_bound R (-α * h) (((n : ℝ) + β) * h)
      (M / ((m + 1).factorial : ℝ) * (max |α| |(n : ℝ) + β| * |h|) ^ (m + 1)) fun t ht ↦ by
        have hta := abs_le_max_mul_of_mem_uIcc (-α) ((n : ℝ) + β) h t (by simpa [neg_mul] using ht)
        rw [abs_neg] at hta; exact (hR t (Set.uIcc_subset_Icc hl hr ht)).trans (by gcongr)
      ).trans_eq (by rw [show ((n : ℝ) + β) * h - -α * h = ((n : ℝ) + α + β) * h by ring,
        abs_mul, mul_pow, pow_succ |h| (m + 1)]; ring)
  have hquad_R : |gregorianQuad α β n m h R| ≤ ((∑ j ∈ Finset.Icc (min 0 ((n : ℤ) - m))
        (max (n : ℤ) m), |gregorianWeight α β n m j| * |(j : ℝ)| ^ (m + 1)) /
        ((m + 1).factorial : ℝ)) * M * |h| ^ (m + 2) := by
    have hs := abs_sum_mul_pow_le _ (gregorianWeight α β n m) (fun j ↦ (j : ℝ) * h) R
      (M / ((m + 1).factorial : ℝ)) (m + 1)
      fun j hj ↦ hR _ (node_mem_Icc_gregorian α β n m h hj)
    simp_rw [abs_mul, mul_pow, ← mul_assoc, ← Finset.sum_mul] at hs
    rw [gregorianQuad_eq_sum_gregorianWeight, abs_mul]
    exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans_eq (by rw [pow_succ |h|]; ring)
  rw [show (∫ t in (-α * h)..(((n : ℝ) + β) * h), f t) - gregorianQuad α β n m h f =
      (∫ t in (-α * h)..(((n : ℝ) + β) * h), R t) - gregorianQuad α β n m h R from by
    rw [intervalIntegral.integral_sub (hf.continuous.intervalIntegrable _ _)
      ((poly_continuous P).intervalIntegrable _ _), ← gregorianQuad_poly_exact α β n m h
        (taylorPolyAtZero_natDegree_le f m), gregorianQuad_sub]; ring]
  exact (abs_sub _ _).trans ((add_le_add hint_R hquad_R).trans_eq
    (by rw [fixedNErrorConst_def]; ring))

/-- **Fixed-`n` asymptotic $O(h^{m+2})$ convergence (§1, §2, §3)**: for `f ∈ C^{m+1}`,
`∫_{-α h}^{(n + β) h} f(t) dt - gregorianQuad α β n m h f = O(h ^ (m + 2))` as `h → 0`. -/
theorem integral_sub_gregorianQuad_isBigO {f : ℝ → ℝ} (α β : ℝ) (n m : ℕ)
    (hf : ContDiff ℝ (m + 1) f) :
    Asymptotics.IsBigO (nhds (0 : ℝ))
      (fun h ↦ (∫ t in (-α * h)..(((n : ℝ) + β) * h), f t) - gregorianQuad α β n m h f)
      (fun h ↦ h ^ (m + 2)) := by
  let K := max (max |α| |(n : ℝ) + β|) (max (n : ℝ) m)
  obtain ⟨M, _, hM⟩ := compact_deriv_bound hf (m + 1) le_rfl (-K) K
  refine Asymptotics.IsBigO.of_bound (fixedNErrorConst α β n m * M) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  have hmul {x : ℝ} (hx : |x| ≤ K) : x * h ∈ Set.Icc (-K) K := abs_le.mp ((abs_mul _ _).le.trans
    ((mul_le_of_le_one_right (abs_nonneg _) (by simpa [dist_zero_right] using hh)).trans hx))
  simpa [Real.norm_eq_abs, abs_pow] using abs_integral_sub_gregorianQuad_le n m α β h M hf
    fun t ht ↦ hM t (gregorian_Icc_subset (α := α) (β := β) (n := n) (m := m) (h := h)
      (hmul (by rw [abs_neg]; exact le_max_of_le_left (le_max_left _ _)))
      (hmul (le_max_of_le_left (le_max_right _ _)))
      (hmul ((abs_min_zero_sub_le n m).trans (le_max_of_le_right (le_max_right _ _))))
      (hmul (by rw [abs_of_nonneg (Int.cast_nonneg_iff.mpr (le_max_of_le_left
        (Int.natCast_nonneg n)))]; exact (max_natCast_le_max n m).trans (le_max_right _ _))) ht)

/-- Explicit `n`-independent endpoint constant in the uniform-in-`n` $C^{m+2}$ error bound. -/
@[expose] noncomputable def endpointErrConst (γ : ℝ) (m : ℕ) : ℝ :=
  (|γ| ^ (m + 2) + ∑ i ∈ Finset.range (m + 1), |endCorrection γ m i| * (i : ℝ) ^ (m + 1)) /
      ((m + 1).factorial : ℝ) + |(_root_.bernoulli (m + 2) : ℝ)| / ((m + 2).factorial : ℝ)

/-- Definitional unfolding of `endpointErrConst`. -/
theorem endpointErrConst_def (γ : ℝ) (m : ℕ) : endpointErrConst γ m =
    (|γ| ^ (m + 2) + ∑ i ∈ Finset.range (m + 1), |endCorrection γ m i| * (i : ℝ) ^ (m + 1)) /
      ((m + 1).factorial : ℝ) + |(_root_.bernoulli (m + 2) : ℝ)| / ((m + 2).factorial : ℝ) := rfl

/-- Explicit `n`-independent interior Euler–Maclaurin constant in the uniform-in-`n` bound. -/
@[expose] noncomputable def uniformInteriorConst (m : ℕ) : ℝ :=
  Asymptotics.bernoulliPolyBound (m + 2) / ((m + 2).factorial : ℝ)

/-- Definitional unfolding of `uniformInteriorConst`. -/
theorem uniformInteriorConst_def (m : ℕ) : uniformInteriorConst m =
    Asymptotics.bernoulliPolyBound (m + 2) / ((m + 2).factorial : ℝ) := rfl

private noncomputable def emCoeff (r : ℕ) : ℝ :=
  (-1 : ℝ) ^ r * (_root_.bernoulli r : ℝ) / (r.factorial : ℝ)

private noncomputable def endpointErrFunctional (γ : ℝ) (m : ℕ) (ψ : ℝ → ℝ) : ℝ :=
  (∫ u in (-γ)..0, ψ u) - (1 / 2) * ψ 0 -
    (∑ i ∈ Finset.range (m + 1), endCorrection γ m i * ψ (i : ℝ)) +
    ∑ r ∈ Finset.Icc 2 (m + 2), emCoeff r * iteratedDeriv (r - 1) ψ 0

private theorem endpointErrFunctional_sub (γ : ℝ) (m : ℕ) {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : ContDiff ℝ (m + 1) ψ₁) (hψ₂ : ContDiff ℝ (m + 1) ψ₂) :
    endpointErrFunctional γ m (fun u ↦ ψ₁ u - ψ₂ u) =
      endpointErrFunctional γ m ψ₁ - endpointErrFunctional γ m ψ₂ := by
  have hsum2 : ∑ r ∈ Finset.Icc 2 (m + 2), emCoeff r *
      iteratedDeriv (r - 1) (fun u ↦ ψ₁ u - ψ₂ u) 0 = (∑ r ∈ Finset.Icc 2 (m + 2),
      emCoeff r * iteratedDeriv (r - 1) ψ₁ 0) - ∑ r ∈ Finset.Icc 2 (m + 2),
      emCoeff r * iteratedDeriv (r - 1) ψ₂ 0 := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hle : ((r - 1 : ℕ) : WithTop ℕ∞) ≤ m + 1 := by
      have := (Finset.mem_Icc.mp hr).2; exact_mod_cast (by omega : r - 1 ≤ m + 1)
    rw [show (fun u ↦ ψ₁ u - ψ₂ u) = ψ₁ - ψ₂ from rfl,
      iteratedDeriv_sub (hψ₁.contDiffAt.of_le hle) (hψ₂.contDiffAt.of_le hle), mul_sub]
  simp only [endpointErrFunctional, intervalIntegral.integral_sub
    (hψ₁.continuous.intervalIntegrable (-γ) 0) (hψ₂.continuous.intervalIntegrable (-γ) 0),
    hsum2, mul_sub, Finset.sum_sub_distrib]; ring

private theorem iteratedDeriv_poly_eval_eq (k : ℕ) (p : ℝ[X]) (x : ℝ) :
    iteratedDeriv k (fun t ↦ p.eval t) x = (Polynomial.derivative^[k] p).eval x := by
  induction k generalizing p x with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ', show deriv (fun t ↦ p.eval t) =
      (fun t ↦ p.derivative.eval t) from funext fun t ↦ (p.hasDerivAt t).deriv,
      ih p.derivative x, Function.iterate_succ_apply]

private theorem iteratedDeriv_poly_eq_zero {p : ℝ[X]} {k : ℕ} (hk : p.natDegree < k) (x : ℝ) :
    iteratedDeriv k (fun t ↦ p.eval t) x = 0 := by
  rw [iteratedDeriv_poly_eval_eq, Polynomial.iterate_derivative_eq_zero hk, Polynomial.eval_zero]

private theorem endpointErrFunctional_zero_poly {m : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ m) :
    endpointErrFunctional 0 m (fun u ↦ p.eval u) = 0 := by
  let P := fwdDiffPoly p m; have hP_deg : P.natDegree ≤ m + 1 := fwdDiffPoly_natDegree_le p m
  have hem := Asymptotics.unit_euler_maclaurin_iteratedDeriv (f := fun x ↦ P.eval x)
    (m := m + 2) (by omega) (poly_contDiff P ((m + 2 : ℕ))) 0
  simp_rw [Int.cast_zero, zero_add, iteratedDeriv_poly_eq_zero (by omega : P.natDegree < m + 2),
    mul_zero, intervalIntegral.integral_zero] at hem
  have hP0 : P.eval 0 = 0 := fwdDiffPoly_eval_zero p m
  have hfun : (fun x : ℝ ↦ P.eval (x + 1) - P.eval x) = fun x ↦ p.eval x := funext fun x ↦ by
    simpa [Polynomial.eval_comp] using
      congrArg (Polynomial.eval x) (fwdDiffPoly_comp_X_add_one_sub hp)
  have hdk (r : ℕ) : iteratedDeriv (r - 1) (fun x ↦ P.eval x) 1 -
      iteratedDeriv (r - 1) (fun x ↦ P.eval x) 0 = iteratedDeriv (r - 1) (fun x ↦ p.eval x) 0 := by
    have hsh := congrFun (iteratedDeriv_comp_add_const (r - 1) (fun x ↦ P.eval x) 1) 0
    rw [zero_add] at hsh
    rw [← hsh, ← iteratedDeriv_sub (f := fun x : ℝ ↦ P.eval (x + 1)) (g := fun x ↦ P.eval x)
      (((poly_contDiff P _).comp (contDiff_id.add contDiff_const)).contDiffAt)
      ((poly_contDiff P _).contDiffAt),
      show (fun x ↦ P.eval (x + 1)) - (fun x ↦ P.eval x) = fun x ↦ p.eval x from hfun]
  have hint_P := integral_fwdDiffPoly_eq_neg_sum_endCorrection 0 p m
  rw [neg_zero, sub_zero] at hint_P
  rw [Finset.sum_congr rfl fun r _ ↦ by rw [hdk r], hP0,
    show P.eval 1 = p.eval 0 by simpa [sub_eq_add_neg, hP0] using congrFun hfun 0, sub_zero] at hem
  simp only [endpointErrFunctional, emCoeff, neg_zero, intervalIntegral.integral_same, ← hint_P]
  linarith

private theorem gregorian_euler_maclaurin_split {g : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (α β : ℝ) (hg : ContDiff ℝ (m + 2) g) :
    (∫ u in (-α)..((n : ℝ) + β), g u) - gregorianQuad α β n m 1 g =
      endpointErrFunctional α m g + endpointErrFunctional β m (fun v ↦ g ((n : ℝ) - v)) -
        ((-1 : ℝ) ^ (m + 3) / ((m + 2).factorial : ℝ)) *
          ∫ u in (0 : ℝ)..(n : ℝ), Asymptotics.periodicBernoulli (m + 2) u *
            iteratedDeriv (m + 2) g u := by
  have hem := Asymptotics.trapezoidal_euler_maclaurin_iteratedDeriv (f := g)
    (m := m + 2) (a := (0 : ℤ)) (b := (n : ℤ)) (by omega) (by exact_mod_cast hn) hg
  have htrap : (g ((0 : ℤ) : ℝ) + g ((n : ℤ) : ℝ)) / 2 + ∑ k ∈ Finset.Ioo (0 : ℤ) (n : ℤ),
      g (k : ℝ) = (∑ i ∈ Finset.range (n + 1), g (i : ℝ)) - (g 0 + g (n : ℝ)) / 2 := by
    rw [show Finset.Ioo (0 : ℤ) n = (Finset.Ico 1 n).image Nat.cast from by
        ext k; simp only [Finset.mem_Ioo, Finset.mem_image, Finset.mem_Ico]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k.toNat, by omega, by omega⟩, fun ⟨i, _, hi⟩ ↦ by subst hi; omega⟩,
      Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h), Finset.sum_range_succ,
      Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n)]; simp; ring
  have hbern_symm : ∀ r ∈ Finset.Icc 2 (m + 2), ((-1 : ℝ) ^ r * (_root_.bernoulli r : ℝ) /
      (r.factorial : ℝ)) * (iteratedDeriv (r - 1) g (n : ℝ) - iteratedDeriv (r - 1) g 0) =
      -(emCoeff r * iteratedDeriv (r - 1) g 0) +
        -(emCoeff r * iteratedDeriv (r - 1) (fun v ↦ g ((n : ℝ) - v)) 0) := fun r hr ↦ by
    rw [congrFun (iteratedDeriv_comp_const_sub (r - 1) g n) 0, sub_zero, smul_eq_mul]
    have := (Finset.mem_Icc.mp hr).1
    rcases Nat.even_or_odd r with ⟨k, hk⟩ | hr_odd
    · rw [Odd.neg_one_pow (⟨k - 1, by omega⟩ : Odd (r - 1)), emCoeff]; ring
    · rw [emCoeff, bernoulli_eq_zero_of_odd hr_odd (by omega)]; simp
  rw [htrap, Int.cast_zero, Int.cast_natCast, Finset.sum_congr rfl hbern_symm,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib] at hem
  rw [interval_split_three hg.continuous (-α) 0 (n : ℝ) ((n : ℝ) + β),
    show ∫ u in (n : ℝ)..((n : ℝ) + β), g u = ∫ v in (-β)..0, g ((n : ℝ) - v) by simp]
  simp only [endpointErrFunctional, gregorianQuad_def, genQuad_def,
    one_mul, mul_one, sub_zero] at hem ⊢; linarith

private theorem endpointErrFunctional_poly (γ : ℝ) (m : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ m) :
    endpointErrFunctional γ m (fun u ↦ p.eval u) = 0 := by
  have hsplit := gregorian_euler_maclaurin_split (n := 1) le_rfl m γ 0 (poly_contDiff p (m + 2))
  have hp_ref : (p.comp (1 - Polynomial.X)).natDegree ≤ m := comp_linear_natDegree_le hp
    ((Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le))
  simp_rw [iteratedDeriv_poly_eq_zero (by omega : p.natDegree < m + 2), mul_zero,
    intervalIntegral.integral_zero] at hsplit
  rw [gregorianQuad_poly_exact_one γ 0 1 m hp, sub_self,
    show (fun v : ℝ ↦ p.eval ((1 : ℕ) - v)) = fun v ↦ (p.comp (1 - Polynomial.X)).eval v from
      funext fun v ↦ by simp [Polynomial.eval_comp],
    endpointErrFunctional_zero_poly hp_ref] at hsplit; linarith

private theorem abs_endpointErrFunctional_le {ψ : ℝ → ℝ} (γ : ℝ) (m : ℕ)
    (hψ : ContDiff ℝ (m + 1) ψ) {a b M : ℝ} (ha : a ≤ min (-γ) 0) (hb : max (-γ) m ≤ b)
    (hM : ∀ u ∈ Set.Icc a b, |iteratedDeriv (m + 1) ψ u| ≤ M) :
    |endpointErrFunctional γ m ψ| ≤ endpointErrConst γ m * M := by
  let P := taylorPolyAtZero ψ m; let R : ℝ → ℝ := fun u ↦ ψ u - P.eval u
  have hP_cd : ContDiff ℝ (m + 1) (fun u ↦ P.eval u) := poly_contDiff P (m + 1)
  have h0 : (0 : ℝ) ∈ Set.Icc a b :=
    ⟨ha.trans (min_le_right _ _), (le_max_of_le_right (Nat.cast_nonneg m)).trans hb⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 h0)
  have hR (u) (hu : u ∈ Set.Icc a b) : |R u| ≤ M / ((m + 1).factorial : ℝ) * |u| ^ (m + 1) :=
    abs_sub_taylorPolyAtZero_le hψ hu h0.1 h0.2 hM
  have hR_deriv : ∀ r ∈ Finset.Icc 2 (m + 2), iteratedDeriv (r - 1) R 0 =
      if r = m + 2 then iteratedDeriv (m + 1) ψ 0 else 0 := fun r hr ↦ by
    have hle : ((r - 1 : ℕ) : WithTop ℕ∞) ≤ m + 1 := by
      have := (Finset.mem_Icc.mp hr).2; exact_mod_cast (by omega : r - 1 ≤ m + 1)
    rw [show R = ψ - fun u ↦ P.eval u from rfl, iteratedDeriv_sub (hψ.contDiffAt.of_le hle)
        (hP_cd.contDiffAt.of_le hle), iteratedDeriv_poly_eval_eq,
      ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul]
    split_ifs with hrm2
    · subst hrm2; rw [show m + 2 - 1 = m + 1 by omega, Polynomial.coeff_eq_zero_of_natDegree_lt
        (Nat.lt_succ_of_le (taylorPolyAtZero_natDegree_le ψ m)), mul_zero, sub_zero]
    · simp only [P, taylorPolyAtZero, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
        Finset.sum_ite_eq, Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hr).2; omega :
          r - 1 < m + 1), ↓reduceIte]
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - 1))), sub_self]
  have hint_R : |∫ u in (-γ)..0, R u| ≤ (|γ| ^ (m + 2) / ((m + 1).factorial : ℝ)) * M :=
    (abs_integral_const_bound R (-γ) 0 (M / ((m + 1).factorial : ℝ) * |γ| ^ (m + 1)) fun u hu ↦ by
      have hu_abs : |u| ≤ |γ| := by
        simpa using abs_le_max_mul_of_mem_uIcc (-γ) 0 1 u (by simpa using hu)
      exact (hR u (Set.uIcc_subset_Icc ⟨ha.trans (min_le_left _ _), (le_max_left _ _).trans hb⟩
        h0 hu)).trans (by gcongr)).trans_eq (by rw [sub_neg_eq_add, zero_add, pow_succ |γ|]; ring)
  have hsum_R : |∑ i ∈ Finset.range (m + 1), endCorrection γ m i * R (i : ℝ)| ≤
      ((∑ i ∈ Finset.range (m + 1), |endCorrection γ m i| * (i : ℝ) ^ (m + 1)) /
        ((m + 1).factorial : ℝ)) * M :=
    (abs_sum_mul_pow_le _ (endCorrection γ m) (Nat.cast : ℕ → ℝ) R (M / ((m + 1).factorial : ℝ))
      (m + 1) fun i hi ↦ hR (i : ℝ) ⟨ha.trans ((min_le_right _ _).trans (Nat.cast_nonneg i)),
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).trans
          ((le_max_right _ _).trans hb)⟩).trans_eq
      (by simp_rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]; ring)
  have hbern_R : |∑ r ∈ Finset.Icc 2 (m + 2), emCoeff r * iteratedDeriv (r - 1) R 0| ≤
      (|(_root_.bernoulli (m + 2) : ℝ)| / ((m + 2).factorial : ℝ)) * M := by
    have hm2 : m + 2 ∈ Finset.Icc 2 (m + 2) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    rw [Finset.sum_eq_single (m + 2) (fun r hr hne ↦ by rw [hR_deriv r hr,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]) (fun h ↦ absurd hm2 h),
      hR_deriv (m + 2) hm2, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), emCoeff, abs_mul, abs_div,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity : (0 : ℝ) < ((m + 2).factorial : ℝ))]
    gcongr; exact hM 0 h0
  have hs : endpointErrFunctional γ m R = endpointErrFunctional γ m ψ := by
    have := endpointErrFunctional_sub γ m hψ hP_cd
    rwa [endpointErrFunctional_poly γ m (taylorPolyAtZero_natDegree_le ψ m), sub_zero] at this
  rw [← hs, endpointErrFunctional,
    show R 0 = 0 by simp [R, P, taylorPolyAtZero_eval_zero], mul_zero, sub_zero]
  refine ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
    ((add_le_add (add_le_add hint_R hsum_R) hbern_R).trans_eq (by rw [endpointErrConst_def]; ring))

/-- **Uniform-in-`n` $C^{m+2}$ error bound (§1, §3)**: for `h > 0`, `1 ≤ n`, `(n : ℝ) * h ≤ L`,
and `f ∈ C^{m+2}` with `|f^{(m+1)}| ≤ M₁`, `|f^{(m+2)}| ≤ M₂` on `[gregorianMin, gregorianMax]`,
the error is at most `((endpointErrConst α m + endpointErrConst β m) * M₁ +
uniformInteriorConst m * L * M₂) * h ^ (m + 2)`. -/
theorem abs_integral_sub_gregorianQuad_le_uniform {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (α β : ℝ) {h L M₁ M₂ : ℝ} (hh : 0 < h) (hnL : (n : ℝ) * h ≤ L) (hf : ContDiff ℝ (m + 2) f)
    (hM₁ : ∀ t ∈ Set.Icc (gregorianMin α β n m h) (gregorianMax α β n m h),
      |iteratedDeriv (m + 1) f t| ≤ M₁)
    (hM₂ : ∀ t ∈ Set.Icc (gregorianMin α β n m h) (gregorianMax α β n m h),
      |iteratedDeriv (m + 2) f t| ≤ M₂) :
    |(∫ t in (-α * h)..(((n : ℝ) + β) * h), f t) - gregorianQuad α β n m h f| ≤
      ((endpointErrConst α m + endpointErrConst β m) * M₁ +
        uniformInteriorConst m * L * M₂) * h ^ (m + 2) := by
  let g : ℝ → ℝ := fun u ↦ f (u * h)
  have hg_cd : ContDiff ℝ (m + 2) g := hf.comp (contDiff_id.mul contDiff_const)
  have hg_cd1 : ContDiff ℝ (m + 1) g := hg_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))
  have hg_scale {k : ℕ} (hk : k ≤ m + 2) (u : ℝ) :
      iteratedDeriv k g u = h ^ k * iteratedDeriv k f (u * h) := by
    simpa [g, mul_comm] using
      congrFun (iteratedDeriv_comp_const_mul (n := k) (hf.of_le (by exact_mod_cast hk)) h) u
  have hint_scale : ∫ t in (-α * h)..(((n : ℝ) + β) * h), f t =
      h * ∫ u in (-α)..((n : ℝ) + β), g u := by
    have hc := intervalIntegral.integral_comp_mul_right f hh.ne' (a := -α) (b := (n : ℝ) + β)
    rw [smul_eq_mul] at hc; rw [hc, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
  let A := gregorianMin α β n m h / h; let B := gregorianMax α β n m h / h
  obtain ⟨hl_mem, hr_mem, hlo_mem, hhi_mem⟩ := gregorian_endpoints_mem α β n m h
  have hIcc {u} (hu : u ∈ Set.Icc A B) : u * h ∈ Set.Icc (gregorianMin α β n m h)
      (gregorianMax α β n m h) := ⟨(div_le_iff₀ hh).mp hu.1, (le_div_iff₀ hh).mp hu.2⟩
  have hA_le : A ≤ min (-α) 0 := le_min ((div_le_iff₀ hh).mpr hl_mem.1)
    ((div_le_iff₀ hh).mpr ((zero_mem_Icc_gregorian α β n m h).1.trans_eq (zero_mul h).symm))
  have hB_ge {k : ℕ} (hk : (k : ℤ) ≤ max (n : ℤ) m) : (k : ℝ) ≤ B :=
    (le_div_iff₀ hh).mpr ((mul_le_mul_of_nonneg_right (Int.cast_le.mpr hk) hh.le).trans hhi_mem.2)
  have hM₁_left (u) (hu : u ∈ Set.Icc A B) : |iteratedDeriv (m + 1) g u| ≤ h ^ (m + 1) * M₁ := by
    rw [hg_scale (by omega), abs_mul, abs_pow, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left (hM₁ (u * h) (hIcc hu)) (by positivity)
  have hleft := abs_endpointErrFunctional_le α m hg_cd1 hA_le
    (max_le ((le_div_iff₀ hh).mpr hl_mem.2) (hB_ge (le_max_right _ _))) hM₁_left
  let g_rev : ℝ → ℝ := fun v ↦ g ((n : ℝ) - v)
  have hg_rev_cd : ContDiff ℝ (m + 1) g_rev := hg_cd1.comp (contDiff_const.sub contDiff_id)
  have hA'_le_right : (n : ℝ) - B ≤ min (-β) 0 := by
    have := (le_div_iff₀ hh).mpr hr_mem.2; have := hB_ge (le_max_left _ _)
    exact le_min (by linarith) (by linarith)
  have hB'_ge_right : max (-β) m ≤ (n : ℝ) - A := by
    have := (div_le_iff₀ hh).mpr hr_mem.1; have := (div_le_iff₀ hh).mpr (hlo_mem.1.trans
      (mul_le_mul_of_nonneg_right (by simp [Int.cast_sub] :
        ((min 0 ((n : ℤ) - m) : ℤ) : ℝ) ≤ (n : ℝ) - m) hh.le))
    exact max_le (by linarith) (by linarith)
  have hright := abs_endpointErrFunctional_le β m hg_rev_cd hA'_le_right hB'_ge_right fun v hv ↦ by
    rw [show g_rev = fun u ↦ g ((n : ℝ) - u) from rfl,
      congrFun (iteratedDeriv_comp_const_sub (m + 1) g (n : ℝ)) v, smul_eq_mul, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul]
    exact hM₁_left ((n : ℝ) - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hrem : |((-1 : ℝ) ^ (m + 3) / ((m + 2).factorial : ℝ)) * ∫ u in (0 : ℝ)..(n : ℝ),
      Asymptotics.periodicBernoulli (m + 2) u * iteratedDeriv (m + 2) g u| ≤
      uniformInteriorConst m * ((n : ℝ) * h ^ (m + 2) * M₂) := by
    have hnorm := (abs_integral_const_bound (fun u ↦ Asymptotics.periodicBernoulli (m + 2) u *
        iteratedDeriv (m + 2) g u) 0 (n : ℝ) (Asymptotics.bernoulliPolyBound (m + 2) *
        (h ^ (m + 2) * M₂)) fun u hu ↦ by
      rw [Set.uIcc_of_le (Nat.cast_nonneg n)] at hu
      rw [abs_mul, hg_scale le_rfl, abs_mul, abs_pow, abs_of_pos hh]
      exact mul_le_mul (Asymptotics.abs_periodicBernoulli_le_bernoulliPolyBound (m + 2) u)
        (mul_le_mul_of_nonneg_left (hM₂ (u * h) (hIcc ⟨(hA_le.trans (min_le_right _ _)).trans
          hu.1, hu.2.trans (hB_ge (le_max_left _ _))⟩)) (by positivity))
        (by positivity) (Asymptotics.bernoulliPolyBound_nonneg _)).trans_eq
      (by rw [sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)])
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < ((m + 2).factorial : ℝ))]
    exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq
      (by rw [uniformInteriorConst_def]; ring)
  rw [hint_scale, show gregorianQuad α β n m h f = h * gregorianQuad α β n m 1 g by
      simp only [gregorianQuad_def, genQuad_def, g, mul_one]; ring,
    ← mul_sub, abs_mul, abs_of_pos hh, gregorian_euler_maclaurin_split hn m α β hg_cd]
  refine (mul_le_mul_of_nonneg_left (((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    ).trans (add_le_add (add_le_add hleft hright) hrem)) hh.le).trans ((le_of_eq (by
      rw [pow_succ' h (m + 1)]; ring)).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnL
        (div_nonneg (Asymptotics.bernoulliPolyBound_nonneg _) (Nat.cast_nonneg _)))
        ((abs_nonneg _).trans (hM₂ 0 (zero_mem_Icc_gregorian α β n m h))))) (pow_nonneg hh.le _)))

private theorem gregorian_uniform_hull_subset {α β : ℝ} (n m : ℕ) {h L : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) (hnL : (n : ℝ) * h ≤ L) :
    let R : ℝ := max (max |α| |β|) m
    Set.Icc (gregorianMin α β n m h) (gregorianMax α β n m h) ⊆ Set.Icc (-R) (L + R) := by
  intro R; have hL0 : 0 ≤ L := (mul_nonneg (Nat.cast_nonneg n) hh.le).trans hnL
  have hR0 : 0 ≤ R := le_max_of_le_right (Nat.cast_nonneg _)
  have hmul {x : ℝ} (hx : |x| ≤ R) : |x * h| ≤ R := (abs_mul _ _).le.trans
    (by rw [abs_of_pos hh]; exact (mul_le_of_le_one_right (abs_nonneg _) hh1).trans hx)
  have ha := abs_le.mp (hmul (by rw [abs_neg]; exact le_max_of_le_left (le_max_left _ _)))
  have hb := abs_le.mp (hmul (le_max_of_le_left (le_max_right _ _)))
  have hmin := abs_le.mp (hmul ((abs_min_zero_sub_le n m).trans (le_max_right _ _)))
  have hmax : ((max (n : ℤ) m : ℤ) : ℝ) * h ≤ L + R := by
    have h1 := mul_le_mul_of_nonneg_right (max_natCast_le_max n m) hh.le
    rcases le_total (n : ℝ) m with hnm | hnm
    · rw [max_eq_right hnm] at h1
      exact h1.trans ((mul_le_of_le_one_right (Nat.cast_nonneg _) hh1).trans
        (by linarith [le_max_right (max |α| |β|) m]))
    · rw [max_eq_left hnm] at h1; linarith
  exact gregorian_Icc_subset ⟨ha.1, ha.2.trans (le_add_of_nonneg_left hL0)⟩
    ⟨by rw [add_mul]; linarith [mul_nonneg (Nat.cast_nonneg n) hh.le, hb.1],
      by rw [add_mul]; exact add_le_add hnL hb.2⟩ ⟨hmin.1, hmin.2.trans
    (le_add_of_nonneg_left hL0)⟩ ⟨(neg_nonpos.mpr hR0).trans (mul_nonneg (Int.cast_nonneg_iff.mpr
      (le_max_of_le_left (Int.natCast_nonneg n))) hh.le), hmax⟩

/-- **Composite fixed-length `O(h^{m+2})` convergence as `h → 0+` (`n(h) * h ≤ L`)**:
uniformly for any step-indexed family `n : ℝ → ℕ` with `1 ≤ n h` and `(n h : ℝ) * h ≤ L`. -/
theorem integral_sub_gregorianQuad_isBigO_within {f : ℝ → ℝ} (α β : ℝ) (m : ℕ) (L : ℝ)
    (hf : ContDiff ℝ (m + 2) f) (n : ℝ → ℕ)
    (hn : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0), 1 ≤ n h ∧ (n h : ℝ) * h ≤ L) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun h ↦ (∫ t in (-α * h)..(((n h : ℝ) + β) * h), f t) -
        gregorianQuad α β (n h) m h f)
      (fun h ↦ h ^ (m + 2)) := by
  let R := max (max |α| |β|) m
  obtain ⟨M₁, _, hM₁⟩ := compact_deriv_bound hf (m + 1) (by exact_mod_cast Nat.le_succ _) (-R) (L+R)
  obtain ⟨M₂, _, hM₂⟩ := compact_deriv_bound hf (m + 2) le_rfl (-R) (L + R)
  refine Asymptotics.IsBigO.of_bound ((endpointErrConst α m + endpointErrConst β m) * M₁ +
    uniformInteriorConst m * max L 0 * M₂) ?_
  filter_upwards [hn, Ioo_mem_nhdsGT zero_lt_one] with h ⟨hn1, hnL⟩ ⟨hh0, hh1⟩
  simpa [Real.norm_eq_abs, abs_pow, abs_of_pos hh0] using
    abs_integral_sub_gregorianQuad_le_uniform hn1 m α β hh0 (hnL.trans (le_max_left L 0)) hf
      (fun t ht ↦ hM₁ t (gregorian_uniform_hull_subset (n h) m hh0 hh1.le hnL ht))
      (fun t ht ↦ hM₂ t (gregorian_uniform_hull_subset (n h) m hh0 hh1.le hnL ht))

/-- **Fixed-interval `[0, L]` composite `O(h^{m+2})` corollary as `n → ∞`**: with step
`h n = L / (n + α + β)` and shifted nodes `(i + α) * h n`, the quadrature error on `∫_0^L f(t) dt`
is `O((h n) ^ (m + 2))`. -/
theorem integral_fixed_sub_gregorianQuad_isBigO_atTop {f : ℝ → ℝ} (α β : ℝ) (m : ℕ) {L : ℝ}
    (hL : 0 < L) (hf : ContDiff ℝ (m + 2) f) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ (∫ t in (0 : ℝ)..L, f t) - gregorianQuad α β n m (L / ((n : ℝ) + α + β))
        (fun t ↦ f (t + α * (L / ((n : ℝ) + α + β)))))
      (fun n : ℕ ↦ (L / ((n : ℝ) + α + β)) ^ (m + 2)) := by
  let N₀ := 2 * Nat.ceil (|α + β| + L) + 2; let R := max (max |α| |β|) m + |α| + 1
  obtain ⟨M₁, _, hM₁⟩ :=
    compact_deriv_bound hf (m + 1) (by exact_mod_cast Nat.le_succ _) (-R) (2 * L + R)
  obtain ⟨M₂, _, hM₂⟩ := compact_deriv_bound hf (m + 2) le_rfl (-R) (2 * L + R)
  refine Asymptotics.IsBigO.of_bound ((endpointErrConst α m + endpointErrConst β m) * M₁ +
    uniformInteriorConst m * (2 * L) * M₂) ?_
  rw [Filter.eventually_atTop]; refine ⟨N₀, fun n hn ↦ ?_⟩
  let h := L / ((n : ℝ) + α + β)
  have hN₀ : 2 * (|α + β| + L) + 2 ≤ (n : ℝ) := by
    have hn' : (N₀ : ℝ) ≤ n := Nat.cast_le.mpr hn
    have := Nat.le_ceil (|α + β| + L); dsimp [N₀] at hn'; push_cast at hn'; linarith
  have hden : 0 < (n : ℝ) + α + β := by linarith [neg_le_abs (α + β), abs_nonneg (α + β)]
  have hh0 : 0 < h := div_pos hL hden
  have hh1 : h ≤ 1 := by rw [div_le_one hden]; linarith [neg_le_abs (α + β), abs_nonneg (α + β)]
  have hnL : (n : ℝ) * h ≤ 2 * L := by
    dsimp [h]; rw [← mul_div_assoc, div_le_iff₀ hden]; nlinarith [neg_le_abs (α + β)]
  have hint : ∫ t in (0 : ℝ)..L, f t = ∫ t in (-α * h)..(((n : ℝ) + β) * h), f (t + α * h) := by
    simp [show ((n : ℝ) + β) * h + α * h = L by dsimp [h]; field_simp [hden.ne']; ring]
  have hsh : ∀ t ∈ Set.Icc (gregorianMin α β n m h) (gregorianMax α β n m h),
      t + α * h ∈ Set.Icc (-R) (2 * L + R) := fun t ht ↦ by
    have ht1 := gregorian_uniform_hull_subset n m hh0 hh1 hnL ht
    have hα : |α * h| ≤ |α| := (abs_mul α h).le.trans
      (by rw [abs_of_pos hh0]; exact mul_le_of_le_one_right (abs_nonneg _) hh1)
    dsimp [R]; exact ⟨by linarith [(abs_le.mp hα).1, ht1.1], by linarith [(abs_le.mp hα).2, ht1.2]⟩
  have hbound := abs_integral_sub_gregorianQuad_le_uniform (f := fun t ↦ f (t + α * h))
    (n := n) (by omega) m α β hh0 hnL (hf.comp (contDiff_id.add contDiff_const))
    (fun t ht ↦ by rw [iteratedDeriv_comp_add_const]; exact hM₁ (t + α * h) (hsh t ht))
    (fun t ht ↦ by rw [iteratedDeriv_comp_add_const]; exact hM₂ (t + α * h) (hsh t ht))
  rw [← hint] at hbound; rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hh0]

/-! ### Half-Integer Odd-`m` Superconvergence & Negative-Integer Terminal-Zero (§4.2) -/

/-- **Half-integer vanishing (`midpoint.tex`, lines 823–833)**: for every `r : ℕ`, the forward
difference coefficient `diffCoeff (-(r : ℝ) - 1 / 2) (2 * r + 2)` vanishes identically. -/
theorem diffCoeff_half_int_vanish (r : ℕ) : diffCoeff (-(r : ℝ) - 1 / 2) (2 * r + 2) = 0 := by
  rw [diffCoeff_eq_integral_choosePoly, show -(-(r : ℝ) - 1 / 2) = (r : ℝ) + 1 - 1 / 2 by ring,
    show 1 - (-(r : ℝ) - 1 / 2) = (r : ℝ) + 1 + 1 / 2 by ring]
  let g : ℝ → ℝ := fun v ↦ (Quadrature.choosePoly ℝ (2 * r + 3)).eval ((r : ℝ) + 1 + v)
  have hsh : ∫ u in ((r : ℝ) + 1 - 1 / 2)..((r : ℝ) + 1 + 1 / 2),
      (Quadrature.choosePoly ℝ (2 * r + 3)).eval u = ∫ v in (-(1 / 2 : ℝ))..(1 / 2), g v := by
    rw [show (r : ℝ) + 1 - 1 / 2 = (r : ℝ) + 1 + -(1 / 2 : ℝ) by ring,
      show (r : ℝ) + 1 + 1 / 2 = (r : ℝ) + 1 + (1 / 2 : ℝ) by ring,
      ← intervalIntegral.integral_comp_add_left
        (fun u ↦ (Quadrature.choosePoly ℝ (2 * r + 3)).eval u) ((r : ℝ) + 1)]
  have hodd (v : ℝ) : g (-v) = -g v := by
    simp only [g, Quadrature.choosePoly_apply, descPochhammer_eval_eq_prod_range]
    rw [← Finset.prod_range_reflect (fun j ↦ (r : ℝ) + 1 + -v - (j : ℝ)) (2 * r + 3),
      Finset.prod_congr rfl fun j hj ↦ show (r : ℝ) + 1 + -v - ((2 * r + 3 - 1 - j : ℕ) : ℝ) =
        -(((r : ℝ) + 1 + v - (j : ℝ))) from by
          rw [show 2 * r + 3 - 1 - j = 2 * r + 2 - j by omega,
            Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]; push_cast; ring,
      Finset.prod_neg, Finset.card_range, Odd.neg_one_pow ⟨r + 1, by omega⟩, neg_one_mul, neg_div]
  have href := intervalIntegral.integral_comp_neg g (a := -(1 / 2 : ℝ)) (b := 1 / 2)
  rw [neg_neg] at href; simp_rw [hodd, intervalIntegral.integral_neg] at href; rw [hsh]; linarith

/-- For `α = -r - 1/2`, the degree `2r + 2` endpoint corrections equal the degree `2r + 1` ones. -/
theorem endCorrection_half_int_succ (r i : ℕ) :
    endCorrection (-(r : ℝ) - 1 / 2) (2 * r + 2) i =
      endCorrection (-(r : ℝ) - 1 / 2) (2 * r + 1) i := by
  rcases lt_trichotomy i (2 * r + 2) with hi1 | rfl | hi3
  · rw [endCorrection_of_le _ hi1.le, endCorrection_of_le _ (by omega : i ≤ 2 * r + 1),
      Finset.sum_Icc_succ_top (by omega : i ≤ 2 * r + 2),
      diffCoeff_half_int_vanish, mul_zero, add_zero]
  · rw [endCorrection_of_le _ le_rfl, endCorrection_of_gt _ (by omega),
      Finset.Icc_self, Finset.sum_singleton, diffCoeff_half_int_vanish, mul_zero]
  · rw [endCorrection_of_gt _ hi3, endCorrection_of_gt _ (by omega)]

/-- For `α = β = -r - 1/2`, the odd-`m` rule (`m = 2r + 1`) coincides with `m = 2r + 2`. -/
theorem gregorianQuad_half_int_eq_succ (r n : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    gregorianQuad (-(r : ℝ) - 1 / 2) (-(r : ℝ) - 1 / 2) n (2 * r + 1) h f =
      gregorianQuad (-(r : ℝ) - 1 / 2) (-(r : ℝ) - 1 / 2) n (2 * r + 2) h f := by
  have hsum (g : ℝ → ℝ) : ∑ i ∈ Finset.range (2 * r + 3),
      endCorrection (-(r : ℝ) - 1 / 2) (2 * r + 2) i * g i =
      ∑ i ∈ Finset.range (2 * r + 2), endCorrection (-(r : ℝ) - 1 / 2) (2 * r + 1) i * g i := by
    simp_rw [endCorrection_half_int_succ]
    rw [Finset.sum_range_succ, endCorrection_of_gt _ (by omega), zero_mul, add_zero]
  simp only [gregorianQuad_def, genQuad_def, show 2 * r + 2 + 1 = 2 * r + 3 by omega,
    show 2 * r + 1 + 1 = 2 * r + 2 by omega]
  rw [hsum (fun i ↦ f ((i : ℝ) * h)), hsum (fun i ↦ f (((n : ℝ) - (i : ℝ)) * h))]

/-- **Half-integer odd-`m` superconvergence exactness (§4.2, lines 823–833)**: for `m = 2r + 1`
and `α = β = -r - 1/2`, the rule is exact for all polynomials of degree up to `m + 2 = 2r + 3`. -/
theorem gregorianQuad_half_int_odd_poly_exact (r n : ℕ) (h : ℝ) {p : ℝ[X]}
    (hp : p.natDegree ≤ (2 * r + 1) + 2) :
    gregorianQuad (-(r : ℝ) - 1 / 2) (-(r : ℝ) - 1 / 2) n (2 * r + 1) h (fun t ↦ p.eval t) =
      ∫ t in (-(-(r : ℝ) - 1 / 2) * h)..(((n : ℝ) + (-(r : ℝ) - 1 / 2)) * h), p.eval t := by
  rw [gregorianQuad_half_int_eq_succ]
  exact gregorianQuad_symm_even_poly_exact (-(r : ℝ) - 1 / 2) n ⟨r + 1, by omega⟩ h (by omega)

/-- **Half-integer odd-`m` fixed-`n` $O(h^{m+3})$ convergence**: for `m = 2r + 1`,
`α = β = -r - 1/2`, and `f ∈ C^{m+2}`, the error is `O(h ^ (m + 3))` as `h → 0`. -/
theorem integral_sub_gregorianQuad_half_int_odd_isBigO {f : ℝ → ℝ} (r n : ℕ)
    (hf : ContDiff ℝ ((2 * r + 1 : ℕ) + 2) f) :
    Asymptotics.IsBigO (nhds (0 : ℝ))
      (fun h ↦ (∫ t in (-(-(r : ℝ) - 1 / 2) * h)..(((n : ℝ) + (-(r : ℝ) - 1 / 2)) * h), f t) -
        gregorianQuad (-(r : ℝ) - 1 / 2) (-(r : ℝ) - 1 / 2) n (2 * r + 1) h f)
      (fun h ↦ h ^ ((2 * r + 1) + 3)) := by
  simp_rw [gregorianQuad_half_int_eq_succ, show (2 * r + 1) + 3 = (2 * r + 2) + 2 by omega]
  exact integral_sub_gregorianQuad_isBigO _ _ n (2 * r + 2)
    (hf.of_le (by exact_mod_cast (by omega : (2 * r + 2) + 1 ≤ (2 * r + 1) + 2)))

/-- **Half-integer odd-`m` uniform-in-`n` $O(h^{m+3})$ error bound**: for `m = 2r + 1`,
`α = β = -r - 1/2`, `h > 0`, `1 ≤ n`, `(n : ℝ) * h ≤ L`, and `f ∈ C^{m+3}`, the error satisfies an
explicit `(C₁ * M₁ + C₂ * L * M₂) * h ^ (m + 3)` bound independent of `n`. -/
theorem abs_integral_sub_gregorianQuad_half_int_odd_le_uniform {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (r : ℕ) {h L M₁ M₂ : ℝ} (hh : 0 < h) (hnL : (n : ℝ) * h ≤ L)
    (hf : ContDiff ℝ ((2 * r + 1 : ℕ) + 3) f)
    (hM₁ : ∀ t ∈ Set.Icc (gregorianMin (-(r : ℝ) - 1 / 2) (-(r : ℝ) - 1 / 2) n (2 * r + 2) h)
        (gregorianMax (-(r : ℝ) - 1 / 2) (-(r : ℝ) - 1 / 2) n (2 * r + 2) h),
      |iteratedDeriv ((2 * r + 1) + 2) f t| ≤ M₁)
    (hM₂ : ∀ t ∈ Set.Icc (gregorianMin (-(r : ℝ) - 1 / 2) (-(r : ℝ) - 1 / 2) n (2 * r + 2) h)
        (gregorianMax (-(r : ℝ) - 1 / 2) (-(r : ℝ) - 1 / 2) n (2 * r + 2) h),
      |iteratedDeriv ((2 * r + 1) + 3) f t| ≤ M₂) :
    |(∫ t in (-(-(r : ℝ) - 1 / 2) * h)..(((n : ℝ) + (-(r : ℝ) - 1 / 2)) * h), f t) -
        gregorianQuad (-(r : ℝ) - 1 / 2) (-(r : ℝ) - 1 / 2) n (2 * r + 1) h f| ≤
      (2 * endpointErrConst (-(r : ℝ) - 1 / 2) (2 * r + 2) * M₁ +
        uniformInteriorConst (2 * r + 2) * L * M₂) * h ^ ((2 * r + 1) + 3) := by
  rw [gregorianQuad_half_int_eq_succ, show (2 * r + 1) + 3 = (2 * r + 2) + 2 by omega]
  exact (abs_integral_sub_gregorianQuad_le_uniform hn (2 * r + 2) _ _ hh hnL
    (hf.of_le (by exact_mod_cast (by omega : (2 * r + 2) + 2 ≤ (2 * r + 1) + 3)))
    (by simpa only [show (2 * r + 2) + 1 = (2 * r + 1) + 2 by omega] using hM₁)
    (by simpa only [show (2 * r + 2) + 2 = (2 * r + 1) + 3 by omega] using hM₂)).trans_eq
    (by ring)

/-- **Half-integer odd-`m` composite fixed-length $O(h^{m+3})$ convergence as `h → 0+`**:
for `m = 2r + 1`, `α = β = -r - 1/2`, `f ∈ C^{m+3}`, and `1 ≤ n h`, `(n h : ℝ) * h ≤ L`. -/
theorem integral_sub_gregorianQuad_half_int_odd_isBigO_within {f : ℝ → ℝ} (r : ℕ) (L : ℝ)
    (hf : ContDiff ℝ ((2 * r + 1 : ℕ) + 3) f) (n : ℝ → ℕ)
    (hn : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0), 1 ≤ n h ∧ (n h : ℝ) * h ≤ L) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun h ↦ (∫ t in (-(-(r : ℝ) - 1 / 2) * h)..(((n h : ℝ) + (-(r : ℝ) - 1 / 2)) * h), f t) -
        gregorianQuad (-(r : ℝ) - 1 / 2) (-(r : ℝ) - 1 / 2) (n h) (2 * r + 1) h f)
      (fun h ↦ h ^ ((2 * r + 1) + 3)) := by
  simp_rw [gregorianQuad_half_int_eq_succ, show (2 * r + 1) + 3 = (2 * r + 2) + 2 by omega]
  exact integral_sub_gregorianQuad_isBigO_within _ _ (2 * r + 2) L
    (hf.of_le (by exact_mod_cast (by omega : (2 * r + 2) + 2 ≤ (2 * r + 1) + 3))) n hn

/-- **Negative-integer antisymmetry (`midpoint.tex`, lines 682–685, 711–713, 829–833)**:
at `α = -r` and `m = 2r`, the endpoint corrections satisfy `c_j + c_{2r - j} = -1` for `j ≤ 2r`. -/
theorem endCorrection_neg_int_symm (r : ℕ) {j : ℕ} (hj : j ≤ 2 * r) :
    endCorrection (-(r : ℝ)) (2 * r) j + endCorrection (-(r : ℝ)) (2 * r) (2 * r - j) = -1 := by
  let ξ : Fin (2 * r + 1) → ℝ := fun i ↦ (i.1 : ℝ)
  have hξ : Function.Injective ξ := fun _ _ heq ↦ Fin.ext (Nat.cast_injective heq)
  let jFin : Fin (2 * r + 1) := ⟨j, by omega⟩; let p := Lagrange.basis Finset.univ ξ jFin
  have hexact := gregorianQuad_poly_exact (-(r : ℝ)) (-(r : ℝ)) (2 * r) (2 * r) 1
    (Polynomial.natDegree_le_of_degree_le
      ((Lagrange.degree_basis hξ.injOn (Finset.mem_univ jFin)).le.trans (by simp)))
  rw [show -(-(r : ℝ)) * 1 = r by ring, show (((2 * r : ℕ) : ℝ) + -(r : ℝ)) * 1 = r by
    push_cast; ring, intervalIntegral.integral_same, gregorianQuad_def, genQuad_def] at hexact
  have hp_ev (i : ℕ) (hi : i ≤ 2 * r) : p.eval (i : ℝ) = if i = j then 1 else 0 := by
    change p.eval (ξ ⟨i, by omega⟩) = if i = j then 1 else 0; split_ifs with hij
    · subst hij; exact Lagrange.eval_basis_self hξ.injOn (Finset.mem_univ jFin)
    · exact Lagrange.eval_basis_of_ne (fun h ↦ hij (congrArg Fin.val h).symm) (Finset.mem_univ _)
  have hsum_ev (w : ℕ → ℝ) : ∑ i ∈ Finset.range (2 * r + 1), w i * p.eval ((i : ℝ) * 1) = w j :=
    (Finset.sum_congr rfl fun i hi ↦ by
      rw [mul_one, hp_ev i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]).trans
      (by simp [Finset.mem_range.mpr (by omega : j < 2 * r + 1)])
  have h3 : ∑ i ∈ Finset.range (2 * r + 1), endCorrection (-(r : ℝ)) (2 * r) i * p.eval
      ((((2 * r : ℕ) : ℝ) - (i : ℝ)) * 1) = endCorrection (-(r : ℝ)) (2 * r) (2 * r - j) :=
    (Finset.sum_congr rfl fun i hi ↦ by
      have hi_le : i ≤ 2 * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_one, ← Nat.cast_sub hi_le, hp_ev (2 * r - i) (by omega),
        show (if 2 * r - i = j then (1 : ℝ) else 0) = if i = 2 * r - j then 1 else 0 from by
          split_ifs <;> first | rfl | omega]).trans (by simp)
  rw [one_mul, one_mul, one_mul, show ∑ i ∈ Finset.range (2 * r + 1), p.eval ((i : ℝ) * 1) = 1
    from by simpa using hsum_ev (fun _ ↦ 1), hsum_ev _, h3] at hexact; linarith

/-- **Negative-integer middle correction (`midpoint.tex`, lines 669, 829–833)**: at `α = -r` and
`m = 2r`, `endCorrection (-r) (2 * r) r = -1 / 2`. -/
theorem endCorrection_neg_int_middle (r : ℕ) : endCorrection (-(r : ℝ)) (2 * r) r = -1 / 2 := by
  have h := endCorrection_neg_int_symm r (show r ≤ 2 * r by omega)
  rw [show 2 * r - r = r by omega] at h; linarith

/-- **Negative-integer terminal-zero theorem (`midpoint.tex`, lines 680–685, 829–833)**:
for `α = β = -r`, `m = 2r`, and `4 * r + 1 ≤ n`, the Gregorian weight at `j = r` is `1 / 2`. -/
theorem gregorianWeight_neg_int_trap_zero (r : ℕ) {n : ℕ} (hn : 4 * r + 1 ≤ n) :
    gregorianWeight (-(r : ℝ)) (-(r : ℝ)) n (2 * r) r = 1 / 2 := by
  rw [gregorianWeight_def, genQuadWeight_def]; split_ifs <;> try omega
  rw [Int.toNat_natCast, endCorrection_neg_int_middle]; ring

end Papers.arxiv_2512_15806
