module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragan Stankov, "Approximation of the
   number of nonunimodular zeros of a self-reciprocal polynomial", arXiv:2509.01015,
   https://arxiv.org/abs/2509.01015. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01015.Envelope

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# External Root Lower Bound for `P^×_{2,3}(x, x^n)`

Establishes the Rouché asymptotic lower bound on the nonunimodular zero ratio of
`P^×_{2,3}(x, x^n)` for Theorem `\ref{MainTh}` of Dragan Stankov's *Approximation of the
number of nonunimodular zeros of a self-reciprocal polynomial* (`arXiv:2509.01015`), proved
under standard Lean axioms:

* `eval_P23InvC_factor`: exact factorization of `P^×_{2,3}(e^{it}, y)` in terms of
  `w = e^{it/2} y` and `u = w + w⁻¹`.
* `eventually_le_nonunimodularRatio_P23InvC`: asymptotic lower bound
  `arccos(3 / 4) / π - ε ≤ C(P^×_{2,3}(x, x^n))` via Rouché's theorem on pairwise disjoint
  upper-half-plane disks doubled by complex conjugation.
* `le_externalRootCount_specializePow_P23InvC_60`: certified Rouché lower bound
  `28 ≤ externalRootCount (specializePow 60 P23InvC)` for the Section 3.2 example `n = 60`.

## Source correspondence

* `ApproxMahlerCR.tex` (`arXiv:2509.01015`):
  * Section 1 (`\label{MainTh}`, lines 266–274) and Section 3.1 (lines 730–796):
    `eval_P23InvC_factor`, `eventually_le_nonunimodularRatio_P23InvC`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_01015

open Filter Metric Polynomial Set Topology

private lemma card_le_sum_rootMultiplicity {P : ℂ[X]} (hP : P ≠ 0) (p : ℂ → Prop)
    [DecidablePred p] {S : Finset ℂ} (hS : ∀ z ∈ S, P.IsRoot z ∧ p z) :
    S.card ≤ ∑ z ∈ P.roots.toFinset with p z, P.rootMultiplicity z := by
  classical
  have hsub : S ⊆ P.roots.toFinset.filter p := fun z hz ↦ by
    rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hP]; exact hS z hz
  calc S.card = ∑ _ ∈ S, 1 := by simp
    _ ≤ ∑ z ∈ S, P.rootMultiplicity z := Finset.sum_le_sum fun z hz ↦
        Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hP).mpr (hS z hz).1)
    _ ≤ ∑ z ∈ P.roots.toFinset.filter p, P.rootMultiplicity z := Finset.sum_le_sum_of_subset hsub

/-- Complex conjugation preserves roots of `specializePow n P23InvC`. -/
private lemma isRoot_conj_specializePow_P23InvC {n : ℕ} {z : ℂ}
    (hz : (specializePow n P23InvC).IsRoot z) :
    (specializePow n P23InvC).IsRoot (starRingEnd ℂ z) := by
  rw [Polynomial.IsRoot, specializePow_P23InvC] at hz ⊢
  have hmap :
      (1 + X ^ n + X ^ (n + 1) + X ^ (2 * n + 1) + X ^ (3 * n + 1) +
        X ^ (3 * n + 2) + X ^ (4 * n + 2)).eval (starRingEnd ℂ z) =
      starRingEnd ℂ ((1 + X ^ n + X ^ (n + 1) + X ^ (2 * n + 1) + X ^ (3 * n + 1) +
        X ^ (3 * n + 2) + X ^ (4 * n + 2)).eval z) := by
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
      map_add, map_one, map_pow]
  rw [hmap, hz, map_zero]


section ExternalLowerBound

/-- Exact algebraic factorization of `P^×_{2,3}(e^{it}, y)` in terms of
`w = e^{it/2} y` and `u = w + w⁻¹`. -/
theorem eval_P23InvC_factor (t : ℝ) {y : ℂ} (hy : y ≠ 0) :
    let a : ℝ := Real.cos (t / 2)
    let w : ℂ := Complex.exp (Complex.I * (t / 2 : ℝ)) * y
    let u : ℂ := w + w⁻¹
    let uPlus : ℂ := ((Real.sqrt (a ^ 2 + 1) - a : ℝ) : ℂ)
    let uMinus : ℂ := ((-(a + Real.sqrt (a ^ 2 + 1)) : ℝ) : ℂ)
    MvPolynomial.eval ![Complex.exp (Complex.I * t), y] P23InvC =
      Complex.exp (Complex.I * t) * y ^ 2 * (u - uPlus) * (u - uMinus) := by
  intro a w u uPlus uMinus
  set q : ℂ := Complex.exp (Complex.I * (t / 2 : ℝ))
  have hq : q ≠ 0 := Complex.exp_ne_zero _
  have hq2 : q ^ 2 = Complex.exp (Complex.I * t) := by
    rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
  have hcos : q + q⁻¹ = (2 * a : ℂ) := by
    rw [← Complex.exp_neg, show (2 * a : ℂ) = 2 * Complex.cos (t / 2 : ℝ) by
      simp [a, Complex.ofReal_cos], Complex.cos]
    have h1 : ((t / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((t / 2 : ℝ) : ℂ) := mul_comm _ _
    have h2 : -((t / 2 : ℝ) : ℂ) * Complex.I = -(Complex.I * ((t / 2 : ℝ) : ℂ)) := by ring
    rw [h1, h2]; ring
  have hquad : (u - uPlus) * (u - uMinus) = u ^ 2 + (2 * a : ℂ) * u - 1 := by
    have hsq : ((Real.sqrt (a ^ 2 + 1) : ℝ) : ℂ) ^ 2 = (a : ℂ) ^ 2 + 1 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
    simp only [uPlus, uMinus]; push_cast; linear_combination -hsq
  have hw : w ≠ 0 := mul_ne_zero hq hy
  rw [mul_assoc (Complex.exp (Complex.I * t) * y ^ 2), hquad, ← hcos, ← hq2, eval_P23InvC]
  simp only [u, w]; field_simp [hq, hy, hw]; ring

private noncomputable def rootSum (a : ℝ) : ℝ := a + Real.sqrt (a ^ 2 + 1)

private noncomputable def rStar (a : ℝ) : ℝ :=
  (rootSum a + Real.sqrt (rootSum a ^ 2 - 4)) / 2

private noncomputable def oddAngle (n k : ℕ) : ℝ :=
  2 * (2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ) + 1)

private noncomputable def zCenter (n k : ℕ) : ℂ :=
  ((rStar (Real.cos (oddAngle n k / 2)) ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) *
    Complex.exp (Complex.I * oddAngle n k)

private lemma two_lt_rootSum {a : ℝ} (ha : 3 / 4 < a) : 2 < rootSum a := by
  rw [rootSum]
  have hsq : (5 / 4 : ℝ) < Real.sqrt (a ^ 2 + 1) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  linarith

private lemma rootSum_lt_three {a : ℝ} (h0 : 0 ≤ a) (ha : a ≤ 1) : rootSum a < 3 := by
  rw [rootSum]
  have hsq : Real.sqrt (a ^ 2 + 1) < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  linarith

private lemma one_lt_rStar {a : ℝ} (ha : 3 / 4 < a) : 1 < rStar a := by
  rw [rStar]; linarith [two_lt_rootSum ha, Real.sqrt_nonneg (rootSum a ^ 2 - 4)]

private lemma rStar_lt_three {a : ℝ} (ha : 3 / 4 < a) (ha1 : a ≤ 1) : rStar a < 3 := by
  rw [rStar]
  have hs := two_lt_rootSum ha
  have hsq : Real.sqrt (rootSum a ^ 2 - 4) ≤ rootSum a :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by linarith⟩
  linarith [rootSum_lt_three (by linarith) ha1]

private lemma rStar_mono {a₁ a₂ : ℝ} (h1 : 3 / 4 < a₁) (hle : a₁ ≤ a₂) :
    rStar a₁ ≤ rStar a₂ := by
  rw [rStar, rStar]
  have hs1 := two_lt_rootSum h1
  have hsle : rootSum a₁ ≤ rootSum a₂ := by
    rw [rootSum, rootSum]; linarith [Real.sqrt_le_sqrt (by nlinarith : a₁ ^ 2 + 1 ≤ a₂ ^ 2 + 1)]
  linarith [Real.sqrt_le_sqrt (by nlinarith : rootSum a₁ ^ 2 - 4 ≤ rootSum a₂ ^ 2 - 4)]

private lemma rStar_add_inv {a : ℝ} (ha : 3 / 4 < a) : rStar a + (rStar a)⁻¹ = rootSum a := by
  have hr : 0 < rStar a := lt_trans zero_lt_one (one_lt_rStar ha)
  have hs := two_lt_rootSum ha
  have hquad : rStar a ^ 2 - rootSum a * rStar a + 1 = 0 := by
    rw [rStar]
    have hsq := Real.sq_sqrt (by nlinarith : 0 ≤ rootSum a ^ 2 - 4)
    linear_combination hsq / 4
  field_simp [hr.ne']; linarith

private lemma norm_one_add_pow_sub_one_sub_mul_le :
    ∀ (n : ℕ) (ζ : ℂ), (n : ℝ) * ‖ζ‖ ≤ 1 →
      ‖(1 + ζ) ^ n - 1 - (n : ℂ) * ζ‖ ≤ ((n : ℝ) * ‖ζ‖) ^ 2
  | 0, _, _ => by simp
  | n + 1, ζ, hle => by
    have hle' : (n : ℝ) * ‖ζ‖ ≤ 1 := by
      have : (n : ℝ) * ‖ζ‖ ≤ ((n + 1 : ℕ) : ℝ) * ‖ζ‖ := by
        push_cast; nlinarith [norm_nonneg ζ]
      linarith
    have ih := norm_one_add_pow_sub_one_sub_mul_le n ζ hle'
    have hid : (1 + ζ) ^ (n + 1) - 1 - ((n + 1 : ℕ) : ℂ) * ζ =
        (1 + ζ) * ((1 + ζ) ^ n - 1 - (n : ℂ) * ζ) + (n : ℂ) * ζ ^ 2 := by push_cast; ring
    rw [hid]
    have h1 : ‖(1 + ζ) * ((1 + ζ) ^ n - 1 - (n : ℂ) * ζ) + (n : ℂ) * ζ ^ 2‖ ≤
        ‖1 + ζ‖ * ‖(1 + ζ) ^ n - 1 - (n : ℂ) * ζ‖ + (n : ℝ) * ‖ζ‖ ^ 2 := by
      calc _ ≤ ‖(1 + ζ) * ((1 + ζ) ^ n - 1 - (n : ℂ) * ζ)‖ + ‖(n : ℂ) * ζ ^ 2‖ := norm_add_le _ _
        _ = _ := by rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    have h2 : ‖1 + ζ‖ ≤ 1 + ‖ζ‖ := by simpa [norm_one] using norm_add_le (1 : ℂ) ζ
    have h3 : ‖1 + ζ‖ * ‖(1 + ζ) ^ n - 1 - (n : ℂ) * ζ‖ ≤
        (1 + ‖ζ‖) * ((n : ℝ) * ‖ζ‖) ^ 2 := mul_le_mul h2 ih (norm_nonneg _) (by positivity)
    have h4 : (n : ℝ) * ‖ζ‖ * ((n : ℝ) * ‖ζ‖ ^ 2) ≤ (n : ℝ) * ‖ζ‖ ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right hle' (by positivity : (0 : ℝ) ≤ (n : ℝ) * ‖ζ‖ ^ 2)
    push_cast; nlinarith [norm_nonneg ζ]

private lemma two_mul_abs_sin_le_norm_sub {ρ₁ ρ₂ t₁ t₂ : ℝ} (h₁ : 1 ≤ ρ₁) (h₂ : 1 ≤ ρ₂) :
    2 * |Real.sin ((t₁ - t₂) / 2)| ≤
      ‖(ρ₁ : ℂ) * Complex.exp (Complex.I * t₁) - (ρ₂ : ℂ) * Complex.exp (Complex.I * t₂)‖ := by
  set θ : ℝ := t₁ - t₂
  set w : ℂ := (ρ₁ : ℂ) * Complex.exp (Complex.I * θ) - (ρ₂ : ℂ)
  have hnorm_eq :
      ‖(ρ₁ : ℂ) * Complex.exp (Complex.I * t₁) - (ρ₂ : ℂ) * Complex.exp (Complex.I * t₂)‖ =
        ‖w‖ := by
    have hfac :
        (ρ₁ : ℂ) * Complex.exp (Complex.I * t₁) - (ρ₂ : ℂ) * Complex.exp (Complex.I * t₂) =
        w * Complex.exp (Complex.I * t₂) := by
      have hexp_add : Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * t₂) =
          Complex.exp (Complex.I * t₁) := by
        rw [← Complex.exp_add]; congr 1; simp only [θ]; push_cast; ring
      simp only [w, sub_mul, mul_assoc, hexp_add]
    rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  rw [hnorm_eq]
  have hre : w.re = ρ₁ * Real.cos θ - ρ₂ := by
    simp [w, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have him : w.im = ρ₁ * Real.sin θ := by
    simp [w, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  have hsq : ‖w‖ ^ 2 = (ρ₁ - ρ₂) ^ 2 + 4 * ρ₁ * ρ₂ * Real.sin (θ / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hcs := Real.cos_sq_add_sin_sq θ
    have hhalf : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2
      linarith [Real.cos_sq_add_sin_sq (θ / 2)]
    linear_combination ρ₁ ^ 2 * hcs - 2 * ρ₁ * ρ₂ * hhalf
  have hsq_le : (2 * |Real.sin (θ / 2)|) ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [hsq, mul_pow, sq_abs]
    have hρ : 1 ≤ ρ₁ * ρ₂ := by nlinarith
    nlinarith [sq_nonneg (ρ₁ - ρ₂), sq_nonneg (Real.sin (θ / 2))]
  nlinarith [norm_nonneg w, abs_nonneg (Real.sin (θ / 2))]

private lemma rpow_inv_le_one_add_four_div {r : ℝ} {n : ℕ} (hr1 : 1 ≤ r) (hr3 : r ≤ 3)
    (hn : 4 ≤ n) : r ^ ((n : ℝ)⁻¹) ≤ 1 + 4 / (n : ℝ) := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Real.rpow_def_of_pos hr0]
  set x : ℝ := Real.log r * (n : ℝ)⁻¹
  have hlog3 : Real.log 3 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (2 : ℝ)]
  have hlog_le : Real.log r ≤ 2 := le_trans (Real.log_le_log hr0 hr3) hlog3
  have hx_nonneg : 0 ≤ x := mul_nonneg (Real.log_nonneg hr1) (inv_nonneg.mpr hn0.le)
  have hx_le_div : x ≤ 2 / (n : ℝ) := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hlog_le (inv_nonneg.mpr hn0.le)
  have hx_le_half : x ≤ 1 / 2 := by
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : 2 / (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hn0 (by norm_num)]; linarith
    linarith
  have h1mx : 0 < 1 - x := by linarith
  have hexp_inv : 1 - x ≤ (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-x)]
  have hexp_le : Real.exp x ≤ 1 + 2 * x := le_trans
    ((le_inv_comm₀ h1mx (Real.exp_pos x)).mp hexp_inv)
    ((inv_le_iff_one_le_mul₀ h1mx).mpr (by nlinarith))
  linarith [show 2 * (2 / (n : ℝ)) = 4 / (n : ℝ) by ring]

private lemma sin_ge_min_on_arc {δ t : ℝ} (hδ : 0 < δ) (hδ2 : δ < Real.arccos (3 / 4))
    (ht1 : δ ≤ t) (ht2 : t ≤ 2 * Real.arccos (3 / 4) - δ) :
    min (Real.sin δ) (Real.sin (2 * Real.arccos (3 / 4) - δ)) ≤ Real.sin t := by
  have harc_lt : Real.arccos (3 / 4) < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (by norm_num)
  by_cases hle : t ≤ Real.pi / 2
  · exact le_trans (min_le_left _ _)
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle ht1)
  · push Not at hle
    rw [← Real.sin_pi_sub t]
    refine le_trans (min_le_right _ _) ?_
    rw [← Real.sin_pi_sub (2 * Real.arccos (3 / 4) - δ)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
      (by linarith)

/-- Exact vanishing identity `e^{i t_k / 2} z_k^n = -r*(cos(t_k / 2))`. -/
private lemma exp_half_mul_zCenter_pow {n k : ℕ} (hn : 1 ≤ n)
    (hak : 3 / 4 < Real.cos (oddAngle n k / 2)) :
    Complex.exp (Complex.I * (oddAngle n k / 2 : ℝ)) * zCenter n k ^ n =
      -(rStar (Real.cos (oddAngle n k / 2)) : ℂ) := by
  set tk : ℝ := oddAngle n k
  set rk : ℝ := rStar (Real.cos (tk / 2))
  have hrk_pos : 0 < rk := lt_trans zero_lt_one (one_lt_rStar hak)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hρpow : ((rk ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) ^ n = (rk : ℂ) := by
    rw [← Complex.ofReal_pow]; congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrk_pos.le, inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
  have hzk_pow :
      zCenter n k ^ n = (rk : ℂ) * Complex.exp (Complex.I * (((n : ℝ) * tk : ℝ) : ℂ)) := by
    rw [zCenter, mul_pow, hρpow]
    congr 1; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hzk_pow, mul_left_comm, ← Complex.exp_add]
  have hden : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hreal : tk / 2 + (n : ℝ) * tk = Real.pi + (k : ℝ) * (2 * Real.pi) := by
    simp only [tk, oddAngle]; field_simp [hden]; ring
  have hexp_arg : Complex.I * ((tk / 2 : ℝ) : ℂ) + Complex.I * (((n : ℝ) * tk : ℝ) : ℂ) =
      Real.pi * Complex.I + ((k : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hC : ((tk / 2 + (n : ℝ) * tk : ℝ) : ℂ) =
        ((Real.pi + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by rw [hreal]
    push_cast at hC ⊢; linear_combination Complex.I * hC
  rw [hexp_arg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul,
    Complex.exp_two_pi_mul_I, one_pow, mul_one]; ring

/-- Algebraic lower bound on `‖P^×_{2,3}(e^{it}, z^n)‖` from bounds on `μ = (1 + ζ)^n`. -/
private lemma frozen_eval_ge_of_mu_bounds {n : ℕ} {tk ak rk r₀ η : ℝ} {z μ : ℂ}
    (hr₀ : 1 < r₀) (hη_pos : 0 < η) (hη_9 : η ≤ 1 / 9)
    (hak_eq : ak = Real.cos (tk / 2)) (hak_gt : 3 / 4 < ak)
    (hrk_eq : rk = rStar ak) (hrk_ge : r₀ ≤ rk) (hrk_lt : rk < 3)
    (hμ_sub_ge : η / 4 ≤ ‖μ - 1‖) (hμ_sub_le : ‖μ - 1‖ ≤ 3 / 2 * η)
    (hμ_ge : 1 / r₀ ≤ ‖μ‖) (hμ_le : ‖μ‖ ≤ 4 / 3)
    (hw_eq : Complex.exp (Complex.I * (tk / 2 : ℝ)) * z ^ n = -(rk : ℂ) * μ) :
    η * (r₀ - 1) / (4 * r₀) ≤
        ‖(evalX P23InvC (Complex.exp (Complex.I * tk))).eval (z ^ n)‖ ∧
      ‖z ^ n‖ ≤ 4 := by
  set w : ℂ := Complex.exp (Complex.I * (tk / 2 : ℝ)) * z ^ n
  have hrk_gt : 1 < rk := lt_of_lt_of_le hr₀ hrk_ge
  have hw_norm : ‖w‖ = rk * ‖μ‖ := by
    rw [hw_eq, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hw_ge1 : 1 ≤ ‖w‖ := by
    rw [hw_norm, show (1 : ℝ) = r₀ * (1 / r₀) by field_simp [(by linarith : r₀ ≠ 0)]]
    exact mul_le_mul hrk_ge hμ_ge (by positivity) (by linarith)
  have hw_le4 : ‖w‖ ≤ 4 := by rw [hw_norm]; nlinarith [norm_nonneg μ]
  have hzn_norm : ‖z ^ n‖ = ‖w‖ := by
    rw [show w = Complex.exp (Complex.I * (tk / 2 : ℝ)) * z ^ n from rfl, norm_mul,
      Complex.norm_exp_I_mul_ofReal, one_mul]
  have hzn_ne : z ^ n ≠ 0 := by rw [← norm_ne_zero_iff, hzn_norm]; linarith
  have hw_ne : w ≠ 0 := by rw [← norm_ne_zero_iff]; linarith
  set u : ℂ := w + w⁻¹
  set uPlus : ℂ := ((Real.sqrt (ak ^ 2 + 1) - ak : ℝ) : ℂ)
  set uMinus : ℂ := ((-(ak + Real.sqrt (ak ^ 2 + 1)) : ℝ) : ℂ)
  have hrk_ne : (rk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hnrk_ne : (-(rk : ℂ)) ≠ 0 := neg_ne_zero.mpr hrk_ne
  have hu_sub_eq : u - uMinus = (w - (-(rk : ℂ))) * (1 - (w * (-(rk : ℂ)))⁻¹) := by
    have hum : uMinus = -(rk : ℂ) + (-(rk : ℂ))⁻¹ := by
      have hC : ((rk + rk⁻¹ : ℝ) : ℂ) = ((ak + Real.sqrt (ak ^ 2 + 1) : ℝ) : ℂ) := by
        rw [hrk_eq, rStar_add_inv hak_gt, rootSum]
      simp only [uMinus]
      rw [Complex.ofReal_neg, ← hC, Complex.ofReal_add, Complex.ofReal_inv, inv_neg]; ring
    rw [hum]; simp only [u]; field_simp [hw_ne, hrk_ne, hnrk_ne]; ring
  have hww_ge : r₀ ≤ ‖w * (-(rk : ℂ))‖ := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    nlinarith [hw_ge1, hrk_ge]
  have hfac2_ge : (r₀ - 1) / r₀ ≤ ‖1 - (w * (-(rk : ℂ)))⁻¹‖ := by
    have htri : 1 - ‖(w * (-(rk : ℂ)))⁻¹‖ ≤ ‖1 - (w * (-(rk : ℂ)))⁻¹‖ := by
      simpa [norm_one] using norm_sub_norm_le (1 : ℂ) (w * (-(rk : ℂ)))⁻¹
    have hinv : ‖(w * (-(rk : ℂ)))⁻¹‖ ≤ 1 / r₀ := by
      rw [norm_inv, one_div]; exact inv_anti₀ (by linarith) hww_ge
    linarith [show (r₀ - 1) / r₀ = 1 - 1 / r₀ by field_simp [(by linarith : r₀ ≠ 0)]]
  have hfac2_le : ‖1 - (w * (-(rk : ℂ)))⁻¹‖ ≤ 2 := by
    have htri : ‖1 - (w * (-(rk : ℂ)))⁻¹‖ ≤ 1 + ‖(w * (-(rk : ℂ)))⁻¹‖ := by
      simpa [norm_one] using norm_sub_le (1 : ℂ) (w * (-(rk : ℂ)))⁻¹
    have hinv : ‖(w * (-(rk : ℂ)))⁻¹‖ ≤ 1 := by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hfac1_eq : ‖w - (-(rk : ℂ))‖ = rk * ‖μ - 1‖ := by
    rw [hw_eq, show -(rk : ℂ) * μ - -(rk : ℂ) = -(rk : ℂ) * (μ - 1) by ring, norm_mul, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hu_minus_ge : η * (r₀ - 1) / (4 * r₀) ≤ ‖u - uMinus‖ := by
    rw [hu_sub_eq, norm_mul, hfac1_eq]
    have h1 : η / 4 ≤ rk * ‖μ - 1‖ := by nlinarith [hμ_sub_ge, hrk_gt]
    have h2 := mul_le_mul h1 hfac2_ge (div_nonneg (by linarith) (by linarith)) (by positivity)
    linarith [show η * (r₀ - 1) / (4 * r₀) = η / 4 * ((r₀ - 1) / r₀) by ring]
  have hu_minus_le : ‖u - uMinus‖ ≤ 1 := by
    rw [hu_sub_eq, norm_mul, hfac1_eq]
    have h1 : rk * ‖μ - 1‖ ≤ 9 / 2 * η := by nlinarith [hμ_sub_le, hrk_lt, norm_nonneg (μ - 1)]
    linarith [mul_le_mul h1 hfac2_le (norm_nonneg _) (by positivity)]
  have hu_plus_ge : 1 ≤ ‖u - uPlus‖ := by
    have hsqrt_ge : 1 ≤ Real.sqrt (ak ^ 2 + 1) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (ak ^ 2 + 1) := Real.sqrt_le_sqrt (by nlinarith)
    have hdiff_eq : uPlus - uMinus = ((2 * Real.sqrt (ak ^ 2 + 1) : ℝ) : ℂ) := by
      simp only [uPlus, uMinus]; push_cast; ring
    have hdiff_ge : 2 ≤ ‖uPlus - uMinus‖ := by
      rw [hdiff_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    have htri : ‖uPlus - uMinus‖ - ‖u - uMinus‖ ≤ ‖u - uPlus‖ := by
      have h := norm_sub_norm_le (uPlus - uMinus) (u - uMinus)
      rwa [show (uPlus - uMinus) - (u - uMinus) = -(u - uPlus) by ring, norm_neg] at h
    linarith
  refine ⟨?_, by rwa [hzn_norm]⟩
  have hGfac : (evalX P23InvC (Complex.exp (Complex.I * tk))).eval (z ^ n) =
      Complex.exp (Complex.I * tk) * (z ^ n) ^ 2 * (u - uPlus) * (u - uMinus) := by
    simpa [eval_evalX, hak_eq, w, u, uPlus, uMinus] using eval_P23InvC_factor tk hzn_ne
  rw [hGfac, norm_mul, norm_mul, norm_mul, norm_pow, hzn_norm,
    Complex.norm_exp_I_mul_ofReal, one_mul]
  have h1 : 1 ≤ ‖w‖ ^ 2 := by nlinarith [hw_ge1]
  have h2 : 1 ≤ ‖w‖ ^ 2 * ‖u - uPlus‖ := by nlinarith [hu_plus_ge]
  have h0 : 0 ≤ η * (r₀ - 1) / (4 * r₀) :=
    div_nonneg (mul_nonneg hη_pos.le (by linarith)) (by linarith)
  calc η * (r₀ - 1) / (4 * r₀) = 1 * (η * (r₀ - 1) / (4 * r₀)) := (one_mul _).symm
    _ ≤ (‖w‖ ^ 2 * ‖u - uPlus‖) * ‖u - uMinus‖ := mul_le_mul h2 hu_minus_ge h0 (by positivity)

/-- Sphere lower bound on the frozen-`x` polynomial `G_k(z) = P^×_{2,3}(e^{i t_k}, z^n)`
and upper bound on `‖z^n‖` on `sphere (zCenter n k) (η / n)`. -/
private lemma frozen_sphere_bounds {n k : ℕ} {r₀ η : ℝ} (hn : 4 ≤ n) (hr₀ : 1 < r₀)
    (hη_pos : 0 < η) (hη_9 : η ≤ 1 / 9) (hη_r₀ : η ≤ (r₀ - 1) / (2 * r₀))
    (hak_gt : 3 / 4 < Real.cos (oddAngle n k / 2))
    (hrk_ge : r₀ ≤ rStar (Real.cos (oddAngle n k / 2)))
    {z : ℂ} (hz : z ∈ sphere (zCenter n k) (η / (n : ℝ))) :
    η * (r₀ - 1) / (4 * r₀) ≤
        ‖(evalX P23InvC (Complex.exp (Complex.I * oddAngle n k))).eval (z ^ n)‖ ∧
      ‖z ^ n‖ ≤ 4 := by
  set tk : ℝ := oddAngle n k
  set ak : ℝ := Real.cos (tk / 2)
  set rk : ℝ := rStar ak
  set ρk : ℝ := rk ^ ((n : ℝ)⁻¹)
  set zk : ℂ := zCenter n k
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hrk_gt : 1 < rk := lt_of_lt_of_le hr₀ hrk_ge
  have hrk_lt : rk < 3 := rStar_lt_three hak_gt (Real.cos_le_one _)
  have hρk_gt1 : 1 < ρk := Real.one_lt_rpow hrk_gt (inv_pos.mpr hn_pos)
  have hρk_le2 : ρk ≤ 2 := by
    have h1 := rpow_inv_le_one_add_four_div hrk_gt.le hrk_lt.le hn
    have h2 : 4 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hn)
    linarith
  have hzk_norm : ‖zk‖ = ρk := by
    simp [zk, zCenter, ρk, rk, ak, tk, Complex.norm_exp_I_mul_ofReal,
      abs_of_pos (by linarith : 0 < ρk)]
  have hzk_ne : zk ≠ 0 := by rw [← norm_ne_zero_iff, hzk_norm]; linarith
  rw [mem_sphere_iff_norm] at hz
  set ζ : ℂ := (z - zk) / zk
  have hz_eq : z = zk * (1 + ζ) := by simp only [ζ]; field_simp [hzk_ne]; ring
  have hζ_norm : ‖ζ‖ = η / (n : ℝ) / ρk := by rw [norm_div, hz, hzk_norm]
  have hnζ_eq : (n : ℝ) * ‖ζ‖ = η / ρk := by rw [hζ_norm]; field_simp [hn_pos.ne']
  have hnζ_le : (n : ℝ) * ‖ζ‖ ≤ η := by rw [hnζ_eq]; exact div_le_self hη_pos.le hρk_gt1.le
  have hnζ_ge : η / 2 ≤ (n : ℝ) * ‖ζ‖ := by
    rw [hnζ_eq]; exact div_le_div_of_nonneg_left hη_pos.le (by linarith) hρk_le2
  set μ : ℂ := (1 + ζ) ^ n
  have hbin := norm_one_add_pow_sub_one_sub_mul_le n ζ (by linarith)
  have hμ_sub_ge : η / 4 ≤ ‖μ - 1‖ := by
    have htri := norm_sub_norm_le ((n : ℂ) * ζ) (-(μ - 1 - (n : ℂ) * ζ))
    rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_natCast,
      show (n : ℂ) * ζ + (μ - 1 - (n : ℂ) * ζ) = μ - 1 by ring] at htri
    nlinarith [hbin, hnζ_le, hnζ_ge]
  have hμ_sub_le : ‖μ - 1‖ ≤ 3 / 2 * η := by
    have htri := norm_add_le (μ - 1 - (n : ℂ) * ζ) ((n : ℂ) * ζ)
    rw [show μ - 1 - (n : ℂ) * ζ + (n : ℂ) * ζ = μ - 1 by ring, norm_mul,
      Complex.norm_natCast] at htri
    nlinarith [hbin, hnζ_le]
  have hμ_ge : 1 / r₀ ≤ ‖μ‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (1 - μ)
    rw [norm_one, sub_sub_cancel, norm_sub_rev] at htri
    have h1 : (r₀ - 1) / r₀ = 1 - 1 / r₀ := by field_simp [(by linarith : r₀ ≠ 0)]
    have h2 : 0 < (r₀ - 1) / r₀ := div_pos (by linarith) (by linarith)
    linarith [show (r₀ - 1) / (2 * r₀) = (r₀ - 1) / r₀ / 2 by ring]
  have hμ_le : ‖μ‖ ≤ 4 / 3 := by
    have htri := norm_add_le (1 : ℂ) (μ - 1)
    rw [add_sub_cancel, norm_one] at htri; linarith
  have hwk := exp_half_mul_zCenter_pow (by omega : 1 ≤ n) hak_gt
  have hw_eq : Complex.exp (Complex.I * (tk / 2 : ℝ)) * z ^ n = -(rk : ℂ) * μ := by
    rw [hz_eq, mul_pow, ← mul_assoc]; exact congrArg (· * μ) hwk
  exact frozen_eval_ge_of_mu_bounds hr₀ hη_pos hη_9 rfl hak_gt rfl hrk_ge hrk_lt
    hμ_sub_ge hμ_sub_le hμ_ge hμ_le hw_eq

/-- Perturbation upper bound `‖G_k(z) - P^×_{2,3}(z, z^n)‖ ≤ 10000 / n` on the sphere. -/
private lemma norm_frozen_sub_eval_le {n k : ℕ} {η : ℝ} (hn : 4 ≤ n) (hη_1 : η ≤ 1)
    (hak_gt : 3 / 4 < Real.cos (oddAngle n k / 2))
    {z : ℂ} (hz : z ∈ sphere (zCenter n k) (η / (n : ℝ))) (hzn : ‖z ^ n‖ ≤ 4) :
    ‖(evalX P23InvC (Complex.exp (Complex.I * oddAngle n k))).eval (z ^ n) -
        (specializePow n P23InvC).eval z‖ ≤ 10000 / (n : ℝ) := by
  rw [norm_sub_rev]
  rw [mem_sphere_iff_norm] at hz
  set tk : ℝ := oddAngle n k
  set rk : ℝ := rStar (Real.cos (tk / 2))
  set ρk : ℝ := rk ^ ((n : ℝ)⁻¹)
  set x₀ : ℂ := Complex.exp (Complex.I * tk)
  set zk : ℂ := zCenter n k
  set y : ℂ := z ^ n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hrk_gt : 1 < rk := one_lt_rStar hak_gt
  have hrk_lt : rk < 3 := rStar_lt_three hak_gt (Real.cos_le_one _)
  have hρk_gt1 : 1 < ρk := Real.one_lt_rpow hrk_gt (inv_pos.mpr hn_pos)
  have hρk_le : ρk ≤ 1 + 4 / (n : ℝ) := rpow_inv_le_one_add_four_div hrk_gt.le hrk_lt.le hn
  have hsub : (specializePow n P23InvC).eval z - (evalX P23InvC x₀).eval y =
      (z - x₀) * (y + y ^ 2 + y ^ 3 + (z + x₀) * (y ^ 3 + y ^ 4)) := by
    simp only [eval_specializePow, eval_evalX, eval_P23InvC, y]; ring
  rw [hsub, norm_mul]
  have hzx₀ : ‖z - x₀‖ ≤ 5 / (n : ℝ) := by
    have hzkx₀ : ‖zk - x₀‖ ≤ 4 / (n : ℝ) := by
      rw [show zk - x₀ = ((ρk - 1 : ℝ) : ℂ) * x₀ by simp [zk, zCenter, ρk, rk, tk, x₀]; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < ρk - 1),
        Complex.norm_exp_I_mul_ofReal, mul_one]
      linarith
    have htri : ‖z - x₀‖ ≤ ‖z - zk‖ + ‖zk - x₀‖ := by simpa using norm_add_le (z - zk) (zk - x₀)
    have hηdiv : η / (n : ℝ) ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_right hη_1 hn_pos.le
    linarith [show (1 : ℝ) / (n : ℝ) + 4 / (n : ℝ) = 5 / (n : ℝ) by ring]
  have hzx_sum : ‖z + x₀‖ ≤ 4 := by
    have hzk_norm : ‖zk‖ = ρk := by
      simp [zk, zCenter, ρk, rk, tk, Complex.norm_exp_I_mul_ofReal,
        abs_of_pos (by linarith : 0 < ρk)]
    have htri : ‖z‖ ≤ ‖zk‖ + ‖z - zk‖ := by simpa [add_sub_cancel] using norm_add_le zk (z - zk)
    have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : 4 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hn4r
    have h2 : η / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
    have := norm_add_le z x₀
    rw [Complex.norm_exp_I_mul_ofReal] at this
    linarith
  have hpoly_le : ‖y + y ^ 2 + y ^ 3 + (z + x₀) * (y ^ 3 + y ^ 4)‖ ≤ 2000 := by
    have h1 : ‖y + y ^ 2 + y ^ 3 + (z + x₀) * (y ^ 3 + y ^ 4)‖ ≤
        ‖y‖ + ‖y‖ ^ 2 + ‖y‖ ^ 3 + ‖z + x₀‖ * (‖y‖ ^ 3 + ‖y‖ ^ 4) := by
      calc _ ≤ ‖y + y ^ 2 + y ^ 3‖ + ‖(z + x₀) * (y ^ 3 + y ^ 4)‖ := norm_add_le _ _
        _ ≤ (‖y + y ^ 2‖ + ‖y ^ 3‖) + ‖z + x₀‖ * ‖y ^ 3 + y ^ 4‖ := by
            rw [norm_mul]; gcongr; exact norm_add_le _ _
        _ ≤ (‖y‖ + ‖y ^ 2‖ + ‖y ^ 3‖) + ‖z + x₀‖ * (‖y ^ 3‖ + ‖y ^ 4‖) := by
            gcongr <;> exact norm_add_le _ _
        _ = _ := by simp only [norm_pow]
    have hyn : 0 ≤ ‖y‖ := norm_nonneg y
    have hy2 : ‖y‖ ^ 2 ≤ 16 := by nlinarith
    have hy3 : ‖y‖ ^ 3 ≤ 64 := by nlinarith
    have hy4 : ‖y‖ ^ 4 ≤ 256 := by nlinarith
    have hprod := mul_le_mul hzx_sum (by linarith : ‖y‖ ^ 3 + ‖y‖ ^ 4 ≤ 64 + 256)
      (by positivity) (by norm_num)
    linarith
  have hmul := mul_le_mul hzx₀ hpoly_le (norm_nonneg _) (by positivity)
  linarith [show 5 / (n : ℝ) * 2000 = 10000 / (n : ℝ) by ring]

/-- Pairwise disjointness of the Rouché disks `ball (zCenter n k) (η / n)` for `η ≤ 1`, `n ≥ 4`. -/
private lemma disjoint_ball_zCenter {δ η : ℝ} {n k₁ k₂ : ℕ} (hδ : 0 < δ)
    (hδ2 : δ < Real.arccos (3 / 4)) (hη_1 : η ≤ 1) (hn : 4 ≤ n) (hne : k₁ ≠ k₂)
    (ht₁1 : δ ≤ oddAngle n k₁) (ht₁2 : oddAngle n k₁ ≤ 2 * Real.arccos (3 / 4) - δ)
    (ht₂1 : δ ≤ oddAngle n k₂) (ht₂2 : oddAngle n k₂ ≤ 2 * Real.arccos (3 / 4) - δ) :
    Disjoint (ball (zCenter n k₁) (η / (n : ℝ))) (ball (zCenter n k₂) (η / (n : ℝ))) := by
  have harc_lt : Real.arccos (3 / 4) < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (by norm_num)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hρ_ge1 : ∀ k, δ ≤ oddAngle n k → oddAngle n k ≤ 2 * Real.arccos (3 / 4) - δ →
      1 ≤ rStar (Real.cos (oddAngle n k / 2)) ^ ((n : ℝ)⁻¹) := by
    intro k h1 h2
    have hcos : 3 / 4 < Real.cos (oddAngle n k / 2) := by
      have hgt := Real.strictAntiOn_cos ⟨by linarith, by linarith [Real.pi_pos]⟩
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
        (by linarith : oddAngle n k / 2 < Real.arccos (3 / 4))
      rwa [Real.cos_arccos (by norm_num) (by norm_num)] at hgt
    exact Real.one_le_rpow (one_lt_rStar hcos).le (inv_nonneg.mpr hn_pos.le)
  have hdist_sin : 2 * |Real.sin ((oddAngle n k₁ - oddAngle n k₂) / 2)| ≤
      ‖zCenter n k₁ - zCenter n k₂‖ :=
    two_mul_abs_sin_le_norm_sub (hρ_ge1 k₁ ht₁1 ht₁2) (hρ_ge1 k₂ ht₂1 ht₂2)
      (t₁ := oddAngle n k₁) (t₂ := oddAngle n k₂)
  set φ : ℝ := |oddAngle n k₁ - oddAngle n k₂| / 2
  have hφ_le : φ ≤ Real.pi / 2 := by
    have : |oddAngle n k₁ - oddAngle n k₂| ≤ Real.pi :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    dsimp only [φ]; linarith
  have hφ_ge : 2 * Real.pi / (2 * (n : ℝ) + 1) ≤ φ := by
    have hden : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    have hk_diff : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
      exact_mod_cast Int.one_le_abs (by omega : (k₁ : ℤ) - (k₂ : ℤ) ≠ 0)
    have hsub : oddAngle n k₁ - oddAngle n k₂ =
        4 * ((k₁ : ℝ) - (k₂ : ℝ)) * Real.pi / (2 * (n : ℝ) + 1) := by simp only [oddAngle]; ring
    have habs : |oddAngle n k₁ - oddAngle n k₂| =
        4 * |(k₁ : ℝ) - (k₂ : ℝ)| * Real.pi / (2 * (n : ℝ) + 1) := by
      rw [hsub, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos Real.pi_pos, abs_of_pos hden]
    rw [show φ = |oddAngle n k₁ - oddAngle n k₂| / 2 from rfl, habs,
      show 4 * |(k₁ : ℝ) - (k₂ : ℝ)| * Real.pi / (2 * (n : ℝ) + 1) / 2 =
        2 * |(k₁ : ℝ) - (k₂ : ℝ)| * Real.pi / (2 * (n : ℝ) + 1) by ring]
    exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hden.le
  have hsin_ge : 2 / Real.pi * φ ≤ |Real.sin ((oddAngle n k₁ - oddAngle n k₂) / 2)| := by
    have h1 : |(oddAngle n k₁ - oddAngle n k₂) / 2| = φ := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have habs_sin : |Real.sin ((oddAngle n k₁ - oddAngle n k₂) / 2)| = Real.sin φ := by
      have hφ_nn : 0 ≤ φ := by positivity
      have hsin_nn : 0 ≤ Real.sin φ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hφ_nn (by linarith [Real.pi_pos])
      rcases le_total 0 ((oddAngle n k₁ - oddAngle n k₂) / 2) with hnn | hnp
      · rw [abs_of_nonneg hnn] at h1
        rw [h1, abs_of_nonneg hsin_nn]
      · rw [abs_of_nonpos hnp] at h1
        rw [← abs_neg, ← Real.sin_neg, h1, abs_of_nonneg hsin_nn]
    rw [habs_sin]
    exact Real.mul_le_sin (by positivity) hφ_le
  have hsep : 2 * (η / (n : ℝ)) ≤ ‖zCenter n k₁ - zCenter n k₂‖ := by
    have h3 : 8 / (2 * (n : ℝ) + 1) ≤ 2 * (2 / Real.pi * φ) := by
      have h4 : 2 / Real.pi * (2 * Real.pi / (2 * (n : ℝ) + 1)) = 4 / (2 * (n : ℝ) + 1) := by
        field_simp [Real.pi_ne_zero]; ring
      have h5 := mul_le_mul_of_nonneg_left hφ_ge (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
      linarith [show 2 * (4 / (2 * (n : ℝ) + 1)) = 8 / (2 * (n : ℝ) + 1) by ring]
    have h4 : 2 * (η / (n : ℝ)) ≤ 8 / (2 * (n : ℝ) + 1) := by
      rw [show 2 * (η / (n : ℝ)) = 2 * η / (n : ℝ) by ring, div_le_div_iff₀ hn_pos (by positivity)]
      nlinarith [show (4 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
    exact le_trans h4 (le_trans h3 (by linarith))
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  rw [mem_ball, dist_eq_norm] at hz₁ hz₂
  have htri := norm_sub_le (z - zCenter n k₂) (z - zCenter n k₁)
  rw [show (z - zCenter n k₂) - (z - zCenter n k₁) = zCenter n k₁ - zCenter n k₂ by ring] at htri
  linarith

/-- Rouché existence of an upper-half-plane external root inside `ball (zCenter n k) (η / n)`. -/
private lemma exists_rouche_root_in_ball {δ η : ℝ} {n k : ℕ} (hδ : 0 < δ)
    (hδ2 : δ < Real.arccos (3 / 4)) (hn : 4 ≤ n)
    (hη_pos : 0 < η) (hη_9 : η ≤ 1 / 9)
    (hη_log : η ≤ Real.log (rStar (Real.cos (Real.arccos (3 / 4) - δ / 2))) / 2)
    (hη_σ : η ≤ min (Real.sin δ) (Real.sin (2 * Real.arccos (3 / 4) - δ)) / 2)
    (hη_r₀ : η ≤ (rStar (Real.cos (Real.arccos (3 / 4) - δ / 2)) - 1) /
      (2 * rStar (Real.cos (Real.arccos (3 / 4) - δ / 2))))
    (hn_big : 10000 / (n : ℝ) <
      η * (rStar (Real.cos (Real.arccos (3 / 4) - δ / 2)) - 1) /
        (4 * rStar (Real.cos (Real.arccos (3 / 4) - δ / 2))))
    (htk1 : δ ≤ oddAngle n k) (htk2 : oddAngle n k ≤ 2 * Real.arccos (3 / 4) - δ) :
    ∃ ζ ∈ ball (zCenter n k) (η / (n : ℝ)),
      (specializePow n P23InvC).IsRoot ζ ∧ 1 < ‖ζ‖ ∧ 0 < ζ.im := by
  have harc_lt : Real.arccos (3 / 4) < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (by norm_num)
  set a₀ : ℝ := Real.cos (Real.arccos (3 / 4) - δ / 2)
  set r₀ : ℝ := rStar a₀
  set σ₀ : ℝ := min (Real.sin δ) (Real.sin (2 * Real.arccos (3 / 4) - δ))
  have ha₀_gt : 3 / 4 < a₀ := by
    have hgt := Real.strictAntiOn_cos ⟨by linarith, by linarith [Real.pi_pos]⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      (by linarith : Real.arccos (3 / 4) - δ / 2 < Real.arccos (3 / 4))
    rwa [Real.cos_arccos (by norm_num) (by norm_num)] at hgt
  have hr₀_gt : 1 < r₀ := one_lt_rStar ha₀_gt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set tk : ℝ := oddAngle n k
  set ak : ℝ := Real.cos (tk / 2)
  set rk : ℝ := rStar ak
  set ρk : ℝ := rk ^ ((n : ℝ)⁻¹)
  set x₀ : ℂ := Complex.exp (Complex.I * tk)
  set zk : ℂ := zCenter n k
  have hak_ge : a₀ ≤ ak := Real.strictAntiOn_cos.antitoneOn
    ⟨by linarith, by linarith [Real.pi_pos]⟩ ⟨by linarith, by linarith [Real.pi_pos]⟩ (by linarith)
  have hak_gt : 3 / 4 < ak := lt_of_lt_of_le ha₀_gt hak_ge
  have hrk_ge : r₀ ≤ rk := rStar_mono ha₀_gt hak_ge
  have hρk_ge : 1 + Real.log r₀ / (n : ℝ) ≤ ρk := by
    rw [show ρk = Real.exp (Real.log rk * (n : ℝ)⁻¹) from
      Real.rpow_def_of_pos (lt_trans zero_lt_one (lt_of_lt_of_le hr₀_gt hrk_ge)) _]
    have hlog := Real.log_le_log (by linarith) hrk_ge
    have h2 : Real.log r₀ / (n : ℝ) ≤ Real.log rk * (n : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hlog (inv_nonneg.mpr hn_pos.le)
    linarith [Real.add_one_le_exp (Real.log rk * (n : ℝ)⁻¹)]
  have hρk_gt1 : 1 < ρk := by linarith [div_pos (Real.log_pos hr₀_gt) hn_pos]
  have hzk_norm : ‖zk‖ = ρk := by
    simp [zk, zCenter, ρk, rk, ak, tk, Complex.norm_exp_I_mul_ofReal,
      abs_of_pos (by linarith : 0 < ρk)]
  let G : ℂ → ℂ := fun z ↦ (evalX P23InvC x₀).eval (z ^ n)
  let F : ℂ → ℂ := fun z ↦ (specializePow n P23InvC).eval z
  have hG_an : AnalyticOnNhd ℂ G (closedBall zk (η / (n : ℝ))) := by
    have hGeq : G = fun z : ℂ ↦ 1 + z ^ n + x₀ * z ^ n + x₀ * (z ^ n) ^ 2 + x₀ * (z ^ n) ^ 3 +
        x₀ ^ 2 * (z ^ n) ^ 3 + x₀ ^ 2 * (z ^ n) ^ 4 := by ext z; simp [G]
    rw [hGeq]; fun_prop
  have hF_an : AnalyticOnNhd ℂ F (closedBall zk (η / (n : ℝ))) := by
    have hFeq : F = fun z : ℂ ↦ 1 + z ^ n + z ^ (n + 1) + z ^ (2 * n + 1) + z ^ (3 * n + 1) +
        z ^ (3 * n + 2) + z ^ (4 * n + 2) := by ext z; simp [F, specializePow_P23InvC]
    rw [hFeq]; fun_prop
  have hGzk : G zk = 0 := by
    have hzn : zk ^ n ≠ 0 := pow_ne_zero n (by rw [← norm_ne_zero_iff, hzk_norm]; linarith)
    simp only [G, eval_evalX]
    rw [eval_P23InvC_factor tk hzn, exp_half_mul_zCenter_pow (by omega) hak_gt]
    have hsum : -(rk : ℂ) + (-(rk : ℂ))⁻¹ = ((-(ak + Real.sqrt (ak ^ 2 + 1)) : ℝ) : ℂ) := by
      have hC : ((rk + rk⁻¹ : ℝ) : ℂ) = ((ak + Real.sqrt (ak ^ 2 + 1) : ℝ) : ℂ) := by
        rw [rStar_add_inv hak_gt, rootSum]
      rw [Complex.ofReal_neg, ← hC, Complex.ofReal_add, Complex.ofReal_inv, inv_neg]; ring
    rw [hsum, sub_self, mul_zero]
  have hrouche : ∀ z ∈ sphere zk (η / (n : ℝ)), ‖G z - F z‖ < ‖G z‖ := fun z hz ↦ by
    obtain ⟨hG_ge, hzn_le⟩ := frozen_sphere_bounds hn hr₀_gt hη_pos hη_9 hη_r₀ hak_gt hrk_ge hz
    have hdiff := norm_frozen_sub_eval_le hn (by linarith) hak_gt hz hzn_le
    linarith
  obtain ⟨ζ, hζ_ball, hζ_zero⟩ :=
    (TauCeti.rouche_exists_eq_zero_iff hG_an hF_an hrouche).mp
      ⟨zk, mem_ball_self (div_pos hη_pos hn_pos), hGzk⟩
  have hζ_dist : ‖ζ - zk‖ < η / (n : ℝ) := by rwa [mem_ball, dist_eq_norm] at hζ_ball
  have hζ_norm : 1 < ‖ζ‖ := by
    have htri := norm_sub_norm_le zk (zk - ζ)
    rw [sub_sub_cancel, norm_sub_rev] at htri
    have hdiv : η / (n : ℝ) ≤ Real.log r₀ / (2 * (n : ℝ)) := by
      rw [show Real.log r₀ / (2 * (n : ℝ)) = (Real.log r₀ / 2) / (n : ℝ) by ring]
      exact div_le_div_of_nonneg_right hη_log hn_pos.le
    have hhalf : Real.log r₀ / (n : ℝ) = 2 * (Real.log r₀ / (2 * (n : ℝ))) := by ring
    have hpos : 0 < Real.log r₀ / (2 * (n : ℝ)) :=
      div_pos (Real.log_pos hr₀_gt) (by positivity)
    linarith [hzk_norm, hρk_ge, hpos]
  have hζ_im : 0 < ζ.im := by
    have hσ₀_pos : 0 < σ₀ := lt_min (Real.sin_pos_of_pos_of_lt_pi hδ (by linarith))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    have hzk_im : σ₀ ≤ zk.im := by
      have him : zk.im = ρk * Real.sin tk := by
        simp only [zk, zCenter, ρk, rk, ak, tk, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, mul_comm Complex.I,
          Complex.exp_ofReal_mul_I_im]
      rw [him]; nlinarith [sin_ge_min_on_arc hδ hδ2 htk1 htk2, hρk_gt1, hσ₀_pos]
    have hsub_im : |ζ.im - zk.im| ≤ ‖ζ - zk‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (ζ - zk)
    have hηn : η / (n : ℝ) ≤ σ₀ / 2 :=
      le_trans (div_le_self hη_pos.le (by exact_mod_cast (by omega : 1 ≤ n))) hη_σ
    linarith [(abs_le.mp hsub_im).1]
  exact ⟨ζ, hζ_ball, hζ_zero, hζ_norm, hζ_im⟩

/-- Asymptotic lower bound on `C(P^×_{2,3}(x, x^n))`. -/
theorem eventually_le_nonunimodularRatio_P23InvC :
    ∀ ε > 0, ∀ᶠ n in Filter.atTop,
      Real.arccos (3 / 4) / Real.pi - ε ≤ nonunimodularRatio (specializePow n P23InvC) := by
  classical
  intro ε hε
  have harc_pos : 0 < Real.arccos (3 / 4) := Real.arccos_pos.mpr (by norm_num)
  have harc_lt : Real.arccos (3 / 4) < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  set δ : ℝ := min (Real.arccos (3 / 4) / 2) (ε * Real.pi / 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < Real.arccos (3 / 4) := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_eps : δ / Real.pi ≤ ε / 2 :=
    (div_le_iff₀ hpi).mpr (by linarith [min_le_right (Real.arccos (3 / 4) / 2) (ε * Real.pi / 2)])
  set a₀ : ℝ := Real.cos (Real.arccos (3 / 4) - δ / 2)
  have ha₀_gt : 3 / 4 < a₀ := by
    have hgt := Real.strictAntiOn_cos ⟨by linarith, by linarith [Real.pi_pos]⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      (by linarith : Real.arccos (3 / 4) - δ / 2 < Real.arccos (3 / 4))
    rwa [Real.cos_arccos (by norm_num) (by norm_num)] at hgt
  set r₀ : ℝ := rStar a₀
  have hr₀_gt : 1 < r₀ := one_lt_rStar ha₀_gt
  set σ₀ : ℝ := min (Real.sin δ) (Real.sin (2 * Real.arccos (3 / 4) - δ))
  have hσ₀_pos : 0 < σ₀ := lt_min (Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith))
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  set η : ℝ := min (min (1 / 9 : ℝ) (Real.log r₀ / 2)) (min (σ₀ / 2) ((r₀ - 1) / (2 * r₀)))
  have hη_pos : 0 < η := by
    have hlog := Real.log_pos hr₀_gt
    have hr : 0 < (r₀ - 1) / (2 * r₀) := div_pos (by linarith) (by linarith)
    positivity
  have hη_9 : η ≤ 1 / 9 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hη_log : η ≤ Real.log r₀ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hη_σ : η ≤ σ₀ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη_r₀ : η ≤ (r₀ - 1) / (2 * r₀) := le_trans (min_le_right _ _) (min_le_right _ _)
  set c₀ : ℝ := η * (r₀ - 1) / (4 * r₀)
  have hc₀_pos : 0 < c₀ := div_pos (mul_pos hη_pos (by linarith)) (by linarith)
  set gap : ℝ := (Real.arccos (3 / 4) - δ) / (2 * Real.pi)
  have hgap_pos : 0 < gap := div_pos (by linarith) (by positivity)
  set N₀ : ℕ := max 4 (Nat.ceil (10000 / c₀) + 1)
  set N₁ : ℕ := max N₀ (max (Nat.ceil (4 / gap) + 1) (Nat.ceil (8 / ε) + 1))
  rw [Filter.eventually_atTop]
  refine ⟨N₁, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_big : 10000 / (n : ℝ) < c₀ := by
    have h1 : Nat.ceil (10000 / c₀) + 1 ≤ n :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
    have h2 : 10000 / c₀ < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil _)
      (by exact_mod_cast (by omega : Nat.ceil (10000 / c₀) < n))
    rw [div_lt_iff₀ hn_pos]; linarith [(div_lt_iff₀ hc₀_pos).mp h2]
  have hn_gap : 4 / gap < (n : ℝ) := by
    have h1 : Nat.ceil (4 / gap) + 1 ≤ n :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (4 / gap) < n))
  have hn_eps : 8 / ε < (n : ℝ) := by
    have h1 : Nat.ceil (8 / ε) + 1 ≤ n :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
    exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (8 / ε) < n))
  set L : ℝ := δ * (2 * (n : ℝ) + 1) / (4 * Real.pi)
  set U : ℝ := (2 * Real.arccos (3 / 4) - δ) * (2 * (n : ℝ) + 1) / (4 * Real.pi)
  have hUL : U - L = gap * (2 * (n : ℝ) + 1) := by simp only [U, L, gap]; ring
  have hUL_ge : 4 ≤ U - L := by
    have h1 : 4 < gap * (n : ℝ) := by linarith [(div_lt_iff₀ hgap_pos).mp hn_gap]
    nlinarith [hUL]
  have hL_nonneg : 0 ≤ L := by positivity
  set kMin : ℕ := Nat.floor L + 1
  set kMax : ℕ := Nat.floor U - 1
  have hflU_pos : 1 ≤ Nat.floor U := Nat.le_floor (by norm_num; linarith)
  have hk_range : ∀ k ∈ Finset.Icc kMin kMax,
      δ ≤ oddAngle n k ∧ oddAngle n k ≤ 2 * Real.arccos (3 / 4) - δ := by
    intro k hk
    have hk1 : kMin ≤ k := (Finset.mem_Icc.mp hk).1
    have hk2 : k ≤ kMax := (Finset.mem_Icc.mp hk).2
    have hden : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    constructor
    · have hLt : L < (k : ℝ) := by
        have h2 : ((Nat.floor L + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        push_cast at h2; linarith [Nat.lt_floor_add_one L]
      rw [oddAngle, le_div_iff₀ hden]
      have h3 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * Real.pi)).mp hLt
      nlinarith [Real.pi_pos]
    · have hUk : (k : ℝ) + 1 ≤ U := by
        have h2 : ((k + 1 : ℕ) : ℝ) ≤ (Nat.floor U : ℝ) := by exact_mod_cast (by omega :
          k + 1 ≤ Nat.floor U)
        push_cast at h2; linarith [Nat.floor_le (by linarith : 0 ≤ U)]
      rw [oddAngle, div_le_iff₀ hden]
      have h3 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.pi)).mp hUk
      nlinarith [Real.pi_pos]
  have hexRoot : ∀ k ∈ Finset.Icc kMin kMax, ∃ ζ ∈ ball (zCenter n k) (η / (n : ℝ)),
      (specializePow n P23InvC).IsRoot ζ ∧ 1 < ‖ζ‖ ∧ 0 < ζ.im := fun k hk ↦
    exists_rouche_root_in_ball hδ_pos hδ_lt hn4 hη_pos hη_9 hη_log hη_σ hη_r₀ hn_big
      (hk_range k hk).1 (hk_range k hk).2
  let rootAt : ℕ → ℂ := fun k ↦ if hk : k ∈ Finset.Icc kMin kMax then (hexRoot k hk).choose else 0
  have hrootAt_spec : ∀ k ∈ Finset.Icc kMin kMax,
      rootAt k ∈ ball (zCenter n k) (η / (n : ℝ)) ∧
        (specializePow n P23InvC).IsRoot (rootAt k) ∧ 1 < ‖rootAt k‖ ∧ 0 < (rootAt k).im :=
    fun k hk ↦ by simp only [rootAt, hk, ↓reduceDIte]; exact (hexRoot k hk).choose_spec
  set Uset : Finset ℂ := (Finset.Icc kMin kMax).image rootAt
  set Lset : Finset ℂ := Uset.image (starRingEnd ℂ)
  have hUset_card : Uset.card = (Finset.Icc kMin kMax).card :=
    Finset.card_image_of_injOn fun k₁ hk₁ k₂ hk₂ heq ↦ by
      by_contra hne
      have hdj := disjoint_ball_zCenter (η := η) hδ_pos hδ_lt (by linarith) hn4 hne
        (hk_range k₁ hk₁).1 (hk_range k₁ hk₁).2 (hk_range k₂ hk₂).1 (hk_range k₂ hk₂).2
      exact Set.disjoint_left.mp hdj (hrootAt_spec k₁ hk₁).1 (heq ▸ (hrootAt_spec k₂ hk₂).1)
  have hLset_card : Lset.card = Uset.card := Finset.card_image_of_injective Uset star_injective
  have hdisj_UL : Disjoint Uset Lset := by
    rw [Finset.disjoint_left]
    intro z hzU hzL
    rcases Finset.mem_image.mp hzU with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hzL with ⟨w, hwU, hconj⟩
    rcases Finset.mem_image.mp hwU with ⟨k₂, hk₂, rfl⟩
    have h3 : (rootAt k₁).im = -(rootAt k₂).im := by rw [← hconj, Complex.conj_im]
    linarith [(hrootAt_spec k₁ hk₁).2.2.2, (hrootAt_spec k₂ hk₂).2.2.2]
  have hExt_card :
      2 * (Finset.Icc kMin kMax).card ≤ externalRootCount (specializePow n P23InvC) := by
    have hcard : (Uset ∪ Lset).card = 2 * (Finset.Icc kMin kMax).card := by
      rw [Finset.card_union_of_disjoint hdisj_UL, hLset_card, hUset_card]; omega
    rw [← hcard, externalRootCount_eq_sum_rootMultiplicity]
    refine card_le_sum_rootMultiplicity (specializePow_P23InvC_ne_zero hn1) _ fun z hz ↦ ?_
    rcases Finset.mem_union.mp hz with hzU | hzL
    · rcases Finset.mem_image.mp hzU with ⟨k, hk, rfl⟩
      exact ⟨(hrootAt_spec k hk).2.1, (hrootAt_spec k hk).2.2.1⟩
    · rcases Finset.mem_image.mp hzL with ⟨w, hwU, rfl⟩
      rcases Finset.mem_image.mp hwU with ⟨k, hk, rfl⟩
      exact ⟨isRoot_conj_specializePow_P23InvC (hrootAt_spec k hk).2.1,
        by simpa [Complex.norm_conj] using (hrootAt_spec k hk).2.2.1⟩
  have hk_card_ge : U - L - 2 ≤ ((Finset.Icc kMin kMax).card : ℝ) := by
    have hk_le : kMin ≤ kMax + 1 := by
      have h3 : (Nat.floor L + 1 : ℝ) < (Nat.floor U : ℝ) := by
        linarith [Nat.floor_le hL_nonneg, Nat.sub_one_lt_floor U]
      have h4 : Nat.floor L + 1 < Nat.floor U := by exact_mod_cast h3
      omega
    rw [show (Finset.Icc kMin kMax).card = kMax + 1 - kMin by simp [Nat.card_Icc],
      Nat.cast_sub hk_le]
    have h1 : (kMin : ℝ) ≤ L + 1 := by
      simp only [kMin, Nat.cast_add, Nat.cast_one]; linarith [Nat.floor_le hL_nonneg]
    have h2 : U - 1 < ((kMax + 1 : ℕ) : ℝ) := by
      rw [show kMax + 1 = Nat.floor U by omega]; exact Nat.sub_one_lt_floor U
    linarith
  have hO_ge : (Real.arccos (3 / 4) - δ) / Real.pi * (2 * (n : ℝ) + 1) - 4 ≤
      (externalRootCount (specializePow n P23InvC) : ℝ) := by
    have h1 : 2 * ((Finset.Icc kMin kMax).card : ℝ) ≤
        (externalRootCount (specializePow n P23InvC) : ℝ) := by exact_mod_cast hExt_card
    have h2 : 2 * (U - L - 2) = (Real.arccos (3 / 4) - δ) / Real.pi * (2 * (n : ℝ) + 1) - 4 := by
      rw [hUL]; simp only [gap]; ring
    linarith
  rw [nonunimodularRatio_eq_two_mul_externalRootCount (isSelfReciprocal_specializePow_P23InvC hn1)
    (specializePow_P23InvC_ne_zero hn1), natDegree_specializePow_P23InvC hn1]
  have hden : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  rw [show ((4 * n + 2 : ℕ) : ℝ) = 2 * (2 * (n : ℝ) + 1) by push_cast; ring,
    show 2 * (externalRootCount (specializePow n P23InvC) : ℝ) / (2 * (2 * (n : ℝ) + 1)) =
      (externalRootCount (specializePow n P23InvC) : ℝ) / (2 * (n : ℝ) + 1) by
      field_simp [hden.ne']]
  have hdiv : (Real.arccos (3 / 4) - δ) / Real.pi - 4 / (2 * (n : ℝ) + 1) ≤
      (externalRootCount (specializePow n P23InvC) : ℝ) / (2 * (n : ℝ) + 1) := by
    rw [le_div_iff₀ hden]
    have hmul : ((Real.arccos (3 / 4) - δ) / Real.pi - 4 / (2 * (n : ℝ) + 1)) *
        (2 * (n : ℝ) + 1) = (Real.arccos (3 / 4) - δ) / Real.pi * (2 * (n : ℝ) + 1) - 4 := by
      field_simp [hden.ne']
    linarith
  have h4 : 4 / (2 * (n : ℝ) + 1) ≤ ε / 2 := by
    rw [div_le_iff₀ hden]; nlinarith [(div_lt_iff₀ hε).mp hn_eps]
  linarith [sub_div (Real.arccos (3 / 4)) δ Real.pi]

end ExternalLowerBound

section Specialization60

private lemma cos_ge_eight_fold {x : ℝ} :
    let c8 := 1 - (x / 8) ^ 2 / 2
    0 ≤ c8 → 0 ≤ 2 * c8 ^ 2 - 1 → 0 ≤ 2 * (2 * c8 ^ 2 - 1) ^ 2 - 1 →
      2 * (2 * (2 * c8 ^ 2 - 1) ^ 2 - 1) ^ 2 - 1 ≤ Real.cos x := by
  intro c8 hc8 hc4 hc2
  have h8 : c8 ≤ Real.cos (x / 8) := Real.one_sub_sq_div_two_le_cos
  have h4 : 2 * c8 ^ 2 - 1 ≤ Real.cos (x / 4) := by
    rw [show x / 4 = 2 * (x / 8) by ring, Real.cos_two_mul]
    nlinarith [Real.cos_le_one (x / 8)]
  have h2 : 2 * (2 * c8 ^ 2 - 1) ^ 2 - 1 ≤ Real.cos (x / 2) := by
    rw [show x / 2 = 2 * (x / 4) by ring, Real.cos_two_mul]
    nlinarith [Real.cos_le_one (x / 4)]
  rw [show x = 2 * (x / 2) by ring, Real.cos_two_mul]
  nlinarith [Real.cos_le_one (x / 2)]

private lemma bernstein_cert_60 {r : ℝ} (hr1 : 23 / 20 ≤ r) (hr2 : r ≤ 19 / 10) :
    ((r - 23 / 25) / 60) *
        (1 + 11 / 10 * r + 21 / 20 * (11 / 10 * r) ^ 3 * (1 + 11 / 10 * r)) <
      13 / 100 * r * (91 / 100 * r ^ 2 - 1) := by
  let v : ℝ := (r - 23 / 20) / (3 / 4)
  let u : ℝ := 1 - v
  have hv : 0 ≤ v := by simp only [v]; linarith
  have hu : 0 ≤ u := by simp only [u, v]; linarith
  have hr_eq : r = 23 / 20 * u + 19 / 10 * v := by simp only [u, v]; ring
  have hid : 13 / 100 * r * (91 / 100 * r ^ 2 - 1) -
      ((r - 23 / 25) / 60) *
        (1 + 11 / 10 * r + 21 / 20 * (11 / 10 * r) ^ 3 * (1 + 11 / 10 * r)) =
      210071595559 / 64000000000000 * u ^ 5 +
      34930250901 / 256000000000 * u ^ 4 * v +
      889386038519 / 1600000000000 * u ^ 3 * v ^ 2 +
      638627233589 / 800000000000 * u ^ 2 * v ^ 3 +
      329453165463 / 800000000000 * u * v ^ 4 +
      60309207277 / 2000000000000 * v ^ 5 := by
    rw [hr_eq]; simp only [u]; ring
  have hpos : 0 < 210071595559 / 64000000000000 * u ^ 5 +
      34930250901 / 256000000000 * u ^ 4 * v +
      889386038519 / 1600000000000 * u ^ 3 * v ^ 2 +
      638627233589 / 800000000000 * u ^ 2 * v ^ 3 +
      329453165463 / 800000000000 * u * v ^ 4 +
      60309207277 / 2000000000000 * v ^ 5 := by
    rcases le_total (1 / 2) u with hu_half | hu_half
    · have hu0 : 0 < u := by linarith
      positivity
    · have hv0 : 0 < v := by simp only [u] at hu_half; linarith
      positivity
  linarith

private lemma rStar_bounds_60 {k : ℕ} (hk : k < 14) :
    191 / 250 < Real.cos (oddAngle 60 k / 2) ∧
      23 / 20 ≤ rStar (Real.cos (oddAngle 60 k / 2)) ∧
      rStar (Real.cos (oddAngle 60 k / 2)) ≤ 19 / 10 := by
  have hk13 : (k : ℝ) ≤ 13 := by exact_mod_cast (by omega : k ≤ 13)
  have hhalf_eq : oddAngle 60 k / 2 = (2 * (k : ℝ) + 1) * Real.pi / 121 := by
    rw [oddAngle]; ring
  have hpi_lt := Real.pi_lt_d4
  have hpi_pos := Real.pi_pos
  set x₀ : ℝ := 27 * 3.1416 / 121
  have hlt_x₀ : oddAngle 60 k / 2 < x₀ := by
    rw [hhalf_eq, show x₀ = 27 * 3.1416 / 121 from rfl,
      div_lt_div_iff_of_pos_right (by norm_num)]
    nlinarith
  have hx₀_le_pi : x₀ ≤ Real.pi := by simp only [x₀]; linarith [Real.pi_gt_d4]
  have hcos_gt_x₀ : Real.cos x₀ < Real.cos (oddAngle 60 k / 2) :=
    Real.strictAntiOn_cos ⟨by rw [hhalf_eq]; positivity, le_trans hlt_x₀.le hx₀_le_pi⟩
      ⟨by simp only [x₀]; positivity, hx₀_le_pi⟩ hlt_x₀
  have hcos_x₀ : (191 / 250 : ℝ) < Real.cos x₀ := by
    have h8 := cos_ge_eight_fold (x := x₀) (by simp only [x₀]; norm_num)
      (by simp only [x₀]; norm_num) (by simp only [x₀]; norm_num)
    have hnum : (191 / 250 : ℝ) <
        2 * (2 * (2 * (1 - (x₀ / 8) ^ 2 / 2) ^ 2 - 1) ^ 2 - 1) ^ 2 - 1 := by
      simp only [x₀]; norm_num
    linarith
  have hak_gt : (191 / 250 : ℝ) < Real.cos (oddAngle 60 k / 2) := lt_trans hcos_x₀ hcos_gt_x₀
  have hr_lo : (23 / 20 : ℝ) ≤ rStar (191 / 250) := by
    have hsq1 : (14439 / 11500 : ℝ) ≤ Real.sqrt ((191 / 250 : ℝ) ^ 2 + 1) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14439 / 11500)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hs1 : (929 / 460 : ℝ) ≤ rootSum (191 / 250) := by rw [rootSum]; linarith
    have hsq2 : (129 / 460 : ℝ) ≤ Real.sqrt (rootSum (191 / 250) ^ 2 - 4) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 129 / 460)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    rw [rStar]; linarith
  have hr_hi : rStar 1 ≤ (19 / 10 : ℝ) := by
    have hsq1 : Real.sqrt ((1 : ℝ) ^ 2 + 1) ≤ 271 / 190 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 271 / 190)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hs1 : rootSum 1 ≤ 461 / 190 := by rw [rootSum]; linarith
    have hs1_ge : 2 < rootSum 1 := two_lt_rootSum (by norm_num)
    have hsq2 : Real.sqrt (rootSum 1 ^ 2 - 4) ≤ 261 / 190 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 261 / 190)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    rw [rStar]; linarith
  exact ⟨hak_gt, le_trans hr_lo (rStar_mono (by norm_num) hak_gt.le),
    le_trans (rStar_mono (by linarith) (Real.cos_le_one _)) hr_hi⟩

private lemma frozen_lower_bound_60 {k : ℕ} (hk : k < 14) {z : ℂ}
    (hz : z ∈ sphere (zCenter 60 k) (1 / 750)) :
    let tk := oddAngle 60 k
    let rk := rStar (Real.cos (tk / 2))
    let x₀ : ℂ := Complex.exp (Complex.I * tk)
    (9009 / 62500 : ℝ) * rk * (91 / 100 * rk ^ 2 - 1) ≤
        ‖(evalX P23InvC x₀).eval (z ^ 60)‖ ∧
      ‖z ^ 60‖ ≤ 11 / 10 * rk ∧
      ‖z - x₀‖ ≤ (rk - 23 / 25) / 60 ∧
      ‖z‖ ≤ 21 / 20 := by
  intro tk rk x₀
  obtain ⟨hak_gt, hrk_lo, hrk_hi⟩ := rStar_bounds_60 hk
  set ak : ℝ := Real.cos (tk / 2)
  set ρk : ℝ := rk ^ ((60 : ℝ)⁻¹)
  set zk : ℂ := zCenter 60 k
  obtain ⟨Gz, hGz_def⟩ : ∃ Gz : ℂ, Gz = (evalX P23InvC x₀).eval (z ^ 60) := ⟨_, rfl⟩
  rw [← hGz_def]
  have hak34 : (3 / 4 : ℝ) < ak := by linarith
  have hrk_pos : 0 < rk := by linarith
  have hρk_pos : 0 < ρk := Real.rpow_pos_of_pos hrk_pos _
  have hρk_pow : ρk ^ 60 = rk := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrk_pos.le]
    norm_num
  have hρk_lo : (751 / 750 : ℝ) ≤ ρk := by
    by_contra hlt
    push Not at hlt
    have hpow : ρk ^ 60 < (751 / 750 : ℝ) ^ 60 := pow_lt_pow_left₀ hlt hρk_pos.le (by omega)
    have hnum : (751 / 750 : ℝ) ^ 60 ≤ 23 / 20 := by norm_num
    linarith
  have hρk_hi : ρk ≤ 1 + (rk - 1) / 60 := by
    have hbern := one_add_mul_le_pow (a := ρk - 1) (by linarith) 60
    rw [show 1 + (ρk - 1) = ρk by ring, hρk_pow] at hbern
    push_cast at hbern
    linarith
  have hρk_203 : ρk ≤ 203 / 200 := by linarith
  have hzk_norm : ‖zk‖ = ρk := by
    simp [zk, zCenter, ρk, rk, tk, Complex.norm_exp_I_mul_ofReal, abs_of_pos hρk_pos]
  have hzk_ne : zk ≠ 0 := by rw [← norm_ne_zero_iff, hzk_norm]; linarith
  rw [mem_sphere_iff_norm] at hz
  set ζ : ℂ := (z - zk) / zk
  have hz_eq : z = zk * (1 + ζ) := by simp only [ζ]; field_simp [hzk_ne]; ring
  have h60ζ : (60 : ℝ) * ‖ζ‖ = (2 / 25) / ρk := by rw [norm_div, hz, hzk_norm]; ring
  have hs_hi : (60 : ℝ) * ‖ζ‖ ≤ 2 / 25 := by
    rw [h60ζ]; exact div_le_self (by norm_num) (by linarith)
  have hs_lo : (16 / 203 : ℝ) ≤ (60 : ℝ) * ‖ζ‖ := by
    rw [h60ζ, show (16 / 203 : ℝ) = (2 / 25) / (203 / 200) by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) hρk_pos hρk_203
  obtain ⟨μ, hμ_def⟩ : ∃ μ : ℂ, μ = (1 + ζ) ^ 60 := ⟨(1 + ζ) ^ 60, rfl⟩
  have hbin : ‖μ - 1 - ((60 : ℕ) : ℂ) * ζ‖ ≤ (((60 : ℕ) : ℝ) * ‖ζ‖) ^ 2 := by
    rw [hμ_def]
    exact norm_one_add_pow_sub_one_sub_mul_le 60 ζ (by push_cast; linarith)
  have hsq_le : ((60 : ℝ) * ‖ζ‖) ^ 2 ≤ 4 / 625 := by
    simpa [show ((2 / 25 : ℝ)) ^ 2 = 4 / 625 by norm_num] using
      pow_le_pow_left₀ (by positivity) hs_hi 2
  have hμ_sub_lo : (9 / 125 : ℝ) ≤ ‖μ - 1‖ := by
    have htri := norm_sub_norm_le (((60 : ℕ) : ℂ) * ζ) (-(μ - 1 - ((60 : ℕ) : ℂ) * ζ))
    have hid1 : ((60 : ℕ) : ℂ) * ζ - -(μ - 1 - ((60 : ℕ) : ℂ) * ζ) = μ - 1 := by abel
    rw [hid1, norm_neg, norm_mul, Complex.norm_natCast] at htri
    push_cast at htri hbin
    linarith
  have hμ_sub_hi : ‖μ - 1‖ ≤ 54 / 625 := by
    have htri := norm_add_le (μ - 1 - ((60 : ℕ) : ℂ) * ζ) (((60 : ℕ) : ℂ) * ζ)
    have hid2 : μ - 1 - ((60 : ℕ) : ℂ) * ζ + ((60 : ℕ) : ℂ) * ζ = μ - 1 := sub_add_cancel _ _
    rw [hid2, norm_mul, Complex.norm_natCast] at htri
    push_cast at htri hbin
    linarith
  have hμ_lo : (91 / 100 : ℝ) ≤ ‖μ‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (1 - μ)
    rw [norm_one, sub_sub_cancel, norm_sub_rev] at htri; linarith
  have hμ_hi : ‖μ‖ ≤ 11 / 10 := by
    have htri := norm_add_le (1 : ℂ) (μ - 1)
    rw [add_sub_cancel, norm_one] at htri; linarith
  obtain ⟨y, hy_def⟩ : ∃ y : ℂ, y = z ^ 60 := ⟨z ^ 60, rfl⟩
  set w : ℂ := Complex.exp (Complex.I * (tk / 2 : ℝ)) * y
  have hw_eq : w = -(rk : ℂ) * μ := by
    simp only [w]; rw [hy_def, hz_eq, mul_pow, ← hμ_def, ← mul_assoc]
    exact congrArg (· * μ) (exp_half_mul_zCenter_pow (by omega) hak34)
  have hw_norm : ‖w‖ = rk * ‖μ‖ := by
    rw [hw_eq, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrk_pos]
  have hy_norm : ‖y‖ = ‖w‖ := by
    simp only [w]; rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  have hw_lo : 91 / 100 * rk ≤ ‖w‖ := by
    rw [hw_norm, mul_comm (91 / 100 : ℝ) rk]
    exact mul_le_mul_of_nonneg_left hμ_lo hrk_pos.le
  have hw_hi : ‖w‖ ≤ 11 / 10 * rk := by
    rw [hw_norm, mul_comm (11 / 10 : ℝ) rk]
    exact mul_le_mul_of_nonneg_left hμ_hi hrk_pos.le
  have hy_ne : y ≠ 0 := by
    rw [← norm_ne_zero_iff, hy_norm]
    have : 91 / 100 * (23 / 20 : ℝ) ≤ 91 / 100 * rk := by linarith
    linarith
  have hw_ne : w ≠ 0 := by rw [← norm_ne_zero_iff, ← hy_norm, norm_ne_zero_iff]; exact hy_ne
  set u : ℂ := w + w⁻¹
  set uPlus : ℂ := ((Real.sqrt (ak ^ 2 + 1) - ak : ℝ) : ℂ)
  set uMinus : ℂ := ((-(ak + Real.sqrt (ak ^ 2 + 1)) : ℝ) : ℂ)
  have hrk_ne : (rk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrk_pos.ne'
  have hu_sub_eq : u - uMinus = (w - -(rk : ℂ)) * (1 - (w * -(rk : ℂ))⁻¹) := by
    have hum : uMinus = -(rk : ℂ) + (-(rk : ℂ))⁻¹ := by
      have hC : ((rk + rk⁻¹ : ℝ) : ℂ) = ((ak + Real.sqrt (ak ^ 2 + 1) : ℝ) : ℂ) := by
        rw [rStar_add_inv hak34, rootSum]
      simp only [uMinus]
      rw [Complex.ofReal_neg, ← hC, Complex.ofReal_add, Complex.ofReal_inv, inv_neg]; ring
    rw [hum]; simp only [u]; field_simp [hw_ne, hrk_ne, neg_ne_zero.mpr hrk_ne]; ring
  have hrk2_lo : (23 / 20 : ℝ) ^ 2 ≤ rk ^ 2 := pow_le_pow_left₀ (by norm_num) hrk_lo 2
  have hww_lo : 91 / 100 * rk ^ 2 ≤ ‖w * -(rk : ℂ)‖ := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrk_pos,
      show 91 / 100 * rk ^ 2 = (91 / 100 * rk) * rk by ring]
    exact mul_le_mul_of_nonneg_right hw_lo hrk_pos.le
  have hww_gt1 : 1 < 91 / 100 * rk ^ 2 := by linarith
  have hfac2_lo : (91 / 100 * rk ^ 2 - 1) / (91 / 100 * rk ^ 2) ≤ ‖1 - (w * -(rk : ℂ))⁻¹‖ := by
    have htri : 1 - ‖(w * -(rk : ℂ))⁻¹‖ ≤ ‖1 - (w * -(rk : ℂ))⁻¹‖ := by
      simpa [norm_one] using norm_sub_norm_le (1 : ℂ) (w * -(rk : ℂ))⁻¹
    have hinv : ‖(w * -(rk : ℂ))⁻¹‖ ≤ 1 / (91 / 100 * rk ^ 2) := by
      rw [norm_inv, one_div]; exact inv_anti₀ (by linarith) hww_lo
    have hdiv : (91 / 100 * rk ^ 2 - 1) / (91 / 100 * rk ^ 2) =
        1 - 1 / (91 / 100 * rk ^ 2) := by field_simp [(by linarith : 91 / 100 * rk ^ 2 ≠ 0)]
    linarith
  have hfac2_hi : ‖1 - (w * -(rk : ℂ))⁻¹‖ ≤ 1 + 1 / (91 / 100 * rk ^ 2) := by
    have htri : ‖1 - (w * -(rk : ℂ))⁻¹‖ ≤ 1 + ‖(w * -(rk : ℂ))⁻¹‖ := by
      simpa [norm_one] using norm_sub_le (1 : ℂ) (w * -(rk : ℂ))⁻¹
    have hinv : ‖(w * -(rk : ℂ))⁻¹‖ ≤ 1 / (91 / 100 * rk ^ 2) := by
      rw [norm_inv, one_div]; exact inv_anti₀ (by linarith) hww_lo
    linarith
  have hfac1_eq : ‖w - -(rk : ℂ)‖ = rk * ‖μ - 1‖ := by
    rw [hw_eq, show -(rk : ℂ) * μ - -(rk : ℂ) = -(rk : ℂ) * (μ - 1) by rw [mul_sub, mul_one],
      norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrk_pos]
  have hu_minus_hi : ‖u - uMinus‖ ≤ 3 / 10 := by
    rw [hu_sub_eq, norm_mul, hfac1_eq]
    have h1 : rk * ‖μ - 1‖ ≤ 54 / 625 * rk := by
      rw [mul_comm (54 / 625 : ℝ) rk]
      exact mul_le_mul_of_nonneg_left hμ_sub_hi hrk_pos.le
    have h2 := mul_le_mul h1 hfac2_hi (norm_nonneg _) (by positivity)
    have h3 : 54 / 625 * rk * (1 + 1 / (91 / 100 * rk ^ 2)) ≤ 3 / 10 := by
      have hid : 54 / 625 * rk * (1 + 1 / (91 / 100 * rk ^ 2)) =
          54 / 625 * (rk + (91 / 100 * rk)⁻¹) := by field_simp [hrk_pos.ne']
      have hinv1 : (91 / 100 * rk)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      rw [hid]; linarith
    linarith
  have hu_plus_lo : (11 / 5 : ℝ) ≤ ‖u - uPlus‖ := by
    have hsq : (5 / 4 : ℝ) ≤ Real.sqrt (ak ^ 2 + 1) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
      exact Real.sqrt_le_sqrt
        (by linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 191 / 250) hak_gt.le 2])
    have hdiff : (5 / 2 : ℝ) ≤ ‖uPlus - uMinus‖ := by
      rw [show uPlus - uMinus = ((2 * Real.sqrt (ak ^ 2 + 1) : ℝ) : ℂ) by
          simp only [uPlus, uMinus]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    have htri : ‖uPlus - uMinus‖ - ‖u - uMinus‖ ≤ ‖u - uPlus‖ := by
      have h := norm_sub_norm_le (uPlus - uMinus) (u - uMinus)
      rwa [show (uPlus - uMinus) - (u - uMinus) = -(u - uPlus) by abel, norm_neg] at h
    linarith
  have hGz_lo : (9009 / 62500 : ℝ) * rk * (91 / 100 * rk ^ 2 - 1) ≤ ‖Gz‖ := by
    have hGfac : Gz = Complex.exp (Complex.I * tk) * y ^ 2 * (u - uPlus) * (u - uMinus) := by
      simpa [hGz_def, x₀, eval_evalX, ← hy_def, ak, w, u, uPlus, uMinus] using
        eval_P23InvC_factor tk (hy_def ▸ hy_ne)
    rw [hGfac, norm_mul, norm_mul, norm_mul, norm_pow,
      Complex.norm_exp_I_mul_ofReal, one_mul, hu_sub_eq, norm_mul, hfac1_eq, hy_norm]
    have hw2_lo : (91 / 100 * rk) ^ 2 ≤ ‖w‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hw_lo 2
    have h1 : (91 / 100 * rk) ^ 2 * (11 / 5) ≤ ‖w‖ ^ 2 * ‖u - uPlus‖ :=
      mul_le_mul hw2_lo hu_plus_lo (by norm_num) (by positivity)
    have hfac1_lo : 9 / 125 * rk ≤ rk * ‖μ - 1‖ := by
      rw [mul_comm (9 / 125 : ℝ) rk]
      exact mul_le_mul_of_nonneg_left hμ_sub_lo hrk_pos.le
    have h2 : 9 / 125 * rk * ((91 / 100 * rk ^ 2 - 1) / (91 / 100 * rk ^ 2)) ≤
        rk * ‖μ - 1‖ * ‖1 - (w * -(rk : ℂ))⁻¹‖ :=
      mul_le_mul hfac1_lo hfac2_lo (div_nonneg (by linarith) (by linarith)) (by positivity)
    have h3 := mul_le_mul h1 h2
      (mul_nonneg (by positivity) (div_nonneg (by linarith) (by linarith))) (by positivity)
    have heq : (91 / 100 * rk) ^ 2 * (11 / 5) *
        (9 / 125 * rk * ((91 / 100 * rk ^ 2 - 1) / (91 / 100 * rk ^ 2))) =
        (9009 / 62500 : ℝ) * rk * (91 / 100 * rk ^ 2 - 1) := by
      field_simp [(by linarith : 91 / 100 * rk ^ 2 ≠ 0)]; ring
    linarith
  have hzx₀ : ‖z - x₀‖ ≤ (rk - 23 / 25) / 60 := by
    have hzkx₀ : ‖zk - x₀‖ = ρk - 1 := by
      rw [show zk - x₀ = ((ρk - 1 : ℝ) : ℂ) * x₀ by simp [zk, zCenter, ρk, rk, tk, x₀]; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
        Complex.norm_exp_I_mul_ofReal, mul_one]
    have htri : ‖z - x₀‖ ≤ ‖z - zk‖ + ‖zk - x₀‖ := by simpa using norm_add_le (z - zk) (zk - x₀)
    linarith
  have hz_norm : ‖z‖ ≤ 21 / 20 := by
    have htri : ‖z‖ ≤ ‖x₀‖ + ‖z - x₀‖ := by simpa using norm_add_le x₀ (z - x₀)
    have hx₀_norm : ‖x₀‖ = 1 := Complex.norm_exp_I_mul_ofReal tk
    linarith
  have hy_hi : ‖z ^ 60‖ ≤ 11 / 10 * rk := by rwa [← hy_def, hy_norm]
  exact ⟨hGz_lo, hy_hi, hzx₀, hz_norm⟩

private lemma rouche_sphere_60 {k : ℕ} (hk : k < 14) {z : ℂ}
    (hz : z ∈ sphere (zCenter 60 k) (1 / 750)) :
    ‖(evalX P23InvC (Complex.exp (Complex.I * oddAngle 60 k))).eval (z ^ 60) -
        (specializePow 60 P23InvC).eval z‖ <
      ‖(evalX P23InvC (Complex.exp (Complex.I * oddAngle 60 k))).eval (z ^ 60)‖ := by
  obtain ⟨_, hrk_lo, hrk_hi⟩ := rStar_bounds_60 hk
  obtain ⟨hGz_lo, hy_hi, hzx₀, hz_norm⟩ := frozen_lower_bound_60 hk hz
  set tk : ℝ := oddAngle 60 k
  set rk : ℝ := rStar (Real.cos (tk / 2))
  set x₀ : ℂ := Complex.exp (Complex.I * tk)
  obtain ⟨Gz, hGz_def⟩ : ∃ Gz : ℂ, Gz = (evalX P23InvC x₀).eval (z ^ 60) := ⟨_, rfl⟩
  obtain ⟨Fz, hFz_def⟩ : ∃ Fz : ℂ, Fz = (specializePow 60 P23InvC).eval z := ⟨_, rfl⟩
  obtain ⟨y, hy_def⟩ : ∃ y : ℂ, y = z ^ 60 := ⟨z ^ 60, rfl⟩
  rw [← hGz_def, ← hFz_def]
  rw [← hGz_def] at hGz_lo
  rw [← hy_def] at hy_hi
  have hrk_pos : 0 < rk := by linarith
  have hrk2_lo : (23 / 20 : ℝ) ^ 2 ≤ rk ^ 2 := pow_le_pow_left₀ (by norm_num) hrk_lo 2
  have hzx₀_60 : ‖z - x₀‖ ≤ 1 / 60 := by linarith
  have hident : x₀ * (Fz - Gz) = (z - x₀) * (Gz - (1 + y) + x₀ * z * y ^ 3 * (1 + y)) := by
    simp only [hFz_def, hGz_def, eval_specializePow, eval_evalX, ← hy_def, eval_P23InvC]; ring
  have hdiff_eq : ‖Gz - Fz‖ =
      ‖z - x₀‖ * ‖Gz - (1 + y) + x₀ * z * y ^ 3 * (1 + y)‖ := by
    rw [norm_sub_rev, ← one_mul ‖Fz - Gz‖, ← Complex.norm_exp_I_mul_ofReal tk,
      show Complex.exp (Complex.I * tk) = x₀ from rfl, ← norm_mul, hident, norm_mul]
  set B : ℝ := 1 + 11 / 10 * rk + 21 / 20 * (11 / 10 * rk) ^ 3 * (1 + 11 / 10 * rk)
  have hB_nn : 0 ≤ B := by simp only [B]; positivity
  have hinner : ‖Gz - (1 + y) + x₀ * z * y ^ 3 * (1 + y)‖ ≤ ‖Gz‖ + B := by
    have h1 := norm_add_le (Gz - (1 + y)) (x₀ * z * y ^ 3 * (1 + y))
    have h2 := norm_sub_le Gz (1 + y)
    have h3 : ‖1 + y‖ ≤ 1 + ‖y‖ := by simpa [norm_one] using norm_add_le (1 : ℂ) y
    have h4 : ‖x₀ * z * y ^ 3 * (1 + y)‖ ≤ ‖z‖ * ‖y‖ ^ 3 * (1 + ‖y‖) := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow,
        show ‖x₀‖ = 1 from Complex.norm_exp_I_mul_ofReal tk, one_mul]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have hy3_hi : ‖y‖ ^ 3 ≤ (11 / 10 * rk) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg y) hy_hi 3
    have hprod : ‖z‖ * ‖y‖ ^ 3 * (1 + ‖y‖) ≤
        21 / 20 * (11 / 10 * rk) ^ 3 * (1 + 11 / 10 * rk) := by
      have ha : ‖z‖ * ‖y‖ ^ 3 ≤ 21 / 20 * (11 / 10 * rk) ^ 3 :=
        mul_le_mul hz_norm hy3_hi (by positivity) (by norm_num)
      exact mul_le_mul ha (by linarith) (by positivity) (by positivity)
    simp only [B]; linarith
  have hcert : ((rk - 23 / 25) / 60) * B < 13 / 100 * rk * (91 / 100 * rk ^ 2 - 1) :=
    bernstein_cert_60 hrk_lo hrk_hi
  have hpos_fac : 0 ≤ rk * (91 / 100 * rk ^ 2 - 1) := mul_nonneg hrk_pos.le (by linarith)
  have hrhs_le : 13 / 100 * rk * (91 / 100 * rk ^ 2 - 1) ≤ ‖Gz‖ - ‖z - x₀‖ * ‖Gz‖ := by
    have h59 : (59 / 60 : ℝ) ≤ 1 - ‖z - x₀‖ := by linarith
    have h1 := mul_le_mul h59 hGz_lo (by linarith) (by linarith)
    rw [sub_mul, one_mul] at h1
    linarith
  have hmul_le : ‖z - x₀‖ * ‖Gz - (1 + y) + x₀ * z * y ^ 3 * (1 + y)‖ ≤
      ‖z - x₀‖ * ‖Gz‖ + ((rk - 23 / 25) / 60) * B :=
    calc ‖z - x₀‖ * ‖Gz - (1 + y) + x₀ * z * y ^ 3 * (1 + y)‖
      _ ≤ ‖z - x₀‖ * (‖Gz‖ + B) := mul_le_mul_of_nonneg_left hinner (norm_nonneg (z - x₀))
      _ = ‖z - x₀‖ * ‖Gz‖ + ‖z - x₀‖ * B := mul_add _ _ _
      _ ≤ ‖z - x₀‖ * ‖Gz‖ + ((rk - 23 / 25) / 60) * B :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hzx₀ hB_nn)
  rw [hdiff_eq]
  linarith

private lemma exists_rouche_root_60 {k : ℕ} (hk : k < 14) :
    ∃ ζ ∈ ball (zCenter 60 k) (1 / 750),
      (specializePow 60 P23InvC).IsRoot ζ ∧ 1 < ‖ζ‖ ∧ 0 < ζ.im := by
  obtain ⟨hak_gt, hrk_lo, _⟩ := rStar_bounds_60 hk
  set tk : ℝ := oddAngle 60 k
  set ak : ℝ := Real.cos (tk / 2)
  set rk : ℝ := rStar ak
  set ρk : ℝ := rk ^ ((60 : ℝ)⁻¹)
  set zk : ℂ := zCenter 60 k
  set x₀ : ℂ := Complex.exp (Complex.I * tk)
  have hak34 : (3 / 4 : ℝ) < ak := by linarith
  have hrk_pos : 0 < rk := by linarith
  have hρk_pos : 0 < ρk := Real.rpow_pos_of_pos hrk_pos _
  have hρk_pow : ρk ^ 60 = rk := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrk_pos.le]
    norm_num
  have hρk_lo : (751 / 750 : ℝ) ≤ ρk := by
    by_contra hlt
    push Not at hlt
    have hpow : ρk ^ 60 < (751 / 750 : ℝ) ^ 60 := pow_lt_pow_left₀ hlt hρk_pos.le (by omega)
    have hnum : (751 / 750 : ℝ) ^ 60 ≤ 23 / 20 := by norm_num
    linarith
  have hzk_norm : ‖zk‖ = ρk := by
    simp [zk, zCenter, ρk, rk, ak, tk, Complex.norm_exp_I_mul_ofReal, abs_of_pos hρk_pos]
  have hzk_ne : zk ≠ 0 := by rw [← norm_ne_zero_iff, hzk_norm]; linarith
  let G : ℂ → ℂ := fun z ↦ (evalX P23InvC x₀).eval (z ^ 60)
  let F : ℂ → ℂ := fun z ↦ (specializePow 60 P23InvC).eval z
  have hG_an : AnalyticOnNhd ℂ G (closedBall zk (1 / 750)) := by
    have hGeq : G = fun z : ℂ ↦ 1 + z ^ 60 + x₀ * z ^ 60 + x₀ * (z ^ 60) ^ 2 +
        x₀ * (z ^ 60) ^ 3 + x₀ ^ 2 * (z ^ 60) ^ 3 + x₀ ^ 2 * (z ^ 60) ^ 4 := by
      ext z; simp [G]
    rw [hGeq]; fun_prop
  have hF_an : AnalyticOnNhd ℂ F (closedBall zk (1 / 750)) := by
    have hFeq : F = fun z : ℂ ↦ 1 + z ^ 60 + z ^ 61 + z ^ 121 + z ^ 181 + z ^ 182 + z ^ 242 := by
      ext z; simp [F, specializePow_P23InvC]
    rw [hFeq]; fun_prop
  have hGzk : G zk = 0 := by
    have hzn : zk ^ 60 ≠ 0 := pow_ne_zero 60 hzk_ne
    simp only [G, eval_evalX]
    rw [eval_P23InvC_factor tk hzn, exp_half_mul_zCenter_pow (by omega) hak34]
    have hsum : -(rk : ℂ) + (-(rk : ℂ))⁻¹ = ((-(ak + Real.sqrt (ak ^ 2 + 1)) : ℝ) : ℂ) := by
      have hC : ((rk + rk⁻¹ : ℝ) : ℂ) = ((ak + Real.sqrt (ak ^ 2 + 1) : ℝ) : ℂ) := by
        rw [rStar_add_inv hak34, rootSum]
      rw [Complex.ofReal_neg, ← hC, Complex.ofReal_add, Complex.ofReal_inv, inv_neg]; ring
    rw [hsum, sub_self, mul_zero]
  obtain ⟨ζ, hζ_ball, hζ_zero⟩ :=
    (TauCeti.rouche_exists_eq_zero_iff hG_an hF_an (fun _ hz ↦ rouche_sphere_60 hk hz)).mp
      ⟨zk, mem_ball_self (by norm_num), hGzk⟩
  have hζ_dist : ‖ζ - zk‖ < 1 / 750 := by rwa [mem_ball, dist_eq_norm] at hζ_ball
  have hζ_norm : 1 < ‖ζ‖ := by
    have htri := norm_sub_norm_le zk (zk - ζ)
    rw [sub_sub_cancel, norm_sub_rev, hzk_norm] at htri
    linarith
  have hζ_im : 0 < ζ.im := by
    have hk13 : (k : ℝ) ≤ 13 := by exact_mod_cast (by omega : k ≤ 13)
    have htk_lo : 2 * Real.pi / 121 ≤ tk := by
      rw [show tk = 2 * (2 * (k : ℝ) + 1) * Real.pi / 121 by
        simp only [tk, oddAngle]; push_cast; ring]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (by norm_num)
    have htk_hi : tk ≤ Real.pi / 2 := by
      rw [show tk = 2 * (2 * (k : ℝ) + 1) * Real.pi / 121 by
        simp only [tk, oddAngle]; push_cast; ring,
        div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith [Real.pi_pos]
    have hsin_tk : (4 / 121 : ℝ) ≤ Real.sin tk := by
      have h1 : Real.sin (2 * Real.pi / 121) ≤ Real.sin tk :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) htk_hi htk_lo
      have h2 := Real.mul_le_sin (x := 2 * Real.pi / 121) (by positivity)
        (by linarith [Real.pi_pos])
      have h3 : 2 / Real.pi * (2 * Real.pi / 121) = 4 / 121 := by
        field_simp [Real.pi_ne_zero]; ring
      linarith
    have hzk_im : (4 / 121 : ℝ) ≤ zk.im := by
      have him : zk.im = ρk * Real.sin tk := by
        simp only [zk, zCenter, ρk, rk, ak, tk, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, mul_comm Complex.I,
          Complex.exp_ofReal_mul_I_im]
        norm_num
      have hm := mul_le_mul (by linarith : (1 : ℝ) ≤ ρk) hsin_tk (by norm_num) hρk_pos.le
      rw [him]; linarith
    have hsub_im : |ζ.im - zk.im| ≤ ‖ζ - zk‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (ζ - zk)
    linarith [(abs_le.mp hsub_im).1]
  exact ⟨ζ, hζ_ball, hζ_zero, hζ_norm, hζ_im⟩

/-- Certified Rouché lower bound for the Section 3.2 example `P^×_{2,3}(x, x^{60})`:
at least `28` roots lie strictly outside the unit circle. -/
theorem le_externalRootCount_specializePow_P23InvC_60 :
    28 ≤ externalRootCount (specializePow 60 P23InvC) := by
  classical
  have hex : ∀ k ∈ Finset.range 14, ∃ ζ ∈ ball (zCenter 60 k) (1 / 750),
      (specializePow 60 P23InvC).IsRoot ζ ∧ 1 < ‖ζ‖ ∧ 0 < ζ.im :=
    fun k hk ↦ exists_rouche_root_60 (Finset.mem_range.mp hk)
  let rootAt : ℕ → ℂ := fun k ↦ if hk : k ∈ Finset.range 14 then (hex k hk).choose else 0
  have hspec : ∀ k ∈ Finset.range 14,
      rootAt k ∈ ball (zCenter 60 k) (1 / 750) ∧
        (specializePow 60 P23InvC).IsRoot (rootAt k) ∧ 1 < ‖rootAt k‖ ∧ 0 < (rootAt k).im :=
    fun k hk ↦ by simp only [rootAt, hk, ↓reduceDIte]; exact (hex k hk).choose_spec
  set Uset : Finset ℂ := (Finset.range 14).image rootAt
  set Lset : Finset ℂ := Uset.image (starRingEnd ℂ)
  have hU_card : Uset.card = 14 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro k₁ hk₁ k₂ hk₂ heq
    by_contra hne
    have hk₁_lt : k₁ < 14 := Finset.mem_range.mp hk₁
    have hk₂_lt : k₂ < 14 := Finset.mem_range.mp hk₂
    have hρ₁ : 1 ≤ rStar (Real.cos (oddAngle 60 k₁ / 2)) ^ ((60 : ℝ)⁻¹) :=
      Real.one_le_rpow (by linarith [(rStar_bounds_60 hk₁_lt).2.1]) (by positivity)
    have hρ₂ : 1 ≤ rStar (Real.cos (oddAngle 60 k₂ / 2)) ^ ((60 : ℝ)⁻¹) :=
      Real.one_le_rpow (by linarith [(rStar_bounds_60 hk₂_lt).2.1]) (by positivity)
    have hdist_sin : 2 * |Real.sin ((oddAngle 60 k₁ - oddAngle 60 k₂) / 2)| ≤
        ‖zCenter 60 k₁ - zCenter 60 k₂‖ :=
      two_mul_abs_sin_le_norm_sub hρ₁ hρ₂
        (t₁ := oddAngle 60 k₁) (t₂ := oddAngle 60 k₂)
    set φ : ℝ := |oddAngle 60 k₁ - oddAngle 60 k₂| / 2
    have hφ_ge : 2 * Real.pi / 121 ≤ φ := by
      have hdiff : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
        exact_mod_cast Int.one_le_abs (by omega : (k₁ : ℤ) - (k₂ : ℤ) ≠ 0)
      have hsub : oddAngle 60 k₁ - oddAngle 60 k₂ =
          4 * ((k₁ : ℝ) - (k₂ : ℝ)) * Real.pi / 121 := by
        simp only [oddAngle]; push_cast; ring
      have habs : |oddAngle 60 k₁ - oddAngle 60 k₂| =
          4 * |(k₁ : ℝ) - (k₂ : ℝ)| * Real.pi / 121 := by
        rw [hsub, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 121)]
      simp only [φ, habs]
      rw [show 4 * |(k₁ : ℝ) - (k₂ : ℝ)| * Real.pi / 121 / 2 =
        2 * |(k₁ : ℝ) - (k₂ : ℝ)| * Real.pi / 121 by ring]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (by norm_num)
    have hφ_le : φ ≤ Real.pi / 2 := by
      have hk1r : (k₁ : ℝ) ≤ 13 := by exact_mod_cast (by omega : k₁ ≤ 13)
      have hk2r : (k₂ : ℝ) ≤ 13 := by exact_mod_cast (by omega : k₂ ≤ 13)
      have ht1 : 0 ≤ oddAngle 60 k₁ ∧ oddAngle 60 k₁ ≤ Real.pi / 2 := by
        refine ⟨by rw [oddAngle]; positivity, ?_⟩
        rw [oddAngle, div_le_div_iff₀ (by positivity) (by norm_num)]
        push_cast; nlinarith [Real.pi_pos]
      have ht2 : 0 ≤ oddAngle 60 k₂ ∧ oddAngle 60 k₂ ≤ Real.pi / 2 := by
        refine ⟨by rw [oddAngle]; positivity, ?_⟩
        rw [oddAngle, div_le_div_iff₀ (by positivity) (by norm_num)]
        push_cast; nlinarith [Real.pi_pos]
      have habs : |oddAngle 60 k₁ - oddAngle 60 k₂| ≤ Real.pi / 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      simp only [φ]; linarith
    have habs_sin : |Real.sin ((oddAngle 60 k₁ - oddAngle 60 k₂) / 2)| = Real.sin φ := by
      have h1 : |(oddAngle 60 k₁ - oddAngle 60 k₂) / 2| = φ := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsin_nn : 0 ≤ Real.sin φ :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      rcases le_total 0 ((oddAngle 60 k₁ - oddAngle 60 k₂) / 2) with hnn | hnp
      · rw [abs_of_nonneg hnn] at h1; rw [h1, abs_of_nonneg hsin_nn]
      · rw [abs_of_nonpos hnp] at h1; rw [← abs_neg, ← Real.sin_neg, h1, abs_of_nonneg hsin_nn]
    have hsin_lo : (4 / 121 : ℝ) ≤ |Real.sin ((oddAngle 60 k₁ - oddAngle 60 k₂) / 2)| := by
      rw [habs_sin]
      have h2 := Real.mul_le_sin (by positivity) hφ_le
      have h3 := mul_le_mul_of_nonneg_left hφ_ge (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
      have h4 : 2 / Real.pi * (2 * Real.pi / 121) = 4 / 121 := by
        field_simp [Real.pi_ne_zero]; ring
      linarith
    have hz1 := (hspec k₁ hk₁).1
    have hz2 := heq ▸ (hspec k₂ hk₂).1
    rw [mem_ball, dist_eq_norm] at hz1 hz2
    have htri := norm_sub_le (rootAt k₁ - zCenter 60 k₂) (rootAt k₁ - zCenter 60 k₁)
    rw [show (rootAt k₁ - zCenter 60 k₂) - (rootAt k₁ - zCenter 60 k₁) =
      zCenter 60 k₁ - zCenter 60 k₂ by ring] at htri
    linarith
  have hL_card : Lset.card = 14 :=
    (Finset.card_image_of_injective Uset star_injective).trans hU_card
  have hdisj : Disjoint Uset Lset := by
    rw [Finset.disjoint_left]
    intro z hzU hzL
    rcases Finset.mem_image.mp hzU with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hzL with ⟨w, hwU, hconj⟩
    rcases Finset.mem_image.mp hwU with ⟨k₂, hk₂, rfl⟩
    have h3 : (rootAt k₁).im = -(rootAt k₂).im := by rw [← hconj, Complex.conj_im]
    linarith [(hspec k₁ hk₁).2.2.2, (hspec k₂ hk₂).2.2.2]
  have hcard : (Uset ∪ Lset).card = 28 := by
    rw [Finset.card_union_of_disjoint hdisj, hU_card, hL_card]
  rw [← hcard, externalRootCount_eq_sum_rootMultiplicity]
  refine card_le_sum_rootMultiplicity (specializePow_P23InvC_ne_zero (by omega)) _ fun z hz ↦ ?_
  rcases Finset.mem_union.mp hz with hzU | hzL
  · rcases Finset.mem_image.mp hzU with ⟨k, hk, rfl⟩
    exact ⟨(hspec k hk).2.1, (hspec k hk).2.2.1⟩
  · rcases Finset.mem_image.mp hzL with ⟨w, hwU, rfl⟩
    rcases Finset.mem_image.mp hwU with ⟨k, hk, rfl⟩
    exact ⟨isRoot_conj_specializePow_P23InvC (hspec k hk).2.1,
      by simpa [Complex.norm_conj] using (hspec k hk).2.2.1⟩

end Specialization60

end Papers.arxiv_2509_01015
