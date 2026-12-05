module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajime Sato, Nagi Suzuki, Shingo Takeuchi,
   "Properties of generalized Jacobi elliptic functions with three parameters",
   arXiv:2510.11443, https://arxiv.org/abs/2510.11443. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11443.EllipticFunctions

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Carlen–Frank–Ivanisvili–Lieb Reductions and Auxiliary Estimates

This module establishes the unit-interval reduction (`cfil_interior_reduce`), the core functions
`cfilPhi` and `cfilHtilde` with their derivatives, asymptotic limits, and logarithmic bridge
(`log_cfil_unit_eq_cfilPhi`), together with exponential/hyperbolic bounds and the small-$t$
positivity estimate on `cfilHtilde` used for $p \in (1, 2]$.

## Main declarations

* `Papers.arxiv_2510_11443.cfilPhi`, `cfilHtilde`: core auxiliary functions.
* `Papers.arxiv_2510_11443.cfil_interior_reduce`, `log_cfil_unit_eq_cfilPhi`: reductions to
  `cfilPhi`.
* `Papers.arxiv_2510_11443.cfilHtilde_pos_of_Ioc_half`: positivity on $(0, 1/2]$ for
  $r \in (1, 2)$.

## Source correspondence

* `arxiv_2024jacobi3para.tex` (`\label{sec:edmunds}`, lines 1463–1470, `arXiv:2510.11443`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_11443

open Filter Real Set
open scoped Topology
lemma cfil_rhs_zero {p : ℝ} (hp : 1 < p) :
    (1 + ((2 * (0 : ℝ) ^ (p / 2) * (1 - 0) ^ (p / 2)) /
      ((0 : ℝ) ^ p + (1 - 0) ^ p)) ^ (2 / p)) ^ (p - 1) * ((0 : ℝ) ^ p + (1 - 0) ^ p) = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  simp [Real.zero_rpow hp0.ne', Real.zero_rpow (half_pos hp0).ne',
    Real.zero_rpow (div_pos two_pos hp0).ne']
lemma cfil_rhs_one {p : ℝ} (hp : 1 < p) :
    (1 + ((2 * (1 : ℝ) ^ (p / 2) * (1 - 1) ^ (p / 2)) /
      ((1 : ℝ) ^ p + (1 - 1) ^ p)) ^ (2 / p)) ^ (p - 1) * ((1 : ℝ) ^ p + (1 - 1) ^ p) = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  simp [Real.zero_rpow hp0.ne', Real.zero_rpow (half_pos hp0).ne',
    Real.zero_rpow (div_pos two_pos hp0).ne']
lemma cfil_interior_reduce {p α : ℝ} (hp : 1 < p) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧
      (1 + ((2 * α ^ (p / 2) * (1 - α) ^ (p / 2)) / (α ^ p + (1 - α) ^ p)) ^ (2 / p)) ^
        (p - 1) * (α ^ p + (1 - α) ^ p) =
      ((1 + u ^ (2 * p)) ^ (2 / p) + 2 ^ (2 / p) * u ^ 2) ^ (p - 1) *
        (1 + u ^ (2 * p)) ^ (-(p - 2) / p) * (1 + u ^ 2) ^ (-p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  suffices hsym : ∀ β ∈ Set.Ioo (0 : ℝ) 1, 1 - β ≤ β →
      ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧
        (1 + ((2 * β ^ (p / 2) * (1 - β) ^ (p / 2)) / (β ^ p + (1 - β) ^ p)) ^ (2 / p)) ^
          (p - 1) * (β ^ p + (1 - β) ^ p) =
        ((1 + u ^ (2 * p)) ^ (2 / p) + 2 ^ (2 / p) * u ^ 2) ^ (p - 1) *
          (1 + u ^ (2 * p)) ^ (-(p - 2) / p) * (1 + u ^ 2) ^ (-p) by
    rcases le_or_gt (1 - α) α with hle | hgt
    · exact hsym α hα hle
    · obtain ⟨u, hu0, hu1, heq⟩ := hsym (1 - α) ⟨sub_pos.mpr hα.2, by linarith [hα.1]⟩ (by linarith)
      exact ⟨u, hu0, hu1, by rwa [sub_sub_cancel, mul_assoc 2, mul_comm ((1 - α) ^ (p / 2)),
        ← mul_assoc 2, add_comm ((1 - α) ^ p)] at heq⟩
  intro β hβ hβ_ge
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  set u : ℝ := ((1 - β) / β) ^ (1 / 2 : ℝ) with hu_def
  have hu : 0 < u := Real.rpow_pos_of_pos (div_pos h1β hβ.1) _
  have hu_sq : u ^ 2 = (1 - β) / β := by
    rw [hu_def, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos h1β hβ.1).le]; norm_num
  have hu1 : u ≤ 1 := by
    have : u ^ 2 ≤ 1 := by rw [hu_sq]; exact (div_le_one hβ.1).mpr hβ_ge
    nlinarith only [hu, this]
  refine ⟨u, hu, hu1, ?_⟩
  have h1u2 : 0 < 1 + u ^ 2 := by positivity
  have h1u2p : 0 < 1 + u ^ (2 * p) := by positivity
  have hα_eq : β = (1 + u ^ 2)⁻¹ := by
    have : 1 + u ^ 2 = β⁻¹ := by rw [hu_sq]; field_simp [hβ.1.ne']; ring
    rw [this, inv_inv]
  have h1α_eq : 1 - β = u ^ 2 * (1 + u ^ 2)⁻¹ := by
    have : 1 - β = u ^ 2 * β := by rw [hu_sq]; field_simp [hβ.1.ne']
    rw [this, hα_eq]
  have hinv_p : ((1 + u ^ 2)⁻¹) ^ p = (1 + u ^ 2) ^ (-p) := by
    rw [Real.inv_rpow h1u2.le, Real.rpow_neg h1u2.le]
  have hsum : β ^ p + (1 - β) ^ p = (1 + u ^ (2 * p)) * (1 + u ^ 2) ^ (-p) := by
    rw [h1α_eq, hα_eq, Real.mul_rpow (sq_nonneg u) (inv_nonneg.mpr h1u2.le), hinv_p,
      ← Real.rpow_natCast u 2, ← Real.rpow_mul hu.le, Nat.cast_ofNat]; ring
  have hmid : β ^ (p / 2) * (1 - β) ^ (p / 2) = u ^ p * (1 + u ^ 2) ^ (-p) := by
    rw [← Real.mul_rpow hβ.1.le h1β.le, h1α_eq, hα_eq,
      show (1 + u ^ 2)⁻¹ * (u ^ 2 * (1 + u ^ 2)⁻¹) = (u * (1 + u ^ 2)⁻¹) ^ 2 by ring,
      ← Real.rpow_natCast (u * (1 + u ^ 2)⁻¹) 2,
      ← Real.rpow_mul (mul_nonneg hu.le (inv_nonneg.mpr h1u2.le)), Nat.cast_ofNat,
      show (2 : ℝ) * (p / 2) = p by ring, Real.mul_rpow hu.le (inv_nonneg.mpr h1u2.le), hinv_p]
  have hfrac : (2 * β ^ (p / 2) * (1 - β) ^ (p / 2)) / (β ^ p + (1 - β) ^ p) =
      (2 * u ^ p) / (1 + u ^ (2 * p)) := by
    rw [mul_assoc 2, hmid, hsum]; field_simp [h1u2p.ne', (Real.rpow_pos_of_pos h1u2 _).ne']
  have h1plus : 1 + ((2 * u ^ p) / (1 + u ^ (2 * p))) ^ (2 / p) =
      ((1 + u ^ (2 * p)) ^ (2 / p) + 2 ^ (2 / p) * u ^ 2) / (1 + u ^ (2 * p)) ^ (2 / p) := by
    rw [Real.div_rpow (by positivity) h1u2p.le, Real.mul_rpow zero_le_two
        (Real.rpow_nonneg hu.le _),
      ← Real.rpow_mul hu.le, mul_div_cancel₀ _ hp0.ne', Real.rpow_two]
    field_simp [(Real.rpow_pos_of_pos h1u2p _).ne']
  rw [hfrac, h1plus, hsum, Real.div_rpow (by positivity) (Real.rpow_nonneg h1u2p.le _),
    ← Real.rpow_mul h1u2p.le, div_mul_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg h1u2p.le]
  have hmul : (1 + u ^ (2 * p)) * (1 + u ^ (2 * p)) ^ (-((2 / p) * (p - 1))) =
      (1 + u ^ (2 * p)) ^ (-(p - 2) / p) := by
    conv_lhs => lhs; rw [← Real.rpow_one (1 + u ^ (2 * p))]
    rw [← Real.rpow_add h1u2p]; congr 1; field_simp [hp0.ne']; ring
  linear_combination ((1 + u ^ (2 * p)) ^ (2 / p) + 2 ^ (2 / p) * u ^ 2) ^ (p - 1) *
    (1 + u ^ 2) ^ (-p) * hmul

private lemma nonneg_of_hasDerivAt_Ici (f f' : ℝ → ℝ) (hf0 : 0 ≤ f 0)
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun s ↦ (hd s).continuousAt).continuousOn
      (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by rw [interior_Ici] at hs; rw [(hd s).deriv]; exact hpos s hs
  exact hf0.trans (hm (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx)
lemma exp_neg_alternating_nonneg :
    ∀ (n : ℕ) {x : ℝ}, 0 ≤ x →
      0 ≤ (-1 : ℝ) ^ n * (Real.exp (-x) - ∑ i ∈ Finset.range n, (-x) ^ i / i.factorial)
  | 0, x, _ => by simp [(Real.exp_pos (-x)).le]
  | n + 1, x, hx => by
    refine nonneg_of_hasDerivAt_Ici
      (fun s ↦ (-1 : ℝ) ^ (n + 1) * (Real.exp (-s) - ∑ i ∈ Finset.range (n + 1),
          (-s) ^ i / (i.factorial : ℝ)))
      (fun s ↦ (-1 : ℝ) ^ n * (Real.exp (-s) - ∑ i ∈ Finset.range n,
          (-s) ^ i / (i.factorial : ℝ)))
      (by rw [Finset.sum_range_succ']; simp) (fun s ↦ ?_)
      (fun s hs ↦ exp_neg_alternating_nonneg n hs.le) hx
    have hsum : HasDerivAt (fun s ↦ ∑ i ∈ Finset.range (n + 1), (-s) ^ i / (i.factorial : ℝ))
        (-∑ i ∈ Finset.range n, (-s) ^ i / (i.factorial : ℝ)) s := by
      have hsum_eq : (fun s ↦ ∑ i ∈ Finset.range (n + 1), (-s) ^ i / (i.factorial : ℝ)) =
          fun s ↦ (∑ i ∈ Finset.range n, (-s) ^ (i + 1) / ((i + 1).factorial : ℝ)) + 1 := by
        ext s; rw [Finset.sum_range_succ']; simp
      rw [hsum_eq, ← Finset.sum_neg_distrib]
      have h_each : ∀ i ∈ Finset.range n,
          HasDerivAt (fun s : ℝ ↦ (-s) ^ (i + 1) / ((i + 1).factorial : ℝ))
            (-((-s) ^ i / (i.factorial : ℝ))) s := by
        intro i _
        have h1 : HasDerivAt (fun s ↦ (-s) ^ (i + 1)) ((↑(i + 1) : ℝ) * (-s) ^ i * (-1)) s :=
          (hasDerivAt_neg s).pow (i + 1)
        convert h1.div_const ((i + 1).factorial : ℝ) using 1
        rw [Nat.factorial_succ, Nat.cast_mul]
        field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i),
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)]
      simpa only [Finset.sum_apply] using (HasDerivAt.sum h_each).add_const (1 : ℝ)
    have hexp : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-s)) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
    convert ((hexp.sub hsum).const_mul ((-1 : ℝ) ^ (n + 1))) using 1
    rw [pow_succ']; ring
lemma exp_neg_le_poly2 {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h := exp_neg_alternating_nonneg 3 hx
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h
  linarith only [h]
lemma exp_neg_ge_poly3 {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  have h := exp_neg_alternating_nonneg 4 hx
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h
  linarith only [h]
lemma exp_neg_le_poly6 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 := by
  have h := exp_neg_alternating_nonneg 7 hx
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h
  linarith only [h]
lemma exp_neg_ge_poly7 {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 - x ^ 7 / 5040 ≤
      Real.exp (-x) := by
  have h := exp_neg_alternating_nonneg 8 hx
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h
  linarith only [h]
lemma exp_ge_sum7 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h
  linarith only [h]
lemma cosh_eq_half_exp (z : ℝ) :
    Real.cosh z = (1 / 2 : ℝ) * Real.exp z * (1 + Real.exp (-2 * z)) := by
  rw [Real.cosh_eq, show Real.exp (-z) = Real.exp z * Real.exp (-2 * z) by
    rw [← Real.exp_add]; congr 1; ring]; ring
lemma log_two_bounds : 69314 / 100000 ≤ Real.log 2 ∧ Real.log 2 ≤ 7 / 10 := by
  refine ⟨?_, ?_⟩
  · rw [Real.le_log_iff_exp_le zero_lt_two]
    have h := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 69314 / 100000) (by norm_num) (n := 7)
      (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h
    linarith only [h]
  · rw [Real.log_le_iff_le_exp zero_lt_two]
    have h := exp_ge_sum7 (by norm_num : (0 : ℝ) ≤ 7 / 10); norm_num at h; linarith only [h]
lemma log_two_le_tight : Real.log 2 ≤ 69315 / 100000 := by
  rw [Real.log_le_iff_le_exp zero_lt_two]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 69315 / 100000) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h
  linarith only [h]
lemma log_cosh_bounds (z : ℝ) :
    z - Real.log 2 ≤ Real.log (Real.cosh z) ∧
      Real.log (Real.cosh z) ≤ z - Real.log 2 + Real.exp (-2 * z) := by
  have heq : Real.log (Real.cosh z) = z - Real.log 2 + Real.log (1 + Real.exp (-2 * z)) := by
    rw [cosh_eq_half_exp, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (Real.exp_ne_zero z), one_div, Real.log_inv, Real.log_exp]; ring
  rw [heq]
  have h1 : 0 ≤ Real.log (1 + Real.exp (-2 * z)) :=
    Real.log_nonneg (by linarith [Real.exp_pos (-2 * z)])
  have h2 : Real.log (1 + Real.exp (-2 * z)) ≤ Real.exp (-2 * z) := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-2 * z) by positivity)]
  exact ⟨by linarith only [h1], by linarith only [h2]⟩

/-- Auxiliary log-cosh function $\Phi(r, t)$ in the Carlen–Frank–Ivanisvili–Lieb proof. -/
@[expose] def cfilPhi (r t : ℝ) : ℝ :=
  (2 - r) * Real.log ((Real.cosh t) ^ r + 1) + r * (r - 1) * Real.log (Real.cosh t) -
    2 * Real.log (Real.cosh (r * t / 2)) - (2 - r) * Real.log 2

/-- Unfolding lemma for `cfilPhi`. -/
lemma cfilPhi_def (r t : ℝ) :
    cfilPhi r t = (2 - r) * Real.log ((Real.cosh t) ^ r + 1) +
      r * (r - 1) * Real.log (Real.cosh t) -
      2 * Real.log (Real.cosh (r * t / 2)) - (2 - r) * Real.log 2 := rfl

/-- Derivative numerator $\tilde{H}(r, t)$ appearing in $\partial_t \Phi(r, t)$. -/
@[expose] def cfilHtilde (r t : ℝ) : ℝ :=
  (2 - r) * (Real.exp (r * t) - Real.exp (-2 * t)) -
    (r + 2 * (Real.cosh t) ^ r) * (1 - Real.exp (-(2 - r) * t))

/-- Unfolding lemma for `cfilHtilde`. -/
lemma cfilHtilde_def (r t : ℝ) :
    cfilHtilde r t = (2 - r) * (Real.exp (r * t) - Real.exp (-2 * t)) -
      (r + 2 * (Real.cosh t) ^ r) * (1 - Real.exp (-(2 - r) * t)) := rfl
lemma cfilPhi_zero (r : ℝ) : cfilPhi r 0 = 0 := by
  simp only [cfilPhi, Real.cosh_zero, Real.one_rpow, mul_zero, zero_div, Real.log_one, sub_zero]
  norm_num
lemma hasDerivAt_cfilPhi (r t : ℝ) :
    HasDerivAt (cfilPhi r)
      (-r * Real.exp ((1 - r / 2) * t) * cfilHtilde r t /
        (4 * ((Real.cosh t) ^ r + 1) * Real.cosh t * Real.cosh (r * t / 2))) t := by
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  have hcr : 0 < (Real.cosh t) ^ r + 1 := by positivity
  have hch : 0 < Real.cosh (r * t / 2) := Real.cosh_pos _
  have hd1 : HasDerivAt (fun s ↦ (2 - r) * Real.log ((Real.cosh s) ^ r + 1))
      ((2 - r) * (r * (Real.cosh t) ^ (r - 1) * Real.sinh t / ((Real.cosh t) ^ r + 1))) t := by
    have hpow : HasDerivAt (fun s ↦ (Real.cosh s) ^ r + 1)
        (r * (Real.cosh t) ^ (r - 1) * Real.sinh t) t := by
      convert ((Real.hasDerivAt_cosh t).rpow_const (Or.inl hc.ne')).add_const 1 using 1; ring
    exact (hpow.log hcr.ne').const_mul (2 - r)
  have hd2 : HasDerivAt (fun s ↦ r * (r - 1) * Real.log (Real.cosh s))
      (r * (r - 1) * (Real.sinh t / Real.cosh t)) t :=
    ((Real.hasDerivAt_cosh t).log hc.ne').const_mul (r * (r - 1))
  have hd3 : HasDerivAt (fun s ↦ 2 * Real.log (Real.cosh (r * s / 2)))
      (2 * (Real.sinh (r * t / 2) * (r / 2) / Real.cosh (r * t / 2))) t := by
    have hlin : HasDerivAt (fun s ↦ r * s / 2) (r / 2) t := by
      convert (hasDerivAt_id t).mul_const (r / 2) using 1
      · ext s; dsimp; ring
      · simp
    have hcomp : HasDerivAt (fun s ↦ Real.cosh (r * s / 2))
        (Real.sinh (r * t / 2) * (r / 2)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cosh (r * t / 2)).comp t hlin
    exact (hcomp.log hch.ne').const_mul 2
  have hd : HasDerivAt (cfilPhi r)
      ((2 - r) * (r * (Real.cosh t) ^ (r - 1) * Real.sinh t / ((Real.cosh t) ^ r + 1)) +
        r * (r - 1) * (Real.sinh t / Real.cosh t) -
        2 * (Real.sinh (r * t / 2) * (r / 2) / Real.cosh (r * t / 2))) t := by
    convert ((hd1.add hd2).sub hd3).sub_const ((2 - r) * Real.log 2) using 1
    ext x; rfl
  convert hd using 1
  dsimp only [cfilHtilde]
  have hcr_split : (Real.cosh t) ^ (r - 1) * Real.cosh t = (Real.cosh t) ^ r := by
    rw [← Real.rpow_add_one hc.ne', sub_add_cancel]
  field_simp [hcr.ne', hc.ne', hch.ne']
  rw [show (2 - r) * Real.cosh t * (Real.cosh t) ^ (r - 1) =
    (2 - r) * ((Real.cosh t) ^ (r - 1) * Real.cosh t) by ring, hcr_split]
  set C := (Real.cosh t) ^ r
  have he0 : Real.exp ((2 - r) * t / 2) = Real.exp ((1 - r / 2) * t) := by congr 1; ring
  have he4 : Real.exp ((1 - r / 2) * t) = Real.exp t * Real.exp (-(r * t / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hert : Real.exp (r * t) = Real.exp (r * t / 2) * Real.exp (r * t / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hem2t : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hem2rt : Real.exp (-(2 - r) * t) =
      Real.exp (-t) * Real.exp (-t) * Real.exp (r * t / 2) * Real.exp (r * t / 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [he0, he4, hert, Real.cosh_eq t, Real.sinh_eq t,
    Real.cosh_eq (r * t / 2), Real.sinh_eq (r * t / 2),
    show Real.exp (-((2 - r) * t)) = Real.exp (-(2 - r) * t) by congr 1; ring,
    show Real.exp (-(2 * t)) = Real.exp (-2 * t) by congr 1; ring, hem2t, hem2rt,
    Real.exp_neg (r * t / 2), Real.exp_neg t]
  field_simp [(Real.exp_pos (r * t / 2)).ne', (Real.exp_pos t).ne']; ring
lemma cfilPhi_antitoneOn_of_Htilde_nonneg {r a b : ℝ} (hr0 : 0 < r)
    (hH : ∀ z ∈ Set.Ioo a b, 0 ≤ cfilHtilde r z) : AntitoneOn (cfilPhi r) (Set.Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_cfilPhi r z).continuousAt).continuousOn
    (fun z _ ↦ (hasDerivAt_cfilPhi r z).differentiableAt.differentiableWithinAt) fun z hz ↦ ?_
  rw [interior_Icc] at hz; rw [(hasDerivAt_cfilPhi r z).deriv]
  have hden : 0 < 4 * ((Real.cosh z) ^ r + 1) * Real.cosh z * Real.cosh (r * z / 2) := by
    have := Real.cosh_pos z; have := Real.cosh_pos (r * z / 2); positivity
  have hnum : -r * Real.exp ((1 - r / 2) * z) * cfilHtilde r z ≤ 0 := by
    have : 0 ≤ r * Real.exp ((1 - r / 2) * z) * cfilHtilde r z :=
      mul_nonneg (mul_nonneg hr0.le (Real.exp_pos _).le) (hH z hz)
    linarith only [this]
  exact div_nonpos_of_nonpos_of_nonneg hnum hden.le

lemma cfilPhi_monotoneOn_of_Htilde_nonpos {r a b : ℝ} (hr0 : 0 < r)
    (hH : ∀ z ∈ Set.Ioo a b, cfilHtilde r z ≤ 0) : MonotoneOn (cfilPhi r) (Set.Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_cfilPhi r z).continuousAt).continuousOn
    (fun z _ ↦ (hasDerivAt_cfilPhi r z).differentiableAt.differentiableWithinAt) fun z hz ↦ ?_
  rw [interior_Icc] at hz; rw [(hasDerivAt_cfilPhi r z).deriv]
  have hden : 0 < 4 * ((Real.cosh z) ^ r + 1) * Real.cosh z * Real.cosh (r * z / 2) := by
    have := Real.cosh_pos z; have := Real.cosh_pos (r * z / 2); positivity
  have hnum : 0 ≤ -r * Real.exp ((1 - r / 2) * z) * cfilHtilde r z := by
    have : r * Real.exp ((1 - r / 2) * z) * cfilHtilde r z ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr0.le (Real.exp_pos _).le) (hH z hz)
    linarith only [this]
  exact div_nonneg hnum hden.le

lemma cfilPhi_tendsto_zero {r : ℝ} (hr0 : 0 < r) : Tendsto (cfilPhi r) atTop (𝓝 0) := by
  have heq : ∀ z : ℝ, cfilPhi r z = (2 - r) * Real.log (1 + (Real.cosh z) ^ (-r)) +
      r * Real.log (1 + Real.exp (-2 * z)) - 2 * Real.log (1 + Real.exp (-r * z)) := by
    intro z
    have hc : 0 < Real.cosh z := Real.cosh_pos z
    have h1 : (Real.cosh z) ^ r + 1 = (Real.cosh z) ^ r * (1 + (Real.cosh z) ^ (-r)) := by
      rw [mul_add, mul_one, ← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero]
    have hlogc : Real.log (Real.cosh z) = z - Real.log 2 + Real.log (1 + Real.exp (-2 * z)) := by
      rw [cosh_eq_half_exp, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (Real.exp_ne_zero z), one_div, Real.log_inv, Real.log_exp]; ring
    have hlogch : Real.log (Real.cosh (r * z / 2)) =
        r * z / 2 - Real.log 2 + Real.log (1 + Real.exp (-r * z)) := by
      rw [cosh_eq_half_exp, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (Real.exp_ne_zero _), one_div, Real.log_inv, Real.log_exp,
        show -2 * (r * z / 2) = -r * z by ring]; ring
    rw [cfilPhi_def, h1, Real.log_mul (Real.rpow_pos_of_pos hc r).ne' (by positivity),
      Real.log_rpow hc, hlogc, hlogch]; ring
  have hcosh_tend : Tendsto Real.cosh atTop atTop :=
    tendsto_atTop_mono (fun z ↦ show (1 / 2) * Real.exp z ≤ Real.cosh z by
      rw [Real.cosh_eq]; linarith only [Real.exp_pos (-z)])
      (tendsto_const_nhds.pos_mul_atTop (by norm_num) Real.tendsto_exp_atTop)
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_rpow_neg_atTop hr0).comp hcosh_tend)
  have h2 := (tendsto_const_nhds (x := (1 : ℝ))).add (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)))
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).add (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr0)))
  have hlim : Tendsto (fun z ↦ (2 - r) * Real.log (1 + (Real.cosh z) ^ (-r)) +
      r * Real.log (1 + Real.exp (-2 * z)) -
      2 * Real.log (1 + Real.exp (-r * z))) atTop (𝓝 0) := by
    simpa [neg_mul] using (((h1.log (by norm_num)).const_mul (2 - r)).add
      ((h2.log (by norm_num)).const_mul r)).sub ((h3.log (by norm_num)).const_mul 2)
  exact hlim.congr fun z ↦ (heq z).symm

lemma log_cfil_unit_eq_cfilPhi {p u : ℝ} (hp0 : 0 < p) (hu0 : 0 < u) :
    Real.log (((1 + u ^ (2 * p)) ^ (2 / p) + 2 ^ (2 / p) * u ^ 2) ^ (p - 1) *
      (1 + u ^ (2 * p)) ^ (-(p - 2) / p) * (1 + u ^ 2) ^ (-p)) =
      (p / 2) * cfilPhi (2 / p) (p * (-Real.log u)) := by
  set r := 2 / p
  set t := -Real.log u
  have hu_exp : u = Real.exp (-t) := by dsimp only [t]; rw [neg_neg, Real.exp_log hu0]
  have h1u2 : 0 < 1 + u ^ 2 := by positivity
  have h1u2p : 0 < 1 + u ^ (2 * p) := by positivity
  have h1u2_eq : 1 + u ^ 2 = 2 * Real.exp (-t) * Real.cosh (r * (p * t) / 2) := by
    have he1 : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have he2 : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsq : u ^ 2 = Real.exp (-2 * t) := by
      rw [hu_exp, sq, ← Real.exp_add]; congr 1; ring
    rw [hsq, ← he1, ← he2, Real.cosh_eq,
      show r * (p * t) / 2 = t by dsimp only [r]; field_simp [hp0.ne']]; ring
  have h1u2p_eq : 1 + u ^ (2 * p) = 2 * Real.exp (-p * t) * Real.cosh (p * t) := by
    have he1 : Real.exp (-p * t) * Real.exp (p * t) = 1 := by
      rw [← Real.exp_add, show -p * t + p * t = 0 by ring, Real.exp_zero]
    have he2 : Real.exp (-p * t) * Real.exp (-(p * t)) = Real.exp (-2 * (p * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpow : u ^ (2 * p) = Real.exp (-2 * (p * t)) := by
      rw [hu_exp, ← Real.exp_mul]; congr 1; ring
    rw [hpow, ← he1, ← he2, Real.cosh_eq]; ring
  have hS_eq : (1 + u ^ (2 * p)) ^ r + 2 ^ r * u ^ 2 =
      2 ^ r * Real.exp (-2 * t) * ((Real.cosh (p * t)) ^ r + 1) := by
    rw [h1u2p_eq, Real.mul_rpow (by positivity) (Real.cosh_pos _).le,
      Real.mul_rpow zero_le_two (Real.exp_pos _).le, ← Real.exp_mul, hu_exp,
      show Real.exp (-t) ^ 2 = Real.exp (-2 * t) by rw [sq, ← Real.exp_add]; congr 1; ring,
      show -p * t * r = -2 * t by dsimp only [r]; field_simp [hp0.ne']]; ring
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow h1u2p, Real.log_rpow h1u2,
    hS_eq, h1u2p_eq, h1u2_eq,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (Real.exp_ne_zero _),
    Real.log_rpow zero_lt_two, Real.log_exp,
    Real.log_mul (by positivity) (Real.cosh_pos _).ne', Real.log_mul (by norm_num)
      (Real.exp_ne_zero _), Real.log_exp,
    Real.log_mul (by positivity) (Real.cosh_pos _).ne', Real.log_mul (by norm_num)
      (Real.exp_ne_zero _), Real.log_exp, cfilPhi_def]
  dsimp only [r]; field_simp [hp0.ne']; ring

lemma hasDerivAt_cfilHtilde (r t : ℝ) :
    HasDerivAt (cfilHtilde r)
      ((2 - r) * (r * Real.exp (r * t) + 2 * Real.exp (-2 * t)) -
        2 * r * (Real.cosh t) ^ (r - 1) * Real.sinh t * (1 - Real.exp (-(2 - r) * t)) -
        (r + 2 * (Real.cosh t) ^ r) * (2 - r) * Real.exp (-(2 - r) * t)) t := by
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  have hd1 : HasDerivAt (fun s ↦ (2 - r) * (Real.exp (r * s) - Real.exp (-2 * s)))
      ((2 - r) * (r * Real.exp (r * t) + 2 * Real.exp (-2 * t))) t := by
    have ha : HasDerivAt (fun s ↦ Real.exp (r * s)) (r * Real.exp (r * t)) t := by
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (r * t)).comp t
        ((hasDerivAt_id t).const_mul r)
    have hb : HasDerivAt (fun s ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-2 * t)).comp t
        ((hasDerivAt_id t).const_mul (-2))
    convert (ha.sub hb).const_mul (2 - r) using 1; ring
  have hd2 : HasDerivAt (fun s ↦ r + 2 * (Real.cosh s) ^ r)
      (2 * r * (Real.cosh t) ^ (r - 1) * Real.sinh t) t := by
    convert (((Real.hasDerivAt_cosh t).rpow_const (Or.inl hc.ne')).const_mul 2).const_add r
      using 1; ring
  have hd3 : HasDerivAt (fun s ↦ 1 - Real.exp (-(2 - r) * s))
      ((2 - r) * Real.exp (-(2 - r) * t)) t := by
    have ha : HasDerivAt (fun s ↦ Real.exp (-(2 - r) * s))
        (-(2 - r) * Real.exp (-(2 - r) * t)) t := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (-(2 - r) * t)).comp t ((hasDerivAt_id t).const_mul (-(2 - r)))
    convert ha.const_sub 1 using 1; ring
  change HasDerivAt (fun s ↦ cfilHtilde r s) _ t
  simp_rw [cfilHtilde_def]; convert hd1.sub (hd2.mul hd3) using 1; ring
private lemma cosh_rpow_le_quad {r t : ℝ} (hr1 : 1 < r) (hr2 : r < 2) :
    (Real.cosh t) ^ r ≤ (2 - r) * Real.cosh t + (r - 1) * (Real.cosh t) ^ 2 := by
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  have h := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hr2.le) (sub_nonneg.mpr hr1.le)
    hc.le (sq_nonneg (Real.cosh t)) (by ring)
  have heq : (Real.cosh t) ^ (2 - r) * ((Real.cosh t) ^ 2) ^ (r - 1) = (Real.cosh t) ^ r := by
    rw [← Real.rpow_natCast (Real.cosh t) 2, ← Real.rpow_mul hc.le, ← Real.rpow_add hc]
    congr 1; push_cast; ring
  rwa [heq] at h
private lemma cosh_ub_of_half {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    Real.cosh t ≤ 1 + t ^ 2 / 2 + t ^ 4 / 24 + t ^ 6 / 680 := by
  have hp := Real.exp_bound' ht0.le (by linarith only [ht1]) (n := 7) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hp; norm_num at hp
  have hm := exp_neg_le_poly6 ht0.le
  have ht7 : t ^ 7 ≤ (1 / 2) * t ^ 6 := by
    calc t ^ 7 = t * t ^ 6 := by ring
      _ ≤ (1 / 2) * t ^ 6 := by gcongr
  rw [Real.cosh_eq]; nlinarith only [hp, hm, ht7, pow_nonneg ht0.le 5, pow_nonneg ht0.le 6]

private lemma cfil_poly_small (u t : ℝ) :
    (1 + (u + 1) * t + ((u + 1) * t) ^ 2 / 2 + ((u + 1) * t) ^ 3 / 6 +
        ((u + 1) * t) ^ 4 / 24 + ((u + 1) * t) ^ 5 / 120 + ((u + 1) * t) ^ 6 / 720) -
      (1 - 2 * t + 2 * t ^ 2 - (4 / 3) * t ^ 3 + (2 / 3) * t ^ 4 -
        (4 / 15) * t ^ 5 + (4 / 45) * t ^ 6) -
      ((u + 3) + (u + 1) * t ^ 2 + ((1 - u) / 12 + 2 * u / 3) * t ^ 4 +
        ((1 - u) / 340 + u / 10) * t ^ 6) *
        (t - (1 - u) * t ^ 2 / 2 + (1 - u) ^ 2 * t ^ 3 / 6 -
          (1 - u) ^ 3 * t ^ 4 / 24 + (1 - u) ^ 4 * t ^ 5 / 120 -
          (1 - u) ^ 5 * t ^ 6 / 720 + (1 - u) ^ 6 * t ^ 7 / 5040) =
    u * t ^ 3 * ((u + 1) / 3 - (1 - u ^ 2) / 6 * t +
        (3 * u ^ 3 - 2 * u ^ 2 + 8 * u - 17) / 60 * t ^ 2 +
        (4 * u ^ 4 - 5 * u ^ 3 + 30 * u ^ 2 - 85 * u + 56) / 360 * t ^ 3) +
      t ^ 7 * (((1 - u) / 340 + u / 10) * (-1 + (1 - u) * t / 2 - (1 - u) ^ 2 * t ^ 2 / 6 +
          (1 - u) ^ 3 * t ^ 3 / 24 - (1 - u) ^ 4 * t ^ 4 / 120 +
          (1 - u) ^ 5 * t ^ 5 / 720 - (1 - u) ^ 6 * t ^ 6 / 5040) -
        ((1 - u) / 12 + 2 * u / 3) * ((1 - u) ^ 2 / 6 - (1 - u) ^ 3 * t / 24 +
          (1 - u) ^ 4 * t ^ 2 / 120 - (1 - u) ^ 5 * t ^ 3 / 720 + (1 - u) ^ 6 * t ^ 4 / 5040) -
        (u + 1) * ((1 - u) ^ 4 / 120 - (1 - u) ^ 5 * t / 720 + (1 - u) ^ 6 * t ^ 2 / 5040) -
        (u + 3) * ((1 - u) ^ 6 / 5040)) := by ring

private lemma cfilHtilde_pos_of_Ioc_half_hi {r t : ℝ} (hr_lo : 3 / 2 ≤ r) (hr2 : r < 2)
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < cfilHtilde r t := by
  have hr1 : 1 < r := by linarith only [hr_lo]
  have h2r : 0 < 2 - r := sub_pos.mpr hr2
  have hr1' : 0 < r - 1 := sub_pos.mpr hr1
  have hub_x : 1 - Real.exp (-((2 - r) * t)) ≤
      (2 - r) * t - ((2 - r) * t) ^ 2 / 2 + ((2 - r) * t) ^ 3 / 6 -
        ((2 - r) * t) ^ 4 / 24 + ((2 - r) * t) ^ 5 / 120 -
        ((2 - r) * t) ^ 6 / 720 + ((2 - r) * t) ^ 7 / 5040 := by
    linarith only [exp_neg_ge_poly7 (mul_pos h2r ht0).le]
  have hem2t : Real.exp (-2 * t) ≤ 1 - 2 * t + 2 * t ^ 2 - (4 / 3) * t ^ 3 +
      (2 / 3) * t ^ 4 - (4 / 15) * t ^ 5 + (4 / 45) * t ^ 6 := by
    have h := exp_neg_le_poly6 (show 0 ≤ 2 * t by positivity)
    rw [show -(2 * t) = -2 * t by ring] at h; linarith only [h]
  have hcosh_ub := cosh_ub_of_half ht0 ht1
  have hcosh_sq : (Real.cosh t) ^ 2 ≤ 1 + t ^ 2 + t ^ 4 / 3 + t ^ 6 / 20 := by
    have h1 : (Real.cosh t) ^ 2 ≤ (1 + t ^ 2 / 2 + t ^ 4 / 24 + t ^ 6 / 680) ^ 2 := by gcongr
    have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith only [ht0, ht1]
    have ht8 : t ^ 8 ≤ (1 / 4) * t ^ 6 := by
      calc t ^ 8 = t ^ 2 * t ^ 6 := by ring
        _ ≤ (1 / 4) * t ^ 6 := by gcongr
    have ht10 : t ^ 10 ≤ (1 / 4) * t ^ 8 := by
      calc t ^ 10 = t ^ 2 * t ^ 8 := by ring
        _ ≤ (1 / 4) * t ^ 8 := by gcongr
    have ht12 : t ^ 12 ≤ (1 / 4) * t ^ 10 := by
      calc t ^ 12 = t ^ 2 * t ^ 10 := by ring
        _ ≤ (1 / 4) * t ^ 10 := by gcongr
    have hsq : (1 + t ^ 2 / 2 + t ^ 4 / 24 + t ^ 6 / 680) ^ 2 =
        1 + t ^ 2 + t ^ 4 * (1 / 3) + t ^ 6 * (91 / 2040) + t ^ 8 * (157 / 48960) +
          t ^ 10 * (1 / 8160) + t ^ 12 * (1 / 462400) := by ring
    nlinarith only [h1, hsq, ht8, ht10, ht12, pow_nonneg ht0.le 6, pow_nonneg ht0.le 8,
      pow_nonneg ht0.le 10, pow_nonneg ht0.le 12]
  have hcoshr : (Real.cosh t) ^ r ≤
      (2 - r) * (1 + t ^ 2 / 2 + t ^ 4 / 24 + t ^ 6 / 680) +
        (r - 1) * (1 + t ^ 2 + t ^ 4 / 3 + t ^ 6 / 20) := by
    have h := cosh_rpow_le_quad (t := t) hr1 hr2
    nlinarith only [h, h2r, hr1', hcosh_ub, hcosh_sq]
  have h1mx_nn : 0 ≤ 1 - Real.exp (-((2 - r) * t)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [h2r, ht0]))
  have hmain : (r + 2 * ((2 - r) * (1 + t ^ 2 / 2 + t ^ 4 / 24 + t ^ 6 / 680) +
        (r - 1) * (1 + t ^ 2 + t ^ 4 / 3 + t ^ 6 / 20))) *
      ((2 - r) * t - ((2 - r) * t) ^ 2 / 2 + ((2 - r) * t) ^ 3 / 6 -
        ((2 - r) * t) ^ 4 / 24 + ((2 - r) * t) ^ 5 / 120 -
        ((2 - r) * t) ^ 6 / 720 + ((2 - r) * t) ^ 7 / 5040) <
      (2 - r) * (1 + r * t + (r * t) ^ 2 / 2 + (r * t) ^ 3 / 6 + (r * t) ^ 4 / 24 +
        (r * t) ^ 5 / 120 + (r * t) ^ 6 / 720 -
        (1 - 2 * t + 2 * t ^ 2 - (4 / 3) * t ^ 3 + (2 / 3) * t ^ 4 -
          (4 / 15) * t ^ 5 + (4 / 45) * t ^ 6)) := by
    have hfac : (r + 2 * ((2 - r) * (1 + t ^ 2 / 2 + t ^ 4 / 24 + t ^ 6 / 680) +
        (r - 1) * (1 + t ^ 2 + t ^ 4 / 3 + t ^ 6 / 20))) *
        ((2 - r) * t - ((2 - r) * t) ^ 2 / 2 + ((2 - r) * t) ^ 3 / 6 -
          ((2 - r) * t) ^ 4 / 24 + ((2 - r) * t) ^ 5 / 120 -
          ((2 - r) * t) ^ 6 / 720 + ((2 - r) * t) ^ 7 / 5040) =
        (2 - r) * (((r + 2) + r * t ^ 2 + ((2 - r) / 12 + 2 * (r - 1) / 3) * t ^ 4 +
          ((2 - r) / 340 + (r - 1) / 10) * t ^ 6) *
          (t - (2 - r) * t ^ 2 / 2 + (2 - r) ^ 2 * t ^ 3 / 6 -
            (2 - r) ^ 3 * t ^ 4 / 24 + (2 - r) ^ 4 * t ^ 5 / 120 -
            (2 - r) ^ 5 * t ^ 6 / 720 + (2 - r) ^ 6 * t ^ 7 / 5040)) := by ring
    rw [hfac]; refine mul_lt_mul_of_pos_left ?_ h2r
    have hid := cfil_poly_small (r - 1) t
    rw [show r - 1 + 1 = r by ring, show 1 - (r - 1) = 2 - r by ring,
      show r - 1 + 3 = r + 2 by ring] at hid
    have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith only [ht0, ht1]
    have ht4 : t ^ 4 ≤ 1 / 16 := by nlinarith only [ht0, ht1, ht2]
    have ht7 : t ^ 7 ≤ (1 / 16) * t ^ 3 := by
      calc t ^ 7 = t ^ 4 * t ^ 3 := by ring
        _ ≤ (1 / 16) * t ^ 3 := by gcongr
    have h2rt : 0 ≤ (2 - r) * t := by positivity
    have h2rt1 : (2 - r) * t ≤ 1 := by nlinarith only [h2r, hr1', ht0, ht1]
    have hp1 : 1 / 40 ≤ r / 3 - (1 - (r - 1) ^ 2) / 6 * t +
        (3 * (r - 1) ^ 3 - 2 * (r - 1) ^ 2 + 8 * (r - 1) - 17) / 60 * t ^ 2 +
        (4 * (r - 1) ^ 4 - 5 * (r - 1) ^ 3 + 30 * (r - 1) ^ 2 -
          85 * (r - 1) + 56) / 360 * t ^ 3 := by
      have ha : (-1 / 6 : ℝ) ≤ -(1 - (r - 1) ^ 2) / 6 := by
        nlinarith only [hr1', h2r, sq_nonneg (r - 1)]
      have hb : (-17 / 60 : ℝ) ≤
          (3 * (r - 1) ^ 3 - 2 * (r - 1) ^ 2 + 8 * (r - 1) - 17) / 60 := by
        nlinarith only [hr1', h2r, sq_nonneg (r - 1), pow_pos hr1' 3]
      have hc : (-1 / 4 : ℝ) ≤
          (4 * (r - 1) ^ 4 - 5 * (r - 1) ^ 3 + 30 * (r - 1) ^ 2 - 85 * (r - 1) + 56) / 360 := by
        nlinarith only [hr1', h2r, sq_nonneg (r - 1), pow_pos hr1' 3, pow_pos hr1' 4]
      nlinarith only [hr1', h2r, ht0, ht1, ht2, show t ^ 3 ≤ 1 / 8 by nlinarith only [ht0, ht1,
          ht2], ha, hb, hc, sq_nonneg t, pow_nonneg ht0.le 3]
    have hq1 : (-1 : ℝ) ≤ -1 + (2 - r) * t / 2 - (2 - r) ^ 2 * t ^ 2 / 6 +
        (2 - r) ^ 3 * t ^ 3 / 24 - (2 - r) ^ 4 * t ^ 4 / 120 +
        (2 - r) ^ 5 * t ^ 5 / 720 - (2 - r) ^ 6 * t ^ 6 / 5040 := by
      have ha : (2 - r) ^ 2 * t ^ 2 / 6 ≤ (2 - r) * t / 2 := by nlinarith only [h2rt, h2rt1]
      have hb : (2 - r) ^ 4 * t ^ 4 / 120 ≤ (2 - r) ^ 3 * t ^ 3 / 24 := by
        nlinarith only [h2rt, h2rt1, show 0 ≤ (2 - r) ^ 3 * t ^ 3 by positivity]
      have hc : (2 - r) ^ 6 * t ^ 6 / 5040 ≤ (2 - r) ^ 5 * t ^ 5 / 720 := by
        nlinarith only [h2rt, h2rt1, show 0 ≤ (2 - r) ^ 5 * t ^ 5 by positivity]
      linarith only [ha, hb, hc]
    have hq2 : 0 ≤ (2 - r) ^ 2 / 6 - (2 - r) ^ 3 * t / 24 +
        (2 - r) ^ 4 * t ^ 2 / 120 - (2 - r) ^ 5 * t ^ 3 / 720 + (2 - r) ^ 6 * t ^ 4 / 5040 := by
      have h2 : 0 ≤ (2 - r) ^ 2 := sq_nonneg _
      have h4 : 0 ≤ (2 - r) ^ 4 * t ^ 2 := by positivity
      have h6 : 0 ≤ (2 - r) ^ 6 * t ^ 4 := by positivity
      have h3 : (2 - r) ^ 3 * t / 24 ≤ (2 - r) ^ 2 / 24 := by nlinarith only [h2rt, h2rt1, h2]
      have h5 : (2 - r) ^ 5 * t ^ 3 / 720 ≤ (2 - r) ^ 4 * t ^ 2 / 720 := by
        nlinarith only [h2rt, h2rt1, h4]
      linarith only [h2, h3, h4, h5, h6]
    have h2r_half : 2 - r ≤ 1 / 2 := by linarith only [hr_lo]
    have hr2_ub : (2 - r) ^ 2 ≤ 1 / 4 := by nlinarith only [h2r, h2r_half]
    have hr4_ub : (2 - r) ^ 4 ≤ 1 / 16 := by nlinarith only [hr2_ub, sq_nonneg (2 - r)]
    have hr6_ub : (2 - r) ^ 6 ≤ 1 / 64 := by nlinarith only [hr4_ub, hr2_ub]
    have hq3 : (-1 / 500 : ℝ) ≤ -r * ((2 - r) ^ 4 / 120 - (2 - r) ^ 5 * t / 720 +
        (2 - r) ^ 6 * t ^ 2 / 5040) - (r + 2) * ((2 - r) ^ 6 / 5040) := by
      have hr4 : r * (2 - r) ^ 4 ≤ 2 * (1 / 16) := by
        nlinarith only [hr1', h2r, hr4_ub, pow_nonneg h2r.le 4]
      have hr6 : (r + 2) * (2 - r) ^ 6 ≤ 4 * (1 / 64) := by
        nlinarith only [hr1', h2r, hr6_ub, pow_nonneg h2r.le 6]
      have hr6t2_1 : (2 - r) ^ 6 * t ^ 2 ≤ (1 / 64) * (1 / 4) := by gcongr
      have hr6t2 : r * ((2 - r) ^ 6 * t ^ 2) ≤ 2 * ((1 / 64) * (1 / 4)) := by
        nlinarith only [hr1', h2r, hr6t2_1, show 0 ≤ (2 - r) ^ 6 * t ^ 2 by positivity]
      have ht5_nn : 0 ≤ (2 - r) ^ 5 * t / 720 := by positivity
      have h1 : r * ((2 - r) ^ 4 / 120 - (2 - r) ^ 5 * t / 720 + (2 - r) ^ 6 * t ^ 2 / 5040) ≤
          r * ((2 - r) ^ 4 / 120 + (2 - r) ^ 6 * t ^ 2 / 5040) :=
        mul_le_mul_of_nonneg_left (by linarith only [ht5_nn]) (by linarith only [hr1'])
      have h2 : r * ((2 - r) ^ 4 / 120 + (2 - r) ^ 6 * t ^ 2 / 5040) =
          r * (2 - r) ^ 4 / 120 + r * ((2 - r) ^ 6 * t ^ 2) / 5040 := by ring
      have h3 : (r + 2) * ((2 - r) ^ 6 / 5040) = (r + 2) * (2 - r) ^ 6 / 5040 := by ring
      linarith only [hr4, hr6, hr6t2, h1, h2, h3]
    have hcA0 : 0 ≤ (2 - r) / 340 + (r - 1) / 10 := by positivity
    have hcA : ((2 - r) / 340 + (r - 1) / 10) ≤ 1 / 10 := by linarith only [h2r, hr1']
    have ha1 : (-(1 / 10 : ℝ)) ≤ ((2 - r) / 340 + (r - 1) / 10) *
        (-1 + (2 - r) * t / 2 - (2 - r) ^ 2 * t ^ 2 / 6 + (2 - r) ^ 3 * t ^ 3 / 24 -
          (2 - r) ^ 4 * t ^ 4 / 120 + (2 - r) ^ 5 * t ^ 5 / 720 -
          (2 - r) ^ 6 * t ^ 6 / 5040) := by
      calc (-(1 / 10 : ℝ)) ≤ ((2 - r) / 340 + (r - 1) / 10) * (-1) := by nlinarith only [hcA]
        _ ≤ _ := by gcongr
    have hb1 : ((2 - r) / 12 + 2 * (r - 1) / 3) *
        ((2 - r) ^ 2 / 6 - (2 - r) ^ 3 * t / 24 + (2 - r) ^ 4 * t ^ 2 / 120 -
          (2 - r) ^ 5 * t ^ 3 / 720 + (2 - r) ^ 6 * t ^ 4 / 5040) ≤ 1 / 35 := by
      have hfac_ub : (2 - r) / 12 + 2 * (r - 1) / 3 ≤ 2 / 3 := by linarith only [h2r]
      have h3_nn : 0 ≤ (2 - r) ^ 3 * t / 24 := by positivity
      have h5_nn : 0 ≤ (2 - r) ^ 5 * t ^ 3 / 720 := by positivity
      have h4_ub : (2 - r) ^ 4 * t ^ 2 ≤ (1 / 16) * (1 / 4) := by gcongr
      have h6_ub : (2 - r) ^ 6 * t ^ 4 ≤ (1 / 64) * (1 / 16) := by gcongr
      have hsum_ub : (2 - r) ^ 2 / 6 - (2 - r) ^ 3 * t / 24 + (2 - r) ^ 4 * t ^ 2 / 120 -
          (2 - r) ^ 5 * t ^ 3 / 720 + (2 - r) ^ 6 * t ^ 4 / 5040 ≤ 3 / 70 := by
        linarith only [hr2_ub, h3_nn, h4_ub, h5_nn, h6_ub]
      have hprod := mul_le_mul hfac_ub hsum_ub hq2 (by norm_num)
      linarith only [hprod]
    have hterm1 : (1 / 40 : ℝ) * ((r - 1) * t ^ 3) ≤
        (r - 1) * t ^ 3 * (r / 3 - (1 - (r - 1) ^ 2) / 6 * t +
          (3 * (r - 1) ^ 3 - 2 * (r - 1) ^ 2 + 8 * (r - 1) - 17) / 60 * t ^ 2 +
          (4 * (r - 1) ^ 4 - 5 * (r - 1) ^ 3 + 30 * (r - 1) ^ 2 -
            85 * (r - 1) + 56) / 360 * t ^ 3) := by
      have h := mul_le_mul_of_nonneg_left hp1 (show 0 ≤ (r - 1) * t ^ 3 by positivity)
      linarith only [h]
    have hrem_poly : (-(1 / 7 : ℝ)) * t ^ 7 ≤
        t ^ 7 * (((2 - r) / 340 + (r - 1) / 10) * (-1 + (2 - r) * t / 2 -
            (2 - r) ^ 2 * t ^ 2 / 6 + (2 - r) ^ 3 * t ^ 3 / 24 - (2 - r) ^ 4 * t ^ 4 / 120 +
            (2 - r) ^ 5 * t ^ 5 / 720 - (2 - r) ^ 6 * t ^ 6 / 5040) -
          ((2 - r) / 12 + 2 * (r - 1) / 3) * ((2 - r) ^ 2 / 6 - (2 - r) ^ 3 * t / 24 +
            (2 - r) ^ 4 * t ^ 2 / 120 - (2 - r) ^ 5 * t ^ 3 / 720 +
            (2 - r) ^ 6 * t ^ 4 / 5040) -
          r * ((2 - r) ^ 4 / 120 - (2 - r) ^ 5 * t / 720 + (2 - r) ^ 6 * t ^ 2 / 5040) -
          (r + 2) * ((2 - r) ^ 6 / 5040)) := by
      have hcoef : (-(1 / 7 : ℝ)) ≤ ((2 - r) / 340 + (r - 1) / 10) * (-1 + (2 - r) * t / 2 -
          (2 - r) ^ 2 * t ^ 2 / 6 + (2 - r) ^ 3 * t ^ 3 / 24 - (2 - r) ^ 4 * t ^ 4 / 120 +
          (2 - r) ^ 5 * t ^ 5 / 720 - (2 - r) ^ 6 * t ^ 6 / 5040) -
        ((2 - r) / 12 + 2 * (r - 1) / 3) * ((2 - r) ^ 2 / 6 - (2 - r) ^ 3 * t / 24 +
          (2 - r) ^ 4 * t ^ 2 / 120 - (2 - r) ^ 5 * t ^ 3 / 720 +
          (2 - r) ^ 6 * t ^ 4 / 5040) -
        r * ((2 - r) ^ 4 / 120 - (2 - r) ^ 5 * t / 720 + (2 - r) ^ 6 * t ^ 2 / 5040) -
        (r + 2) * ((2 - r) ^ 6 / 5040) := by linarith only [ha1, hb1, hq3]
      have hm := mul_le_mul_of_nonneg_left hcoef (pow_nonneg ht0.le 7)
      rwa [mul_comm (t ^ 7) (-(1 / 7 : ℝ))] at hm
    have ht7_pos : (1 / 7 : ℝ) * t ^ 7 < (1 / 40 : ℝ) * ((r - 1) * t ^ 3) := by
      have h1 : (1 / 7 : ℝ) * t ^ 7 ≤ (1 / 112 : ℝ) * t ^ 3 := by linarith only [ht7]
      have ht3_nn : 0 ≤ t ^ 3 := pow_nonneg ht0.le 3
      have h2 : (1 / 80 : ℝ) * t ^ 3 ≤ (1 / 40 : ℝ) * ((r - 1) * t ^ 3) := by
        nlinarith only [hr_lo, ht3_nn]
      have ht3_pos : 0 < t ^ 3 := pow_pos ht0 3
      linarith only [h1, h2, ht3_pos]
    linarith only [hid, hterm1, hrem_poly, ht7_pos]
  have hert := exp_ge_sum7 (show 0 ≤ r * t by positivity)
  have hcoshr_nn : 0 ≤ (Real.cosh t) ^ r := Real.rpow_nonneg (Real.cosh_pos t).le r
  dsimp only [cfilHtilde]
  have hprod := mul_le_mul (add_le_add_left (mul_le_mul_of_nonneg_left hcoshr zero_le_two) r)
    hub_x h1mx_nn (by positivity)
  rw [show -(2 - r) * t = -((2 - r) * t) by ring]
  nlinarith only [h2r, hert, hem2t, hprod, hmain]

private lemma cfil_poly_lo (u t : ℝ) :
    -((1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 100) -
        (1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
          (4 / 15 : ℝ) * t ^ 5)) -
      (1 + 2 * (1 + t ^ 2 / 2 + (1 / 22 : ℝ) * t ^ 4) * (t ^ 2 / 2 + (1 / 22 : ℝ) * t ^ 4)) *
        (1 - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120)) +
      (t + u * t ^ 2 / 2 + u ^ 2 * t ^ 3 / 6) *
        ((1 - u) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) +
          (1 + u + 2 * (1 + t ^ 2 / 2) * (1 + u * (t ^ 2 / 2))) *
            (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120)) =
    t ^ 3 * ((1 - u ^ 2) / 3 - t / 6 + u * (1 - u) * (1 + 2 * u) * t / 6 +
      ((8 / 55 : ℝ) * t ^ 3 + (163 / 2640 : ℝ) * t ^ 5 + (17 / 2904 : ℝ) * t ^ 7 +
        (1 / 5808 : ℝ) * t ^ 9 + (1 / 3 : ℝ) * u * t ^ 2 + (47 / 240 : ℝ) * u * t ^ 4 +
        (1 / 60 : ℝ) * u * t ^ 6 + (5 / 18 : ℝ) * u ^ 2 * t ^ 3 +
        (41 / 360 : ℝ) * u ^ 2 * t ^ 5 + (13 / 1440 : ℝ) * u ^ 2 * t ^ 7 +
        (1 / 6 : ℝ) * u ^ 3 * t ^ 2 + (1 / 6 : ℝ) * u ^ 3 * t ^ 4 +
        (7 / 144 : ℝ) * u ^ 3 * t ^ 6 + (1 / 288 : ℝ) * u ^ 3 * t ^ 8) -
      ((827 / 2200 : ℝ) * t ^ 2 + (103 / 660 : ℝ) * t ^ 4 + (703 / 29040 : ℝ) * t ^ 6 +
        (7 / 4840 : ℝ) * t ^ 8 + (1 / 29040 : ℝ) * t ^ 10 + (41 / 120 : ℝ) * u * t ^ 3 +
        (17 / 240 : ℝ) * u * t ^ 5 + (1 / 240 : ℝ) * u * t ^ 7 + (1 / 6 : ℝ) * u ^ 2 * t ^ 2 +
        (163 / 720 : ℝ) * u ^ 2 * t ^ 4 + (7 / 180 : ℝ) * u ^ 2 * t ^ 6 +
        (1 / 480 : ℝ) * u ^ 2 * t ^ 8 + (2 / 9 : ℝ) * u ^ 3 * t ^ 3 +
        (9 / 80 : ℝ) * u ^ 3 * t ^ 5 + (11 / 720 : ℝ) * u ^ 3 * t ^ 7 +
        (1 / 1440 : ℝ) * u ^ 3 * t ^ 9)) := by ring

private lemma exp_mul_exp_neg (z : ℝ) : Real.exp z * Real.exp (-z) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma exp_neg_two_mul (z : ℝ) : Real.exp (-2 * z) = (Real.exp (-z)) ^ 2 := by
  rw [show -2 * z = -z + -z by ring, Real.exp_add, sq]

private lemma cfilHtilde_pos_of_Ioc_half_lo {r t : ℝ} (hr1 : 1 < r) (hr_hi : r ≤ 3 / 2)
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < cfilHtilde r t := by
  set u := r - 1 with hu_def
  have hu0 : 0 < u := sub_pos.mpr hr1
  have hu1 : u ≤ 1 / 2 := by linarith only [hu_def, hr_hi]
  have hr2 : r < 2 := by linarith only [hr_hi]
  have h1mu : 0 ≤ 1 - u := by linarith only [hu1]
  have ht_nn : 0 ≤ t := ht0.le
  have hu_nn : 0 ≤ u := hu0.le
  have het_lo : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 ≤ Real.exp t := by
    have h := Real.sum_le_exp_of_nonneg ht_nn 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h
    linarith only [h]
  have het_hi : Real.exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 100 := by
    have hb := Real.exp_bound' ht_nn (by linarith only [ht1]) (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb; norm_num at hb
    linarith only [hb]
  have hemt_lo : 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 ≤ Real.exp (-t) := by
    have h := exp_neg_alternating_nonneg 6 ht_nn
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h
    linarith only [h]
  have hem2t_lo : 1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
      (4 / 15 : ℝ) * t ^ 5 ≤ Real.exp (-2 * t) := by
    have h := exp_neg_alternating_nonneg 6 (show 0 ≤ 2 * t by positivity)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h
    rw [show -(2 * t) = -2 * t by ring] at h; linarith only [h]
  have hc_lo : 1 + t ^ 2 / 2 ≤ Real.cosh t := by
    have h1 := Real.sum_le_exp_of_nonneg ht_nn 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1; norm_num at h1
    have h2 := exp_neg_ge_poly3 ht_nn
    rw [Real.cosh_eq]; linarith only [h1, h2]
  have hc_hi : Real.cosh t ≤ 1 + t ^ 2 / 2 + (1 / 22 : ℝ) * t ^ 4 := by
    have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith only [ht0, ht1]
    have ht6 : t ^ 6 ≤ (1 / 4) * t ^ 4 := by
      calc t ^ 6 = t ^ 2 * t ^ 4 := by ring
        _ ≤ (1 / 4) * t ^ 4 := by gcongr
    have hcosh_ub := cosh_ub_of_half ht0 ht1
    linarith only [hcosh_ub, ht6, pow_nonneg ht_nn 4]
  have hR_lb : u * (t + u * t ^ 2 / 2 + u ^ 2 * t ^ 3 / 6) ≤ Real.exp (u * t) - 1 := by
    have h := Real.sum_le_exp_of_nonneg (show 0 ≤ u * t by positivity) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h
    linarith only [h]
  set C := Real.cosh t
  set E := Real.exp t
  set Em := Real.exp (-t)
  set R := Real.exp (u * t) - 1
  have hC_ge1 : 1 ≤ C := Real.one_le_cosh t
  have hcoshr : C ^ r ≤ C * (1 + u * (C - 1)) := by
    have h := cosh_rpow_le_quad (t := t) hr1 hr2
    nlinarith only [h, hu_def]
  have h1mx_nn : 0 ≤ 1 - Real.exp (-(2 - r) * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [hr2, ht0]))
  have hrt_eq : Real.exp (r * t) = E * (1 + R) := by
    rw [show r * t = t + u * t by linarith only [hu_def], Real.exp_add]; dsimp only [E, R]; ring
  have hm2t_eq : Real.exp (-2 * t) = Em ^ 2 := exp_neg_two_mul t
  have hmr_eq : Real.exp (-(2 - r) * t) = Em * (1 + R) := by
    rw [show -(2 - r) * t = -t + u * t by linarith only [hu_def], Real.exp_add]
    dsimp only [Em, R]; ring
  have hcancel : (E - Em ^ 2) - (1 + 2 * C) * (1 - Em) = 0 := by
    have hEEm : E * Em = 1 := exp_mul_exp_neg t
    have h2C : 2 * C = E + Em := by dsimp only [C, E, Em]; rw [Real.cosh_eq]; ring
    linear_combination hEEm + (Em - 1) * h2C
  have hid_exp : (2 - r) * (Real.exp (r * t) - Real.exp (-2 * t)) -
      (r + 2 * (C * (1 + u * (C - 1)))) * (1 - Real.exp (-(2 - r) * t)) =
      u * (-(E - Em ^ 2) - (1 + 2 * C * (C - 1)) * (1 - Em)) +
        R * ((1 - u) * E + (1 + u + 2 * C * (1 + u * (C - 1))) * Em) := by
    rw [hrt_eq, hm2t_eq, hmr_eq, show 2 - r = 1 - u by linarith only [hu_def],
      show r = 1 + u by linarith only [hu_def]]
    linear_combination hcancel
  have h1mEm_nn : 0 ≤ 1 - Em := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [ht0]))
  have hpart1_ub : (E - Em ^ 2) + (1 + 2 * C * (C - 1)) * (1 - Em) ≤
      ((1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 100) -
        (1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
          (4 / 15 : ℝ) * t ^ 5)) +
      (1 + 2 * (1 + t ^ 2 / 2 + (1 / 22 : ℝ) * t ^ 4) * (t ^ 2 / 2 + (1 / 22 : ℝ) * t ^ 4)) *
        (1 - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120)) := by
    have hE_diff : E - Em ^ 2 ≤ (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 100) -
        (1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
          (4 / 15 : ℝ) * t ^ 5) := by
      rw [← hm2t_eq]; linarith only [het_hi, hem2t_lo]
    have hCm1 : 0 ≤ C - 1 := sub_nonneg.mpr hC_ge1
    have hC1_ub : C - 1 ≤ t ^ 2 / 2 + (1 / 22 : ℝ) * t ^ 4 := by linarith only [hc_hi]
    have h1mEm_ub : 1 - Em ≤ 1 - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120) := by
      linarith only [hemt_lo]
    have hfac_ub : 1 + 2 * C * (C - 1) ≤
        1 + 2 * (1 + t ^ 2 / 2 + (1 / 22 : ℝ) * t ^ 4) * (t ^ 2 / 2 + (1 / 22 : ℝ) * t ^ 4) := by
      gcongr
    have hprod_ub : (1 + 2 * C * (C - 1)) * (1 - Em) ≤
        (1 + 2 * (1 + t ^ 2 / 2 + (1 / 22 : ℝ) * t ^ 4) * (t ^ 2 / 2 + (1 / 22 : ℝ) * t ^ 4)) *
          (1 - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120)) := by
      gcongr
    linarith only [hE_diff, hprod_ub]
  have hemt_nn : 0 ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 := by
    have ht3 : t ^ 3 ≤ 1 / 8 := by have := pow_le_pow_left₀ ht_nn ht1 3; linarith only [this]
    have ht5 : t ^ 5 ≤ 1 / 32 := by have := pow_le_pow_left₀ ht_nn ht1 5; linarith only [this]
    linarith only [ht0, ht1, ht3, ht5, sq_nonneg t, pow_nonneg ht_nn 4]
  have hcoeffR_nn : 0 ≤ (1 - u) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) +
      (1 + u + 2 * (1 + t ^ 2 / 2) * (1 + u * (t ^ 2 / 2))) *
        (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120) := by positivity
  have hcoeffR_lb : (1 - u) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) +
      (1 + u + 2 * (1 + t ^ 2 / 2) * (1 + u * (t ^ 2 / 2))) *
        (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120) ≤
      (1 - u) * E + (1 + u + 2 * C * (1 + u * (C - 1))) * Em := by
    have hCm1_lb : t ^ 2 / 2 ≤ C - 1 := by linarith only [hc_lo]
    gcongr
  have hR_nn : 0 ≤ R := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hR_prod : u * (t + u * t ^ 2 / 2 + u ^ 2 * t ^ 3 / 6) *
      ((1 - u) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) +
        (1 + u + 2 * (1 + t ^ 2 / 2) * (1 + u * (t ^ 2 / 2))) *
          (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120)) ≤
      R * ((1 - u) * E + (1 + u + 2 * C * (1 + u * (C - 1))) * Em) :=
    mul_le_mul hR_lb hcoeffR_lb hcoeffR_nn hR_nn
  have hG_pos : 0 <
      -((1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 100) -
          (1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
            (4 / 15 : ℝ) * t ^ 5)) -
        (1 + 2 * (1 + t ^ 2 / 2 + (1 / 22 : ℝ) * t ^ 4) * (t ^ 2 / 2 + (1 / 22 : ℝ) * t ^ 4)) *
          (1 - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120)) +
        (t + u * t ^ 2 / 2 + u ^ 2 * t ^ 3 / 6) *
          ((1 - u) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) +
            (1 + u + 2 * (1 + t ^ 2 / 2) * (1 + u * (t ^ 2 / 2))) *
              (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120)) := by
    rw [cfil_poly_lo]; refine mul_pos (pow_pos ht0 3) ?_
    have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith only [hu0, hu1]
    have hbase : 1 / 6 ≤ (1 - u ^ 2) / 3 - t / 6 + u * (1 - u) * (1 + 2 * u) * t / 6 := by
      have hpos : 0 ≤ u * (1 - u) * (1 + 2 * u) * t / 6 := by positivity
      linarith only [hu2, ht1, hpos]
    have hP_pos : 0 ≤ (8 / 55 : ℝ) * t ^ 3 + (163 / 2640 : ℝ) * t ^ 5 +
        (17 / 2904 : ℝ) * t ^ 7 + (1 / 5808 : ℝ) * t ^ 9 + (1 / 3 : ℝ) * u * t ^ 2 +
        (47 / 240 : ℝ) * u * t ^ 4 + (1 / 60 : ℝ) * u * t ^ 6 + (5 / 18 : ℝ) * u ^ 2 * t ^ 3 +
        (41 / 360 : ℝ) * u ^ 2 * t ^ 5 + (13 / 1440 : ℝ) * u ^ 2 * t ^ 7 +
        (1 / 6 : ℝ) * u ^ 3 * t ^ 2 + (1 / 6 : ℝ) * u ^ 3 * t ^ 4 +
        (7 / 144 : ℝ) * u ^ 3 * t ^ 6 + (1 / 288 : ℝ) * u ^ 3 * t ^ 8 := by positivity
    have hP_neg : (827 / 2200 : ℝ) * t ^ 2 + (103 / 660 : ℝ) * t ^ 4 +
        (703 / 29040 : ℝ) * t ^ 6 + (7 / 4840 : ℝ) * t ^ 8 + (1 / 29040 : ℝ) * t ^ 10 +
        (41 / 120 : ℝ) * u * t ^ 3 + (17 / 240 : ℝ) * u * t ^ 5 + (1 / 240 : ℝ) * u * t ^ 7 +
        (1 / 6 : ℝ) * u ^ 2 * t ^ 2 + (163 / 720 : ℝ) * u ^ 2 * t ^ 4 +
        (7 / 180 : ℝ) * u ^ 2 * t ^ 6 + (1 / 480 : ℝ) * u ^ 2 * t ^ 8 +
        (2 / 9 : ℝ) * u ^ 3 * t ^ 3 + (9 / 80 : ℝ) * u ^ 3 * t ^ 5 +
        (11 / 720 : ℝ) * u ^ 3 * t ^ 7 + (1 / 1440 : ℝ) * u ^ 3 * t ^ 9 ≤
        (827 / 2200 : ℝ) * (1 / 2) ^ 2 + (103 / 660 : ℝ) * (1 / 2) ^ 4 +
        (703 / 29040 : ℝ) * (1 / 2) ^ 6 + (7 / 4840 : ℝ) * (1 / 2) ^ 8 +
        (1 / 29040 : ℝ) * (1 / 2) ^ 10 + (41 / 120 : ℝ) * (1 / 2) * (1 / 2) ^ 3 +
        (17 / 240 : ℝ) * (1 / 2) * (1 / 2) ^ 5 + (1 / 240 : ℝ) * (1 / 2) * (1 / 2) ^ 7 +
        (1 / 6 : ℝ) * (1 / 2) ^ 2 * (1 / 2) ^ 2 + (163 / 720 : ℝ) * (1 / 2) ^ 2 * (1 / 2) ^ 4 +
        (7 / 180 : ℝ) * (1 / 2) ^ 2 * (1 / 2) ^ 6 + (1 / 480 : ℝ) * (1 / 2) ^ 2 * (1 / 2) ^ 8 +
        (2 / 9 : ℝ) * (1 / 2) ^ 3 * (1 / 2) ^ 3 + (9 / 80 : ℝ) * (1 / 2) ^ 3 * (1 / 2) ^ 5 +
        (11 / 720 : ℝ) * (1 / 2) ^ 3 * (1 / 2) ^ 7 +
        (1 / 1440 : ℝ) * (1 / 2) ^ 3 * (1 / 2) ^ 9 := by
      gcongr
    have hP_num : (827 / 2200 : ℝ) * (1 / 2) ^ 2 + (103 / 660 : ℝ) * (1 / 2) ^ 4 +
        (703 / 29040 : ℝ) * (1 / 2) ^ 6 + (7 / 4840 : ℝ) * (1 / 2) ^ 8 +
        (1 / 29040 : ℝ) * (1 / 2) ^ 10 + (41 / 120 : ℝ) * (1 / 2) * (1 / 2) ^ 3 +
        (17 / 240 : ℝ) * (1 / 2) * (1 / 2) ^ 5 + (1 / 240 : ℝ) * (1 / 2) * (1 / 2) ^ 7 +
        (1 / 6 : ℝ) * (1 / 2) ^ 2 * (1 / 2) ^ 2 + (163 / 720 : ℝ) * (1 / 2) ^ 2 * (1 / 2) ^ 4 +
        (7 / 180 : ℝ) * (1 / 2) ^ 2 * (1 / 2) ^ 6 + (1 / 480 : ℝ) * (1 / 2) ^ 2 * (1 / 2) ^ 8 +
        (2 / 9 : ℝ) * (1 / 2) ^ 3 * (1 / 2) ^ 3 + (9 / 80 : ℝ) * (1 / 2) ^ 3 * (1 / 2) ^ 5 +
        (11 / 720 : ℝ) * (1 / 2) ^ 3 * (1 / 2) ^ 7 +
        (1 / 1440 : ℝ) * (1 / 2) ^ 3 * (1 / 2) ^ 9 < 1 / 6 := by norm_num
    linarith only [hbase, hP_pos, hP_neg, hP_num]
  have hu_pos : 0 < u * (
      -((1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 100) -
          (1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
            (4 / 15 : ℝ) * t ^ 5)) -
        (1 + 2 * (1 + t ^ 2 / 2 + (1 / 22 : ℝ) * t ^ 4) * (t ^ 2 / 2 + (1 / 22 : ℝ) * t ^ 4)) *
          (1 - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120)) +
        (t + u * t ^ 2 / 2 + u ^ 2 * t ^ 3 / 6) *
          ((1 - u) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) +
            (1 + u + 2 * (1 + t ^ 2 / 2) * (1 + u * (t ^ 2 / 2))) *
              (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120))) :=
    mul_pos hu0 hG_pos
  have hp1 := mul_le_mul_of_nonneg_left hpart1_ub hu0.le
  dsimp only [cfilHtilde]
  have hfac_le : r + 2 * C ^ r ≤ r + 2 * (C * (1 + u * (C - 1))) := by linarith only [hcoshr]
  have hprod := mul_le_mul_of_nonneg_right hfac_le h1mx_nn
  linarith only [hprod, hid_exp, hp1, hR_prod, hu_pos]

lemma cfilHtilde_pos_of_Ioc_half {r t : ℝ} (hr1 : 1 < r) (hr2 : r < 2)
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) : 0 < cfilHtilde r t := by
  rcases le_or_gt r (3 / 2) with hr_lo | hr_hi
  · exact cfilHtilde_pos_of_Ioc_half_lo hr1 hr_lo ht0 ht1
  · exact cfilHtilde_pos_of_Ioc_half_hi hr_hi.le hr2 ht0 ht1

lemma mid_exp_bounds {t : ℝ} (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 3 / 2) :
    Real.exp (-t) ≤ 61 / 100 ∧ 22 / 100 ≤ Real.exp (-t) ∧
      164 / 100 ≤ Real.exp t ∧ Real.exp t ≤ 449 / 100 ∧
      Real.log (Real.cosh t) ≤ t - 31 / 100 := by
  have hEm_ub : Real.exp (-t) ≤ 61 / 100 := by
    have h := exp_neg_le_poly6 (by norm_num : (0 : ℝ) ≤ 1 / 2); norm_num at h
    exact (Real.exp_le_exp.mpr (by linarith only [ht1] : -t ≤ -(1 / 2))).trans
      (by linarith only [h])
  have hE_ub : Real.exp t ≤ 449 / 100 := by
    have hb := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num) (n := 7) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb; norm_num at hb
    have hhalf : Real.exp (t / 2) ≤ 2118 / 1000 :=
      (Real.exp_le_exp.mpr (by linarith only [ht2] : t / 2 ≤ 3 / 4)).trans (by linarith only [hb])
    rw [show t = t / 2 + t / 2 by ring, Real.exp_add]; nlinarith only [hhalf, Real.exp_pos (t / 2)]
  have hE_lb : 164 / 100 ≤ Real.exp t := by
    have h := exp_ge_sum7 (by norm_num : (0 : ℝ) ≤ 1 / 2); norm_num at h
    have h1 : 164 / 100 ≤ Real.exp (1 / 2) := by linarith only [h]
    exact h1.trans (Real.exp_le_exp.mpr ht1)
  have hEEm := exp_mul_exp_neg t
  have hEm_lb : 22 / 100 ≤ Real.exp (-t) := by nlinarith only [hE_ub, hEEm, Real.exp_pos (-t)]
  have hEm2 := exp_neg_two_mul t
  have hL_ub : Real.log (Real.cosh t) ≤ t - 31 / 100 := by
    nlinarith only [(log_cosh_bounds t).2, log_two_bounds.1, hEm2, hEm_ub, Real.exp_pos (-t)]
  exact ⟨hEm_ub, hEm_lb, hE_lb, hE_ub, hL_ub⟩

end Papers.arxiv_2510_11443
