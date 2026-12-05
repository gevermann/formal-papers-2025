module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derong Kong, Beibei Sun, Zhiqiang Wang,
   "Open dynamical systems with a moving hole", arXiv:2505.02336,
   https://arxiv.org/abs/2505.02336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.NumberTheory.Pisot.Basic

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Polynomial.Order

/-!
# Pisot Companion Polynomials and Root Estimates for Moving-Hole Shifts

This module formalizes the characteristic polynomials, Pisot-number properties, strict root
orderings, and logarithmic ratio inequalities for moving-hole base-$b$ expansions
(`arXiv:2505.02336`):

- **Characteristic polynomials**: For base `b` and hole length `m`, we define the progressively
  overlapping polynomial `poPoly b m = X ^ m - (b - 1) ∑_{j < m} X ^ j`, the totally distinct
  polynomial `tdPoly b m = X ^ m - b X ^ (m - 1) + 1`, and the mixed-pattern polynomial
  `mixPoly b m = X ^ m - b X ^ (m - 1) + X - (b - 1)`, together with their largest real roots
  `poRoot b m`, `tdRoot b m`, and `mixRoot b m`.
- **Pisot roots and strict orderings**: For `3 ≤ b` and `2 ≤ m` (`3 ≤ m` for `mixRoot`), Rouché's
  theorem (`TauCeti.rouche`) and intermediate-value uniqueness yield `TauCeti.IsPisot` for all
  three roots, the strict inequalities `b - 1 < tdRoot b m < mixRoot b m < poRoot b m < b`,
  quantitative two-sided asymptotic bounds, logarithmic dimension-ratio bounds, and the weighted
  logarithmic block inequality.

## Main declarations

* `MovingHole.poPoly`, `MovingHole.tdPoly`, `MovingHole.mixPoly`: integer companion polynomials.
* `MovingHole.poRoot`, `MovingHole.tdRoot`, `MovingHole.mixRoot`: largest real roots of the
  companion polynomials.
* `MovingHole.isPisot_poRoot`, `MovingHole.isPisot_tdRoot`, `MovingHole.isPisot_mixRoot`: Pisot
  proofs for `poRoot`, `tdRoot`, and `mixRoot`.
* `MovingHole.tdRoot_lt_poRoot`, `MovingHole.tdRoot_lt_mixRoot`, `MovingHole.mixRoot_lt_poRoot`:
  strict root orderings.
* `MovingHole.sub_inv_pow_lt_tdRoot`, `MovingHole.tdRoot_lt_sub_inv_pow`,
  `MovingHole.poRoot_lt_sub_div_pow`: quantitative asymptotic root bounds.
* `MovingHole.weighted_log_ineq`: weighted logarithmic block-average inequality.
* `MovingHole.not_isPisot_tdRoot_two_two`: sharpness witness for `3 ≤ b` showing `tdRoot 2 2 = 1`
  is not a Pisot number.

## Source correspondence

- `Revision-Kong-Sun-Wang-2025.tex`:
  - Lemma `\label{lem:pisot-number}`: `MovingHole.isPisot_poRoot`, `MovingHole.isPisot_tdRoot`,
    `MovingHole.sub_one_lt_tdRoot`, `MovingHole.tdRoot_lt_poRoot`, `MovingHole.poRoot_lt`.
  - Lemma `\label{lem:inequality}`: `MovingHole.weighted_log_ineq`.
  - Equation `\label{eq:mix}` (mixed-pattern Pisot root): `MovingHole.mixPoly`,
    `MovingHole.mixRoot`, `MovingHole.isPisot_mixRoot`, `MovingHole.tdRoot_lt_mixRoot`,
    `MovingHole.mixRoot_lt_poRoot`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators
open Polynomial Metric

namespace MovingHole

/-! ### 1. Rouché polynomial root counting and Pisot-number helper -/

section RoucheHelpers

private lemma degree_C_mul_le' {R : Type*} [Ring R] [NoZeroDivisors R] (c : R) (p : R[X]) :
    (C c * p).degree ≤ p.degree := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [degree_C_mul hc]

private lemma natDegree_X_pow_sub_of_degree_lt {R : Type*} [Ring R] [Nontrivial R]
    {n : ℕ} {q : R[X]} (hq : q.degree < n) : (X ^ n - q).natDegree = n := by
  by_cases hq0 : q = 0
  · simp [hq0]
  · have hlt : q.natDegree < (X ^ n : R[X]).natDegree :=
      natDegree_lt_natDegree hq0 (by simpa [degree_X_pow] using hq)
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

private lemma norm_sub_one_complex (b : ℕ) (hb : 1 ≤ b) : ‖((b : ℂ) - 1)‖ = (b : ℝ) - 1 := by
  have hb1 : (0 : ℝ) ≤ (b : ℝ) - 1 := by
    have : (1 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  rw [show ((b : ℂ) - 1) = (((b : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg hb1]

private lemma norm_lt_of_nat_mul_pow_eq {b k : ℕ} (hb : 1 ≤ b)
    {z c : ℂ} {R : ℝ} (hR : 1 ≤ R) (hnorm_c : ‖c‖ < (b : ℝ) * R ^ k)
    (heq : (b : ℂ) * z ^ k = c) : z ∈ ball (0 : ℂ) R := by
  have hnorm : (b : ℝ) * ‖z‖ ^ k = ‖c‖ := by
    simpa [norm_mul, norm_pow, Complex.norm_natCast] using congrArg norm heq
  rw [mem_ball, dist_zero_right]
  by_contra hge
  simp only [not_lt] at hge
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hmul : (b : ℝ) * R ^ k ≤ (b : ℝ) * ‖z‖ ^ k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hge k) hbpos.le
  linarith

private lemma finsum_analyticOrderNatAt_eval_eq_card_roots_filter {p : ℂ[X]} (hp : p ≠ 0)
    (c : ℂ) (R : ℝ) [DecidablePred (· ∈ ball c R)] :
    (∑ᶠ z ∈ ball c R, analyticOrderNatAt (fun w ↦ p.eval w) z) =
      (p.roots.filter (· ∈ ball c R)).card := by
  classical
  have hord (z : ℂ) : analyticOrderNatAt (fun w ↦ p.eval w) z = p.roots.count z := by
    rw [analyticOrderNatAt, Polynomial.analyticOrderAt_eval hp z, ENat.toNat_natCast,
      Polynomial.count_roots]
  let S : Finset ℂ := p.roots.toFinset.filter (· ∈ ball c R)
  have hsum : (∑ᶠ z ∈ ball c R, analyticOrderNatAt (fun w ↦ p.eval w) z) =
      ∑ z ∈ S, analyticOrderNatAt (fun w ↦ p.eval w) z := by
    refine finsum_mem_eq_sum_of_subset _ (fun z ⟨hzb, hzs⟩ ↦ ?_) (fun z hz ↦ ?_)
    · simp only [Function.mem_support, ne_eq, hord, Multiset.count_ne_zero] at hzs
      exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hzs, hzb⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, S] at hz
      exact hz.2
  have hS : S = (p.roots.filter (· ∈ ball c R)).toFinset := by ext z; simp [S]
  have hcongr : ∑ z ∈ S, analyticOrderNatAt (fun w ↦ p.eval w) z =
      ∑ z ∈ (p.roots.filter (· ∈ ball c R)).toFinset,
        (p.roots.filter (· ∈ ball c R)).count z := by
    rw [hS]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    simp only [Multiset.mem_toFinset, Multiset.mem_filter] at hz
    rw [hord, Multiset.count_filter_of_pos hz.2]
  rw [hsum, hcongr, Multiset.toFinset_sum_count_eq]

private lemma card_roots_filter_ball_eq_of_rouche {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (R : ℝ) [DecidablePred (· ∈ ball (0 : ℂ) R)]
    (hs : ∀ z ∈ sphere (0 : ℂ) R, ‖p.eval z - q.eval z‖ < ‖p.eval z‖)
    (hball : ∀ z ∈ p.roots, z ∈ ball (0 : ℂ) R) :
    (q.roots.filter (· ∈ ball (0 : ℂ) R)).card = p.natDegree := by
  have hpA : AnalyticOnNhd ℂ (fun w ↦ p.eval w) (closedBall 0 R) :=
    (AnalyticOnNhd.eval_polynomial p).mono (Set.subset_univ _)
  have hqA : AnalyticOnNhd ℂ (fun w ↦ q.eval w) (closedBall 0 R) :=
    (AnalyticOnNhd.eval_polynomial q).mono (Set.subset_univ _)
  have hrouche := TauCeti.rouche hpA hqA hs
  rw [finsum_analyticOrderNatAt_eval_eq_card_roots_filter hp,
    finsum_analyticOrderNatAt_eval_eq_card_roots_filter hq] at hrouche
  rw [← hrouche, Multiset.filter_eq_self.mpr hball,
    (IsAlgClosed.splits p).natDegree_eq_card_roots]

private lemma root_mem_Ioo_of_eval {P : ℤ[X]} {a b : ℝ} (hab : a < b)
    (ha : aeval a P < 0) (hb : 0 < aeval b P) :
    ∃ θ ∈ Set.Ioo a b, aeval θ P = 0 := by
  have hcont : Continuous fun x : ℝ ↦ aeval x P := by
    have heq : (fun x : ℝ ↦ aeval x P) = fun x : ℝ ↦ (P.map (algebraMap ℤ ℝ)).eval x :=
      funext fun x ↦ (Polynomial.eval_map_algebraMap P x).symm
    rw [heq]
    exact (P.map (algebraMap ℤ ℝ)).continuous
  exact intermediate_value_Ioo hab.le hcont.continuousOn ⟨ha, hb⟩

private lemma real_mem_aroots_complex_iff {P : ℤ[X]} (hP : P.Monic) (x : ℝ) :
    (x : ℂ) ∈ P.aroots ℂ ↔ aeval x P = 0 := by
  rw [mem_aroots]
  refine ⟨fun ⟨_, hx⟩ ↦ ?_, fun hx ↦ ⟨hP.ne_zero, ?_⟩⟩
  · change aeval (algebraMap ℝ ℂ x) P = 0 at hx
    rw [Polynomial.aeval_algebraMap_apply] at hx
    exact Complex.ofReal_eq_zero.mp hx
  · change aeval (algebraMap ℝ ℂ x) P = 0
    rw [Polynomial.aeval_algebraMap_apply, hx, map_zero]

private lemma pisot_root_analysis {P : ℤ[X]} (hP : P.Monic) {m : ℕ} (hm : 1 ≤ m)
    (hdeg : P.natDegree = m) {a b : ℝ} (ha1 : 1 < a) (hab : a < b)
    (ha : aeval a P < 0) (hb : 0 < aeval b P)
    (hcard : ∀ [DecidablePred (· ∈ ball (0 : ℂ) 1)],
      ((P.map (Int.castRingHom ℂ)).roots.filter (· ∈ ball 0 1)).card = m - 1) :
    ∃ θ ∈ Set.Ioo a b,
      aeval θ P = 0 ∧
      TauCeti.IsPisot θ ∧
      (∀ z ∈ P.aroots ℂ, z ≠ θ → ‖z‖ < 1) ∧
      (∀ x : ℝ, aeval x P = 0 → x ≤ θ) ∧
      (∀ x : ℝ, 1 ≤ x → aeval x P = 0 → x = θ) ∧
      sSup {x : ℝ | aeval x P = 0} = θ := by
  classical
  obtain ⟨θ, hθIoo, hθ0⟩ := root_mem_Ioo_of_eval hab ha hb
  have hθ1 : 1 < θ := ha1.trans hθIoo.1
  let PC : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hPCdeg : PC.natDegree = m := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  have hPCcard : PC.roots.card = m := by
    rw [← hPCdeg, (IsAlgClosed.splits PC).natDegree_eq_card_roots]
  have hθC_mem : (θ : ℂ) ∈ PC.roots := by
    simpa [aroots_def, PC] using (real_mem_aroots_complex_iff hP θ).mpr hθ0
  have hθ_not_ball : (θ : ℂ) ∉ ball (0 : ℂ) 1 := by
    simp only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, not_lt]
    exact hθ1.le.trans (le_abs_self θ)
  have hsplit := congrArg Multiset.card (Multiset.filter_add_not (· ∈ ball (0 : ℂ) 1) PC.roots)
  rw [Multiset.card_add, hcard, hPCcard] at hsplit
  have hnot_card : (PC.roots.filter (fun z ↦ z ∉ ball (0 : ℂ) 1)).card = 1 := by omega
  have hnot_eq : PC.roots.filter (fun z ↦ z ∉ ball (0 : ℂ) 1) = {(θ : ℂ)} := by
    obtain ⟨w, hw⟩ := Multiset.card_eq_one.mp hnot_card
    have hmem : (θ : ℂ) ∈ PC.roots.filter (fun z ↦ z ∉ ball (0 : ℂ) 1) :=
      Multiset.mem_filter.mpr ⟨hθC_mem, hθ_not_ball⟩
    rw [hw, Multiset.mem_singleton] at hmem
    rw [hw, ← hmem]
  have hroots_ball : ∀ z ∈ P.aroots ℂ, z ≠ θ → ‖z‖ < 1 := by
    intro z hz hne
    have hz' : z ∈ PC.roots := by simpa [aroots_def, PC] using hz
    by_contra hge
    simp only [not_lt] at hge
    have hz_not : z ∉ ball (0 : ℂ) 1 := by simpa [mem_ball, dist_zero_right] using hge
    have hmem : z ∈ PC.roots.filter (fun w ↦ w ∉ ball (0 : ℂ) 1) :=
      Multiset.mem_filter.mpr ⟨hz', hz_not⟩
    rw [hnot_eq, Multiset.mem_singleton] at hmem
    exact hne hmem
  have hpisot : TauCeti.IsPisot θ := TauCeti.IsPisot.of_monic hP hθ0 hθ1 hroots_ball
  have hx_eq : ∀ x : ℝ, 1 ≤ x → aeval x P = 0 → x = θ := by
    intro x hx1 hx0
    have hxC : (x : ℂ) ∈ P.aroots ℂ := (real_mem_aroots_complex_iff hP x).mpr hx0
    by_contra hne
    have hlt := hroots_ball (x : ℂ) hxC (by exact_mod_cast hne)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hx1)] at hlt
    exact (hx1.trans_lt hlt).false
  have hx_le : ∀ x : ℝ, aeval x P = 0 → x ≤ θ := fun x hx0 ↦
    (le_or_gt 1 x).elim (fun hx1 ↦ (hx_eq x hx1 hx0).le) (fun hx1 ↦ (hx1.trans hθ1).le)
  exact ⟨θ, hθIoo, hθ0, hpisot, hroots_ball, hx_le, hx_eq, IsGreatest.csSup_eq ⟨hθ0, hx_le⟩⟩

end RoucheHelpers

/-! ### 2. Companion polynomials, Pisot roots, and orderings -/

section PolynomialsAndRoots

/-- Characteristic polynomial of the progressively overlapping transition matrix:
`poPoly b m = X ^ m - (b - 1) ∑_{j < m} X ^ j`. -/
noncomputable def poPoly (b m : ℕ) : ℤ[X] :=
  X ^ m - C ((b : ℤ) - 1) * ∑ j ∈ Finset.range m, X ^ j

theorem poPoly_def (b m : ℕ) :
    poPoly b m = X ^ m - C ((b : ℤ) - 1) * ∑ j ∈ Finset.range m, X ^ j := rfl

@[simp, grind =]
theorem aeval_poPoly {R : Type*} [CommRing R] (b m : ℕ) (x : R) :
    aeval x (poPoly b m) = x ^ m - ((b : R) - 1) * ∑ j ∈ Finset.range m, x ^ j := by
  simp [poPoly_def, map_sub, map_mul, map_sum, map_pow, eq_intCast]

/-- Characteristic identity `(X - 1) * poPoly b m = X ^ (m + 1) - b X ^ m + (b - 1)`. -/
theorem X_sub_one_mul_poPoly (b m : ℕ) :
    (X - 1) * poPoly b m = X ^ (m + 1) - C (b : ℤ) * X ^ m + C ((b : ℤ) - 1) := by
  have hgeom : (X - 1) * ∑ j ∈ Finset.range m, (X : ℤ[X]) ^ j = X ^ m - 1 := by
    rw [mul_comm, geom_sum_mul]
  calc (X - 1) * poPoly b m
      = (X - 1) * X ^ m - C ((b : ℤ) - 1) * ((X - 1) * ∑ j ∈ Finset.range m, X ^ j) := by
        rw [poPoly_def]; ring
    _ = (X - 1) * X ^ m - C ((b : ℤ) - 1) * (X ^ m - 1) := by rw [hgeom]
    _ = X ^ (m + 1) - C (b : ℤ) * X ^ m + C ((b : ℤ) - 1) := by
        rw [map_sub, map_natCast, map_one]; ring

private lemma degree_sum_X_pow_lt (m : ℕ) :
    (∑ j ∈ Finset.range m, (X : ℤ[X]) ^ j).degree < (m : WithBot ℕ) := by
  refine (degree_sum_le _ _).trans_lt ?_
  have hbot : (⊥ : WithBot ℕ) < (m : WithBot ℕ) :=
    bot_lt_iff_ne_bot.mpr (WithBot.natCast_ne_bot m)
  refine (Finset.sup_lt_iff hbot).mpr fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [degree_X_pow]
  exact Nat.cast_lt.mpr hj

/-- `poPoly b m` is monic for every `b` and `m`. -/
theorem poPoly_monic (b m : ℕ) : (poPoly b m).Monic := by
  rw [poPoly_def]
  exact monic_X_pow_sub ((degree_C_mul_le' _ _).trans_lt (degree_sum_X_pow_lt m))

/-- `poPoly b m` has degree `m` for every `b` and `m`. -/
theorem poPoly_natDegree (b m : ℕ) : (poPoly b m).natDegree = m := by
  rw [poPoly_def]
  exact natDegree_X_pow_sub_of_degree_lt ((degree_C_mul_le' _ _).trans_lt (degree_sum_X_pow_lt m))

/-- `poPoly b m` is nonzero for every `b` and `m`. -/
theorem poPoly_ne_zero (b m : ℕ) : poPoly b m ≠ 0 := (poPoly_monic b m).ne_zero

/-- Characteristic polynomial of the totally distinct transition matrix:
`tdPoly b m = X ^ m - b X ^ (m - 1) + 1`. -/
noncomputable def tdPoly (b m : ℕ) : ℤ[X] :=
  X ^ m - C (b : ℤ) * X ^ (m - 1) + 1

theorem tdPoly_def (b m : ℕ) : tdPoly b m = X ^ m - C (b : ℤ) * X ^ (m - 1) + 1 := rfl

@[simp, grind =]
theorem aeval_tdPoly {R : Type*} [CommRing R] (b m : ℕ) (x : R) :
    aeval x (tdPoly b m) = x ^ m - (b : R) * x ^ (m - 1) + 1 := by
  simp [tdPoly_def]

private lemma degree_sub_td_lt (b : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    (C (b : ℤ) * X ^ (m - 1) - 1).degree < (m : WithBot ℕ) := by
  refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
  · refine (degree_C_mul_le' _ _).trans_lt ?_
    rw [degree_X_pow]
    exact Nat.cast_lt.mpr (by omega)
  · rw [degree_one, ← Nat.cast_zero]
    exact Nat.cast_lt.mpr (by omega)

/-- `tdPoly b m` is monic whenever `2 ≤ m`. -/
theorem tdPoly_monic (b : ℕ) {m : ℕ} (hm : 2 ≤ m) : (tdPoly b m).Monic := by
  rw [show tdPoly b m = X ^ m - (C (b : ℤ) * X ^ (m - 1) - 1) by rw [tdPoly_def]; ring]
  exact monic_X_pow_sub (degree_sub_td_lt b hm)

/-- `tdPoly b m` has degree `m` whenever `2 ≤ m`. -/
theorem tdPoly_natDegree (b : ℕ) {m : ℕ} (hm : 2 ≤ m) : (tdPoly b m).natDegree = m := by
  rw [show tdPoly b m = X ^ m - (C (b : ℤ) * X ^ (m - 1) - 1) by rw [tdPoly_def]; ring]
  exact natDegree_X_pow_sub_of_degree_lt (degree_sub_td_lt b hm)

/-- `tdPoly b m` is nonzero whenever `2 ≤ m`. -/
theorem tdPoly_ne_zero (b : ℕ) {m : ℕ} (hm : 2 ≤ m) : tdPoly b m ≠ 0 :=
  (tdPoly_monic b hm).ne_zero

/-- Characteristic polynomial of the mixed-pattern transition matrix:
`mixPoly b m = X ^ m - b X ^ (m - 1) + X - (b - 1)`. -/
noncomputable def mixPoly (b m : ℕ) : ℤ[X] :=
  X ^ m - C (b : ℤ) * X ^ (m - 1) + X - C ((b : ℤ) - 1)

theorem mixPoly_def (b m : ℕ) :
    mixPoly b m = X ^ m - C (b : ℤ) * X ^ (m - 1) + X - C ((b : ℤ) - 1) := rfl

@[simp, grind =]
theorem aeval_mixPoly {R : Type*} [CommRing R] (b m : ℕ) (x : R) :
    aeval x (mixPoly b m) = x ^ m - (b : R) * x ^ (m - 1) + x - ((b : R) - 1) := by
  simp [mixPoly_def, eq_intCast]

private lemma degree_sub_mix_lt (b : ℕ) {m : ℕ} (hm : 3 ≤ m) :
    (C (b : ℤ) * X ^ (m - 1) - X + C ((b : ℤ) - 1)).degree < (m : WithBot ℕ) := by
  refine (degree_add_le _ _).trans_lt (max_lt ((degree_sub_le _ _).trans_lt (max_lt ?_ ?_)) ?_)
  · refine (degree_C_mul_le' _ _).trans_lt ?_
    rw [degree_X_pow]
    exact Nat.cast_lt.mpr (by omega)
  · rw [degree_X, ← Nat.cast_one]
    exact Nat.cast_lt.mpr (by omega)
  · refine degree_C_le.trans_lt ?_
    rw [← Nat.cast_zero]
    exact Nat.cast_lt.mpr (by omega)

/-- `mixPoly b m` is monic whenever `3 ≤ m`. -/
theorem mixPoly_monic (b : ℕ) {m : ℕ} (hm : 3 ≤ m) : (mixPoly b m).Monic := by
  have heq : mixPoly b m = X ^ m - (C (b : ℤ) * X ^ (m - 1) - X + C ((b : ℤ) - 1)) := by
    rw [mixPoly_def]; ring
  rw [heq]
  exact monic_X_pow_sub (degree_sub_mix_lt b hm)

/-- `mixPoly b m` has degree `m` whenever `3 ≤ m`. -/
theorem mixPoly_natDegree (b : ℕ) {m : ℕ} (hm : 3 ≤ m) : (mixPoly b m).natDegree = m := by
  have heq : mixPoly b m = X ^ m - (C (b : ℤ) * X ^ (m - 1) - X + C ((b : ℤ) - 1)) := by
    rw [mixPoly_def]; ring
  rw [heq]
  exact natDegree_X_pow_sub_of_degree_lt (degree_sub_mix_lt b hm)

/-- `mixPoly b m` is nonzero whenever `3 ≤ m`. -/
theorem mixPoly_ne_zero (b : ℕ) {m : ℕ} (hm : 3 ≤ m) : mixPoly b m ≠ 0 :=
  (mixPoly_monic b hm).ne_zero

/-- The largest real root of `poPoly b m`. -/
noncomputable def poRoot (b m : ℕ) : ℝ := sSup {x : ℝ | aeval x (poPoly b m) = 0}

theorem poRoot_def (b m : ℕ) : poRoot b m = sSup {x : ℝ | aeval x (poPoly b m) = 0} := rfl

/-- The largest real root of `tdPoly b m`. -/
noncomputable def tdRoot (b m : ℕ) : ℝ := sSup {x : ℝ | aeval x (tdPoly b m) = 0}

theorem tdRoot_def (b m : ℕ) : tdRoot b m = sSup {x : ℝ | aeval x (tdPoly b m) = 0} := rfl

/-- The largest real root of `mixPoly b m`. -/
noncomputable def mixRoot (b m : ℕ) : ℝ := sSup {x : ℝ | aeval x (mixPoly b m) = 0}

theorem mixRoot_def (b m : ℕ) : mixRoot b m = sSup {x : ℝ | aeval x (mixPoly b m) = 0} := rfl

private lemma aeval_X_sub_one_mul_poPoly {b m : ℕ} (x : ℝ) :
    (x - 1) * aeval x (poPoly b m) = x ^ (m + 1) - (b : ℝ) * x ^ m + ((b : ℝ) - 1) := by
  have hid := congrArg (aeval x) (X_sub_one_mul_poPoly b m)
  simp only [map_mul, map_sub, map_add, map_pow, aeval_X, map_one, map_natCast] at hid
  simpa [aeval_C] using hid

private lemma aeval_poPoly_sub_one_neg {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    aeval ((b : ℝ) - 1) (poPoly b m) < 0 := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hid := aeval_X_sub_one_mul_poPoly (b := b) (m := m) ((b : ℝ) - 1)
  have hpow_fac : ((b : ℝ) - 1) ^ (m + 1) - (b : ℝ) * ((b : ℝ) - 1) ^ m + ((b : ℝ) - 1) =
      -((b : ℝ) - 1) * (((b : ℝ) - 1) ^ (m - 1) - 1) := by
    have hpow : ((b : ℝ) - 1) ^ m = ((b : ℝ) - 1) ^ (m - 1) * ((b : ℝ) - 1) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [pow_succ', hpow]; ring
  rw [hpow_fac] at hid
  have hpow2 : (2 : ℝ) ≤ ((b : ℝ) - 1) ^ (m - 1) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (m - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ ((b : ℝ) - 1) ^ (m - 1) := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hmul : ((b : ℝ) - 2) * aeval ((b : ℝ) - 1) (poPoly b m) < 0 := by
    have hpos_prod : 0 < ((b : ℝ) - 1) * (((b : ℝ) - 1) ^ (m - 1) - 1) :=
      mul_pos (by linarith) (by linarith)
    linarith [show ((b : ℝ) - 2) * aeval ((b : ℝ) - 1) (poPoly b m) =
      (((b : ℝ) - 1) - 1) * aeval ((b : ℝ) - 1) (poPoly b m) by ring]
  by_contra hge
  linarith [mul_nonneg (by linarith : 0 ≤ (b : ℝ) - 2) (not_lt.mp hge)]

private lemma aeval_poPoly_at_b {b m : ℕ} (hb : 3 ≤ b) : aeval (b : ℝ) (poPoly b m) = 1 := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hid := aeval_X_sub_one_mul_poPoly (b := b) (m := m) (b : ℝ)
  rw [show (b : ℝ) ^ (m + 1) - (b : ℝ) * (b : ℝ) ^ m + ((b : ℝ) - 1) = (b : ℝ) - 1 by ring] at hid
  exact mul_left_cancel₀ (by linarith : (b : ℝ) - 1 ≠ 0) (hid.trans (mul_one _).symm)

private lemma aeval_tdPoly_sub_one_neg {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    aeval ((b : ℝ) - 1) (tdPoly b m) < 0 := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  rw [aeval_tdPoly, show ((b : ℝ) - 1) ^ m = ((b : ℝ) - 1) ^ (m - 1) * ((b : ℝ) - 1) by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
  have hpow2 : (2 : ℝ) ≤ ((b : ℝ) - 1) ^ (m - 1) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (m - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ ((b : ℝ) - 1) ^ (m - 1) := pow_le_pow_left₀ (by norm_num) (by linarith) _
  linarith

private lemma aeval_tdPoly_at_b {b m : ℕ} (hm : 1 ≤ m) : aeval (b : ℝ) (tdPoly b m) = 1 := by
  rw [aeval_tdPoly, show (b : ℝ) ^ m = (b : ℝ) ^ (m - 1) * (b : ℝ) by
    rw [← pow_succ, Nat.sub_add_cancel hm]]
  ring

private lemma aeval_mixPoly_sub_one_neg {b m : ℕ} (hb : 3 ≤ b) (hm : 3 ≤ m) :
    aeval ((b : ℝ) - 1) (mixPoly b m) < 0 := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  rw [aeval_mixPoly, show ((b : ℝ) - 1) ^ m = ((b : ℝ) - 1) ^ (m - 1) * ((b : ℝ) - 1) by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
  linarith [pow_pos (by linarith : (0 : ℝ) < (b : ℝ) - 1) (m - 1)]

private lemma aeval_mixPoly_at_b {b m : ℕ} (hm : 1 ≤ m) : aeval (b : ℝ) (mixPoly b m) = 1 := by
  rw [aeval_mixPoly, show (b : ℝ) ^ m = (b : ℝ) ^ (m - 1) * (b : ℝ) by
    rw [← pow_succ, Nat.sub_add_cancel hm]]
  ring

private lemma tdPoly_rouche_ball_one {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    [DecidablePred (· ∈ ball (0 : ℂ) 1)] :
    (((tdPoly b m).map (Int.castRingHom ℂ)).roots.filter (· ∈ ball 0 1)).card = m - 1 := by
  let p : ℂ[X] := C (-(b : ℂ)) * X ^ (m - 1) + 1
  let q : ℂ[X] := (tdPoly b m).map (Int.castRingHom ℂ)
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : -(b : ℂ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hp_deg : p.natDegree = m - 1 := by
    have hlt : (1 : ℂ[X]).degree < (C (-(b : ℂ)) * X ^ (m - 1)).degree := by
      rw [degree_one, degree_C_mul_X_pow _ hb0, ← Nat.cast_zero]
      exact Nat.cast_lt.mpr (by omega)
    rw [show p = C (-(b : ℂ)) * X ^ (m - 1) + 1 from rfl,
      natDegree_add_eq_left_of_degree_lt hlt,
      natDegree_mul (C_ne_zero.mpr hb0) (pow_ne_zero _ X_ne_zero),
      natDegree_C, zero_add, natDegree_X_pow]
  have hp_ne : p ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hp_deg; omega
  have hq_ne : q ≠ 0 := ((tdPoly_monic b hm).map (Int.castRingHom ℂ)).ne_zero
  have hs : ∀ z ∈ sphere (0 : ℂ) 1, ‖p.eval z - q.eval z‖ < ‖p.eval z‖ := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hp_eval : p.eval z = 1 - (b : ℂ) * z ^ (m - 1) := by simp [p]; ring
    have hq_eval : q.eval z = z ^ m - (b : ℂ) * z ^ (m - 1) + 1 := by simp [q, tdPoly_def]
    rw [show p.eval z - q.eval z = -(z ^ m) by rw [hp_eval, hq_eval]; ring,
      norm_neg, norm_pow, hz, one_pow, hp_eval]
    have h1 := norm_sub_norm_le ((b : ℂ) * z ^ (m - 1)) 1
    rw [norm_sub_rev ((b : ℂ) * z ^ (m - 1)) 1] at h1
    have hrev : (b : ℝ) - 1 ≤ ‖1 - (b : ℂ) * z ^ (m - 1)‖ := by
      simpa [norm_mul, norm_pow, hz, Complex.norm_natCast] using h1
    linarith
  have hball : ∀ z ∈ p.roots, z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_roots hp_ne, IsRoot.def] at hz
    have hpz : (b : ℂ) * z ^ (m - 1) = 1 := by
      have hz0 : -(b : ℂ) * z ^ (m - 1) + 1 = 0 := by simpa [p] using hz
      linear_combination -hz0
    refine norm_lt_of_nat_mul_pow_eq (by omega) le_rfl ?_ hpz
    rw [norm_one, one_pow, mul_one]; linarith
  rw [← hp_deg]
  exact card_roots_filter_ball_eq_of_rouche hp_ne hq_ne 1 hs hball

private lemma mixPoly_rouche_ball_one {b m : ℕ} (hb : 3 ≤ b) (hm : 3 ≤ m)
    [DecidablePred (· ∈ ball (0 : ℂ) 1)] :
    (((mixPoly b m).map (Int.castRingHom ℂ)).roots.filter (· ∈ ball 0 1)).card = m - 1 := by
  let p : ℂ[X] := C (-(b : ℂ)) * X ^ (m - 1) - C ((b : ℂ) - 1)
  let q : ℂ[X] := (mixPoly b m).map (Int.castRingHom ℂ)
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : -(b : ℂ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hp_deg : p.natDegree = m - 1 := by
    have hsub : p = C (-(b : ℂ)) * X ^ (m - 1) + C (-((b : ℂ) - 1)) := by
      simp [p, sub_eq_add_neg]
    have hlt : (C (-((b : ℂ) - 1))).degree < (C (-(b : ℂ)) * X ^ (m - 1)).degree := by
      refine degree_C_le.trans_lt ?_
      rw [degree_C_mul_X_pow _ hb0, ← Nat.cast_zero]
      exact Nat.cast_lt.mpr (by omega)
    rw [hsub, natDegree_add_eq_left_of_degree_lt hlt,
      natDegree_mul (C_ne_zero.mpr hb0) (pow_ne_zero _ X_ne_zero),
      natDegree_C, zero_add, natDegree_X_pow]
  have hp_ne : p ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hp_deg; omega
  have hq_ne : q ≠ 0 := ((mixPoly_monic b hm).map (Int.castRingHom ℂ)).ne_zero
  have hs : ∀ z ∈ sphere (0 : ℂ) 1, ‖p.eval z - q.eval z‖ < ‖p.eval z‖ := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hp_eval : p.eval z = -((b : ℂ) * z ^ (m - 1) + ((b : ℂ) - 1)) := by simp [p]; ring
    have hq_eval : q.eval z = z ^ m - (b : ℂ) * z ^ (m - 1) + z - ((b : ℂ) - 1) := by
      simp [q, mixPoly_def, eq_intCast]
    have hzm : z ^ m = z * z ^ (m - 1) := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [show p.eval z - q.eval z = -(z * (z ^ (m - 1) + 1)) by rw [hp_eval, hq_eval, hzm]; ring,
      norm_neg, norm_mul, hz, one_mul, hp_eval, norm_neg]
    let w : ℂ := z ^ (m - 1)
    have hw : ‖w‖ = 1 := by simp [w, norm_pow, hz]
    have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hw
      rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at h
      linear_combination h
    have hre_ge : -1 ≤ w.re := (abs_le.mp (by simpa [hw] using Complex.abs_re_le_norm w)).1
    have hL : ‖w + 1‖ ^ 2 = 2 + 2 * w.re := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
      linear_combination hw2
    have hR : ‖(b : ℂ) * w + ((b : ℂ) - 1)‖ ^ 2 =
        (b : ℝ) ^ 2 + ((b : ℝ) - 1) ^ 2 + 2 * (b : ℝ) * ((b : ℝ) - 1) * w.re := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.natCast_re,
        Complex.natCast_im, zero_mul, sub_zero, Complex.one_re, Complex.add_im, Complex.sub_im,
        Complex.mul_im, add_zero, Complex.one_im, sub_self]
      linear_combination (b : ℝ) ^ 2 * hw2
    have hsq : ‖w + 1‖ ^ 2 < ‖(b : ℂ) * w + ((b : ℂ) - 1)‖ ^ 2 := by
      rw [hL, hR]
      have hbb : (6 : ℝ) ≤ (b : ℝ) * ((b : ℝ) - 1) := by nlinarith
      have hprod : 0 ≤ ((b : ℝ) * ((b : ℝ) - 1) - 1) * (1 + w.re) :=
        mul_nonneg (by linarith) (by linarith)
      linarith [show (b : ℝ) ^ 2 + ((b : ℝ) - 1) ^ 2 + 2 * (b : ℝ) * ((b : ℝ) - 1) * w.re -
          (2 + 2 * w.re) = 1 + 2 * (((b : ℝ) * ((b : ℝ) - 1) - 1) * (1 + w.re)) by ring]
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hball : ∀ z ∈ p.roots, z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_roots hp_ne, IsRoot.def] at hz
    have hpz : (b : ℂ) * z ^ (m - 1) = -((b : ℂ) - 1) := by
      have hz0 : -(b : ℂ) * z ^ (m - 1) - ((b : ℂ) - 1) = 0 := by simpa [p] using hz
      linear_combination -hz0
    refine norm_lt_of_nat_mul_pow_eq (by omega) le_rfl ?_ hpz
    rw [norm_neg, norm_sub_one_complex b (by omega), one_pow, mul_one]; linarith
  rw [← hp_deg]
  exact card_roots_filter_ball_eq_of_rouche hp_ne hq_ne 1 hs hball

private lemma poPoly_rouche_ball_r {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) {r : ℝ}
    (hr1 : 1 < r) (hr2 : r ≤ 2) [DecidablePred (· ∈ ball (0 : ℂ) r)] :
    ((((X - 1) * poPoly b m).map (Int.castRingHom ℂ)).roots.filter (· ∈ ball 0 r)).card = m := by
  let p : ℂ[X] := C (-(b : ℂ)) * X ^ m + C ((b : ℂ) - 1)
  let q : ℂ[X] := ((X - 1) * poPoly b m).map (Int.castRingHom ℂ)
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : -(b : ℂ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hp_deg : p.natDegree = m := by
    have hlt : (C ((b : ℂ) - 1)).degree < (C (-(b : ℂ)) * X ^ m).degree := by
      refine degree_C_le.trans_lt ?_
      rw [degree_C_mul_X_pow _ hb0, ← Nat.cast_zero]
      exact Nat.cast_lt.mpr (by omega)
    rw [show p = C (-(b : ℂ)) * X ^ m + C ((b : ℂ) - 1) from rfl,
      natDegree_add_eq_left_of_degree_lt hlt,
      natDegree_mul (C_ne_zero.mpr hb0) (pow_ne_zero _ X_ne_zero),
      natDegree_C, zero_add, natDegree_X_pow]
  have hp_ne : p ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hp_deg; omega
  have hq_mon : ((X - 1) * poPoly b m).Monic := (monic_X_sub_C 1).mul (poPoly_monic b m)
  have hq_ne : q ≠ 0 := (hq_mon.map (Int.castRingHom ℂ)).ne_zero
  have hs : ∀ z ∈ sphere (0 : ℂ) r, ‖p.eval z - q.eval z‖ < ‖p.eval z‖ := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hp_eval : p.eval z = ((b : ℂ) - 1) - (b : ℂ) * z ^ m := by simp [p]; ring
    have hq_eval : q.eval z = z ^ (m + 1) - (b : ℂ) * z ^ m + ((b : ℂ) - 1) := by
      rw [show q = ((X - 1) * poPoly b m).map (Int.castRingHom ℂ) from rfl, X_sub_one_mul_poPoly]
      simp [eq_intCast]
    rw [show p.eval z - q.eval z = -(z ^ (m + 1)) by rw [hp_eval, hq_eval]; ring,
      norm_neg, norm_pow, hz, hp_eval]
    have h1 := norm_sub_norm_le ((b : ℂ) * z ^ m) ((b : ℂ) - 1)
    rw [norm_sub_rev ((b : ℂ) * z ^ m) ((b : ℂ) - 1)] at h1
    have hrev : (b : ℝ) * r ^ m - ((b : ℝ) - 1) ≤ ‖((b : ℂ) - 1) - (b : ℂ) * z ^ m‖ := by
      simpa [norm_mul, norm_pow, hz, Complex.norm_natCast, norm_sub_one_complex b (by omega)]
        using h1
    refine lt_of_lt_of_le ?_ hrev
    let S : ℝ := ∑ j ∈ Finset.range m, r ^ j
    have hS1 : r ^ m - 1 = (r - 1) * S := by rw [mul_comm, geom_sum_mul]
    have hS2 : r ^ (m + 1) - 1 = (r - 1) * (1 + r * S) := by
      have hsum : ∑ j ∈ Finset.range (m + 1), r ^ j = 1 + r * S := by
        rw [Finset.sum_range_succ', Finset.mul_sum]; simp only [pow_zero, pow_succ']; ring
      calc r ^ (m + 1) - 1
          = (∑ j ∈ Finset.range (m + 1), r ^ j) * (r - 1) := (geom_sum_mul r (m + 1)).symm
        _ = (r - 1) * (1 + r * S) := by rw [hsum]; ring
    have hS_gt : 2 < S := by
      have hle : r ^ 0 + r ^ 1 ≤ S :=
        Finset.add_le_sum (fun _ _ ↦ pow_nonneg (by linarith) _)
          (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) (by decide)
      simp only [pow_zero, pow_one] at hle; linarith
    have hid : (b : ℝ) * r ^ m - ((b : ℝ) - 1) - r ^ (m + 1) =
        (r - 1) * ((b : ℝ) * S - (1 + r * S)) := by
      calc (b : ℝ) * r ^ m - ((b : ℝ) - 1) - r ^ (m + 1)
          = (b : ℝ) * (r ^ m - 1) - (r ^ (m + 1) - 1) := by ring
        _ = (r - 1) * ((b : ℝ) * S - (1 + r * S)) := by rw [hS1, hS2]; ring
    have hbrS : 1 * S ≤ ((b : ℝ) - r) * S :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hpos : 0 < (r - 1) * ((b : ℝ) * S - (1 + r * S)) := mul_pos (by linarith) (by linarith)
    linarith
  have hball : ∀ z ∈ p.roots, z ∈ ball (0 : ℂ) r := by
    intro z hz
    rw [mem_roots hp_ne, IsRoot.def] at hz
    have hpz : (b : ℂ) * z ^ m = (b : ℂ) - 1 := by
      have hz0 : -(b : ℂ) * z ^ m + ((b : ℂ) - 1) = 0 := by simpa [p] using hz
      linear_combination -hz0
    refine norm_lt_of_nat_mul_pow_eq (by omega) hr1.le ?_ hpz
    rw [norm_sub_one_complex b (by omega)]
    linarith [mul_le_mul_of_nonneg_left
      (one_le_pow₀ hr1.le : 1 ≤ r ^ m) (by linarith : 0 ≤ (b : ℝ))]
  simpa [hp_deg, q] using card_roots_filter_ball_eq_of_rouche hp_ne hq_ne r hs hball

private lemma norm_eq_one_add_of_add_eq {u : ℂ} (hu : ‖u‖ = 1) {c : ℝ} (hc : 0 < c)
    (hsum : ‖u + (c : ℂ)‖ = 1 + c) : u = 1 := by
  have hsq : ‖u + (c : ℂ)‖ ^ 2 = (1 + c) ^ 2 := by rw [hsum]
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at h
    linear_combination h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero] at hsq
  have hre : u.re = 1 :=
    mul_left_cancel₀ (by positivity : 2 * c ≠ 0) (by linear_combination hsq - hu2)
  have him : u.im = 0 := sq_eq_zero_iff.mp (by rw [hre, one_pow] at hu2; linarith)
  exact Complex.ext hre him

private lemma poPoly_root_spec {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    poRoot b m ∈ Set.Ioo ((b : ℝ) - 1) b ∧
      aeval (poRoot b m) (poPoly b m) = 0 ∧
      TauCeti.IsPisot (poRoot b m) ∧
      (∀ z ∈ (poPoly b m).aroots ℂ, z ≠ poRoot b m → ‖z‖ < 1) ∧
      (∀ x : ℝ, 1 ≤ x → aeval x (poPoly b m) = 0 → x = poRoot b m) := by
  classical
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  obtain ⟨θ, hθIoo, hθ0⟩ :=
    root_mem_Ioo_of_eval (by linarith : (b : ℝ) - 1 < b)
      (aeval_poPoly_sub_one_neg hb hm) (by rw [aeval_poPoly_at_b hb]; positivity)
  have hθ1 : 1 < θ := by linarith [hθIoo.1]
  have hθ2 : 2 < θ := by linarith [hθIoo.1]
  let P : ℤ[X] := poPoly b m
  let PC : ℂ[X] := P.map (Int.castRingHom ℂ)
  let QC : ℂ[X] := ((X - 1) * P).map (Int.castRingHom ℂ)
  have hPmon : P.Monic := poPoly_monic b m
  have hPCne : PC ≠ 0 := (hPmon.map (Int.castRingHom ℂ)).ne_zero
  have hQCne : QC ≠ 0 := (((monic_X_sub_C 1).mul hPmon).map (Int.castRingHom ℂ)).ne_zero
  have hQC_eq : QC = (X - C 1) * PC := by
    simp [QC, PC, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
  have hQCdeg : QC.natDegree = m + 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      show (X - 1 : ℤ[X]) = X - C 1 from by simp,
      (monic_X_sub_C (1 : ℤ)).natDegree_mul' (poPoly_ne_zero b m),
      natDegree_X_sub_C, poPoly_natDegree b m, add_comm]
  have hQCcard : QC.roots.card = m + 1 := by
    rw [← hQCdeg, (IsAlgClosed.splits QC).natDegree_eq_card_roots]
  have hθC_mem : (θ : ℂ) ∈ PC.roots := by
    simpa [aroots_def, PC, P] using (real_mem_aroots_complex_iff hPmon θ).mpr hθ0
  have hθQ_mem : (θ : ℂ) ∈ QC.roots := by
    rw [hQC_eq, roots_mul (mul_ne_zero (X_sub_C_ne_zero 1) hPCne), Multiset.mem_add]
    exact Or.inr hθC_mem
  have hroots_ball : ∀ z ∈ P.aroots ℂ, z ≠ θ → ‖z‖ < 1 := by
    intro z hz hne
    have hzP : z ∈ PC.roots := by simpa [aroots_def, PC, P] using hz
    have hzQ : z ∈ QC.roots := by
      rw [hQC_eq, roots_mul (mul_ne_zero (X_sub_C_ne_zero 1) hPCne), Multiset.mem_add]
      exact Or.inr hzP
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with h1 | hgt1
    · have hqz : QC.eval z = 0 := (mem_roots hQCne).mp hzQ
      rw [show QC = ((X - 1) * P).map (Int.castRingHom ℂ) from rfl, X_sub_one_mul_poPoly] at hqz
      have heq : z ^ (m + 1) - (b : ℂ) * z ^ m + ((b : ℂ) - 1) = 0 := by
        simpa [eq_intCast] using hqz
      have hbz : (b : ℂ) * z ^ m = z ^ (m + 1) + (((b : ℝ) - 1 : ℝ) : ℂ) := by
        push_cast; linear_combination -heq
      have hnorm : (b : ℝ) = ‖z ^ (m + 1) + (((b : ℝ) - 1 : ℝ) : ℂ)‖ := by
        simpa [norm_mul, norm_pow, ← h1, Complex.norm_natCast] using congrArg norm hbz
      have htri : ‖z ^ (m + 1) + (((b : ℝ) - 1 : ℝ) : ℂ)‖ ≤ 1 + ((b : ℝ) - 1) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_pow, ← h1, one_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hzm1 : z ^ (m + 1) = 1 :=
        norm_eq_one_add_of_add_eq (c := (b : ℝ) - 1)
          (by rw [norm_pow, ← h1, one_pow]) (by linarith) (by linarith)
      have hzm : z ^ m = 1 :=
        mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (b : ℂ) ≠ 0)
          (by rw [hbz, hzm1]; push_cast; ring)
      have hz_one : z = 1 := by simpa [pow_succ, hzm] using hzm1
      have hpz1 : P.eval 1 = 0 := by
        have hpc : PC.eval 1 = 0 := hz_one ▸ (mem_roots hPCne).mp hzP
        exact_mod_cast (by simpa [PC, eval_map] using hpc : ((P.eval 1 : ℤ) : ℂ) = 0)
      have hval : P.eval 1 = 1 - ((b : ℤ) - 1) * m := by simp [P, poPoly_def]
      have h4 : (4 : ℤ) ≤ ((b : ℤ) - 1) * m :=
        (mul_le_mul (by omega : (2 : ℤ) ≤ b - 1) (by omega : (2 : ℤ) ≤ m)
          (by norm_num) (by omega)).trans' (by norm_num)
      omega
    · let r : ℝ := min 2 ((1 + ‖z‖) / 2)
      have hr1 : 1 < r := lt_min one_lt_two (by linarith)
      have hr2 : r ≤ 2 := min_le_left _ _
      have hrz : r < ‖z‖ := (min_le_right _ _).trans_lt (by linarith)
      have hrθ : r < θ := hr2.trans_lt hθ2
      have hsplit_r := congrArg Multiset.card
        (Multiset.filter_add_not (· ∈ ball (0 : ℂ) r) QC.roots)
      rw [Multiset.card_add, poPoly_rouche_ball_r hb hm hr1 hr2, hQCcard] at hsplit_r
      have hnotr_card : (QC.roots.filter (fun w ↦ w ∉ ball (0 : ℂ) r)).card = 1 := by omega
      have hθ_not_r : (θ : ℂ) ∉ ball (0 : ℂ) r := by
        simp only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, not_lt]
        exact hrθ.le.trans (le_abs_self θ)
      have hz_not_r : z ∉ ball (0 : ℂ) r := by
        simp only [mem_ball, dist_zero_right, not_lt]; exact hrz.le
      have hnotr_eq : QC.roots.filter (fun w ↦ w ∉ ball (0 : ℂ) r) = {(θ : ℂ)} := by
        obtain ⟨w, hw⟩ := Multiset.card_eq_one.mp hnotr_card
        have hmem : (θ : ℂ) ∈ QC.roots.filter (fun w ↦ w ∉ ball (0 : ℂ) r) :=
          Multiset.mem_filter.mpr ⟨hθQ_mem, hθ_not_r⟩
        rw [hw, Multiset.mem_singleton] at hmem
        rw [hw, ← hmem]
      have hmemz : z ∈ QC.roots.filter (fun w ↦ w ∉ ball (0 : ℂ) r) :=
        Multiset.mem_filter.mpr ⟨hzQ, hz_not_r⟩
      rw [hnotr_eq, Multiset.mem_singleton] at hmemz
      exact hne hmemz
  have hpisot : TauCeti.IsPisot θ := TauCeti.IsPisot.of_monic hPmon hθ0 hθ1 hroots_ball
  have hx_eq : ∀ x : ℝ, 1 ≤ x → aeval x P = 0 → x = θ := by
    intro x hx1 hx0
    have hxC : (x : ℂ) ∈ P.aroots ℂ := (real_mem_aroots_complex_iff hPmon x).mpr hx0
    by_contra hne
    have hlt := hroots_ball (x : ℂ) hxC (by exact_mod_cast hne)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hx1)] at hlt
    exact (hx1.trans_lt hlt).false
  have hx_le : ∀ x : ℝ, aeval x P = 0 → x ≤ θ := fun x hx0 ↦
    (le_or_gt 1 x).elim (fun hx1 ↦ (hx_eq x hx1 hx0).le) (fun hx1 ↦ (hx1.trans hθ1).le)
  have hsSup : poRoot b m = θ := by rw [poRoot_def]; exact IsGreatest.csSup_eq ⟨hθ0, hx_le⟩
  rw [hsSup]
  exact ⟨hθIoo, hθ0, hpisot, hroots_ball, hx_eq⟩

private lemma tdRoot_spec_aux {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    tdRoot b m ∈ Set.Ioo ((b : ℝ) - 1) b ∧
      aeval (tdRoot b m) (tdPoly b m) = 0 ∧
      TauCeti.IsPisot (tdRoot b m) ∧
      (∀ z ∈ (tdPoly b m).aroots ℂ, z ≠ tdRoot b m → ‖z‖ < 1) ∧
      (∀ x : ℝ, 1 ≤ x → aeval x (tdPoly b m) = 0 → x = tdRoot b m) := by
  classical
  have ha1 : (1 : ℝ) < (b : ℝ) - 1 := by
    have : (3 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  obtain ⟨θ, hIoo, h0, hpisot, hball, -, heq, hs⟩ := pisot_root_analysis (tdPoly_monic b hm)
    (by omega) (tdPoly_natDegree b hm) ha1 (by linarith) (aeval_tdPoly_sub_one_neg hb hm)
    (by rw [aeval_tdPoly_at_b (by omega)]; positivity) (tdPoly_rouche_ball_one hb hm)
  have hroot : tdRoot b m = θ := by rwa [tdRoot_def]
  rw [hroot]
  exact ⟨hIoo, h0, hpisot, hball, heq⟩

private lemma mixRoot_spec_aux {b m : ℕ} (hb : 3 ≤ b) (hm : 3 ≤ m) :
    mixRoot b m ∈ Set.Ioo ((b : ℝ) - 1) b ∧
      aeval (mixRoot b m) (mixPoly b m) = 0 ∧
      TauCeti.IsPisot (mixRoot b m) ∧
      (∀ z ∈ (mixPoly b m).aroots ℂ, z ≠ mixRoot b m → ‖z‖ < 1) ∧
      (∀ x : ℝ, 1 ≤ x → aeval x (mixPoly b m) = 0 → x = mixRoot b m) := by
  classical
  have ha1 : (1 : ℝ) < (b : ℝ) - 1 := by
    have : (3 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  obtain ⟨θ, hIoo, h0, hpisot, hball, -, heq, hs⟩ := pisot_root_analysis (mixPoly_monic b hm)
    (by omega) (mixPoly_natDegree b hm) ha1 (by linarith) (aeval_mixPoly_sub_one_neg hb hm)
    (by rw [aeval_mixPoly_at_b (by omega)]; positivity) (mixPoly_rouche_ball_one hb hm)
  have hroot : mixRoot b m = θ := by rwa [mixRoot_def]
  rw [hroot]
  exact ⟨hIoo, h0, hpisot, hball, heq⟩

/-- `poRoot b m` lies in `((b : ℝ) - 1, b)` for `3 ≤ b` and `2 ≤ m`. -/
theorem poRoot_mem_Ioo {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    poRoot b m ∈ Set.Ioo ((b : ℝ) - 1) b := (poPoly_root_spec hb hm).1

/-- `(b : ℝ) - 1 < poRoot b m` for `3 ≤ b` and `2 ≤ m`. -/
theorem sub_one_lt_poRoot {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) : (b : ℝ) - 1 < poRoot b m :=
  (poRoot_mem_Ioo hb hm).1

/-- `poRoot b m < b` for `3 ≤ b` and `2 ≤ m`. -/
theorem poRoot_lt {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) : poRoot b m < (b : ℝ) :=
  (poRoot_mem_Ioo hb hm).2

/-- `1 < poRoot b m` for `3 ≤ b` and `2 ≤ m`. -/
theorem one_lt_poRoot {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) : 1 < poRoot b m := by
  have : (3 : ℝ) ≤ b := by exact_mod_cast hb
  linarith [sub_one_lt_poRoot hb hm]

/-- `0 < poRoot b m` for `3 ≤ b` and `2 ≤ m`. -/
theorem poRoot_pos {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) : 0 < poRoot b m :=
  zero_lt_one.trans (one_lt_poRoot hb hm)

/-- `poRoot b m` is a root of `poPoly b m`. -/
theorem poRoot_aeval {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    aeval (poRoot b m) (poPoly b m) = 0 := (poPoly_root_spec hb hm).2.1

/-- Every complex conjugate `z ≠ poRoot b m` of `poPoly b m` lies in the open unit disk. -/
theorem poRoot_aroots_norm_lt_one {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) {z : ℂ}
    (hz : z ∈ (poPoly b m).aroots ℂ) (hne : z ≠ poRoot b m) : ‖z‖ < 1 :=
  (poPoly_root_spec hb hm).2.2.2.1 z hz hne

/-- `poRoot b m` is a Pisot number (`TauCeti.IsPisot`) for `3 ≤ b` and `2 ≤ m`. -/
theorem isPisot_poRoot {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) : TauCeti.IsPisot (poRoot b m) :=
  (poPoly_root_spec hb hm).2.2.1

/-- Any real root `x ≥ 1` of `poPoly b m` equals `poRoot b m`. -/
theorem eq_poRoot_of_one_le {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) {x : ℝ} (hx1 : 1 ≤ x)
    (hx0 : aeval x (poPoly b m) = 0) : x = poRoot b m :=
  (poPoly_root_spec hb hm).2.2.2.2 x hx1 hx0

/-- `tdRoot b m` lies in `((b : ℝ) - 1, b)` for `3 ≤ b` and `2 ≤ m`. -/
theorem tdRoot_mem_Ioo {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    tdRoot b m ∈ Set.Ioo ((b : ℝ) - 1) b := (tdRoot_spec_aux hb hm).1

/-- `(b : ℝ) - 1 < tdRoot b m` for `3 ≤ b` and `2 ≤ m`. -/
theorem sub_one_lt_tdRoot {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) : (b : ℝ) - 1 < tdRoot b m :=
  (tdRoot_mem_Ioo hb hm).1

/-- `tdRoot b m < b` for `3 ≤ b` and `2 ≤ m`. -/
theorem tdRoot_lt {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) : tdRoot b m < (b : ℝ) :=
  (tdRoot_mem_Ioo hb hm).2

/-- `1 < tdRoot b m` for `3 ≤ b` and `2 ≤ m`. -/
theorem one_lt_tdRoot {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) : 1 < tdRoot b m := by
  have : (3 : ℝ) ≤ b := by exact_mod_cast hb
  linarith [sub_one_lt_tdRoot hb hm]

/-- `0 < tdRoot b m` for `3 ≤ b` and `2 ≤ m`. -/
theorem tdRoot_pos {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) : 0 < tdRoot b m :=
  zero_lt_one.trans (one_lt_tdRoot hb hm)

/-- `tdRoot b m` is a root of `tdPoly b m`. -/
theorem tdRoot_aeval {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    aeval (tdRoot b m) (tdPoly b m) = 0 := (tdRoot_spec_aux hb hm).2.1

/-- Every complex conjugate `z ≠ tdRoot b m` of `tdPoly b m` lies in the open unit disk. -/
theorem tdRoot_aroots_norm_lt_one {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) {z : ℂ}
    (hz : z ∈ (tdPoly b m).aroots ℂ) (hne : z ≠ tdRoot b m) : ‖z‖ < 1 :=
  (tdRoot_spec_aux hb hm).2.2.2.1 z hz hne

/-- `tdRoot b m` is a Pisot number (`TauCeti.IsPisot`) for `3 ≤ b` and `2 ≤ m`. -/
theorem isPisot_tdRoot {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) : TauCeti.IsPisot (tdRoot b m) :=
  (tdRoot_spec_aux hb hm).2.2.1

/-- Any real root `x ≥ 1` of `tdPoly b m` equals `tdRoot b m`. -/
theorem eq_tdRoot_of_one_le {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) {x : ℝ} (hx1 : 1 ≤ x)
    (hx0 : aeval x (tdPoly b m) = 0) : x = tdRoot b m :=
  (tdRoot_spec_aux hb hm).2.2.2.2 x hx1 hx0

/-- `mixRoot b m` lies in `((b : ℝ) - 1, b)` for `3 ≤ b` and `3 ≤ m`. -/
theorem mixRoot_mem_Ioo {b m : ℕ} (hb : 3 ≤ b) (hm : 3 ≤ m) :
    mixRoot b m ∈ Set.Ioo ((b : ℝ) - 1) b := (mixRoot_spec_aux hb hm).1

/-- `(b : ℝ) - 1 < mixRoot b m` for `3 ≤ b` and `3 ≤ m`. -/
theorem sub_one_lt_mixRoot {b m : ℕ} (hb : 3 ≤ b) (hm : 3 ≤ m) : (b : ℝ) - 1 < mixRoot b m :=
  (mixRoot_mem_Ioo hb hm).1

/-- `mixRoot b m < b` for `3 ≤ b` and `3 ≤ m`. -/
theorem mixRoot_lt {b m : ℕ} (hb : 3 ≤ b) (hm : 3 ≤ m) : mixRoot b m < (b : ℝ) :=
  (mixRoot_mem_Ioo hb hm).2

/-- `1 < mixRoot b m` for `3 ≤ b` and `3 ≤ m`. -/
theorem one_lt_mixRoot {b m : ℕ} (hb : 3 ≤ b) (hm : 3 ≤ m) : 1 < mixRoot b m := by
  have : (3 : ℝ) ≤ b := by exact_mod_cast hb
  linarith [sub_one_lt_mixRoot hb hm]

/-- `0 < mixRoot b m` for `3 ≤ b` and `3 ≤ m`. -/
theorem mixRoot_pos {b m : ℕ} (hb : 3 ≤ b) (hm : 3 ≤ m) : 0 < mixRoot b m :=
  zero_lt_one.trans (one_lt_mixRoot hb hm)

/-- `mixRoot b m` is a root of `mixPoly b m`. -/
theorem mixRoot_aeval {b m : ℕ} (hb : 3 ≤ b) (hm : 3 ≤ m) :
    aeval (mixRoot b m) (mixPoly b m) = 0 := (mixRoot_spec_aux hb hm).2.1

/-- Every complex conjugate `z ≠ mixRoot b m` of `mixPoly b m` lies in the open unit disk. -/
theorem mixRoot_aroots_norm_lt_one {b m : ℕ} (hb : 3 ≤ b) (hm : 3 ≤ m) {z : ℂ}
    (hz : z ∈ (mixPoly b m).aroots ℂ) (hne : z ≠ mixRoot b m) : ‖z‖ < 1 :=
  (mixRoot_spec_aux hb hm).2.2.2.1 z hz hne

/-- `mixRoot b m` is a Pisot number (`TauCeti.IsPisot`) for `3 ≤ b` and `3 ≤ m`. -/
theorem isPisot_mixRoot {b m : ℕ} (hb : 3 ≤ b) (hm : 3 ≤ m) : TauCeti.IsPisot (mixRoot b m) :=
  (mixRoot_spec_aux hb hm).2.2.1

/-- Any real root `x ≥ 1` of `mixPoly b m` equals `mixRoot b m`. -/
theorem eq_mixRoot_of_one_le {b m : ℕ} (hb : 3 ≤ b) (hm : 3 ≤ m) {x : ℝ} (hx1 : 1 ≤ x)
    (hx0 : aeval x (mixPoly b m) = 0) : x = mixRoot b m :=
  (mixRoot_spec_aux hb hm).2.2.2.2 x hx1 hx0

private lemma tdRoot_lt_of_aeval_pos {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) {x : ℝ}
    (hx_lo : (b : ℝ) - 1 < x) (hx_pos : 0 < aeval x (tdPoly b m)) : tdRoot b m < x := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  by_contra hle
  have hne : x ≠ tdRoot b m := fun h ↦ by rw [h, tdRoot_aeval hb hm] at hx_pos; exact hx_pos.false
  obtain ⟨r, hrIoo, hr0⟩ := root_mem_Ioo_of_eval hx_lo (aeval_tdPoly_sub_one_neg hb hm) hx_pos
  have hreq := eq_tdRoot_of_one_le hb hm (by linarith [hrIoo.1]) hr0
  linarith [not_lt.mp hle, hrIoo.2]

private lemma lt_tdRoot_of_aeval_neg {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) {x : ℝ}
    (hx_hi : x < (b : ℝ)) (hx_neg : aeval x (tdPoly b m) < 0) : x < tdRoot b m := by
  by_contra hle
  have hne : tdRoot b m ≠ x := fun h ↦ by rw [← h, tdRoot_aeval hb hm] at hx_neg; exact hx_neg.false
  have hlt : tdRoot b m < x := lt_of_le_of_ne (not_lt.mp hle) hne
  obtain ⟨r, hrIoo, hr0⟩ :=
    root_mem_Ioo_of_eval hx_hi hx_neg (by rw [aeval_tdPoly_at_b (by omega)]; positivity)
  have hreq := eq_tdRoot_of_one_le hb hm ((one_lt_tdRoot hb hm).le.trans (hlt.trans hrIoo.1).le) hr0
  linarith [hrIoo.1]

/-- Strict ordering `tdRoot b m < poRoot b m` for `3 ≤ b` and `2 ≤ m`. -/
theorem tdRoot_lt_poRoot {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) : tdRoot b m < poRoot b m := by
  let r := poRoot b m
  have hid := aeval_X_sub_one_mul_poPoly (b := b) (m := m) r
  rw [poRoot_aeval hb hm, mul_zero] at hid
  have hpow : r ^ m = r ^ (m - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hmul : (r - 1) * aeval r (tdPoly b m) = (r ^ (m - 1) - 1) * ((b : ℝ) - r) := by
    rw [aeval_tdPoly]
    calc (r - 1) * (r ^ m - (b : ℝ) * r ^ (m - 1) + 1)
        = (r ^ (m + 1) - (b : ℝ) * r ^ m + ((b : ℝ) - 1)) +
            (r ^ (m - 1) - 1) * ((b : ℝ) - r) := by rw [pow_succ', hpow]; ring
      _ = (r ^ (m - 1) - 1) * ((b : ℝ) - r) := by rw [← hid, zero_add]
  have h1 : 1 < r := one_lt_poRoot hb hm
  have hprod : 0 < (r - 1) * aeval r (tdPoly b m) := by
    rw [hmul]
    exact mul_pos (sub_pos.mpr (one_lt_pow₀ h1 (by omega))) (sub_pos.mpr (poRoot_lt hb hm))
  exact tdRoot_lt_of_aeval_pos hb hm (sub_one_lt_poRoot hb hm)
    (pos_of_mul_pos_right hprod (sub_pos.mpr h1).le)

/-- Sharp ordering `tdRoot b m < mixRoot b m` for `3 ≤ b` and `3 ≤ m`. -/
theorem tdRoot_lt_mixRoot {b m : ℕ} (hb : 3 ≤ b) (hm : 3 ≤ m) : tdRoot b m < mixRoot b m := by
  have hmix := mixRoot_aeval hb hm
  rw [aeval_mixPoly] at hmix
  have hpos : 0 < aeval (mixRoot b m) (tdPoly b m) := by
    rw [aeval_tdPoly, show mixRoot b m ^ m - (b : ℝ) * mixRoot b m ^ (m - 1) + 1 =
      (b : ℝ) - mixRoot b m by linarith]
    exact sub_pos.mpr (mixRoot_lt hb hm)
  exact tdRoot_lt_of_aeval_pos hb (by omega) (sub_one_lt_mixRoot hb hm) hpos

/-- Sharp ordering `mixRoot b m < poRoot b m` for `3 ≤ b` and `3 ≤ m`. -/
theorem mixRoot_lt_poRoot {b m : ℕ} (hb : 3 ≤ b) (hm : 3 ≤ m) : mixRoot b m < poRoot b m := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  let q := poRoot b m
  have hpo : aeval q (poPoly b m) = 0 := poRoot_aeval hb (by omega)
  have hid := aeval_X_sub_one_mul_poPoly (b := b) (m := m) q
  rw [hpo, mul_zero] at hid
  have hpow : q ^ m = q ^ (m - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hpos_mul : 0 < q * aeval q (mixPoly b m) := by
    rw [aeval_mixPoly]
    have heq : q * (q ^ m - (b : ℝ) * q ^ (m - 1) + q - ((b : ℝ) - 1)) =
        (q ^ (m + 1) - (b : ℝ) * q ^ m + ((b : ℝ) - 1)) +
          (q ^ 2 - ((b : ℝ) - 1) * (q + 1)) := by rw [pow_succ', hpow]; ring
    rw [heq, ← hid, zero_add]
    have hlam : q ^ m = ((b : ℝ) - 1) * ∑ j ∈ Finset.range m, q ^ j := by
      rw [aeval_poPoly] at hpo; linarith
    have hsum_gt : q ^ (m - 2) + q ^ (m - 1) < ∑ j ∈ Finset.range m, q ^ j := by
      have hsub : {0, m - 2, m - 1} ⊆ Finset.range m := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      have hle : ∑ k ∈ ({0, m - 2, m - 1} : Finset ℕ), q ^ k ≤ ∑ j ∈ Finset.range m, q ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          pow_nonneg (poRoot_pos hb (by omega)).le _
      have h3 : ∑ k ∈ ({0, m - 2, m - 1} : Finset ℕ), q ^ k = 1 + (q ^ (m - 2) + q ^ (m - 1)) := by
        rw [Finset.sum_insert (by simp [show (0 : ℕ) ≠ m - 2 by omega,
            show (0 : ℕ) ≠ m - 1 by omega]),
          Finset.sum_insert (by simp [show m - 2 ≠ m - 1 by omega]),
          Finset.sum_singleton, pow_zero]
      linarith
    have hmul_gt := mul_lt_mul_of_pos_left hsum_gt (by linarith : (0 : ℝ) < (b : ℝ) - 1)
    rw [← hlam, show q ^ m = q ^ (m - 2) * q ^ 2 by rw [← pow_add, show m - 2 + 2 = m by omega],
      show ((b : ℝ) - 1) * (q ^ (m - 2) + q ^ (m - 1)) = q ^ (m - 2) * (((b : ℝ) - 1) * (q + 1)) by
        rw [show q ^ (m - 1) = q ^ (m - 2) * q by
          rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]]; ring] at hmul_gt
    linarith [lt_of_mul_lt_mul_left hmul_gt (pow_nonneg (poRoot_pos hb (by omega)).le (m - 2))]
  have hpos : 0 < aeval q (mixPoly b m) :=
    pos_of_mul_pos_right hpos_mul (poRoot_pos hb (by omega)).le
  by_contra hle
  obtain ⟨r, hrIoo, hr0⟩ := root_mem_Ioo_of_eval (sub_one_lt_poRoot hb (by omega))
    (aeval_mixPoly_sub_one_neg hb hm) hpos
  have hreq := eq_mixRoot_of_one_le hb hm (by linarith [hrIoo.1]) hr0
  linarith [not_lt.mp hle, hrIoo.2]

/-- Quantitative lower bound `(b : ℝ) - (((b : ℝ) - 1) ^ (m - 1))⁻¹ < tdRoot b m` for `3 ≤ b`
and `2 ≤ m`. -/
theorem sub_inv_pow_lt_tdRoot {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    (b : ℝ) - (((b : ℝ) - 1) ^ (m - 1))⁻¹ < tdRoot b m := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hpow_ge : (2 : ℝ) ≤ ((b : ℝ) - 1) ^ (m - 1) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (m - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ ((b : ℝ) - 1) ^ (m - 1) := pow_le_pow_left₀ (by norm_num) (by linarith) _
  let x : ℝ := (b : ℝ) - (((b : ℝ) - 1) ^ (m - 1))⁻¹
  have hinv_lt : (((b : ℝ) - 1) ^ (m - 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hinv_pos : 0 < (((b : ℝ) - 1) ^ (m - 1))⁻¹ := by positivity
  have hx_gt : (b : ℝ) - 1 < x := by dsimp [x]; linarith
  have hx_lt : x < b := by dsimp [x]; linarith
  have hneg : aeval x (tdPoly b m) < 0 := by
    rw [aeval_tdPoly]
    have hpow : x ^ m = x ^ (m - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hxb : x - b = -(((b : ℝ) - 1) ^ (m - 1))⁻¹ := by dsimp [x]; ring
    have heq : x ^ m - (b : ℝ) * x ^ (m - 1) + 1 = 1 - (x / ((b : ℝ) - 1)) ^ (m - 1) := by
      calc x ^ m - (b : ℝ) * x ^ (m - 1) + 1
          = x ^ (m - 1) * (x - b) + 1 := by rw [hpow]; ring
        _ = 1 - x ^ (m - 1) / ((b : ℝ) - 1) ^ (m - 1) := by rw [hxb]; ring
        _ = 1 - (x / ((b : ℝ) - 1)) ^ (m - 1) := by rw [div_pow]
    rw [heq]
    linarith [one_lt_pow₀ ((one_lt_div (by linarith)).mpr hx_gt) (by omega : m - 1 ≠ 0)]
  exact lt_tdRoot_of_aeval_neg hb hm hx_lt hneg

/-- Quantitative upper bound `tdRoot b m < (b : ℝ) - ((b : ℝ) ^ (m - 1))⁻¹` for `3 ≤ b` and
`2 ≤ m`. -/
theorem tdRoot_lt_sub_inv_pow {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    tdRoot b m < (b : ℝ) - ((b : ℝ) ^ (m - 1))⁻¹ := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hpow_ge : (3 : ℝ) ≤ (b : ℝ) ^ (m - 1) := by
    calc (3 : ℝ) = (3 : ℝ) ^ 1 := (pow_one 3).symm
      _ ≤ (3 : ℝ) ^ (m - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (b : ℝ) ^ (m - 1) := pow_le_pow_left₀ (by norm_num) hb3 _
  let x : ℝ := (b : ℝ) - ((b : ℝ) ^ (m - 1))⁻¹
  have hinv_lt : ((b : ℝ) ^ (m - 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hinv_pos : 0 < ((b : ℝ) ^ (m - 1))⁻¹ := by positivity
  have hx_gt : (b : ℝ) - 1 < x := by dsimp [x]; linarith
  have hx_lt : x < b := by dsimp [x]; linarith
  have hpos : 0 < aeval x (tdPoly b m) := by
    rw [aeval_tdPoly]
    have hpow : x ^ m = x ^ (m - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hxb : x - b = -((b : ℝ) ^ (m - 1))⁻¹ := by dsimp [x]; ring
    have heq : x ^ m - (b : ℝ) * x ^ (m - 1) + 1 = 1 - (x / (b : ℝ)) ^ (m - 1) := by
      calc x ^ m - (b : ℝ) * x ^ (m - 1) + 1
          = x ^ (m - 1) * (x - b) + 1 := by rw [hpow]; ring
        _ = 1 - x ^ (m - 1) / (b : ℝ) ^ (m - 1) := by rw [hxb]; ring
        _ = 1 - (x / (b : ℝ)) ^ (m - 1) := by rw [div_pow]
    rw [heq]
    have hpow1 : (x / (b : ℝ)) ^ (m - 1) < 1 :=
      pow_lt_one₀ (div_nonneg (by linarith) (by linarith))
        ((div_lt_one (by linarith)).mpr hx_lt) (by omega)
    linarith
  exact tdRoot_lt_of_aeval_pos hb hm hx_gt hpos

/-- Quantitative upper bound `poRoot b m < (b : ℝ) - ((b : ℝ) - 1) / (b : ℝ) ^ m` for `3 ≤ b`
and `2 ≤ m`. -/
theorem poRoot_lt_sub_div_pow {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    poRoot b m < (b : ℝ) - ((b : ℝ) - 1) / (b : ℝ) ^ m := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  let x : ℝ := (b : ℝ) - ((b : ℝ) - 1) / (b : ℝ) ^ m
  have hbpow_pos : (0 : ℝ) < (b : ℝ) ^ m := pow_pos (by linarith) m
  have hpow_ge : (b : ℝ) ≤ (b : ℝ) ^ m := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ (b : ℝ)) (by omega : 1 ≤ m)
  have hfrac_lt : ((b : ℝ) - 1) / (b : ℝ) ^ m < 1 := (div_lt_one hbpow_pos).mpr (by linarith)
  have hx_gt : (b : ℝ) - 1 < x := by dsimp [x]; linarith
  have hx_lt : x < b := by
    dsimp [x]; linarith [div_pos (by linarith : (0 : ℝ) < (b : ℝ) - 1) hbpow_pos]
  have hmul : (x - 1) * aeval x (poPoly b m) = ((b : ℝ) - 1) * (1 - (x / (b : ℝ)) ^ m) := by
    rw [aeval_X_sub_one_mul_poPoly]
    have hxb : x - b = -(((b : ℝ) - 1) / (b : ℝ) ^ m) := by dsimp [x]; ring
    calc x ^ (m + 1) - (b : ℝ) * x ^ m + ((b : ℝ) - 1)
        = x ^ m * (x - b) + ((b : ℝ) - 1) := by ring
      _ = ((b : ℝ) - 1) * (1 - x ^ m / (b : ℝ) ^ m) := by rw [hxb]; ring
      _ = ((b : ℝ) - 1) * (1 - (x / (b : ℝ)) ^ m) := by rw [div_pow]
  have hpow1 : (x / (b : ℝ)) ^ m < 1 :=
    pow_lt_one₀ (div_nonneg (by linarith) (by linarith))
      ((div_lt_one (by linarith)).mpr hx_lt) (by omega)
  have hpos : 0 < aeval x (poPoly b m) :=
    pos_of_mul_pos_right (by rw [hmul]; exact mul_pos (by linarith) (by linarith)) (by linarith)
  by_contra hle
  obtain ⟨r, hrIoo, hr0⟩ := root_mem_Ioo_of_eval hx_gt (aeval_poPoly_sub_one_neg hb hm) hpos
  have hreq := eq_poRoot_of_one_le hb hm (by linarith [hrIoo.1]) hr0
  linarith [not_lt.mp hle, hrIoo.2]

/-- Strict positivity of the totally distinct logarithmic dimension ratio
`Real.log (tdRoot b m) / Real.log b`. -/
theorem div_log_tdRoot_pos {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    0 < Real.log (tdRoot b m) / Real.log b :=
  div_pos (Real.log_pos (one_lt_tdRoot hb hm))
    (Real.log_pos (by exact_mod_cast (by omega : 1 < b)))

/-- Strict logarithmic ratio comparison
`Real.log (tdRoot b m) / Real.log b < Real.log (poRoot b m) / Real.log b`. -/
theorem div_log_tdRoot_lt_div_log_poRoot {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    Real.log (tdRoot b m) / Real.log b < Real.log (poRoot b m) / Real.log b :=
  div_lt_div_of_pos_right
    (Real.log_lt_log (tdRoot_pos hb hm) (tdRoot_lt_poRoot hb hm))
    (Real.log_pos (by exact_mod_cast (by omega : 1 < b)))

/-- Strict upper bound `Real.log (poRoot b m) / Real.log b < 1`. -/
theorem div_log_poRoot_lt_one {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    Real.log (poRoot b m) / Real.log b < 1 :=
  (div_lt_one (Real.log_pos (by exact_mod_cast (by omega : 1 < b)))).mpr
    (Real.log_lt_log (poRoot_pos hb hm) (poRoot_lt hb hm))

/-- Weighted logarithmic ratio inequality for moving-hole blocks: adding `n` steps of `tdRoot`
decreases the weighted average `(n₁ log η + n₂ log λ) / (n₁ + n₂)`, while adding `n` steps of
`poRoot` increases it. -/
theorem weighted_log_ineq {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) {n₁ n₂ n : ℕ}
    (h12 : 0 < n₁ + n₂) :
    ((n₁ + n : ℝ) * Real.log (tdRoot b m) + n₂ * Real.log (poRoot b m)) / (n₁ + n₂ + n) ≤
      (n₁ * Real.log (tdRoot b m) + n₂ * Real.log (poRoot b m)) / (n₁ + n₂) ∧
    (n₁ * Real.log (tdRoot b m) + n₂ * Real.log (poRoot b m)) / (n₁ + n₂) ≤
      (n₁ * Real.log (tdRoot b m) + (n₂ + n) * Real.log (poRoot b m)) / (n₁ + n₂ + n) := by
  have h12_pos : (0 : ℝ) < (n₁ : ℝ) + n₂ := by exact_mod_cast h12
  have h12n_pos : (0 : ℝ) < (n₁ : ℝ) + n₂ + n := by
    exact_mod_cast (by omega : 0 < n₁ + n₂ + n)
  have hlog_lt : Real.log (tdRoot b m) ≤ Real.log (poRoot b m) :=
    (Real.log_lt_log (tdRoot_pos hb hm) (tdRoot_lt_poRoot hb hm)).le
  constructor
  · rw [div_le_div_iff₀ h12n_pos h12_pos]
    linarith [mul_le_mul_of_nonneg_left hlog_lt (by positivity : 0 ≤ (n : ℝ) * n₂)]
  · rw [div_le_div_iff₀ h12_pos h12n_pos]
    linarith [mul_le_mul_of_nonneg_left hlog_lt (by positivity : 0 ≤ (n : ℝ) * n₁)]

/-- Sharpness witness for `3 ≤ b`: for `b = 2, m = 2`, `tdPoly 2 2 = (X - 1) ^ 2` has
`tdRoot 2 2 = 1`, which is not a Pisot number. -/
theorem not_isPisot_tdRoot_two_two : ¬ TauCeti.IsPisot (tdRoot 2 2) := by
  have hfac : tdPoly 2 2 = (X - 1) ^ 2 := by rw [tdPoly_def]; norm_num; ring
  have hset : {x : ℝ | aeval x (tdPoly 2 2) = 0} = {1} := by
    ext x
    rw [hfac, Set.mem_ofPred_eq, Set.mem_singleton_iff, map_pow, map_sub, aeval_X, map_one,
      sq_eq_zero_iff, sub_eq_zero]
  rw [tdRoot_def, hset, csSup_singleton]
  exact fun h ↦ lt_irrefl 1 h.one_lt

end PolynomialsAndRoots

end MovingHole
