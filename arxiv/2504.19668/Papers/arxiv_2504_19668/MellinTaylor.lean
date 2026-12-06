module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaranjan Pradhan and Madan Mohan Soren,
   "Weighted approximation By Max-product Kantrovich type Exponential Sampling Series",
   arXiv:2504.19668 (2025-04-28), https://arxiv.org/abs/2504.19668.
   Original paper copyright (c) 2025 Satyaranjan Pradhan and Madan Mohan Soren, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Analysis.MellinTransform.Differential
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Mellin--Taylor Formula and Kantorovich Log-Interval Moment Identities

This module develops the Mellin--Taylor calculus on `(0, ∞)` built on `MeasureTheory.eulerHomogOp`
(`θ = t (d / dt)`), together with the Kantorovich log-interval binomial, power, and quadratic
weight moment integral identities for max-product Kantorovich exponential sampling series:
iterated pullback derivatives `(eulerHomogOp^[r] h) (Real.exp u)`, the degree-`n` Mellin--Taylor
polynomial and Lagrange remainder formula, exact degree-`2` verification on
`w ↦ 1 + Real.log w ^ 2`, and Kantorovich log-interval binomial and quadratic weight bounds.

## Main declarations

- `contDiffOn_eulerHomogOp`, `contDiffOn_eulerHomogOp_iterate`,
  `hasDerivAt_comp_exp_eulerHomogOp`, `deriv_comp_exp_eq_eulerHomogOp`,
  `contDiff_comp_exp_of_contDiffOn`, `iteratedDeriv_comp_exp_eq_eulerHomogOp_iterate`,
  `iteratedDeriv_comp_exp_log_eq_eulerHomogOp_iterate`.
- `mellinTaylorPoly`, `mellinTaylorPoly_def`, `mellinTaylorPoly_apply`, `mellinTaylorPoly_zero`,
  `mellinTaylorPoly_self`, `mellinTaylorPoly_succ`, `mellinTaylorRemainder`,
  `mellinTaylorRemainder_def`, `mellinTaylorRemainder_apply`, `mellinTaylorRemainder_self`,
  `add_mellinTaylorRemainder_eq`, `exists_mellinTaylorRemainder_eq_lagrange`,
  `abs_mellinTaylorRemainder_le_of_osc_bound`, `abs_mellinTaylorRemainder_exp_le_of_osc_bound`.
- `eulerHomogOp_one_add_log_sq`, `eulerHomogOp_iterate_one_one_add_log_sq`,
  `eulerHomogOp_iterate_two_one_add_log_sq`, `mellinTaylorRemainder_one_add_log_sq_eq_zero`,
  `mellinTaylorPoly_one_add_log_sq`.
- `kantorovich_binomial_integral`, `abs_add_pow_le_two_pow_mul`, `kantorovich_abs_pow_integral_le`,
  `kantorovich_one_add_sq_integral`, `kantorovich_one_add_sq_bound`,
  `kantorovich_abs_sq_sub_log_sq_bound`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.19668v1`, Section 3):
- Mellin--Taylor expansion and Lagrange remainder (`main.tex` lines 477--483):
  `mellinTaylorPoly`, `mellinTaylorRemainder`, `exists_mellinTaylorRemainder_eq_lagrange`,
  `abs_mellinTaylorRemainder_le_of_osc_bound`.
- Kantorovich binomial and remainder power integrals (`main.tex` lines 500--519):
  `kantorovich_binomial_integral`, `abs_add_pow_le_two_pow_mul`,
  `kantorovich_abs_pow_integral_le`.
- Kantorovich quadratic weight identities and bounds (`main.tex` lines 282--302, 354--378):
  `kantorovich_one_add_sq_integral`, `kantorovich_one_add_sq_bound`,
  `kantorovich_abs_sq_sub_log_sq_bound`.
-/

public section

open Set MeasureTheory
open scoped Topology

namespace Papers.arxiv_2504_19668

/-! ### Iterated Mellin derivatives and logarithmic pullback bridge -/

/-- `eulerHomogOp` maps `ContDiffOn ℝ (n + 1) h (Set.Ioi 0)` into `ContDiffOn ℝ n _ (Set.Ioi 0)`. -/
theorem contDiffOn_eulerHomogOp {n : ℕ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ (n + 1 : ℕ) h (Set.Ioi 0)) :
    ContDiffOn ℝ n (MeasureTheory.eulerHomogOp h) (Set.Ioi 0) := by
  rw [MeasureTheory.eulerHomogOp_def]
  exact contDiffOn_id.smul (hh.deriv_of_isOpen isOpen_Ioi (by norm_cast))

/-- `eulerHomogOp^[r]` (`r ≤ n`) maps `ContDiffOn ℝ n h (Set.Ioi 0)` into `C^(n - r)` on `Ioi 0`. -/
theorem contDiffOn_eulerHomogOp_iterate {n : ℕ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ n h (Set.Ioi 0)) (r : ℕ) (hr : r ≤ n) :
    ContDiffOn ℝ (n - r : ℕ) (MeasureTheory.eulerHomogOp^[r] h) (Set.Ioi 0) := by
  induction r with
  | zero => simpa using hh
  | succ r ih =>
    rw [MeasureTheory.eulerHomogOp_iterate_succ]
    have hsub : n - r = (n - (r + 1)) + 1 := by omega
    exact contDiffOn_eulerHomogOp (by simpa only [hsub] using ih (Nat.le_of_succ_le hr))

/-- If `h` is differentiable on `(0, ∞)`, `u ↦ h (Real.exp u)` has derivative
`eulerHomogOp h (Real.exp x)` at `x`. -/
theorem hasDerivAt_comp_exp_eulerHomogOp {h : ℝ → ℝ}
    (hh : DifferentiableOn ℝ h (Set.Ioi 0)) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ h (Real.exp u)) (MeasureTheory.eulerHomogOp h (Real.exp x)) x := by
  rw [MeasureTheory.eulerHomogOp_apply]
  exact ((hh _ (Real.exp_pos x)).differentiableAt
    (isOpen_Ioi.mem_nhds (Real.exp_pos x))).hasDerivAt.scomp x (Real.hasDerivAt_exp x)

/-- Ordinary derivative of `u ↦ h (Real.exp u)` equals `eulerHomogOp h (Real.exp x)`. -/
theorem deriv_comp_exp_eq_eulerHomogOp {h : ℝ → ℝ}
    (hh : DifferentiableOn ℝ h (Set.Ioi 0)) (x : ℝ) :
    deriv (fun u : ℝ ↦ h (Real.exp u)) x = MeasureTheory.eulerHomogOp h (Real.exp x) :=
  (hasDerivAt_comp_exp_eulerHomogOp hh x).deriv

/-- If `h : ℝ → ℝ` is `C^n` on `(0, ∞)`, then `x ↦ h (Real.exp x)` is globally `C^n` on `ℝ`. -/
theorem contDiff_comp_exp_of_contDiffOn {n : ℕ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ n h (Set.Ioi 0)) : ContDiff ℝ n (fun x : ℝ ↦ h (Real.exp x)) :=
  hh.comp_contDiff (Real.contDiff_exp.of_le le_top) (fun x ↦ Real.exp_pos x)

/-- For `ContDiffOn ℝ n h (Set.Ioi 0)` and `r ≤ n`, the `r`-th derivative of `u ↦ h (Real.exp u)`
at `x` equals `(eulerHomogOp^[r] h) (Real.exp x)`. -/
theorem iteratedDeriv_comp_exp_eq_eulerHomogOp_iterate {n : ℕ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ n h (Set.Ioi 0)) (r : ℕ) (hr : r ≤ n) (x : ℝ) :
    iteratedDeriv r (fun u : ℝ ↦ h (Real.exp u)) x =
      (MeasureTheory.eulerHomogOp^[r] h) (Real.exp x) := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    have hfun : iteratedDeriv r (fun u : ℝ ↦ h (Real.exp u)) =
        fun u ↦ (MeasureTheory.eulerHomogOp^[r] h) (Real.exp u) :=
      funext fun u ↦ ih (Nat.le_of_succ_le hr) u
    have hdr : DifferentiableOn ℝ (MeasureTheory.eulerHomogOp^[r] h) (Set.Ioi 0) :=
      (contDiffOn_eulerHomogOp_iterate hh r (Nat.le_of_succ_le hr)).differentiableOn
        (by norm_cast; omega)
    rw [iteratedDeriv_succ, hfun, deriv_comp_exp_eq_eulerHomogOp hdr,
      ← MeasureTheory.eulerHomogOp_iterate_succ]

/-- Evaluating the `r`-th derivative of `u ↦ h (Real.exp u)` at `Real.log z` (`z > 0`, `r ≤ n`)
recovers `(eulerHomogOp^[r] h) z`. -/
theorem iteratedDeriv_comp_exp_log_eq_eulerHomogOp_iterate {n : ℕ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ n h (Set.Ioi 0)) (r : ℕ) (hr : r ≤ n) {z : ℝ} (hz : 0 < z) :
    iteratedDeriv r (fun u : ℝ ↦ h (Real.exp u)) (Real.log z) =
      (MeasureTheory.eulerHomogOp^[r] h) z := by
  rw [iteratedDeriv_comp_exp_eq_eulerHomogOp_iterate hh r hr, Real.exp_log hz]

/-! ### Mellin--Taylor polynomial and Lagrange remainder formula -/

/-- Degree-`n` Mellin--Taylor polynomial of `h : ℝ → ℝ` centered at `z` and evaluated at `s`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mellinTaylorPoly (h : ℝ → ℝ) (n : ℕ) (z s : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (n + 1),
    (MeasureTheory.eulerHomogOp^[r] h z / (Nat.factorial r : ℝ)) * (Real.log s - Real.log z) ^ r

/-- Function-level unfolding equation for `mellinTaylorPoly`. -/
theorem mellinTaylorPoly_def (h : ℝ → ℝ) (n : ℕ) (z : ℝ) :
    mellinTaylorPoly h n z = fun s ↦ ∑ r ∈ Finset.range (n + 1),
      (MeasureTheory.eulerHomogOp^[r] h z / (Nat.factorial r : ℝ)) *
        (Real.log s - Real.log z) ^ r := by rfl

@[grind =]
theorem mellinTaylorPoly_apply (h : ℝ → ℝ) (n : ℕ) (z s : ℝ) :
    mellinTaylorPoly h n z s = ∑ r ∈ Finset.range (n + 1),
      (MeasureTheory.eulerHomogOp^[r] h z / (Nat.factorial r : ℝ)) *
        (Real.log s - Real.log z) ^ r := by rfl

@[simp]
theorem mellinTaylorPoly_zero (h : ℝ → ℝ) (z s : ℝ) :
    mellinTaylorPoly h 0 z s = h z := by simp [mellinTaylorPoly_apply]

/-- Recursive step for the degree-`(n + 1)` Mellin--Taylor polynomial. -/
theorem mellinTaylorPoly_succ (h : ℝ → ℝ) (n : ℕ) (z s : ℝ) :
    mellinTaylorPoly h (n + 1) z s = mellinTaylorPoly h n z s +
      (MeasureTheory.eulerHomogOp^[n + 1] h z / (Nat.factorial (n + 1) : ℝ)) *
        (Real.log s - Real.log z) ^ (n + 1) := by
  simp only [mellinTaylorPoly_apply, Finset.sum_range_succ]

@[simp]
theorem mellinTaylorPoly_self (h : ℝ → ℝ) (n : ℕ) (z : ℝ) :
    mellinTaylorPoly h n z z = h z := by
  induction n with
  | zero => exact mellinTaylorPoly_zero h z z
  | succ n ih => simp [mellinTaylorPoly_succ, ih]

/-- Remainder `h s - mellinTaylorPoly h n z s` in the degree-`n` Mellin--Taylor formula. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mellinTaylorRemainder (h : ℝ → ℝ) (n : ℕ) (z s : ℝ) : ℝ :=
  h s - mellinTaylorPoly h n z s

/-- Function-level unfolding equation for `mellinTaylorRemainder`. -/
theorem mellinTaylorRemainder_def (h : ℝ → ℝ) (n : ℕ) (z : ℝ) :
    mellinTaylorRemainder h n z = fun s ↦ h s - mellinTaylorPoly h n z s := by rfl

@[simp, grind =]
theorem mellinTaylorRemainder_apply (h : ℝ → ℝ) (n : ℕ) (z s : ℝ) :
    mellinTaylorRemainder h n z s = h s - mellinTaylorPoly h n z s := by rfl

/-- The Mellin--Taylor remainder vanishes at the basepoint `s = z`. -/
theorem mellinTaylorRemainder_self (h : ℝ → ℝ) (n : ℕ) (z : ℝ) :
    mellinTaylorRemainder h n z z = 0 := by simp

/-- Decomposition `mellinTaylorPoly h n z s + mellinTaylorRemainder h n z s = h s`. -/
theorem add_mellinTaylorRemainder_eq (h : ℝ → ℝ) (n : ℕ) (z s : ℝ) :
    mellinTaylorPoly h n z s + mellinTaylorRemainder h n z s = h s := by
  rw [mellinTaylorRemainder_apply, add_sub_cancel]

private lemma exp_mem_uIcc_of_log_mem_uIcc {s z u : ℝ} (hs : 0 < s) (hz : 0 < z)
    (hu : u ∈ Set.uIcc (Real.log s) (Real.log z)) : Real.exp u ∈ Set.uIcc s z := by
  rw [Set.mem_uIcc] at hu ⊢
  rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by simpa [Real.exp_log hs] using Real.exp_le_exp.mpr h1,
      by simpa [Real.exp_log hz] using Real.exp_le_exp.mpr h2⟩
  · exact Or.inr ⟨by simpa [Real.exp_log hz] using Real.exp_le_exp.mpr h1,
      by simpa [Real.exp_log hs] using Real.exp_le_exp.mpr h2⟩

private lemma abs_sub_right_le_of_mem_uIcc {a b u : ℝ} (hu : u ∈ Set.uIcc a b) :
    |u - b| ≤ |a - b| := by
  rw [Set.mem_uIcc] at hu
  rcases hu with ⟨hau, hub⟩ | ⟨hbu, hua⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr hub), abs_of_nonpos (sub_nonpos.mpr (hau.trans hub))]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hbu), abs_of_nonneg (sub_nonneg.mpr (hbu.trans hua))]
    linarith

/-- **Mellin--Taylor Lagrange Remainder Formula**: for `1 ≤ n`, `ContDiffOn ℝ n h (Set.Ioi 0)`,
and `s, z > 0`, there exists `ϑ > 0` between `s` and `z` such that
`mellinTaylorRemainder h n z s = ((θ^n h(ϑ) - θ^n h(z)) / n!) * (log s - log z)^n`. -/
theorem exists_mellinTaylorRemainder_eq_lagrange {n : ℕ} (hn : 1 ≤ n) {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ n h (Set.Ioi 0)) {s z : ℝ} (hs : 0 < s) (hz : 0 < z) :
    ∃ ϑ > 0, Real.log ϑ ∈ Set.uIcc (Real.log s) (Real.log z) ∧
      ϑ ∈ Set.uIcc s z ∧ |Real.log ϑ - Real.log z| ≤ |Real.log s - Real.log z| ∧
      mellinTaylorRemainder h n z s =
        ((MeasureTheory.eulerHomogOp^[n] h ϑ - MeasureTheory.eulerHomogOp^[n] h z) /
          (Nat.factorial n : ℝ)) * (Real.log s - Real.log z) ^ n := by
  rcases eq_or_ne (Real.log z) (Real.log s) with hlog | hlog
  · have hsz : s = z := by rw [← Real.exp_log hs, ← Real.exp_log hz, hlog]
    subst hsz; exact ⟨s, hs, Set.right_mem_uIcc, Set.right_mem_uIcc, le_rfl, by simp⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    let g : ℝ → ℝ := fun u ↦ h (Real.exp u)
    have hg : ContDiff ℝ (m + 1 : ℕ) g := contDiff_comp_exp_of_contDiffOn hh
    obtain ⟨u', hu'_ioo, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hlog hg.contDiffOn
    have hu'_icc : u' ∈ Set.uIcc (Real.log s) (Real.log z) :=
      Set.uIcc_comm (Real.log z) (Real.log s) ▸ Set.uIoo_subset_uIcc_self hu'_ioo
    have huniq : UniqueDiffOn ℝ (Set.uIcc (Real.log z) (Real.log s)) := uniqueDiffOn_uIcc hlog
    have htaylor_eq :
        taylorWithinEval g m (Set.uIcc (Real.log z) (Real.log s)) (Real.log z) (Real.log s) =
          mellinTaylorPoly h m z s := by
      rw [taylor_within_apply, mellinTaylorPoly_apply]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrm1 : r ≤ m + 1 := Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
      rw [iteratedDerivWithin_eq_iteratedDeriv huniq (hg.contDiffAt.of_le (by norm_cast))
        Set.left_mem_uIcc, iteratedDeriv_comp_exp_log_eq_eulerHomogOp_iterate hh r hrm1 hz,
        smul_eq_mul]; ring
    refine ⟨Real.exp u', Real.exp_pos u', ?_, exp_mem_uIcc_of_log_mem_uIcc hs hz hu'_icc, ?_, ?_⟩
    · simpa only [Real.log_exp] using hu'_icc
    · simpa only [Real.log_exp] using abs_sub_right_le_of_mem_uIcc hu'_icc
    · have hgx : g (Real.log s) = h s := by simp [g, Real.exp_log hs]
      rw [hgx, htaylor_eq, iteratedDeriv_comp_exp_eq_eulerHomogOp_iterate hh (m + 1) le_rfl u']
        at hrem
      rw [mellinTaylorRemainder_apply, mellinTaylorPoly_succ, sub_add_eq_sub_sub, hrem]; ring

/-- **Quantitative Mellin--Taylor Remainder Estimate**: under a polynomial oscillation bound on
`θ^n h`, `|mellinTaylorRemainder h n z s|` is bounded by
`(C / n!) * (|log s - log z|^n + |log s - log z|^(n + 5) / ρ^5)`. -/
theorem abs_mellinTaylorRemainder_le_of_osc_bound {n : ℕ} (hn : 1 ≤ n) {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ n h (Set.Ioi 0)) {s z ρ C : ℝ}
    (hs : 0 < s) (hz : 0 < z) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hosc : ∀ ϑ > 0, |Real.log ϑ - Real.log z| ≤ |Real.log s - Real.log z| →
      |MeasureTheory.eulerHomogOp^[n] h ϑ - MeasureTheory.eulerHomogOp^[n] h z| ≤
        C * (1 + |Real.log ϑ - Real.log z| ^ 5 / ρ ^ 5)) :
    |mellinTaylorRemainder h n z s| ≤ (C / (Nat.factorial n : ℝ)) *
        (|Real.log s - Real.log z| ^ n + |Real.log s - Real.log z| ^ (n + 5) / ρ ^ 5) := by
  obtain ⟨ϑ, hϑ_pos, -, -, hϑ_le, hrem⟩ := exists_mellinTaylorRemainder_eq_lagrange hn hh hs hz
  have hfac_pos : (0 : ℝ) < Nat.factorial n := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [hrem, abs_mul, abs_div, abs_of_pos hfac_pos, abs_pow]
  have hbound : |MeasureTheory.eulerHomogOp^[n] h ϑ - MeasureTheory.eulerHomogOp^[n] h z| ≤
      C * (1 + |Real.log s - Real.log z| ^ 5 / ρ ^ 5) :=
    (hosc ϑ hϑ_pos hϑ_le).trans (by gcongr)
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hbound hfac_pos.le)
    (by positivity)).trans_eq ?_
  rw [pow_add]; ring

/-- Specialization of `abs_mellinTaylorRemainder_le_of_osc_bound` at `s = Real.exp v` (`v : ℝ`). -/
theorem abs_mellinTaylorRemainder_exp_le_of_osc_bound {n : ℕ} (hn : 1 ≤ n) {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ n h (Set.Ioi 0)) {z ρ C : ℝ} (v : ℝ)
    (hz : 0 < z) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hosc : ∀ ϑ > 0, |Real.log ϑ - Real.log z| ≤ |v - Real.log z| →
      |MeasureTheory.eulerHomogOp^[n] h ϑ - MeasureTheory.eulerHomogOp^[n] h z| ≤
        C * (1 + |Real.log ϑ - Real.log z| ^ 5 / ρ ^ 5)) :
    |mellinTaylorRemainder h n z (Real.exp v)| ≤ (C / (Nat.factorial n : ℝ)) *
        (|v - Real.log z| ^ n + |v - Real.log z| ^ (n + 5) / ρ ^ 5) := by
  simpa only [Real.log_exp] using abs_mellinTaylorRemainder_le_of_osc_bound hn hh
    (Real.exp_pos v) hz hρ hC (by simpa only [Real.log_exp] using hosc)

/-! ### Concrete verification on `w ↦ 1 + Real.log w ^ 2` -/

/-- First Mellin derivative of `w ↦ 1 + Real.log w ^ 2` at `z > 0` equals `2 * Real.log z`. -/
theorem eulerHomogOp_one_add_log_sq {z : ℝ} (hz : 0 < z) :
    MeasureTheory.eulerHomogOp (fun w : ℝ ↦ 1 + Real.log w ^ 2) z = 2 * Real.log z := by
  have hd : HasDerivAt (fun w : ℝ ↦ 1 + Real.log w ^ 2) (2 * Real.log z * z⁻¹) z := by
    convert (hasDerivAt_const z (1 : ℝ)).add ((Real.hasDerivAt_log hz.ne').pow 2) using 1; ring
  rw [MeasureTheory.eulerHomogOp_apply, hd.deriv, smul_eq_mul]; field_simp [hz.ne']

/-- First iterate `eulerHomogOp^[1]` on `w ↦ 1 + Real.log w ^ 2` at `z > 0`. -/
theorem eulerHomogOp_iterate_one_one_add_log_sq {z : ℝ} (hz : 0 < z) :
    (MeasureTheory.eulerHomogOp^[1] fun w : ℝ ↦ 1 + Real.log w ^ 2) z = 2 * Real.log z :=
  eulerHomogOp_one_add_log_sq hz

/-- Second Mellin derivative `eulerHomogOp^[2]` of `w ↦ 1 + Real.log w ^ 2` at `z > 0` is `2`. -/
theorem eulerHomogOp_iterate_two_one_add_log_sq {z : ℝ} (hz : 0 < z) :
    (MeasureTheory.eulerHomogOp^[2] fun w : ℝ ↦ 1 + Real.log w ^ 2) z = 2 := by
  have heq : Set.EqOn (MeasureTheory.eulerHomogOp fun w : ℝ ↦ 1 + Real.log w ^ 2)
      (fun w : ℝ ↦ 2 * Real.log w) (Set.Ioi 0) := fun w hw ↦ eulerHomogOp_one_add_log_sq hw
  have hd : HasDerivAt (fun w : ℝ ↦ 2 * Real.log w) (2 * z⁻¹) z :=
    (Real.hasDerivAt_log hz.ne').const_mul 2
  rw [MeasureTheory.eulerHomogOp_iterate_succ, MeasureTheory.eulerHomogOp_iterate_one,
    MeasureTheory.eulerHomogOp_congr_open isOpen_Ioi heq hz,
    MeasureTheory.eulerHomogOp_apply, hd.deriv, smul_eq_mul]; field_simp [hz.ne']

/-- For `s, z > 0`, the degree-`2` Mellin--Taylor remainder of `w ↦ 1 + Real.log w ^ 2` is `0`. -/
theorem mellinTaylorRemainder_one_add_log_sq_eq_zero {z s : ℝ} (hz : 0 < z) (hs : 0 < s) :
    mellinTaylorRemainder (fun w : ℝ ↦ 1 + Real.log w ^ 2) 2 z s = 0 := by
  have hlog : ContDiffOn ℝ 2 Real.log (Set.Ioi 0) :=
    (Real.contDiffOn_log.of_le le_top).mono fun w (hw : 0 < w) ↦ hw.ne'
  obtain ⟨ϑ, hϑ_pos, -, -, -, hrem⟩ := exists_mellinTaylorRemainder_eq_lagrange
    (by decide : 1 ≤ 2) (contDiffOn_const.add (hlog.pow 2)) hs hz
  rw [hrem, eulerHomogOp_iterate_two_one_add_log_sq hϑ_pos,
    eulerHomogOp_iterate_two_one_add_log_sq hz, sub_self, zero_div, zero_mul]

/-- Exact degree-`2` Mellin--Taylor polynomial identity for `w ↦ 1 + Real.log w ^ 2` on `(0, ∞)`. -/
theorem mellinTaylorPoly_one_add_log_sq {z s : ℝ} (hz : 0 < z) (hs : 0 < s) :
    mellinTaylorPoly (fun w : ℝ ↦ 1 + Real.log w ^ 2) 2 z s = 1 + Real.log s ^ 2 := by
  have h := add_mellinTaylorRemainder_eq (fun w : ℝ ↦ 1 + Real.log w ^ 2) 2 z s
  rwa [mellinTaylorRemainder_one_add_log_sq_eq_zero hz hs, add_zero] at h

private lemma sq_sub_log_sq_eq {z : ℝ} (hz : 0 < z) (v : ℝ) :
    v ^ 2 - Real.log z ^ 2 = 2 * Real.log z * (v - Real.log z) + (v - Real.log z) ^ 2 := by
  have hval := mellinTaylorPoly_one_add_log_sq hz (Real.exp_pos v)
  simp only [mellinTaylorPoly_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, MeasureTheory.eulerHomogOp_iterate_zero, eulerHomogOp_iterate_one_one_add_log_sq hz,
    eulerHomogOp_iterate_two_one_add_log_sq hz, Real.log_exp] at hval
  norm_num [Nat.factorial] at hval; linarith

/-! ### Kantorovich log-interval binomial and moment integral identities -/

private lemma integral_sub_left_pow {m : ℝ} (hm : 0 < m) (j : ℤ) (r : ℕ) :
    (∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, (v - (j : ℝ) / m) ^ r) =
      1 / (((r : ℝ) + 1) * m ^ (r + 1)) := by
  have hshift := intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ r)
    (a := (j : ℝ) / m) (b := ((j : ℝ) + 1) / m) ((j : ℝ) / m)
  rw [hshift, sub_self, show ((j : ℝ) + 1) / m - (j : ℝ) / m = 1 / m by ring,
    integral_pow, zero_pow (Nat.succ_ne_zero r), sub_zero, one_div_pow]
  field_simp [hm.ne']

/-- **Kantorovich Binomial Log-Interval Moment Formula**: for `0 < m`, `z : ℝ`, `j : ℤ`, `k : ℕ`,
`m * ∫_{j / m}^{(j + 1) / m} (v - log z)^k dv =
  (1 / m^k) * ∑_{l = 0}^k C(k, l) * (j - m * log z)^l / (k - l + 1)`. -/
theorem kantorovich_binomial_integral {m : ℝ} (hm : 0 < m) (z : ℝ) (j : ℤ) (k : ℕ) :
    m * (∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, (v - Real.log z) ^ k) =
      (1 / m ^ k) * ∑ l ∈ Finset.range (k + 1),
        (Nat.choose k l : ℝ) * ((j : ℝ) - m * Real.log z) ^ l / ((k - l : ℕ) + 1 : ℝ) := by
  let a : ℝ := (j : ℝ) / m
  let b : ℝ := ((j : ℝ) + 1) / m
  let c : ℝ := Real.log z
  have hexp : ∀ v : ℝ, (v - Real.log z) ^ k = ∑ l ∈ Finset.range (k + 1),
      ((a - c) ^ l * (Nat.choose k l : ℝ)) * (v - a) ^ (k - l) := fun v ↦ by
    rw [show v - Real.log z = (a - c) + (v - a) by dsimp only [c]; ring, add_pow]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hint : ∀ l ∈ Finset.range (k + 1),
      IntervalIntegrable (fun v : ℝ ↦ ((a - c) ^ l * (Nat.choose k l : ℝ)) * (v - a) ^ (k - l))
        volume a b := fun l _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _
  simp_rw [hexp]
  rw [show (j : ℝ) / m = a from rfl, show ((j : ℝ) + 1) / m = b from rfl,
    intervalIntegral.integral_finsetSum hint, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hac : a - c = ((j : ℝ) - m * c) / m := by dsimp only [a]; field_simp [hm.ne']
  have hmpow : m * m ^ k = m ^ l * m ^ (k - l + 1) := by
    rw [← pow_add, show l + (k - l + 1) = k + 1 by omega, pow_succ']
  rw [intervalIntegral.integral_const_mul]
  dsimp only [a, b, c] at hac ⊢
  rw [integral_sub_left_pow hm j (k - l), hac, div_pow]
  have hden : ((k - l : ℕ) + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hm.ne', hden]
  rw [show m * ((j : ℝ) - m * Real.log z) ^ l * (Nat.choose k l : ℝ) * m ^ k =
    ((j : ℝ) - m * Real.log z) ^ l * (Nat.choose k l : ℝ) * (m * m ^ k) by ring, hmpow]; ring

private lemma nonneg_add_pow_le_two_pow_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (r : ℕ) (hr : 1 ≤ r) : (x + y) ^ r ≤ 2 ^ (r - 1) * (x ^ r + y ^ r) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction k with
  | zero => simp
  | succ k ih =>
    have hcheb : 0 ≤ (x - y) * (x ^ (k + 1) - y ^ (k + 1)) := by
      rcases le_total x y with hxy | hyx
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy)
          (sub_nonpos.mpr (pow_le_pow_left₀ hx hxy (k + 1)))
      · exact mul_nonneg (sub_nonneg.mpr hyx)
          (sub_nonneg.mpr (pow_le_pow_left₀ hy hyx (k + 1)))
    have hstep : (x + y) * (x ^ (k + 1) + y ^ (k + 1)) ≤ 2 * (x ^ (k + 2) + y ^ (k + 2)) := by
      have hid : 2 * (x ^ (k + 2) + y ^ (k + 2)) - (x + y) * (x ^ (k + 1) + y ^ (k + 1)) =
          (x - y) * (x ^ (k + 1) - y ^ (k + 1)) := by ring
      linarith
    calc
      (x + y) ^ (k + 1 + 1) = (x + y) ^ (k + 1) * (x + y) := pow_succ (x + y) (k + 1)
      _ ≤ (2 ^ k * (x ^ (k + 1) + y ^ (k + 1))) * (x + y) :=
          mul_le_mul_of_nonneg_right (ih (Nat.succ_pos k)) (add_nonneg hx hy)
      _ = 2 ^ k * ((x + y) * (x ^ (k + 1) + y ^ (k + 1))) := by ring
      _ ≤ 2 ^ k * (2 * (x ^ (k + 2) + y ^ (k + 2))) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 2 ^ (k + 1) * (x ^ (k + 1 + 1) + y ^ (k + 1 + 1)) := by rw [pow_succ' 2 k]; ring

/-- Elementary convexity inequality `|a + b|^r ≤ 2^(r - 1) * (|a|^r + |b|^r)` for `1 ≤ r`. -/
theorem abs_add_pow_le_two_pow_mul {a b : ℝ} (r : ℕ) (hr : 1 ≤ r) :
    |a + b| ^ r ≤ 2 ^ (r - 1) * (|a| ^ r + |b| ^ r) :=
  (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le a b) r).trans
    (nonneg_add_pow_le_two_pow_mul (abs_nonneg a) (abs_nonneg b) r hr)

/-- **Kantorovich Remainder Power Integral Bound**: for `0 < m`, `z : ℝ`, `j : ℤ`, and `1 ≤ r`,
`m * ∫_{j / m}^{(j + 1) / m} |v - log z|^r dv ≤
  (2^(r - 1) / m^r) * (1 / (r + 1) + |j - m * log z|^r)`. -/
theorem kantorovich_abs_pow_integral_le {m : ℝ} (hm : 0 < m) (z : ℝ) (j : ℤ)
    {r : ℕ} (hr : 1 ≤ r) :
    m * (∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |v - Real.log z| ^ r) ≤
      (2 ^ (r - 1) / m ^ r) * (1 / ((r : ℝ) + 1) + |(j : ℝ) - m * Real.log z| ^ r) := by
  let a : ℝ := (j : ℝ) / m
  let b : ℝ := ((j : ℝ) + 1) / m
  let c : ℝ := Real.log z
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hm.le
  have hint_lhs : IntervalIntegrable (fun v : ℝ ↦ |v - c| ^ r) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_1 : IntervalIntegrable (fun v : ℝ ↦ (v - a) ^ r) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_2 : IntervalIntegrable (fun _ : ℝ ↦ |a - c| ^ r) volume a b := intervalIntegrable_const
  have hmono : (∫ v in a..b, |v - c| ^ r) ≤
      ∫ v in a..b, (2 : ℝ) ^ (r - 1) * ((v - a) ^ r + |a - c| ^ r) := by
    refine intervalIntegral.integral_mono_on hab hint_lhs ((hint_1.add hint_2).const_mul _)
      fun v hv ↦ ?_
    have habs := abs_add_pow_le_two_pow_mul (a := v - a) (b := a - c) r hr
    rwa [show v - a + (a - c) = v - c by ring, abs_of_nonneg (sub_nonneg.mpr hv.1)] at habs
  have hac : |a - c| = |(j : ℝ) - m * c| / m := by
    rw [show a - c = ((j : ℝ) - m * c) / m by dsimp only [a]; field_simp [hm.ne'],
      abs_div, abs_of_pos hm]
  refine (mul_le_mul_of_nonneg_left hmono hm.le).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_1 hint_2,
    intervalIntegral.integral_const, smul_eq_mul, show b - a = 1 / m by dsimp only [a, b]; ring,
    hac, div_pow]
  dsimp only [a, b]; rw [integral_sub_left_pow hm j r]
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm.ne', hr1]; rw [pow_succ' m r]; ring

/-- Exact Kantorovich quadratic weight integral identity: for `0 < m` and `j : ℤ`,
`m * ∫_{j / m}^{(j + 1) / m} (1 + v^2) dv = 1 + 1 / (3 * m^2) + j^2 / m^2 + j / m^2`. -/
theorem kantorovich_one_add_sq_integral {m : ℝ} (hm : 0 < m) (j : ℤ) :
    m * (∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, (1 + v ^ 2)) =
      1 + 1 / (3 * m ^ 2) + (j : ℝ) ^ 2 / m ^ 2 + (j : ℝ) / m ^ 2 := by
  have hint_sq : IntervalIntegrable (fun v : ℝ ↦ v ^ 2) volume
      ((j : ℝ) / m) (((j : ℝ) + 1) / m) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const hint_sq,
    intervalIntegral.integral_const, integral_pow, smul_eq_mul, div_pow, div_pow]
  field_simp [hm.ne']; ring

/-- Kantorovich quadratic weight upper bound centered at `Real.log z` (`0 < z`). -/
theorem kantorovich_one_add_sq_bound {m z : ℝ} (hm : 0 < m) (hz : 0 < z) (j : ℤ) :
    m * (∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, (1 + v ^ 2)) ≤
      (1 + Real.log z ^ 2) *
        (1 + 1 / m + 1 / (3 * m ^ 2) +
          (1 / m + 1 / m ^ 2) * |(j : ℝ) - m * Real.log z| +
          (1 / m ^ 2) * |(j : ℝ) - m * Real.log z| ^ 2) := by
  rw [kantorovich_one_add_sq_integral hm j]
  let L : ℝ := Real.log z
  let X : ℝ := (j : ℝ) - m * L
  let Y : ℝ := |X|
  have hmt := sq_sub_log_sq_eq hz ((j : ℝ) / m)
  have hm2 : 0 < 3 * m ^ 2 := by positivity
  rw [← sub_nonneg]
  have hdiff : (1 + L ^ 2) * (1 + 1 / m + 1 / (3 * m ^ 2) + (1 / m + 1 / m ^ 2) * Y +
        (1 / m ^ 2) * Y ^ 2) - (1 + 1 / (3 * m ^ 2) + (j : ℝ) ^ 2 / m ^ 2 + (j : ℝ) / m ^ 2) =
      (3 * m * ((L - 1 / 2) ^ 2 + 3 / 4) + L ^ 2 +
        (3 / 2) * m * ((1 - L) ^ 2 * (Y + X) + (1 + L) ^ 2 * (Y - X)) +
        3 * ((Y - X) + L ^ 2 * Y) + 3 * (Y ^ 2 - X ^ 2 + L ^ 2 * Y ^ 2) -
        3 * m ^ 2 * (((j : ℝ) / m) ^ 2 - L ^ 2 - (2 * L * ((j : ℝ) / m - L) +
          ((j : ℝ) / m - L) ^ 2))) / (3 * m ^ 2) := by
    dsimp only [X]; field_simp [hm.ne']; ring
  change 0 ≤ (1 + L ^ 2) * (1 + 1 / m + 1 / (3 * m ^ 2) + (1 / m + 1 / m ^ 2) * Y +
      (1 / m ^ 2) * Y ^ 2) - (1 + 1 / (3 * m ^ 2) + (j : ℝ) ^ 2 / m ^ 2 + (j : ℝ) / m ^ 2)
  rw [hdiff, show ((j : ℝ) / m) ^ 2 - L ^ 2 - (2 * L * ((j : ℝ) / m - L) +
      ((j : ℝ) / m - L) ^ 2) = 0 by dsimp only [L]; linarith [hmt]]
  refine div_nonneg ?_ hm2.le
  have hYX1 : 0 ≤ Y + X := by dsimp only [Y]; linarith [neg_abs_le X]
  have hYX2 : 0 ≤ Y - X := by dsimp only [Y]; linarith [le_abs_self X]
  have hterm3 : 0 ≤ (3 / 2) * m * ((1 - L) ^ 2 * (Y + X) + (1 + L) ^ 2 * (Y - X)) := by positivity
  nlinarith [sq_abs X, abs_nonneg X, sq_nonneg (L - 1 / 2), sq_nonneg L, sq_nonneg Y]

/-- Kantorovich quadratic oscillation integral bound for `0 < m`, `0 < z`, and `j : ℤ`. -/
theorem kantorovich_abs_sq_sub_log_sq_bound {m z : ℝ} (hm : 0 < m) (hz : 0 < z) (j : ℤ) :
    m * (∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |v ^ 2 - Real.log z ^ 2|) ≤
      |(j : ℝ) - m * Real.log z| ^ 2 / m ^ 2 +
        (|(j : ℝ) - m * Real.log z| / m) * (1 / m + 2 * |Real.log z|) +
        (1 / m) * (1 / (3 * m) + |Real.log z|) := by
  let a : ℝ := (j : ℝ) / m
  let b : ℝ := ((j : ℝ) + 1) / m
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hm.le
  have hint_lhs : IntervalIntegrable (fun v : ℝ ↦ |v ^ 2 - Real.log z ^ 2|) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_1 : IntervalIntegrable (fun v : ℝ ↦ |v - Real.log z|) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_2 : IntervalIntegrable (fun v : ℝ ↦ (v - Real.log z) ^ 2) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hmono : (∫ v in a..b, |v ^ 2 - Real.log z ^ 2|) ≤
      ∫ v in a..b, (2 * |Real.log z| * |v - Real.log z| + (v - Real.log z) ^ 2) := by
    refine intervalIntegral.integral_mono_on hab hint_lhs ((hint_1.const_mul _).add hint_2)
      fun v _ ↦ ?_
    rw [sq_sub_log_sq_eq hz v]
    have h1 : |2 * Real.log z * (v - Real.log z)| = 2 * |Real.log z| * |v - Real.log z| := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
    have h2 : |(v - Real.log z) ^ 2| = (v - Real.log z) ^ 2 := abs_of_nonneg (sq_nonneg _)
    linarith [abs_add_le (2 * Real.log z * (v - Real.log z)) ((v - Real.log z) ^ 2)]
  have hb1 : m * (∫ v in a..b, |v - Real.log z|) ≤
      (1 / m) * (1 / 2 + |(j : ℝ) - m * Real.log z|) := by
    have h := kantorovich_abs_pow_integral_le hm z j (le_rfl : 1 ≤ 1)
    dsimp only [a, b]; convert h using 2 <;> norm_num
  have hb2 : m * (∫ v in a..b, (v - Real.log z) ^ 2) ≤
      1 / (3 * m ^ 2) + |(j : ℝ) - m * Real.log z| / m ^ 2 +
        |(j : ℝ) - m * Real.log z| ^ 2 / m ^ 2 := by
    rw [show a = (j : ℝ) / m from rfl, show b = ((j : ℝ) + 1) / m from rfl,
      kantorovich_binomial_integral hm z j 2]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    let X : ℝ := (j : ℝ) - m * Real.log z
    have hm2 : 0 < 3 * m ^ 2 := by positivity
    rw [← sub_nonneg]
    have hdiff : (1 / (3 * m ^ 2) + |X| / m ^ 2 + |X| ^ 2 / m ^ 2) -
        (1 / m ^ 2 * ((Nat.choose 2 0 : ℝ) * X ^ 0 / ((2 - 0 : ℕ) + 1 : ℝ) +
          (Nat.choose 2 1 : ℝ) * X ^ 1 / ((2 - 1 : ℕ) + 1 : ℝ) +
          (Nat.choose 2 2 : ℝ) * X ^ 2 / ((2 - 2 : ℕ) + 1 : ℝ))) =
        (3 * (|X| - X) + 3 * (|X| ^ 2 - X ^ 2)) / (3 * m ^ 2) := by
      norm_num [Nat.choose]; field_simp [hm.ne']; ring
    change 0 ≤ (1 / (3 * m ^ 2) + |X| / m ^ 2 + |X| ^ 2 / m ^ 2) - _
    rw [hdiff]; exact div_nonneg (by linarith [le_abs_self X, sq_abs X]) hm2.le
  refine (mul_le_mul_of_nonneg_left hmono hm.le).trans ?_
  rw [intervalIntegral.integral_add (hint_1.const_mul _) hint_2,
    intervalIntegral.integral_const_mul]
  calc
    m * (2 * |Real.log z| * (∫ v in a..b, |v - Real.log z|) + ∫ v in a..b, (v - Real.log z) ^ 2)
      = 2 * |Real.log z| * (m * ∫ v in a..b, |v - Real.log z|) +
          m * (∫ v in a..b, (v - Real.log z) ^ 2) := by ring
    _ ≤ 2 * |Real.log z| * ((1 / m) * (1 / 2 + |(j : ℝ) - m * Real.log z|)) +
          (1 / (3 * m ^ 2) + |(j : ℝ) - m * Real.log z| / m ^ 2 +
            |(j : ℝ) - m * Real.log z| ^ 2 / m ^ 2) := by gcongr
    _ = |(j : ℝ) - m * Real.log z| ^ 2 / m ^ 2 +
          (|(j : ℝ) - m * Real.log z| / m) * (1 / m + 2 * |Real.log z|) +
          (1 / m) * (1 / (3 * m) + |Real.log z|) := by ring

end Papers.arxiv_2504_19668
end
