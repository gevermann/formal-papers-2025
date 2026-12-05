module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradip Kattel, Abay Zhakenov, Natan Andrei,
   "Thermodynamics in a split Hilbert space: Quantum impurity at the edge of a one-dimensional
   superconductor", arXiv:2508.19330 (v1), https://arxiv.org/abs/2508.19330. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19330.TBAEquations
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Fourier.ExpNegAbs

/-!
# General-`k` Fourier Kernel Collapses and Dual-TBA Real-Space Collapses

This module formalizes the general-`k` Fourier kernel collapse identities and the resulting
real-space dual-TBA kernel collapses in `main.tex`
(physical free-energy collapses are proved in `FreeEnergyCollapses.lean`, and constant TBA limits,
regularized charge free energy, and Fredholm fluctuation operators `Q^±` are proved in
`ConstantTBAAndFredholm.lean`):

- **Fourier and `L¹`-kernel collapses**: `hatCauchy`, `hatYangYang`, `hatYangYang_collapse`,
  `hatYangYang_alternating_collapse` (with the explicit `k = 2` YSR II specialization
  `hatYangYang_ysrII_tower3`), `shiftedSechKernel_conv_yangYang_collapse`, and
  `shiftedSechKernel_conv_takahashiOpA_collapse`.
- **Real-space dual-TBA collapses**: `shiftedSech_diff_dualTBA_collapse` and
  `shiftedSech_alternating_dualTBA_collapse` (`main.tex:842--872, 903--910, 961--973`).
-/

public section

noncomputable section

open Complex Real MeasureTheory Filter Set
open scoped BigOperators Topology FourierTransform

namespace Papers.arxiv_2508_19330

/-! ### 1. General-`k` Fourier Kernel Collapses and Real-Space Free-Energy Collapses -/

/-- Physicist's Fourier transform of the generalized Cauchy kernel `cauchyKernel α`:
`exp (-(α / 2) * |ω|)` for `0 < α`, `-exp ((α / 2) * |ω|)` for `α < 0`, and `0` at `α = 0`. -/
def hatCauchy (α ω : ℝ) : ℝ :=
  if 0 < α then Real.exp (-(α / 2) * |ω|)
  else if α < 0 then -Real.exp ((α / 2) * |ω|)
  else 0

theorem hatCauchy_def (α ω : ℝ) :
    hatCauchy α ω =
      if 0 < α then Real.exp (-(α / 2) * |ω|)
      else if α < 0 then -Real.exp ((α / 2) * |ω|)
      else 0 := by
  rfl

/-- Physicist's Fourier transform of the dual Yang–Yang kernel `yangYangKernel m n`. -/
def hatYangYang (m n : ℕ) (ω : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 (min m n), Real.exp (-(((m + n + 1 - 2 * l : ℕ) : ℝ) / 2) * |ω|)

theorem hatYangYang_def (m n : ℕ) (ω : ℝ) :
    hatYangYang m n ω =
      ∑ l ∈ Finset.Icc 1 (min m n),
        Real.exp (-(((m + n + 1 - 2 * l : ℕ) : ℝ) / 2) * |ω|) := by
  rfl

@[simp]
theorem hatYangYang_zero_left (n : ℕ) (ω : ℝ) : hatYangYang 0 n ω = 0 := by
  simp [hatYangYang_def]

@[simp]
theorem hatYangYang_zero_right (m : ℕ) (ω : ℝ) : hatYangYang m 0 ω = 0 := by
  simp [hatYangYang_def]

@[simp]
theorem hatYangYang_zero_freq (m n : ℕ) : hatYangYang m n 0 = (min m n : ℝ) := by
  simp [hatYangYang_def, Nat.card_Icc]

theorem fourier_cauchyKernel_general_eq_hatCauchy (α ω : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * (x * ω : ℝ)) * (cauchyKernel α x : ℂ) =
      ((hatCauchy α ω : ℝ) : ℂ) := by
  rw [fourier_cauchyKernel_general, hatCauchy_def]
  split_ifs <;> simp

theorem fourier_yangYangKernel (m n : ℕ) (ω : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * (x * ω : ℝ)) * (yangYangKernel m n x : ℂ) =
      ((hatYangYang m n ω : ℝ) : ℂ) := by
  have hint : ∀ l ∈ Finset.Icc 1 (min m n),
      Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (x * ω : ℝ)) *
        (cauchyKernel ((m + n + 1 - 2 * l : ℕ) : ℝ) x : ℂ)) := fun l _ ↦ by
    refine (integrable_cauchyKernel _).ofReal.bdd_mul (c := 1)
      ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (Complex.I * (x * ω : ℝ))).aestronglyMeasurable)
      (.of_forall fun x ↦ by rw [Complex.norm_exp]; simp)
  rw [show (fun x : ℝ ↦ Complex.exp (Complex.I * (x * ω : ℝ)) * (yangYangKernel m n x : ℂ)) =
      fun x : ℝ ↦ ∑ l ∈ Finset.Icc 1 (min m n),
        Complex.exp (Complex.I * (x * ω : ℝ)) *
          (cauchyKernel ((m + n + 1 - 2 * l : ℕ) : ℝ) x : ℂ) from funext fun x ↦ by
      simp only [yangYangKernel_def, Complex.ofReal_sum, Finset.mul_sum],
    integral_finsetSum _ hint, hatYangYang_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hpos : (0 : ℝ) < ((m + n + 1 - 2 * l : ℕ) : ℝ) := by
    have hl2 := (Finset.mem_Icc.mp hl).2
    exact Nat.cast_pos.mpr (by omega)
  exact fourier_cauchyKernel hpos ω

private lemma hatYangYang_telescoping (m n : ℕ) (ω : ℝ) :
    (Real.exp (|ω| / 2) - Real.exp (-(|ω| / 2))) * hatYangYang m n ω =
      Real.exp (-((Int.natAbs ((m : ℤ) - (n : ℤ)) : ℝ) / 2) * |ω|) -
        Real.exp (-(((m + n : ℕ) : ℝ) / 2) * |ω|) := by
  by_cases h0 : m = 0 ∨ n = 0
  · rcases h0 with rfl | rfl <;> simp [hatYangYang_zero_left, hatYangYang_zero_right]
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (not_or.mp h0).1
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (not_or.mp h0).2
    let u : ℝ := |ω| / 2
    have hterm : ∀ l : ℕ, l ∈ Finset.Icc 1 (min m n) →
        (Real.exp u - Real.exp (-u)) *
          Real.exp (-(((m + n + 1 - 2 * l : ℕ) : ℝ) / 2) * |ω|) =
        Real.exp (-(((m + n - 2 * l : ℕ) : ℝ)) * u) -
          Real.exp (-(((m + n + 2 - 2 * l : ℕ) : ℝ)) * u) := fun l hl ↦ by
      have hl1 := (Finset.mem_Icc.mp hl).1
      have hl2 := (Finset.mem_Icc.mp hl).2
      have he1 : u + -(((m + n + 1 - 2 * l : ℕ) : ℝ) / 2) * |ω| =
          -(((m + n - 2 * l : ℕ) : ℝ)) * u := by
        rw [Nat.cast_sub (by omega : 2 * l ≤ m + n + 1), Nat.cast_sub (by omega : 2 * l ≤ m + n)]
        push_cast; dsimp [u]; ring
      have he2 : -u + -(((m + n + 1 - 2 * l : ℕ) : ℝ) / 2) * |ω| =
          -(((m + n + 2 - 2 * l : ℕ) : ℝ)) * u := by
        rw [Nat.cast_sub (by omega : 2 * l ≤ m + n + 1),
          Nat.cast_sub (by omega : 2 * l ≤ m + n + 2)]
        push_cast; dsimp [u]; ring
      rw [sub_mul, ← Real.exp_add, ← Real.exp_add, he1, he2]
    rw [hatYangYang_def, Finset.mul_sum, Finset.sum_congr rfl hterm]
    let f : ℕ → ℝ := fun l ↦ Real.exp (-(((m + n - 2 * l : ℕ) : ℝ)) * u)
    have hsub : ∀ r : ℕ, r ≤ min m n →
        ∑ l ∈ Finset.Icc 1 r,
          (Real.exp (-(((m + n - 2 * l : ℕ) : ℝ)) * u) -
            Real.exp (-(((m + n + 2 - 2 * l : ℕ) : ℝ)) * u)) =
        f r - f 0 := fun r hr ↦ by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos r), ih (Nat.le_of_succ_le hr)]
        have hstep : m + n + 2 - 2 * (r + 1) = m + n - 2 * r := by omega
        dsimp [f]; rw [hstep]; ring
    rw [hsub (min m n) le_rfl]
    dsimp [f, u]
    have habs : m + n - 2 * min m n = Int.natAbs ((m : ℤ) - (n : ℤ)) := by omega
    rw [habs]
    congr 1 <;> congr 1 <;> ring

private lemma two_mul_cosh_eq_exp_abs (c ω : ℝ) :
    2 * Real.cosh (c * ω) = Real.exp (c * |ω|) + Real.exp (-(c * |ω|)) := by
  rw [← Real.cosh_abs (c * ω), abs_mul, Real.cosh_eq]
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]; ring
  · rw [abs_of_nonpos hc, neg_mul, neg_neg]; ring

/-- Fundamental general-`k` Fourier kernel collapse identity: for `k < α < k + 1` and `1 ≤ n`,
`2 cosh(((α - k)/2) ω) \hat{Y}_{k+1, n}(ω) - 2 cosh(((k + 1 - α)/2) ω) \hat{Y}_{k, n}(ω)
  = \hat{K}_{n + α}(ω) + \hat{K}_{n - α}(ω)`. -/
theorem hatYangYang_collapse {k : ℕ} {α : ℝ} (hlo : (k : ℝ) < α) (hhi : α < (k : ℝ) + 1)
    (n : ℕ) (hn : 1 ≤ n) (ω : ℝ) :
    2 * Real.cosh (((α - (k : ℝ)) / 2) * ω) * hatYangYang (k + 1) n ω -
      2 * Real.cosh ((((k : ℝ) + 1 - α) / 2) * ω) * hatYangYang k n ω =
      hatCauchy ((n : ℝ) + α) ω + hatCauchy ((n : ℝ) - α) ω := by
  have hα_pos : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg k) hlo
  have hpa : 0 < (n : ℝ) + α := by positivity
  by_cases hω : ω = 0
  · subst hω
    simp only [mul_zero, Real.cosh_zero, mul_one, hatYangYang_zero_freq, hatCauchy_def, abs_zero,
      Real.exp_zero, hpa, ↓reduceIte]
    by_cases hnk : k + 1 ≤ n
    · have hna : 0 < (n : ℝ) - α := by
        have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnk
        linarith
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hna h),
        show min ((k + 1 : ℕ) : ℝ) (n : ℝ) = (k : ℝ) + 1 by exact_mod_cast min_eq_left hnk,
        show min (k : ℝ) (n : ℝ) = (k : ℝ) by exact_mod_cast min_eq_left (by omega : k ≤ n)]
      ring
    · have hkn : n ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hnk)
      have hna : (n : ℝ) - α < 0 := by
        have : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkn
        linarith
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hna.not_gt),
        ite_eq_left_iff.mpr (fun h ↦ absurd hna h),
        show min ((k + 1 : ℕ) : ℝ) (n : ℝ) = (n : ℝ) by
          exact_mod_cast min_eq_right (by omega : n ≤ k + 1),
        show min (k : ℝ) (n : ℝ) = (n : ℝ) by exact_mod_cast min_eq_right hkn]
      ring
  · have hu : 0 < |ω| / 2 := half_pos (abs_pos.mpr hω)
    have hfac_ne : Real.exp (|ω| / 2) - Real.exp (-(|ω| / 2)) ≠ 0 := by
      have : Real.exp (-(|ω| / 2)) < Real.exp (|ω| / 2) := Real.exp_lt_exp.mpr (by linarith)
      linarith
    apply mul_left_cancel₀ hfac_ne
    let u : ℝ := |ω| / 2
    have hL1 := hatYangYang_telescoping (k + 1) n ω
    have hL2 := hatYangYang_telescoping k n ω
    rw [mul_sub, mul_left_comm (Real.exp (|ω| / 2) - Real.exp (-(|ω| / 2))),
      mul_left_comm (Real.exp (|ω| / 2) - Real.exp (-(|ω| / 2))), hL1, hL2,
      two_mul_cosh_eq_exp_abs ((α - (k : ℝ)) / 2) ω,
      two_mul_cosh_eq_exp_abs (((k : ℝ) + 1 - α) / 2) ω]
    have hexp_mul : ∀ a b : ℝ, Real.exp a * Real.exp b = Real.exp (a + b) := fun a b ↦
      (Real.exp_add a b).symm
    rw [show -((α - (k : ℝ)) / 2 * |ω|) = -((α - (k : ℝ)) * u) by dsimp [u]; ring,
      show (α - (k : ℝ)) / 2 * |ω| = (α - (k : ℝ)) * u by dsimp [u]; ring,
      show -(((k : ℝ) + 1 - α) / 2 * |ω|) = -(((k : ℝ) + 1 - α) * u) by dsimp [u]; ring,
      show ((k : ℝ) + 1 - α) / 2 * |ω| = ((k : ℝ) + 1 - α) * u by dsimp [u]; ring]
    change _ = (Real.exp u - Real.exp (-u)) *
      (hatCauchy ((n : ℝ) + α) ω + hatCauchy ((n : ℝ) - α) ω)
    by_cases hnk : k + 1 ≤ n
    · have hna : 0 < (n : ℝ) - α := by
        have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnk
        linarith
      have ha1 : Int.natAbs (((k + 1 : ℕ) : ℤ) - (n : ℤ)) = n - k - 1 := by omega
      have ha2 : Int.natAbs ((k : ℤ) - (n : ℤ)) = n - k := by omega
      rw [ha1, ha2, hatCauchy_def, hatCauchy_def, ite_eq_left_iff.mpr (fun h ↦ absurd hpa h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hna h)]
      rw [show -(((n - k - 1 : ℕ) : ℝ) / 2) * |ω| = -(n - k - 1 : ℝ) * u by
          rw [Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub (by omega : k ≤ n), Nat.cast_one]
          dsimp [u]; ring,
        show -(((n - k : ℕ) : ℝ) / 2) * |ω| = -(n - k : ℝ) * u by
          rw [Nat.cast_sub (by omega : k ≤ n)]; dsimp [u]; ring,
        show -(((k + 1 + n : ℕ) : ℝ) / 2) * |ω| = -(n + k + 1 : ℝ) * u by
          push_cast; dsimp [u]; ring,
        show -(((k + n : ℕ) : ℝ) / 2) * |ω| = -(n + k : ℝ) * u by push_cast; dsimp [u]; ring,
        show -(((n : ℝ) + α) / 2) * |ω| = -((n : ℝ) + α) * u by dsimp [u]; ring,
        show -(((n : ℝ) - α) / 2) * |ω| = -((n : ℝ) - α) * u by dsimp [u]; ring]
      simp only [add_mul, mul_add, sub_mul, mul_sub, hexp_mul]
      have c1 : α * u - (k : ℝ) * u + -((n : ℝ) - k - 1) * u = u + -(((n : ℝ) - α) * u) := by
        ring
      have c2 : -(α * u - (k : ℝ) * u) + -((n : ℝ) - k - 1) * u =
          (k : ℝ) * u + 1 * u - α * u + -((n : ℝ) - k) * u := by ring
      have c3 : α * u - (k : ℝ) * u + -((n : ℝ) + k + 1) * u =
          -((k : ℝ) * u + 1 * u - α * u) + -((n : ℝ) + k) * u := by ring
      have c4 : -(α * u - (k : ℝ) * u) + -((n : ℝ) + k + 1) * u =
          -u + -(((n : ℝ) + α) * u) := by ring
      have c5 : -((k : ℝ) * u + 1 * u - α * u) + -((n : ℝ) - k) * u =
          -u + -(((n : ℝ) - α) * u) := by ring
      have c6 : (k : ℝ) * u + 1 * u - α * u + -((n : ℝ) + k) * u =
          u + -(((n : ℝ) + α) * u) := by ring
      rw [c1, c2, c3, c4, c5, c6, show -((n : ℝ) + α) * u = -(((n : ℝ) + α) * u) by ring,
        show -((n : ℝ) - α) * u = -(((n : ℝ) - α) * u) by ring]
      ring
    · have hkn : n ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hnk)
      have hna : (n : ℝ) - α < 0 := by
        have : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkn
        linarith
      have ha1 : Int.natAbs (((k + 1 : ℕ) : ℤ) - (n : ℤ)) = k + 1 - n := by omega
      have ha2 : Int.natAbs ((k : ℤ) - (n : ℤ)) = k - n := by omega
      rw [ha1, ha2, hatCauchy_def, hatCauchy_def, ite_eq_left_iff.mpr (fun h ↦ absurd hpa h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hna.not_gt),
        ite_eq_left_iff.mpr (fun h ↦ absurd hna h)]
      rw [show -(((k + 1 - n : ℕ) : ℝ) / 2) * |ω| = -(k + 1 - n : ℝ) * u by
          rw [Nat.cast_sub (by omega : n ≤ k + 1)]; push_cast; dsimp [u]; ring,
        show -(((k - n : ℕ) : ℝ) / 2) * |ω| = -(k - n : ℝ) * u by
          rw [Nat.cast_sub hkn]; dsimp [u]; ring,
        show -(((k + 1 + n : ℕ) : ℝ) / 2) * |ω| = -(n + k + 1 : ℝ) * u by
          push_cast; dsimp [u]; ring,
        show -(((k + n : ℕ) : ℝ) / 2) * |ω| = -(n + k : ℝ) * u by push_cast; dsimp [u]; ring,
        show -(((n : ℝ) + α) / 2) * |ω| = -((n : ℝ) + α) * u by dsimp [u]; ring,
        show (((n : ℝ) - α) / 2) * |ω| = ((n : ℝ) - α) * u by dsimp [u]; ring]
      simp only [add_mul, mul_add, sub_mul, mul_sub, mul_neg, hexp_mul]
      have c1 : α * u - (k : ℝ) * u + -((k : ℝ) + 1 - n) * u =
          -((k : ℝ) * u + 1 * u - α * u) + -((k : ℝ) - n) * u := by ring
      have c2 : -(α * u - (k : ℝ) * u) + -((k : ℝ) + 1 - n) * u =
          -u + ((n : ℝ) * u - α * u) := by ring
      have c3 : α * u - (k : ℝ) * u + -((n : ℝ) + k + 1) * u =
          -((k : ℝ) * u + 1 * u - α * u) + -((n : ℝ) + k) * u := by ring
      have c4 : -(α * u - (k : ℝ) * u) + -((n : ℝ) + k + 1) * u =
          -u + -(((n : ℝ) + α) * u) := by ring
      have c5 : (k : ℝ) * u + 1 * u - α * u + -((k : ℝ) - n) * u =
          u + ((n : ℝ) * u - α * u) := by ring
      have c6 : (k : ℝ) * u + 1 * u - α * u + -((n : ℝ) + k) * u =
          u + -(((n : ℝ) + α) * u) := by ring
      rw [c1, c2, c3, c4, c5, c6, show -((n : ℝ) + α) * u = -(((n : ℝ) + α) * u) by ring]
      ring

/-- Parameter sequence appearing in the general-`k` Tower-3 boundary-string collapse. -/
def tower3AltParam (k : ℕ) (α : ℝ) (r : ℕ) : ℝ :=
  if Even r then 2 * (k : ℝ) - (r : ℝ) - α else α - ((r : ℝ) + 1)

theorem tower3AltParam_def (k : ℕ) (α : ℝ) (r : ℕ) :
    tower3AltParam k α r = if Even r then 2 * (k : ℝ) - (r : ℝ) - α else α - ((r : ℝ) + 1) := by
  rfl

private lemma tower3AltParam_collapse {k r : ℕ} {α : ℝ} (hlo : (k : ℝ) < α)
    (hhi : α < (k : ℝ) + 1) (hr : r < k) (n : ℕ) (hn : 1 ≤ n) (ω : ℝ) :
    let a : ℕ → ℝ := fun m ↦
      if Even (k - m) then 2 * Real.cosh ((((k : ℝ) + 1 - α) / 2) * ω) * hatYangYang m n ω
      else 2 * Real.cosh (((α - (k : ℝ)) / 2) * ω) * hatYangYang m n ω
    hatCauchy ((n : ℝ) + tower3AltParam k α r) ω +
      hatCauchy ((n : ℝ) - tower3AltParam k α r) ω =
      a (k - r) - a (k - r - 1) := by
  intro a
  have hk_eq : k - (k - r) = r := by omega
  have hk_eq2 : k - (k - r - 1) = r + 1 := by omega
  have hsucc : k - r = (k - r - 1) + 1 := by omega
  have hcast : ((k - r - 1 : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k - r), Nat.cast_sub hr.le, Nat.cast_one]
  dsimp only [a, tower3AltParam]
  rw [hk_eq, hk_eq2]
  by_cases he : Even r
  · have ho : ¬ Even (r + 1) := Nat.not_even_iff_odd.mpr he.add_one
    simp only [he, ho, ↓reduceIte]
    have hlo' : ((k - r - 1 : ℕ) : ℝ) < 2 * (k : ℝ) - (r : ℝ) - α := by rw [hcast]; linarith
    have hhi' : 2 * (k : ℝ) - (r : ℝ) - α < ((k - r - 1 : ℕ) : ℝ) + 1 := by rw [hcast]; linarith
    have hcol := hatYangYang_collapse hlo' hhi' n hn ω
    rw [← hsucc] at hcol
    rw [← hcol]
    have e1 : (2 * (k : ℝ) - (r : ℝ) - α - ((k - r - 1 : ℕ) : ℝ)) / 2 =
        ((k : ℝ) + 1 - α) / 2 := by rw [hcast]; ring
    have e2 : (((k - r - 1 : ℕ) : ℝ) + 1 - (2 * (k : ℝ) - (r : ℝ) - α)) / 2 =
        (α - (k : ℝ)) / 2 := by rw [hcast]; ring
    rw [e1, e2]
  · have he2 : Even (r + 1) := Nat.even_add_one.mpr he
    simp only [he, he2, ↓reduceIte]
    have hlo' : ((k - r - 1 : ℕ) : ℝ) < α - ((r : ℝ) + 1) := by rw [hcast]; linarith
    have hhi' : α - ((r : ℝ) + 1) < ((k - r - 1 : ℕ) : ℝ) + 1 := by rw [hcast]; linarith
    have hcol := hatYangYang_collapse hlo' hhi' n hn ω
    rw [← hsucc] at hcol
    rw [← hcol]
    have e1 : (α - ((r : ℝ) + 1) - ((k - r - 1 : ℕ) : ℝ)) / 2 = (α - (k : ℝ)) / 2 := by
      rw [hcast]; ring
    have e2 : (((k - r - 1 : ℕ) : ℝ) + 1 - (α - ((r : ℝ) + 1))) / 2 =
        ((k : ℝ) + 1 - α) / 2 := by rw [hcast]; ring
    rw [e1, e2]

/-- General-`k` alternating Tower-3 Fourier kernel collapse identity (`k ≥ 2`, `k < α < k + 1`),
reducing the boundary-string sum to `Y_{k, n}` and `Y_{k - 1, n}` (`main.tex:970--972`). -/
theorem hatYangYang_alternating_collapse {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hlo : (k : ℝ) < α)
    (hhi : α < (k : ℝ) + 1) (n : ℕ) (hn : 1 ≤ n) (ω : ℝ) :
    (hatCauchy ((n : ℝ) + (2 * (k : ℝ) - α)) ω +
        hatCauchy ((n : ℝ) - (2 * (k : ℝ) - α)) ω) +
      2 * ∑ r ∈ Finset.Ico 1 k,
        (hatCauchy ((n : ℝ) + tower3AltParam k α r) ω +
          hatCauchy ((n : ℝ) - tower3AltParam k α r) ω) =
      2 * Real.cosh ((((k : ℝ) + 1 - α) / 2) * ω) * hatYangYang k n ω +
        2 * Real.cosh (((α - (k : ℝ)) / 2) * ω) * hatYangYang (k - 1) n ω := by
  let a : ℕ → ℝ := fun m ↦
    if Even (k - m) then 2 * Real.cosh ((((k : ℝ) + 1 - α) / 2) * ω) * hatYangYang m n ω
    else 2 * Real.cosh (((α - (k : ℝ)) / 2) * ω) * hatYangYang m n ω
  have h0 : hatCauchy ((n : ℝ) + (2 * (k : ℝ) - α)) ω +
      hatCauchy ((n : ℝ) - (2 * (k : ℝ) - α)) ω = a k - a (k - 1) := by
    have h := tower3AltParam_collapse hlo hhi (by omega : 0 < k) n hn ω
    simp only [tower3AltParam_def, show Even (0 : ℕ) by decide, ↓reduceIte,
      Nat.cast_zero, sub_zero, Nat.sub_zero] at h
    dsimp only [a]; exact h
  have hico : ∑ r ∈ Finset.Ico 1 k,
        (hatCauchy ((n : ℝ) + tower3AltParam k α r) ω +
          hatCauchy ((n : ℝ) - tower3AltParam k α r) ω) = a (k - 1) - a 0 := by
    rw [Finset.sum_congr rfl fun r hr ↦
      tower3AltParam_collapse hlo hhi (Finset.mem_Ico.mp hr).2 n hn ω]
    have hind : ∀ s : ℕ, 1 ≤ s → s ≤ k →
        ∑ r ∈ Finset.Ico 1 s, (a (k - r) - a (k - r - 1)) = a (k - 1) - a (k - s) := by
      intro s hs1 hsk
      induction s, hs1 using Nat.le_induction with
      | base => simp
      | succ s hs1 ih =>
        rw [Finset.sum_Ico_succ_top hs1, ih (by omega), show k - s - 1 = k - (s + 1) by omega]
        ring
    rw [hind k (by omega) le_rfl, Nat.sub_self]
  have ha0 : a 0 = 0 := by simp [a, hatYangYang_zero_left]
  have hak : a k = 2 * Real.cosh ((((k : ℝ) + 1 - α) / 2) * ω) * hatYangYang k n ω := by
    simp [a]
  have hak1 : a (k - 1) = 2 * Real.cosh (((α - (k : ℝ)) / 2) * ω) * hatYangYang (k - 1) n ω := by
    have hodd : ¬ Even (k - (k - 1)) := by rw [show k - (k - 1) = 1 by omega]; decide
    simp [a, hodd]
  rw [h0, hico, ha0, hak, hak1]; ring

/-- YSR II (`k = 2`, `1 < δ < 3/2`) specialization of `hatYangYang_alternating_collapse`,
giving the Tower-3 kernel identity from `main.tex:903 → 910`. -/
theorem hatYangYang_ysrII_tower3 {δ : ℝ} (hδ : IsYSRIIPhase δ) (n : ℕ) (hn : 1 ≤ n) (ω : ℝ) :
    (hatCauchy ((n : ℝ) + 2 * (δ - 2)) ω + hatCauchy ((n : ℝ) - 2 * (δ - 2)) ω) +
      2 * (hatCauchy ((n : ℝ) + 2 * (δ - 1)) ω + hatCauchy ((n : ℝ) - 2 * (δ - 1)) ω) =
      2 * Real.cosh (((3 / 2 - δ)) * ω) * hatYangYang 2 n ω +
        2 * Real.cosh ((δ - 1) * ω) * hatYangYang 1 n ω := by
  rw [isYSRIIPhase_iff] at hδ
  have hcol := hatYangYang_alternating_collapse (le_refl 2) (by linarith : (2 : ℝ) < 2 * δ)
    (by linarith : 2 * δ < (2 : ℝ) + 1) n hn ω
  have hico : Finset.Ico 1 2 = {1} := by decide
  rw [hico, Finset.sum_singleton] at hcol
  simp only [Nat.cast_ofNat] at hcol
  have hp0 : hatCauchy ((n : ℝ) + (2 * (2 : ℝ) - 2 * δ)) ω +
      hatCauchy ((n : ℝ) - (2 * (2 : ℝ) - 2 * δ)) ω =
      hatCauchy ((n : ℝ) + 2 * (δ - 2)) ω + hatCauchy ((n : ℝ) - 2 * (δ - 2)) ω := by
    rw [show (n : ℝ) + (2 * (2 : ℝ) - 2 * δ) = (n : ℝ) - 2 * (δ - 2) by ring,
      show (n : ℝ) - (2 * (2 : ℝ) - 2 * δ) = (n : ℝ) + 2 * (δ - 2) by ring, add_comm]
  have hp1 : tower3AltParam 2 (2 * δ) 1 = 2 * (δ - 1) := by
    have ho : ¬ Even (1 : ℕ) := by decide
    simp only [tower3AltParam, ho, ↓reduceIte]; ring
  rw [hp0, hp1, show ((2 : ℝ) + 1 - 2 * δ) / 2 = 3 / 2 - δ by ring,
    show (2 * δ - (2 : ℝ)) / 2 = δ - 1 by ring, show (2 - 1 : ℕ) = 1 by omega] at hcol
  exact hcol

private lemma continuous_cauchy_pair (β₁ β₂ : ℝ) :
    Continuous (fun x : ℝ ↦ cauchyKernel β₁ x + cauchyKernel β₂ x) :=
  (continuous_cauchyKernel β₁).add (continuous_cauchyKernel β₂)

private lemma integrable_cauchy_pair (β₁ β₂ : ℝ) :
    Integrable (fun x : ℝ ↦ cauchyKernel β₁ x + cauchyKernel β₂ x) :=
  (integrable_cauchyKernel β₁).add (integrable_cauchyKernel β₂)

private lemma cos_pi_mul_ne_of_abs_lt_half {ζ : ℝ} (hζ : |ζ| < 1 / 2) :
    Real.cos (Real.pi * ζ) ≠ 0 := by
  rw [abs_lt] at hζ
  exact (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩).ne'

private lemma shiftedSechKernel_const_abs_le {ζ : ℝ} (hζ : Real.cos (Real.pi * ζ) ≠ 0) (lam : ℝ) :
    |shiftedSechKernel ζ lam| ≤ 2 / |Real.cos (Real.pi * ζ)| := by
  have h1 := shiftedSechKernel_abs_le hζ lam
  have h2 := takahashiKernel_le_half lam
  rw [abs_of_pos (takahashiKernel_pos lam)] at h2
  have h3 : 0 ≤ 4 / |Real.cos (Real.pi * ζ)| := by positivity
  calc |shiftedSechKernel ζ lam|
      ≤ (4 / |Real.cos (Real.pi * ζ)|) * takahashiKernel lam := h1
    _ ≤ (4 / |Real.cos (Real.pi * ζ)|) * (1 / 2) := mul_le_mul_of_nonneg_left h2 h3
    _ = 2 / |Real.cos (Real.pi * ζ)| := by ring

private lemma fourier_shiftedSechKernel_conv_yangYang_bound (ζ : ℝ) (hζ : |ζ| < 1 / 2)
    (m n : ℕ) :
    Integrable (𝓕 (fun μ : ℝ ↦
      ((∫ x : ℝ, shiftedSechKernel ζ (μ - x) * yangYangKernel m n x : ℝ) : ℂ))) := by
  have hcos := cos_pi_mul_ne_of_abs_lt_half hζ
  have hc0 : 0 < Real.pi * (1 - 2 * |ζ|) := by nlinarith [Real.pi_pos, (abs_lt.mp hζ).2]
  let C : ℝ := 4 * (min m n : ℝ)
  have hbd : ∀ ξ : ℝ, ‖𝓕 (fun μ : ℝ ↦
      ((∫ x : ℝ, shiftedSechKernel ζ (μ - x) * yangYangKernel m n x : ℝ) : ℂ)) ξ‖ ≤
      C * Real.exp (-(Real.pi * (1 - 2 * |ζ|)) * |ξ|) := fun ξ ↦ by
    rw [fourier_kernel_conv_real (continuous_shiftedSechKernel hcos)
        (integrable_shiftedSechKernel hcos) (shiftedSechKernel_const_abs_le hcos)
        (integrable_yangYangKernel m n) ξ,
      fourier_shiftedSechKernel_real hζ ξ, fourier_ofReal_eq_phys,
      show -2 * Real.pi * ξ = -(2 * Real.pi * ξ) by ring, fourier_yangYangKernel,
      Complex.norm_mul, Complex.norm_div, Complex.norm_mul, Complex.norm_ofNat,
      ← Complex.ofReal_cosh, ← Complex.ofReal_cosh, Complex.norm_real, Complex.norm_real,
      Complex.norm_real]
    have hYY_le : |hatYangYang m n (-(2 * Real.pi * ξ))| ≤ (min m n : ℝ) := by
      rw [hatYangYang_def, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)]
      calc ∑ l ∈ Finset.Icc 1 (min m n),
              Real.exp (-(((m + n + 1 - 2 * l : ℕ) : ℝ) / 2) * |-(2 * Real.pi * ξ)|)
          ≤ ∑ _ ∈ Finset.Icc 1 (min m n), (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
                (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) zero_le_two)) (abs_nonneg _))
        _ = (min m n : ℝ) := by simp [Nat.card_Icc]
    have hch_ratio : |Real.cosh (2 * Real.pi * ζ * ξ)| / |Real.cosh (Real.pi * ξ)| ≤
        2 * Real.exp (-(Real.pi * (1 - 2 * |ζ|)) * |ξ|) := by
      rw [abs_of_pos (Real.cosh_pos _), abs_of_pos (Real.cosh_pos _), div_le_iff₀ (Real.cosh_pos _),
        ← Real.cosh_abs (2 * Real.pi * ζ * ξ), ← Real.cosh_abs (Real.pi * ξ),
        Real.cosh_eq, Real.cosh_eq, abs_mul, abs_mul, abs_mul, abs_two,
        abs_of_pos Real.pi_pos, abs_mul, abs_of_pos Real.pi_pos]
      have h1 : Real.exp (2 * Real.pi * |ζ| * |ξ|) =
          Real.exp (-(Real.pi * (1 - 2 * |ζ|)) * |ξ|) * Real.exp (Real.pi * |ξ|) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-(2 * Real.pi * |ζ| * |ξ|)) ≤ Real.exp (2 * Real.pi * |ζ| * |ξ|) :=
        Real.exp_le_exp.mpr (neg_le_self (by positivity))
      have hp3 : 0 ≤ Real.exp (-(Real.pi * (1 - 2 * |ζ|)) * |ξ|) * Real.exp (-(Real.pi * |ξ|)) := by
        positivity
      have hR_eq : (2 * Real.exp (-(Real.pi * (1 - 2 * |ζ|)) * |ξ|)) *
            ((Real.exp (Real.pi * |ξ|) + Real.exp (-(Real.pi * |ξ|))) / 2) =
          Real.exp (-(Real.pi * (1 - 2 * |ζ|)) * |ξ|) * Real.exp (Real.pi * |ξ|) +
            Real.exp (-(Real.pi * (1 - 2 * |ζ|)) * |ξ|) * Real.exp (-(Real.pi * |ξ|)) := by
        ring
      linarith
    calc 2 * ‖Real.cosh (2 * Real.pi * ζ * ξ)‖ / ‖Real.cosh (Real.pi * ξ)‖ *
          ‖hatYangYang m n (-(2 * Real.pi * ξ))‖
        = 2 * (|Real.cosh (2 * Real.pi * ζ * ξ)| / |Real.cosh (Real.pi * ξ)|) *
            |hatYangYang m n (-(2 * Real.pi * ξ))| := by
          simp only [Real.norm_eq_abs]; ring
      _ ≤ 2 * (2 * Real.exp (-(Real.pi * (1 - 2 * |ζ|)) * |ξ|)) * (min m n : ℝ) := by gcongr
      _ = C * Real.exp (-(Real.pi * (1 - 2 * |ζ|)) * |ξ|) := by dsimp [C]; ring
  have hint_conv : Integrable (fun μ : ℝ ↦
      ((∫ x : ℝ, shiftedSechKernel ζ (μ - x) * yangYangKernel m n x : ℝ) : ℂ)) :=
    (integrable_kernel_conv (integrable_shiftedSechKernel hcos)
      (integrable_yangYangKernel m n)).ofReal
  exact ((TauCeti.integrable_exp_neg_mul_abs hc0).const_mul C).mono'
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hint_conv).aestronglyMeasurable
    (.of_forall fun ξ ↦ (hbd ξ).trans_eq (by dsimp [C]; congr 2; ring))

private lemma continuous_shiftedSech_conv_yangYang (ζ : ℝ) (hζ : |ζ| < 1 / 2) (m n : ℕ) :
    Continuous (fun μ : ℝ ↦ ∫ x : ℝ, shiftedSechKernel ζ (μ - x) * yangYangKernel m n x) :=
  continuous_kernel_conv (continuous_shiftedSechKernel (cos_pi_mul_ne_of_abs_lt_half hζ))
    (shiftedSechKernel_const_abs_le (cos_pi_mul_ne_of_abs_lt_half hζ))
    (integrable_yangYangKernel m n)

private lemma integrable_shiftedSech_conv_yangYang (ζ : ℝ) (hζ : |ζ| < 1 / 2) (m n : ℕ) :
    Integrable (fun μ : ℝ ↦ ∫ x : ℝ, shiftedSechKernel ζ (μ - x) * yangYangKernel m n x) :=
  integrable_kernel_conv (integrable_shiftedSechKernel (cos_pi_mul_ne_of_abs_lt_half hζ))
    (integrable_yangYangKernel m n)

/-- Real-space general-`k` kernel collapse:
`2 G (K_{n + α} + K_{n - α}) = S_{ζ₁} * Y_{k+1, n} - S_{ζ₂} * Y_{k, n}`
for `k < α < k + 1`, `ζ₁ = (α - k) / 2`, `ζ₂ = (k + 1 - α) / 2`, `1 ≤ n`. -/
theorem shiftedSechKernel_conv_yangYang_collapse {k : ℕ} {α : ℝ} (hlo : (k : ℝ) < α)
    (hhi : α < (k : ℝ) + 1) (n : ℕ) (hn : 1 ≤ n) (μ : ℝ) :
    2 * takahashiOp (fun x ↦ cauchyKernel ((n : ℝ) + α) x + cauchyKernel ((n : ℝ) - α) x) μ =
      (∫ x : ℝ, shiftedSechKernel ((α - (k : ℝ)) / 2) (μ - x) * yangYangKernel (k + 1) n x) -
        (∫ x : ℝ, shiftedSechKernel (((k : ℝ) + 1 - α) / 2) (μ - x) *
          yangYangKernel k n x) := by
  let ζ₁ : ℝ := (α - (k : ℝ)) / 2
  let ζ₂ : ℝ := ((k : ℝ) + 1 - α) / 2
  have hζ₁ : |ζ₁| < 1 / 2 := abs_lt.mpr ⟨by dsimp [ζ₁]; linarith, by dsimp [ζ₁]; linarith⟩
  have hζ₂ : |ζ₂| < 1 / 2 := abs_lt.mpr ⟨by dsimp [ζ₂]; linarith, by dsimp [ζ₂]; linarith⟩
  have hcos₁ := cos_pi_mul_ne_of_abs_lt_half hζ₁
  have hcos₂ := cos_pi_mul_ne_of_abs_lt_half hζ₂
  refine eq_of_fourier_eq
    (continuous_const.mul (continuous_takahashiOp (integrable_cauchy_pair _ _)))
    ((integrable_takahashiOp (integrable_cauchy_pair _ _)).const_mul 2)
    ((continuous_shiftedSech_conv_yangYang ζ₁ hζ₁ (k + 1) n).sub
      (continuous_shiftedSech_conv_yangYang ζ₂ hζ₂ k n))
    ((integrable_shiftedSech_conv_yangYang ζ₁ hζ₁ (k + 1) n).sub
      (integrable_shiftedSech_conv_yangYang ζ₂ hζ₂ k n)) ?_ ?_ μ
  · have hFeq : 𝓕 (fun μ : ℝ ↦
        (((fun y ↦ ∫ x : ℝ, shiftedSechKernel ζ₁ (y - x) * yangYangKernel (k + 1) n x) -
          (fun y ↦ ∫ x : ℝ, shiftedSechKernel ζ₂ (y - x) * yangYangKernel k n x)) μ : ℂ)) =
        fun ξ : ℝ ↦
          𝓕 (fun μ : ℝ ↦
            ((∫ x : ℝ, shiftedSechKernel ζ₁ (μ - x) * yangYangKernel (k + 1) n x : ℝ) : ℂ)) ξ -
          𝓕 (fun μ : ℝ ↦
            ((∫ x : ℝ, shiftedSechKernel ζ₂ (μ - x) * yangYangKernel k n x : ℝ) : ℂ)) ξ := by
      ext ξ
      exact fourier_ofReal_sub (integrable_shiftedSech_conv_yangYang ζ₁ hζ₁ (k + 1) n)
        (integrable_shiftedSech_conv_yangYang ζ₂ hζ₂ k n) ξ
    rw [hFeq]
    exact (fourier_shiftedSechKernel_conv_yangYang_bound ζ₁ hζ₁ (k + 1) n).sub
      (fourier_shiftedSechKernel_conv_yangYang_bound ζ₂ hζ₂ k n)
  · ext ξ
    have hL_eq : (fun x : ℝ ↦
          ((((fun _ : ℝ ↦ (2 : ℝ)) *
              takahashiOp (fun y ↦ cauchyKernel ((n : ℝ) + α) y + cauchyKernel ((n : ℝ) - α) y))
            x : ℝ) : ℂ)) =
        fun x : ℝ ↦ ((2 * takahashiOp (fun y ↦ cauchyKernel ((n : ℝ) + α) y +
          cauchyKernel ((n : ℝ) - α) y) x : ℝ) : ℂ) := rfl
    have hR_eq : (fun x : ℝ ↦
          ((((fun μ : ℝ ↦ ∫ x : ℝ, shiftedSechKernel ζ₁ (μ - x) * yangYangKernel (k + 1) n x) -
              (fun μ : ℝ ↦ ∫ x : ℝ, shiftedSechKernel ζ₂ (μ - x) * yangYangKernel k n x))
            x : ℝ) : ℂ)) =
        fun x : ℝ ↦ (((∫ y : ℝ, shiftedSechKernel ζ₁ (x - y) * yangYangKernel (k + 1) n y) -
          (∫ y : ℝ, shiftedSechKernel ζ₂ (x - y) * yangYangKernel k n y) : ℝ) : ℂ) := rfl
    rw [hL_eq, hR_eq, fourier_ofReal_const_mul,
      fourier_takahashiOp_real (integrable_cauchy_pair _ _) ξ,
      fourier_takahashiKernel_real ξ,
      fourier_ofReal_add (integrable_cauchyKernel _) (integrable_cauchyKernel _) ξ,
      fourier_ofReal_eq_phys, fourier_ofReal_eq_phys,
      fourier_cauchyKernel_general_eq_hatCauchy, fourier_cauchyKernel_general_eq_hatCauchy,
      fourier_ofReal_sub (integrable_shiftedSech_conv_yangYang ζ₁ hζ₁ (k + 1) n)
        (integrable_shiftedSech_conv_yangYang ζ₂ hζ₂ k n) ξ,
      fourier_kernel_conv_real (continuous_shiftedSechKernel hcos₁)
        (integrable_shiftedSechKernel hcos₁) (shiftedSechKernel_const_abs_le hcos₁)
        (integrable_yangYangKernel (k + 1) n) ξ,
      fourier_kernel_conv_real (continuous_shiftedSechKernel hcos₂)
        (integrable_shiftedSechKernel hcos₂) (shiftedSechKernel_const_abs_le hcos₂)
        (integrable_yangYangKernel k n) ξ,
      fourier_shiftedSechKernel_real hζ₁ ξ, fourier_shiftedSechKernel_real hζ₂ ξ,
      fourier_ofReal_eq_phys, fourier_ofReal_eq_phys,
      fourier_yangYangKernel, fourier_yangYangKernel]
    have hc0 : Complex.cosh ((Real.pi * ξ : ℝ) : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_cosh, Complex.ofReal_ne_zero]; exact (Real.cosh_pos _).ne'
    have hcol := hatYangYang_collapse hlo hhi n hn (-2 * Real.pi * ξ)
    have hch1 : Complex.cosh ((2 * Real.pi * ζ₁ * ξ : ℝ) : ℂ) =
        ((Real.cosh (((α - (k : ℝ)) / 2) * (-2 * Real.pi * ξ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cosh, ← Real.cosh_neg (2 * Real.pi * ζ₁ * ξ)]
      congr 2; dsimp [ζ₁]; ring
    have hch2 : Complex.cosh ((2 * Real.pi * ζ₂ * ξ : ℝ) : ℂ) =
        ((Real.cosh ((((k : ℝ) + 1 - α) / 2) * (-2 * Real.pi * ξ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cosh, ← Real.cosh_neg (2 * Real.pi * ζ₂ * ξ)]
      congr 2; dsimp [ζ₂]; ring
    rw [hch1, hch2]
    have hcolC :
        ((2 * Real.cosh (((α - (k : ℝ)) / 2) * (-2 * Real.pi * ξ)) *
            hatYangYang (k + 1) n (-2 * Real.pi * ξ) -
          2 * Real.cosh ((((k : ℝ) + 1 - α) / 2) * (-2 * Real.pi * ξ)) *
            hatYangYang k n (-2 * Real.pi * ξ) : ℝ) : ℂ) =
        ((hatCauchy ((n : ℝ) + α) (-2 * Real.pi * ξ) +
            hatCauchy ((n : ℝ) - α) (-2 * Real.pi * ξ) : ℝ) : ℂ) :=
      congrArg Complex.ofReal hcol
    push_cast at hc0 hcolC ⊢
    field_simp [hc0] at hcolC ⊢
    linear_combination -hcolC

private lemma fourier_takahashiOpAKernel_real (m n : ℕ) (hn : 1 ≤ n) (ξ : ℝ) :
    (if m = n then (1 : ℂ) else 0) +
      𝓕 (fun x : ℝ ↦ (takahashiOpAKernel m n x : ℂ)) ξ =
    2 * Complex.cosh ((Real.pi * ξ : ℝ) : ℂ) *
      ((hatYangYang m n (-2 * Real.pi * ξ) : ℝ) : ℂ) := by
  by_cases hm0 : m = 0
  · subst hm0
    have hne : (0 : ℕ) ≠ n := by omega
    have hker0 : (fun x : ℝ ↦ (takahashiOpAKernel 0 n x : ℂ)) = fun _ ↦ 0 := funext fun x ↦ by
      simp [takahashiOpAKernel_def]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, hker0, hatYangYang_zero_left]
    simp [Real.fourier_real_eq_integral_exp_smul]
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hint1 : Integrable (fun μ : ℝ ↦ if m = n then takahashiKernel μ else 0) := by
      by_cases hmn : m = n
      · simp [hmn, integrable_takahashiKernel]
      · simp [hmn]
    have hint2 : Integrable (takahashiOp (takahashiOpAKernel m n)) :=
      integrable_takahashiOp (integrable_takahashiOpAKernel m n)
    have hF_eq : 𝓕 (fun μ : ℝ ↦ (((if m = n then takahashiKernel μ else 0) +
          takahashiOp (takahashiOpAKernel m n) μ : ℝ) : ℂ)) ξ =
        𝓕 (fun μ : ℝ ↦ (yangYangKernel m n μ : ℂ)) ξ :=
      congrArg (fun f : ℝ → ℂ ↦ 𝓕 f ξ)
        (funext fun μ ↦ congrArg Complex.ofReal (takahashiOp_takahashiOpAKernel hm hn μ))
    have hF_RHS : 𝓕 (fun μ : ℝ ↦ (yangYangKernel m n μ : ℂ)) ξ =
        ((hatYangYang m n (-2 * Real.pi * ξ) : ℝ) : ℂ) := by
      rw [fourier_ofReal_eq_phys, fourier_yangYangKernel]
    rw [fourier_ofReal_add hint1 hint2 ξ,
      fourier_takahashiOp_real (integrable_takahashiOpAKernel m n) ξ,
      fourier_takahashiKernel_real ξ, hF_RHS] at hF_eq
    have hF1 : 𝓕 (fun μ : ℝ ↦ ((if m = n then takahashiKernel μ else 0 : ℝ) : ℂ)) ξ =
        (if m = n then (1 : ℂ) else 0) *
          (1 / (2 * Complex.cosh ((Real.pi * ξ : ℝ) : ℂ))) := by
      by_cases hmn : m = n
      · simp [hmn, fourier_takahashiKernel_real ξ]
      · simp [hmn, Real.fourier_real_eq_integral_exp_smul]
    rw [hF1] at hF_eq
    have hc0 : Complex.cosh ((Real.pi * ξ : ℝ) : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_cosh, Complex.ofReal_ne_zero]; exact (Real.cosh_pos _).ne'
    have hc20 : 2 * Complex.cosh ((Real.pi * ξ : ℝ) : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hc0
    have hmul := congrArg (fun z : ℂ ↦ (2 * Complex.cosh ((Real.pi * ξ : ℝ) : ℂ)) * z) hF_eq
    rw [mul_add, ← mul_assoc, mul_comm (2 * Complex.cosh ((Real.pi * ξ : ℝ) : ℂ))
        (if m = n then (1 : ℂ) else 0), mul_assoc, mul_one_div_cancel hc20, mul_one,
      ← mul_assoc, mul_one_div_cancel hc20, one_mul] at hmul
    exact hmul

private lemma fourier_shiftedSech_takahashiOpA_kernel (m n : ℕ) (hn : 1 ≤ n) {ζ : ℝ}
    (hζ : |ζ| < 1 / 2) (ξ : ℝ) :
    𝓕 (fun μ : ℝ ↦ (((if m = n then shiftedSechKernel ζ μ else 0) +
        ∫ x : ℝ, shiftedSechKernel ζ (μ - x) * takahashiOpAKernel m n x : ℝ) : ℂ)) ξ =
      2 * ((2 * Real.cosh (ζ * (-2 * Real.pi * ξ)) *
        hatYangYang m n (-2 * Real.pi * ξ) : ℝ) : ℂ) := by
  have hcos := cos_pi_mul_ne_of_abs_lt_half hζ
  have hint1 : Integrable (fun μ : ℝ ↦ if m = n then shiftedSechKernel ζ μ else 0) := by
    by_cases hmn : m = n
    · simp [hmn, integrable_shiftedSechKernel hcos]
    · simp [hmn]
  have hint2 : Integrable (fun μ : ℝ ↦
      ∫ x : ℝ, shiftedSechKernel ζ (μ - x) * takahashiOpAKernel m n x) :=
    integrable_kernel_conv (integrable_shiftedSechKernel hcos) (integrable_takahashiOpAKernel m n)
  rw [fourier_ofReal_add hint1 hint2 ξ,
    fourier_kernel_conv_real (continuous_shiftedSechKernel hcos)
      (integrable_shiftedSechKernel hcos) (shiftedSechKernel_const_abs_le hcos)
      (integrable_takahashiOpAKernel m n) ξ]
  have hF1 : 𝓕 (fun μ : ℝ ↦ ((if m = n then shiftedSechKernel ζ μ else 0 : ℝ) : ℂ)) ξ =
      𝓕 (fun x : ℝ ↦ (shiftedSechKernel ζ x : ℂ)) ξ * (if m = n then (1 : ℂ) else 0) := by
    by_cases hmn : m = n
    · simp [hmn]
    · simp [hmn, Real.fourier_real_eq_integral_exp_smul]
  rw [hF1, ← mul_add, fourier_shiftedSechKernel_real hζ ξ,
    fourier_takahashiOpAKernel_real m n hn ξ]
  have hc0 : Complex.cosh ((Real.pi * ξ : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cosh, Complex.ofReal_ne_zero]; exact (Real.cosh_pos _).ne'
  have hch_eq : Complex.cosh ((2 * Real.pi * ζ * ξ : ℝ) : ℂ) =
      ((Real.cosh (ζ * (-2 * Real.pi * ξ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cosh, ← Real.cosh_neg (2 * Real.pi * ζ * ξ)]
    congr 2; ring
  rw [hch_eq]
  push_cast at hc0 ⊢
  field_simp [hc0]

private lemma integrable_hatCauchy_fourier {β : ℝ} (hβ : β ≠ 0) :
    Integrable (fun ξ : ℝ ↦ (hatCauchy β (-2 * Real.pi * ξ) : ℂ)) := by
  have habs : ∀ ξ : ℝ, |-2 * Real.pi * ξ| = 2 * Real.pi * |ξ| := fun ξ ↦ by
    rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos Real.pi_pos]
  rcases lt_or_gt_of_ne hβ with hlt | hgt
  · have heq : (fun ξ : ℝ ↦ (hatCauchy β (-2 * Real.pi * ξ) : ℂ)) =
        fun ξ : ℝ ↦ ((-Real.exp (-(Real.pi * (-β) * |ξ|)) : ℝ) : ℂ) := funext fun ξ ↦ by
      rw [hatCauchy_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_gt,
        ite_eq_left_iff.mpr fun h ↦ absurd hlt h, habs]
      congr 2; ring
    rw [heq]
    have hi : Integrable (fun ξ : ℝ ↦ -Real.exp (-(Real.pi * (-β) * |ξ|))) :=
      (TauCeti.integrable_exp_neg_mul_abs (mul_pos Real.pi_pos (neg_pos.mpr hlt))).neg
    exact hi.ofReal
  · have heq : (fun ξ : ℝ ↦ (hatCauchy β (-2 * Real.pi * ξ) : ℂ)) =
        fun ξ : ℝ ↦ ((Real.exp (-(Real.pi * β * |ξ|)) : ℝ) : ℂ) := funext fun ξ ↦ by
      rw [hatCauchy_def, ite_eq_left_iff.mpr fun h ↦ absurd hgt h, habs]
      congr 2; ring
    rw [heq]
    exact (TauCeti.integrable_exp_neg_mul_abs (mul_pos Real.pi_pos hgt)).ofReal

/-- Pure `L¹`-kernel general-`k` collapse identity for the Takahashi operator `A`:
`(S_{ζ₁} * A_{k+1, n} - S_{ζ₂} * A_{k, n})(μ) = 2 (K_{n + α}(μ) + K_{n - α}(μ))`
for `k < α < k + 1`, `ζ₁ = (α - k) / 2`, `ζ₂ = (k + 1 - α) / 2`, and `1 ≤ n`. -/
theorem shiftedSechKernel_conv_takahashiOpA_collapse {k : ℕ} {α : ℝ} (hlo : (k : ℝ) < α)
    (hhi : α < (k : ℝ) + 1) (n : ℕ) (hn : 1 ≤ n) (μ : ℝ) :
    ((if k + 1 = n then shiftedSechKernel ((α - (k : ℝ)) / 2) μ else 0) +
      ∫ x : ℝ, shiftedSechKernel ((α - (k : ℝ)) / 2) (μ - x) *
        takahashiOpAKernel (k + 1) n x) -
    ((if k = n then shiftedSechKernel (((k : ℝ) + 1 - α) / 2) μ else 0) +
      ∫ x : ℝ, shiftedSechKernel (((k : ℝ) + 1 - α) / 2) (μ - x) *
        takahashiOpAKernel k n x) =
    2 * (cauchyKernel ((n : ℝ) + α) μ + cauchyKernel ((n : ℝ) - α) μ) := by
  let ζ₁ : ℝ := (α - (k : ℝ)) / 2
  let ζ₂ : ℝ := ((k : ℝ) + 1 - α) / 2
  have hζ₁ : |ζ₁| < 1 / 2 := abs_lt.mpr ⟨by dsimp [ζ₁]; linarith, by dsimp [ζ₁]; linarith⟩
  have hζ₂ : |ζ₂| < 1 / 2 := abs_lt.mpr ⟨by dsimp [ζ₂]; linarith, by dsimp [ζ₂]; linarith⟩
  have hcos₁ := cos_pi_mul_ne_of_abs_lt_half hζ₁
  have hcos₂ := cos_pi_mul_ne_of_abs_lt_half hζ₂
  let F₁ : ℝ → ℝ := fun y ↦ (if k + 1 = n then shiftedSechKernel ζ₁ y else 0) +
    ∫ x : ℝ, shiftedSechKernel ζ₁ (y - x) * takahashiOpAKernel (k + 1) n x
  let F₂ : ℝ → ℝ := fun y ↦ (if k = n then shiftedSechKernel ζ₂ y else 0) +
    ∫ x : ℝ, shiftedSechKernel ζ₂ (y - x) * takahashiOpAKernel k n x
  let G : ℝ → ℝ := fun y ↦ 2 * (cauchyKernel ((n : ℝ) + α) y + cauchyKernel ((n : ℝ) - α) y)
  have hF₁_c : Continuous F₁ := by
    refine Continuous.add ?_ (continuous_kernel_conv (continuous_shiftedSechKernel hcos₁)
      (shiftedSechKernel_const_abs_le hcos₁) (integrable_takahashiOpAKernel (k + 1) n))
    by_cases h : k + 1 = n
    · simp [h, continuous_shiftedSechKernel hcos₁]
    · simp [h, continuous_const]
  have hF₂_c : Continuous F₂ := by
    refine Continuous.add ?_ (continuous_kernel_conv (continuous_shiftedSechKernel hcos₂)
      (shiftedSechKernel_const_abs_le hcos₂) (integrable_takahashiOpAKernel k n))
    by_cases h : k = n
    · simp [h, continuous_shiftedSechKernel hcos₂]
    · simp [h, continuous_const]
  have hF₁_i : Integrable F₁ := by
    refine Integrable.add ?_ (integrable_kernel_conv (integrable_shiftedSechKernel hcos₁)
      (integrable_takahashiOpAKernel (k + 1) n))
    by_cases h : k + 1 = n
    · simp [h, integrable_shiftedSechKernel hcos₁]
    · simp [h]
  have hF₂_i : Integrable F₂ := by
    refine Integrable.add ?_ (integrable_kernel_conv (integrable_shiftedSechKernel hcos₂)
      (integrable_takahashiOpAKernel k n))
    by_cases h : k = n
    · simp [h, integrable_shiftedSechKernel hcos₂]
    · simp [h]
  have hG_c : Continuous G := continuous_const.mul (continuous_cauchy_pair _ _)
  have hG_i : Integrable G := (integrable_cauchy_pair _ _).const_mul 2
  have hFG : ∀ ξ : ℝ, 𝓕 (fun y : ℝ ↦ (G y : ℂ)) ξ =
      (2 : ℂ) * (((hatCauchy ((n : ℝ) + α) (-2 * Real.pi * ξ) : ℝ) : ℂ) +
        ((hatCauchy ((n : ℝ) - α) (-2 * Real.pi * ξ) : ℝ) : ℂ)) := fun ξ ↦ by
    dsimp [G]
    rw [fourier_ofReal_const_mul, Complex.ofReal_ofNat,
      fourier_ofReal_add (integrable_cauchyKernel _) (integrable_cauchyKernel _) ξ,
      fourier_ofReal_eq_phys, fourier_ofReal_eq_phys,
      fourier_cauchyKernel_general_eq_hatCauchy, fourier_cauchyKernel_general_eq_hatCauchy]
  have hna_pos : (n : ℝ) + α ≠ 0 := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hna_ne : (n : ℝ) - α ≠ 0 := by
    by_cases hnk : n ≤ k
    · have : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hnk; linarith
    · have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hnk
      linarith
  have hFG_i : Integrable (𝓕 (fun y : ℝ ↦ (G y : ℂ))) := by
    rw [show 𝓕 (fun y : ℝ ↦ (G y : ℂ)) = fun ξ : ℝ ↦
        (2 : ℂ) * (((hatCauchy ((n : ℝ) + α) (-2 * Real.pi * ξ) : ℝ) : ℂ) +
          ((hatCauchy ((n : ℝ) - α) (-2 * Real.pi * ξ) : ℝ) : ℂ)) from funext hFG]
    exact ((integrable_hatCauchy_fourier hna_pos).add
      (integrable_hatCauchy_fourier hna_ne)).const_mul 2
  refine eq_of_fourier_eq (hF₁_c.sub hF₂_c) (hF₁_i.sub hF₂_i) hG_c hG_i hFG_i ?_ μ
  ext ξ
  rw [show (fun x : ℝ ↦ (((F₁ - F₂) x : ℝ) : ℂ)) = fun x : ℝ ↦ ((F₁ x - F₂ x : ℝ) : ℂ) from rfl,
    fourier_ofReal_sub hF₁_i hF₂_i ξ,
    fourier_shiftedSech_takahashiOpA_kernel (k + 1) n hn hζ₁ ξ,
    fourier_shiftedSech_takahashiOpA_kernel k n hn hζ₂ ξ, hFG ξ, ← mul_sub, ← Complex.ofReal_sub,
    ← Complex.ofReal_add]
  congr 2
  exact hatYangYang_collapse hlo hhi n hn (-2 * Real.pi * ξ)

private lemma integrable_shiftedSech_takahashiOpA_kernel_mul (m n : ℕ) {ζ C : ℝ}
    (hζ : |ζ| < 1 / 2) {f : ℝ → ℝ} (hf_m : AEStronglyMeasurable f volume)
    (hf_b : ∀ x : ℝ, ‖f x‖ ≤ C) :
    Integrable (fun y : ℝ ↦ ((if m = n then shiftedSechKernel ζ (0 - y) else 0) +
      ∫ x : ℝ, shiftedSechKernel ζ ((0 - y) - x) * takahashiOpAKernel m n x) * f y) := by
  have hcos := cos_pi_mul_ne_of_abs_lt_half hζ
  have hK1 : Integrable (fun y : ℝ ↦ if m = n then shiftedSechKernel ζ (0 - y) else 0) := by
    by_cases hmn : m = n
    · simp only [hmn, ↓reduceIte]
      exact (integrable_shiftedSechKernel hcos).comp_sub_left 0
    · simp [hmn]
  have hK2 : Integrable (fun y : ℝ ↦
      ∫ x : ℝ, shiftedSechKernel ζ ((0 - y) - x) * takahashiOpAKernel m n x) :=
    (integrable_kernel_conv (integrable_shiftedSechKernel hcos)
      (integrable_takahashiOpAKernel m n)).comp_sub_left 0
  simpa only [mul_comm] using (integrable_add_fun hK1 hK2).bdd_mul hf_m (.of_forall hf_b)

private lemma integral_shiftedSech_mul_takahashiOpA {m n : ℕ} (hm : 1 ≤ m) {ζ C : ℝ}
    (hζ : |ζ| < 1 / 2) {f : ℝ → ℝ} (hf_m : AEStronglyMeasurable f volume)
    (hf_b : ∀ x : ℝ, ‖f x‖ ≤ C) :
    ∫ x : ℝ, shiftedSechKernel ζ x * takahashiOpA m n f x =
      ∫ y : ℝ, ((if m = n then shiftedSechKernel ζ (0 - y) else 0) +
        ∫ x : ℝ, shiftedSechKernel ζ ((0 - y) - x) * takahashiOpAKernel m n x) * f y := by
  have hcos := cos_pi_mul_ne_of_abs_lt_half hζ
  have hS_int : Integrable (shiftedSechKernel ζ) := integrable_shiftedSechKernel hcos
  have hsub0 : (∫ x : ℝ, shiftedSechKernel ζ x * takahashiOpA m n f x) =
      ∫ x : ℝ, shiftedSechKernel ζ (0 - x) *
        ((if m = n then f x else 0) +
          ∫ y : ℝ, takahashiOpAKernel m n (x - y) * f y) :=
    integral_congr_ae (.of_forall fun x ↦ by
      dsimp only
      rw [zero_sub, shiftedSechKernel_neg_arg, takahashiOpA_eq_add_integral_bdd m n hf_m hf_b x]
      simp [hm])
  have hsplit1 : Integrable (fun x : ℝ ↦
      shiftedSechKernel ζ (0 - x) * (if m = n then f x else 0)) := by
    by_cases hmn : m = n
    · simp only [hmn, ↓reduceIte]
      simpa only [mul_comm] using (hS_int.comp_sub_left 0).bdd_mul hf_m (.of_forall hf_b)
    · simp [hmn]
  have hsplit2 : Integrable (fun x : ℝ ↦
      shiftedSechKernel ζ (0 - x) * ∫ y : ℝ, takahashiOpAKernel m n (x - y) * f y) := by
    have hK_meas : AEStronglyMeasurable (fun x : ℝ ↦
        ∫ y : ℝ, takahashiOpAKernel m n (x - y) * f y) volume :=
      aestronglyMeasurable_kernel_conv (continuous_takahashiOpAKernel m n).aestronglyMeasurable hf_m
    have hK_bdd : ∀ x : ℝ, ‖∫ y : ℝ, takahashiOpAKernel m n (x - y) * f y‖ ≤
        (∫ y : ℝ, ‖takahashiOpAKernel m n y‖) * |C| := fun x ↦ by
      have hi : Integrable (fun y : ℝ ↦ takahashiOpAKernel m n (x - y) * f y) := by
        simpa only [mul_comm] using
          ((integrable_takahashiOpAKernel m n).comp_sub_left x).bdd_mul hf_m (.of_forall hf_b)
      calc ‖∫ y : ℝ, takahashiOpAKernel m n (x - y) * f y‖
          ≤ ∫ y : ℝ, ‖takahashiOpAKernel m n (x - y) * f y‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y : ℝ, ‖takahashiOpAKernel m n (x - y)‖ * |C| :=
            integral_mono hi.norm
              (((integrable_takahashiOpAKernel m n).comp_sub_left x).norm.mul_const |C|)
              fun y ↦ by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_left ((hf_b y).trans (le_abs_self C)) (norm_nonneg _)
        _ = (∫ y : ℝ, ‖takahashiOpAKernel m n y‖) * |C| := by
            rw [integral_mul_const,
              integral_sub_left_eq_self (fun y : ℝ ↦ ‖takahashiOpAKernel m n y‖) volume x]
    simpa only [mul_comm] using (hS_int.comp_sub_left 0).bdd_mul hK_meas (.of_forall hK_bdd)
  rw [hsub0]
  simp_rw [mul_add]
  rw [integral_add hsplit1 hsplit2,
    kernel_conv_assoc_bdd hS_int (integrable_takahashiOpAKernel m n) hf_m hf_b 0]
  have hfirst : (∫ x : ℝ, shiftedSechKernel ζ (0 - x) * (if m = n then f x else 0)) =
      ∫ y : ℝ, (if m = n then shiftedSechKernel ζ (0 - y) else 0) * f y := by
    by_cases hmn : m = n <;> simp [hmn]
  have hi1 : Integrable (fun y : ℝ ↦
      (if m = n then shiftedSechKernel ζ (0 - y) else 0) * f y) := by
    by_cases hmn : m = n
    · simp only [hmn, ↓reduceIte]
      simpa only [mul_comm] using (hS_int.comp_sub_left 0).bdd_mul hf_m (.of_forall hf_b)
    · simp [hmn]
  have hi2 : Integrable (fun y : ℝ ↦
      (∫ x : ℝ, shiftedSechKernel ζ ((0 - y) - x) * takahashiOpAKernel m n x) * f y) := by
    simpa only [mul_comm] using ((integrable_kernel_conv hS_int
      (integrable_takahashiOpAKernel m n)).comp_sub_left 0).bdd_mul hf_m (.of_forall hf_b)
  rw [hfirst, ← integral_add hi1 hi2]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [add_mul])

private lemma integral_shiftedSech_mul_preTBA {T : ℝ} {g η : ℕ → ℝ → ℝ}
    (hPre : SatisfiesPreTBA T g η) {m : ℕ} (hm : 1 ≤ m) {ζ : ℝ} (hζ : |ζ| < 1 / 2)
    (hR_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η n x)⁻¹)) volume)
    {C : ℕ → ℝ} (hC_sum : Summable (fun n : ℕ ↦ if n = 0 then 0 else C n))
    (hR_bdd : ∀ n, 1 ≤ n → ∀ x : ℝ, ‖Real.log (1 + (η n x)⁻¹)‖ ≤ C n) :
    Summable (fun n : ℕ ↦ if n = 0 then 0 else
        ∫ y : ℝ, ((if m = n then shiftedSechKernel ζ (0 - y) else 0) +
          ∫ x : ℝ, shiftedSechKernel ζ ((0 - y) - x) * takahashiOpAKernel m n x) *
          Real.log (1 + (η n y)⁻¹)) ∧
      (∫ x : ℝ, shiftedSechKernel ζ x * (Real.log (1 + η m x) - g m x / T)) =
        ∑' n : ℕ, if n = 0 then 0 else
          ∫ y : ℝ, ((if m = n then shiftedSechKernel ζ (0 - y) else 0) +
            ∫ x : ℝ, shiftedSechKernel ζ ((0 - y) - x) * takahashiOpAKernel m n x) *
            Real.log (1 + (η n y)⁻¹) := by
  let R : ℕ → ℝ → ℝ := fun n x ↦ Real.log (1 + (η n x)⁻¹)
  have hcos := cos_pi_mul_ne_of_abs_lt_half hζ
  have hS_int : Integrable (shiftedSechKernel ζ) := integrable_shiftedSechKernel hcos
  have hC_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ C n := fun n hn ↦ (norm_nonneg (R n 0)).trans (hR_bdd n hn 0)
  have hA_bdd : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, ‖takahashiOpA m n (R n) x‖ ≤ 2 * (m : ℝ) * C n :=
    fun n hn x ↦ (takahashiOpA_norm_le_bdd m n (hC_nn n hn) (hR_meas n hn) (hR_bdd n hn) x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.min_le_left m n) zero_le_two) (hC_nn n hn))
  let F : ℕ → ℝ → ℝ := fun n x ↦
    if n = 0 then 0 else shiftedSechKernel ζ x * takahashiOpA m n (R n) x
  have hF_int : ∀ n : ℕ, Integrable (F n) := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; simp [F]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      simp only [F, hn, ↓reduceIte]
      simpa only [mul_comm] using hS_int.bdd_mul
        (aestronglyMeasurable_takahashiOpA m n (hR_meas n hn1)) (.of_forall (hA_bdd n hn1))
  have hF_sum : Summable (fun n : ℕ ↦ ∫ x : ℝ, ‖F n x‖) := by
    refine (hC_sum.mul_left ((∫ x : ℝ, ‖shiftedSechKernel ζ x‖) * (2 * (m : ℝ)))).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [F]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hFn : Integrable (fun x : ℝ ↦ shiftedSechKernel ζ x * takahashiOpA m n (R n) x) := by
        simpa [F, hn] using hF_int n
      simp only [F, hn, ↓reduceIte]
      calc ∫ x : ℝ, ‖shiftedSechKernel ζ x * takahashiOpA m n (R n) x‖
          ≤ ∫ x : ℝ, ‖shiftedSechKernel ζ x‖ * (2 * (m : ℝ) * C n) :=
            integral_mono hFn.norm (hS_int.norm.mul_const _) fun x ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (hA_bdd n hn1 x) (norm_nonneg _)
        _ = (∫ x : ℝ, ‖shiftedSechKernel ζ x‖) * (2 * (m : ℝ)) * C n := by
            rw [integral_mul_const]; ring
  have hpt : ∀ x : ℝ, shiftedSechKernel ζ x * (Real.log (1 + η m x) - g m x / T) =
      ∑' n : ℕ, F n x := fun x ↦ by
    have hL : Real.log (1 + η m x) - g m x / T =
        ∑' n : ℕ, if n = 0 then 0 else takahashiOpA m n (R n) x :=
      sub_eq_of_eq_add' ((satisfiesPreTBA_iff T g η).mp hPre m hm x)
    have hsum_x : Summable (fun n : ℕ ↦ if n = 0 then 0 else takahashiOpA m n (R n) x) := by
      refine (hC_sum.mul_left (2 * (m : ℝ))).of_norm_bounded fun n ↦ ?_
      by_cases hn : n = 0
      · subst hn; simp
      · simp only [hn, ↓reduceIte]
        exact hA_bdd n (Nat.one_le_iff_ne_zero.mpr hn) x
    rw [hL, ← hsum_x.tsum_mul_left]
    exact tsum_congr fun n ↦ by by_cases hn : n = 0 <;> simp [F, hn]
  have hterm_eq : ∀ n : ℕ, (∫ x : ℝ, F n x) = if n = 0 then 0 else
      ∫ y : ℝ, ((if m = n then shiftedSechKernel ζ (0 - y) else 0) +
        ∫ x : ℝ, shiftedSechKernel ζ ((0 - y) - x) * takahashiOpAKernel m n x) * R n y := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; simp [F]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      simp only [F, hn, ↓reduceIte]
      exact integral_shiftedSech_mul_takahashiOpA hm hζ (hR_meas n hn1) (hR_bdd n hn1)
  have hsum_int : Summable (fun n : ℕ ↦ ∫ x : ℝ, F n x) :=
    hF_sum.of_norm_bounded fun n ↦ norm_integral_le_integral_norm _
  refine ⟨hsum_int.congr hterm_eq, ?_⟩
  rw [integral_congr_ae (.of_forall hpt),
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  exact tsum_congr hterm_eq

/-- General-`k` real-space dual-TBA kernel collapse in the physical `L^∞_x ℓ^1_n` class
(`main.tex:842--872, 906--910, 961--973`). -/
theorem shiftedSech_diff_dualTBA_collapse {T : ℝ} {g η : ℕ → ℝ → ℝ}
    (hPre : SatisfiesPreTBA T g η) {k : ℕ} {α : ℝ} (hlo : (k : ℝ) < α) (hhi : α < (k : ℝ) + 1)
    (hR_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η n x)⁻¹)) volume)
    {C : ℕ → ℝ} (hC_sum : Summable (fun n : ℕ ↦ if n = 0 then 0 else C n))
    (hR_bdd : ∀ n, 1 ≤ n → ∀ x : ℝ, ‖Real.log (1 + (η n x)⁻¹)‖ ≤ C n) :
    (∫ x : ℝ, shiftedSechKernel ((α - (k : ℝ)) / 2) x *
        (Real.log (1 + η (k + 1) x) - g (k + 1) x / T)) -
      (if k = 0 then 0 else ∫ x : ℝ, shiftedSechKernel (((k : ℝ) + 1 - α) / 2) x *
        (Real.log (1 + η k x) - g k x / T)) =
      2 * ∑' n : ℕ, if n = 0 then 0 else
        ∫ x : ℝ, (cauchyKernel ((n : ℝ) + α) x + cauchyKernel ((n : ℝ) - α) x) *
          Real.log (1 + (η n x)⁻¹) := by
  let ζ₁ : ℝ := (α - (k : ℝ)) / 2
  let ζ₂ : ℝ := ((k : ℝ) + 1 - α) / 2
  have hζ₁ : |ζ₁| < 1 / 2 := abs_lt.mpr ⟨by dsimp [ζ₁]; linarith, by dsimp [ζ₁]; linarith⟩
  have hζ₂ : |ζ₂| < 1 / 2 := abs_lt.mpr ⟨by dsimp [ζ₂]; linarith, by dsimp [ζ₂]; linarith⟩
  let R : ℕ → ℝ → ℝ := fun n x ↦ Real.log (1 + (η n x)⁻¹)
  obtain ⟨hsum₁, hEq₁⟩ :=
    integral_shiftedSech_mul_preTBA hPre (by omega : 1 ≤ k + 1) hζ₁ hR_meas hC_sum hR_bdd
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, sub_zero]
    rw [hEq₁, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : n = 0
    · simp [hn]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      simp only [hn, ↓reduceIte]
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [ζ₁, R]
      have hcol := shiftedSechKernel_conv_takahashiOpA_collapse hlo hhi n hn1 (0 - y)
      have h0n : (0 : ℕ) ≠ n := by omega
      have hker0 : ∀ x : ℝ, takahashiOpAKernel 0 n x = 0 := fun x ↦ by simp [takahashiOpAKernel_def]
      simp only [h0n, ↓reduceIte, hker0, mul_zero, integral_zero, add_zero, sub_zero, zero_sub,
        cauchyKernel_neg] at hcol
      rw [zero_sub y, hcol, mul_assoc]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    obtain ⟨hsum₂, hEq₂⟩ :=
      integral_shiftedSech_mul_preTBA hPre hk1 hζ₂ hR_meas hC_sum hR_bdd
    simp only [hk, ↓reduceIte]
    rw [hEq₁, hEq₂, ← hsum₁.tsum_sub hsum₂, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : n = 0
    · simp [hn]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      simp only [hn, ↓reduceIte]
      rw [← integral_sub
          (integrable_shiftedSech_takahashiOpA_kernel_mul (k + 1) n hζ₁ (hR_meas n hn1)
            (hR_bdd n hn1))
          (integrable_shiftedSech_takahashiOpA_kernel_mul k n hζ₂ (hR_meas n hn1)
            (hR_bdd n hn1)),
        ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [ζ₁, ζ₂, R]
      have hcol := shiftedSechKernel_conv_takahashiOpA_collapse hlo hhi n hn1 (0 - y)
      rw [← sub_mul, hcol, zero_sub, cauchyKernel_neg, cauchyKernel_neg, mul_assoc]

/-- General-`k` alternating Tower-3 real-space dual-TBA collapse (`2 ≤ k`, `k < α < k + 1`),
proved by telescoping `shiftedSech_diff_dualTBA_collapse` (`main.tex:903 → 910, 970 → 972`). -/
theorem shiftedSech_alternating_dualTBA_collapse {T : ℝ} {g η : ℕ → ℝ → ℝ}
    (hPre : SatisfiesPreTBA T g η) {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hlo : (k : ℝ) < α)
    (hhi : α < (k : ℝ) + 1)
    (hR_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η n x)⁻¹)) volume)
    {C : ℕ → ℝ} (hC_sum : Summable (fun n : ℕ ↦ if n = 0 then 0 else C n))
    (hR_bdd : ∀ n, 1 ≤ n → ∀ x : ℝ, ‖Real.log (1 + (η n x)⁻¹)‖ ≤ C n) :
    (∫ x : ℝ, shiftedSechKernel (((k : ℝ) + 1 - α) / 2) x *
        (Real.log (1 + η k x) - g k x / T)) +
      (∫ x : ℝ, shiftedSechKernel ((α - (k : ℝ)) / 2) x *
        (Real.log (1 + η (k - 1) x) - g (k - 1) x / T)) =
      (2 * ∑' n : ℕ, if n = 0 then 0 else
        ∫ x : ℝ, (cauchyKernel ((n : ℝ) + (2 * (k : ℝ) - α)) x +
          cauchyKernel ((n : ℝ) - (2 * (k : ℝ) - α)) x) * Real.log (1 + (η n x)⁻¹)) +
      4 * ∑ r ∈ Finset.Ico 1 k, ∑' n : ℕ, if n = 0 then 0 else
        ∫ x : ℝ, (cauchyKernel ((n : ℝ) + tower3AltParam k α r) x +
          cauchyKernel ((n : ℝ) - tower3AltParam k α r) x) * Real.log (1 + (η n x)⁻¹) := by
  let L : ℕ → ℝ → ℝ := fun m x ↦ Real.log (1 + η m x) - g m x / T
  let R : ℕ → ℝ → ℝ := fun n x ↦ Real.log (1 + (η n x)⁻¹)
  let ζ₁ : ℝ := (α - (k : ℝ)) / 2
  let ζ₂ : ℝ := ((k : ℝ) + 1 - α) / 2
  let A : ℕ → ℝ := fun m ↦ if m = 0 then 0 else
    if Even (k - m) then ∫ x : ℝ, shiftedSechKernel ζ₂ x * L m x
    else ∫ x : ℝ, shiftedSechKernel ζ₁ x * L m x
  have hstep : ∀ r : ℕ, r < k → A (k - r) - A (k - r - 1) = 2 * ∑' n : ℕ, if n = 0 then 0 else
      ∫ x : ℝ, (cauchyKernel ((n : ℝ) + tower3AltParam k α r) x +
        cauchyKernel ((n : ℝ) - tower3AltParam k α r) x) * R n x := fun r hr ↦ by
    have hsucc : (k - r - 1) + 1 = k - r := by omega
    have hcast : ((k - r - 1 : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k - r), Nat.cast_sub hr.le, Nat.cast_one]
    have hr0 : k - r ≠ 0 := by omega
    have he1 : k - (k - r) = r := by omega
    have he2 : k - (k - r - 1) = r + 1 := by omega
    dsimp only [tower3AltParam]
    by_cases he : Even r
    · have ho : ¬ Even (r + 1) := Nat.not_even_iff_odd.mpr he.add_one
      have hlo' : ((k - r - 1 : ℕ) : ℝ) < 2 * (k : ℝ) - (r : ℝ) - α := by rw [hcast]; linarith
      have hhi' : 2 * (k : ℝ) - (r : ℝ) - α < ((k - r - 1 : ℕ) : ℝ) + 1 := by
        rw [hcast]; linarith
      have hcol := shiftedSech_diff_dualTBA_collapse hPre hlo' hhi' hR_meas hC_sum hR_bdd
      rw [hsucc, show (2 * (k : ℝ) - (r : ℝ) - α - ((k - r - 1 : ℕ) : ℝ)) / 2 = ζ₂ by
          rw [hcast]; dsimp [ζ₂]; ring,
        show (((k - r - 1 : ℕ) : ℝ) + 1 - (2 * (k : ℝ) - (r : ℝ) - α)) / 2 = ζ₁ by
          rw [hcast]; dsimp [ζ₁]; ring] at hcol
      simp only [he, ↓reduceIte]
      rw [← hcol]; dsimp only [A]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr0, he1, ite_eq_left_iff.mpr fun h ↦ absurd he h]
      by_cases hk0 : k - r - 1 = 0 <;> simp [hk0, he2, ho, L]
    · have he2_ev : Even (r + 1) := Nat.even_add_one.mpr he
      have hlo' : ((k - r - 1 : ℕ) : ℝ) < α - ((r : ℝ) + 1) := by rw [hcast]; linarith
      have hhi' : α - ((r : ℝ) + 1) < ((k - r - 1 : ℕ) : ℝ) + 1 := by rw [hcast]; linarith
      have hcol := shiftedSech_diff_dualTBA_collapse hPre hlo' hhi' hR_meas hC_sum hR_bdd
      rw [hsucc, show (α - ((r : ℝ) + 1) - ((k - r - 1 : ℕ) : ℝ)) / 2 = ζ₁ by
          rw [hcast]; dsimp [ζ₁]; ring,
        show (((k - r - 1 : ℕ) : ℝ) + 1 - (α - ((r : ℝ) + 1))) / 2 = ζ₂ by
          rw [hcast]; dsimp [ζ₂]; ring] at hcol
      simp only [he, ↓reduceIte]
      rw [← hcol]; dsimp only [A]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr0, he1, ite_eq_right_iff.mpr fun h ↦ absurd h he]
      by_cases hk0 : k - r - 1 = 0 <;> simp [hk0, he2, he2_ev, L]
  have h0 := hstep 0 (by omega)
  simp only [tower3AltParam, show Even (0 : ℕ) by decide, ↓reduceIte, Nat.cast_zero, sub_zero,
    Nat.sub_zero] at h0
  have hind : ∀ s : ℕ, 1 ≤ s → s ≤ k →
      ∑ r ∈ Finset.Ico 1 s, (A (k - r) - A (k - r - 1)) = A (k - 1) - A (k - s) := by
    intro s hs1 hsk
    induction s, hs1 using Nat.le_induction with
    | base => simp
    | succ s hs1 ih =>
      rw [Finset.sum_Ico_succ_top hs1, ih (by omega), show k - s - 1 = k - (s + 1) by omega]
      ring
  have hico : (∑ r ∈ Finset.Ico 1 k, (A (k - r) - A (k - r - 1))) = A (k - 1) := by
    rw [hind k (by omega) le_rfl, Nat.sub_self, show A 0 = 0 by simp [A], sub_zero]
  have hsum_eq : (∑ r ∈ Finset.Ico 1 k, ∑' n : ℕ, if n = 0 then 0 else
        ∫ x : ℝ, (cauchyKernel ((n : ℝ) + tower3AltParam k α r) x +
          cauchyKernel ((n : ℝ) - tower3AltParam k α r) x) * R n x) =
      (1 / 2 : ℝ) * A (k - 1) := by
    rw [← hico, Finset.sum_congr rfl fun r hr ↦ hstep r (Finset.mem_Ico.mp hr).2,
      ← Finset.mul_sum]; ring
  have hAk : A k = ∫ x : ℝ, shiftedSechKernel ζ₂ x * L k x := by
    dsimp [A]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), Nat.sub_self]
    simp [show Even (0 : ℕ) by decide]
  have hAk1 : A (k - 1) = ∫ x : ℝ, shiftedSechKernel ζ₁ x * L (k - 1) x := by
    dsimp [A]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      show k - (k - 1) = 1 by omega, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
  rw [← hAk, ← hAk1, hsum_eq, ← h0]; ring

end Papers.arxiv_2508_19330

end

end

