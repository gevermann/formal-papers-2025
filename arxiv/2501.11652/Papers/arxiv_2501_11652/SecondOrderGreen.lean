module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alberto Cabada and Paula Cambeses-Franco, "Reflection equation with piecewise constant
   arguments", arXiv:2501.11652 (v2), https://arxiv.org/abs/2501.11652. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Papers.arxiv_2501_11652.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Second-Order and Reflection Periodic Green's Functions

This module formalizes the second-order periodic Green's function `G_m` for
`v'' + m^2 v = f` on `[-T, T]` and the explicit four-quadrant definition,
symmetries, uniform bounds, continuity, and measurability of the first-order reflection periodic
Green's function `\overline{G}_m` for `v'(t) + m v(-t) = h(t)` with
`v(T) = v(-T)`.

## Main declarations

- `Papers.arxiv_2501_11652.nonEigenvalue_iff_ne_zero_and_sin_ne_zero`: characterization of
  `m ≠ k π / T` (`k ∈ ℤ`) as `m ≠ 0 ∧ sin (m * T) ≠ 0`.
- `Papers.arxiv_2501_11652.secondOrderGreen` and properties (`secondOrderGreen_symm`,
  `secondOrderGreen_neg`, derivatives, second-order ODE, periodicity).
- `Papers.arxiv_2501_11652.reflGreenLower`, `reflGreenUpper`, `reflGreen`: the first-order
  reflection periodic Green's function `\overline{G}_m` and its repaired four-quadrant formulas.
- `Papers.arxiv_2501_11652.reflGreen_formulag_discrepancy`: counterexample documenting the
  extra factor `m` and overlapping third-branch guard in Eq. (5.4).
- `Papers.arxiv_2501_11652.reflGreen_swap_neg`, `reflGreen_neg_param`, `abs_reflGreen_le`,
  `measurable_reflGreen`, `reflGreen_period_fst`, `reflGreen_period_snd`,
  `continuous_reflGreenLower`, `continuous_reflGreenUpper`.

## Source correspondence

Formalized from `arXiv:2501.11652v2` (`Artigo-reflection-piecewise-periodico-v2.tex`),
Section 5.1 (compiled lines 1098–1199): Remark 5.1, Proposition 5.2,
Proposition 5.3, and Eq. (5.4).

## Formalization Notes

In Eq. (5.4) (line 1188), the prefactor is printed as `1/(2m sin(mT))` instead of
`1/(2 sin(mT))`, and the third branch guard is printed as `|-t| > s` instead of `s < -|t|`.
Formalized in `reflGreen` and documented by `reflGreen_formulag_discrepancy`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2501_11652

/-! ### Non-eigenvalue characterization -/

/-- For `0 < T`, the non-eigenvalue condition `∀ k : ℤ, m ≠ k * π / T` is equivalent to
`m ≠ 0 ∧ Real.sin (m * T) ≠ 0`. -/
theorem nonEigenvalue_iff_ne_zero_and_sin_ne_zero {T m : ℝ} (hT : 0 < T) :
    (∀ k : ℤ, m ≠ k * Real.pi / T) ↔ m ≠ 0 ∧ Real.sin (m * T) ≠ 0 := by
  have hTne : T ≠ 0 := hT.ne'
  refine ⟨fun h ↦ ⟨by simpa using h 0, ?_⟩, fun ⟨_, hs⟩ k hk ↦ hs ?_⟩
  · rw [Real.sin_ne_zero_iff]; intro k hk; apply h k; field_simp [hTne]; linarith
  · rw [Real.sin_eq_zero_iff]; exact ⟨k, by rw [hk]; field_simp [hTne]⟩

/-! ### Second-order periodic Green's function `G_m` -/

/-- The second-order periodic Green's function for `v'' + m^2 v = f` on `[-T, T]`, defined by
`G_m(t, s) = cos (m * (T - |t - s|)) / (2 * m * sin (m * T))`. -/
@[expose] noncomputable def secondOrderGreen (T m t s : ℝ) : ℝ :=
  Real.cos (m * (T - |t - s|)) / (2 * m * Real.sin (m * T))

/-- Definitional unfolding of `secondOrderGreen`. -/
theorem secondOrderGreen_def (T m t s : ℝ) :
    secondOrderGreen T m t s = Real.cos (m * (T - |t - s|)) / (2 * m * Real.sin (m * T)) := rfl

/-- Piecewise expression of `secondOrderGreen` for `s ≤ t`. -/
theorem secondOrderGreen_eq_of_le {T m t s : ℝ} (hst : s ≤ t) :
    secondOrderGreen T m t s = Real.cos (m * (T + s - t)) / (2 * m * Real.sin (m * T)) := by
  rw [secondOrderGreen_def, abs_of_nonneg (sub_nonneg.mpr hst)]; congr 2; ring

/-- Piecewise expression of `secondOrderGreen` for `t ≤ s`. -/
theorem secondOrderGreen_eq_of_ge {T m t s : ℝ} (hts : t ≤ s) :
    secondOrderGreen T m t s = Real.cos (m * (T - s + t)) / (2 * m * Real.sin (m * T)) := by
  rw [secondOrderGreen_def, abs_of_nonpos (sub_nonpos.mpr hts)]; congr 2; ring

/-- Symmetry of the second-order Green's function: `G_m(t, s) = G_m(s, t)`. -/
theorem secondOrderGreen_symm (T m t s : ℝ) :
    secondOrderGreen T m t s = secondOrderGreen T m s t := by
  simp only [secondOrderGreen_def, abs_sub_comm]

/-- Reflection invariance of the second-order Green's function: `G_m(-t, -s) = G_m(t, s)`. -/
@[simp]
theorem secondOrderGreen_neg (T m t s : ℝ) :
    secondOrderGreen T m (-t) (-s) = secondOrderGreen T m t s := by
  simp only [secondOrderGreen_def, neg_sub_neg, abs_sub_comm]

private lemma hasDerivAt_secondOrderGreen_fst_of_lt {T m t s : ℝ} (hm : m ≠ 0) (hst : s < t) :
    HasDerivAt (fun x ↦ secondOrderGreen T m x s)
      (Real.sin (m * (T + s - t)) / (2 * Real.sin (m * T))) t := by
  have h1 : HasDerivAt (fun x ↦ m * (T + s - x)) (-m) t := by
    simpa using ((hasDerivAt_id t).const_sub (T + s)).const_mul m
  have hd : HasDerivAt (fun x ↦ Real.cos (m * (T + s - x)) / (2 * m * Real.sin (m * T)))
      (Real.sin (m * (T + s - t)) / (2 * Real.sin (m * T))) t :=
    (((Real.hasDerivAt_cos _).comp t h1).div_const _).congr_deriv (by field_simp [hm])
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hst] with x hx; exact secondOrderGreen_eq_of_le hx.le

private lemma hasDerivAt_secondOrderGreen_fst_of_gt {T m t s : ℝ} (hm : m ≠ 0) (hts : t < s) :
    HasDerivAt (fun x ↦ secondOrderGreen T m x s)
      (-Real.sin (m * (T - s + t)) / (2 * Real.sin (m * T))) t := by
  have h1 : HasDerivAt (fun x ↦ m * (T - s + x)) m t := by
    simpa using ((hasDerivAt_id t).const_add (T - s)).const_mul m
  have hd : HasDerivAt (fun x ↦ Real.cos (m * (T - s + x)) / (2 * m * Real.sin (m * T)))
      (-Real.sin (m * (T - s + t)) / (2 * Real.sin (m * T))) t :=
    (((Real.hasDerivAt_cos _).comp t h1).div_const _).congr_deriv (by field_simp [hm])
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hts] with x hx; exact secondOrderGreen_eq_of_ge hx.le

/-- Explicit derivative of `t ↦ secondOrderGreen T m t s` for `t ≠ s`. -/
theorem hasDerivAt_secondOrderGreen_fst {T m t s : ℝ} (hm : m ≠ 0) (hne : t ≠ s) :
    HasDerivAt (fun x ↦ secondOrderGreen T m x s)
      (if s < t then Real.sin (m * (T + s - t)) / (2 * Real.sin (m * T))
        else -Real.sin (m * (T - s + t)) / (2 * Real.sin (m * T))) t := by
  rcases lt_or_gt_of_ne hne with hts | hst
  · rw [ite_eq_right (not_lt.mpr hts.le)]
    exact hasDerivAt_secondOrderGreen_fst_of_gt hm hts
  · rw [ite_eq_left hst]
    exact hasDerivAt_secondOrderGreen_fst_of_lt hm hst

/-- Explicit derivative of `s ↦ secondOrderGreen T m t s` for `t ≠ s`. -/
theorem hasDerivAt_secondOrderGreen_snd {T m t s : ℝ} (hm : m ≠ 0) (hne : t ≠ s) :
    HasDerivAt (secondOrderGreen T m t)
      (if s < t then -Real.sin (m * (T + s - t)) / (2 * Real.sin (m * T))
        else Real.sin (m * (T - s + t)) / (2 * Real.sin (m * T))) s := by
  have heq : secondOrderGreen T m t = fun y ↦ secondOrderGreen T m y t := by
    ext y; exact secondOrderGreen_symm T m t y
  rw [heq]
  rcases lt_or_gt_of_ne hne with hts | hst
  · rw [ite_eq_right (not_lt.mpr hts.le)]
    exact (hasDerivAt_secondOrderGreen_fst_of_lt (T := T) (s := t) hm hts).congr_deriv
      (by congr 2; ring)
  · rw [ite_eq_left hst]
    exact (hasDerivAt_secondOrderGreen_fst_of_gt (T := T) (s := t) hm hst).congr_deriv
      (by congr 3; ring)

/-- Cross-variable derivative symmetry: `∂_t G_m(t, s) = ∂_s G_m(s, t)` for `t ≠ s`. -/
theorem deriv_fst_secondOrderGreen_eq_deriv_snd_swap {T m t s : ℝ} (hm : m ≠ 0) (hne : t ≠ s) :
    deriv (fun x ↦ secondOrderGreen T m x s) t = deriv (secondOrderGreen T m s) t := by
  rw [(hasDerivAt_secondOrderGreen_fst hm hne).deriv,
    (hasDerivAt_secondOrderGreen_snd hm hne.symm).deriv]
  rcases lt_or_gt_of_ne hne with hts | hst
  · simp [not_lt.mpr hts.le, hts, show T - s + t = T + t - s by ring]
  · simp [hst, not_lt.mpr hst.le, show T + s - t = T - t + s by ring]

/-- Reflection antisymmetry of the derivative: `∂_t G_m(t, s) = -∂_t G_m(-t, -s)` for `t ≠ s`. -/
theorem deriv_fst_secondOrderGreen_neg {T m t s : ℝ} (hm : m ≠ 0) (hne : t ≠ s) :
    deriv (fun x ↦ secondOrderGreen T m x s) t =
      -deriv (fun x ↦ secondOrderGreen T m x (-s)) (-t) := by
  have hne' : -t ≠ -s := fun h ↦ hne (neg_inj.mp h)
  rw [(hasDerivAt_secondOrderGreen_fst hm hne).deriv,
    (hasDerivAt_secondOrderGreen_fst hm hne').deriv]
  rcases lt_or_gt_of_ne hne with hts | hst
  · simp [not_lt.mpr hts.le, neg_lt_neg hts, show T + -s - -t = T - s + t by ring]; ring
  · simp [hst, not_lt.mpr (neg_lt_neg hst).le, show T + s + -t = T + s - t by ring]; ring

/-- Opposite-sign partial derivatives: `∂_t G_m(t, s) = -∂_s G_m(t, s)` for `t ≠ s`. -/
theorem deriv_fst_secondOrderGreen_eq_neg_deriv_snd {T m t s : ℝ} (hm : m ≠ 0) (hne : t ≠ s) :
    deriv (fun x ↦ secondOrderGreen T m x s) t = -deriv (secondOrderGreen T m t) s := by
  rw [(hasDerivAt_secondOrderGreen_fst hm hne).deriv,
    (hasDerivAt_secondOrderGreen_snd hm hne).deriv]
  split_ifs <;> ring

/-- Second-order ODE off the diagonal: `∂_t^2 G_m(t, s) = -m^2 * G_m(t, s)` for `t ≠ s`. -/
theorem hasDerivAt_deriv_secondOrderGreen_fst {T m t s : ℝ} (hm : m ≠ 0) (hne : t ≠ s) :
    HasDerivAt (fun x ↦ deriv (fun u ↦ secondOrderGreen T m u s) x)
      (-(m ^ 2) * secondOrderGreen T m t s) t := by
  rcases lt_or_gt_of_ne hne with hts | hst
  · have h1 : HasDerivAt (fun x ↦ m * (T - s + x)) m t := by
      simpa using ((hasDerivAt_id t).const_add (T - s)).const_mul m
    have hd : HasDerivAt (fun x ↦ -Real.sin (m * (T - s + x)) / (2 * Real.sin (m * T)))
        (-(m ^ 2) * secondOrderGreen T m t s) t := by
      refine (((Real.hasDerivAt_sin _).comp t h1).neg.div_const _).congr_deriv ?_
      rw [secondOrderGreen_eq_of_ge hts.le]; field_simp [hm]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hts] with x hx
    exact (hasDerivAt_secondOrderGreen_fst_of_gt hm hx).deriv
  · have h1 : HasDerivAt (fun x ↦ m * (T + s - x)) (-m) t := by
      simpa using ((hasDerivAt_id t).const_sub (T + s)).const_mul m
    have hd : HasDerivAt (fun x ↦ Real.sin (m * (T + s - x)) / (2 * Real.sin (m * T)))
        (-(m ^ 2) * secondOrderGreen T m t s) t := by
      refine (((Real.hasDerivAt_sin _).comp t h1).div_const _).congr_deriv ?_
      rw [secondOrderGreen_eq_of_le hst.le]; field_simp [hm]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hst] with x hx
    exact (hasDerivAt_secondOrderGreen_fst_of_lt hm hx).deriv

/-- Periodic boundary condition for `G_m`: `G_m(T, s) = G_m(-T, s)` for `s ∈ [-T, T]`. -/
theorem secondOrderGreen_period_fst {T m s : ℝ} (hs : s ∈ Icc (-T) T) :
    secondOrderGreen T m T s = secondOrderGreen T m (-T) s := by
  rw [secondOrderGreen_eq_of_le hs.2, secondOrderGreen_eq_of_ge hs.1,
    show T + s - T = s by ring, show T - s + -T = -s by ring, mul_neg, Real.cos_neg]

/-- Periodic derivative boundary condition for `G_m`: `∂_t G_m(T, s) = ∂_t G_m(-T, s)` for
`s ∈ (-T, T)`. -/
theorem deriv_fst_secondOrderGreen_period {T m s : ℝ} (hm : m ≠ 0) (hs : s ∈ Ioo (-T) T) :
    deriv (fun x ↦ secondOrderGreen T m x s) T =
      deriv (fun x ↦ secondOrderGreen T m x s) (-T) := by
  rw [(hasDerivAt_secondOrderGreen_fst_of_lt hm hs.2).deriv,
    (hasDerivAt_secondOrderGreen_fst_of_gt hm hs.1).deriv,
    show m * (T + s - T) = m * s by ring, show m * (T - s + -T) = -(m * s) by ring,
    Real.sin_neg, neg_neg]

private lemma uniqueDiffWithinAt_sdiff_singleton_left {a b x y : ℝ} (hab : a < b)
    (hx : x ∈ Icc a b) (hxy : x ≠ y) : UniqueDiffWithinAt ℝ (Icc a b \ {y}) x := by
  have h1 : Icc a b \ {y} ∈ 𝓝[Icc a b] x :=
    Filter.mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hxy))) fun z hz ↦ ⟨hz.1, hz.2⟩
  exact (uniqueDiffOn_Icc hab x hx).mono_nhds (by rwa [nhdsWithin_le_iff])

private lemma derivWithin_sdiff_eq_deriv {a b s t : ℝ} (hab : a < b) (ht : t ∈ Icc a b \ {s})
    {f : ℝ → ℝ} {df : ℝ} (hd : HasDerivAt f df t) :
    derivWithin f (Icc a b \ {s}) t = deriv f t := by
  rw [(hd.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_sdiff_singleton_left hab ht.1 ht.2),
    hd.deriv]

/-- The second-order periodic Green's function `secondOrderGreen T m` satisfies the axiomatic
Green's function predicate `IsGreenFunctionOn` on `[-T, T]` for `v'' + m^2 v = 0` with periodic
boundary conditions `v(-T) - v(T) = 0`, `v'(-T) - v'(T) = 0`. -/
theorem isGreenFunctionOn_secondOrderGreen {T m : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) :
    IsGreenFunctionOn 2 ![fun _ ↦ 0, fun _ ↦ m ^ 2]
      ![![1, 0], ![0, 1]] ![![-1, 0], ![0, -1]] (-T) T (secondOrderGreen T m) := by
  obtain ⟨hm_ne, hsin⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have hab : -T < T := by linarith
  let J := Icc (-T) T
  let L : ℝ → ℝ → ℝ := fun t s ↦ Real.cos (m * (T + s - t)) / (2 * m * Real.sin (m * T))
  let U : ℝ → ℝ → ℝ := fun t s ↦ Real.cos (m * (T - s + t)) / (2 * m * Real.sin (m * T))
  have hL_cd : ContDiff ℝ 2 (Function.uncurry L) := by
    simp only [L]; fun_prop
  have hU_cd : ContDiff ℝ 2 (Function.uncurry U) := by
    simp only [U]; fun_prop
  refine ⟨by norm_num, fun _ ↦ ?_, ?_, fun s hs ↦ ?_, fun t ht ↦ ?_⟩
  · rw [show ((2 - 2 : ℕ) : WithTop ℕ∞) = 0 by simp, contDiffOn_zero]
    exact Continuous.continuousOn (by
      change Continuous (fun p : ℝ × ℝ ↦ secondOrderGreen T m p.1 p.2)
      simp only [secondOrderGreen]; fun_prop)
  · rintro ⟨t, s⟩ ⟨_, hne⟩
    rcases lt_or_gt_of_ne hne with hts | hst
    · refine ((hU_cd.contDiffAt).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [(isOpen_lt continuous_fst continuous_snd).mem_nhds hts] with q hq
      exact secondOrderGreen_eq_of_ge hq.le
    · refine ((hL_cd.contDiffAt).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [(isOpen_lt continuous_snd continuous_fst).mem_nhds hst] with q hq
      exact secondOrderGreen_eq_of_le hq.le
  · refine ⟨fun t ht ↦ ?_, fun i ↦ ?_⟩
    · have h2 : iteratedDerivWithin 2 (fun τ ↦ secondOrderGreen T m τ s) (J \ {s}) t =
          -(m ^ 2) * secondOrderGreen T m t s := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
        have heq : EqOn (derivWithin (fun τ ↦ secondOrderGreen T m τ s) (J \ {s}))
            (fun u ↦ deriv (fun τ ↦ secondOrderGreen T m τ s) u) (J \ {s}) := fun u hu ↦
          derivWithin_sdiff_eq_deriv hab hu (hasDerivAt_secondOrderGreen_fst hm_ne hu.2)
        have hd_within : HasDerivWithinAt
            (derivWithin (fun τ ↦ secondOrderGreen T m τ s) (J \ {s}))
            (-(m ^ 2) * secondOrderGreen T m t s) (J \ {s}) t :=
          (hasDerivAt_deriv_secondOrderGreen_fst hm_ne ht.2).hasDerivWithinAt.congr heq (heq ht)
        exact hd_within.derivWithin (uniqueDiffWithinAt_sdiff_singleton_left hab ht.1 ht.2)
      have h0 : iteratedDerivWithin 0 (fun τ ↦ secondOrderGreen T m τ s) (J \ {s}) t =
          secondOrderGreen T m t s := rfl
      rw [Fin.sum_univ_two]
      change iteratedDerivWithin 2 (fun τ ↦ secondOrderGreen T m τ s) (J \ {s}) t +
          ((0 : ℝ) * iteratedDerivWithin 1 (fun τ ↦ secondOrderGreen T m τ s) (J \ {s}) t +
          m ^ 2 * iteratedDerivWithin 0 (fun τ ↦ secondOrderGreen T m τ s) (J \ {s}) t) = 0
      rw [h2, h0]; ring
    · have ha : (-T : ℝ) ∈ J \ {s} := ⟨left_mem_Icc.mpr hab.le, hs.1.ne⟩
      have hb : T ∈ J \ {s} := ⟨right_mem_Icc.mpr hab.le, hs.2.ne'⟩
      have h0a : iteratedDerivWithin 0 (fun τ ↦ secondOrderGreen T m τ s) (J \ {s}) (-T) =
          secondOrderGreen T m (-T) s := rfl
      have h0b : iteratedDerivWithin 0 (fun τ ↦ secondOrderGreen T m τ s) (J \ {s}) T =
          secondOrderGreen T m T s := rfl
      have h1a : iteratedDerivWithin 1 (fun τ ↦ secondOrderGreen T m τ s) (J \ {s}) (-T) =
          deriv (fun τ ↦ secondOrderGreen T m τ s) (-T) := by
        rw [iteratedDerivWithin_one]
        exact derivWithin_sdiff_eq_deriv hab ha (hasDerivAt_secondOrderGreen_fst hm_ne ha.2)
      have h1b : iteratedDerivWithin 1 (fun τ ↦ secondOrderGreen T m τ s) (J \ {s}) T =
          deriv (fun τ ↦ secondOrderGreen T m τ s) T := by
        rw [iteratedDerivWithin_one]
        exact derivWithin_sdiff_eq_deriv hab hb (hasDerivAt_secondOrderGreen_fst hm_ne hb.2)
      rw [Fin.sum_univ_two]; fin_cases i
      · change (1 : ℝ) * iteratedDerivWithin 0 (fun τ ↦ secondOrderGreen T m τ s) (J \ {s}) (-T) +
            (-1 : ℝ) * iteratedDerivWithin 0 (fun τ ↦ secondOrderGreen T m τ s) (J \ {s}) T +
            ((0 : ℝ) * iteratedDerivWithin 1 (fun τ ↦ secondOrderGreen T m τ s) (J \ {s}) (-T) +
            (0 : ℝ) * iteratedDerivWithin 1 (fun τ ↦ secondOrderGreen T m τ s) (J \ {s}) T) = 0
        rw [h0a, h0b, secondOrderGreen_period_fst (Ioo_subset_Icc_self hs)]; ring
      · change (0 : ℝ) * iteratedDerivWithin 0 (fun τ ↦ secondOrderGreen T m τ s) (J \ {s}) (-T) +
            (0 : ℝ) * iteratedDerivWithin 0 (fun τ ↦ secondOrderGreen T m τ s) (J \ {s}) T +
            ((1 : ℝ) * iteratedDerivWithin 1 (fun τ ↦ secondOrderGreen T m τ s) (J \ {s}) (-T) +
            (-1 : ℝ) * iteratedDerivWithin 1 (fun τ ↦ secondOrderGreen T m τ s) (J \ {s}) T) = 0
        rw [h1a, h1b, deriv_fst_secondOrderGreen_period hm_ne hs]; ring
  · refine ⟨-Real.sin (m * T) / (2 * Real.sin (m * T)),
      Real.sin (m * T) / (2 * Real.sin (m * T)), ?_, ?_, ?_, ?_, ?_⟩
    · have hcont : Continuous (fun τ ↦ -Real.sin (m * (T - t + τ)) / (2 * Real.sin (m * T))) :=
        by fun_prop
      have hlim := (hcont.continuousAt (x := t)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio t))
      rw [show T - t + t = T by ring] at hlim
      refine hlim.congr' ?_
      filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds ht.1))] with τ hτ
      have hτ_oo : τ ∈ Ioo (-T) t := ⟨hτ.2, hτ.1⟩
      rw [iteratedDerivWithin_one,
        (hasDerivAt_secondOrderGreen_fst_of_gt hm_ne hτ_oo.2).hasDerivWithinAt.derivWithin
          (isOpen_Ioo.uniqueDiffOn τ hτ_oo)]
    · have hcont : Continuous (fun τ ↦ Real.sin (m * (T + t - τ)) / (2 * Real.sin (m * T))) :=
        by fun_prop
      have hlim := (hcont.continuousAt (x := t)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi t))
      rw [show T + t - t = T by ring] at hlim
      refine hlim.congr' ?_
      filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds ht.2))] with τ hτ
      have hτ_oo : τ ∈ Ioo t T := ⟨hτ.1, hτ.2⟩
      rw [iteratedDerivWithin_one,
        (hasDerivAt_secondOrderGreen_fst_of_lt hm_ne hτ_oo.1).hasDerivWithinAt.derivWithin
          (isOpen_Ioo.uniqueDiffOn τ hτ_oo)]
    · have hcont : Continuous (fun s ↦ -Real.sin (m * (T - s + t)) / (2 * Real.sin (m * T))) :=
        by fun_prop
      have hlim := (hcont.continuousAt (x := t)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi t))
      rw [show T - t + t = T by ring] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
      rw [iteratedDerivWithin_one,
        (hasDerivAt_secondOrderGreen_fst_of_gt hm_ne hs).hasDerivWithinAt.derivWithin
          (isOpen_Ioo.uniqueDiffOn t ⟨ht.1, hs⟩)]
    · have hcont : Continuous (fun s ↦ Real.sin (m * (T + s - t)) / (2 * Real.sin (m * T))) :=
        by fun_prop
      have hlim := (hcont.continuousAt (x := t)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio t))
      rw [show T + t - t = T by ring] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
      rw [iteratedDerivWithin_one,
        (hasDerivAt_secondOrderGreen_fst_of_lt hm_ne hs).hasDerivWithinAt.derivWithin
          (isOpen_Ioo.uniqueDiffOn t ⟨hs, ht.2⟩)]
    · field_simp [hsin]; ring

/-! ### First-order reflection periodic Green's function `\overline{G}_m` -/

/-- Lower branch (`s < t`) of the reflection periodic Green's function `\overline{G}_m`. -/
@[expose] noncomputable def reflGreenLower (T m t s : ℝ) : ℝ :=
  (Real.cos (m * (T - |t + s|)) + Real.sin (m * (T + s - t))) / (2 * Real.sin (m * T))

/-- Upper branch (`t < s`) of the reflection periodic Green's function `\overline{G}_m`. -/
@[expose] noncomputable def reflGreenUpper (T m t s : ℝ) : ℝ :=
  (Real.cos (m * (T - |t + s|)) - Real.sin (m * (T - s + t))) / (2 * Real.sin (m * T))

/-- First-order reflection periodic Green's function `\overline{G}_m` for
`v'(t) + m * v(-t) = h(t)`, `v(T) = v(-T)`. -/
@[expose] noncomputable def reflGreen (T m t s : ℝ) : ℝ :=
  if s < t then reflGreenLower T m t s else reflGreenUpper T m t s

/-- Definitional unfolding of `reflGreenLower`. -/
theorem reflGreenLower_def (T m t s : ℝ) :
    reflGreenLower T m t s =
      (Real.cos (m * (T - |t + s|)) + Real.sin (m * (T + s - t))) / (2 * Real.sin (m * T)) := rfl

/-- Definitional unfolding of `reflGreenUpper`. -/
theorem reflGreenUpper_def (T m t s : ℝ) :
    reflGreenUpper T m t s =
      (Real.cos (m * (T - |t + s|)) - Real.sin (m * (T - s + t))) / (2 * Real.sin (m * T)) := rfl

/-- Definitional unfolding of `reflGreen`. -/
theorem reflGreen_def (T m t s : ℝ) :
    reflGreen T m t s = if s < t then reflGreenLower T m t s else reflGreenUpper T m t s := rfl

@[simp]
theorem reflGreen_of_lt {T m t s : ℝ} (hst : s < t) :
    reflGreen T m t s = reflGreenLower T m t s := ite_eq_left hst

@[simp]
theorem reflGreen_of_le {T m t s : ℝ} (hts : t ≤ s) :
    reflGreen T m t s = reflGreenUpper T m t s := ite_eq_right (not_lt.mpr hts)

/-- Relation between the reflection Green's function `\overline{G}_m` and the second-order
Green's function `G_m`: `\overline{G}_m(t, s) = m * G_m(t, -s) - ∂_s G_m(t, s)` for `s ≠ t`. -/
theorem reflGreen_eq_secondOrderGreen_sub_deriv_snd {T m t s : ℝ}
    (hm : m ≠ 0) (hne : s ≠ t) :
    reflGreen T m t s = m * secondOrderGreen T m t (-s) - deriv (secondOrderGreen T m t) s := by
  rw [(hasDerivAt_secondOrderGreen_snd hm hne.symm).deriv, secondOrderGreen_def, reflGreen_def,
    show t - -s = t + s by ring]
  rcases lt_or_gt_of_ne hne with hst | hts
  · simp only [hst, ↓reduceIte, reflGreenLower_def]; field_simp [hm]; ring
  · simp only [not_lt.mpr hts.le, ↓reduceIte, reflGreenUpper_def]; field_simp [hm]

/-- Repaired four-quadrant expression, quadrant 1 (`-t ≤ s < t`). -/
theorem reflGreen_quadrant_one {T m t s : ℝ} (h1 : -t ≤ s) (h2 : s < t) :
    reflGreen T m t s =
      (Real.cos (m * (T - s - t)) + Real.sin (m * (T + s - t))) / (2 * Real.sin (m * T)) := by
  rw [reflGreen_of_lt h2, reflGreenLower_def, abs_of_nonneg (by linarith)]; congr 3; ring

/-- Repaired four-quadrant expression, quadrant 2 (`-s ≤ t < s`). -/
theorem reflGreen_quadrant_two {T m t s : ℝ} (h1 : -s ≤ t) (h2 : t < s) :
    reflGreen T m t s =
      (Real.cos (m * (T - s - t)) - Real.sin (m * (T - s + t))) / (2 * Real.sin (m * T)) := by
  rw [reflGreen_of_le h2.le, reflGreenUpper_def, abs_of_nonneg (by linarith)]; congr 3; ring

/-- Repaired four-quadrant expression, quadrant 3 (`s < -|t|`). -/
theorem reflGreen_quadrant_three {T m t s : ℝ} (h : s < -|t|) :
    reflGreen T m t s =
      (Real.cos (m * (T + s + t)) + Real.sin (m * (T + s - t))) / (2 * Real.sin (m * T)) := by
  have hst : s < t := lt_of_lt_of_le h (by linarith [neg_abs_le t])
  rw [reflGreen_of_lt hst, reflGreenLower_def, abs_of_nonpos (by linarith [le_abs_self t])]
  congr 3; ring

/-- Repaired four-quadrant expression, quadrant 4 (`t < -|s|`). -/
theorem reflGreen_quadrant_four {T m t s : ℝ} (h : t < -|s|) :
    reflGreen T m t s =
      (Real.cos (m * (T + s + t)) - Real.sin (m * (T - s + t))) / (2 * Real.sin (m * T)) := by
  have hts : t < s := lt_of_lt_of_le h (by linarith [neg_abs_le s])
  rw [reflGreen_of_le hts.le, reflGreenUpper_def, abs_of_nonpos (by linarith [le_abs_self s])]
  congr 3; ring

/-- Counterexample showing that the literal prefactor `1 / (2 * m * sin (m * T))` produces a
diagonal jump of `1 / m = 2 ≠ 1` at `T = 1, m = 1/2`, disagrees with
`m * G_m(t, -s) - ∂_s G_m(t, s)` at `T = 1, m = 1/2, t = 1/2, s = 0`, and that the literal
third-branch guard `|-t| > s` overlaps with `-t ≤ s < t` at `(t, s) = (1/2, 0)`. -/
theorem reflGreen_formulag_discrepancy :
    let T : ℝ := 1
    let m : ℝ := 1 / 2
    let t : ℝ := 1 / 2
    let s : ℝ := 0
    let literalLower (x y : ℝ) : ℝ :=
      (Real.cos (m * (T - |x + y|)) + Real.sin (m * (T + y - x))) / (2 * m * Real.sin (m * T))
    let literalUpper (x y : ℝ) : ℝ :=
      (Real.cos (m * (T - |x + y|)) - Real.sin (m * (T - y + x))) / (2 * m * Real.sin (m * T))
    literalLower t t - literalUpper t t = 2 ∧
    literalLower t s ≠ m * secondOrderGreen T m t (-s) - deriv (secondOrderGreen T m t) s ∧
    (-t ≤ s ∧ s < t) ∧ |-t| > s := by
  intro T m t s literalLower literalUpper
  have hsin_pos : 0 < Real.sin (1 / 2 : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hsin_ne : Real.sin (1 / 2 : ℝ) ≠ 0 := hsin_pos.ne'
  have hcos_pos : 0 < Real.cos (1 / 4 : ℝ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hsin4_pos : 0 < Real.sin (1 / 4 : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  refine ⟨?_, ?_, ⟨by norm_num [t, s], by norm_num [t, s]⟩, by norm_num [t, s]⟩
  · simp only [literalLower, literalUpper, T, m, t]
    rw [show (1 / 2 : ℝ) * (1 + 1 / 2 - 1 / 2) = 1 / 2 by ring,
      show (1 / 2 : ℝ) * (1 - 1 / 2 + 1 / 2) = 1 / 2 by ring,
      show (1 / 2 : ℝ) * 1 = 1 / 2 by ring]
    field_simp [hsin_ne]; ring
  · rw [← reflGreen_eq_secondOrderGreen_sub_deriv_snd (by norm_num [m]) (by norm_num [s, t]),
      reflGreen_of_lt (by norm_num [s, t]), reflGreenLower_def]
    simp only [literalLower, T, m, t, s]
    have hnum_pos : 0 < Real.cos ((1 / 2 : ℝ) * (1 - |(1 / 2 : ℝ) + 0|)) +
        Real.sin ((1 / 2 : ℝ) * (1 + 0 - 1 / 2)) := by
      rw [show (1 / 2 : ℝ) * (1 - |(1 / 2 : ℝ) + 0|) = 1 / 4 by norm_num,
        show (1 / 2 : ℝ) * (1 + 0 - 1 / 2) = 1 / 4 by norm_num]
      linarith
    rw [show (1 / 2 : ℝ) * 1 = 1 / 2 by ring]
    intro heq
    have hmul := congr_arg (· * (2 * Real.sin (1 / 2 : ℝ))) heq
    field_simp [hsin_ne] at hmul; linarith

/-- Symmetry of `reflGreenLower` under `(t, s) ↦ (-s, -t)`. -/
@[simp]
theorem reflGreenLower_swap_neg (T m t s : ℝ) :
    reflGreenLower T m (-s) (-t) = reflGreenLower T m t s := by
  simp only [reflGreenLower_def, show -s + -t = -(t + s) by ring, abs_neg,
    show T + -t - -s = T + s - t by ring]

/-- Symmetry of `reflGreenUpper` under `(t, s) ↦ (-s, -t)`. -/
@[simp]
theorem reflGreenUpper_swap_neg (T m t s : ℝ) :
    reflGreenUpper T m (-s) (-t) = reflGreenUpper T m t s := by
  simp only [reflGreenUpper_def, show -s + -t = -(t + s) by ring, abs_neg,
    show T - -t + -s = T - s + t by ring]

/-- Parameter-sign symmetry between `reflGreenLower` and `reflGreenUpper`. -/
theorem reflGreenLower_neg_param (T m t s : ℝ) :
    reflGreenLower T m t s = -reflGreenUpper T (-m) (-t) (-s) := by
  simp only [reflGreenLower_def, reflGreenUpper_def, show -t + -s = -(t + s) by ring, abs_neg,
    show -m * (T - |t + s|) = -(m * (T - |t + s|)) by ring,
    show -m * (T - -s + -t) = -(m * (T + s - t)) by ring,
    show -m * T = -(m * T) by ring, Real.cos_neg, Real.sin_neg]
  ring

/-- Parameter-sign symmetry between `reflGreenUpper` and `reflGreenLower`. -/
theorem reflGreenUpper_neg_param (T m t s : ℝ) :
    reflGreenUpper T m t s = -reflGreenLower T (-m) (-t) (-s) := by
  have h := reflGreenLower_neg_param T (-m) (-t) (-s)
  simp only [neg_neg] at h; linarith

/-- Transpose-negation symmetry of `reflGreen` off the diagonal:
`\overline{G}_m(t, s) = \overline{G}_m(-s, -t)` for `s ≠ t`. -/
theorem reflGreen_swap_neg {T m t s : ℝ} (hne : s ≠ t) :
    reflGreen T m t s = reflGreen T m (-s) (-t) := by
  rcases lt_or_gt_of_ne hne with hst | hts
  · rw [reflGreen_of_lt hst, reflGreen_of_lt (neg_lt_neg hst), reflGreenLower_swap_neg]
  · rw [reflGreen_of_le hts.le, reflGreen_of_le (neg_lt_neg hts).le, reflGreenUpper_swap_neg]

/-- Parameter-sign symmetry of `reflGreen` off the diagonal:
`\overline{G}_m(t, s) = -\overline{G}_{-m}(-t, -s)` for `s ≠ t`. -/
theorem reflGreen_neg_param {T m t s : ℝ} (hne : s ≠ t) :
    reflGreen T m t s = -reflGreen T (-m) (-t) (-s) := by
  rcases lt_or_gt_of_ne hne with hst | hts
  · rw [reflGreen_of_lt hst, reflGreen_of_le (neg_lt_neg hst).le, reflGreenLower_neg_param]
  · rw [reflGreen_of_le hts.le, reflGreen_of_lt (neg_lt_neg hts), reflGreenUpper_neg_param]

/-- Uniform pointwise bound `|reflGreenLower T m t s| ≤ 1 / |sin (m * T)|`. -/
theorem abs_reflGreenLower_le (T m t s : ℝ) :
    |reflGreenLower T m t s| ≤ 1 / |Real.sin (m * T)| := by
  rw [reflGreenLower_def, abs_div, abs_mul, abs_two]
  by_cases hs : Real.sin (m * T) = 0
  · simp [hs]
  · rw [div_le_div_iff₀ (by positivity) (abs_pos.mpr hs)]
    have h1 := Real.abs_cos_le_one (m * (T - |t + s|))
    have h2 := Real.abs_sin_le_one (m * (T + s - t))
    have htri : |Real.cos (m * (T - |t + s|)) + Real.sin (m * (T + s - t))| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith)
    nlinarith [abs_pos.mpr hs]

/-- Uniform pointwise bound `|reflGreenUpper T m t s| ≤ 1 / |sin (m * T)|`. -/
theorem abs_reflGreenUpper_le (T m t s : ℝ) :
    |reflGreenUpper T m t s| ≤ 1 / |Real.sin (m * T)| := by
  rw [reflGreenUpper_neg_param, abs_neg]
  simpa [neg_mul, Real.sin_neg, abs_neg] using abs_reflGreenLower_le T (-m) (-t) (-s)

/-- Uniform pointwise bound `|reflGreen T m t s| ≤ 1 / |sin (m * T)|` for all `t, s : ℝ`. -/
theorem abs_reflGreen_le (T m t s : ℝ) :
    |reflGreen T m t s| ≤ 1 / |Real.sin (m * T)| := by
  rw [reflGreen_def]; split_ifs
  · exact abs_reflGreenLower_le T m t s
  · exact abs_reflGreenUpper_le T m t s

/-- Continuity of `reflGreenLower` on `ℝ × ℝ`. -/
theorem continuous_reflGreenLower (T m : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ reflGreenLower T m p.1 p.2) := by
  simp only [reflGreenLower_def]; fun_prop

/-- Continuity of `reflGreenUpper` on `ℝ × ℝ`. -/
theorem continuous_reflGreenUpper (T m : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ reflGreenUpper T m p.1 p.2) := by
  simp only [reflGreenUpper_def]; fun_prop

/-- Joint measurability of `(t, s) ↦ reflGreen T m t s`. -/
theorem measurable_reflGreen (T m : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ reflGreen T m p.1 p.2) := by
  have hL : Measurable (fun p : ℝ × ℝ ↦ reflGreenLower T m p.1 p.2) :=
    (continuous_reflGreenLower T m).measurable
  have hU : Measurable (fun p : ℝ × ℝ ↦ reflGreenUpper T m p.1 p.2) :=
    (continuous_reflGreenUpper T m).measurable
  exact hL.piecewise (isOpen_lt continuous_snd continuous_fst).measurableSet hU

/-- Periodicity of `reflGreen` in `t`: `reflGreen T m T s = reflGreen T m (-T) s` for
`s ∈ (-T, T)`. -/
theorem reflGreen_period_fst {T m s : ℝ} (hs : s ∈ Ioo (-T) T) :
    reflGreen T m T s = reflGreen T m (-T) s := by
  rw [reflGreen_of_lt hs.2, reflGreen_of_le hs.1.le, reflGreenLower_def, reflGreenUpper_def,
    abs_of_nonneg (by linarith [hs.1]),
    show |-T + s| = T - s by rw [abs_of_nonpos (by linarith [hs.2])]; ring,
    show m * (T - (T + s)) = -(m * s) by ring, show m * (T + s - T) = m * s by ring,
    show m * (T - (T - s)) = m * s by ring, show m * (T - s + -T) = -(m * s) by ring,
    Real.cos_neg, Real.sin_neg, sub_neg_eq_add]

/-- Periodicity of `reflGreen` in `s`: `reflGreen T m t T = reflGreen T m t (-T)` for
`t ∈ (-T, T)`. -/
theorem reflGreen_period_snd {T m t : ℝ} (ht : t ∈ Ioo (-T) T) :
    reflGreen T m t T = reflGreen T m t (-T) := by
  rw [reflGreen_of_le ht.2.le, reflGreen_of_lt ht.1, reflGreenUpper_def, reflGreenLower_def,
    show |t + T| = T + t by rw [abs_of_nonneg (by linarith [ht.1])]; ring,
    show |t + -T| = T - t by rw [abs_of_nonpos (by linarith [ht.2])]; ring,
    show m * (T - (T + t)) = -(m * t) by ring, show m * (T - T + t) = m * t by ring,
    show m * (T - (T - t)) = m * t by ring, show m * (T + -T - t) = -(m * t) by ring,
    Real.cos_neg, Real.sin_neg]
  ring

end Papers.arxiv_2501_11652
