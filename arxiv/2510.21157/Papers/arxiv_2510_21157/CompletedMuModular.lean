module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Garvan, Avi Mukhopadhyay,
   "Transformation of Third Order Mock Theta Functions and New $q$-Series Identities",
   arXiv:2510.21157, https://arxiv.org/abs/2510.21157. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21157.CompletedMu
public import Papers.arxiv_2510_21157.CompletedMuModularAux
public import Papers.arxiv_2510_21157.QSeriesIdentities
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import TauCeti.Analysis.Complex.Sqrt

/-!
# Modularity of Zwegers' Completed Appell–Lerch Function $\widetilde{\mu}(u, v; \tau)$

Formalization of Proposition 2.2(b) (`propo:mutwidprops` (b)) of Frank Garvan and Avi Mukhopadhyay,
*Transformation of third order mock theta functions and new $q$-series identities*
(`arXiv:2510.21157`):

- Modular $S$-transformation
  $\widetilde{\mu}(u/\tau, v/\tau; -1/\tau) =
  -\sqrt{-i\tau}\, e^{-\pi i (u - v)^2 / \tau} \widetilde{\mu}(u, v; \tau)$ proved via
  Cauchy–Riemann cancellation, pole removal, double periodicity, and Liouville's theorem.
- Full $\mathrm{SL}_2(\mathbb{Z})$ modular transformation law (`propo:mutwidprops` (b)) using the
  Dedekind eta multiplier $\nu(\eta; \gamma)$ and generation of $\mathrm{SL}_2(\mathbb{Z})$ by
  $S$ and $T$.

## Main declarations

* `Papers.arxiv_2510_21157.completedMu_neg_one_div`: modular $S$-transformation of
  $\widetilde{\mu}(u, v; \tau)$.
* `Papers.arxiv_2510_21157.etaMultiplier`: Dedekind eta multiplier $\nu(\eta; \gamma)$ on
  $\mathrm{SL}_2(\mathbb{Z})$.
* `Papers.arxiv_2510_21157.completedMu_modular`: Proposition 2.2(b) full
  $\mathrm{SL}_2(\mathbb{Z})$ modularity of $\widetilde{\mu}(u, v; \tau)$.

## Source correspondence

Corresponds to Section 2 (`propo:mutwidprops` (b), lines 362–373) of
`MockThetaWWatson.tex` (`arXiv:2510.21157`).

## Formalization Notes

None.
-/

public section

open Complex Filter Topology
open scoped Real ModularForm

namespace Papers.arxiv_2510_21157

/-! ### 1. Lattice Avoidance and Holomorphicity of $\vartheta$ and $\mu$ -/

private noncomputable def muTerm (u v τ : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) /
    (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * u))

private lemma lattice_point_div_tau {u τ : ℂ} (hτ : 0 < τ.im)
    (hu : ∀ m l : ℤ, u ≠ m * τ + l) :
    ∀ m l : ℤ, u / τ ≠ m * (-1 / τ) + l := by
  have hτ₀ : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  intro m l heq
  apply hu l (-m)
  have hmul := congrArg (· * τ) heq
  have hlhs : u / τ * τ = u := div_mul_cancel₀ u hτ₀
  have hrhs : ((m : ℂ) * (-1 / τ) + (l : ℂ)) * τ = (l : ℂ) * τ + ((-m : ℤ) : ℂ) := by
    push_cast; field_simp [hτ₀]; ring
  rw [hlhs, hrhs] at hmul
  exact hmul

private lemma exists_radius_lattice_avoid {u τ : ℂ} (hτ : 0 < τ.im)
    (hu : ∀ m l : ℤ, u ≠ m * τ + l) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.ball u r, ∀ m l : ℤ, w ≠ m * τ + l := by
  let M : ℤ := ⌈(|u.im| + 1) / τ.im⌉ + 1
  have hM : (|u.im| + 1) / τ.im < (M : ℝ) := by
    dsimp only [M]; push_cast; linarith [Int.le_ceil ((|u.im| + 1) / τ.im)]
  let L : ℤ := ⌈|u.re| + (M : ℝ) * |τ.re| + 1⌉ + 1
  have hL : |u.re| + (M : ℝ) * |τ.re| + 1 < (L : ℝ) := by
    dsimp only [L]; push_cast; linarith [Int.le_ceil (|u.re| + (M : ℝ) * |τ.re| + 1)]
  let S : Finset (ℤ × ℤ) := (Finset.Icc (-M) M) ×ˢ (Finset.Icc (-L) L)
  have hM0 : 0 ≤ M := by
    have : (0 : ℝ) < (M : ℝ) := lt_trans (div_pos (by positivity) hτ) hM
    exact_mod_cast this.le
  have hL0 : 0 ≤ L := by
    have hMpos : (0 : ℝ) < (M : ℝ) := lt_trans (div_pos (by positivity) hτ) hM
    have : (0 : ℝ) < (L : ℝ) := lt_trans (by positivity) hL
    exact_mod_cast this.le
  have hS_ne : S.Nonempty :=
    ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
  let dmin : ℝ := S.inf' hS_ne fun p ↦ ‖u - ((p.1 : ℂ) * τ + (p.2 : ℂ))‖
  have hdmin : 0 < dmin := (Finset.lt_inf'_iff hS_ne).mpr fun p _ ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr (hu p.1 p.2))
  refine ⟨min (min dmin 1) τ.im, lt_min (lt_min hdmin one_pos) hτ, fun w hw m l heq ↦ ?_⟩
  have hdist : ‖u - ((m : ℂ) * τ + (l : ℂ))‖ < min (min dmin 1) τ.im := by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, heq] at hw; exact hw
  have hdist_dmin : ‖u - ((m : ℂ) * τ + (l : ℂ))‖ < dmin :=
    lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _))
  have hdist_one : ‖u - ((m : ℂ) * τ + (l : ℂ))‖ < 1 :=
    lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _))
  have hm_bound : |(m : ℝ)| ≤ (M : ℝ) := by
    have him : |u.im - (m : ℝ) * τ.im| < 1 := by
      have hsub : (u - ((m : ℂ) * τ + (l : ℂ))).im = u.im - (m : ℝ) * τ.im := by simp
      rw [← hsub]; exact lt_of_le_of_lt (Complex.abs_im_le_norm _) hdist_one
    have hmt : |(m : ℝ)| * τ.im ≤ |u.im| + 1 := by
      rw [← abs_of_pos hτ, ← abs_mul]
      have := abs_sub_abs_le_abs_sub ((m : ℝ) * τ.im) u.im
      rw [abs_sub_comm] at this; linarith
    linarith [(le_div_iff₀ hτ).mpr hmt]
  have hl_bound : |(l : ℝ)| ≤ (L : ℝ) := by
    have hre : |u.re - ((m : ℝ) * τ.re + (l : ℝ))| < 1 := by
      have hsub : (u - ((m : ℂ) * τ + (l : ℂ))).re = u.re - ((m : ℝ) * τ.re + (l : ℝ)) := by simp
      rw [← hsub]; exact lt_of_le_of_lt (Complex.abs_re_le_norm _) hdist_one
    have hl1 : |(l : ℝ)| ≤ |u.re| + |(m : ℝ) * τ.re| + 1 := by
      have htri : |u.re - (m : ℝ) * τ.re| ≤ |u.re| + |(m : ℝ) * τ.re| := abs_sub _ _
      have hsub2 := abs_sub_abs_le_abs_sub (l : ℝ) (u.re - (m : ℝ) * τ.re)
      rw [show (l : ℝ) - (u.re - (m : ℝ) * τ.re) = -(u.re - ((m : ℝ) * τ.re + (l : ℝ))) by ring,
        abs_neg] at hsub2; linarith
    have hprod : |(m : ℝ) * τ.re| ≤ (M : ℝ) * |τ.re| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hm_bound (abs_nonneg _)
    linarith
  have hmem : (m, l) ∈ S := Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast (abs_le.mp hm_bound).1,
        by exact_mod_cast (abs_le.mp hm_bound).2⟩,
      Finset.mem_Icc.mpr ⟨by exact_mod_cast (abs_le.mp hl_bound).1,
        by exact_mod_cast (abs_le.mp hl_bound).2⟩⟩
  exact absurd (Finset.inf'_le (f := fun p : ℤ × ℤ ↦ ‖u - ((p.1 : ℂ) * τ + (p.2 : ℂ))‖) hmem)
    (not_le.mpr hdist_dmin)

private lemma exists_radius_zero_punctured_lattice_avoid {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.ball (0 : ℂ) r, w ≠ 0 → ∀ m l : ℤ, w ≠ m * τ + l := by
  let M : ℤ := ⌈(1 : ℝ) / τ.im⌉ + 1
  have hM : (1 : ℝ) / τ.im < (M : ℝ) := by
    dsimp only [M]; push_cast; linarith [Int.le_ceil ((1 : ℝ) / τ.im)]
  let L : ℤ := ⌈(M : ℝ) * |τ.re| + 1⌉ + 1
  have hL : (M : ℝ) * |τ.re| + 1 < (L : ℝ) := by
    dsimp only [L]; push_cast; linarith [Int.le_ceil ((M : ℝ) * |τ.re| + 1)]
  let S : Finset (ℤ × ℤ) := ((Finset.Icc (-M) M) ×ˢ (Finset.Icc (-L) L)).erase (0, 0)
  have hM1 : 1 ≤ M := by
    have hpos : (0 : ℝ) < (M : ℝ) := lt_trans (div_pos one_pos hτ) hM
    exact_mod_cast Int.cast_pos.mp hpos
  have hL1 : 1 ≤ L := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hpos : (0 : ℝ) < (L : ℝ) := lt_trans (by positivity) hL
    exact_mod_cast Int.cast_pos.mp hpos
  have hS_ne : S.Nonempty :=
    ⟨(0, 1), Finset.mem_erase.mpr ⟨by decide, Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩⟩
  let dmin : ℝ := S.inf' hS_ne fun p ↦ ‖(p.1 : ℂ) * τ + (p.2 : ℂ)‖
  have hdmin : 0 < dmin := (Finset.lt_inf'_iff hS_ne).mpr fun p hp ↦ by
    have hp_ne : p ≠ (0, 0) := (Finset.mem_erase.mp hp).1
    refine norm_pos_iff.mpr fun hzero ↦ hp_ne ?_
    have him : (p.1 : ℝ) * τ.im = 0 := by
      have := congrArg Complex.im hzero; simpa using this
    have hp1 : p.1 = 0 := by
      have : (p.1 : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right hτ.ne'
      exact_mod_cast this
    have hp2 : p.2 = 0 := by
      have hre : ((p.1 : ℂ) * τ + (p.2 : ℂ)).re = 0 := by rw [hzero]; rfl
      rw [hp1] at hre
      simp only [Int.cast_zero, zero_mul, zero_add, intCast_re] at hre
      exact_mod_cast hre
    exact Prod.ext hp1 hp2
  refine ⟨min dmin 1, lt_min hdmin one_pos, fun w hw hw0 m l heq ↦ ?_⟩
  have hml_ne : (m, l) ≠ (0, 0) := by
    intro hpair
    rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
    have hwz : w = 0 := by simpa only [Int.cast_zero, zero_mul, add_zero] using heq
    exact hw0 hwz
  have hnorm : ‖(m : ℂ) * τ + (l : ℂ)‖ < min dmin 1 := by
    rw [Metric.mem_ball, dist_zero_right, heq] at hw; exact hw
  have hnorm_dmin : ‖(m : ℂ) * τ + (l : ℂ)‖ < dmin := lt_of_lt_of_le hnorm (min_le_left _ _)
  have hnorm_one : ‖(m : ℂ) * τ + (l : ℂ)‖ < 1 := lt_of_lt_of_le hnorm (min_le_right _ _)
  have hm_bound : |(m : ℝ)| ≤ (M : ℝ) := by
    have him : |(m : ℝ) * τ.im| < 1 := by
      have him_eq : ((m : ℂ) * τ + (l : ℂ)).im = (m : ℝ) * τ.im := by simp
      rw [← him_eq]; exact lt_of_le_of_lt (Complex.abs_im_le_norm _) hnorm_one
    rw [abs_mul, abs_of_pos hτ] at him
    linarith [(lt_div_iff₀ hτ).mpr him]
  have hl_bound : |(l : ℝ)| ≤ (L : ℝ) := by
    have hre : |(m : ℝ) * τ.re + (l : ℝ)| < 1 := by
      have hre_eq : ((m : ℂ) * τ + (l : ℂ)).re = (m : ℝ) * τ.re + (l : ℝ) := by simp
      rw [← hre_eq]; exact lt_of_le_of_lt (Complex.abs_re_le_norm _) hnorm_one
    have hprod : |(m : ℝ) * τ.re| ≤ (M : ℝ) * |τ.re| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hm_bound (abs_nonneg _)
    have htri := abs_sub_abs_le_abs_sub (l : ℝ) (-((m : ℝ) * τ.re))
    rw [sub_neg_eq_add, add_comm, abs_neg] at htri; linarith
  have hmem : (m, l) ∈ S := Finset.mem_erase.mpr ⟨hml_ne, Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast (abs_le.mp hm_bound).1,
        by exact_mod_cast (abs_le.mp hm_bound).2⟩,
      Finset.mem_Icc.mpr ⟨by exact_mod_cast (abs_le.mp hl_bound).1,
        by exact_mod_cast (abs_le.mp hl_bound).2⟩⟩⟩
  exact absurd (Finset.inf'_le (f := fun p : ℤ × ℤ ↦ ‖(p.1 : ℂ) * τ + (p.2 : ℂ)‖) hmem)
    (not_le.mpr hnorm_dmin)

private lemma differentiable_jacobiThetaZwegers {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (fun z : ℂ ↦ jacobiThetaZwegers z τ) := by
  intro z₀
  let R : ℝ := ‖z₀‖ + 1
  have hR_pos : 0 < R := by positivity
  let g : ℤ → ℂ → ℂ := fun n z ↦
    Complex.exp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
      2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 / 2))
  let g' : ℤ → ℂ → ℂ := fun n z ↦ (2 * π * I * ((n : ℂ) + 1 / 2)) * g n z
  have hgn_norm : ∀ (n : ℤ) (z : ℂ), z ∈ Metric.ball z₀ 1 →
      ‖g n z‖ ≤ Real.exp (2 * π * R ^ 2 / τ.im) *
        Real.exp (-(π * τ.im / 2) * ((n : ℝ) + 1 / 2) ^ 2) := by
    intro n z hz
    have hzn : ‖z‖ ≤ R := by
      have hd : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have := norm_sub_norm_le z z₀; linarith
    have hzim : |z.im| ≤ R := le_trans (Complex.abs_im_le_norm z) hzn
    dsimp only [g]
    rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
    have hre : (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
        2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 / 2)).re =
        -π * τ.im * ((n : ℝ) + 1 / 2) ^ 2 - 2 * π * ((n : ℝ) + 1 / 2) * z.im := by
      simp [sq, mul_re, mul_im]; ring
    rw [hre]
    have hcomp : -2 * π * ((n : ℝ) + 1 / 2) * z.im ≤
        π * τ.im / 2 * ((n : ℝ) + 1 / 2) ^ 2 + 2 * π * z.im ^ 2 / τ.im := by
      have hquad : 0 ≤ π * τ.im / 2 * ((n : ℝ) + 1 / 2) ^ 2 +
          2 * π * ((n : ℝ) + 1 / 2) * z.im + 2 * π * z.im ^ 2 / τ.im := by
        have hid : π * τ.im / 2 * ((n : ℝ) + 1 / 2) ^ 2 +
            2 * π * ((n : ℝ) + 1 / 2) * z.im + 2 * π * z.im ^ 2 / τ.im =
            (π / (2 * τ.im)) * (τ.im * ((n : ℝ) + 1 / 2) + 2 * z.im) ^ 2 := by
          field_simp [hτ.ne']; ring
        rw [hid]; positivity
      linarith
    have hzim_sq : z.im ^ 2 ≤ R ^ 2 := by nlinarith [sq_abs z.im, abs_nonneg z.im]
    have hdiv_le : 2 * π * z.im ^ 2 / τ.im ≤ 2 * π * R ^ 2 / τ.im :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzim_sq (by positivity)) hτ.le
    linarith
  let bound : ℤ → ℝ := fun n ↦
    (2 * π * Real.exp (2 * π * R ^ 2 / τ.im)) *
      (|(n : ℝ) + 1 / 2| * Real.exp (-(π * τ.im / 2) * ((n : ℝ) + 1 / 2) ^ 2))
  have hbound_sum : Summable bound :=
    (summable_abs_mul_exp_neg_mul_int_add_sq (by positivity : 0 < π * τ.im / 2) (1 / 2)).mul_left _
  have hsum0 : Summable (fun n : ℤ ↦ g n z₀) :=
    Summable.of_norm_bounded
      ((summable_exp_neg_mul_int_add_sq (by positivity : 0 < π * τ.im / 2) (1 / 2)).mul_left
        (Real.exp (2 * π * R ^ 2 / τ.im))) (fun n ↦ hgn_norm n z₀ (Metric.mem_ball_self one_pos))
  have hderiv : HasDerivAt (fun z : ℂ ↦ ∑' n : ℤ, g n z) (∑' n : ℤ, g' n z₀) z₀ := by
    refine hasDerivAt_tsum_of_isPreconnected (g' := g') hbound_sum Metric.isOpen_ball
      (convex_ball z₀ 1).isPreconnected (fun n z _ ↦ ?_) (fun n z hz ↦ ?_)
      (Metric.mem_ball_self one_pos) hsum0 (Metric.mem_ball_self one_pos)
    · have hlin : HasDerivAt (fun w : ℂ ↦ π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
          2 * π * I * ((n : ℂ) + 1 / 2) * (w + 1 / 2)) (2 * π * I * ((n : ℂ) + 1 / 2)) z := by
        have hid : HasDerivAt (fun w : ℂ ↦ w + 1 / 2) 1 z := (hasDerivAt_id z).add_const (1 / 2)
        simpa using ((hid.const_mul (2 * π * I * ((n : ℂ) + 1 / 2))).const_add
          (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ)).congr_deriv (by ring)
      exact (hlin.cexp).congr_deriv (by dsimp only [g', g]; ring)
    · dsimp only [g', bound]
      rw [norm_mul]
      have hfac : ‖(2 * π * I * ((n : ℂ) + 1 / 2))‖ = 2 * π * |(n : ℝ) + 1 / 2| := by
        rw [show (2 * π * I * ((n : ℂ) + 1 / 2)) =
            (((2 * π * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) * I) by push_cast; ring,
          norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      rw [hfac]
      have hle := hgn_norm n z hz
      calc 2 * π * |(n : ℝ) + 1 / 2| * ‖g n z‖
          ≤ 2 * π * |(n : ℝ) + 1 / 2| *
              (Real.exp (2 * π * R ^ 2 / τ.im) *
                Real.exp (-(π * τ.im / 2) * ((n : ℝ) + 1 / 2) ^ 2)) := by gcongr
        _ = 2 * π * Real.exp (2 * π * R ^ 2 / τ.im) *
              (|(n : ℝ) + 1 / 2| * Real.exp (-(π * τ.im / 2) * ((n : ℝ) + 1 / 2) ^ 2)) := by ring
  have heq : (fun z : ℂ ↦ jacobiThetaZwegers z τ) = fun z : ℂ ↦ ∑' n : ℤ, g n z := by
    ext z; exact jacobiThetaZwegers_def z τ
  rw [heq]
  exact hderiv.differentiableAt

/-- Unified uniform lower bound on $|1 - e^{2\pi i n \tau + 2\pi i w}|$ on a compact ball for
all indices $n \in \mathbb{Z}$ satisfying `P n`. -/
private lemma exists_uniform_lower_bound_one_sub_exp_compact {u₀ τ : ℂ} (hτ : 0 < τ.im)
    {r : ℝ} (hr : 0 < r) {P : ℤ → Prop}
    (hnonzero : ∀ n : ℤ, P n → ∀ w ∈ Metric.closedBall u₀ r,
      1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * w) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Metric.closedBall u₀ r, ∀ n : ℤ, P n →
      δ ≤ ‖1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * w)‖ := by
  classical
  let q : ℂ := Complex.exp (2 * π * I * τ)
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one hτ
  let B : ℝ := Real.exp (2 * π * (‖u₀‖ + r))
  have hB_pos : 0 < B := Real.exp_pos _
  have hz_ub : ∀ w ∈ Metric.closedBall u₀ r, ‖Complex.exp (2 * π * I * w)‖ ≤ B := by
    intro w hw
    have hwn : ‖w‖ ≤ ‖u₀‖ + r := by
      have hd : ‖w - u₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      have := norm_sub_norm_le w u₀; linarith
    have hwim : -w.im ≤ ‖u₀‖ + r := le_trans (neg_le_abs w.im)
      (le_trans (Complex.abs_im_le_norm w) hwn)
    rw [Complex.norm_exp, show (2 * π * I * w).re = -2 * π * w.im by simp [mul_assoc]]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hzi_ub : ∀ w ∈ Metric.closedBall u₀ r, ‖(Complex.exp (2 * π * I * w))⁻¹‖ ≤ B := by
    intro w hw
    have hwn : ‖w‖ ≤ ‖u₀‖ + r := by
      have hd : ‖w - u₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      have := norm_sub_norm_le w u₀; linarith
    have hwim : w.im ≤ ‖u₀‖ + r := le_trans (le_abs_self w.im)
      (le_trans (Complex.abs_im_le_norm w) hwn)
    rw [← Complex.exp_neg, Complex.norm_exp,
      show (-(2 * π * I * w)).re = 2 * π * w.im by simp [mul_assoc]]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul B))
    (1 / 2) (by norm_num)
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  have hK : IsCompact (Metric.closedBall u₀ r) := isCompact_closedBall u₀ r
  have hKne : (Metric.closedBall u₀ r).Nonempty := ⟨u₀, Metric.mem_closedBall_self hr.le⟩
  have hfin_pos : ∀ n : ℤ, P n → ∃ δn : ℝ, 0 < δn ∧
      ∀ w ∈ Metric.closedBall u₀ r, δn ≤ ‖1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * w)‖ := by
    intro n hn
    have hcont : Continuous fun w : ℂ ↦ ‖1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * w)‖ :=
      continuous_norm.comp (continuous_const.sub
        (Complex.continuous_exp.comp (continuous_const.add (continuous_const.mul continuous_id))))
    obtain ⟨wmin, hwmin, hmin⟩ := hK.exists_isMinOn hKne hcont.continuousOn
    exact ⟨‖1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * wmin)‖,
      norm_pos_iff.mpr (hnonzero n hn wmin hwmin), fun w hw ↦ hmin hw⟩
  let δf : ℤ → ℝ := fun n ↦ if hn : P n then (hfin_pos n hn).choose else 1
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let m : ℝ := S.inf' hS_ne δf
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hS_ne).mpr fun n _ ↦ by
    dsimp only [δf]; split_ifs with hn
    · exact (hfin_pos n hn).choose_spec.1
    · exact one_pos
  refine ⟨min m (1 / 2), lt_min hm_pos (by norm_num), fun w hw n hn ↦ ?_⟩
  by_cases hnS : n ∈ S
  · have hle : δf n ≤ ‖1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * w)‖ := by
      dsimp only [δf]; split_ifs; exact (hfin_pos n hn).choose_spec.2 w hw
    exact (min_le_left _ _).trans ((Finset.inf'_le δf hnS).trans hle)
  · refine (min_le_right _ _).trans ?_
    have heq_term : Complex.exp (2 * π * I * n * τ + 2 * π * I * w) =
        Complex.exp (2 * π * I * w) * q ^ n := by
      rw [show 2 * π * I * (n : ℂ) * τ + 2 * π * I * w =
          2 * π * I * w + (n : ℂ) * (2 * π * I * τ) by ring,
        Complex.exp_add, Complex.exp_int_mul]
    rw [heq_term]
    simp only [S, Finset.mem_Icc, not_and_or, not_le] at hnS
    rcases hnS with hlt | hgt
    · have hk : N ≤ (-n).toNat := by omega
      have hbound : B * ‖q‖ ^ (-n).toNat < 1 / 2 := by
        have h := hN (-n).toNat hk
        rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (by positivity)] at h; exact h
      have hcast : (((-n).toNat : ℕ) : ℤ) = -n := Int.toNat_of_nonneg (by omega)
      have hinv : ‖(Complex.exp (2 * π * I * w) * q ^ n)⁻¹‖ < 1 / 2 := by
        rw [mul_inv, norm_mul, ← zpow_neg, norm_zpow, ← hcast, zpow_natCast]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hzi_ub w hw) (by positivity)) hbound
      have hpos : 0 < ‖Complex.exp (2 * π * I * w) * q ^ n‖ :=
        norm_pos_iff.mpr (mul_ne_zero (Complex.exp_ne_zero _) (zpow_ne_zero _ hq0))
      have hgt2 : 2 < ‖Complex.exp (2 * π * I * w) * q ^ n‖ := by
        rw [norm_inv, inv_lt_comm₀ hpos (by norm_num : (0 : ℝ) < 1 / 2)] at hinv; linarith
      calc (1 / 2 : ℝ) ≤ ‖Complex.exp (2 * π * I * w) * q ^ n‖ - ‖(1 : ℂ)‖ := by
            linarith [norm_one (α := ℂ)]
        _ ≤ ‖Complex.exp (2 * π * I * w) * q ^ n - 1‖ := norm_sub_norm_le _ _
        _ = ‖1 - Complex.exp (2 * π * I * w) * q ^ n‖ := norm_sub_rev _ _
    · have hk : N ≤ n.toNat := by omega
      have hbound : B * ‖q‖ ^ n.toNat < 1 / 2 := by
        have h := hN n.toNat hk
        rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (by positivity)] at h; exact h
      have hcast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by omega)
      have hzn : ‖Complex.exp (2 * π * I * w) * q ^ n‖ < 1 / 2 := by
        rw [norm_mul, norm_zpow, ← hcast, zpow_natCast]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hz_ub w hw) (by positivity)) hbound
      calc (1 / 2 : ℝ) ≤ ‖(1 : ℂ)‖ - ‖Complex.exp (2 * π * I * w) * q ^ n‖ := by
            linarith [norm_one (α := ℂ)]
        _ ≤ ‖1 - Complex.exp (2 * π * I * w) * q ^ n‖ := norm_sub_norm_le _ _

private lemma summable_exp_quad_lin_mod {τ : ℂ} (hτ : 0 < τ.im) (c : ℝ) :
    Summable fun n : ℤ ↦ Real.exp (-π * τ.im * (n : ℝ) ^ 2 + c * (n : ℝ)) := by
  let α : ℝ := -c / (2 * π * τ.im)
  have hsum := (summable_exp_neg_mul_int_add_sq (by positivity : 0 < π * τ.im) α).mul_left
    (Real.exp (π * τ.im * α ^ 2))
  refine hsum.congr fun n ↦ ?_
  rw [← Real.exp_add]; congr 1; dsimp only [α]; field_simp [Real.pi_ne_zero, hτ.ne']; ring

private lemma norm_muTerm_num_eq (v τ : ℂ) (n : ℤ) :
    ‖(-1 : ℂ) ^ n * Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v)‖ =
      Real.exp (-π * τ.im * (n : ℝ) ^ 2 + (-π * τ.im - 2 * π * v.im) * (n : ℝ)) := by
  rw [norm_mul, show ‖(-1 : ℂ) ^ n‖ = 1 by simp, one_mul, Complex.norm_exp]
  congr 1; simp [sq, mul_re, mul_im]; ring

private lemma summable_muTerm {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : ∀ m l : ℤ, u ≠ m * τ + l) : Summable (muTerm u v τ) := by
  obtain ⟨δ, hδ, hlow⟩ := exists_lower_bound_one_sub_exp_lin hτ hu
  refine Summable.of_norm_bounded
    ((summable_exp_quad_lin_mod hτ (-π * τ.im - 2 * π * v.im)).mul_left (1 / δ)) fun n ↦ ?_
  dsimp only [muTerm]
  rw [norm_div, norm_muTerm_num_eq, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hδ (hlow n)

private lemma hasDerivAt_muTerm {v τ : ℂ} (n : ℤ) {w : ℂ}
    (hden : 1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * w) ≠ 0) :
    HasDerivAt (fun z : ℂ ↦ muTerm z v τ n)
      (((-1 : ℂ) ^ n * Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v)) *
        (2 * π * I * Complex.exp (2 * π * I * n * τ + 2 * π * I * w)) /
        (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * w)) ^ 2) w := by
  have hexp_d : HasDerivAt (fun z : ℂ ↦ 1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * z))
      (-(2 * π * I * Complex.exp (2 * π * I * n * τ + 2 * π * I * w))) w := by
    have hlin : HasDerivAt (fun z : ℂ ↦ 2 * π * I * n * τ + 2 * π * I * z) (2 * π * I) w := by
      simpa using ((hasDerivAt_id w).const_mul (2 * π * I)).const_add (2 * π * I * n * τ)
    simpa using (hlin.cexp.const_sub (1 : ℂ)).congr_deriv (by ring)
  exact ((hasDerivAt_const w _).div hexp_d hden).congr_deriv (by ring)

private lemma norm_muTerm_deriv_le {v τ : ℂ} {δ R : ℝ} (hδ : 0 < δ)
    (n : ℤ) {w : ℂ} (hw : ‖w‖ ≤ R)
    (hden : δ ≤ ‖1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * w)‖) :
    ‖(((-1 : ℂ) ^ n * Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v)) *
        (2 * π * I * Complex.exp (2 * π * I * n * τ + 2 * π * I * w)) /
        (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * w)) ^ 2)‖ ≤
      (2 * π * Real.exp (2 * π * R) / δ ^ 2) *
        Real.exp (-π * τ.im * (n : ℝ) ^ 2 + (-3 * π * τ.im - 2 * π * v.im) * (n : ℝ)) := by
  have h3 : ‖Complex.exp (2 * π * I * n * τ + 2 * π * I * w)‖ ≤
      Real.exp (2 * π * R) * Real.exp (-2 * π * τ.im * (n : ℝ)) := by
    rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
    have hre : (2 * π * I * (n : ℂ) * τ + 2 * π * I * w).re =
        -2 * π * τ.im * (n : ℝ) - 2 * π * w.im := by simp [mul_re, mul_im]; ring
    rw [hre]
    have hwim : -w.im ≤ R := le_trans (neg_le_abs w.im) (le_trans (Complex.abs_im_le_norm w) hw)
    nlinarith [Real.pi_pos]
  have h4 : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    rw [show (2 * π * I : ℂ) = (((2 * π : ℝ) : ℂ) * I) by push_cast; ring,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  rw [norm_div, norm_mul, norm_muTerm_num_eq, norm_mul, norm_pow, h4]
  have hden2 : δ ^ 2 ≤ ‖1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * w)‖ ^ 2 :=
    pow_le_pow_left₀ hδ.le hden 2
  calc Real.exp (-π * τ.im * (n : ℝ) ^ 2 + (-π * τ.im - 2 * π * v.im) * (n : ℝ)) *
        (2 * π * ‖Complex.exp (2 * π * I * n * τ + 2 * π * I * w)‖) /
        ‖1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * w)‖ ^ 2
      ≤ Real.exp (-π * τ.im * (n : ℝ) ^ 2 + (-π * τ.im - 2 * π * v.im) * (n : ℝ)) *
          (2 * π * (Real.exp (2 * π * R) * Real.exp (-2 * π * τ.im * (n : ℝ)))) / δ ^ 2 := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) hden2; gcongr
    _ = (2 * π * Real.exp (2 * π * R) / δ ^ 2) *
          (Real.exp (-π * τ.im * (n : ℝ) ^ 2 + (-π * τ.im - 2 * π * v.im) * (n : ℝ)) *
            Real.exp (-2 * π * τ.im * (n : ℝ))) := by ring
    _ = (2 * π * Real.exp (2 * π * R) / δ ^ 2) *
          Real.exp (-π * τ.im * (n : ℝ) ^ 2 + (-3 * π * τ.im - 2 * π * v.im) * (n : ℝ)) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma differentiableAt_appellLerchMu {u₀ v τ : ℂ} (hτ : 0 < τ.im)
    (hu₀ : ∀ m l : ℤ, u₀ ≠ m * τ + l) :
    DifferentiableAt ℂ (fun u : ℂ ↦ appellLerchMu u v τ) u₀ := by
  obtain ⟨r, hr, havoid⟩ := exists_radius_lattice_avoid hτ hu₀
  have hr2 : 0 < r / 2 := half_pos hr
  have hnonzero : ∀ n : ℤ, True → ∀ w ∈ Metric.closedBall u₀ (r / 2),
      1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * w) ≠ 0 := by
    intro n _ w hw hzero
    have hexp : Complex.exp (2 * π * I * (n * τ + w)) = 1 := by
      rw [show 2 * π * I * ((n : ℂ) * τ + w) = 2 * π * I * n * τ + 2 * π * I * w by ring]
      linear_combination -hzero
    obtain ⟨l, hl⟩ := Complex.exp_eq_one_iff.mp hexp
    have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hlin : (n : ℂ) * τ + w = (l : ℂ) := mul_left_cancel₀ hpi (by linear_combination hl)
    exact havoid w (Metric.closedBall_subset_ball (by linarith) hw) (-n) l
      (by push_cast; linear_combination hlin)
  obtain ⟨δ, hδ, hlb⟩ := exists_uniform_lower_bound_one_sub_exp_compact hτ hr2 hnonzero
  let R : ℝ := ‖u₀‖ + r / 2
  let bound : ℤ → ℝ := fun n ↦
    (2 * π * Real.exp (2 * π * R) / δ ^ 2) *
      Real.exp (-π * τ.im * (n : ℝ) ^ 2 + (-3 * π * τ.im - 2 * π * v.im) * (n : ℝ))
  have hbound_sum : Summable bound :=
    (summable_exp_quad_lin_mod hτ (-3 * π * τ.im - 2 * π * v.im)).mul_left
      (2 * π * Real.exp (2 * π * R) / δ ^ 2)
  let g' : ℤ → ℂ → ℂ := fun n w ↦
    (((-1 : ℂ) ^ n * Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v)) *
      (2 * π * I * Complex.exp (2 * π * I * n * τ + 2 * π * I * w)) /
      (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * w)) ^ 2)
  have hsum_deriv : DifferentiableAt ℂ (fun u : ℂ ↦ ∑' n : ℤ, muTerm u v τ n) u₀ := by
    refine (hasDerivAt_tsum_of_isPreconnected (g' := g') hbound_sum Metric.isOpen_ball
      (convex_ball u₀ (r / 2)).isPreconnected (fun n w hw ↦ ?_) (fun n w hw ↦ ?_)
      (Metric.mem_ball_self hr2) (summable_muTerm hτ hu₀)
      (Metric.mem_ball_self hr2)).differentiableAt
    · have hden_pos : 0 < ‖1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * w)‖ :=
        lt_of_lt_of_le hδ (hlb w (Metric.ball_subset_closedBall hw) n trivial)
      exact hasDerivAt_muTerm n (norm_pos_iff.mp hden_pos)
    · have hwn : ‖w‖ ≤ R := by
        have hd : ‖w - u₀‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have := norm_sub_norm_le w u₀; dsimp only [R]; linarith
      exact norm_muTerm_deriv_le hδ n hwn (hlb w (Metric.ball_subset_closedBall hw) n trivial)
  have heq : (fun u : ℂ ↦ appellLerchMu u v τ) = fun u : ℂ ↦
      (Complex.exp (π * I * u) / jacobiThetaZwegers v τ) * ∑' n : ℤ, muTerm u v τ n := by
    ext u; exact appellLerchMu_def u v τ
  rw [heq]
  exact ((Complex.differentiableAt_exp.comp u₀
    ((differentiableAt_const (π * I)).mul differentiableAt_id)).div_const _).mul hsum_deriv

private lemma differentiableAt_muTail_zero {v τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ
      (fun u : ℂ ↦ ∑' n : ℤ, if n = 0 then (0 : ℂ) else muTerm u v τ n) 0 := by
  obtain ⟨r, hr, havoid⟩ := exists_radius_zero_punctured_lattice_avoid hτ
  have hr2 : 0 < r / 2 := half_pos hr
  have hnonzero : ∀ n : ℤ, n ≠ 0 → ∀ w ∈ Metric.closedBall (0 : ℂ) (r / 2),
      1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * w) ≠ 0 := by
    intro n hn0 w hw hzero
    have hexp : Complex.exp (2 * π * I * (n * τ + w)) = 1 := by
      rw [show 2 * π * I * ((n : ℂ) * τ + w) = 2 * π * I * n * τ + 2 * π * I * w by ring]
      linear_combination -hzero
    obtain ⟨l, hl⟩ := Complex.exp_eq_one_iff.mp hexp
    have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hlin : (n : ℂ) * τ + w = (l : ℂ) := mul_left_cancel₀ hpi (by linear_combination hl)
    by_cases hw0 : w = 0
    · rw [hw0, add_zero] at hlin
      have him : (n : ℝ) * τ.im = 0 := by have := congrArg Complex.im hlin; simpa using this
      exact hn0 (by exact_mod_cast (mul_eq_zero.mp him).resolve_right hτ.ne')
    · exact havoid w (Metric.closedBall_subset_ball (by linarith) hw) hw0 (-n) l
        (by push_cast; linear_combination hlin)
  obtain ⟨δ, hδ, hlb⟩ := exists_uniform_lower_bound_one_sub_exp_compact hτ hr2 hnonzero
  let R : ℝ := r / 2
  let bound : ℤ → ℝ := fun n ↦
    (2 * π * Real.exp (2 * π * R) / δ ^ 2) *
      Real.exp (-π * τ.im * (n : ℝ) ^ 2 + (-3 * π * τ.im - 2 * π * v.im) * (n : ℝ))
  have hbound_sum : Summable bound :=
    (summable_exp_quad_lin_mod hτ (-3 * π * τ.im - 2 * π * v.im)).mul_left
      (2 * π * Real.exp (2 * π * R) / δ ^ 2)
  have hsum0 : Summable fun n : ℤ ↦ if n = 0 then (0 : ℂ) else muTerm 0 v τ n := by
    refine Summable.of_norm_bounded
      ((summable_exp_quad_lin_mod hτ (-π * τ.im - 2 * π * v.im)).mul_left (1 / δ)) fun n ↦ ?_
    split_ifs with hn
    · simp only [norm_zero]; positivity
    · dsimp only [muTerm]
      rw [norm_div, norm_muTerm_num_eq, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le hδ
        (hlb 0 (Metric.mem_closedBall_self hr2.le) n hn)
  let g' : ℤ → ℂ → ℂ := fun n w ↦
    if n = 0 then 0 else
      (((-1 : ℂ) ^ n * Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v)) *
        (2 * π * I * Complex.exp (2 * π * I * n * τ + 2 * π * I * w)) /
        (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * w)) ^ 2)
  refine (hasDerivAt_tsum_of_isPreconnected (g' := g') hbound_sum Metric.isOpen_ball
    (convex_ball (0 : ℂ) (r / 2)).isPreconnected (fun n w hw ↦ ?_) (fun n w hw ↦ ?_)
    (Metric.mem_ball_self hr2) hsum0 (Metric.mem_ball_self hr2)).differentiableAt
  · by_cases hn : n = 0
    · simp only [hn, ite_true, g']; exact hasDerivAt_const w 0
    · simp only [hn, ite_false, g']
      have hden_pos : 0 < ‖1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * w)‖ :=
        lt_of_lt_of_le hδ (hlb w (Metric.ball_subset_closedBall hw) n hn)
      exact hasDerivAt_muTerm n (norm_pos_iff.mp hden_pos)
  · by_cases hn : n = 0
    · simp only [hn, ite_true, g', norm_zero, bound]; positivity
    · simp only [hn, ite_false, g']
      have hwn : ‖w‖ ≤ R := (by simpa [Metric.mem_ball, dist_zero_right] using hw : ‖w‖ < r / 2).le
      exact norm_muTerm_deriv_le hδ n hwn (hlb w (Metric.ball_subset_closedBall hw) n hn)

/-! ### 2. Pole Cancellation, Double Periodicity, and $S$-Transformation of $\widetilde{\mu}$ -/

/-- Auxiliary difference $D(u) = \widetilde{\mu}(u/\tau, v/\tau; -1/\tau) +
\sqrt{-i\tau}\, e^{-\pi i (u - v)^2/\tau} \widetilde{\mu}(u, v; \tau)$. -/
private noncomputable def sTransDiff (v τ u : ℂ) : ℂ :=
  completedMu (u / τ) (v / τ) (-1 / τ) +
    Complex.sqrt (-I * τ) * Complex.exp (-π * I * (u - v) ^ 2 / τ) * completedMu u v τ

/-- Auxiliary doubly periodic function
$Q(u) = D(u) \vartheta((u - v)/\tau; -1/\tau)$. -/
private noncomputable def sTransProd (v τ u : ℂ) : ℂ :=
  sTransDiff v τ u * jacobiThetaZwegers ((u - v) / τ) (-1 / τ)

private lemma sTransDiff_eq_mu_add_FR (v τ u : ℂ) :
    sTransDiff v τ u =
      (appellLerchMu (u / τ) (v / τ) (-1 / τ) +
        Complex.sqrt (-I * τ) * Complex.exp (-π * I * (u - v) ^ 2 / τ) * appellLerchMu u v τ) +
        (I / 2) * zwegersFR τ (u - v) := by
  dsimp only [sTransDiff]
  rw [completedMu_def, completedMu_def, zwegersFR_def,
    show u / τ - v / τ = (u - v) / τ by ring]
  ring

private lemma differentiableAt_sTransDiff {v τ u : ℂ} (hτ : 0 < τ.im)
    (hu : ∀ m l : ℤ, u ≠ m * τ + l) :
    DifferentiableAt ℂ (sTransDiff v τ) u := by
  have heq : sTransDiff v τ = fun w ↦
      (appellLerchMu (w / τ) (v / τ) (-1 / τ) +
        Complex.sqrt (-I * τ) * Complex.exp (-π * I * (w - v) ^ 2 / τ) * appellLerchMu w v τ) +
        (I / 2) * zwegersFR τ (w - v) := by
    ext w; exact sTransDiff_eq_mu_add_FR v τ w
  rw [heq]
  have hinv : 0 < (-1 / τ).im := im_neg_one_div_pos hτ
  have hu_inv : ∀ m l : ℤ, u / τ ≠ m * (-1 / τ) + l := lattice_point_div_tau hτ hu
  have hmu1 : DifferentiableAt ℂ (fun w : ℂ ↦ appellLerchMu (w / τ) (v / τ) (-1 / τ)) u :=
    DifferentiableAt.comp (g := fun w : ℂ ↦ appellLerchMu w (v / τ) (-1 / τ))
      (f := fun w : ℂ ↦ w / τ) u (differentiableAt_appellLerchMu hinv hu_inv)
      (differentiableAt_id.div_const τ)
  have hmu2 : DifferentiableAt ℂ (fun w : ℂ ↦ appellLerchMu w v τ) u :=
    differentiableAt_appellLerchMu hτ hu
  have hpref : DifferentiableAt ℂ
      (fun w : ℂ ↦ Complex.sqrt (-I * τ) * Complex.exp (-π * I * (w - v) ^ 2 / τ)) u :=
    (differentiableAt_const _).mul (Complex.differentiableAt_exp.comp u
      (((differentiableAt_const (-π * I)).mul
        ((differentiableAt_id.sub_const v).pow 2)).div_const τ))
  have hFR : DifferentiableAt ℂ (fun w : ℂ ↦ (I / 2) * zwegersFR τ (w - v)) u :=
    (differentiableAt_const _).mul
      (DifferentiableAt.comp (g := zwegersFR τ) (f := fun w : ℂ ↦ w - v) u
        (differentiable_zwegersFR hτ (u - v)) (differentiableAt_id.sub_const v))
  exact (hmu1.add (hpref.mul hmu2)).add hFR

private lemma differentiableAt_sTransProd {v τ u : ℂ} (hτ : 0 < τ.im)
    (hu : ∀ m l : ℤ, u ≠ m * τ + l) :
    DifferentiableAt ℂ (sTransProd v τ) u := by
  have hinv : 0 < (-1 / τ).im := im_neg_one_div_pos hτ
  have hθ : DifferentiableAt ℂ
      (fun w : ℂ ↦ jacobiThetaZwegers ((w - v) / τ) (-1 / τ)) u :=
    DifferentiableAt.comp (g := fun w : ℂ ↦ jacobiThetaZwegers w (-1 / τ))
      (f := fun w : ℂ ↦ (w - v) / τ) u (differentiable_jacobiThetaZwegers hinv _)
      ((differentiableAt_id.sub_const v).div_const τ)
  exact (differentiableAt_sTransDiff hτ hu).mul hθ

private lemma sTransProd_add_one {v τ u : ℂ} (hτ : 0 < τ.im)
    (hu : ∀ m l : ℤ, u ≠ m * τ + l) (hv : ∀ m l : ℤ, v ≠ m * τ + l) :
    sTransProd v τ (u + 1) = sTransProd v τ u := by
  have hτ₀ : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hinv : 0 < (-1 / τ).im := im_neg_one_div_pos hτ
  have hu_inv : ∀ m l : ℤ, u / τ ≠ m * (-1 / τ) + l := lattice_point_div_tau hτ hu
  have hv_inv : ∀ m l : ℤ, v / τ ≠ m * (-1 / τ) + l := lattice_point_div_tau hτ hv
  dsimp only [sTransProd, sTransDiff]
  have hmu1 : completedMu ((u + 1) / τ) (v / τ) (-1 / τ) =
      -Complex.exp (π * I * (-1 / τ) - 2 * π * I * (u / τ - v / τ)) *
        completedMu (u / τ) (v / τ) (-1 / τ) := by
    have hlat := completedMu_add_lattice hinv hu_inv hv_inv (-1) 0 0 0
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, zero_mul, add_zero, sub_zero,
      zpow_neg_one, inv_neg, inv_one, neg_sq, one_pow, mul_one] at hlat
    rw [show (u + 1) / τ = u / τ + -1 * (-1 / τ) by field_simp [hτ₀], hlat]
    rw [show π * I * (-1 / τ) + 2 * π * I * -1 * (u / τ - v / τ) =
        π * I * (-1 / τ) - 2 * π * I * (u / τ - v / τ) by ring]
    ring
  have hmu2 : completedMu (u + 1) v τ = -completedMu u v τ :=
    completedMu_add_one_left u v hτ
  have hθ_shift : ((u + 1) - v) / τ = (u - v) / τ - (-1 / τ) := by field_simp [hτ₀]; ring
  have hθ_eq : jacobiThetaZwegers (((u + 1) - v) / τ) (-1 / τ) =
      -Complex.exp (-π * I * (-1 / τ) + 2 * π * I * ((u - v) / τ)) *
        jacobiThetaZwegers ((u - v) / τ) (-1 / τ) := by
    have hstep := jacobiThetaZwegers_add_tau (((u + 1) - v) / τ) (-1 / τ)
    rw [show (((u + 1) - v) / τ) + (-1 / τ) = (u - v) / τ by rw [hθ_shift]; ring] at hstep
    have hprod : Complex.exp (-π * I * (-1 / τ) - 2 * π * I * (((u + 1) - v) / τ)) *
        Complex.exp (-π * I * (-1 / τ) + 2 * π * I * ((u - v) / τ)) = 1 := by
      rw [← Complex.exp_add, hθ_shift,
        show -π * I * (-1 / τ) - 2 * π * I * ((u - v) / τ - -1 / τ) +
          (-π * I * (-1 / τ) + 2 * π * I * ((u - v) / τ)) = 0 by ring, Complex.exp_zero]
    linear_combination Complex.exp (-π * I * (-1 / τ) + 2 * π * I * ((u - v) / τ)) * hstep -
      jacobiThetaZwegers (((u + 1) - v) / τ) (-1 / τ) * hprod
  rw [hmu1, hmu2, hθ_eq]
  have hexp1 : Complex.exp (π * I * (-1 / τ) - 2 * π * I * (u / τ - v / τ)) *
      Complex.exp (-π * I * (-1 / τ) + 2 * π * I * ((u - v) / τ)) = 1 := by
    rw [← Complex.exp_add,
      show π * I * (-1 / τ) - 2 * π * I * (u / τ - v / τ) +
        (-π * I * (-1 / τ) + 2 * π * I * ((u - v) / τ)) = 0 by field_simp [hτ₀]; ring,
      Complex.exp_zero]
  have hexp2 : Complex.exp (-π * I * (u + 1 - v) ^ 2 / τ) *
      Complex.exp (-π * I * (-1 / τ) + 2 * π * I * ((u - v) / τ)) =
      Complex.exp (-π * I * (u - v) ^ 2 / τ) := by
    rw [← Complex.exp_add]; congr 1; field_simp [hτ₀]; ring
  calc (-Complex.exp (π * I * (-1 / τ) - 2 * π * I * (u / τ - v / τ)) *
          completedMu (u / τ) (v / τ) (-1 / τ) +
        Complex.sqrt (-I * τ) * Complex.exp (-π * I * (u + 1 - v) ^ 2 / τ) *
          -completedMu u v τ) *
        (-Complex.exp (-π * I * (-1 / τ) + 2 * π * I * ((u - v) / τ)) *
          jacobiThetaZwegers ((u - v) / τ) (-1 / τ))
      = (Complex.exp (π * I * (-1 / τ) - 2 * π * I * (u / τ - v / τ)) *
            Complex.exp (-π * I * (-1 / τ) + 2 * π * I * ((u - v) / τ))) *
          completedMu (u / τ) (v / τ) (-1 / τ) *
          jacobiThetaZwegers ((u - v) / τ) (-1 / τ) +
        Complex.sqrt (-I * τ) *
          (Complex.exp (-π * I * (u + 1 - v) ^ 2 / τ) *
            Complex.exp (-π * I * (-1 / τ) + 2 * π * I * ((u - v) / τ))) *
          completedMu u v τ * jacobiThetaZwegers ((u - v) / τ) (-1 / τ) := by ring
    _ = (completedMu (u / τ) (v / τ) (-1 / τ) +
          Complex.sqrt (-I * τ) * Complex.exp (-π * I * (u - v) ^ 2 / τ) * completedMu u v τ) *
          jacobiThetaZwegers ((u - v) / τ) (-1 / τ) := by
        rw [hexp1, hexp2]; ring

private lemma sTransProd_add_tau {v τ u : ℂ} (hτ : 0 < τ.im)
    (hu : ∀ m l : ℤ, u ≠ m * τ + l) (hv : ∀ m l : ℤ, v ≠ m * τ + l) :
    sTransProd v τ (u + τ) = sTransProd v τ u := by
  have hτ₀ : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hinv : 0 < (-1 / τ).im := im_neg_one_div_pos hτ
  dsimp only [sTransProd, sTransDiff]
  rw [show (u + τ) / τ = u / τ + 1 by field_simp [hτ₀],
    completedMu_add_one_left (u / τ) (v / τ) hinv,
    completedMu_add_tau_left hτ hu hv,
    show (u + τ - v) / τ = (u - v) / τ + 1 by field_simp [hτ₀]; ring,
    jacobiThetaZwegers_add_one ((u - v) / τ) (-1 / τ)]
  have hexp : Complex.exp (-π * I * (u + τ - v) ^ 2 / τ) *
      Complex.exp (π * I * τ + 2 * π * I * (u - v)) =
      Complex.exp (-π * I * (u - v) ^ 2 / τ) := by
    rw [← Complex.exp_add]; congr 1; field_simp [hτ₀]; ring
  calc (-completedMu (u / τ) (v / τ) (-1 / τ) +
        Complex.sqrt (-I * τ) * Complex.exp (-π * I * (u + τ - v) ^ 2 / τ) *
          (-Complex.exp (π * I * τ + 2 * π * I * (u - v)) * completedMu u v τ)) *
        -jacobiThetaZwegers ((u - v) / τ) (-1 / τ)
      = (completedMu (u / τ) (v / τ) (-1 / τ) +
          Complex.sqrt (-I * τ) *
            (Complex.exp (-π * I * (u + τ - v) ^ 2 / τ) *
              Complex.exp (π * I * τ + 2 * π * I * (u - v))) * completedMu u v τ) *
          jacobiThetaZwegers ((u - v) / τ) (-1 / τ) := by ring
    _ = _ := by rw [hexp]

private lemma tendsto_div_one_sub_exp {c : ℂ} (hc : c ≠ 0) :
    Tendsto (fun z : ℂ ↦ z / (1 - Complex.exp (c * z))) (𝓝[≠] 0) (𝓝 (-c)⁻¹) := by
  have hd : HasDerivAt (fun z : ℂ ↦ 1 - Complex.exp (c * z)) (-c) 0 := by
    have hlin : HasDerivAt (fun z : ℂ ↦ c * z) c 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul c
    have hexp : HasDerivAt (fun z : ℂ ↦ Complex.exp (c * z)) c 0 := by
      simpa [mul_zero, Complex.exp_zero] using hlin.cexp
    simpa using hexp.const_sub (1 : ℂ)
  have hslope : Tendsto (fun z : ℂ ↦ (1 - Complex.exp (c * z)) / z) (𝓝[≠] 0) (𝓝 (-c)) := by
    have hs := hasDerivAt_iff_tendsto_slope_zero.mp hd
    refine hs.congr fun z ↦ ?_
    simp [smul_eq_mul, div_eq_inv_mul]
  exact (hslope.inv₀ (neg_ne_zero.mpr hc)).congr fun z ↦ inv_div _ _

private lemma tendsto_mul_sTransDiff_zero {v τ : ℂ} (hτ : 0 < τ.im)
    (hv : ∀ m l : ℤ, v ≠ m * τ + l) :
    Tendsto (fun z : ℂ ↦ z * sTransDiff v τ z) (𝓝[≠] 0) (𝓝 0) := by
  have hτ₀ : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hinv : 0 < (-1 / τ).im := im_neg_one_div_pos hτ
  obtain ⟨r, hr, havoid⟩ := exists_radius_zero_punctured_lattice_avoid hτ
  let tail₁ : ℂ → ℂ := fun z ↦
    ∑' n : ℤ, if n = 0 then (0 : ℂ) else muTerm (z / τ) (v / τ) (-1 / τ) n
  let tail₂ : ℂ → ℂ := fun z ↦ ∑' n : ℤ, if n = 0 then (0 : ℂ) else muTerm z v τ n
  let H : ℂ → ℂ := fun z ↦
    (Complex.exp (π * I * (z / τ)) / jacobiThetaZwegers (v / τ) (-1 / τ)) * tail₁ z +
      Complex.sqrt (-I * τ) * Complex.exp (-π * I * (z - v) ^ 2 / τ) *
        (Complex.exp (π * I * z) / jacobiThetaZwegers v τ) * tail₂ z +
      (I / 2) * zwegersFR τ (z - v)
  let P₁ : ℂ → ℂ := fun z ↦
    (Complex.exp (π * I * (z / τ)) / jacobiThetaZwegers (v / τ) (-1 / τ)) *
      (z / (1 - Complex.exp ((2 * π * I / τ) * z)))
  let P₂ : ℂ → ℂ := fun z ↦
    (Complex.sqrt (-I * τ) * Complex.exp (-π * I * (z - v) ^ 2 / τ) *
      (Complex.exp (π * I * z) / jacobiThetaZwegers v τ)) *
      (z / (1 - Complex.exp ((2 * π * I) * z)))
  have hev : (fun z : ℂ ↦ z * sTransDiff v τ z) =ᶠ[𝓝[≠] 0]
      fun z ↦ (P₁ z + P₂ z) + z * H z := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr),
      self_mem_nhdsWithin] with z hz hz0
    have hz_lat : ∀ m l : ℤ, z ≠ m * τ + l := havoid z hz hz0
    have hz_inv : ∀ m l : ℤ, z / τ ≠ m * (-1 / τ) + l := lattice_point_div_tau hτ hz_lat
    have hsplit₁ : (∑' n : ℤ, muTerm (z / τ) (v / τ) (-1 / τ) n) =
        1 / (1 - Complex.exp ((2 * π * I / τ) * z)) + tail₁ z := by
      rw [(summable_muTerm hinv hz_inv (v := v / τ)).tsum_eq_add_tsum_ite 0]
      congr 1; dsimp only [muTerm]
      simp only [zpow_zero, Int.cast_zero, sq, mul_zero, add_zero, zero_mul, Complex.exp_zero,
        one_mul, zero_add]
      rw [show 2 * π * I * (z / τ) = 2 * π * I / τ * z by ring]
    have hsplit₂ : (∑' n : ℤ, muTerm z v τ n) =
        1 / (1 - Complex.exp ((2 * π * I) * z)) + tail₂ z := by
      rw [(summable_muTerm hτ hz_lat (v := v)).tsum_eq_add_tsum_ite 0]
      congr 1; dsimp only [muTerm]
      simp only [zpow_zero, Int.cast_zero, sq, mul_zero, add_zero, zero_mul, Complex.exp_zero,
        one_mul, zero_add]
    rw [sTransDiff_eq_mu_add_FR, appellLerchMu_def, appellLerchMu_def]
    change z * (((Complex.exp (π * I * (z / τ)) / jacobiThetaZwegers (v / τ) (-1 / τ)) *
        ∑' n : ℤ, muTerm (z / τ) (v / τ) (-1 / τ) n +
      Complex.sqrt (-I * τ) * Complex.exp (-π * I * (z - v) ^ 2 / τ) *
        ((Complex.exp (π * I * z) / jacobiThetaZwegers v τ) *
          ∑' n : ℤ, muTerm z v τ n)) + (I / 2) * zwegersFR τ (z - v)) = _
    rw [hsplit₁, hsplit₂]; dsimp only [P₁, P₂, H]; ring
  have hcont_H : ContinuousAt H 0 := by
    have ht1 : ContinuousAt tail₁ 0 :=
      (DifferentiableAt.comp (g := fun w : ℂ ↦ ∑' n : ℤ, if n = 0 then (0 : ℂ) else
        muTerm w (v / τ) (-1 / τ) n) (f := fun w : ℂ ↦ w / τ) 0
        (by simpa [zero_div] using differentiableAt_muTail_zero (v := v / τ) hinv)
        (differentiableAt_id.div_const τ)).continuousAt
    have ht2 : ContinuousAt tail₂ 0 := (differentiableAt_muTail_zero (v := v) hτ).continuousAt
    have hFR : ContinuousAt (fun z : ℂ ↦ zwegersFR τ (z - v)) 0 :=
      (differentiable_zwegersFR hτ).continuous.continuousAt.comp
        (continuous_id.sub continuous_const).continuousAt
    have hc1 : ContinuousAt
        (fun z : ℂ ↦ Complex.exp (π * I * (z / τ)) / jacobiThetaZwegers (v / τ) (-1 / τ)) 0 :=
      ((Complex.continuous_exp.comp
        (continuous_const.mul (continuous_id.div_const τ))).div_const _).continuousAt
    have hc2 : ContinuousAt
        (fun z : ℂ ↦ Complex.sqrt (-I * τ) * Complex.exp (-π * I * (z - v) ^ 2 / τ) *
          (Complex.exp (π * I * z) / jacobiThetaZwegers v τ)) 0 :=
      ((continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).div_const τ))).mul
        ((Complex.continuous_exp.comp
          (continuous_const.mul continuous_id)).div_const _)).continuousAt
    exact ((hc1.mul ht1).add (hc2.mul ht2)).add (continuousAt_const.mul hFR)
  have hlim_H : Tendsto (fun z : ℂ ↦ z * H z) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).mul
      (hcont_H.tendsto.mono_left nhdsWithin_le_nhds)
  have h2pi_ne : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have h2pit_ne : (2 * π * I / τ : ℂ) ≠ 0 := div_ne_zero h2pi_ne hτ₀
  have hlim_P₁ : Tendsto P₁ (𝓝[≠] 0)
      (𝓝 ((1 / jacobiThetaZwegers (v / τ) (-1 / τ)) * (-(2 * π * I / τ))⁻¹)) := by
    have hc : ContinuousAt
        (fun z : ℂ ↦ Complex.exp (π * I * (z / τ)) / jacobiThetaZwegers (v / τ) (-1 / τ)) 0 :=
      ((Complex.continuous_exp.comp
        (continuous_const.mul (continuous_id.div_const τ))).div_const _).continuousAt
    have h := (hc.tendsto.mono_left nhdsWithin_le_nhds).mul (tendsto_div_one_sub_exp h2pit_ne)
    simpa [P₁] using h
  have hlim_P₂ : Tendsto P₂ (𝓝[≠] 0)
      (𝓝 ((Complex.sqrt (-I * τ) * Complex.exp (-π * I * v ^ 2 / τ) *
        (1 / jacobiThetaZwegers v τ)) * (-(2 * π * I))⁻¹)) := by
    have hc : ContinuousAt
        (fun z : ℂ ↦ Complex.sqrt (-I * τ) * Complex.exp (-π * I * (z - v) ^ 2 / τ) *
          (Complex.exp (π * I * z) / jacobiThetaZwegers v τ)) 0 :=
      ((continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).div_const τ))).mul
        ((Complex.continuous_exp.comp
          (continuous_const.mul continuous_id)).div_const _)).continuousAt
    have h := (hc.tendsto.mono_left nhdsWithin_le_nhds).mul (tendsto_div_one_sub_exp h2pi_ne)
    simpa [P₂] using h
  have hcancel : (1 / jacobiThetaZwegers (v / τ) (-1 / τ)) * (-(2 * π * I / τ))⁻¹ +
      (Complex.sqrt (-I * τ) * Complex.exp (-π * I * v ^ 2 / τ) *
        (1 / jacobiThetaZwegers v τ)) * (-(2 * π * I))⁻¹ = 0 := by
    rw [jacobiThetaZwegers_neg_one_div v hτ]
    have hθv : jacobiThetaZwegers v τ ≠ 0 := jacobiThetaZwegers_ne_zero hτ hv
    have hsq : Complex.sqrt (-I * τ) ^ 2 = -I * τ := Complex.sq_sqrt (-I * τ)
    have hsq_ne : Complex.sqrt (-I * τ) ≠ 0 := fun hzero ↦ by
      rw [hzero, zero_pow two_ne_zero] at hsq
      exact mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ₀ hsq.symm
    have hexp_ne : Complex.exp (π * I * v ^ 2 / τ) ≠ 0 := Complex.exp_ne_zero _
    have hexp_neg : Complex.exp (-π * I * v ^ 2 / τ) = (Complex.exp (π * I * v ^ 2 / τ))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    have hpi_ne : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hnum_zero : τ - I * Complex.sqrt (-I * τ) ^ 2 = 0 := by
      rw [hsq]; ring_nf; rw [I_sq]; ring
    rw [hexp_neg]
    have hden_ne : (-I * Complex.sqrt (-I * τ) * Complex.exp (π * I * v ^ 2 / τ) *
        jacobiThetaZwegers v τ) * (2 * π * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hsq_ne)
        hexp_ne) hθv) h2pi_ne
    apply mul_left_cancel₀ hden_ne
    rw [mul_zero]
    have hlhs : (-I * Complex.sqrt (-I * τ) * Complex.exp (π * I * v ^ 2 / τ) *
        jacobiThetaZwegers v τ) * (2 * π * I) *
        (1 / (-I * Complex.sqrt (-I * τ) * Complex.exp (π * I * v ^ 2 / τ) *
          jacobiThetaZwegers v τ) * (-(2 * π * I / τ))⁻¹ +
        Complex.sqrt (-I * τ) * (Complex.exp (π * I * v ^ 2 / τ))⁻¹ *
          (1 / jacobiThetaZwegers v τ) * (-(2 * π * I))⁻¹) =
        -(τ - I * Complex.sqrt (-I * τ) ^ 2) := by
      set s : ℂ := Complex.sqrt (-I * τ)
      field_simp [hθv, hsq_ne, hexp_ne, hpi_ne, I_ne_zero, hτ₀]
      ring
    rw [hlhs, hnum_zero, neg_zero]
  have hlim_P : Tendsto (fun z : ℂ ↦ P₁ z + P₂ z) (𝓝[≠] 0) (𝓝 0) := by
    have hadd := hlim_P₁.add hlim_P₂
    rwa [hcancel] at hadd
  have hlim_all : Tendsto (fun z : ℂ ↦ (P₁ z + P₂ z) + z * H z) (𝓝[≠] 0) (𝓝 0) := by
    simpa using hlim_P.add hlim_H
  exact hlim_all.congr' hev.symm

private lemma sTransProd_isLittleO_zero {v τ : ℂ} (hτ : 0 < τ.im)
    (hv : ∀ m l : ℤ, v ≠ m * τ + l) :
    (fun z : ℂ ↦ sTransProd v τ z - sTransProd v τ 0) =o[𝓝[≠] 0] fun z : ℂ ↦ (z - 0)⁻¹ := by
  have hinv : 0 < (-1 / τ).im := im_neg_one_div_pos hτ
  have hθ_cont : ContinuousAt (fun z : ℂ ↦ jacobiThetaZwegers ((z - v) / τ) (-1 / τ)) 0 :=
    ((differentiable_jacobiThetaZwegers hinv).continuous.comp
      ((continuous_id.sub continuous_const).div_const τ)).continuousAt
  have hmul_Q : Tendsto (fun z : ℂ ↦ z * sTransProd v τ z) (𝓝[≠] 0) (𝓝 0) := by
    have hprod := (tendsto_mul_sTransDiff_zero hτ hv).mul
      (hθ_cont.tendsto.mono_left nhdsWithin_le_nhds)
    simpa [sTransProd, mul_assoc] using hprod
  have hmul_c : Tendsto (fun z : ℂ ↦ z * sTransProd v τ 0) (𝓝[≠] 0) (𝓝 0) := by
    have hid : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) :=
      (continuousAt_id (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa using hid.mul (tendsto_const_nhds (x := sTransProd v τ 0))
  have hsub : Tendsto (fun z : ℂ ↦ (sTransProd v τ z - sTransProd v τ 0) / (z - 0)⁻¹)
      (𝓝[≠] 0) (𝓝 0) := by
    have h := hmul_Q.sub hmul_c
    rw [sub_zero] at h
    refine h.congr fun z ↦ ?_
    simp [div_inv_eq_mul]; ring
  exact (Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [self_mem_nhdsWithin] with z hz hinv0
    exfalso; exact inv_ne_zero (sub_ne_zero.mpr hz) hinv0)).mpr hsub

/-- Modular $S$-transformation of Zwegers' completed Appell–Lerch function:
$\widetilde{\mu}(u/\tau, v/\tau; -1/\tau) =
-\sqrt{-i\tau}\, e^{-\pi i (u - v)^2 / \tau} \widetilde{\mu}(u, v; \tau)$. -/
theorem completedMu_neg_one_div {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : ∀ m l : ℤ, u ≠ m * τ + l) (hv : ∀ m l : ℤ, v ≠ m * τ + l) :
    completedMu (u / τ) (v / τ) (-1 / τ) =
      -Complex.sqrt (-I * τ) * Complex.exp (-π * I * (u - v) ^ 2 / τ) * completedMu u v τ := by
  classical
  let c₀ : ℂ := limUnder (𝓝[≠] 0) (sTransProd v τ)
  let Qext : ℂ → ℂ := fun w ↦ if ∃ m l : ℤ, w = m * τ + l then c₀ else sTransProd v τ w
  have hQext_add_one : ∀ w : ℂ, Qext (w + 1) = Qext w := by
    intro w
    dsimp only [Qext]
    by_cases hw : ∃ m l : ℤ, w = m * τ + l
    · obtain ⟨m, l, rfl⟩ := hw
      have hw0 : ∃ m' l' : ℤ, (m : ℂ) * τ + (l : ℂ) = m' * τ + l' := ⟨m, l, rfl⟩
      have hw1 : ∃ m' l' : ℤ, (m : ℂ) * τ + (l : ℂ) + 1 = m' * τ + l' :=
        ⟨m, l + 1, by push_cast; ring⟩
      simp only [hw0, hw1, ite_true]
    · have hw1 : ¬ ∃ m l : ℤ, w + 1 = m * τ + l := by
        rintro ⟨m, l, heq⟩; exact hw ⟨m, l - 1, by push_cast; linear_combination heq⟩
      simp only [hw, hw1, ite_false]
      push Not at hw
      exact sTransProd_add_one hτ hw hv
  have hQext_add_tau : ∀ w : ℂ, Qext (w + τ) = Qext w := by
    intro w
    dsimp only [Qext]
    by_cases hw : ∃ m l : ℤ, w = m * τ + l
    · obtain ⟨m, l, rfl⟩ := hw
      have hw0 : ∃ m' l' : ℤ, (m : ℂ) * τ + (l : ℂ) = m' * τ + l' := ⟨m, l, rfl⟩
      have hw1 : ∃ m' l' : ℤ, (m : ℂ) * τ + (l : ℂ) + τ = m' * τ + l' :=
        ⟨m + 1, l, by push_cast; ring⟩
      simp only [hw0, hw1, ite_true]
    · have hw1 : ¬ ∃ m l : ℤ, w + τ = m * τ + l := by
        rintro ⟨m, l, heq⟩; exact hw ⟨m - 1, l, by push_cast; linear_combination heq⟩
      simp only [hw, hw1, ite_false]
      push Not at hw
      exact sTransProd_add_tau hτ hw hv
  have hQext_add_int : ∀ (w : ℂ) (l : ℤ), Qext (w + l) = Qext w := by
    intro w l
    induction l using Int.induction_on with
    | zero => simp
    | succ k ih =>
      push_cast at ih ⊢; rw [← add_assoc, hQext_add_one, ih]
    | pred k ih =>
      have hstep := hQext_add_one (w - (k : ℂ) - 1)
      rw [show w - (k : ℂ) - 1 + 1 = w - (k : ℂ) by ring] at hstep
      push_cast at ih ⊢
      rw [show w + (-(k : ℂ) - 1) = w - (k : ℂ) - 1 by ring, ← hstep,
        show w - (k : ℂ) = w + -(k : ℂ) by ring, ih]
  have hQext_add_int_tau : ∀ (w : ℂ) (m : ℤ), Qext (w + m * τ) = Qext w := by
    intro w m
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      push_cast at ih ⊢
      rw [show w + ((k : ℂ) + 1) * τ = (w + (k : ℂ) * τ) + τ by ring, hQext_add_tau, ih]
    | pred k ih =>
      have hstep := hQext_add_tau (w - (k : ℂ) * τ - τ)
      rw [show w - (k : ℂ) * τ - τ + τ = w - (k : ℂ) * τ by ring] at hstep
      push_cast at ih ⊢
      rw [show w + (-(k : ℂ) - 1) * τ = w - (k : ℂ) * τ - τ by ring, ← hstep,
        show w - (k : ℂ) * τ = w + -(k : ℂ) * τ by ring, ih]
  have hQext_add_lattice : ∀ (w : ℂ) (m l : ℤ), Qext (w + m * τ + l) = Qext w := fun w m l ↦ by
    rw [hQext_add_int, hQext_add_int_tau]
  have hdiff_zero : DifferentiableAt ℂ Qext 0 := by
    obtain ⟨r, hr, havoid⟩ := exists_radius_zero_punctured_lattice_avoid hτ
    have hdon : DifferentiableOn ℂ (sTransProd v τ) (Metric.ball (0 : ℂ) r \ {0}) := fun w hw ↦
      (differentiableAt_sTransProd hτ (havoid w hw.1 hw.2)).differentiableWithinAt
    have hupd : DifferentiableOn ℂ (Function.update (sTransProd v τ) 0 c₀)
        (Metric.ball (0 : ℂ) r) :=
      Complex.differentiableOn_update_limUnder_of_isLittleO (Metric.ball_mem_nhds 0 hr) hdon
        (sTransProd_isLittleO_zero hτ hv)
    refine (hupd.differentiableAt (Metric.ball_mem_nhds 0 hr)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with w hw
    by_cases hw0 : w = 0
    · subst hw0
      have hmem : ∃ m l : ℤ, (0 : ℂ) = m * τ + l := ⟨0, 0, by simp⟩
      simp [Qext, hmem]
    · have hnot : ¬ ∃ m l : ℤ, w = m * τ + l := by
        rintro ⟨m, l, heq⟩; exact havoid w hw hw0 m l heq
      simp [Qext, hnot, hw0]
  have hdiff_Qext : Differentiable ℂ Qext := by
    intro w
    by_cases hw : ∃ m l : ℤ, w = m * τ + l
    · obtain ⟨m, l, rfl⟩ := hw
      have heq : Qext = fun z ↦ Qext (z - ((m : ℂ) * τ + (l : ℂ))) := by
        ext z
        have h := hQext_add_lattice (z - ((m : ℂ) * τ + (l : ℂ))) m l
        rw [show z - ((m : ℂ) * τ + (l : ℂ)) + (m : ℂ) * τ + (l : ℂ) = z by ring] at h
        exact h
      rw [heq]
      exact DifferentiableAt.comp (g := Qext) (f := fun z : ℂ ↦ z - ((m : ℂ) * τ + (l : ℂ)))
        ((m : ℂ) * τ + (l : ℂ)) (by simpa using hdiff_zero) (differentiableAt_id.sub_const _)
    · push Not at hw
      obtain ⟨r, hr, havoid⟩ := exists_radius_lattice_avoid hτ hw
      refine (differentiableAt_sTransProd (v := v) hτ hw).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds w hr] with z hz
      have hnot : ¬ ∃ m l : ℤ, z = m * τ + l := by
        rintro ⟨m, l, heq⟩; exact havoid z hz m l heq
      simp [Qext, hnot]
  have hbdd : Bornology.IsBounded (Set.range Qext) := by
    let K : Set ℂ := (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * τ) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    have hK_cpt : IsCompact K :=
      (isCompact_Icc.prod isCompact_Icc).image
        ((Complex.continuous_ofReal.comp continuous_fst).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    refine (hK_cpt.image hdiff_Qext.continuous).isBounded.subset ?_
    rintro _ ⟨w, rfl⟩
    let y : ℝ := w.im / τ.im
    let m : ℤ := ⌊y⌋
    let t : ℝ := y - m
    let x : ℝ := w.re - y * τ.re
    let l : ℤ := ⌊x⌋
    let s : ℝ := x - l
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le y), by linarith [Int.lt_floor_add_one y]⟩
    have hw_eq : (s : ℂ) + (t : ℂ) * τ + (m : ℂ) * τ + (l : ℂ) = w := by
      apply Complex.ext
      · simp only [add_re, mul_re, ofReal_re, ofReal_im, intCast_re, intCast_im, zero_mul, sub_zero]
        dsimp only [s, t, x]; ring
      · simp only [add_im, mul_im, ofReal_re, ofReal_im, intCast_re, intCast_im, zero_mul, add_zero]
        dsimp only [t, y]; field_simp [hτ.ne']; ring
    refine ⟨(s : ℂ) + (t : ℂ) * τ, ⟨(s, t), ⟨hs_mem, ht_mem⟩, rfl⟩, ?_⟩
    rw [← hw_eq, hQext_add_lattice]
  have hQext_zero : ∀ w : ℂ, Qext w = 0 := by
    intro w
    rw [hdiff_Qext.apply_eq_apply_of_bounded hbdd w v]
    have hv_not : ¬ ∃ m l : ℤ, v = m * τ + l := by rintro ⟨m, l, heq⟩; exact hv m l heq
    have hθ0 : jacobiThetaZwegers 0 (-1 / τ) = 0 := by
      have hneg := jacobiThetaZwegers_neg 0 (-1 / τ)
      rw [neg_zero] at hneg; linear_combination hneg / 2
    simp [Qext, hv_not, sTransProd, hθ0]
  have hD_zero_avoid : ∀ w : ℂ, (∀ m l : ℤ, w ≠ m * τ + l) →
      (∀ m l : ℤ, w - v ≠ m * τ + l) → sTransDiff v τ w = 0 := by
    intro w hw hwv
    have hnot : ¬ ∃ m l : ℤ, w = m * τ + l := by rintro ⟨m, l, heq⟩; exact hw m l heq
    have hQw : sTransProd v τ w = 0 := by simpa [Qext, hnot] using hQext_zero w
    have hθ_ne : jacobiThetaZwegers ((w - v) / τ) (-1 / τ) ≠ 0 :=
      jacobiThetaZwegers_ne_zero (im_neg_one_div_pos hτ) (lattice_point_div_tau hτ hwv)
    exact (mul_eq_zero.mp hQw).resolve_right hθ_ne
  have hD_u : sTransDiff v τ u = 0 := by
    by_cases huv : ∀ m l : ℤ, u - v ≠ m * τ + l
    · exact hD_zero_avoid u hu huv
    · push Not at huv
      obtain ⟨m₀, l₀, huv_eq⟩ := huv
      obtain ⟨r₁, hr₁, havoid₁⟩ := exists_radius_lattice_avoid hτ hu
      obtain ⟨r₂, hr₂, havoid₂⟩ := exists_radius_zero_punctured_lattice_avoid hτ
      have hcont : ContinuousAt (sTransDiff v τ) u :=
        (differentiableAt_sTransDiff hτ hu).continuousAt
      have hlim_val : Tendsto (sTransDiff v τ) (𝓝[≠] u) (𝓝 (sTransDiff v τ u)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hlim_zero : Tendsto (sTransDiff v τ) (𝓝[≠] u) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds u (lt_min hr₁ hr₂)),
          self_mem_nhdsWithin] with w hw hwu
        have hw1 : w ∈ Metric.ball u r₁ := Metric.ball_subset_ball (min_le_left _ _) hw
        have hw2 : w - u ∈ Metric.ball (0 : ℂ) r₂ := by
          have hball : w ∈ Metric.ball u r₂ := Metric.ball_subset_ball (min_le_right _ _) hw
          simpa [Metric.mem_ball, dist_eq_norm] using hball
        have hwv_lat : ∀ m l : ℤ, w - v ≠ m * τ + l := fun m l heq ↦
          havoid₂ (w - u) hw2 (sub_ne_zero.mpr hwu) (m - m₀) (l - l₀)
            (by push_cast; linear_combination heq - huv_eq)
        exact (hD_zero_avoid w (havoid₁ w hw1) hwv_lat).symm
      exact tendsto_nhds_unique hlim_val hlim_zero
  dsimp only [sTransDiff] at hD_u
  linear_combination hD_u

/-! ### 3. Full $\mathrm{SL}_2(\mathbb{Z})$ Modularity (`propo:mutwidprops` (b)) -/

/-- Dedekind eta multiplier
$\nu(\eta; \gamma) = \frac{\eta((a\tau + b)/(c\tau + d))}{\sqrt{c\tau + d}\,\eta(\tau)}$
for $\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$. -/
noncomputable def etaMultiplier (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : ℂ) : ℂ :=
  ModularForm.eta (((γ 0 0 : ℂ) * τ + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ))) /
    (Complex.sqrt ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)) * ModularForm.eta τ)

lemma etaMultiplier_def (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : ℂ) :
    etaMultiplier γ τ =
      ModularForm.eta (((γ 0 0 : ℂ) * τ + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ))) /
        (Complex.sqrt ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)) * ModularForm.eta τ) := by rfl

private lemma dedekindEta_ne_zero_of_im_pos {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta τ ≠ 0 := by
  rw [dedekindEta_eq_exp_mul_eulerProd hτ]
  exact mul_ne_zero (Complex.exp_ne_zero _) (eulerProd_ne_zero (norm_exp_two_pi_I_lt_one hτ))

private lemma dedekindEta_add_one {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (τ + 1) = Complex.exp (π * I / 12) * ModularForm.eta τ := by
  have hτ1 : 0 < (τ + 1).im := by simpa using hτ
  rw [dedekindEta_eq_exp_mul_eulerProd hτ1, dedekindEta_eq_exp_mul_eulerProd hτ]
  have hq : Complex.exp (2 * π * I * (τ + 1)) = Complex.exp (2 * π * I * τ) := by
    rw [show 2 * π * I * (τ + 1) = 2 * π * I * τ + 2 * π * I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hpre : Complex.exp (2 * π * I * (τ + 1) / 24) =
      Complex.exp (π * I / 12) * Complex.exp (2 * π * I * τ / 24) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hq, hpre, mul_assoc]

private lemma sl2z_det_eq_one (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (γ 1 0 : ℂ) = 1 := by
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := Matrix.SpecialLinearGroup.det_coe γ
    rwa [Matrix.det_fin_two] at this
  exact_mod_cast hd

private lemma sl2z_denom_ne_zero (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) {τ : ℂ}
    (hτ : 0 < τ.im) : (γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ) ≠ 0 := by
  intro hzero
  have him : (γ 1 0 : ℝ) * τ.im = 0 := by
    have := congrArg Complex.im hzero; simpa using this
  have hc0 : (γ 1 0 : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right hτ.ne'
  have hc : (γ 1 0 : ℂ) = 0 := by exact_mod_cast hc0
  have hd : (γ 1 1 : ℂ) = 0 := by simpa [hc] using hzero
  have hdet := sl2z_det_eq_one γ
  rw [hc, hd] at hdet; norm_num at hdet

private lemma sl2z_im_pos (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < (((γ 0 0 : ℂ) * τ + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ))).im := by
  have hden := sl2z_denom_ne_zero γ hτ
  have hnorm_pos : 0 < Complex.normSq ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)) :=
    Complex.normSq_pos.mpr hden
  rw [Complex.div_im, ← sub_div]
  have hdet_r : (γ 0 0 : ℝ) * (γ 1 1 : ℝ) - (γ 0 1 : ℝ) * (γ 1 0 : ℝ) = 1 := by
    have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have := Matrix.SpecialLinearGroup.det_coe γ
      rwa [Matrix.det_fin_two] at this
    exact_mod_cast hd
  have hnum : ((γ 0 0 : ℂ) * τ + (γ 0 1 : ℂ)).im * ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)).re -
      ((γ 0 0 : ℂ) * τ + (γ 0 1 : ℂ)).re * ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)).im = τ.im := by
    simp only [add_im, add_re, mul_im, mul_re, intCast_re, intCast_im, zero_mul, add_zero, sub_zero]
    linear_combination τ.im * hdet_r
  rw [hnum]
  exact div_pos hτ hnorm_pos

private lemma sl2z_lattice_avoid (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) {u τ : ℂ}
    (hτ : 0 < τ.im) (hu : ∀ m l : ℤ, u ≠ m * τ + l) :
    ∀ m l : ℤ,
      u / ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)) ≠
        m * (((γ 0 0 : ℂ) * τ + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ))) + l := by
  have hden := sl2z_denom_ne_zero γ hτ
  intro m l heq
  apply hu (m * γ 0 0 + l * γ 1 0) (m * γ 0 1 + l * γ 1 1)
  have hmul := congrArg (· * ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ))) heq
  rw [div_mul_cancel₀ u hden] at hmul
  rw [hmul, add_mul, mul_assoc, div_mul_cancel₀ _ hden]
  push_cast; ring

private lemma sl2z_mul_action (γ₁ γ₂ : Matrix.SpecialLinearGroup (Fin 2) ℤ) {τ : ℂ}
    (hτ : 0 < τ.im) :
    let w₂ : ℂ := (γ₂ 1 0 : ℂ) * τ + (γ₂ 1 1 : ℂ)
    let τ₂ : ℂ := ((γ₂ 0 0 : ℂ) * τ + (γ₂ 0 1 : ℂ)) / w₂
    let w₁ : ℂ := (γ₁ 1 0 : ℂ) * τ₂ + (γ₁ 1 1 : ℂ)
    w₁ * w₂ = ((γ₁ * γ₂) 1 0 : ℂ) * τ + ((γ₁ * γ₂) 1 1 : ℂ) ∧
      ((γ₁ 0 0 : ℂ) * τ₂ + (γ₁ 0 1 : ℂ)) / w₁ =
        (((γ₁ * γ₂) 0 0 : ℂ) * τ + ((γ₁ * γ₂) 0 1 : ℂ)) /
          (((γ₁ * γ₂) 1 0 : ℂ) * τ + ((γ₁ * γ₂) 1 1 : ℂ)) := by
  have hw₂ : (γ₂ 1 0 : ℂ) * τ + (γ₂ 1 1 : ℂ) ≠ 0 := sl2z_denom_ne_zero γ₂ hτ
  have hw₁₂ : ((γ₁ * γ₂) 1 0 : ℂ) * τ + ((γ₁ * γ₂) 1 1 : ℂ) ≠ 0 :=
    sl2z_denom_ne_zero (γ₁ * γ₂) hτ
  have h00 : ((γ₁ * γ₂) 0 0 : ℂ) =
      (γ₁ 0 0 : ℂ) * (γ₂ 0 0 : ℂ) + (γ₁ 0 1 : ℂ) * (γ₂ 1 0 : ℂ) := by
    have : (γ₁ * γ₂) 0 0 = γ₁ 0 0 * γ₂ 0 0 + γ₁ 0 1 * γ₂ 1 0 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact_mod_cast this
  have h01 : ((γ₁ * γ₂) 0 1 : ℂ) =
      (γ₁ 0 0 : ℂ) * (γ₂ 0 1 : ℂ) + (γ₁ 0 1 : ℂ) * (γ₂ 1 1 : ℂ) := by
    have : (γ₁ * γ₂) 0 1 = γ₁ 0 0 * γ₂ 0 1 + γ₁ 0 1 * γ₂ 1 1 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact_mod_cast this
  have h10 : ((γ₁ * γ₂) 1 0 : ℂ) =
      (γ₁ 1 0 : ℂ) * (γ₂ 0 0 : ℂ) + (γ₁ 1 1 : ℂ) * (γ₂ 1 0 : ℂ) := by
    have : (γ₁ * γ₂) 1 0 = γ₁ 1 0 * γ₂ 0 0 + γ₁ 1 1 * γ₂ 1 0 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact_mod_cast this
  have h11 : ((γ₁ * γ₂) 1 1 : ℂ) =
      (γ₁ 1 0 : ℂ) * (γ₂ 0 1 : ℂ) + (γ₁ 1 1 : ℂ) * (γ₂ 1 1 : ℂ) := by
    have : (γ₁ * γ₂) 1 1 = γ₁ 1 0 * γ₂ 0 1 + γ₁ 1 1 * γ₂ 1 1 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact_mod_cast this
  have hprod : ((γ₁ 1 0 : ℂ) * (((γ₂ 0 0 : ℂ) * τ + (γ₂ 0 1 : ℂ)) /
      ((γ₂ 1 0 : ℂ) * τ + (γ₂ 1 1 : ℂ))) + (γ₁ 1 1 : ℂ)) *
      ((γ₂ 1 0 : ℂ) * τ + (γ₂ 1 1 : ℂ)) =
      ((γ₁ * γ₂) 1 0 : ℂ) * τ + ((γ₁ * γ₂) 1 1 : ℂ) := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hw₂, h10, h11]; ring
  refine ⟨hprod, ?_⟩
  have hw₁ : (γ₁ 1 0 : ℂ) * (((γ₂ 0 0 : ℂ) * τ + (γ₂ 0 1 : ℂ)) /
      ((γ₂ 1 0 : ℂ) * τ + (γ₂ 1 1 : ℂ))) + (γ₁ 1 1 : ℂ) ≠ 0 := fun hzero ↦
    hw₁₂ (by rw [← hprod, hzero, zero_mul])
  rw [div_eq_div_iff hw₁ hw₁₂, ← hprod]
  have hnum : ((γ₁ 0 0 : ℂ) * (((γ₂ 0 0 : ℂ) * τ + (γ₂ 0 1 : ℂ)) /
      ((γ₂ 1 0 : ℂ) * τ + (γ₂ 1 1 : ℂ))) + (γ₁ 0 1 : ℂ)) *
      ((γ₂ 1 0 : ℂ) * τ + (γ₂ 1 1 : ℂ)) =
      ((γ₁ * γ₂) 0 0 : ℂ) * τ + ((γ₁ * γ₂) 0 1 : ℂ) := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hw₂, h00, h01]; ring
  linear_combination (γ₁ 1 0 * ((γ₂ 0 0 * τ + γ₂ 0 1) / (γ₂ 1 0 * τ + γ₂ 1 1)) + γ₁ 1 1) * hnum

private def sl2zModCocycleProp (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Prop :=
  ∀ {u v τ : ℂ}, 0 < τ.im → (∀ m l : ℤ, u ≠ m * τ + l) → (∀ m l : ℤ, v ≠ m * τ + l) →
    let a : ℂ := γ 0 0
    let b : ℂ := γ 0 1
    let c : ℂ := γ 1 0
    let d : ℂ := γ 1 1
    completedMu (u / (c * τ + d)) (v / (c * τ + d)) ((a * τ + b) / (c * τ + d)) =
      ((c * τ + d) ^ 2 * (ModularForm.eta τ) ^ 3 /
          (ModularForm.eta ((a * τ + b) / (c * τ + d))) ^ 3) *
        Complex.exp (-π * I * c * (u - v) ^ 2 / (c * τ + d)) * completedMu u v τ

private lemma sl2zModCocycleProp_one : sl2zModCocycleProp 1 := by
  intro u v τ hτ _ _
  have hη : ModularForm.eta τ ≠ 0 := dedekindEta_ne_zero_of_im_pos hτ
  have h00 : ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) 0 0 : ℂ) = 1 := by simp
  have h01 : ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) 0 1 : ℂ) = 0 := by simp
  have h10 : ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) 1 0 : ℂ) = 0 := by simp
  have h11 : ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) 1 1 : ℂ) = 1 := by simp
  dsimp only; rw [h00, h01, h10, h11]; simp [pow_ne_zero 3 hη]

private lemma sl2zModCocycleProp_S : sl2zModCocycleProp ModularGroup.S := by
  intro u v τ hτ hu hv
  have hτ₀ : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hη : ModularForm.eta τ ≠ 0 := dedekindEta_ne_zero_of_im_pos hτ
  have h00 : (ModularGroup.S 0 0 : ℂ) = 0 := by
    have : ModularGroup.S 0 0 = 0 := by simp [ModularGroup.coe_S]
    exact_mod_cast this
  have h01 : (ModularGroup.S 0 1 : ℂ) = -1 := by
    have : ModularGroup.S 0 1 = -1 := by simp [ModularGroup.coe_S]
    exact_mod_cast this
  have h10 : (ModularGroup.S 1 0 : ℂ) = 1 := by
    have : ModularGroup.S 1 0 = 1 := by simp [ModularGroup.coe_S]
    exact_mod_cast this
  have h11 : (ModularGroup.S 1 1 : ℂ) = 0 := by
    have : ModularGroup.S 1 1 = 0 := by simp [ModularGroup.coe_S]
    exact_mod_cast this
  dsimp only; rw [h00, h01, h10, h11]
  simp only [zero_mul, zero_add, one_mul, add_zero, mul_one]
  rw [completedMu_neg_one_div hτ hu hv, dedekindEta_neg_one_div hτ]
  have hsq : Complex.sqrt (-I * τ) ^ 2 = -I * τ := Complex.sq_sqrt (-I * τ)
  have hsq_ne : Complex.sqrt (-I * τ) ≠ 0 := fun hzero ↦ by
    rw [hzero, zero_pow two_ne_zero] at hsq
    exact mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ₀ hsq.symm
  have hfac : τ ^ 2 * ModularForm.eta τ ^ 3 / (Complex.sqrt (-I * τ) * ModularForm.eta τ) ^ 3 =
      -Complex.sqrt (-I * τ) := by
    rw [mul_pow, div_eq_iff (mul_ne_zero (pow_ne_zero 3 hsq_ne) (pow_ne_zero 3 hη))]
    have h4 : Complex.sqrt (-I * τ) ^ 4 = -τ ^ 2 := by
      calc Complex.sqrt (-I * τ) ^ 4 = (Complex.sqrt (-I * τ) ^ 2) ^ 2 := by ring
        _ = (-I * τ) ^ 2 := by rw [hsq]
        _ = -τ ^ 2 := by ring_nf; rw [I_sq]; ring
    linear_combination ModularForm.eta τ ^ 3 * h4
  rw [hfac]

private lemma sl2zModCocycleProp_T : sl2zModCocycleProp ModularGroup.T := by
  intro u v τ hτ _ _
  have hη : ModularForm.eta τ ≠ 0 := dedekindEta_ne_zero_of_im_pos hτ
  have h00 : (ModularGroup.T 0 0 : ℂ) = 1 := by
    have : ModularGroup.T 0 0 = 1 := by simp [ModularGroup.coe_T]
    exact_mod_cast this
  have h01 : (ModularGroup.T 0 1 : ℂ) = 1 := by
    have : ModularGroup.T 0 1 = 1 := by simp [ModularGroup.coe_T]
    exact_mod_cast this
  have h10 : (ModularGroup.T 1 0 : ℂ) = 0 := by
    have : ModularGroup.T 1 0 = 0 := by simp [ModularGroup.coe_T]
    exact_mod_cast this
  have h11 : (ModularGroup.T 1 1 : ℂ) = 1 := by
    have : ModularGroup.T 1 1 = 1 := by simp [ModularGroup.coe_T]
    exact_mod_cast this
  dsimp only; rw [h00, h01, h10, h11]
  simp only [one_mul, zero_mul, zero_add, div_one, mul_zero, Complex.exp_zero, one_pow, mul_one]
  rw [completedMu_add_one_tau u v τ, dedekindEta_add_one hτ]
  have hexp_ne : Complex.exp (π * I / 12) ≠ 0 := Complex.exp_ne_zero _
  have hfac : ModularForm.eta τ ^ 3 / (Complex.exp (π * I / 12) * ModularForm.eta τ) ^ 3 =
      Complex.exp (-π * I / 4) := by
    rw [mul_pow, div_eq_iff (mul_ne_zero (pow_ne_zero 3 hexp_ne) (pow_ne_zero 3 hη))]
    have hprod : Complex.exp (-π * I / 4) * Complex.exp (π * I / 12) ^ 3 = 1 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; push_cast
      rw [show -π * I / 4 + 3 * (π * I / 12) = 0 by ring, Complex.exp_zero]
    linear_combination -ModularForm.eta τ ^ 3 * hprod
  rw [hfac]

private lemma sl2zModCocycleProp_mul {γ₁ γ₂ : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (ih₁ : sl2zModCocycleProp γ₁) (ih₂ : sl2zModCocycleProp γ₂) :
    sl2zModCocycleProp (γ₁ * γ₂) := by
  intro u v τ hτ hu hv
  dsimp only
  set w₂ : ℂ := (γ₂ 1 0 : ℂ) * τ + (γ₂ 1 1 : ℂ)
  set τ₂ : ℂ := ((γ₂ 0 0 : ℂ) * τ + (γ₂ 0 1 : ℂ)) / w₂
  set w₁ : ℂ := (γ₁ 1 0 : ℂ) * τ₂ + (γ₁ 1 1 : ℂ)
  set τ₁ : ℂ := ((γ₁ 0 0 : ℂ) * τ₂ + (γ₁ 0 1 : ℂ)) / w₁
  have hw₂ : w₂ ≠ 0 := sl2z_denom_ne_zero γ₂ hτ
  have hτ₂ : 0 < τ₂.im := sl2z_im_pos γ₂ hτ
  have hw₁ : w₁ ≠ 0 := sl2z_denom_ne_zero γ₁ hτ₂
  have hact := sl2z_mul_action γ₁ γ₂ hτ
  have hw_prod : w₁ * w₂ = ((γ₁ * γ₂) 1 0 : ℂ) * τ + ((γ₁ * γ₂) 1 1 : ℂ) := hact.1
  have hτ₁_eq : τ₁ = (((γ₁ * γ₂) 0 0 : ℂ) * τ + ((γ₁ * γ₂) 0 1 : ℂ)) /
      (((γ₁ * γ₂) 1 0 : ℂ) * τ + ((γ₁ * γ₂) 1 1 : ℂ)) := hact.2
  have hu₂ : ∀ m l : ℤ, u / w₂ ≠ m * τ₂ + l := sl2z_lattice_avoid γ₂ hτ hu
  have hv₂ : ∀ m l : ℤ, v / w₂ ≠ m * τ₂ + l := sl2z_lattice_avoid γ₂ hτ hv
  have hstep1 := ih₁ hτ₂ hu₂ hv₂
  dsimp only at hstep1
  have hstep2 := ih₂ hτ hu hv
  dsimp only at hstep2
  rw [← hτ₁_eq, ← hw_prod]
  rw [show u / (w₁ * w₂) = u / w₂ / w₁ by rw [div_div, mul_comm],
    show v / (w₁ * w₂) = v / w₂ / w₁ by rw [div_div, mul_comm]]
  rw [hstep1, hstep2]
  have hη₂ : ModularForm.eta τ₂ ≠ 0 := dedekindEta_ne_zero_of_im_pos hτ₂
  have hη₁ : ModularForm.eta τ₁ ≠ 0 := dedekindEta_ne_zero_of_im_pos (sl2z_im_pos γ₁ hτ₂)
  have hpref : (w₁ ^ 2 * ModularForm.eta τ₂ ^ 3 / ModularForm.eta τ₁ ^ 3) *
      (w₂ ^ 2 * ModularForm.eta τ ^ 3 / ModularForm.eta τ₂ ^ 3) =
      (w₁ * w₂) ^ 2 * ModularForm.eta τ ^ 3 / ModularForm.eta τ₁ ^ 3 := by
    field_simp [hη₂, hη₁]
  have hc_mul : ((γ₁ * γ₂) 1 0 : ℂ) =
      (γ₁ 1 0 : ℂ) * (γ₂ 0 0 : ℂ) + (γ₁ 1 1 : ℂ) * (γ₂ 1 0 : ℂ) := by
    have : (γ₁ * γ₂) 1 0 = γ₁ 1 0 * γ₂ 0 0 + γ₁ 1 1 * γ₂ 1 0 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact_mod_cast this
  have hd_mul : ((γ₁ * γ₂) 1 1 : ℂ) =
      (γ₁ 1 0 : ℂ) * (γ₂ 0 1 : ℂ) + (γ₁ 1 1 : ℂ) * (γ₂ 1 1 : ℂ) := by
    have : (γ₁ * γ₂) 1 1 = γ₁ 1 0 * γ₂ 0 1 + γ₁ 1 1 * γ₂ 1 1 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact_mod_cast this
  have hdet₂ : (γ₂ 0 0 : ℂ) * (γ₂ 1 1 : ℂ) - (γ₂ 0 1 : ℂ) * (γ₂ 1 0 : ℂ) = 1 :=
    sl2z_det_eq_one γ₂
  have hexp_eq : Complex.exp (-π * I * (γ₁ 1 0 : ℂ) * (u / w₂ - v / w₂) ^ 2 / w₁) *
      Complex.exp (-π * I * (γ₂ 1 0 : ℂ) * (u - v) ^ 2 / w₂) =
      Complex.exp (-π * I * ((γ₁ * γ₂) 1 0 : ℂ) * (u - v) ^ 2 / (w₁ * w₂)) := by
    rw [← Complex.exp_add]; congr 1
    have hnum_rel : (γ₁ 1 0 : ℂ) + (γ₂ 1 0 : ℂ) * (w₁ * w₂) = ((γ₁ * γ₂) 1 0 : ℂ) * w₂ := by
      rw [hw_prod, hc_mul, hd_mul]; dsimp only [w₂]
      linear_combination -(γ₁ 1 0 : ℂ) * hdet₂
    have hfrac : (γ₁ 1 0 : ℂ) / (w₁ * w₂ ^ 2) + (γ₂ 1 0 : ℂ) / w₂ =
        ((γ₁ * γ₂) 1 0 : ℂ) / (w₁ * w₂) := by
      have hhw : w₁ * w₂ ≠ 0 := mul_ne_zero hw₁ hw₂
      rw [div_add_div _ _ (mul_ne_zero hw₁ (pow_ne_zero 2 hw₂)) hw₂,
        div_eq_div_iff (mul_ne_zero (mul_ne_zero hw₁ (pow_ne_zero 2 hw₂)) hw₂) hhw]
      linear_combination w₁ * w₂ ^ 2 * hnum_rel
    calc -π * I * (γ₁ 1 0 : ℂ) * (u / w₂ - v / w₂) ^ 2 / w₁ +
          -π * I * (γ₂ 1 0 : ℂ) * (u - v) ^ 2 / w₂
        = -π * I * (u - v) ^ 2 * ((γ₁ 1 0 : ℂ) / (w₁ * w₂ ^ 2) + (γ₂ 1 0 : ℂ) / w₂) := by
          rw [← sub_div, div_pow, mul_div_assoc, div_div, mul_comm (w₂ ^ 2) w₁]; ring
      _ = -π * I * (u - v) ^ 2 * (((γ₁ * γ₂) 1 0 : ℂ) / (w₁ * w₂)) := by rw [hfrac]
      _ = -π * I * ((γ₁ * γ₂) 1 0 : ℂ) * (u - v) ^ 2 / (w₁ * w₂) := by ring
  calc (w₁ ^ 2 * ModularForm.eta τ₂ ^ 3 / ModularForm.eta τ₁ ^ 3) *
        Complex.exp (-π * I * (γ₁ 1 0 : ℂ) * (u / w₂ - v / w₂) ^ 2 / w₁) *
        ((w₂ ^ 2 * ModularForm.eta τ ^ 3 / ModularForm.eta τ₂ ^ 3) *
          Complex.exp (-π * I * (γ₂ 1 0 : ℂ) * (u - v) ^ 2 / w₂) * completedMu u v τ)
      = ((w₁ ^ 2 * ModularForm.eta τ₂ ^ 3 / ModularForm.eta τ₁ ^ 3) *
          (w₂ ^ 2 * ModularForm.eta τ ^ 3 / ModularForm.eta τ₂ ^ 3)) *
        (Complex.exp (-π * I * (γ₁ 1 0 : ℂ) * (u / w₂ - v / w₂) ^ 2 / w₁) *
          Complex.exp (-π * I * (γ₂ 1 0 : ℂ) * (u - v) ^ 2 / w₂)) *
        completedMu u v τ := by ring
    _ = _ := by rw [hpref, hexp_eq]

private lemma sl2zModCocycleProp_inv {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (ih : sl2zModCocycleProp γ) : sl2zModCocycleProp γ⁻¹ := by
  intro u v τ hτ hu hv
  dsimp only
  set w₂ : ℂ := (γ⁻¹ 1 0 : ℂ) * τ + (γ⁻¹ 1 1 : ℂ)
  set τ₂ : ℂ := ((γ⁻¹ 0 0 : ℂ) * τ + (γ⁻¹ 0 1 : ℂ)) / w₂
  set w₁ : ℂ := (γ 1 0 : ℂ) * τ₂ + (γ 1 1 : ℂ)
  have hw₂ : w₂ ≠ 0 := sl2z_denom_ne_zero γ⁻¹ hτ
  have hτ₂ : 0 < τ₂.im := sl2z_im_pos γ⁻¹ hτ
  have hw₁ : w₁ ≠ 0 := sl2z_denom_ne_zero γ hτ₂
  have hact := sl2z_mul_action γ γ⁻¹ hτ
  have h10_one : (((γ * γ⁻¹) 1 0 : ℤ) : ℂ) = 0 := by rw [mul_inv_cancel]; simp
  have h11_one : (((γ * γ⁻¹) 1 1 : ℤ) : ℂ) = 1 := by rw [mul_inv_cancel]; simp
  have h00_one : (((γ * γ⁻¹) 0 0 : ℤ) : ℂ) = 1 := by rw [mul_inv_cancel]; simp
  have h01_one : (((γ * γ⁻¹) 0 1 : ℤ) : ℂ) = 0 := by rw [mul_inv_cancel]; simp
  have hw_prod : w₁ * w₂ = 1 := by
    have h1 := hact.1
    rw [h10_one, h11_one, zero_mul, zero_add] at h1
    exact h1
  have hτ₁_eq : ((γ 0 0 : ℂ) * τ₂ + (γ 0 1 : ℂ)) / w₁ = τ := by
    have h2 := hact.2
    rw [h00_one, h01_one, h10_one, h11_one, one_mul, add_zero, zero_mul, zero_add, div_one] at h2
    exact h2
  have hu₂ : ∀ m l : ℤ, u / w₂ ≠ m * τ₂ + l := sl2z_lattice_avoid γ⁻¹ hτ hu
  have hv₂ : ∀ m l : ℤ, v / w₂ ≠ m * τ₂ + l := sl2z_lattice_avoid γ⁻¹ hτ hv
  have hstep := ih hτ₂ hu₂ hv₂
  dsimp only at hstep
  have hu_back : u / w₂ / w₁ = u := by rw [div_div, mul_comm, hw_prod, div_one]
  have hv_back : v / w₂ / w₁ = v := by rw [div_div, mul_comm, hw_prod, div_one]
  rw [hu_back, hv_back, hτ₁_eq] at hstep
  have hη : ModularForm.eta τ ≠ 0 := dedekindEta_ne_zero_of_im_pos hτ
  have hη₂ : ModularForm.eta τ₂ ≠ 0 := dedekindEta_ne_zero_of_im_pos hτ₂
  have hc_inv : (γ⁻¹ 1 0 : ℂ) = -(γ 1 0 : ℂ) := by
    have : γ⁻¹ 1 0 = -(γ 1 0) := by
      simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    exact_mod_cast this
  have hfac_prod : (w₂ ^ 2 * ModularForm.eta τ ^ 3 / ModularForm.eta τ₂ ^ 3) *
      (w₁ ^ 2 * ModularForm.eta τ₂ ^ 3 / ModularForm.eta τ ^ 3) = 1 := by
    have hsq : w₂ ^ 2 * w₁ ^ 2 = 1 := by
      calc w₂ ^ 2 * w₁ ^ 2 = (w₁ * w₂) ^ 2 := by ring
        _ = 1 := by rw [hw_prod, one_pow]
    field_simp [hη, hη₂]; exact hsq
  have hexp_prod : Complex.exp (-π * I * (γ⁻¹ 1 0 : ℂ) * (u - v) ^ 2 / w₂) *
      Complex.exp (-π * I * (γ 1 0 : ℂ) * (u / w₂ - v / w₂) ^ 2 / w₁) = 1 := by
    rw [← Complex.exp_add, hc_inv]
    have harg : -π * I * -(γ 1 0 : ℂ) * (u - v) ^ 2 / w₂ +
        -π * I * (γ 1 0 : ℂ) * (u / w₂ - v / w₂) ^ 2 / w₁ = 0 := by
      field_simp [hw₁, hw₂]
      have : w₁ * w₂ - 1 = 0 := sub_eq_zero.mpr hw_prod
      linear_combination π * I * (γ 1 0 : ℂ) * (u - v) ^ 2 * this
    rw [harg, Complex.exp_zero]
  rw [hstep]
  calc completedMu (u / w₂) (v / w₂) τ₂
      = 1 * 1 * completedMu (u / w₂) (v / w₂) τ₂ := by ring
    _ = ((w₂ ^ 2 * ModularForm.eta τ ^ 3 / ModularForm.eta τ₂ ^ 3) *
          (w₁ ^ 2 * ModularForm.eta τ₂ ^ 3 / ModularForm.eta τ ^ 3)) *
        (Complex.exp (-π * I * (γ⁻¹ 1 0 : ℂ) * (u - v) ^ 2 / w₂) *
          Complex.exp (-π * I * (γ 1 0 : ℂ) * (u / w₂ - v / w₂) ^ 2 / w₁)) *
        completedMu (u / w₂) (v / w₂) τ₂ := by rw [hfac_prod, hexp_prod]
    _ = _ := by ring

/-- Proposition 2.2(b) (`propo:mutwidprops` (b)): full $\mathrm{SL}_2(\mathbb{Z})$ modular
transformation law for Zwegers' completed Appell–Lerch function $\widetilde{\mu}(u, v; \tau)$
with multiplier $\nu(\eta; \gamma)^{-3} \sqrt{c\tau + d}$. -/
theorem completedMu_modular (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) {u v τ : ℂ}
    (hτ : 0 < τ.im) (hu : ∀ m l : ℤ, u ≠ m * τ + l) (hv : ∀ m l : ℤ, v ≠ m * τ + l) :
    let a : ℂ := γ 0 0
    let b : ℂ := γ 0 1
    let c : ℂ := γ 1 0
    let d : ℂ := γ 1 1
    completedMu (u / (c * τ + d)) (v / (c * τ + d)) ((a * τ + b) / (c * τ + d)) =
      (etaMultiplier γ τ)⁻¹ ^ 3 * Complex.sqrt (c * τ + d) *
        Complex.exp (-π * I * c * (u - v) ^ 2 / (c * τ + d)) * completedMu u v τ := by
  have hmem : γ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} :
      Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) := by
    rw [_root_.SpecialLinearGroup.SL2Z_generators]
    exact Subgroup.mem_top γ
  have hcocycle : sl2zModCocycleProp γ := by
    refine Subgroup.closure_induction
      (p := fun g _ ↦ sl2zModCocycleProp g) ?_ sl2zModCocycleProp_one
      (fun _ _ _ _ ih₁ ih₂ ↦ sl2zModCocycleProp_mul ih₁ ih₂)
      (fun _ _ ih ↦ sl2zModCocycleProp_inv ih) hmem
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hT
    · exact sl2zModCocycleProp_S
    · rw [Set.mem_singleton_iff.mp hT]
      exact sl2zModCocycleProp_T
  have hmain := hcocycle hτ hu hv
  dsimp only at hmain ⊢
  rw [hmain]
  have hw : (γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ) ≠ 0 := sl2z_denom_ne_zero γ hτ
  have hsq : Complex.sqrt ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)) ^ 2 = (γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ) :=
    Complex.sq_sqrt _
  have hsq_ne : Complex.sqrt ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)) ≠ 0 := fun hzero ↦ by
    rw [hzero, zero_pow two_ne_zero] at hsq; exact hw hsq.symm
  have hη : ModularForm.eta τ ≠ 0 := dedekindEta_ne_zero_of_im_pos hτ
  have hη' : ModularForm.eta (((γ 0 0 : ℂ) * τ + (γ 0 1 : ℂ)) /
      ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ))) ≠ 0 :=
    dedekindEta_ne_zero_of_im_pos (sl2z_im_pos γ hτ)
  have hmult : ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)) ^ 2 * ModularForm.eta τ ^ 3 /
      ModularForm.eta (((γ 0 0 : ℂ) * τ + (γ 0 1 : ℂ)) /
        ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ))) ^ 3 =
      (etaMultiplier γ τ)⁻¹ ^ 3 * Complex.sqrt ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)) := by
    rw [etaMultiplier_def, inv_div, div_pow, mul_pow]
    have h4 : Complex.sqrt ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)) ^ 3 *
        Complex.sqrt ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)) =
        ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)) ^ 2 := by
      calc Complex.sqrt ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)) ^ 3 *
            Complex.sqrt ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ))
          = (Complex.sqrt ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)) ^ 2) ^ 2 := by ring
        _ = ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)) ^ 2 := by rw [hsq]
    rw [div_mul_eq_mul_div,
      show Complex.sqrt ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)) ^ 3 * ModularForm.eta τ ^ 3 *
        Complex.sqrt ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)) =
        (Complex.sqrt ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)) ^ 3 *
          Complex.sqrt ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ))) * ModularForm.eta τ ^ 3 by ring, h4]
  rw [hmult]

end Papers.arxiv_2510_21157
