module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Abdesselam, "Proof of a
   conjecture by Starr and log-concavity for random commuting permutations", arXiv:2506.06894 (v1),
   https://arxiv.org/abs/2506.06894v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_06894.Defs
public import Papers.arxiv_2506_06894.LogConvexity
public import Papers.arxiv_2506_06894.SaddleParams

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Major and Minor Patch Bounds for the Saddle-Point Phase $Q_n$

This module formalizes the major/minor patch decomposition and lower bounds on
$\mathrm{Re}\,Q_{n,k}^{[\ell]}(t, \rho, \theta, \omega)$ from Section 3 (Subsections 3.1--3.2) of
Abdelmalek Abdesselam, *Proof of a conjecture by Starr and log-concavity for random commuting
permutations* (`arXiv:2506.06894v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_06894.majorPatch`, `Papers.arxiv_2506_06894.minorPatch`: patch domains in
  $(-\pi, \pi)^2$, measurability, disjointness, and integrability of `saddleIntegrand`.
- `Papers.arxiv_2506_06894.re_saddleQ_eq`,
  `Papers.arxiv_2506_06894.re_saddleQ_ge_single_axis`: exact real-part formula and single-axis
  lower bound (`Qlowbdeq`).
- `Papers.arxiv_2506_06894.div_le_sum_Icc_pow`,
  `Papers.arxiv_2506_06894.sum_Icc_pow_le_div`,
  `Papers.arxiv_2506_06894.tendsto_sum_Icc_pow_div`, `Papers.arxiv_2506_06894.majorCut`,
  `Papers.arxiv_2506_06894.re_saddleQ_ge_majorCut_sum`,
  `Papers.arxiv_2506_06894.majorFormU`, `Papers.arxiv_2506_06894.majorFormV`,
  `Papers.arxiv_2506_06894.majorFormW`, `Papers.arxiv_2506_06894.majorFormULim`,
  `Papers.arxiv_2506_06894.majorFormVLim`, `Papers.arxiv_2506_06894.majorFormWLim`,
  `Papers.arxiv_2506_06894.exists_majorPatch_re_saddleQ_ge`: Section 3.1 bound (`Qmajbdeq`).
- `Papers.arxiv_2506_06894.minorSeriesW`, `Papers.arxiv_2506_06894.minorDenY`,
  `Papers.arxiv_2506_06894.re_saddleQ_ge_minorSeriesW`,
  `Papers.arxiv_2506_06894.not_two_mul_minorSeriesW_le_re_saddleQ`,
  `Papers.arxiv_2506_06894.re_minorSeriesW_ge_key`,
  `Papers.arxiv_2506_06894.abs_sin_div_sub_cos_le`,
  `Papers.arxiv_2506_06894.re_minorSeriesW_ge_case1`,
  `Papers.arxiv_2506_06894.re_minorSeriesW_ge_case2`,
  `Papers.arxiv_2506_06894.exists_minorPatch_re_saddleQ_ge`,
  `Papers.arxiv_2506_06894.exists_norm_minorPatch_integral_le`: Section 3.2 minor-patch bounds
  (`keymineq`, `mincase1eq`, `mincase2eq`) and exponential integral decay (`minintbdeq`).

## Source correspondence

Source file: `BivariateAsymptoticsV1.tex` (`arXiv:2506.06894v1`):
- Lines 883--906: `majorPatch`, `minorPatch`, `re_saddleQ_eq`,
  `re_saddleQ_ge_single_axis`.
- Lines 907--1016: `div_le_sum_Icc_pow`, `sum_Icc_pow_le_div`,
  `tendsto_sum_Icc_pow_div`, `majorCut`, `re_saddleQ_ge_majorCut_sum`, `majorFormU`,
  `majorFormV`, `majorFormW`, `majorFormULim`, `majorFormVLim`, `majorFormWLim`,
  `exists_majorPatch_re_saddleQ_ge`.
- Lines 1018--1178: `minorSeriesW`, `minorDenY`, `re_saddleQ_ge_minorSeriesW`,
  `re_minorSeriesW_ge_key`, `abs_sin_div_sub_cos_le`, `re_minorSeriesW_ge_case1`,
  `re_minorSeriesW_ge_case2`, `exists_minorPatch_re_saddleQ_ge`,
  `exists_norm_minorPatch_integral_le`.

## Formalization Notes

In `BivariateAsymptoticsV1.tex` (`arXiv:2506.06894v1`):
1. On line 1023, $\mathrm{Re}\,Q_n \ge 2\rho_n\,\mathrm{Re}\,W_n$ has a spurious factor of $2$;
   the valid inequality is `re_saddleQ_ge_minorSeriesW` ($\rho\,\mathrm{Re}\,W \le \mathrm{Re}\,Q$),
   and `not_two_mul_minorSeriesW_le_re_saddleQ` disproves the factor $2$ at
   $\ell = 2, t = 1, \rho = 1, \theta = 0, \omega = 5\pi / 6$.
2. Line 1079 omits $|\cdot|$ on $\sin\theta$; line 1092 omits factor $c$ in $f'(\theta)$'s
   numerator (`abs_sin_div_sub_cos_le` is proved directly by elementary algebra).
-/

public section

namespace Papers.arxiv_2506_06894

open Asymptotics Complex Filter Finset MeasureTheory Topology

/-! ### Major and minor patches and single-axis lower bound -/

/-- Major patch $\mathcal{D}_{\mathrm{maj}}(t) := \{(\theta, \omega) \in (-\pi, \pi)^2 \mid
|\theta| \le t \text{ and } |\omega| \le \pi / 2\}$. -/
noncomputable def majorPatch (t : ℝ) : Set (ℝ × ℝ) :=
  (Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi) ∩
    {p : ℝ × ℝ | |p.1| ≤ t ∧ |p.2| ≤ Real.pi / 2}

theorem majorPatch_def (t : ℝ) :
    majorPatch t = (Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi) ∩
      {p : ℝ × ℝ | |p.1| ≤ t ∧ |p.2| ≤ Real.pi / 2} := by rfl

@[simp]
theorem mem_majorPatch {t : ℝ} {p : ℝ × ℝ} :
    p ∈ majorPatch t ↔ (-Real.pi < p.1 ∧ p.1 < Real.pi) ∧
      (-Real.pi < p.2 ∧ p.2 < Real.pi) ∧ |p.1| ≤ t ∧ |p.2| ≤ Real.pi / 2 := by
  simp [majorPatch, and_assoc]

/-- Minor patch $\mathcal{D}_{\mathrm{min}}(t) := (-\pi, \pi)^2 \setminus
\mathcal{D}_{\mathrm{maj}}(t)$. -/
noncomputable def minorPatch (t : ℝ) : Set (ℝ × ℝ) :=
  (Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi) \ majorPatch t

theorem minorPatch_def (t : ℝ) :
    minorPatch t =
      (Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi) \ majorPatch t := by rfl

@[simp]
theorem mem_minorPatch {t : ℝ} {p : ℝ × ℝ} :
    p ∈ minorPatch t ↔ (-Real.pi < p.1 ∧ p.1 < Real.pi) ∧
      (-Real.pi < p.2 ∧ p.2 < Real.pi) ∧ (t < |p.1| ∨ Real.pi / 2 < |p.2|) := by
  rw [minorPatch, Set.mem_sdiff, Set.mem_prod, Set.mem_Ioo, Set.mem_Ioo, mem_majorPatch]
  refine ⟨fun ⟨⟨h1, h2⟩, hn⟩ ↦ ⟨h1, h2, by by_contra h; push Not at h; exact hn ⟨h1, h2, h⟩⟩,
    fun ⟨h1, h2, ho⟩ ↦ ⟨⟨h1, h2⟩, fun ⟨_, _, a, b⟩ ↦ by rcases ho with h | h <;> linarith⟩⟩

/-- Measurability of `majorPatch t`. -/
theorem measurableSet_majorPatch (t : ℝ) : MeasurableSet (majorPatch t) := by
  rw [majorPatch_def]
  exact (measurableSet_Ioo.prod measurableSet_Ioo).inter
    (((continuous_abs.comp continuous_fst).measurable measurableSet_Iic).inter
      ((continuous_abs.comp continuous_snd).measurable measurableSet_Iic))

/-- Measurability of `minorPatch t`. -/
theorem measurableSet_minorPatch (t : ℝ) : MeasurableSet (minorPatch t) :=
  (measurableSet_Ioo.prod measurableSet_Ioo).diff (measurableSet_majorPatch t)

/-- Disjointness of `majorPatch t` and `minorPatch t`. -/
theorem disjoint_majorPatch_minorPatch (t : ℝ) : Disjoint (majorPatch t) (minorPatch t) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1

/-- Union decomposition `majorPatch t ∪ minorPatch t = (-π, π) × (-π, π)`. -/
theorem majorPatch_union_minorPatch (t : ℝ) :
    majorPatch t ∪ minorPatch t = Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi :=
  Set.union_sdiff_cancel Set.inter_subset_left

private lemma one_sub_cexp_I_re (x : ℝ) :
    (1 - Complex.exp (Complex.I * (x : ℂ))).re = 2 * Real.sin (x / 2) ^ 2 := by
  rw [sub_re, one_re, mul_comm Complex.I (x : ℂ), Complex.exp_ofReal_mul_I_re,
    show x = 2 * (x / 2) by ring, Real.sin_sq_eq_half_sub]
  ring

private lemma norm_one_sub_cexp_I_le (x : ℝ) :
    ‖1 - Complex.exp (Complex.I * (x : ℂ))‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, Complex.norm_exp,
    show (Complex.I * (x : ℂ)).re = 0 by simp, Real.exp_zero]
  norm_num

private lemma norm_saddleQ_term_le' (ℓ : ℕ) (t θ ω : ℝ) (δ : Fin ℓ → ℕ+) :
    ‖(∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
      Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) *
      (1 - Complex.exp (Complex.I *
        ((ω : ℂ) + (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (θ : ℂ))))‖ ≤
      2 * ((∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (((ℓ : ℤ) - 1) - (j : ℤ) - 1)) *
        Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * t)) := by
  set P : ℕ := ∏ j : Fin ℓ, (δ j : ℕ)
  have hrot : ‖1 - Complex.exp (Complex.I * ((ω : ℂ) + ((P : ℕ) : ℂ) * (θ : ℂ)))‖ ≤ 2 := by
    simpa [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast] using
      norm_one_sub_cexp_I_le (ω + ((P : ℕ) : ℝ) * θ)
  have hcoeff : ‖(∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
        Complex.exp (-((P : ℕ) : ℂ) * (t : ℂ))‖ =
      (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (((ℓ : ℤ) - 1) - (j : ℤ) - 1)) *
        Real.exp (-((P : ℕ) : ℝ) * t) := by
    rw [norm_mul, norm_prod, Complex.norm_exp,
      show (-((P : ℕ) : ℂ) * (t : ℂ)).re = -((P : ℕ) : ℝ) * t by simp]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [norm_zpow, Complex.norm_natCast]; congr 1; ring
  have hnn : 0 ≤ (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (((ℓ : ℤ) - 1) - (j : ℤ) - 1)) *
      Real.exp (-((P : ℕ) : ℝ) * t) :=
    mul_nonneg (Finset.prod_nonneg fun j _ ↦ zpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le
  rw [norm_mul, hcoeff]; linarith [mul_le_mul_of_nonneg_left hrot hnn]

private lemma summable_re_saddleQ_term (ℓ : ℕ) {t : ℝ} (ht : 0 < t) (θ ω : ℝ) :
    Summable fun δ : Fin ℓ → ℕ+ ↦
      (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
        Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * t) *
        Real.sin ((ω + (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * θ) / 2) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun δ ↦ mul_nonneg (mul_nonneg
    (Finset.prod_nonneg fun j _ ↦ zpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le)
    (sq_nonneg _)) (fun δ ↦ ?_) (summable_staircaseZ_term ℓ ((ℓ : ℤ) - 1) ht)
  rw [show (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) =
      ∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (((ℓ : ℤ) - 1) - (j : ℤ) - 1) from
    Finset.prod_congr rfl fun j _ ↦ by congr 1; ring]
  exact mul_le_of_le_one_right (mul_nonneg (Finset.prod_nonneg fun j _ ↦
    zpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le) (Real.sin_sq_le_one _)

/-- Exact real part identity for $Q_{n,k}^{[\ell]}(t, \rho, \theta, \omega)$ for $t > 0$. -/
theorem re_saddleQ_eq (ℓ n k : ℕ) {t : ℝ} (ht : 0 < t) (ρ θ ω : ℝ) :
    (saddleQ ℓ n k t ρ θ ω).re =
      2 * ρ * ∑' δ : Fin ℓ → ℕ+,
        (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
          Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * t) *
          Real.sin ((ω + (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * θ) / 2) ^ 2 := by
  have hsum : Summable fun δ : Fin ℓ → ℕ+ ↦
      (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
        Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) *
        (1 - Complex.exp (Complex.I *
          ((ω : ℂ) + (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (θ : ℂ)))) :=
    Summable.of_norm <| ((summable_staircaseZ_term ℓ ((ℓ : ℤ) - 1) ht).mul_left 2).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun δ ↦ norm_saddleQ_term_le' ℓ t θ ω δ)
  rw [saddleQ_apply]
  simp only [add_re, mul_re, I_re, zero_mul, I_im, ofReal_re, ofReal_im, mul_zero,
    sub_self, natCast_re, natCast_im, zero_add, sub_zero]
  rw [Complex.re_tsum hsum, mul_comm 2 ρ, mul_assoc]
  congr 1; rw [← tsum_mul_left]
  refine tsum_congr fun δ ↦ ?_
  set P : ℕ := ∏ j : Fin ℓ, (δ j : ℕ)
  have hreal_c : (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
        Complex.exp (-((P : ℕ) : ℂ) * (t : ℂ)) =
      (((∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
        Real.exp (-((P : ℕ) : ℝ) * t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_exp]
    congr 1
    · exact Finset.prod_congr rfl fun j _ ↦ by rw [Complex.ofReal_zpow, Complex.ofReal_natCast]
    · push_cast; ring_nf
  have h1sub : (1 - Complex.exp (Complex.I * ((ω : ℂ) + ((P : ℕ) : ℂ) * (θ : ℂ)))).re =
      2 * Real.sin ((ω + ((P : ℕ) : ℝ) * θ) / 2) ^ 2 := by
    simpa [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast] using
      one_sub_cexp_I_re (ω + ((P : ℕ) : ℝ) * θ)
  rw [hreal_c, Complex.re_ofReal_mul, h1sub]; ring

private lemma single_axis_vals {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (p : ℕ+) :
    (∏ j : Fin ℓ, (((if j.1 = 0 then p else 1 : ℕ+) : ℕ) : ℝ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) =
        ((p : ℕ) : ℝ) ^ ((ℓ : ℤ) - 2) ∧
      (∏ j : Fin ℓ, ((if j.1 = 0 then p else 1 : ℕ+) : ℕ)) = (p : ℕ) := by
  let j₀ : Fin ℓ := ⟨0, hℓ⟩
  constructor
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hrest : (∏ j ∈ Finset.univ.erase j₀,
        (((if j.1 = 0 then p else 1 : ℕ+) : ℕ) : ℝ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        have hne : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
        simp [hne]
    simp [j₀, hrest]
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hrest : (∏ j ∈ Finset.univ.erase j₀, ((if j.1 = 0 then p else 1 : ℕ+) : ℕ)) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        have hne : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
        simp [hne]
    simp [j₀, hrest]

private lemma summable_single_axis_term {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {t : ℝ} (ht : 0 < t) (θ ω : ℝ) :
    Summable fun p : ℕ+ ↦ ((p : ℕ) : ℝ) ^ ((ℓ : ℤ) - 2) * Real.exp (-((p : ℕ) : ℝ) * t) *
      Real.sin ((ω + ((p : ℕ) : ℝ) * θ) / 2) ^ 2 := by
  let e : ℕ+ → (Fin ℓ → ℕ+) := fun p j ↦ if j.1 = 0 then p else 1
  have he : Function.Injective e := fun _ _ h ↦ by simpa [e] using congr_fun h ⟨0, hℓ⟩
  refine ((summable_re_saddleQ_term ℓ ht θ ω).comp_injective he).congr fun p ↦ ?_
  dsimp only [Function.comp_def, e]
  rw [(single_axis_vals hℓ p).1, (single_axis_vals hℓ p).2]

/-- Single-axis lower bound (`Qlowbdeq`) keeping tuples $(p, 1, \dots, 1)$ for $\ell \ge 1$,
$t > 0$, and $\rho \ge 0$. -/
theorem re_saddleQ_ge_single_axis {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n k : ℕ) {t ρ : ℝ} (ht : 0 < t)
    (hρ : 0 ≤ ρ) (θ ω : ℝ) :
    2 * ρ * ∑' p : ℕ+, ((p : ℕ) : ℝ) ^ ((ℓ : ℤ) - 2) * Real.exp (-((p : ℕ) : ℝ) * t) *
        Real.sin ((ω + ((p : ℕ) : ℝ) * θ) / 2) ^ 2 ≤
      (saddleQ ℓ n k t ρ θ ω).re := by
  rw [re_saddleQ_eq ℓ n k ht ρ θ ω]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let e : ℕ+ → (Fin ℓ → ℕ+) := fun p j ↦ if j.1 = 0 then p else 1
  have he : Function.Injective e := fun _ _ h ↦ by simpa [e] using congr_fun h ⟨0, hℓ⟩
  refine (summable_single_axis_term hℓ ht θ ω).tsum_le_tsum_of_inj e he
    (fun δ _ ↦ mul_nonneg (mul_nonneg
      (Finset.prod_nonneg fun j _ ↦ zpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le)
      (sq_nonneg _))
    (fun p ↦ le_of_eq ?_) (summable_re_saddleQ_term ℓ ht θ ω)
  dsimp only [e]; rw [(single_axis_vals hℓ p).1, (single_axis_vals hℓ p).2]

/-! ### Section 3.1: Major patch quadratic lower bound -/

private lemma pow_diff_bounds (p m : ℕ) :
    (p : ℝ) ^ m * ((m : ℝ) + 1) ≤ ((p : ℝ) + 1) ^ (m + 1) - (p : ℝ) ^ (m + 1) ∧
      ((p : ℝ) + 1) ^ (m + 1) - (p : ℝ) ^ (m + 1) ≤ ((p : ℝ) + 1) ^ m * ((m : ℝ) + 1) := by
  have hgeom := geom_sum₂_mul ((p : ℝ) + 1) (p : ℝ) (m + 1)
  rw [show ((p : ℝ) + 1 - (p : ℝ)) = 1 by ring, mul_one] at hgeom
  have hsum : (m : ℝ) + 1 = ∑ _i ∈ Finset.range (m + 1), (1 : ℝ) := by simp
  simp_rw [← hgeom, hsum, Finset.mul_sum]
  constructor <;> refine Finset.sum_le_sum fun i hi ↦ ?_ <;>
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi) <;>
    rw [mul_one, show m + 1 - 1 - i = m - i by omega]
  · rw [show (p : ℝ) ^ m = (p : ℝ) ^ i * (p : ℝ) ^ (m - i) by
      rw [← pow_add, Nat.add_sub_of_le hi_le]]
    gcongr; linarith
  · rw [show ((p : ℝ) + 1) ^ m = ((p : ℝ) + 1) ^ i * ((p : ℝ) + 1) ^ (m - i) by
      rw [← pow_add, Nat.add_sub_of_le hi_le]]
    gcongr; linarith

/-- Elementary integral-comparison lower bound $\frac{N^{m+1}}{m+1} \le \sum_{p=1}^N p^m$. -/
theorem div_le_sum_Icc_pow (m N : ℕ) :
    (N : ℝ) ^ (m + 1) / ((m : ℝ) + 1) ≤ ∑ p ∈ Finset.Icc 1 N, (p : ℝ) ^ m := by
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
  have htele : (N : ℝ) ^ (m + 1) =
      ∑ p ∈ Finset.range N, (((p + 1 : ℕ) : ℝ) ^ (m + 1) - (p : ℝ) ^ (m + 1)) := by
    rw [Finset.sum_range_sub (fun n : ℕ ↦ (n : ℝ) ^ (m + 1)) N, Nat.cast_zero,
      zero_pow (Nat.succ_ne_zero m), sub_zero]
  have hsum_le : (N : ℝ) ^ (m + 1) ≤
      (∑ p ∈ Finset.range N, ((p + 1 : ℕ) : ℝ) ^ m) * ((m : ℝ) + 1) := by
    rw [htele, Finset.sum_mul]
    exact Finset.sum_le_sum fun p _ ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using (pow_diff_bounds p m).2
  have hbij : (∑ p ∈ Finset.range N, ((p + 1 : ℕ) : ℝ) ^ m) =
      ∑ p ∈ Finset.Icc 1 N, (p : ℝ) ^ m :=
    Finset.sum_bij (fun p _ ↦ p + 1)
      (fun p hp ↦ Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Finset.mem_range.mp hp)⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun q hq ↦ ⟨q - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hq; omega),
        by have := Finset.mem_Icc.mp hq; omega⟩) (fun _ _ ↦ rfl)
  rwa [hbij] at hsum_le

/-- Elementary integral-comparison upper bound $\sum_{p=1}^N p^m \le \frac{(N+1)^{m+1}}{m+1}$.
-/
theorem sum_Icc_pow_le_div (m N : ℕ) :
    ∑ p ∈ Finset.Icc 1 N, (p : ℝ) ^ m ≤ (N + 1 : ℝ) ^ (m + 1) / ((m : ℝ) + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hm_pos]
  have hsub : ∑ p ∈ Finset.Icc 1 N, (p : ℝ) ^ m ≤ ∑ p ∈ Finset.range (N + 1), (p : ℝ) ^ m :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hp).2)) (fun _ _ _ ↦ by positivity)
  have htele : ((N + 1 : ℕ) : ℝ) ^ (m + 1) =
      ∑ p ∈ Finset.range (N + 1), (((p + 1 : ℕ) : ℝ) ^ (m + 1) - (p : ℝ) ^ (m + 1)) := by
    rw [Finset.sum_range_sub (fun n : ℕ ↦ (n : ℝ) ^ (m + 1)) (N + 1), Nat.cast_zero,
      zero_pow (Nat.succ_ne_zero m), sub_zero]
  have hsum_le : (∑ p ∈ Finset.range (N + 1), (p : ℝ) ^ m) * ((m : ℝ) + 1) ≤
      (N + 1 : ℝ) ^ (m + 1) := by
    rw [Finset.sum_mul, show (N + 1 : ℝ) = ((N + 1 : ℕ) : ℝ) by push_cast; ring, htele]
    exact Finset.sum_le_sum fun p _ ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using (pow_diff_bounds p m).1
  linarith [mul_le_mul_of_nonneg_right hsub hm_pos.le]

/-- Power-sum asymptotic equivalence $\sum_{p=1}^N p^m \sim \frac{N^{m+1}}{m+1}$ as
$N \to \infty$. -/
theorem tendsto_sum_Icc_pow_div (m : ℕ) :
    Tendsto
      (fun N : ℕ ↦ (∑ p ∈ Finset.Icc 1 N, (p : ℝ) ^ m) / ((N : ℝ) ^ (m + 1) / ((m : ℝ) + 1)))
      atTop (𝓝 1) := by
  have hratio : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) / (N : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun N : ℕ ↦ 1 + ((N : ℝ))⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at hinv
    refine hinv.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hratio.pow (m + 1)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    rw [le_div_iff₀ (by positivity : 0 < (N : ℝ) ^ (m + 1) / ((m : ℝ) + 1)), one_mul]
    exact div_le_sum_Icc_pow m N
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
    rw [show (((N : ℝ) + 1) / (N : ℝ)) ^ (m + 1) =
        ((N + 1 : ℝ) ^ (m + 1) / ((m : ℝ) + 1)) / ((N : ℝ) ^ (m + 1) / ((m : ℝ) + 1)) by
      rw [div_pow]; field_simp [hm_ne, hN_pos.ne']]
    exact div_le_div_of_nonneg_right (sum_Icc_pow_le_div m N) (by positivity)

/-- Major-patch truncation cutoff $N_n(t) := \lfloor \pi / (2 t) \rfloor$. -/
noncomputable def majorCut (t : ℝ) : ℕ := Nat.floor (Real.pi / (2 * t))

theorem majorCut_def (t : ℝ) : majorCut t = Nat.floor (Real.pi / (2 * t)) := by rfl

/-- Major-patch truncated quadratic lower bound using Jordan's inequality for $\ell \ge 2$,
$t > 0$, $\rho \ge 0$, and $(\theta, \omega) \in \mathcal{D}_{\mathrm{maj}}(t)$. -/
theorem re_saddleQ_ge_majorCut_sum {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (n k : ℕ) {t ρ : ℝ} (ht : 0 < t)
    (hρ : 0 ≤ ρ) {θ ω : ℝ} (hp : (θ, ω) ∈ majorPatch t) :
    2 * ρ / (Real.pi ^ 2 * Real.exp (Real.pi / 2)) *
        ∑ p ∈ Finset.Icc 1 (majorCut t), (p : ℝ) ^ (ℓ - 2) * (ω + (p : ℝ) * θ) ^ 2 ≤
      (saddleQ ℓ n k t ρ θ ω).re := by
  have haxis := re_saddleQ_ge_single_axis (by omega : 1 ≤ ℓ) n k ht hρ θ ω
  let f : ℕ ↪ ℕ+ := ⟨fun m ↦ ⟨m + 1, Nat.succ_pos m⟩,
    fun a b h ↦ by simpa using congrArg PNat.val h⟩
  let s : Finset ℕ+ := (Finset.range (majorCut t)).map f
  have hs_le : ∑ p ∈ s, ((p : ℕ) : ℝ) ^ ((ℓ : ℤ) - 2) * Real.exp (-((p : ℕ) : ℝ) * t) *
        Real.sin ((ω + ((p : ℕ) : ℝ) * θ) / 2) ^ 2 ≤
      ∑' p : ℕ+, ((p : ℕ) : ℝ) ^ ((ℓ : ℤ) - 2) * Real.exp (-((p : ℕ) : ℝ) * t) *
        Real.sin ((ω + ((p : ℕ) : ℝ) * θ) / 2) ^ 2 :=
    (summable_single_axis_term (by omega : 1 ≤ ℓ) ht θ ω).sum_le_tsum s fun p _ ↦ by positivity
  have hsum_pre : (∑ p ∈ s, ((p : ℕ) : ℝ) ^ ((ℓ : ℤ) - 2) * Real.exp (-((p : ℕ) : ℝ) * t) *
        Real.sin ((ω + ((p : ℕ) : ℝ) * θ) / 2) ^ 2) =
      ∑ p ∈ Finset.Icc 1 (majorCut t), (p : ℝ) ^ ((ℓ : ℤ) - 2) * Real.exp (-(p : ℝ) * t) *
        Real.sin ((ω + (p : ℝ) * θ) / 2) ^ 2 := by
    rw [Finset.sum_map]
    refine Finset.sum_bij (fun m _ ↦ m + 1)
      (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Finset.mem_range.mp hm)⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun q hq ↦ ⟨q - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hq; omega),
        by have := Finset.mem_Icc.mp hq; omega⟩)
      (fun _ _ ↦ rfl)
  rw [mem_majorPatch] at hp; rcases hp with ⟨_, _, hθ_le, hω_le⟩
  have hterm : ∀ p ∈ Finset.Icc 1 (majorCut t),
      (Real.pi ^ 2 * Real.exp (Real.pi / 2))⁻¹ * ((p : ℝ) ^ (ℓ - 2) * (ω + (p : ℝ) * θ) ^ 2) ≤
        (p : ℝ) ^ ((ℓ : ℤ) - 2) * Real.exp (-(p : ℝ) * t) *
          Real.sin ((ω + (p : ℝ) * θ) / 2) ^ 2 := fun p hp ↦ by
    have hpt_le : (p : ℝ) * t ≤ Real.pi / 2 := by
      have hp_fl := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hp).2
      calc (p : ℝ) * t ≤ (Real.pi / (2 * t)) * t := mul_le_mul_of_nonneg_right hp_fl ht.le
        _ = Real.pi / 2 := by field_simp [ht.ne']
    have hexp_le : (Real.exp (Real.pi / 2))⁻¹ ≤ Real.exp (-(p : ℝ) * t) := by
      rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith)
    set u : ℝ := (ω + (p : ℝ) * θ) / 2
    have hu_abs : |u| ≤ Real.pi / 2 := by
      have hmul : |(p : ℝ) * θ| ≤ (p : ℝ) * t := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
        exact mul_le_mul_of_nonneg_left hθ_le (Nat.cast_nonneg p)
      rw [show |u| = |ω + (p : ℝ) * θ| / 2 by simp [u, abs_div]]
      linarith [abs_add_le ω ((p : ℝ) * θ)]
    have hsin_sq : (ω + (p : ℝ) * θ) ^ 2 / Real.pi ^ 2 ≤ Real.sin u ^ 2 := by
      have hsq : Real.sin |u| ^ 2 = Real.sin u ^ 2 := by
        rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
      have hj := pow_le_pow_left₀ (by positivity) (Real.mul_le_sin (abs_nonneg u) hu_abs) 2
      rw [hsq, mul_pow, sq_abs, div_pow, show u = (ω + (p : ℝ) * θ) / 2 by rfl] at hj
      refine le_trans (le_of_eq ?_) hj; field_simp [Real.pi_ne_zero]
    rw [show (p : ℝ) ^ ((ℓ : ℤ) - 2) = (p : ℝ) ^ (ℓ - 2) by
      rw [← zpow_natCast, Int.ofNat_sub hℓ]; simp]
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul hexp_le hsin_sq (by positivity) (Real.exp_pos _).le)
      (pow_nonneg (Nat.cast_nonneg p) (ℓ - 2))
    linarith [show (Real.pi ^ 2 * Real.exp (Real.pi / 2))⁻¹ *
        ((p : ℝ) ^ (ℓ - 2) * (ω + (p : ℝ) * θ) ^ 2) =
      (p : ℝ) ^ (ℓ - 2) * ((Real.exp (Real.pi / 2))⁻¹ * ((ω + (p : ℝ) * θ) ^ 2 / Real.pi ^ 2))
      by field_simp [Real.pi_ne_zero, (Real.exp_pos (Real.pi / 2)).ne']]
  have hsum_bd := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, ← hsum_pre] at hsum_bd
  have hm := mul_le_mul_of_nonneg_left (hsum_bd.trans hs_le) (by positivity : 0 ≤ 2 * ρ)
  rw [← mul_assoc, ← div_eq_mul_inv] at hm
  exact hm.trans haxis

/-- Rescaled quadratic coefficient $u_n := \lambda_n^2 \sum_{p=1}^{N_n} p^\ell$. -/
noncomputable def majorFormU (ℓ n k : ℕ) : ℝ :=
  saddleLambda ℓ n k ^ 2 * ∑ p ∈ Finset.Icc 1 (majorCut (saddleT ℓ n k)), (p : ℝ) ^ ℓ

theorem majorFormU_def (ℓ n k : ℕ) :
    majorFormU ℓ n k = saddleLambda ℓ n k ^ 2 *
      ∑ p ∈ Finset.Icc 1 (majorCut (saddleT ℓ n k)), (p : ℝ) ^ ℓ := by rfl

/-- Rescaled off-diagonal coefficient $v_n := \lambda_n \mu_n \sum_{p=1}^{N_n} p^{\ell - 1}$. -/
noncomputable def majorFormV (ℓ n k : ℕ) : ℝ :=
  saddleLambda ℓ n k * saddleMu ℓ n k *
    ∑ p ∈ Finset.Icc 1 (majorCut (saddleT ℓ n k)), (p : ℝ) ^ (ℓ - 1)

theorem majorFormV_def (ℓ n k : ℕ) :
    majorFormV ℓ n k = saddleLambda ℓ n k * saddleMu ℓ n k *
      ∑ p ∈ Finset.Icc 1 (majorCut (saddleT ℓ n k)), (p : ℝ) ^ (ℓ - 1) := by rfl

/-- Rescaled quadratic coefficient $w_n := \mu_n^2 \sum_{p=1}^{N_n} p^{\ell - 2}$. -/
noncomputable def majorFormW (ℓ n k : ℕ) : ℝ :=
  saddleMu ℓ n k ^ 2 * ∑ p ∈ Finset.Icc 1 (majorCut (saddleT ℓ n k)), (p : ℝ) ^ (ℓ - 2)

theorem majorFormW_def (ℓ n k : ℕ) :
    majorFormW ℓ n k = saddleMu ℓ n k ^ 2 *
      ∑ p ∈ Finset.Icc 1 (majorCut (saddleT ℓ n k)), (p : ℝ) ^ (ℓ - 2) := by rfl

/-- Limiting major-patch coefficient $u_\infty := \frac{1}{\ell(\ell+1)\mathcal{K}_\ell}
(\pi/2)^{\ell+1}$. -/
noncomputable def majorFormULim (ℓ : ℕ) : ℝ :=
  (1 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * zetaProdConst ℓ)) * (Real.pi / 2) ^ (ℓ + 1)

theorem majorFormULim_def (ℓ : ℕ) :
    majorFormULim ℓ =
      (1 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * zetaProdConst ℓ)) * (Real.pi / 2) ^ (ℓ + 1) := by rfl

/-- Limiting major-patch coefficient $v_\infty := \frac{1}{\mathcal{K}_\ell}
\sqrt{\frac{\ell-1}{\ell^3}} (\pi/2)^\ell$. -/
noncomputable def majorFormVLim (ℓ : ℕ) : ℝ :=
  (zetaProdConst ℓ)⁻¹ * Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ) ^ 3) * (Real.pi / 2) ^ ℓ

theorem majorFormVLim_def (ℓ : ℕ) :
    majorFormVLim ℓ =
      (zetaProdConst ℓ)⁻¹ * Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ) ^ 3) * (Real.pi / 2) ^ ℓ := by rfl

/-- Limiting major-patch coefficient $w_\infty := \frac{1}{\mathcal{K}_\ell}(\pi/2)^{\ell-1}$.
-/
noncomputable def majorFormWLim (ℓ : ℕ) : ℝ :=
  (zetaProdConst ℓ)⁻¹ * (Real.pi / 2) ^ (ℓ - 1)

theorem majorFormWLim_def (ℓ : ℕ) :
    majorFormWLim ℓ = (zetaProdConst ℓ)⁻¹ * (Real.pi / 2) ^ (ℓ - 1) := by rfl

/-- Strict positivity $u_\infty > 0$ for $\ell \ge 2$. -/
theorem majorFormULim_pos {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : 0 < majorFormULim ℓ := by
  have hK := zetaProdConst_pos ℓ
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  rw [majorFormULim_def]; positivity

/-- Strict positivity $w_\infty > 0$ for all $\ell \in \mathbb{N}$. -/
theorem majorFormWLim_pos (ℓ : ℕ) : 0 < majorFormWLim ℓ := by
  have hK := zetaProdConst_pos ℓ
  rw [majorFormWLim_def]; positivity

/-- Strict positive-definiteness determinant $u_\infty w_\infty - v_\infty^2 > 0$ for
$\ell \ge 2$. -/
theorem majorForm_det_pos {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    0 < majorFormULim ℓ * majorFormWLim ℓ - majorFormVLim ℓ ^ 2 := by
  have hK := zetaProdConst_pos ℓ
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ]
  have hpow : (Real.pi / 2) ^ (ℓ + 1) * (Real.pi / 2) ^ (ℓ - 1) = ((Real.pi / 2) ^ ℓ) ^ 2 := by
    rw [← pow_add, show (ℓ + 1) + (ℓ - 1) = ℓ + ℓ by omega, pow_add, sq]
  rw [majorFormULim_def, majorFormWLim_def, majorFormVLim_def, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity)]
  have hid : (1 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * zetaProdConst ℓ) * (Real.pi / 2) ^ (ℓ + 1)) *
        ((zetaProdConst ℓ)⁻¹ * (Real.pi / 2) ^ (ℓ - 1)) -
      (zetaProdConst ℓ)⁻¹ ^ 2 * (((ℓ : ℝ) - 1) / (ℓ : ℝ) ^ 3) * ((Real.pi / 2) ^ ℓ) ^ 2 =
      ((Real.pi / 2) ^ ℓ) ^ 2 / ((ℓ : ℝ) ^ 3 * ((ℓ : ℝ) + 1) * zetaProdConst ℓ ^ 2) := by
    rw [show (1 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * zetaProdConst ℓ) * (Real.pi / 2) ^ (ℓ + 1)) *
        ((zetaProdConst ℓ)⁻¹ * (Real.pi / 2) ^ (ℓ - 1)) =
      1 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * zetaProdConst ℓ) * (zetaProdConst ℓ)⁻¹ *
        ((Real.pi / 2) ^ (ℓ + 1) * (Real.pi / 2) ^ (ℓ - 1)) by ring, hpow]
    field_simp [hK.ne', hℓ0.ne']; ring
  rw [hid]; positivity

/-- Expansion of the truncated quadratic sum in rescaled coordinates $\Theta = \lambda_n^{-1}\theta$
and $\Omega = \mu_n^{-1}\omega$. -/
theorem sum_Icc_pow_mul_add_sq_eq {ℓ n k : ℕ} (hℓ : 2 ≤ ℓ) (hk : 0 < k) (hkn : k < n)
    (θ ω : ℝ) :
    ∑ p ∈ Finset.Icc 1 (majorCut (saddleT ℓ n k)), (p : ℝ) ^ (ℓ - 2) * (ω + (p : ℝ) * θ) ^ 2 =
      majorFormU ℓ n k * ((saddleLambda ℓ n k)⁻¹ * θ) ^ 2 +
        2 * majorFormV ℓ n k * ((saddleLambda ℓ n k)⁻¹ * θ) * ((saddleMu ℓ n k)⁻¹ * ω) +
        majorFormW ℓ n k * ((saddleMu ℓ n k)⁻¹ * ω) ^ 2 := by
  have hlam : saddleLambda ℓ n k ≠ 0 := (saddleLambda_pos hℓ hk hkn).ne'
  have hmu : saddleMu ℓ n k ≠ 0 := (saddleMu_pos hℓ hk hkn).ne'
  have hterm : ∀ p ∈ Finset.Icc 1 (majorCut (saddleT ℓ n k)),
      (p : ℝ) ^ (ℓ - 2) * (ω + (p : ℝ) * θ) ^ 2 =
        (p : ℝ) ^ ℓ * θ ^ 2 + 2 * ((p : ℝ) ^ (ℓ - 1) * (θ * ω)) +
          (p : ℝ) ^ (ℓ - 2) * ω ^ 2 := fun p _ ↦ by
    have hpℓ : (p : ℝ) ^ (ℓ - 2) * (p : ℝ) ^ 2 = (p : ℝ) ^ ℓ := by
      rw [← pow_add, show ℓ - 2 + 2 = ℓ by omega]
    have hpℓ1 : (p : ℝ) ^ (ℓ - 2) * (p : ℝ) = (p : ℝ) ^ (ℓ - 1) := by
      rw [← pow_succ, show ℓ - 2 + 1 = ℓ - 1 by omega]
    linear_combination θ ^ 2 * hpℓ + 2 * θ * ω * hpℓ1
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul,
    majorFormU_def, majorFormV_def, majorFormW_def]
  field_simp [hlam, hmu]

private lemma tendsto_majorCut_sum_pow_mul_saddleT {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s))
    (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (saddleT ℓ n (k n)) ^ (m + 1) *
        ∑ p ∈ Finset.Icc 1 (majorCut (saddleT ℓ n (k n))), (p : ℝ) ^ m)
      atTop (𝓝 ((Real.pi / 2) ^ (m + 1) / ((m : ℝ) + 1))) := by
  have ht_pos_ev := eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk
  have ht0 : Tendsto (fun n : ℕ ↦ 2 * saddleT ℓ n (k n)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using ((tendsto_saddleT_nhdsGT_zero hℓ hs0 hs1 hk).mono_right
        nhdsWithin_le_nhds).const_mul 2,
      ht_pos_ev.mono fun n ⟨hk_pos, hkn⟩ ↦ mul_pos two_pos (saddleT_pos hℓ hk_pos hkn)⟩
  have hx_top : Tendsto (fun n : ℕ ↦ Real.pi / (2 * saddleT ℓ n (k n))) atTop atTop := by
    simpa [div_eq_mul_inv] using (Tendsto.inv_tendsto_nhdsGT_zero ht0).const_mul_atTop Real.pi_pos
  have hN_top : Tendsto (fun n : ℕ ↦ majorCut (saddleT ℓ n (k n))) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ by
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendsto_atTop.mp hx_top (M : ℝ))
      exact ⟨N₀, fun n hn ↦ Nat.le_floor (hN₀ n hn)⟩
  have hlo : Tendsto (fun n : ℕ ↦ 1 - (Real.pi / (2 * saddleT ℓ n (k n)))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hx_top)
  have hN_ratio : Tendsto
      (fun n : ℕ ↦ (majorCut (saddleT ℓ n (k n)) : ℝ) / (Real.pi / (2 * saddleT ℓ n (k n))))
      atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hx_top.eventually_ge_atTop 1] with n hx1
      have hx0 : 0 < Real.pi / (2 * saddleT ℓ n (k n)) := by linarith
      have hfl := Nat.lt_floor_add_one (Real.pi / (2 * saddleT ℓ n (k n)))
      rw [← majorCut_def] at hfl
      rw [sub_le_iff_le_add, ← one_div, ← add_div, le_div_iff₀ hx0, one_mul]
      linarith
    · filter_upwards [hx_top.eventually_ge_atTop 1] with n hx1
      have hx0 : 0 < Real.pi / (2 * saddleT ℓ n (k n)) := by linarith
      rw [div_le_one hx0]; exact Nat.floor_le hx0.le
  have hprod := (((tendsto_sum_Icc_pow_div m).comp hN_top).mul (hN_ratio.pow (m + 1))).const_mul
    ((Real.pi / 2) ^ (m + 1) / ((m : ℝ) + 1))
  rw [one_pow, mul_one, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [ht_pos_ev, hN_top.eventually_ge_atTop 1] with n ⟨hk_pos, hkn⟩ hN1
  have ht_pos : 0 < saddleT ℓ n (k n) := saddleT_pos hℓ hk_pos hkn
  have hN_ne : (majorCut (saddleT ℓ n (k n)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
  simp only [Function.comp_def, div_pow, mul_pow]
  field_simp [ht_pos.ne', hN_ne, hm_ne, Real.pi_ne_zero]

private lemma rpow_div_two_sq {t : ℝ} (ht : 0 ≤ t) {a : ℝ} {m : ℕ} (ha : a = m) :
    (t ^ (a / 2)) ^ 2 = t ^ m := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht, ha, Nat.cast_ofNat,
    div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]

/-- Convergence $u_n \to u_\infty$ as $n \to \infty$ along $k_n \sim s\,n^{(\ell-1)/\ell}$. -/
theorem tendsto_majorFormU {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ majorFormU ℓ n (k n)) atTop (𝓝 (majorFormULim ℓ)) := by
  have hK := zetaProdConst_pos ℓ
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hsqC : (Real.sqrt ((ℓ : ℝ) * zetaProdConst ℓ))⁻¹ ^ 2 = ((ℓ : ℝ) * zetaProdConst ℓ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hprod := (((tendsto_saddleLambda_div hℓ hs0 hs1 hk).pow 2).mul
    (tendsto_majorCut_sum_pow_mul_saddleT hℓ hs0 hs1 hk ℓ)).mul_const
    (((Real.sqrt ((ℓ : ℝ) * zetaProdConst ℓ))⁻¹) ^ 2)
  have hlim : 1 ^ 2 * ((Real.pi / 2) ^ (ℓ + 1) / ((ℓ : ℝ) + 1)) *
      (Real.sqrt ((ℓ : ℝ) * zetaProdConst ℓ))⁻¹ ^ 2 = majorFormULim ℓ := by
    rw [hsqC, majorFormULim_def]; field_simp [hK.ne', hℓ0.ne']
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
  have ht_pos : 0 < saddleT ℓ n (k n) := saddleT_pos hℓ hk_pos hkn
  have hsqt : (saddleT ℓ n (k n) ^ (((ℓ : ℝ) + 1) / 2)) ^ 2 = saddleT ℓ n (k n) ^ (ℓ + 1) :=
    rpow_div_two_sq ht_pos.le (by push_cast; ring)
  have hden : (Real.sqrt ((ℓ : ℝ) * zetaProdConst ℓ))⁻¹ *
      saddleT ℓ n (k n) ^ (((ℓ : ℝ) + 1) / 2) ≠ 0 := by positivity
  rw [majorFormU_def]
  simp only [div_pow, mul_pow, hsqt, hsqC]
  field_simp [hden, ht_pos.ne']

/-- Convergence $v_n \to v_\infty$ as $n \to \infty$ along $k_n \sim s\,n^{(\ell-1)/\ell}$. -/
theorem tendsto_majorFormV {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ majorFormV ℓ n (k n)) atTop (𝓝 (majorFormVLim ℓ)) := by
  set C : ℝ := (Real.sqrt ((ℓ : ℝ) * zetaProdConst ℓ))⁻¹ *
    Real.sqrt (((ℓ : ℝ) - 1) / zetaProdConst ℓ)
  have hK := zetaProdConst_pos ℓ
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ]
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hC_eq : C / (ℓ : ℝ) = (zetaProdConst ℓ)⁻¹ * Real.sqrt (((ℓ : ℝ) - 1) / (ℓ : ℝ) ^ 3) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    dsimp only [C]
    rw [div_pow, mul_pow, inv_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hK.ne', hℓ0.ne']
  have hprod := (((tendsto_saddleLambda_div hℓ hs0 hs1 hk).mul
    (tendsto_saddleMu_div hℓ hs0 hs1 hk)).mul
    (tendsto_majorCut_sum_pow_mul_saddleT hℓ hs0 hs1 hk (ℓ - 1))).mul_const C
  have hlim : 1 * 1 * ((Real.pi / 2) ^ (ℓ - 1 + 1) / (((ℓ - 1 : ℕ) : ℝ) + 1)) * C =
      majorFormVLim ℓ := by
    rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one, show (ℓ : ℝ) - 1 + 1 = (ℓ : ℝ) by ring,
      show ℓ - 1 + 1 = ℓ by omega, majorFormVLim_def]
    linear_combination ((Real.pi / 2) ^ ℓ) * hC_eq
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
  have ht_pos : 0 < saddleT ℓ n (k n) := saddleT_pos hℓ hk_pos hkn
  have ht_pow : saddleT ℓ n (k n) ^ (((ℓ : ℝ) + 1) / 2) *
      saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2) = saddleT ℓ n (k n) ^ (ℓ - 1 + 1) := by
    rw [← Real.rpow_add ht_pos, show (((ℓ : ℝ) + 1) / 2 + ((ℓ : ℝ) - 1) / 2) = (ℓ : ℝ) by ring,
      Real.rpow_natCast, show ℓ - 1 + 1 = ℓ by omega]
  have hden1 : (Real.sqrt ((ℓ : ℝ) * zetaProdConst ℓ))⁻¹ *
      saddleT ℓ n (k n) ^ (((ℓ : ℝ) + 1) / 2) ≠ 0 := by positivity
  have hden2 : Real.sqrt (((ℓ : ℝ) - 1) / zetaProdConst ℓ) *
      saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2) ≠ 0 := by positivity
  rw [majorFormV_def]
  field_simp [hC_pos.ne', ht_pos.ne', hden1, hden2]
  rw [← ht_pow]; dsimp only [C]; field_simp [hK.ne', hℓ0.ne']

/-- Convergence $w_n \to w_\infty$ as $n \to \infty$ along $k_n \sim s\,n^{(\ell-1)/\ell}$. -/
theorem tendsto_majorFormW {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ majorFormW ℓ n (k n)) atTop (𝓝 (majorFormWLim ℓ)) := by
  have hK := zetaProdConst_pos ℓ
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ]
  have hsqC : (Real.sqrt (((ℓ : ℝ) - 1) / zetaProdConst ℓ)) ^ 2 =
      ((ℓ : ℝ) - 1) / zetaProdConst ℓ := Real.sq_sqrt (by positivity)
  have hprod := (((tendsto_saddleMu_div hℓ hs0 hs1 hk).pow 2).mul
    (tendsto_majorCut_sum_pow_mul_saddleT hℓ hs0 hs1 hk (ℓ - 2))).mul_const
    ((Real.sqrt (((ℓ : ℝ) - 1) / zetaProdConst ℓ)) ^ 2)
  have hlim : 1 ^ 2 * ((Real.pi / 2) ^ (ℓ - 2 + 1) / (((ℓ - 2 : ℕ) : ℝ) + 1)) *
      (Real.sqrt (((ℓ : ℝ) - 1) / zetaProdConst ℓ)) ^ 2 = majorFormWLim ℓ := by
    rw [hsqC, Nat.cast_sub hℓ, show ℓ - 2 + 1 = ℓ - 1 by omega,
      show ((ℓ : ℝ) - (2 : ℕ) + 1) = (ℓ : ℝ) - 1 by norm_num; ring, majorFormWLim_def]
    field_simp [hK.ne', hℓ1.ne']
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
  have ht_pos : 0 < saddleT ℓ n (k n) := saddleT_pos hℓ hk_pos hkn
  have hsqt : (saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2)) ^ 2 =
      saddleT ℓ n (k n) ^ (ℓ - 2 + 1) :=
    rpow_div_two_sq ht_pos.le (by
      rw [show ℓ - 2 + 1 = ℓ - 1 by omega, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one])
  have hden : Real.sqrt (((ℓ : ℝ) - 1) / zetaProdConst ℓ) *
      saddleT ℓ n (k n) ^ (((ℓ : ℝ) - 1) / 2) ≠ 0 := by positivity
  rw [majorFormW_def]
  simp only [div_pow, mul_pow, hsqt, hsqC]
  field_simp [hden, ht_pos.ne']

/-- Major-patch quadratic lower bound (`Qmajbdeq`): there exists $\eta_{\mathrm{maj}} > 0$ such
that eventually in $n$, $\mathrm{Re}\,Q_{n,k_n}^{[\ell]}(t_n, \rho_n, \theta, \omega) \ge
\eta_{\mathrm{maj}}(\lambda_n^{-2}\theta^2 + \mu_n^{-2}\omega^2)$ for all
$(\theta, \omega) \in \mathcal{D}_{\mathrm{maj}}(t_n)$. -/
theorem exists_majorPatch_re_saddleQ_ge {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    ∃ η_maj : ℝ, 0 < η_maj ∧ ∀ᶠ n : ℕ in atTop, ∀ θ ω : ℝ,
      (θ, ω) ∈ majorPatch (saddleT ℓ n (k n)) →
        η_maj * ((saddleLambda ℓ n (k n))⁻¹ ^ 2 * θ ^ 2 +
            (saddleMu ℓ n (k n))⁻¹ ^ 2 * ω ^ 2) ≤
          (saddleQ ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) θ ω).re := by
  set u := majorFormULim ℓ
  set v := majorFormVLim ℓ
  set w := majorFormWLim ℓ
  have hu : 0 < u := majorFormULim_pos hℓ
  have hw : 0 < w := majorFormWLim_pos ℓ
  have hdet : 0 < u * w - v ^ 2 := majorForm_det_pos hℓ
  set ε : ℝ := min (u / 2) (min (w / 2) ((u * w - v ^ 2) / (2 * (u + w))))
  have hε_pos : 0 < ε := by positivity
  have hεu : 0 < u - ε := by
    have hmin : ε ≤ u / 2 := min_le_left _ _
    linarith
  have hε_det : 0 < (u - ε) * (w - ε) - v ^ 2 := by
    have h1 : ε * (u + w) ≤ (u * w - v ^ 2) / 2 := by
      have hmin1 : ε ≤ min (w / 2) ((u * w - v ^ 2) / (2 * (u + w))) := min_le_right _ _
      have hmin2 : ε ≤ (u * w - v ^ 2) / (2 * (u + w)) := hmin1.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at hmin2; linarith
    nlinarith [sq_pos_of_pos hε_pos]
  have hu_ev : ∀ᶠ n : ℕ in atTop, 0 < majorFormU ℓ n (k n) - ε :=
    ((tendsto_majorFormU hℓ hs0 hs1 hk).sub_const ε).eventually (Ioi_mem_nhds hεu)
  have hdet_ev : ∀ᶠ n : ℕ in atTop,
      0 < (majorFormU ℓ n (k n) - ε) * (majorFormW ℓ n (k n) - ε) -
        majorFormV ℓ n (k n) ^ 2 :=
    ((((tendsto_majorFormU hℓ hs0 hs1 hk).sub_const ε).mul
        ((tendsto_majorFormW hℓ hs0 hs1 hk).sub_const ε)).sub
      ((tendsto_majorFormV hℓ hs0 hs1 hk).pow 2)).eventually (Ioi_mem_nhds hε_det)
  set C : ℝ := Real.pi ^ 2 * Real.exp (Real.pi / 2)
  have hC : 0 < C := by positivity
  set η_maj : ℝ := saddleAsympRho ℓ s / C * ε
  have hη_pos : 0 < η_maj := mul_pos (div_pos (saddleAsympRho_pos hℓ hs0) hC) hε_pos
  refine ⟨η_maj, hη_pos, ?_⟩
  have hη_lt : η_maj < 2 * saddleAsympRho ℓ s / C * ε := by
    have h1 : 0 < saddleAsympRho ℓ s / C * ε := hη_pos
    have h2 : 2 * saddleAsympRho ℓ s / C * ε = 2 * (saddleAsympRho ℓ s / C * ε) := by ring
    change saddleAsympRho ℓ s / C * ε < 2 * saddleAsympRho ℓ s / C * ε
    rw [h2]; linarith
  have hρ_ev : ∀ᶠ n : ℕ in atTop, η_maj ≤ 2 * saddleRho ℓ n (k n) / C * ε :=
    ((((tendsto_saddleRho_atTop hℓ hs0 hs1 hk).const_mul 2).div_const C).mul_const ε).eventually
      (Ici_mem_nhds hη_lt)
  filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk, hu_ev, hdet_ev, hρ_ev] with
    n ⟨hk_pos, hkn⟩ ha_pos hdet_n hρ_bd θ ω hp
  have ht_pos : 0 < saddleT ℓ n (k n) := saddleT_pos hℓ hk_pos hkn
  have hρ_pos : 0 < saddleRho ℓ n (k n) := saddleRho_pos hℓ hk_pos hkn
  have hQ_ge := re_saddleQ_ge_majorCut_sum hℓ n (k n) ht_pos hρ_pos.le hp
  rw [sum_Icc_pow_mul_add_sq_eq hℓ hk_pos hkn θ ω] at hQ_ge
  set Θ : ℝ := (saddleLambda ℓ n (k n))⁻¹ * θ
  set Ω : ℝ := (saddleMu ℓ n (k n))⁻¹ * ω
  set a : ℝ := majorFormU ℓ n (k n) - ε
  set b : ℝ := majorFormV ℓ n (k n)
  set c : ℝ := majorFormW ℓ n (k n) - ε
  have hsq_nn : 0 ≤ a * (a * Θ ^ 2 + 2 * b * Θ * Ω + c * Ω ^ 2) := by
    rw [show a * (a * Θ ^ 2 + 2 * b * Θ * Ω + c * Ω ^ 2) =
      (a * Θ + b * Ω) ^ 2 + (a * c - b ^ 2) * Ω ^ 2 by ring]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hdet_n.le (sq_nonneg _))
  have hquad_ge : ε * (Θ ^ 2 + Ω ^ 2) ≤
      majorFormU ℓ n (k n) * Θ ^ 2 + 2 * majorFormV ℓ n (k n) * Θ * Ω +
        majorFormW ℓ n (k n) * Ω ^ 2 := by
    have := nonneg_of_mul_nonneg_right hsq_nn ha_pos; dsimp only [a, b, c] at this; linarith
  have hΘΩ : Θ ^ 2 + Ω ^ 2 =
      (saddleLambda ℓ n (k n))⁻¹ ^ 2 * θ ^ 2 + (saddleMu ℓ n (k n))⁻¹ ^ 2 * ω ^ 2 := by
    dsimp only [Θ, Ω]; ring
  rw [← hΘΩ]
  exact ((mul_le_mul_of_nonneg_right hρ_bd (by positivity)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hquad_ge (by positivity))).trans hQ_ge

/-! ### Section 3.2: Minor patch lower bound and exponential decay -/

/-- Auxiliary complex series $W(t, \theta, \omega) := \sum_{p=1}^\infty e^{-pt}(1 -
e^{i(\omega + p\theta)})$. -/
noncomputable def minorSeriesW (t θ ω : ℝ) : ℂ :=
  ∑' p : ℕ, (Real.exp (-((p + 1 : ℕ) : ℝ) * t) : ℂ) *
    (1 - Complex.exp (Complex.I * ((ω : ℂ) + ((p + 1 : ℕ) : ℂ) * (θ : ℂ))))

theorem minorSeriesW_def (t θ ω : ℝ) :
    minorSeriesW t θ ω =
      ∑' p : ℕ, (Real.exp (-((p + 1 : ℕ) : ℝ) * t) : ℂ) *
        (1 - Complex.exp (Complex.I * ((ω : ℂ) + ((p + 1 : ℕ) : ℂ) * (θ : ℂ)))) := by rfl

/-- Minor-patch denominator $Y(t, \theta) := e^{2t} - 2e^t\cos\theta + 1$. -/
noncomputable def minorDenY (t θ : ℝ) : ℝ :=
  Real.exp (2 * t) - 2 * Real.exp t * Real.cos θ + 1

theorem minorDenY_def (t θ : ℝ) :
    minorDenY t θ = Real.exp (2 * t) - 2 * Real.exp t * Real.cos θ + 1 := by rfl

/-- Alternate sum-of-squares form $Y(t, \theta) = (e^t - 1)^2 + 2e^t(1 - \cos\theta)$. -/
theorem minorDenY_eq (t θ : ℝ) :
    minorDenY t θ = (Real.exp t - 1) ^ 2 + 2 * Real.exp t * (1 - Real.cos θ) := by
  rw [minorDenY_def, show 2 * t = t + t by ring, Real.exp_add]; ring

/-- Strict positivity $Y(t, \theta) > 0$ for all $t > 0$ and $\theta \in \mathbb{R}$. -/
theorem minorDenY_pos {t : ℝ} (ht : 0 < t) (θ : ℝ) : 0 < minorDenY t θ := by
  rw [minorDenY_eq]
  have h1 : 0 < (Real.exp t - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht))
  have h2 : 0 ≤ 2 * Real.exp t * (1 - Real.cos θ) :=
    mul_nonneg (mul_nonneg two_pos.le (Real.exp_pos t).le) (sub_nonneg.mpr (Real.cos_le_one θ))
  linarith

private lemma summable_exp_neg_pnat (t : ℝ) (ht : 0 < t) :
    Summable fun p : ℕ ↦ Real.exp (-((p + 1 : ℕ) : ℝ) * t) := by
  refine ((summable_geometric_of_lt_one (Real.exp_pos (-t)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).mul_left (Real.exp (-t))).congr fun p ↦ ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring

private lemma summable_minorSeriesW (t θ ω : ℝ) (ht : 0 < t) :
    Summable fun p : ℕ ↦ (Real.exp (-((p + 1 : ℕ) : ℝ) * t) : ℂ) *
      (1 - Complex.exp (Complex.I * ((ω : ℂ) + ((p + 1 : ℕ) : ℂ) * (θ : ℂ)))) := by
  refine Summable.of_norm_bounded ((summable_exp_neg_pnat t ht).mul_left 2) fun p ↦ ?_
  have hrot : ‖1 - Complex.exp (Complex.I * ((ω : ℂ) + ((p + 1 : ℕ) : ℂ) * (θ : ℂ)))‖ ≤ 2 := by
    simpa [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast] using
      norm_one_sub_cexp_I_le (ω + ((p + 1 : ℕ) : ℝ) * θ)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  linarith [mul_le_mul_of_nonneg_left hrot (Real.exp_pos (-((p + 1 : ℕ) : ℝ) * t)).le]

/-- Single-axis minor-patch lower bound $\rho\,\mathrm{Re}\,W(t, \theta, \omega) \le
\mathrm{Re}\,Q_{n,k}^{[\ell]}(t, \rho, \theta, \omega)$ for $\ell \ge 2$, $t > 0$, and
$\rho \ge 0$. -/
theorem re_saddleQ_ge_minorSeriesW {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (n k : ℕ) {t ρ : ℝ} (ht : 0 < t)
    (hρ : 0 ≤ ρ) (θ ω : ℝ) :
    ρ * (minorSeriesW t θ ω).re ≤ (saddleQ ℓ n k t ρ θ ω).re := by
  have haxis := re_saddleQ_ge_single_axis (by omega : 1 ≤ ℓ) n k ht hρ θ ω
  have hW_re : (minorSeriesW t θ ω).re = 2 * ∑' p : ℕ+, Real.exp (-((p : ℕ) : ℝ) * t) *
      Real.sin ((ω + ((p : ℕ) : ℝ) * θ) / 2) ^ 2 := by
    rw [minorSeriesW_def, Complex.re_tsum (summable_minorSeriesW t θ ω ht),
      ← Equiv.pnatEquivNat.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    have hidx : (Equiv.pnatEquivNat p + 1 : ℕ) = (p : ℕ) := PNat.natPred_add_one p
    have h1sub : (1 - Complex.exp (Complex.I * ((ω : ℂ) + ((p : ℕ) : ℂ) * (θ : ℂ)))).re =
        2 * Real.sin ((ω + ((p : ℕ) : ℝ) * θ) / 2) ^ 2 := by
      simpa [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast] using
        one_sub_cexp_I_re (ω + ((p : ℕ) : ℝ) * θ)
    simp only [hidx, Complex.re_ofReal_mul, h1sub]; ring
  have hterm_le : ∀ p : ℕ+, Real.exp (-((p : ℕ) : ℝ) * t) *
        Real.sin ((ω + ((p : ℕ) : ℝ) * θ) / 2) ^ 2 ≤
      ((p : ℕ) : ℝ) ^ ((ℓ : ℤ) - 2) * Real.exp (-((p : ℕ) : ℝ) * t) *
        Real.sin ((ω + ((p : ℕ) : ℝ) * θ) / 2) ^ 2 := fun p ↦ by
    have hp1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) ^ ((ℓ : ℤ) - 2) := by
      rw [show (ℓ : ℤ) - 2 = ((ℓ - 2 : ℕ) : ℤ) by omega, zpow_natCast]
      exact one_le_pow₀ (by exact_mod_cast p.pos)
    have hnn : 0 ≤ Real.exp (-((p : ℕ) : ℝ) * t) *
        Real.sin ((ω + ((p : ℕ) : ℝ) * θ) / 2) ^ 2 := by positivity
    linarith [mul_le_mul_of_nonneg_right hp1 hnn]
  have hsum_nat : Summable fun m : ℕ ↦ Real.exp (-(((Equiv.pnatEquivNat.symm m : ℕ+) : ℕ) : ℝ) *
      t) * Real.sin ((ω + (((Equiv.pnatEquivNat.symm m : ℕ+) : ℕ) : ℝ) * θ) / 2) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      (summable_exp_neg_pnat t ht)
    simp only [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe, Nat.succ_eq_add_one]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.sin_sq_le_one _)
  have hsum_w : Summable fun p : ℕ+ ↦ Real.exp (-((p : ℕ) : ℝ) * t) *
      Real.sin ((ω + ((p : ℕ) : ℝ) * θ) / 2) ^ 2 :=
    Equiv.pnatEquivNat.symm.summable_iff.mp hsum_nat
  have htsum_le :=
    hsum_w.tsum_le_tsum hterm_le (summable_single_axis_term (by omega : 1 ≤ ℓ) ht θ ω)
  rw [hW_re]; linarith [haxis, mul_le_mul_of_nonneg_left htsum_le (by positivity : 0 ≤ 2 * ρ)]

/-- Exact real part identity for $W(t, \theta, \omega)$ for $t > 0$. -/
theorem re_minorSeriesW_eq {t : ℝ} (ht : 0 < t) (θ ω : ℝ) :
    (minorSeriesW t θ ω).re =
      (Real.exp t - 1)⁻¹ + (Real.cos ω - Real.exp t * Real.cos (ω + θ)) / minorDenY t θ := by
  let r₁ : ℂ := Complex.exp (-(t : ℂ))
  let r₂ : ℂ := Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))
  have hr₁ : ‖r₁‖ < 1 := by
    rw [Complex.norm_exp, show (-(t : ℂ)).re = -t by simp]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hr₂ : ‖r₂‖ < 1 := by
    rw [Complex.norm_exp, show (-(t : ℂ) + Complex.I * (θ : ℂ)).re = -t by simp]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hs₁ : HasSum (fun p : ℕ ↦ r₁ ^ (p + 1)) (r₁ * (1 - r₁)⁻¹) := by
    simpa [pow_succ'] using (hasSum_geometric_of_norm_lt_one hr₁).mul_left r₁
  have hs₂ : HasSum (fun p : ℕ ↦ Complex.exp (Complex.I * (ω : ℂ)) * r₂ ^ (p + 1))
      (Complex.exp (Complex.I * (ω : ℂ)) * (r₂ * (1 - r₂)⁻¹)) := by
    simpa [pow_succ', mul_assoc] using
      ((hasSum_geometric_of_norm_lt_one hr₂).mul_left r₂).mul_left
        (Complex.exp (Complex.I * (ω : ℂ)))
  have hW_eq : minorSeriesW t θ ω =
      r₁ * (1 - r₁)⁻¹ - Complex.exp (Complex.I * (ω : ℂ)) * (r₂ * (1 - r₂)⁻¹) := by
    rw [minorSeriesW_def, ← (hs₁.sub hs₂).tsum_eq]
    refine tsum_congr fun p ↦ ?_
    have hp₁ : (Real.exp (-((p + 1 : ℕ) : ℝ) * t) : ℂ) = r₁ ^ (p + 1) := by
      dsimp only [r₁]; rw [← Complex.exp_nat_mul, Complex.ofReal_exp]; congr 1; push_cast; ring
    have hp₂ : (Real.exp (-((p + 1 : ℕ) : ℝ) * t) : ℂ) *
          Complex.exp (Complex.I * ((ω : ℂ) + ((p + 1 : ℕ) : ℂ) * (θ : ℂ))) =
        Complex.exp (Complex.I * (ω : ℂ)) * r₂ ^ (p + 1) := by
      dsimp only [r₂]
      rw [← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [mul_sub, mul_one]; rw [hp₁] at *; linear_combination -hp₂
  have hexp_t_ne : Real.exp t - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)).ne'
  have hr₁_eq : r₁ * (1 - r₁)⁻¹ = (((Real.exp t - 1)⁻¹ : ℝ) : ℂ) := by
    have h1r : 1 - r₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ by linarith [hr₁, h ▸ norm_one])
    have hexp_c : Complex.exp (t : ℂ) - 1 = (((Real.exp t - 1 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_one]
    have hne_c : Complex.exp (t : ℂ) - 1 ≠ 0 := hexp_c ▸ Complex.ofReal_ne_zero.mpr hexp_t_ne
    rw [show r₁ = (Complex.exp (t : ℂ))⁻¹ from by dsimp only [r₁]; rw [Complex.exp_neg],
      Complex.ofReal_inv, ← hexp_c]
    field_simp [h1r, hne_c, Complex.exp_ne_zero]
  set z : ℂ := Complex.exp ((t : ℂ) - Complex.I * (θ : ℂ)) - 1
  have hz_ne : z ≠ 0 := fun h ↦ by
    have hnorm := congrArg norm (sub_eq_zero.mp h)
    rw [Complex.norm_exp, norm_one, show ((t : ℂ) - Complex.I * (θ : ℂ)).re = t by simp] at hnorm
    linarith [Real.one_lt_exp_iff.mpr ht]
  have hr₂_eq : r₂ * (1 - r₂)⁻¹ = z⁻¹ := by
    have h1r : 1 - r₂ ≠ 0 := sub_ne_zero.mpr (fun h ↦ by linarith [hr₂, h ▸ norm_one])
    rw [show r₂ = (Complex.exp ((t : ℂ) - Complex.I * (θ : ℂ)))⁻¹ from by
      dsimp only [r₂]; rw [← Complex.exp_neg]; congr 1; ring]
    dsimp only [z]; field_simp [h1r, hz_ne, Complex.exp_ne_zero]
  have hz_re : z.re = Real.exp t * Real.cos θ - 1 := by dsimp only [z]; simp [Complex.exp_re]
  have hz_im : z.im = -(Real.exp t * Real.sin θ) := by dsimp only [z]; simp [Complex.exp_im]
  have hz_nsq : Complex.normSq z = minorDenY t θ := by
    rw [Complex.normSq_apply, hz_re, hz_im, minorDenY_def, show 2 * t = t + t by ring, Real.exp_add]
    linear_combination Real.exp t ^ 2 * Real.cos_sq_add_sin_sq θ
  have hexp_re : (Complex.exp (Complex.I * (ω : ℂ))).re = Real.cos ω := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  have hexp_im : (Complex.exp (Complex.I * (ω : ℂ))).im = Real.sin ω := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_im]
  have hrot_re : (Complex.exp (Complex.I * (ω : ℂ)) * z⁻¹).re =
      (Real.exp t * Real.cos (ω + θ) - Real.cos ω) / minorDenY t θ := by
    rw [Complex.inv_def, ← mul_assoc, Complex.re_mul_ofReal, hz_nsq, div_eq_mul_inv]
    congr 1
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, hz_re, hz_im, hexp_re, hexp_im,
      Real.cos_add]
    ring
  rw [hW_eq, Complex.sub_re, hr₁_eq, Complex.ofReal_re, hr₂_eq, hrot_re]; ring

/-- Key minor-patch lower bound (`keymineq`) for $t > 0$. -/
theorem re_minorSeriesW_ge_key {t : ℝ} (ht : 0 < t) (θ ω : ℝ) :
    (Real.exp t - 1)⁻¹ - 1 / 2 +
        (-Real.cos ω * (Real.exp t - 1) + Real.exp t * Real.sin ω * Real.sin θ) / minorDenY t θ ≤
      (minorSeriesW t θ ω).re := by
  rw [re_minorSeriesW_eq ht θ ω]
  have hY_pos : 0 < minorDenY t θ := minorDenY_pos ht θ
  have hsplit : Real.cos ω - Real.exp t * Real.cos (ω + θ) =
      (-Real.cos ω * (Real.exp t - 1) + Real.exp t * Real.sin ω * Real.sin θ) +
        Real.exp t * Real.cos ω * (1 - Real.cos θ) := by rw [Real.cos_add]; ring
  have hrem_bd : -(1 / 2 : ℝ) ≤ Real.exp t * Real.cos ω * (1 - Real.cos θ) / minorDenY t θ := by
    rw [le_div_iff₀ hY_pos, minorDenY_eq]
    have h1cos : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
    have hcos_ge : -1 ≤ Real.cos ω := Real.neg_one_le_cos ω
    have hmul : -Real.exp t * (1 - Real.cos θ) ≤ Real.exp t * Real.cos ω * (1 - Real.cos θ) :=
      calc -Real.exp t * (1 - Real.cos θ) = Real.exp t * (-1) * (1 - Real.cos θ) := by ring
        _ ≤ Real.exp t * Real.cos ω * (1 - Real.cos θ) := by gcongr
    nlinarith [sq_nonneg (Real.exp t - 1)]
  rw [hsplit]
  conv_rhs => rw [add_div]
  linarith

/-- Elementary algebraic bound $|\sin\theta / (c - \cos\theta)| \le (\sqrt{c^2 - 1})^{-1}$ for
$c > 1$, proved via $(c - \cos\theta)^2 - (c^2 - 1)\sin^2\theta = (c\cos\theta - 1)^2 \ge 0$. -/
theorem abs_sin_div_sub_cos_le {c : ℝ} (hc : 1 < c) (θ : ℝ) :
    |Real.sin θ / (c - Real.cos θ)| ≤ (Real.sqrt (c ^ 2 - 1))⁻¹ := by
  have hden_pos : 0 < c - Real.cos θ := by linarith [Real.cos_le_one θ]
  have hc2_pos : 0 < c ^ 2 - 1 := by nlinarith
  have hid : (c - Real.cos θ) ^ 2 - (c ^ 2 - 1) * Real.sin θ ^ 2 = (c * Real.cos θ - 1) ^ 2 := by
    linear_combination -(c ^ 2 - 1) * Real.cos_sq_add_sin_sq θ
  have hle : (c ^ 2 - 1) * Real.sin θ ^ 2 ≤ (c - Real.cos θ) ^ 2 := by
    linarith [sq_nonneg (c * Real.cos θ - 1)]
  have hsq : (Real.sin θ / (c - Real.cos θ)) ^ 2 ≤ ((Real.sqrt (c ^ 2 - 1))⁻¹) ^ 2 := by
    rw [div_pow, inv_pow, Real.sq_sqrt hc2_pos.le, ← one_div,
      div_le_div_iff₀ (sq_pos_of_pos hden_pos) hc2_pos]
    linarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (inv_pos.mpr (Real.sqrt_pos.mpr hc2_pos)).le)

/-- Case 1 minor-patch lower bound (`mincase1eq`) when $\pi / 2 < |\omega| \le \pi$ and
$t > 0$. -/
theorem re_minorSeriesW_ge_case1 {t : ℝ} (ht : 0 < t) (θ : ℝ) {ω : ℝ} (hω_lo : Real.pi / 2 < |ω|)
    (hω_hi : |ω| ≤ Real.pi) :
    (Real.exp (2 * t) - 1)⁻¹ - 1 / 2 ≤ (minorSeriesW t θ ω).re := by
  have hkey := re_minorSeriesW_ge_key ht θ ω
  have hY_pos : 0 < minorDenY t θ := minorDenY_pos ht θ
  have hcos_nonpos : Real.cos ω ≤ 0 := by
    rw [← Real.cos_abs]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le hω_lo.le (by linarith [Real.pi_pos])
  have hterm1 : 0 ≤ -Real.cos ω * (Real.exp t - 1) :=
    mul_nonneg (neg_nonneg.mpr hcos_nonpos) (sub_nonneg.mpr (Real.one_le_exp ht.le))
  set c : ℝ := (Real.exp (2 * t) + 1) / (2 * Real.exp t)
  have het_gt : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
  have he2t_gt : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.mpr (by linarith)
  have hc_gt : 1 < c := by
    dsimp only [c]
    rw [lt_div_iff₀ (by positivity), one_mul, show 2 * t = t + t by ring, Real.exp_add]
    nlinarith
  have hY_eq : minorDenY t θ = 2 * Real.exp t * (c - Real.cos θ) := by
    rw [minorDenY_def]; dsimp only [c]; field_simp [(Real.exp_pos t).ne']; ring
  have hc2_eq : c ^ 2 - 1 = ((Real.exp (2 * t) - 1) / (2 * Real.exp t)) ^ 2 := by
    dsimp only [c]; rw [show 2 * t = t + t by ring, Real.exp_add]
    field_simp [(Real.exp_pos t).ne']; ring
  have hsqrt_eq : Real.sqrt (c ^ 2 - 1) = (Real.exp (2 * t) - 1) / (2 * Real.exp t) := by
    rw [hc2_eq, Real.sqrt_sq (div_nonneg (sub_nonneg.mpr he2t_gt.le) (by positivity))]
  have hden_ne : c - Real.cos θ ≠ 0 := by linarith [Real.cos_le_one θ]
  have hsin_bd : |Real.sin θ / minorDenY t θ| ≤ (Real.exp (2 * t) - 1)⁻¹ := by
    have hY_div : Real.sin θ / minorDenY t θ =
        (2 * Real.exp t)⁻¹ * (Real.sin θ / (c - Real.cos θ)) := by
      rw [hY_eq]; field_simp [(Real.exp_pos t).ne', hden_ne]
    rw [hY_div, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
    calc (2 * Real.exp t)⁻¹ * |Real.sin θ / (c - Real.cos θ)|
        ≤ (2 * Real.exp t)⁻¹ * (Real.sqrt (c ^ 2 - 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (abs_sin_div_sub_cos_le hc_gt θ) (by positivity)
      _ = (Real.exp (2 * t) - 1)⁻¹ := by
          rw [hsqrt_eq]; field_simp [(Real.exp_pos t).ne', (sub_pos.mpr he2t_gt).ne']
  have habs : |Real.exp t * Real.sin ω * Real.sin θ / minorDenY t θ| ≤
      Real.exp t / (Real.exp (2 * t) - 1) := by
    rw [show Real.exp t * Real.sin ω * Real.sin θ / minorDenY t θ =
        Real.exp t * Real.sin ω * (Real.sin θ / minorDenY t θ) by ring,
      abs_mul, abs_mul, abs_of_pos (Real.exp_pos t)]
    calc Real.exp t * |Real.sin ω| * |Real.sin θ / minorDenY t θ|
        ≤ Real.exp t * 1 * (Real.exp (2 * t) - 1)⁻¹ := by gcongr; exact Real.abs_sin_le_one ω
      _ = Real.exp t / (Real.exp (2 * t) - 1) := by ring
  have hsin_ωθ := (neg_abs_le (Real.exp t * Real.sin ω * Real.sin θ / minorDenY t θ)).trans'
    (neg_le_neg habs)
  have halg : (Real.exp t - 1)⁻¹ - Real.exp t / (Real.exp (2 * t) - 1) =
      (Real.exp (2 * t) - 1)⁻¹ := by
    rw [show Real.exp (2 * t) - 1 = (Real.exp t - 1) * (Real.exp t + 1) by
      rw [show 2 * t = t + t by ring, Real.exp_add]; ring]
    field_simp [(sub_pos.mpr het_gt).ne', (by positivity : Real.exp t + 1 ≠ 0)]; ring
  rw [add_div] at hkey
  linarith [div_nonneg hterm1 hY_pos.le]

/-- Case 2 minor-patch lower bound (`mincase2eq`) when $0 < t < |\theta| \le \pi$. -/
theorem re_minorSeriesW_ge_case2 {t : ℝ} (ht0 : 0 < t) {θ : ℝ} (hθt : t < |θ|)
    (hθpi : |θ| ≤ Real.pi) (ω : ℝ) :
    (Real.exp t - 1)⁻¹ - 1 / 2 - Real.exp (t / 2) / Real.sqrt (minorDenY t t) ≤
      (minorSeriesW t θ ω).re := by
  have hkey := re_minorSeriesW_ge_key ht0 θ ω
  have hY_pos : 0 < minorDenY t θ := minorDenY_pos ht0 θ
  have hYt_pos : 0 < minorDenY t t := minorDenY_pos ht0 t
  set c₁ : ℝ := -(Real.exp t - 1)
  set c₂ : ℝ := Real.exp t * Real.sin θ
  have hcs_sq : (c₁ * Real.cos ω + c₂ * Real.sin ω) ^ 2 ≤ c₁ ^ 2 + c₂ ^ 2 := by
    have htrig := Real.cos_sq_add_sin_sq ω
    nlinarith [sq_nonneg (c₁ * Real.sin ω - c₂ * Real.cos ω)]
  have hcs : -Real.sqrt (c₁ ^ 2 + c₂ ^ 2) ≤ c₁ * Real.cos ω + c₂ * Real.sin ω :=
    (abs_le_of_sq_le_sq' (by rw [Real.sq_sqrt (by positivity)]; exact hcs_sq)
      (Real.sqrt_nonneg _)).1
  have hsq_bd : c₁ ^ 2 + c₂ ^ 2 ≤ Real.exp t * minorDenY t θ := by
    have h1cos : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
    have hmul_e : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hrewrite : c₁ ^ 2 + c₂ ^ 2 = Real.exp t * (Real.exp (-t) * (Real.exp t - 1) ^ 2 +
        Real.exp t * (1 - Real.cos θ) * (1 + Real.cos θ)) := by
      dsimp only [c₁, c₂]
      linear_combination -(Real.exp t - 1) ^ 2 * hmul_e +
        Real.exp t ^ 2 * Real.cos_sq_add_sin_sq θ
    rw [hrewrite, minorDenY_eq]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos t).le
    have h2 : 0 ≤ Real.exp t * (1 - Real.cos θ) := mul_nonneg (Real.exp_pos t).le h1cos
    have h1plus : 1 + Real.cos θ ≤ 2 := by linarith [Real.cos_le_one θ]
    linarith [mul_le_of_le_one_left (sq_nonneg (Real.exp t - 1))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht0.le)),
      mul_le_mul_of_nonneg_left h1plus h2]
  have hsqrt_bd : Real.sqrt (c₁ ^ 2 + c₂ ^ 2) ≤ Real.exp (t / 2) * Real.sqrt (minorDenY t θ) := by
    calc Real.sqrt (c₁ ^ 2 + c₂ ^ 2) ≤ Real.sqrt (Real.exp t * minorDenY t θ) :=
          Real.sqrt_le_sqrt hsq_bd
      _ = Real.sqrt (Real.exp (t / 2) ^ 2 * minorDenY t θ) := by
          rw [← Real.exp_nat_mul, show (2 : ℕ) * (t / 2) = t by push_cast; ring]
      _ = Real.exp (t / 2) * Real.sqrt (minorDenY t θ) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  have hcos_le : Real.cos θ ≤ Real.cos t := by
    rw [← Real.cos_abs θ]; exact Real.cos_le_cos_of_nonneg_of_le_pi ht0.le hθpi hθt.le
  have hY_ge : minorDenY t t ≤ minorDenY t θ := by
    rw [minorDenY_def, minorDenY_def]; nlinarith [(Real.exp_pos t).le]
  have hdiv_bd : Real.exp (t / 2) * Real.sqrt (minorDenY t θ) / minorDenY t θ ≤
      Real.exp (t / 2) / Real.sqrt (minorDenY t t) := by
    have hmul_sq : minorDenY t θ = Real.sqrt (minorDenY t θ) * Real.sqrt (minorDenY t θ) :=
      (Real.mul_self_sqrt hY_pos.le).symm
    have hsqrt_Y : Real.sqrt (minorDenY t θ) / minorDenY t θ = (Real.sqrt (minorDenY t θ))⁻¹ := by
      nth_rw 2 [hmul_sq]; field_simp [(Real.sqrt_pos.mpr hY_pos).ne']
    rw [mul_div_assoc, hsqrt_Y, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.sqrt_pos.mpr hYt_pos)
      (Real.sqrt_le_sqrt hY_ge)
  have hnum : c₁ * Real.cos ω + c₂ * Real.sin ω =
      -Real.cos ω * (Real.exp t - 1) + Real.exp t * Real.sin ω * Real.sin θ := by
    dsimp only [c₁, c₂]; ring
  have hquot : -(Real.exp (t / 2) / Real.sqrt (minorDenY t t)) ≤
      (-Real.cos ω * (Real.exp t - 1) + Real.exp t * Real.sin ω * Real.sin θ) / minorDenY t θ := by
    rw [← hnum, le_div_iff₀ hY_pos]
    have h1 := mul_le_mul_of_nonneg_right hdiv_bd hY_pos.le
    rw [div_mul_cancel₀ _ hY_pos.ne'] at h1
    linarith
  linarith

private lemma tendsto_exp_sub_one_div_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ (Real.exp t - 1) / t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hslope := (Real.hasDerivAt_exp 0).tendsto_slope_zero
  simp only [Real.exp_zero, zero_add, smul_eq_mul] at hslope
  refine (hslope.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); field_simp [ht.ne']

private lemma tendsto_sin_div_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ Real.sin t / t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hslope := (Real.hasDerivAt_sin 0).tendsto_slope_zero
  simp only [Real.sin_zero, Real.cos_zero, sub_zero, zero_add, smul_eq_mul] at hslope
  refine (hslope.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); field_simp [ht.ne']

/-- Small-$t$ limit $t\bigl((e^{2t} - 1)^{-1} - 1/2\bigr) \to 1/2$ as $t \to 0^+$. -/
theorem tendsto_case1_bound_mul :
    Tendsto (fun t : ℝ ↦ t * ((Real.exp (2 * t) - 1)⁻¹ - 1 / 2)) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
  have h2t_nhds : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using
      ((continuous_const_mul (2 : ℝ)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
  have ht2 : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h2t_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact mul_pos two_pos ht
  have hinv : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * ((Real.exp (2 * t) - 1) / (2 * t))⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 * 1⁻¹)) :=
    ((tendsto_exp_sub_one_div_nhdsGT_zero.comp ht2).inv₀ one_ne_zero).const_mul (1 / 2)
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    ((continuous_id : Continuous fun x : ℝ ↦ x).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hsub := hinv.sub (hid.div_const 2)
  rw [inv_one, mul_one, zero_div, sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have he2 : Real.exp (2 * t) - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))).ne'
  field_simp [ht.ne', he2]

/-- Small-$t$ limit $t\bigl((e^t - 1)^{-1} - 1/2 - e^{t/2}/\sqrt{Y(t, t)}\bigr) \to
1 - 1/\sqrt{2}$ as $t \to 0^+$. -/
theorem tendsto_case2_bound_mul :
    Tendsto (fun t : ℝ ↦ t * ((Real.exp t - 1)⁻¹ - 1 / 2 - Real.exp (t / 2) /
        Real.sqrt (minorDenY t t)))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 - 1 / Real.sqrt 2)) := by
  have hterm1 : Tendsto (fun t : ℝ ↦ t / (Real.exp t - 1)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h1 := tendsto_exp_sub_one_div_nhdsGT_zero.inv₀ one_ne_zero
    rw [inv_one] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _; rw [inv_div]
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    ((continuous_id : Continuous fun x : ℝ ↦ x).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hterm2 : Tendsto (fun t : ℝ ↦ t / 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hid.div_const 2
  have hhalf : Tendsto (fun t : ℝ ↦ t / 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hterm2, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact half_pos ht
  have hexp_half : Tendsto (fun t : ℝ ↦ Real.exp (t / 2)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hterm2
  have hexp_t : Tendsto (fun t : ℝ ↦ Real.exp t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [Real.exp_zero] using (Real.continuous_exp.continuousAt.tendsto (x := (0 : ℝ))).mono_left
      nhdsWithin_le_nhds
  have hY_div : Tendsto (fun t : ℝ ↦ minorDenY t t / t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
    have hsum := (tendsto_exp_sub_one_div_nhdsGT_zero.pow 2).add
      (hexp_t.mul ((tendsto_sin_div_nhdsGT_zero.comp hhalf).pow 2))
    rw [one_pow, one_mul, show (1 : ℝ) + 1 = 2 by norm_num] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
      rw [show t = 2 * (t / 2) by ring, Real.sin_sq_eq_half_sub]; ring
    dsimp only [Function.comp_def]
    rw [minorDenY_eq, hcos]; field_simp [ht.ne']
  have hterm3 := hexp_half.div (Real.continuous_sqrt.continuousAt.tendsto.comp hY_div)
    (Real.sqrt_pos.mpr two_pos).ne'
  have htot := (hterm1.sub hterm2).sub hterm3
  rw [sub_zero] at htot
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hsqrt : Real.sqrt (minorDenY t t / t ^ 2) = Real.sqrt (minorDenY t t) / t := by
    rw [Real.sqrt_div (minorDenY_pos ht t).le, Real.sqrt_sq ht.le]
  dsimp only [Pi.div_apply, Function.comp_def]
  rw [hsqrt]; field_simp [ht.ne', (Real.sqrt_pos.mpr (minorDenY_pos ht t)).ne']

/-- Minor-patch uniform exponential-rate lower bound: there exists $\eta_{\mathrm{min}} > 0$
such that eventually in $n$, $\mathrm{Re}\,Q_{n,k_n}^{[\ell]}(t_n, \rho_n, \theta, \omega) \ge
\eta_{\mathrm{min}}\, n^{1/\ell}$ for all $(\theta, \omega) \in \mathcal{D}_{\mathrm{min}}(t_n)$.
-/
theorem exists_minorPatch_re_saddleQ_ge {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    ∃ η_min : ℝ, 0 < η_min ∧ ∀ᶠ n : ℕ in atTop, ∀ θ ω : ℝ,
      (θ, ω) ∈ minorPatch (saddleT ℓ n (k n)) →
        η_min * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) ≤
          (saddleQ ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) θ ω).re := by
  have hsqrt2_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hc_pos : 0 < 1 - 1 / Real.sqrt 2 := by
    rw [sub_pos, div_lt_one (by positivity)]; exact hsqrt2_gt
  set ε : ℝ := (1 - 1 / Real.sqrt 2) / 2
  have hε_pos : 0 < ε := half_pos hc_pos
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hε_lt1 : ε < 1 / 2 := by
    have : 1 / (2 : ℝ) < 1 / Real.sqrt 2 := one_div_lt_one_div_of_lt (by positivity) hsqrt2_lt
    dsimp only [ε]; linarith
  have hW_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ε ≤ t * ((Real.exp (2 * t) - 1)⁻¹ - 1 / 2) ∧
        ε ≤ t * ((Real.exp t - 1)⁻¹ - 1 / 2 - Real.exp (t / 2) / Real.sqrt (minorDenY t t)) :=
    (tendsto_case1_bound_mul.eventually (Ici_mem_nhds hε_lt1)).and
      (tendsto_case2_bound_mul.eventually (Ici_mem_nhds (half_lt_self hc_pos)))
  have hWn_ev : ∀ᶠ n : ℕ in atTop, ∀ θ ω : ℝ,
      (θ, ω) ∈ minorPatch (saddleT ℓ n (k n)) →
        ε / saddleT ℓ n (k n) ≤ (minorSeriesW (saddleT ℓ n (k n)) θ ω).re := by
    filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk,
      (tendsto_saddleT_nhdsGT_zero hℓ hs0 hs1 hk).eventually hW_ev] with n ⟨hk_pos, hkn⟩ ⟨hc1, hc2⟩
      θ ω hmem
    have ht_pos : 0 < saddleT ℓ n (k n) := saddleT_pos hℓ hk_pos hkn
    rw [mem_minorPatch] at hmem; rcases hmem with ⟨hθ, hω, hcases⟩
    rw [div_le_iff₀' ht_pos]
    rcases hcases with hθt | hωpi
    · exact hc2.trans (mul_le_mul_of_nonneg_left
        (re_minorSeriesW_ge_case2 ht_pos hθt (abs_lt.mpr hθ).le ω) ht_pos.le)
    · exact hc1.trans (mul_le_mul_of_nonneg_left
        (re_minorSeriesW_ge_case1 ht_pos θ hωpi (abs_lt.mpr hω).le) ht_pos.le)
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ]
  set η_lim : ℝ := ε * (saddleAsympRho ℓ s / (((ℓ : ℝ) - 1) * s))
  have hη_lim_pos : 0 < η_lim :=
    mul_pos hε_pos (div_pos (saddleAsympRho_pos hℓ hs0) (mul_pos hℓ1 hs0))
  have hrate : Tendsto (fun n : ℕ ↦
      ε * saddleRho ℓ n (k n) / (saddleT ℓ n (k n) * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))))
      atTop (𝓝 η_lim) := by
    have hq := ((tendsto_saddleRho_atTop hℓ hs0 hs1 hk).div
      ((tendsto_saddleT_div_rpow hℓ hs0 hs1 hk).const_mul (((ℓ : ℝ) - 1) * s))
      (by positivity)).const_mul ε
    rw [mul_one] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 1, eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with
      n hn ⟨hk_pos, hkn⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht_pos : 0 < saddleT ℓ n (k n) := saddleT_pos hℓ hk_pos hkn
    have hrpow_ne : (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    dsimp only [Pi.div_apply]
    rw [show -(1 : ℝ) / (ℓ : ℝ) = -((1 : ℝ) / (ℓ : ℝ)) by ring, Real.rpow_neg hn_pos.le]
    field_simp [ht_pos.ne', hrpow_ne, hℓ1.ne', hs0.ne']
  refine ⟨η_lim / 2, half_pos hη_lim_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk, hWn_ev,
    hrate.eventually (Ici_mem_nhds (half_lt_self hη_lim_pos))] with
    n hn ⟨hk_pos, hkn⟩ hWn hrate_bd θ ω hmem
  have hrpow_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have ht_pos : 0 < saddleT ℓ n (k n) := saddleT_pos hℓ hk_pos hkn
  have hρ_pos : 0 < saddleRho ℓ n (k n) := saddleRho_pos hℓ hk_pos hkn
  have hQ_ge := (mul_le_mul_of_nonneg_left (hWn θ ω hmem) hρ_pos.le).trans
    (re_saddleQ_ge_minorSeriesW hℓ n (k n) ht_pos hρ_pos.le θ ω)
  have hrate' := mul_le_mul_of_nonneg_right hrate_bd hrpow_pos.le
  have heq : ε * saddleRho ℓ n (k n) / (saddleT ℓ n (k n) * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) *
      (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) =
      saddleRho ℓ n (k n) * (ε / saddleT ℓ n (k n)) := by
    field_simp [ht_pos.ne', hrpow_pos.ne']
  linarith [hQ_ge, hrate', heq]

private lemma continuous_saddleIntegrand' (ℓ n k : ℕ) {t ρ : ℝ} (ht : 0 < t) :
    Continuous fun p : ℝ × ℝ ↦ saddleIntegrand ℓ n k t ρ p.1 p.2 := by
  have hsum : Continuous fun p : ℝ × ℝ ↦ ∑' δ : Fin ℓ → ℕ+,
      (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
        Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) *
        (1 - Complex.exp (Complex.I *
          ((p.2 : ℂ) + (((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (p.1 : ℂ)))) :=
    continuousOn_univ.mp (continuousOn_tsum (u := fun δ : Fin ℓ → ℕ+ ↦ 2 *
        ((∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (((ℓ : ℤ) - 1) - (j : ℤ) - 1)) *
          Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * t)))
      (fun _ ↦ Continuous.continuousOn (by fun_prop))
      ((summable_staircaseZ_term ℓ ((ℓ : ℤ) - 1) ht).mul_left 2)
      fun δ p _ ↦ norm_saddleQ_term_le' ℓ t p.1 p.2 δ)
  have hQ : Continuous fun p : ℝ × ℝ ↦ saddleQ ℓ n k t ρ p.1 p.2 := by
    simp_rw [saddleQ_apply]
    exact ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).add
      (continuous_const.mul hsum)
  rw [saddleIntegrand_def]; exact Complex.continuous_exp.comp hQ.neg

/-- Integrability of `saddleIntegrand` on `majorPatch t` for $t > 0$. -/
theorem integrableOn_saddleIntegrand_majorPatch (ℓ n k : ℕ) {t ρ : ℝ} (ht : 0 < t) :
    IntegrableOn (fun p : ℝ × ℝ ↦ saddleIntegrand ℓ n k t ρ p.1 p.2) (majorPatch t) :=
  ((continuous_saddleIntegrand' ℓ n k ht).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.inter_subset_left.trans
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))

/-- Integrability of `saddleIntegrand` on `minorPatch t` for $t > 0$. -/
theorem integrableOn_saddleIntegrand_minorPatch (ℓ n k : ℕ) {t ρ : ℝ} (ht : 0 < t) :
    IntegrableOn (fun p : ℝ × ℝ ↦ saddleIntegrand ℓ n k t ρ p.1 p.2) (minorPatch t) :=
  ((continuous_saddleIntegrand' ℓ n k ht).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.sdiff_subset.trans
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))

/-- Minor-patch integral exponential decay (`minintbdeq`): there exists $\eta_{\mathrm{min}} > 0$
such that eventually in $n$, $\frac{1}{(2\pi)^2}\left\|\int_{\mathcal{D}_{\mathrm{min}}(t_n)}
\mathcal{I}_{n,k_n}^{[\ell]}(t_n, \rho_n, \theta, \omega)\,\mathrm{d}\theta\,\mathrm{d}\omega
\right\| \le \exp(-\eta_{\mathrm{min}}\, n^{1/\ell})$. -/
theorem exists_norm_minorPatch_integral_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    ∃ η_min : ℝ, 0 < η_min ∧ ∀ᶠ n : ℕ in atTop,
      ‖((2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi : ℂ)⁻¹) *
          ∫ p in minorPatch (saddleT ℓ n (k n)),
            saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) p.1 p.2‖ ≤
        Real.exp (-η_min * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) := by
  obtain ⟨η_min, hη_pos, hQ_ev⟩ := exists_minorPatch_re_saddleQ_ge hℓ hs0 hs1 hk
  refine ⟨η_min, hη_pos, ?_⟩
  set B : Set (ℝ × ℝ) := Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hB_vol : volume B = ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (2 * Real.pi) := by
    rw [show B = Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi from rfl,
      MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Ioo]
    simp [show Real.pi - -Real.pi = 2 * Real.pi by ring]
  have hB_lt : volume B < ⊤ := by
    rw [hB_vol]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hB_real : volume.real B = (2 * Real.pi) ^ 2 := by
    rw [MeasureTheory.Measure.real_def, hB_vol, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), sq]
  filter_upwards [hQ_ev] with n hQn
  have hvol_lt : volume (minorPatch (saddleT ℓ n (k n))) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.sdiff_subset) hB_lt
  have hvol_le : volume.real (minorPatch (saddleT ℓ n (k n))) ≤ (2 * Real.pi) ^ 2 :=
    (MeasureTheory.measureReal_mono Set.sdiff_subset hB_lt.ne).trans_eq hB_real
  have hpt : ∀ p ∈ minorPatch (saddleT ℓ n (k n)),
      ‖saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) p.1 p.2‖ ≤
        Real.exp (-η_min * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) := fun p hp ↦ by
    rw [saddleIntegrand_apply, Complex.norm_exp, neg_re]
    exact Real.exp_le_exp.mpr (by linarith [hQn p.1 p.2 hp])
  have hint_le := MeasureTheory.norm_setIntegral_le_of_norm_le_const hvol_lt hpt
  have hpre : ‖((2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi : ℂ)⁻¹)‖ = ((2 * Real.pi) ^ 2)⁻¹ := by
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_two, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, ← mul_inv, ← sq]
  rw [norm_mul, hpre]
  calc ((2 * Real.pi) ^ 2)⁻¹ * ‖∫ p in minorPatch (saddleT ℓ n (k n)),
          saddleIntegrand ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) p.1 p.2‖
      ≤ ((2 * Real.pi) ^ 2)⁻¹ * (Real.exp (-η_min * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) *
          volume.real (minorPatch (saddleT ℓ n (k n)))) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ ≤ ((2 * Real.pi) ^ 2)⁻¹ * (Real.exp (-η_min * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) *
          (2 * Real.pi) ^ 2) := by gcongr
    _ = Real.exp (-η_min * (n : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) := by field_simp [Real.pi_ne_zero]

/-- Counterexample showing that the printed factor of $2$ in $\mathrm{Re}\,Q_n(\theta, \omega)
\ge 2\rho_n\,\mathrm{Re}\,W_n(\theta, \omega)$ on line 1023 of `arXiv:2506.06894v1` fails inside
`minorPatch 1` at $\ell = 2, t = 1, \rho = 1, \theta = 0, \omega = 5\pi / 6$. -/
theorem not_two_mul_minorSeriesW_le_re_saddleQ (n k : ℕ) :
    (0, 5 * Real.pi / 6) ∈ minorPatch 1 ∧
      ¬ (2 * (1 : ℝ) * (minorSeriesW 1 0 (5 * Real.pi / 6)).re ≤
        (saddleQ 2 n k 1 1 0 (5 * Real.pi / 6)).re) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨mem_minorPatch.mpr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    Or.inr (by rw [abs_of_pos (by positivity)]; linarith)⟩, fun hle ↦ ?_⟩
  have he1 : 2.7 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_sub : 0 < Real.exp 1 - 1 := by linarith
  have hcos : Real.cos (5 * Real.pi / 6) = -Real.sqrt 3 / 2 := by
    rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_six]; ring
  have hsqrt3 : 1.7 < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.7)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hW_ge : 3.7 / (Real.exp 1 - 1) ≤ 2 * (1 : ℝ) * (minorSeriesW 1 0 (5 * Real.pi / 6)).re := by
    rw [re_minorSeriesW_eq zero_lt_one 0 (5 * Real.pi / 6), add_zero, minorDenY_eq, Real.cos_zero,
      sub_self, mul_zero, add_zero, mul_one]
    have hexp_eq : (Real.exp 1 - 1)⁻¹ + (Real.cos (5 * Real.pi / 6) -
        Real.exp 1 * Real.cos (5 * Real.pi / 6)) / (Real.exp 1 - 1) ^ 2 =
        (1 - Real.cos (5 * Real.pi / 6)) / (Real.exp 1 - 1) := by
      field_simp [he_sub.ne']; ring
    rw [hexp_eq, hcos]
    have hnum : 3.7 ≤ 2 * (1 - (-Real.sqrt 3 / 2)) := by linarith
    calc 3.7 / (Real.exp 1 - 1)
        ≤ 2 * (1 - (-Real.sqrt 3 / 2)) / (Real.exp 1 - 1) :=
          div_le_div_of_nonneg_right hnum he_sub.le
      _ = 2 * ((1 - -Real.sqrt 3 / 2) / (Real.exp 1 - 1)) := by ring
  let g : (Fin 2 → ℕ+) → ℝ := fun δ ↦
    (∏ j : Fin 2, ((δ j : ℕ) : ℝ) ^ (((2 : ℕ) : ℤ) - 2 - (j : ℤ))) *
      Real.exp (-(((∏ j : Fin 2, (δ j : ℕ)) : ℕ) : ℝ) * 1) *
      Real.sin ((5 * Real.pi / 6 + (((∏ j : Fin 2, (δ j : ℕ)) : ℕ) : ℝ) * 0) / 2) ^ 2
  let h : (Fin 2 → ℕ+) → ℝ := fun δ ↦
    Real.exp 1 * (Real.exp (-((δ 0 : ℕ) : ℝ)) * Real.exp (-((δ 1 : ℕ) : ℝ)))
  have hg_le : ∀ δ : Fin 2 → ℕ+, g δ ≤ h δ := fun δ ↦ by
    dsimp only [g, h]
    have hprod_fin2 : (∏ j : Fin 2, ((δ j : ℕ) : ℝ) ^ (((2 : ℕ) : ℤ) - 2 - (j : ℤ))) =
        ((δ 1 : ℕ) : ℝ)⁻¹ := by rw [Fin.prod_univ_two]; simp
    have hmul_fin2 : (∏ j : Fin 2, (δ j : ℕ)) = (δ 0 : ℕ) * (δ 1 : ℕ) := Fin.prod_univ_two _
    have hexp_le : Real.exp (-(((δ 0 : ℕ) * (δ 1 : ℕ) : ℕ) : ℝ)) ≤
        Real.exp 1 * (Real.exp (-((δ 0 : ℕ) : ℝ)) * Real.exp (-((δ 1 : ℕ) : ℝ))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h0 : (1 : ℝ) ≤ ((δ 0 : ℕ) : ℝ) := by exact_mod_cast (δ 0).pos
      have h1 : (1 : ℝ) ≤ ((δ 1 : ℕ) : ℝ) := by exact_mod_cast (δ 1).pos
      rw [Nat.cast_mul]; nlinarith
    rw [hprod_fin2, hmul_fin2, mul_zero, add_zero, mul_one]
    calc ((δ 1 : ℕ) : ℝ)⁻¹ * Real.exp (-(((δ 0 : ℕ) * (δ 1 : ℕ) : ℕ) : ℝ)) *
          Real.sin (5 * Real.pi / 6 / 2) ^ 2
        ≤ 1 * Real.exp (-(((δ 0 : ℕ) * (δ 1 : ℕ) : ℕ) : ℝ)) * 1 := by
          gcongr
          · exact inv_le_one_of_one_le₀ (by exact_mod_cast (δ 1).pos)
          · exact Real.sin_sq_le_one _
      _ ≤ _ := by simpa using hexp_le
  have hs1 : Summable fun a : ℕ+ ↦ Real.exp (-((a : ℕ) : ℝ)) :=
    Equiv.pnatEquivNat.symm.summable_iff.mp <| (summable_exp_neg_pnat 1 zero_lt_one).congr
      fun m ↦ by simp
  have hprod_sum : Summable fun p : ℕ+ × ℕ+ ↦
      Real.exp (-((p.1 : ℕ) : ℝ)) * Real.exp (-((p.2 : ℕ) : ℝ)) :=
    hs1.mul_of_nonneg hs1 (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  have hh_sum : Summable h :=
    ((finTwoArrowEquiv ℕ+).summable_iff.mpr (hprod_sum.mul_left (Real.exp 1))).congr fun _ ↦ rfl
  have hs1_val : ∑' a : ℕ+, Real.exp (-((a : ℕ) : ℝ)) = (Real.exp 1 - 1)⁻¹ := by
    rw [← Equiv.pnatEquivNat.symm.tsum_eq]
    have hg := (hasSum_geometric_of_lt_one (Real.exp_pos (-1)).le
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left (Real.exp (-1))
    have hg_eq : Real.exp (-1) * (1 - Real.exp (-1))⁻¹ = (Real.exp 1 - 1)⁻¹ := by
      rw [Real.exp_neg]; field_simp [he_sub.ne', (Real.exp_pos 1).ne']
    rw [← hg_eq, ← hg.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp only [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe, Nat.succ_eq_add_one]
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have htsum_h : ∑' δ : Fin 2 → ℕ+, h δ = Real.exp 1 / (Real.exp 1 - 1) ^ 2 := by
    rw [← (finTwoArrowEquiv ℕ+).symm.tsum_eq]
    have heq : (∑' p : ℕ+ × ℕ+, h ((finTwoArrowEquiv ℕ+).symm p)) =
        Real.exp 1 * ((∑' a : ℕ+, Real.exp (-((a : ℕ) : ℝ))) *
          (∑' b : ℕ+, Real.exp (-((b : ℕ) : ℝ)))) := by
      have hp : (fun p : ℕ+ × ℕ+ ↦ h ((finTwoArrowEquiv ℕ+).symm p)) =
          fun p : ℕ+ × ℕ+ ↦
            Real.exp 1 * (Real.exp (-((p.1 : ℕ) : ℝ)) * Real.exp (-((p.2 : ℕ) : ℝ))) := rfl
      rw [hp, tsum_mul_left, ← hs1.tsum_mul_tsum hs1 hprod_sum]
    rw [heq, hs1_val, div_eq_mul_inv, ← inv_pow, sq]
  have hQ_le : (saddleQ 2 n k 1 1 0 (5 * Real.pi / 6)).re ≤
      2 * Real.exp 1 / (Real.exp 1 - 1) ^ 2 := by
    rw [re_saddleQ_eq 2 n k zero_lt_one 1 0 (5 * Real.pi / 6)]
    have hts : ∑' δ : Fin 2 → ℕ+, g δ ≤ Real.exp 1 / (Real.exp 1 - 1) ^ 2 :=
      ((summable_re_saddleQ_term 2 zero_lt_one 0 (5 * Real.pi / 6)).tsum_le_tsum
        hg_le hh_sum).trans_eq htsum_h
    have hts' :
        (∑' δ : Fin 2 → ℕ+,
          (∏ j : Fin 2, ((δ j : ℕ) : ℝ) ^ (((2 : ℕ) : ℤ) - 2 - (j : ℤ))) *
            Real.exp (-(((∏ j : Fin 2, (δ j : ℕ)) : ℕ) : ℝ) * 1) *
            Real.sin ((5 * Real.pi / 6 + (((∏ j : Fin 2, (δ j : ℕ)) : ℕ) : ℝ) * 0) / 2) ^ 2) ≤
          Real.exp 1 / (Real.exp 1 - 1) ^ 2 := hts
    calc 2 * 1 * ∑' δ : Fin 2 → ℕ+,
          (∏ j : Fin 2, ((δ j : ℕ) : ℝ) ^ (((2 : ℕ) : ℤ) - 2 - (j : ℤ))) *
            Real.exp (-(((∏ j : Fin 2, (δ j : ℕ)) : ℕ) : ℝ) * 1) *
            Real.sin ((5 * Real.pi / 6 + (((∏ j : Fin 2, (δ j : ℕ)) : ℕ) : ℝ) * 0) / 2) ^ 2
        ≤ 2 * 1 * (Real.exp 1 / (Real.exp 1 - 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hts' (by norm_num)
      _ = 2 * Real.exp 1 / (Real.exp 1 - 1) ^ 2 := by ring
  have hcontr := hW_ge.trans (hle.trans hQ_le)
  have hmul := mul_le_mul_of_nonneg_right hcontr (sq_nonneg (Real.exp 1 - 1))
  rw [show 3.7 / (Real.exp 1 - 1) * (Real.exp 1 - 1) ^ 2 = 3.7 * (Real.exp 1 - 1) by
      field_simp [he_sub.ne'], div_mul_cancel₀ _ (sq_pos_of_pos he_sub).ne'] at hmul
  linarith

end Papers.arxiv_2506_06894
