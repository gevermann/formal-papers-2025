module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Şahsene Altınkaya, Sibel Yalçın,
   "On the inclusion properties for harmonic error functions", arXiv:2510.20710,
   https://arxiv.org/abs/2510.20710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2510_20710.ExtremalFunctions

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Extreme Points of $\mathcal{E}S_{\overline{\mathcal{H}}}$ (Theorem 4(b))

This module formalizes Theorem 4(b) from Section 2 of Altınkaya and Yalçın, *On the inclusion
properties for harmonic error functions* (`arXiv:2510.20710`), identifying the extreme points of
$\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ on the open unit disk $\mathbb{U}$,
together with binary convex-combination closure `isInClassESHBar_of_convex_comb`.

## Main declarations

* `Papers.arxiv_2510_20710.classESHBarOnBall`: the class
  $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ viewed as a subset of
  `Metric.ball (0 : ℂ) 1 → ℂ`.
* `Papers.arxiv_2510_20710.isInClassESHBar_of_convex_comb`: closure of
  $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ under binary convex combinations.
* `Papers.arxiv_2510_20710.extremePoints_classESHBarOnBall`: Theorem 4(b), showing that the
  extreme points of `classESHBarOnBall k lam γ` are precisely $\{h_n\}_{n \ge 1} \cup
  \{g_n\}_{n \ge 1}$ for `0 ≤ γ < 1`.

## Source correspondence

Corresponds to the extreme-point statement of Theorem 4 (lines 406–408) of
`SA_SY_2023_Harmonik.tex` (`arXiv:2510.20710`).

## Formalization Notes

In the source preprint, the formulas for $h_n$ and $g_n$ in Theorem 4 use constant signs `−` and
`+` instead of the alternating signs $(-1)^n$ and $(-1)^{n-1}$ required by `(\ref{x})`. This
module formalizes the exact extreme-point characterization using the repaired alternating-sign
extremal functions `extremalH` and `extremalG`. See `README.md#formalization-notes` and
`Papers/arxiv_2510_20710/ErrataCounterexamples.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20710

open Filter Metric Set Topology
open scoped ComplexConjugate

section ExtremePoints

/-- The class $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ viewed as a set of
functions on the open unit disk $\mathbb{U} = \mathrm{Metric.ball}\ (0 : \mathbb{C})\ 1$. -/
def classESHBarOnBall (k lam : ℕ) (γ : ℝ) : Set (Metric.ball (0 : ℂ) 1 → ℂ) :=
  {F | ∃ f : ℂ → ℂ, IsInClassESHBar k lam γ f ∧ ∀ z : Metric.ball (0 : ℂ) 1, F z = f z}

/-- Unfolding definition of `classESHBarOnBall`. -/
theorem classESHBarOnBall_def (k lam : ℕ) (γ : ℝ) :
    classESHBarOnBall k lam γ =
      {F | ∃ f : ℂ → ℂ, IsInClassESHBar k lam γ f ∧ ∀ z : Metric.ball (0 : ℂ) 1, F z = f z} := by
  rfl

/-- Membership characterization of `classESHBarOnBall`. -/
@[simp, grind =]
theorem mem_classESHBarOnBall {k lam : ℕ} {γ : ℝ} {F : Metric.ball (0 : ℂ) 1 → ℂ} :
    F ∈ classESHBarOnBall k lam γ ↔
      ∃ f : ℂ → ℂ, IsInClassESHBar k lam γ f ∧ ∀ z : Metric.ball (0 : ℂ) 1, F z = f z :=
  Iff.rfl

private lemma eqOn_ball_of_harmonicCoeff_eq {f₁ f₂ : ℂ → ℂ}
    (hf₁ : IsInClassH f₁) (hf₂ : IsInClassH f₂)
    (hA : ∀ n : ℕ, harmonicCoeffA f₁ n = harmonicCoeffA f₂ n)
    (hB : ∀ n : ℕ, harmonicCoeffB f₁ n = harmonicCoeffB f₂ n) :
    Set.EqOn f₁ f₂ (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have hh : analyticPart f₁ z = analyticPart f₂ z :=
    ((hf₁.hasSum_harmonicCoeffA hz).congr_fun fun n ↦ by rw [hA n]).unique
      (hf₂.hasSum_harmonicCoeffA hz)
  have hg : coanalyticPart f₁ z = coanalyticPart f₂ z :=
    ((hf₁.hasSum_harmonicCoeffB hz).congr_fun fun n ↦ by rw [hB n]).unique
      (hf₂.hasSum_harmonicCoeffB hz)
  rw [hf₁.eqOn_analyticPart_add_conj hz, hf₂.eqOn_analyticPart_add_conj hz]
  dsimp only
  rw [hh, hg]

private lemma coeffWeightA_mul_norm_le_one {k lam : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f : ℂ → ℂ} (hf : IsInClassESHBar k lam γ f) (m : ℕ) :
    coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA f (m + 2)‖ ≤ 1 := by
  obtain ⟨hsa, _, hle⟩ := (coeffSumLeTwo_iff_tail hγ0 hγ1 hf.1.1).mp
    ((isInClassESHBar_iff_coeffSumLeTwo hγ0 hγ1 hf.1).mp hf)
  have h1 := hsa.le_tsum m fun j _ ↦
    mul_nonneg (coeffWeightA_nonneg k lam hγ1 (j + 2)) (norm_nonneg _)
  have hBnn : 0 ≤ ∑' j, coeffWeightB k lam γ (j + 1) * ‖harmonicCoeffB f (j + 1)‖ :=
    tsum_nonneg fun j ↦ mul_nonneg (coeffWeightB_nonneg k lam hγ0 hγ1 (j + 1)) (norm_nonneg _)
  linarith

private lemma coeffWeightB_mul_norm_le_one {k lam : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f : ℂ → ℂ} (hf : IsInClassESHBar k lam γ f) (m : ℕ) :
    coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB f (m + 1)‖ ≤ 1 := by
  obtain ⟨_, hsb, hle⟩ := (coeffSumLeTwo_iff_tail hγ0 hγ1 hf.1.1).mp
    ((isInClassESHBar_iff_coeffSumLeTwo hγ0 hγ1 hf.1).mp hf)
  have h1 := hsb.le_tsum m fun j _ ↦
    mul_nonneg (coeffWeightB_nonneg k lam hγ0 hγ1 (j + 1)) (norm_nonneg _)
  have hAnn : 0 ≤ ∑' j, coeffWeightA k lam γ (j + 2) * ‖harmonicCoeffA f (j + 2)‖ :=
    tsum_nonneg fun j ↦ mul_nonneg (coeffWeightA_nonneg k lam hγ1 (j + 2)) (norm_nonneg _)
  linarith

private lemma harmonicCoeff_of_affine_comb {f f₁ f₂ : ℂ → ℂ} {a b : ℝ} (hab : a + b = 1)
    (hf₁ : IsInClassH f₁) (hf₂ : IsInClassH f₂)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (a : ℂ) * f₁ z + (b : ℂ) * f₂ z) :
    IsInClassH f ∧
      (∀ n : ℕ, harmonicCoeffA f n =
        (a : ℂ) * harmonicCoeffA f₁ n + (b : ℂ) * harmonicCoeffA f₂ n) ∧
      (∀ n : ℕ, harmonicCoeffB f n =
        (a : ℂ) * harmonicCoeffB f₁ n + (b : ℂ) * harmonicCoeffB f₂ n) := by
  let h : ℂ → ℂ := fun z ↦ (a : ℂ) * analyticPart f₁ z + (b : ℂ) * analyticPart f₂ z
  let g : ℂ → ℂ := fun z ↦ (a : ℂ) * coanalyticPart f₁ z + (b : ℂ) * coanalyticPart f₂ z
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    (hf₁.isNormalizedAnalytic_analyticPart.differentiableOn.const_mul (a : ℂ)).add
      (hf₂.isNormalizedAnalytic_analyticPart.differentiableOn.const_mul (b : ℂ))
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (hf₁.differentiableOn_coanalyticPart.const_mul (a : ℂ)).add
      (hf₂.differentiableOn_coanalyticPart.const_mul (b : ℂ))
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hh_norm : Complex.IsNormalizedAnalytic h := by
    rw [Complex.isNormalizedAnalytic_iff]
    refine ⟨hh_diff, ?_, ?_⟩
    · simp [h, hf₁.isNormalizedAnalytic_analyticPart.map_zero,
        hf₂.isNormalizedAnalytic_analyticPart.map_zero]
    · have hd1 : HasDerivAt (analyticPart f₁) 1 0 := by
        simpa [hf₁.isNormalizedAnalytic_analyticPart.deriv_zero] using
          (hf₁.isNormalizedAnalytic_analyticPart.differentiableOn.differentiableAt
            (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
      have hd2 : HasDerivAt (analyticPart f₂) 1 0 := by
        simpa [hf₂.isNormalizedAnalytic_analyticPart.deriv_zero] using
          (hf₂.isNormalizedAnalytic_analyticPart.differentiableOn.differentiableAt
            (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
      have hd : HasDerivAt h ((a : ℂ) * 1 + (b : ℂ) * 1) 0 :=
        (hd1.const_mul (a : ℂ)).add (hd2.const_mul (b : ℂ))
      rw [hd.deriv]
      have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      simpa using habC
  have hg0 : g 0 = 0 := by simp [g, hf₁.coanalyticPart_zero, hf₂.coanalyticPart_zero]
  have heqOn : Set.EqOn f (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1) := by
    intro z hz
    rw [heq z hz, hf₁.eqOn_analyticPart_add_conj hz, hf₂.eqOn_analyticPart_add_conj hz]
    simp only [h, g, map_add, map_mul, Complex.conj_ofReal]
    ring
  refine ⟨⟨h, g, hh_norm, hg_diff, hg0, heqOn⟩, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [harmonicCoeffA_eq_of_eqOn hh_norm hg_diff hg0 heqOn n]
    refine Complex.taylorCoeffZero_eq_of_hasSum_on_ball (f := h)
      (a := fun j ↦ (a : ℂ) * harmonicCoeffA f₁ j + (b : ℂ) * harmonicCoeffA f₂ j)
      (fun z hz ↦ ?_) n
    exact (((hf₁.hasSum_harmonicCoeffA hz).mul_left (a : ℂ)).add
      ((hf₂.hasSum_harmonicCoeffA hz).mul_left (b : ℂ))).congr_fun fun j ↦ by ring
  · rw [harmonicCoeffB_eq_of_eqOn hh_norm hg_diff hg0 heqOn n]
    refine Complex.taylorCoeffZero_eq_of_hasSum_on_ball (f := g)
      (a := fun j ↦ (a : ℂ) * harmonicCoeffB f₁ j + (b : ℂ) * harmonicCoeffB f₂ j)
      (fun z hz ↦ ?_) n
    exact (((hf₁.hasSum_harmonicCoeffB hz).mul_left (a : ℂ)).add
      ((hf₂.hasSum_harmonicCoeffB hz).mul_left (b : ℂ))).congr_fun fun j ↦ by ring

private lemma norm_harmonicCoeff_of_convex_comb {f f₁ f₂ : ℂ → ℂ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hf₁ : HasAlternatingForm f₁) (hf₂ : HasAlternatingForm f₂)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (a : ℂ) * f₁ z + (b : ℂ) * f₂ z) :
    HasAlternatingForm f ∧
      (∀ m : ℕ, ‖harmonicCoeffA f (m + 2)‖ =
        a * ‖harmonicCoeffA f₁ (m + 2)‖ + b * ‖harmonicCoeffA f₂ (m + 2)‖) ∧
      (∀ m : ℕ, ‖harmonicCoeffB f (m + 1)‖ =
        a * ‖harmonicCoeffB f₁ (m + 1)‖ + b * ‖harmonicCoeffB f₂ (m + 1)‖) := by
  obtain ⟨hfH, hA, hB⟩ := harmonicCoeff_of_affine_comb hab hf₁.1 hf₂.1 heq
  have hA_eq : ∀ m : ℕ, harmonicCoeffA f (m + 2) =
      (((-1 : ℝ) ^ (m + 2) *
        (a * ‖harmonicCoeffA f₁ (m + 2)‖ + b * ‖harmonicCoeffA f₂ (m + 2)‖) : ℝ) : ℂ) := by
    intro m
    conv_lhs => rw [hA (m + 2), hf₁.2.1 m, hf₂.2.1 m]
    push_cast; ring
  have hB_eq : ∀ m : ℕ, harmonicCoeffB f (m + 1) =
      (((-1 : ℝ) ^ m *
        (a * ‖harmonicCoeffB f₁ (m + 1)‖ + b * ‖harmonicCoeffB f₂ (m + 1)‖) : ℝ) : ℂ) := by
    intro m
    conv_lhs => rw [hB (m + 1), hf₁.2.2 m, hf₂.2.2 m]
    push_cast; ring
  have hAnorm : ∀ m : ℕ, ‖harmonicCoeffA f (m + 2)‖ =
      a * ‖harmonicCoeffA f₁ (m + 2)‖ + b * ‖harmonicCoeffA f₂ (m + 2)‖ := fun m ↦ by
    rw [hA_eq m, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (add_nonneg (mul_nonneg ha (norm_nonneg _))
        (mul_nonneg hb (norm_nonneg _)))]
  have hBnorm : ∀ m : ℕ, ‖harmonicCoeffB f (m + 1)‖ =
      a * ‖harmonicCoeffB f₁ (m + 1)‖ + b * ‖harmonicCoeffB f₂ (m + 1)‖ := fun m ↦ by
    rw [hB_eq m, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (add_nonneg (mul_nonneg ha (norm_nonneg _))
        (mul_nonneg hb (norm_nonneg _)))]
  exact ⟨⟨hfH, fun m ↦ by rw [hAnorm m, hA_eq m], fun m ↦ by rw [hBnorm m, hB_eq m]⟩,
    hAnorm, hBnorm⟩

/-- Closure of $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ on $\mathbb{U}$
under binary convex combinations. -/
theorem isInClassESHBar_of_convex_comb {k lam : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f f₁ f₂ : ℂ → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hf₁ : IsInClassESHBar k lam γ f₁) (hf₂ : IsInClassESHBar k lam γ f₂)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (a : ℂ) * f₁ z + (b : ℂ) * f₂ z) :
    IsInClassESHBar k lam γ f := by
  obtain ⟨halt, hAnorm, hBnorm⟩ := norm_harmonicCoeff_of_convex_comb ha hb hab hf₁.1 hf₂.1 heq
  rw [isInClassESHBar_iff_coeffSumLeTwo hγ0 hγ1 halt, coeffSumLeTwo_iff_tail hγ0 hγ1 halt.1]
  obtain ⟨hsa₁, hsb₁, hle₁⟩ := (coeffSumLeTwo_iff_tail hγ0 hγ1 hf₁.1.1).mp
    ((isInClassESHBar_iff_coeffSumLeTwo hγ0 hγ1 hf₁.1).mp hf₁)
  obtain ⟨hsa₂, hsb₂, hle₂⟩ := (coeffSumLeTwo_iff_tail hγ0 hγ1 hf₂.1.1).mp
    ((isInClassESHBar_iff_coeffSumLeTwo hγ0 hγ1 hf₂.1).mp hf₂)
  have hA_eq : (fun m : ℕ ↦ coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA f (m + 2)‖) =
      fun m : ℕ ↦ a * (coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA f₁ (m + 2)‖) +
        b * (coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA f₂ (m + 2)‖) := by
    ext m; rw [hAnorm m]; ring
  have hB_eq : (fun m : ℕ ↦ coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB f (m + 1)‖) =
      fun m : ℕ ↦ a * (coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB f₁ (m + 1)‖) +
        b * (coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB f₂ (m + 1)‖) := by
    ext m; rw [hBnorm m]; ring
  rw [hA_eq, hB_eq]
  refine ⟨(hsa₁.mul_left a).add (hsa₂.mul_left b), (hsb₁.mul_left a).add (hsb₂.mul_left b), ?_⟩
  rw [(hsa₁.mul_left a).tsum_add (hsa₂.mul_left b), (hsb₁.mul_left a).tsum_add (hsb₂.mul_left b),
    tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left]
  nlinarith

private lemma eq_of_harmonicCoeff_tail_eq {f₁ f₂ : ℂ → ℂ} (hf₁ : IsInClassH f₁)
    (hf₂ : IsInClassH f₂)
    (hA : ∀ j : ℕ, harmonicCoeffA f₁ (j + 2) = harmonicCoeffA f₂ (j + 2))
    (hB : ∀ j : ℕ, harmonicCoeffB f₁ (j + 1) = harmonicCoeffB f₂ (j + 1)) :
    Set.EqOn f₁ f₂ (Metric.ball (0 : ℂ) 1) := by
  refine eqOn_ball_of_harmonicCoeff_eq hf₁ hf₂ (fun n ↦ ?_) (fun n ↦ ?_)
  · match n with
    | 0 => rw [hf₁.harmonicCoeffA_zero, hf₂.harmonicCoeffA_zero]
    | 1 => rw [hf₁.harmonicCoeffA_one, hf₂.harmonicCoeffA_one]
    | j + 2 => exact hA j
  · match n with
    | 0 => rw [hf₁.harmonicCoeffB_zero, hf₂.harmonicCoeffB_zero]
    | j + 1 => exact hB j

/-- Repaired Theorem 4(b): for `0 ≤ γ < 1`, the extreme points of
$\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ on $\mathbb{U}$ are precisely the
alternating-sign extremal functions $\{h_n\}_{n \ge 1} \cup \{g_n\}_{n \ge 1}$. -/
theorem extremePoints_classESHBarOnBall {k lam : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Set.extremePoints ℝ (classESHBarOnBall k lam γ) =
      (Set.range fun m : ℕ ↦ fun z : Metric.ball (0 : ℂ) 1 ↦ extremalH k lam γ (m + 1) z) ∪
      (Set.range fun m : ℕ ↦ fun z : Metric.ball (0 : ℂ) 1 ↦ extremalG k lam γ (m + 1) z) := by
  ext F
  constructor
  · intro hF_ext
    obtain ⟨f, hfbar, hFf⟩ := hF_ext.1
    have halt : HasAlternatingForm f := hfbar.1
    have hfH : IsInClassH f := halt.1
    obtain ⟨hsa, hsb, hle⟩ := (coeffSumLeTwo_iff_tail hγ0 hγ1 hfH).mp
      ((isInClassESHBar_iff_coeffSumLeTwo hγ0 hγ1 halt).mp hfbar)
    let xa : ℕ → ℝ := fun m ↦ coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA f (m + 2)‖
    let yb : ℕ → ℝ := fun m ↦ coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB f (m + 1)‖
    let SA : ℝ := ∑' m, xa m
    let SB : ℝ := ∑' m, yb m
    let x1 : ℝ := 1 - SA - SB
    have hxa_nn : ∀ m, 0 ≤ xa m := fun m ↦
      mul_nonneg (coeffWeightA_nonneg k lam hγ1 (m + 2)) (norm_nonneg _)
    have hyb_nn : ∀ m, 0 ≤ yb m := fun m ↦
      mul_nonneg (coeffWeightB_nonneg k lam hγ0 hγ1 (m + 1)) (norm_nonneg _)
    have hSA_nn : 0 ≤ SA := tsum_nonneg hxa_nn
    have hSB_nn : 0 ≤ SB := tsum_nonneg hyb_nn
    have hx1_nn : 0 ≤ x1 := by dsimp only [x1, SA, SB]; linarith
    have hpeel : ∀ (E : ℂ → ℂ) (t : ℝ), 0 < t → t < 1 → IsInClassESHBar k lam γ E →
        (∀ m : ℕ, harmonicCoeffA E (m + 2) = 0 ∨
          harmonicCoeffA f (m + 2) = (t : ℂ) * harmonicCoeffA E (m + 2)) →
        (∀ m : ℕ, harmonicCoeffB E (m + 1) = 0 ∨
          harmonicCoeffB f (m + 1) = (t : ℂ) * harmonicCoeffB E (m + 1)) →
        (∑' m, coeffWeightA k lam γ (m + 2) *
            ‖harmonicCoeffA f (m + 2) - (t : ℂ) * harmonicCoeffA E (m + 2)‖) +
          (∑' m, coeffWeightB k lam γ (m + 1) *
            ‖harmonicCoeffB f (m + 1) - (t : ℂ) * harmonicCoeffB E (m + 1)‖) ≤ 1 - t →
        F = (fun z : Metric.ball (0 : ℂ) 1 ↦ E z) := by
      intro E t ht0 ht1 hEbar hAE hBE hsum_rem
      have h1t : 0 < 1 - t := by linarith
      let f₂ : ℂ → ℂ := fun z ↦ (((1 - t)⁻¹ : ℝ) : ℂ) * (f z - (t : ℂ) * E z)
      have heq_f₂ : ∀ z ∈ Metric.ball (0 : ℂ) 1,
          f₂ z = (((1 - t)⁻¹ : ℝ) : ℂ) * f z + ((-(t * (1 - t)⁻¹) : ℝ) : ℂ) * E z := by
        intro z _; dsimp only [f₂]; push_cast; ring
      have hab_f₂ : (1 - t)⁻¹ + -(t * (1 - t)⁻¹) = 1 := by field_simp [h1t.ne']; ring
      obtain ⟨hf₂H, hA₂, hB₂⟩ := harmonicCoeff_of_affine_comb hab_f₂ hfH hEbar.1.1 heq_f₂
      have hA₂_eq : ∀ m, harmonicCoeffA f₂ (m + 2) =
          (((1 - t)⁻¹ : ℝ) : ℂ) *
            (harmonicCoeffA f (m + 2) - (t : ℂ) * harmonicCoeffA E (m + 2)) :=
        fun m ↦ by rw [hA₂ (m + 2)]; push_cast; ring
      have hB₂_eq : ∀ m, harmonicCoeffB f₂ (m + 1) =
          (((1 - t)⁻¹ : ℝ) : ℂ) *
            (harmonicCoeffB f (m + 1) - (t : ℂ) * harmonicCoeffB E (m + 1)) :=
        fun m ↦ by rw [hB₂ (m + 1)]; push_cast; ring
      have halt₂ : HasAlternatingForm f₂ := by
        refine ⟨hf₂H, fun m ↦ ?_, fun m ↦ ?_⟩
        · rw [hA₂_eq m]
          rcases hAE m with hE0 | hEeq
          · rw [hE0, mul_zero, sub_zero, halt.2.1 m, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1t), Complex.norm_real,
              Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (norm_nonneg _)]
            push_cast; ring
          · rw [hEeq, sub_self, mul_zero, norm_zero, mul_zero, Complex.ofReal_zero]
        · rw [hB₂_eq m]
          rcases hBE m with hE0 | hEeq
          · rw [hE0, mul_zero, sub_zero, halt.2.2 m, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1t), Complex.norm_real,
              Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (norm_nonneg _)]
            push_cast; ring
          · rw [hEeq, sub_self, mul_zero, norm_zero, mul_zero, Complex.ofReal_zero]
      have hf₂bar : IsInClassESHBar k lam γ f₂ := by
        rw [isInClassESHBar_iff_coeffSumLeTwo hγ0 hγ1 halt₂, coeffSumLeTwo_iff_tail hγ0 hγ1 hf₂H]
        have hsa_rem : Summable (fun m ↦ coeffWeightA k lam γ (m + 2) *
            ‖harmonicCoeffA f (m + 2) - (t : ℂ) * harmonicCoeffA E (m + 2)‖) :=
          hsa.of_nonneg_of_le (fun m ↦ mul_nonneg (coeffWeightA_nonneg k lam hγ1 (m + 2))
            (norm_nonneg _)) fun m ↦ by
              rcases hAE m with hE0 | hEeq
              · rw [hE0, mul_zero, sub_zero]
              · rw [hEeq, sub_self, norm_zero, mul_zero]
                exact mul_nonneg (coeffWeightA_nonneg k lam hγ1 (m + 2)) (norm_nonneg _)
        have hsb_rem : Summable (fun m ↦ coeffWeightB k lam γ (m + 1) *
            ‖harmonicCoeffB f (m + 1) - (t : ℂ) * harmonicCoeffB E (m + 1)‖) :=
          hsb.of_nonneg_of_le (fun m ↦ mul_nonneg (coeffWeightB_nonneg k lam hγ0 hγ1 (m + 1))
            (norm_nonneg _)) fun m ↦ by
              rcases hBE m with hE0 | hEeq
              · rw [hE0, mul_zero, sub_zero]
              · rw [hEeq, sub_self, norm_zero, mul_zero]
                exact mul_nonneg (coeffWeightB_nonneg k lam hγ0 hγ1 (m + 1)) (norm_nonneg _)
        have hA₂_t : (fun m ↦ coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA f₂ (m + 2)‖) =
            fun m ↦ (1 - t)⁻¹ * (coeffWeightA k lam γ (m + 2) *
              ‖harmonicCoeffA f (m + 2) - (t : ℂ) * harmonicCoeffA E (m + 2)‖) := by
          ext m; rw [hA₂_eq m, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr h1t)]; ring
        have hB₂_t : (fun m ↦ coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB f₂ (m + 1)‖) =
            fun m ↦ (1 - t)⁻¹ * (coeffWeightB k lam γ (m + 1) *
              ‖harmonicCoeffB f (m + 1) - (t : ℂ) * harmonicCoeffB E (m + 1)‖) := by
          ext m; rw [hB₂_eq m, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr h1t)]; ring
        rw [hA₂_t, hB₂_t]
        refine ⟨hsa_rem.mul_left _, hsb_rem.mul_left _, ?_⟩
        rw [tsum_mul_left, tsum_mul_left, ← mul_add]
        have h1 : (1 - t)⁻¹ * (1 - t) = 1 := inv_mul_cancel₀ h1t.ne'
        nlinarith [inv_pos.mpr h1t]
      have hseg : F ∈ openSegment ℝ (fun z : Metric.ball (0 : ℂ) 1 ↦ E z)
          (fun z : Metric.ball (0 : ℂ) 1 ↦ f₂ z) := by
        refine ⟨t, 1 - t, ht0, h1t, by ring, ?_⟩
        ext z
        simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, f₂, hFf z]
        have h1tC : (1 - t : ℂ) ≠ 0 := by exact_mod_cast h1t.ne'
        push_cast; field_simp [h1tC]; ring
      exact (hF_ext.2 ⟨E, hEbar, fun _ ↦ rfl⟩ ⟨f₂, hf₂bar, fun _ ↦ rfl⟩ hseg).symm
    by_cases hx1_eq : x1 = 1
    · left; refine ⟨0, ?_⟩; ext z
      have hSA0 : SA = 0 := by dsimp only [x1] at hx1_eq; linarith
      have hSB0 : SB = 0 := by dsimp only [x1] at hx1_eq; linarith
      rw [hFf z]
      refine eq_of_harmonicCoeff_tail_eq (isInClassH_extremalH k lam γ 1) hfH (fun j ↦ ?_)
        (fun j ↦ ?_) z.2
      · have hxj : xa j = 0 := le_antisymm ((hsa.le_tsum j fun _ _ ↦ hxa_nn _).trans hSA0.le)
          (hxa_nn j)
        have ha0 := norm_eq_zero.mp ((mul_eq_zero.mp hxj).resolve_left
          (coeffWeightA_pos k lam hγ1 (by omega)).ne')
        rw [harmonicCoeffA_extremalH_one_tail, ha0]
      · have hyj : yb j = 0 := le_antisymm ((hsb.le_tsum j fun _ _ ↦ hyb_nn _).trans hSB0.le)
          (hyb_nn j)
        have hb0 := norm_eq_zero.mp ((mul_eq_zero.mp hyj).resolve_left
          (coeffWeightB_pos k lam hγ0 hγ1 (Nat.succ_pos j)).ne')
        rw [harmonicCoeffB_extremalH, hb0]
    · by_cases hx1_pos : 0 < x1
      · left
        refine ⟨0, (hpeel (extremalH k lam γ 1) x1 hx1_pos
          (lt_of_le_of_ne (by dsimp only [x1]; linarith) hx1_eq)
          (isInClassESHBar_extremalH hγ0 hγ1 (le_refl 1))
          (fun j ↦ Or.inl (harmonicCoeffA_extremalH_one_tail k lam γ j))
          (fun _ ↦ Or.inl (harmonicCoeffB_extremalH _ _ _ _ _)) ?_).symm⟩
        simp only [harmonicCoeffA_extremalH_one_tail, harmonicCoeffB_extremalH, mul_zero, sub_zero]
        dsimp only [x1, SA, SB, xa, yb]; linarith
      · have hx1_0 : x1 = 0 := le_antisymm (not_lt.mp hx1_pos) hx1_nn
        have hSASB : SA + SB = 1 := by dsimp only [x1] at hx1_0; linarith
        by_cases hSA_pos : 0 < SA
        · have hexA : ∃ m : ℕ, 0 < xa m := by
            by_contra hno; push Not at hno
            have h0 : ∀ m, xa m = 0 := fun m ↦ le_antisymm (hno m) (hxa_nn m)
            have hSA0 : SA = 0 := by simp [SA, h0]
            linarith
          obtain ⟨m, hm_pos⟩ := hexA
          have hwAm : 0 < coeffWeightA k lam γ (m + 2) := coeffWeightA_pos k lam hγ1 (by omega)
          left; refine ⟨m + 1, ?_⟩
          by_cases hm_eq : xa m = 1
          · ext z
            have hSA1 : SA = 1 := le_antisymm (by linarith)
              (hm_eq.symm.le.trans (hsa.le_tsum m fun _ _ ↦ hxa_nn _))
            have hSB0 : SB = 0 := by linarith
            rw [hFf z]
            refine eq_of_harmonicCoeff_tail_eq (isInClassH_extremalH k lam γ (m + 2)) hfH
              (fun j ↦ ?_) (fun j ↦ ?_) z.2
            · rw [harmonicCoeffA_extremalH_tail]
              by_cases hjm : j = m
              · subst hjm; simp only [↓reduceIte]; rw [halt.2.1 j]
                have hnorm : ‖harmonicCoeffA f (j + 2)‖ = (coeffWeightA k lam γ (j + 2))⁻¹ := by
                  dsimp only [xa] at hm_eq; field_simp [hwAm.ne'] at hm_eq ⊢; linarith
                rw [hnorm]; push_cast; ring
              · simp only [hjm, ↓reduceIte]
                have hpair : xa m + xa j ≤ SA := by
                  have h2 := hsa.sum_le_tsum ({m, j} : Finset ℕ) (fun i _ ↦ hxa_nn i)
                  rwa [Finset.sum_pair (Ne.symm hjm)] at h2
                have hxj0 : xa j = 0 := le_antisymm (by linarith) (hxa_nn j)
                exact (norm_eq_zero.mp ((mul_eq_zero.mp hxj0).resolve_left
                  (coeffWeightA_pos k lam hγ1 (by omega)).ne')).symm
            · have hyj0 : yb j = 0 :=
                le_antisymm ((hsb.le_tsum j fun _ _ ↦ hyb_nn _).trans hSB0.le) (hyb_nn j)
              rw [harmonicCoeffB_extremalH]
              exact (norm_eq_zero.mp ((mul_eq_zero.mp hyj0).resolve_left
                (coeffWeightB_pos k lam hγ0 hγ1 (Nat.succ_pos j)).ne')).symm
          · refine (hpeel (extremalH k lam γ (m + 2)) (xa m) hm_pos
              (lt_of_le_of_ne (coeffWeightA_mul_norm_le_one hγ0 hγ1 hfbar m) hm_eq)
              (isInClassESHBar_extremalH hγ0 hγ1 (by omega))
              (fun j ↦ by
                rw [harmonicCoeffA_extremalH_tail]
                by_cases hjm : j = m
                · subst hjm; right; simp only [↓reduceIte]; rw [halt.2.1 j]
                  dsimp only [xa]; push_cast; field_simp [hwAm.ne']
                · left; simp [hjm])
              (fun _ ↦ Or.inl (harmonicCoeffB_extremalH _ _ _ _ _)) ?_).symm
            have hEqA : (fun j ↦ coeffWeightA k lam γ (j + 2) *
                ‖harmonicCoeffA f (j + 2) -
                  (xa m : ℂ) * harmonicCoeffA (extremalH k lam γ (m + 2)) (j + 2)‖) =
                fun j ↦ if j = m then 0 else xa j := by
              ext j; rw [harmonicCoeffA_extremalH_tail]
              by_cases hjm : j = m
              · subst hjm; simp only [↓reduceIte]
                rw [show harmonicCoeffA f (j + 2) = (xa j : ℂ) *
                    ((((-1 : ℝ) ^ (j + 2) / coeffWeightA k lam γ (j + 2) : ℝ) : ℂ)) by
                  rw [halt.2.1 j]; dsimp only [xa]; push_cast; field_simp [hwAm.ne'],
                  sub_self, norm_zero, mul_zero]
              · simp [hjm, xa]
            rw [hEqA]; simp only [harmonicCoeffB_extremalH, mul_zero, sub_zero]
            have hsplit : SA = xa m + ∑' j, if j = m then 0 else xa j :=
              hsa.tsum_eq_add_tsum_ite m
            dsimp only [SA, SB, yb] at hsplit hSASB ⊢; linarith
        · have hSA0 : SA = 0 := le_antisymm (not_lt.mp hSA_pos) hSA_nn
          have hSB1 : SB = 1 := by linarith
          have hexB : ∃ m : ℕ, 0 < yb m := by
            by_contra hno; push Not at hno
            have h0 : ∀ m, yb m = 0 := fun m ↦ le_antisymm (hno m) (hyb_nn m)
            have hSB0 : SB = 0 := by simp [SB, h0]
            linarith
          obtain ⟨m, hm_pos⟩ := hexB
          have hwBm : 0 < coeffWeightB k lam γ (m + 1) :=
            coeffWeightB_pos k lam hγ0 hγ1 (Nat.succ_pos m)
          right; refine ⟨m, ?_⟩
          by_cases hm_eq : yb m = 1
          · ext z
            rw [hFf z]
            refine eq_of_harmonicCoeff_tail_eq (isInClassH_extremalG k lam γ (m + 1)) hfH
              (fun j ↦ ?_) (fun j ↦ ?_) z.2
            · have hxj0 : xa j = 0 :=
                le_antisymm ((hsa.le_tsum j fun _ _ ↦ hxa_nn _).trans hSA0.le) (hxa_nn j)
              rw [harmonicCoeffA_extremalG_tail]
              exact (norm_eq_zero.mp ((mul_eq_zero.mp hxj0).resolve_left
                (coeffWeightA_pos k lam hγ1 (by omega)).ne')).symm
            · rw [harmonicCoeffB_extremalG_tail]
              by_cases hjm : j = m
              · subst hjm; simp only [↓reduceIte]; rw [halt.2.2 j]
                have hnorm : ‖harmonicCoeffB f (j + 1)‖ = (coeffWeightB k lam γ (j + 1))⁻¹ := by
                  dsimp only [yb] at hm_eq; field_simp [hwBm.ne'] at hm_eq ⊢; linarith
                rw [hnorm]; push_cast; ring
              · simp only [hjm, ↓reduceIte]
                have hpair : yb m + yb j ≤ SB := by
                  have h2 := hsb.sum_le_tsum ({m, j} : Finset ℕ) (fun i _ ↦ hyb_nn i)
                  rwa [Finset.sum_pair (Ne.symm hjm)] at h2
                have hyj0 : yb j = 0 := le_antisymm (by linarith) (hyb_nn j)
                exact (norm_eq_zero.mp ((mul_eq_zero.mp hyj0).resolve_left
                  (coeffWeightB_pos k lam hγ0 hγ1 (Nat.succ_pos j)).ne')).symm
          · refine (hpeel (extremalG k lam γ (m + 1)) (yb m) hm_pos
              (lt_of_le_of_ne (coeffWeightB_mul_norm_le_one hγ0 hγ1 hfbar m) hm_eq)
              (isInClassESHBar_extremalG hγ0 hγ1 (Nat.succ_pos m))
              (fun j ↦ Or.inl (harmonicCoeffA_extremalG_tail k lam γ (m + 1) j))
              (fun j ↦ by
                rw [harmonicCoeffB_extremalG_tail]
                by_cases hjm : j = m
                · subst hjm; right; simp only [↓reduceIte]; rw [halt.2.2 j]
                  dsimp only [yb]; push_cast; field_simp [hwBm.ne']
                · left; simp [hjm]) ?_).symm
            have hEqB : (fun j ↦ coeffWeightB k lam γ (j + 1) *
                ‖harmonicCoeffB f (j + 1) -
                  (yb m : ℂ) * harmonicCoeffB (extremalG k lam γ (m + 1)) (j + 1)‖) =
                fun j ↦ if j = m then 0 else yb j := by
              ext j; rw [harmonicCoeffB_extremalG_tail]
              by_cases hjm : j = m
              · subst hjm; simp only [↓reduceIte]
                rw [show harmonicCoeffB f (j + 1) = (yb j : ℂ) *
                    ((((-1 : ℝ) ^ j / coeffWeightB k lam γ (j + 1) : ℝ) : ℂ)) by
                  rw [halt.2.2 j]; dsimp only [yb]; push_cast; field_simp [hwBm.ne'],
                  sub_self, norm_zero, mul_zero]
              · simp [hjm, yb]
            rw [hEqB]; simp only [harmonicCoeffA_extremalG_tail, mul_zero, sub_zero]
            have hsplit : SB = yb m + ∑' j, if j = m then 0 else yb j :=
              hsb.tsum_eq_add_tsum_ite m
            dsimp only [SA, SB, xa] at hsplit hSA0 hSB1 ⊢; linarith
  · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩)
    · rw [mem_extremePoints_iff_left]
      refine ⟨⟨extremalH k lam γ (m + 1), isInClassESHBar_extremalH hγ0 hγ1 (Nat.succ_pos m),
        fun _ ↦ rfl⟩, ?_⟩
      rintro F₁ ⟨f₁, hf₁bar, hF₁⟩ F₂ ⟨f₂, hf₂bar, hF₂⟩ ⟨a, b, ha, hb, hab, hseg⟩
      have heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
          extremalH k lam γ (m + 1) z = (a : ℂ) * f₁ z + (b : ℂ) * f₂ z := fun z hz ↦ by
        simpa [Pi.add_apply, Pi.smul_apply, Complex.real_smul, hF₁ ⟨z, hz⟩, hF₂ ⟨z, hz⟩]
          using (congrFun hseg ⟨z, hz⟩).symm
      obtain ⟨_, hAnorm, hBnorm⟩ :=
        norm_harmonicCoeff_of_convex_comb ha.le hb.le hab hf₁bar.1 hf₂bar.1 heq
      ext z; rw [hF₁ z]
      refine eq_of_harmonicCoeff_tail_eq hf₁bar.1.1 (isInClassH_extremalH k lam γ (m + 1))
        (fun j ↦ ?_) (fun j ↦ ?_) z.2
      · rcases m with _ | m
        · have h0 := hAnorm j
          rw [harmonicCoeffA_extremalH_one_tail, norm_zero] at h0
          rw [harmonicCoeffA_extremalH_one_tail]
          have hnorm0 : ‖harmonicCoeffA f₁ (j + 2)‖ = 0 := by
            nlinarith [norm_nonneg (harmonicCoeffA f₁ (j + 2)),
              norm_nonneg (harmonicCoeffA f₂ (j + 2))]
          exact norm_eq_zero.mp hnorm0
        · rw [harmonicCoeffA_extremalH_tail]
          by_cases hjm : j = m
          · subst hjm; simp only [↓reduceIte]
            have hwA : 0 < coeffWeightA k lam γ (j + 2) := coeffWeightA_pos k lam hγ1 (by omega)
            have h1_le := coeffWeightA_mul_norm_le_one hγ0 hγ1 hf₁bar j
            have h2_le := coeffWeightA_mul_norm_le_one hγ0 hγ1 hf₂bar j
            have heq_n := hAnorm j
            rw [harmonicCoeffA_extremalH_tail, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
              Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
              abs_of_pos hwA] at heq_n
            have hmul : a * (coeffWeightA k lam γ (j + 2) * ‖harmonicCoeffA f₁ (j + 2)‖) +
                b * (coeffWeightA k lam γ (j + 2) * ‖harmonicCoeffA f₂ (j + 2)‖) = 1 := by
              have h := congrArg (coeffWeightA k lam γ (j + 2) * ·) heq_n.symm
              have hr : coeffWeightA k lam γ (j + 2) * (1 / coeffWeightA k lam γ (j + 2)) = 1 := by
                field_simp [hwA.ne']
              linarith
            have h1_eq : coeffWeightA k lam γ (j + 2) * ‖harmonicCoeffA f₁ (j + 2)‖ = 1 := by
              nlinarith
            have hnorm1 : ‖harmonicCoeffA f₁ (j + 2)‖ = (coeffWeightA k lam γ (j + 2))⁻¹ := by
              field_simp [hwA.ne'] at h1_eq ⊢; linarith
            rw [hf₁bar.1.2.1 j, hnorm1]; push_cast; ring
          · have h0 := hAnorm j
            rw [harmonicCoeffA_extremalH_tail, ite_eq_right hjm, norm_zero] at h0
            simp only [hjm, ↓reduceIte]
            have hnorm0 : ‖harmonicCoeffA f₁ (j + 2)‖ = 0 := by
              nlinarith [norm_nonneg (harmonicCoeffA f₁ (j + 2)),
                norm_nonneg (harmonicCoeffA f₂ (j + 2))]
            exact norm_eq_zero.mp hnorm0
      · have h0 := hBnorm j
        rw [harmonicCoeffB_extremalH, norm_zero] at h0
        rw [harmonicCoeffB_extremalH]
        have hnorm0 : ‖harmonicCoeffB f₁ (j + 1)‖ = 0 := by
          nlinarith [norm_nonneg (harmonicCoeffB f₁ (j + 1)),
            norm_nonneg (harmonicCoeffB f₂ (j + 1))]
        exact norm_eq_zero.mp hnorm0
    · rw [mem_extremePoints_iff_left]
      refine ⟨⟨extremalG k lam γ (m + 1), isInClassESHBar_extremalG hγ0 hγ1 (Nat.succ_pos m),
        fun _ ↦ rfl⟩, ?_⟩
      rintro F₁ ⟨f₁, hf₁bar, hF₁⟩ F₂ ⟨f₂, hf₂bar, hF₂⟩ ⟨a, b, ha, hb, hab, hseg⟩
      have heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
          extremalG k lam γ (m + 1) z = (a : ℂ) * f₁ z + (b : ℂ) * f₂ z := fun z hz ↦ by
        simpa [Pi.add_apply, Pi.smul_apply, Complex.real_smul, hF₁ ⟨z, hz⟩, hF₂ ⟨z, hz⟩]
          using (congrFun hseg ⟨z, hz⟩).symm
      obtain ⟨_, hAnorm, hBnorm⟩ :=
        norm_harmonicCoeff_of_convex_comb ha.le hb.le hab hf₁bar.1 hf₂bar.1 heq
      ext z; rw [hF₁ z]
      refine eq_of_harmonicCoeff_tail_eq hf₁bar.1.1 (isInClassH_extremalG k lam γ (m + 1))
        (fun j ↦ ?_) (fun j ↦ ?_) z.2
      · have h0 := hAnorm j
        rw [harmonicCoeffA_extremalG_tail, norm_zero] at h0
        rw [harmonicCoeffA_extremalG_tail]
        have hnorm0 : ‖harmonicCoeffA f₁ (j + 2)‖ = 0 := by
          nlinarith [norm_nonneg (harmonicCoeffA f₁ (j + 2)),
            norm_nonneg (harmonicCoeffA f₂ (j + 2))]
        exact norm_eq_zero.mp hnorm0
      · rw [harmonicCoeffB_extremalG_tail]
        by_cases hjm : j = m
        · subst hjm; simp only [↓reduceIte]
          have hwB : 0 < coeffWeightB k lam γ (j + 1) :=
            coeffWeightB_pos k lam hγ0 hγ1 (Nat.succ_pos j)
          have h1_le := coeffWeightB_mul_norm_le_one hγ0 hγ1 hf₁bar j
          have h2_le := coeffWeightB_mul_norm_le_one hγ0 hγ1 hf₂bar j
          have heq_n := hBnorm j
          rw [harmonicCoeffB_extremalG_tail, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
            Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
            abs_of_pos hwB] at heq_n
          have hmul : a * (coeffWeightB k lam γ (j + 1) * ‖harmonicCoeffB f₁ (j + 1)‖) +
              b * (coeffWeightB k lam γ (j + 1) * ‖harmonicCoeffB f₂ (j + 1)‖) = 1 := by
            have h := congrArg (coeffWeightB k lam γ (j + 1) * ·) heq_n.symm
            have hr : coeffWeightB k lam γ (j + 1) * (1 / coeffWeightB k lam γ (j + 1)) = 1 := by
              field_simp [hwB.ne']
            linarith
          have h1_eq : coeffWeightB k lam γ (j + 1) * ‖harmonicCoeffB f₁ (j + 1)‖ = 1 := by
            nlinarith
          have hnorm1 : ‖harmonicCoeffB f₁ (j + 1)‖ = (coeffWeightB k lam γ (j + 1))⁻¹ := by
            field_simp [hwB.ne'] at h1_eq ⊢; linarith
          rw [hf₁bar.1.2.2 j, hnorm1]; push_cast; ring
        · have h0 := hBnorm j
          rw [harmonicCoeffB_extremalG_tail, ite_eq_right hjm, norm_zero] at h0
          simp only [hjm, ↓reduceIte]
          have hnorm0 : ‖harmonicCoeffB f₁ (j + 1)‖ = 0 := by
            nlinarith [norm_nonneg (harmonicCoeffB f₁ (j + 1)),
              norm_nonneg (harmonicCoeffB f₂ (j + 1))]
          exact norm_eq_zero.mp hnorm0

end ExtremePoints

end Papers.arxiv_2510_20710
