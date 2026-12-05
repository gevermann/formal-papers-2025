module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "On a BBP-type formula for
   $\pi^2$ in the golden ratio base", arXiv:2508.03743 (v1), https://arxiv.org/abs/2508.03743.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import PaperLib.Analysis.SpecialFunctions.Clausen
import PaperLib.Analysis.SpecialFunctions.RogersDilogarithm.Series
import PaperLib.NumberTheory.MultipleZeta.MultiplePolylog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Preliminaries for the Golden-Ratio BBP Formula for $\pi^2$

Polylogarithm series expansions, dilogarithm functional equations, regular-pentagon cosine
evaluations, Clausen cosine series, and golden-ratio polylogarithm identities at weights $1$ and
$2$.

## Main declarations

* `Papers.arxiv_2508_03743.pentagonRoot` and `Papers.arxiv_2508_03743.keyPentagonPoint`:
  fifth roots of unity $\omega^k = e^{2\pi i k / 5}$ and $z = \phi^{-1} e^{2\pi i / 5}$.
* `Papers.arxiv_2508_03743.polylog_eq_tsum`: series representation
  $\mathrm{Li}_s(z) = \sum_{k=0}^\infty z^{k+1}/(k+1)^s$ for $s \in \mathbb{N}$ and
  $\lVert z \rVert < 1$.
* `Papers.arxiv_2508_03743.dilogarithm_landen` and
  `Papers.arxiv_2508_03743.dilogarithm_inversion`: Landen's reflection formula and the inversion
  formula for $\mathrm{Li}_2$.
* `Papers.arxiv_2508_03743.cos_two_pi_div_five` and
  `Papers.arxiv_2508_03743.cos_pi_div_five`: exact values $\cos(2\pi/5) = (\phi-1)/2 = 1/(2\phi)$
  and $\cos(\pi/5) = \phi/2$.
* `Papers.arxiv_2508_03743.clausen_cos_series`: Fourier cosine evaluation
  $\sum_{k=0}^\infty \cos((k+1)\theta)/(k+1)^2 = \pi^2/6 - \pi\lvert\theta\rvert/2 + \theta^2/4$
  for $\lvert\theta\rvert \le 2\pi$.
* `Papers.arxiv_2508_03743.polylog_one_inv_goldenRatio_sq`,
  `Papers.arxiv_2508_03743.polylog_two_inv_goldenRatio_sq`,
  `Papers.arxiv_2508_03743.polylog_two_inv_goldenRatio`, and
  `Papers.arxiv_2508_03743.pi_sq_eq_polylog_goldenRatio`: special evaluations at $\phi^{-1}$ and
  $\phi^{-2}$.

## Source correspondence

* Section 2.1, Eq. `(eq:landen)` and Eq. `(eq:inversion)` of `BBP_golden_V19.tex`
  (`arXiv:2508.03743v1`).
* Section 2.2, Fig. `fig:pentagon` of `BBP_golden_V19.tex` (`arXiv:2508.03743v1`).
* Section 4.1 (Clausen series) and Section 5, Lemma `lem:polylog_ids` (identities 2 and 3) with
  Appendix A, Eqs. `(eq:a1)` and `(eq:a2)` of `BBP_golden_V19.tex` (`arXiv:2508.03743v1`).
-/

public section

namespace Papers.arxiv_2508_03743

open Complex Real TauCeti.Polylog

noncomputable section

/-! ### Pentagon roots of unity and key complex point -/

/-- The $k$-th fifth root of unity $\omega^k = e^{2\pi i k / 5}$ on the unit circle. -/
@[expose] def pentagonRoot (k : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / 5)

@[simp]
theorem pentagonRoot_def (k : ℕ) :
    pentagonRoot k = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / 5) :=
  rfl

/-- The key complex point $z = \phi^{-1} e^{2\pi i / 5}$ inside the regular pentagon. -/
@[expose] def keyPentagonPoint : ℂ :=
  (Real.goldenRatio : ℂ)⁻¹ * Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 5)

@[simp]
theorem keyPentagonPoint_def :
    keyPentagonPoint =
      (Real.goldenRatio : ℂ)⁻¹ * Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 5) :=
  rfl

/-- `keyPentagonPoint` in terms of `pentagonRoot 1`. -/
theorem keyPentagonPoint_eq_inv_goldenRatio_mul_pentagonRoot_one :
    keyPentagonPoint = (Real.goldenRatio : ℂ)⁻¹ * pentagonRoot 1 := by
  simp [pentagonRoot_def, keyPentagonPoint_def]

/-! ### Polylogarithm series and dilogarithm functional equations -/

/-- Power series expansion $\mathrm{Li}_s(z) = \sum_{k=0}^{\infty} \frac{z^{k+1}}{(k+1)^s}$
for integers $s \ge 0$ and $\lVert z \rVert < 1$. -/
theorem polylog_eq_tsum (s : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    polylog (s : ℤ) z = ∑' k : ℕ, z ^ (k + 1) / ((k + 1 : ℂ) ^ s) := by
  rw [← MultipleZeta.multiplePolylog_singleton_eq_tauCeti hz,
    MultipleZeta.multiplePolylog_singleton]

/-- Power series expansion of the dilogarithm on the closed unit disk $\lVert z \rVert \le 1$. -/
theorem polylog_two_eq_tsum_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) :
    polylog 2 z = ∑' k : ℕ, z ^ (k + 1) / ((k + 1 : ℂ) ^ 2) :=
  (hasSum_polylog_two hz).tsum_eq.symm

/-- Landen's reflection identity for the dilogarithm on the slit domain:
$\mathrm{Li}_2(z) + \mathrm{Li}_2(1 - z) = \frac{\pi^2}{6} - \ln(z)\ln(1 - z)$
whenever $z \in \mathbb{C} \setminus (-\infty, 0]$ and
$1 - z \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem dilogarithm_landen {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (h1z : 1 - z ∈ Complex.slitPlane) :
    polylog 2 z + polylog 2 (1 - z) =
      ((Real.pi ^ 2 / 6 : ℝ) : ℂ) - Complex.log z * Complex.log (1 - z) := by
  simpa using polylog_two_add_polylog_two_one_sub hz h1z

/-- Inversion formula for the dilogarithm away from the positive real branch cut:
$\mathrm{Li}_2(z) + \mathrm{Li}_2(z^{-1}) = -\frac{\pi^2}{6} - \frac{1}{2}(\ln(-z))^2$
whenever $-z \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem dilogarithm_inversion {z : ℂ} (hz : -z ∈ Complex.slitPlane) :
    polylog 2 z + polylog 2 z⁻¹ =
      -((Real.pi ^ 2 / 6 : ℝ) : ℂ) - (1 / 2 : ℂ) * (Complex.log (-z)) ^ 2 := by
  simpa using polylog_two_add_polylog_two_inv hz

/-! ### Golden ratio and regular pentagon trigonometry -/

/-- Exact value $\cos(\pi / 5) = \phi / 2$. -/
theorem cos_pi_div_five : Real.cos (Real.pi / 5) = Real.goldenRatio / 2 := by
  rw [Real.cos_pi_div_five, Real.goldenRatio]
  ring

/-- Exact value $\cos(2\pi / 5) = (\phi - 1) / 2$. -/
theorem cos_two_pi_div_five_eq_sub_one_div_two :
    Real.cos (2 * Real.pi / 5) = (Real.goldenRatio - 1) / 2 := by
  have h2 : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [h2, Real.cos_two_mul, cos_pi_div_five]
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  linarith

/-- Exact value $\cos(2\pi / 5) = 1 / (2\phi)$. -/
theorem cos_two_pi_div_five :
    Real.cos (2 * Real.pi / 5) = 1 / (2 * Real.goldenRatio) := by
  rw [cos_two_pi_div_five_eq_sub_one_div_two]
  have hphi : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  field_simp [hphi]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

/-! ### Clausen cosine series on $[0, 2\pi]$ -/

/-- Clausen's second-order Fourier cosine series evaluation
$\sum_{k=0}^{\infty} \frac{\cos((k+1)\theta)}{(k+1)^2} =
\frac{\pi^2}{6} - \frac{\pi\lvert\theta\rvert}{2} + \frac{\theta^2}{4}$
for all $\theta \in [-2\pi, 2\pi]$. -/
theorem clausen_cos_series {θ : ℝ} (hθ : |θ| ≤ 2 * Real.pi) :
    ∑' k : ℕ, Real.cos ((k + 1 : ℝ) * θ) / ((k + 1 : ℝ) ^ 2) =
      Real.pi ^ 2 / 6 - Real.pi * |θ| / 2 + θ ^ 2 / 4 := by
  have hnonneg : ∀ φ : ℝ, 0 ≤ φ → φ ≤ 2 * Real.pi →
      ∑' k : ℕ, Real.cos ((k + 1 : ℝ) * φ) / ((k + 1 : ℝ) ^ 2) =
        Real.pi ^ 2 / 6 - Real.pi * φ / 2 + φ ^ 2 / 4 := by
    intro φ hφ0 hφ2
    have hx0 : 0 ≤ φ / (2 * Real.pi) := div_nonneg hφ0 (by positivity)
    have hx1 : φ / (2 * Real.pi) ≤ 1 := (div_le_one (by positivity)).2 hφ2
    have hgl := Real.multipleGlaisher_singleton_two_pi_mul (n := 2) le_rfl
      (x := φ / (2 * Real.pi)) ⟨hx0, hx1⟩
    rw [Real.multipleGlaisher_singleton le_rfl] at hgl
    simp only [even_two, ↓reduceIte, Polynomial.bernoulli_def] at hgl
    have harg : 2 * Real.pi * (φ / (2 * Real.pi)) = φ := by
      field_simp [Real.pi_ne_zero]
    rw [harg] at hgl
    rw [hgl]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.reduceSubDiff, pow_one, Nat.reduceDiv, Nat.reduceAdd, pow_two,
      Nat.factorial_two, Nat.cast_ofNat, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.choose_self, bernoulli_zero, bernoulli_one, bernoulli_two,
      Polynomial.monomial_zero_left, Polynomial.aeval_add, Polynomial.aeval_monomial,
      Polynomial.aeval_C]
    norm_num
    field_simp [Real.pi_ne_zero]
    ring
  rcases le_total 0 θ with hpos | hneg
  · rw [abs_of_nonneg hpos]
    exact hnonneg θ hpos (by rwa [abs_of_nonneg hpos] at hθ)
  · rw [abs_of_nonpos hneg]
    have h1 := hnonneg (-θ) (neg_nonneg.2 hneg) (by rwa [abs_of_nonpos hneg] at hθ)
    have hcos : (fun k : ℕ ↦ Real.cos ((k + 1 : ℝ) * (-θ)) / ((k + 1 : ℝ) ^ 2)) =
        (fun k : ℕ ↦ Real.cos ((k + 1 : ℝ) * θ) / ((k + 1 : ℝ) ^ 2)) := by
      ext k
      have : (k + 1 : ℝ) * (-θ) = -((k + 1 : ℝ) * θ) := by ring
      rw [this, Real.cos_neg]
    rw [← hcos, h1]
    ring

/-! ### Golden-ratio polylogarithm evaluations at weights 1 and 2 -/

/-- Algebraic identity $1 - \phi^{-2} = \phi^{-1}$. -/
theorem one_sub_inv_goldenRatio_sq :
    (1 : ℝ) - (Real.goldenRatio ^ 2)⁻¹ = Real.goldenRatio⁻¹ := by
  have hphi : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  field_simp [hphi]
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  ring

private lemma one_sub_inv_goldenRatio :
    (1 : ℝ) - Real.goldenRatio⁻¹ = (Real.goldenRatio ^ 2)⁻¹ := by
  linarith [one_sub_inv_goldenRatio_sq]

/-- Weight-1 evaluation $\mathrm{Li}_1(\phi^{-2}) = \ln \phi$. -/
theorem polylog_one_inv_goldenRatio_sq :
    polylog 1 (((Real.goldenRatio ^ 2)⁻¹ : ℝ) : ℂ) = (Real.log Real.goldenRatio : ℂ) := by
  rw [polylog_one]
  have h1 : (1 : ℂ) - (((Real.goldenRatio ^ 2)⁻¹ : ℝ) : ℂ) =
      ((Real.goldenRatio⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast one_sub_inv_goldenRatio_sq
  rw [h1, ← Complex.ofReal_log (inv_nonneg.2 Real.goldenRatio_pos.le), Real.log_inv]
  push_cast
  ring

/-- Dilogarithm evaluation $\mathrm{Li}_2(\phi^{-2}) = \frac{\pi^2}{15} - (\ln \phi)^2$. -/
theorem polylog_two_inv_goldenRatio_sq :
    polylog 2 (((Real.goldenRatio ^ 2)⁻¹ : ℝ) : ℂ) =
      ((Real.pi ^ 2 / 15 - (Real.log Real.goldenRatio) ^ 2 : ℝ) : ℂ) := by
  have hrog := Real.rogersDilogarithm_inv_goldenRatio_sq
  rw [Real.rogersDilogarithm_def, one_sub_inv_goldenRatio_sq] at hrog
  have hlog1 : Real.log (Real.goldenRatio ^ 2)⁻¹ = -2 * Real.log Real.goldenRatio := by
    rw [Real.log_inv, Real.log_pow]
    ring
  have hlog2 : Real.log Real.goldenRatio⁻¹ = -Real.log Real.goldenRatio := Real.log_inv _
  rw [hlog1, hlog2] at hrog
  have hval : MultipleZeta.polylog 2 (Real.goldenRatio ^ 2)⁻¹ =
      Real.pi ^ 2 / 15 - (Real.log Real.goldenRatio) ^ 2 := by
    linarith
  have hnorm : ‖(((Real.goldenRatio ^ 2)⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hgt : (1 : ℝ) < Real.goldenRatio ^ 2 := by
      nlinarith [Real.one_lt_goldenRatio]
    exact inv_le_one_of_one_le₀ hgt.le
  have h0 := MultipleZeta.multiplePolylog_singleton_add_two_eq_tauCeti 0 hnorm
  simp only [zero_add, Nat.cast_ofNat] at h0
  rw [← h0, MultipleZeta.multiplePolylog_singleton_ofReal, hval]

/-- Dilogarithm evaluation $\mathrm{Li}_2(\phi^{-1}) = \frac{\pi^2}{10} - (\ln \phi)^2$. -/
theorem polylog_two_inv_goldenRatio :
    polylog 2 ((Real.goldenRatio⁻¹ : ℝ) : ℂ) =
      ((Real.pi ^ 2 / 10 - (Real.log Real.goldenRatio) ^ 2 : ℝ) : ℂ) := by
  have hrog := Real.rogersDilogarithm_inv_goldenRatio
  rw [Real.rogersDilogarithm_def, one_sub_inv_goldenRatio] at hrog
  have hlog1 : Real.log Real.goldenRatio⁻¹ = -Real.log Real.goldenRatio := Real.log_inv _
  have hlog2 : Real.log (Real.goldenRatio ^ 2)⁻¹ = -2 * Real.log Real.goldenRatio := by
    rw [Real.log_inv, Real.log_pow]
    ring
  rw [hlog1, hlog2] at hrog
  have hval : MultipleZeta.polylog 2 Real.goldenRatio⁻¹ =
      Real.pi ^ 2 / 10 - (Real.log Real.goldenRatio) ^ 2 := by
    linarith
  have hnorm : ‖((Real.goldenRatio⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 Real.goldenRatio_pos)]
    exact inv_le_one_of_one_le₀ Real.one_lt_goldenRatio.le
  have h0 := MultipleZeta.multiplePolylog_singleton_add_two_eq_tauCeti 0 hnorm
  simp only [zero_add, Nat.cast_ofNat] at h0
  rw [← h0, MultipleZeta.multiplePolylog_singleton_ofReal, hval]

/-- Golden-ratio dilogarithm identity for $\pi^2$:
$\pi^2 = 6\big(\mathrm{Li}_2(\phi^{-1}) + \mathrm{Li}_2(\phi^{-2}) + 2(\ln \phi)^2\big)$. -/
theorem pi_sq_eq_polylog_goldenRatio :
    ((Real.pi ^ 2 : ℝ) : ℂ) =
      6 * (polylog 2 ((Real.goldenRatio⁻¹ : ℝ) : ℂ) +
        polylog 2 (((Real.goldenRatio ^ 2)⁻¹ : ℝ) : ℂ) +
        2 * ((Real.log Real.goldenRatio : ℝ) : ℂ) ^ 2) := by
  rw [polylog_two_inv_goldenRatio, polylog_two_inv_goldenRatio_sq]
  push_cast
  ring

end

end Papers.arxiv_2508_03743
