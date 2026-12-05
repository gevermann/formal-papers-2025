module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Fu, "A minimal and universal
   representation of fermionic wavefunctions (fermions = bosons + one)", arXiv:2510.11431 (v1),
   https://arxiv.org/abs/2510.11431. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Regularity, Naive Quotient Discontinuity, and Smooth Approximation

This module formalizes Section 4 (Discussion) of Liang Fu, *"A minimal and universal
representation of fermionic wavefunctions (fermions = bosons + one)"* (`arXiv:2510.11431v1`).

## Main declarations

* `Papers.arxiv_2510_11431.naiveRatio`: the naive quotient
  $\phi(z_1, z_2) = (\overline{z}_1 - \overline{z}_2) / (z_1 - z_2)$ for $d = 2, N = 2$.
* `Papers.arxiv_2510_11431.naiveRatio_no_continuous_extension`: no continuous function on
  $\mathbb{C}^2$ agrees with $\psi(z_1, z_2) / \eta(z_1, z_2)$ away from collisions.
* `Papers.arxiv_2510_11431.twoBodyDiscriminant`,
  `Papers.arxiv_2510_11431.twoBodyFeatureRegion`,
  `Papers.arxiv_2510_11431.twoBodyFeatureRep`: the two-body $d = 1$ feature discriminant
  $D = 2\xi_2 - \xi_1^2$, surrounding region $\Sigma = \{(\xi_1, \xi_2, \eta) \mid D \ge 0,\;
  |\eta| \le 2 D^{3/2}\}$, and exact continuous representative $f = \eta / D$ ($0$ on $D = 0$).
* `Papers.arxiv_2510_11431.continuousOn_twoBodyFeatureRep`: continuity of $f$ throughout
  $\Sigma$.
* `Papers.arxiv_2510_11431.not_differentiableAt_twoBodyFeatureRep`: $f$ fails to be
  differentiable at $(0, 0, 0) \in \Sigma$ where $D = 0$, despite $\psi(x_1, x_2) = x_1 - x_2$
  being smooth.
* `Papers.arxiv_2510_11431.twoBodySmoothApprox`,
  `Papers.arxiv_2510_11431.contDiff_twoBodySmoothApprox`,
  `Papers.arxiv_2510_11431.twoBodySmoothApprox_uniform_bound`: the smooth mollification
  $f_\varepsilon(\xi_1, \xi_2, \eta) = \eta D / (D^2 + \varepsilon)$ is $C^\infty$ on all of
  $\mathbb{R}^3$ for $\varepsilon > 0$ and satisfies
  $|f_\varepsilon(p) - f(p)| \le 2 \varepsilon^{1/4}$ uniformly for all $p \in \Sigma$.

## Source correspondence

* `main.tex` (`arXiv:2510.11431v1`), Section 4 (lines 328–333).
-/

public section

namespace Papers.arxiv_2510_11431

open Filter Metric Set Topology

section NaiveQuotientCounterexample

/-- Naive quotient $\phi(z_1, z_2) = (\overline{z}_1 - \overline{z}_2)/(z_1 - z_2)$ for
$\psi(z_1, z_2) = \overline{z}_1 - \overline{z}_2$ and $\eta(z_1, z_2) = z_1 - z_2$ in $d = 2$. -/
noncomputable def naiveRatio (z : Fin 2 → ℂ) : ℂ :=
  (star (z 0) - star (z 1)) / (z 0 - z 1)

/-- Along real approach $z_1 - z_2 = r > 0$, `naiveRatio` equals $1$; along imaginary approach
$z_1 - z_2 = i r$ with $r > 0$, `naiveRatio` equals $-1$. Consequently, no continuous function on
$\mathbb{C}^2$ can agree with $\psi / \eta$ away from the collision diagonal $z_0 = z_1$. -/
theorem naiveRatio_no_continuous_extension (z₀ : ℂ) :
    ¬ ∃ φ : (Fin 2 → ℂ) → ℂ, ContinuousAt φ (fun _ ↦ z₀) ∧
      ∀ z : Fin 2 → ℂ, z 0 ≠ z 1 →
        φ z * (z 0 - z 1) = star (z 0) - star (z 1) := by
  rintro ⟨φ, hcont, hmul⟩
  let seqReal : ℕ → (Fin 2 → ℂ) := fun n ↦ ![z₀ + ((n : ℝ) + 1)⁻¹, z₀]
  let seqImag : ℕ → (Fin 2 → ℂ) := fun n ↦ ![z₀ + (((n : ℝ) + 1)⁻¹ : ℝ) * Complex.I, z₀]
  have hpos : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := fun n ↦ by positivity
  have hlim_inv : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim_real : Tendsto seqReal atTop (nhds (fun _ ↦ z₀)) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simp only [seqReal]
      simpa using tendsto_const_nhds.add
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_inv)
    · simp [seqReal]
  have hlim_imag : Tendsto seqImag atTop (nhds (fun _ ↦ z₀)) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simp only [seqImag]
      have h0 : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I)
          atTop (nhds 0) := by
        simpa using
          (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_inv).mul_const Complex.I
      simpa using tendsto_const_nhds.add h0
    · simp [seqImag]
  have hval_real : ∀ n : ℕ, φ (seqReal n) = 1 := by
    intro n
    have hne : seqReal n 0 ≠ seqReal n 1 := by
      simp only [seqReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq,
        add_eq_left, Complex.ofReal_eq_zero]
      exact (hpos n).ne'
    have h1 := hmul (seqReal n) hne
    have hdiff : seqReal n 0 - seqReal n 1 = (((n : ℝ) + 1)⁻¹ : ℝ) := by
      simp [seqReal]
    have hstar : star (seqReal n 0) - star (seqReal n 1) = (((n : ℝ) + 1)⁻¹ : ℝ) := by
      simp [seqReal]
    rw [hdiff, hstar] at h1
    have hnz : ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos n).ne'
    exact mul_right_cancel₀ hnz (h1.trans (one_mul _).symm)
  have hval_imag : ∀ n : ℕ, φ (seqImag n) = -1 := by
    intro n
    have hne : seqImag n 0 ≠ seqImag n 1 := by
      simp only [seqImag, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq,
        add_eq_left, mul_eq_zero, Complex.ofReal_eq_zero, Complex.I_ne_zero, or_false]
      exact (hpos n).ne'
    have h1 := hmul (seqImag n) hne
    have hdiff : seqImag n 0 - seqImag n 1 = (((n : ℝ) + 1)⁻¹ : ℝ) * Complex.I := by
      simp [seqImag]
    have hstar : star (seqImag n 0) - star (seqImag n 1) =
        -((((n : ℝ) + 1)⁻¹ : ℝ) * Complex.I) := by
      simp only [seqImag, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hdiff, hstar] at h1
    have hnz : ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (hpos n).ne') Complex.I_ne_zero
    exact mul_right_cancel₀ hnz (h1.trans (by ring))
  have h1 : Tendsto (fun n ↦ φ (seqReal n)) atTop (nhds (φ (fun _ ↦ z₀))) :=
    hcont.tendsto.comp hlim_real
  have h2 : Tendsto (fun n ↦ φ (seqImag n)) atTop (nhds (φ (fun _ ↦ z₀))) :=
    hcont.tendsto.comp hlim_imag
  simp only [hval_real] at h1
  simp only [hval_imag] at h2
  have heq1 : φ (fun _ ↦ z₀) = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
  have heq2 : φ (fun _ ↦ z₀) = -1 := tendsto_nhds_unique h2 tendsto_const_nhds
  rw [heq1] at heq2
  norm_num at heq2

end NaiveQuotientCounterexample

section FeatureSpaceRegularity

/-- Discriminant $D(\xi_1, \xi_2) = 2\xi_2 - \xi_1^2$ in the $d = 1, N = 2$ power-sum feature
space (`main.tex` line 330). -/
@[expose] def twoBodyDiscriminant (ξ₁ ξ₂ : ℝ) : ℝ :=
  2 * ξ₂ - ξ₁ ^ 2

@[simp]
lemma twoBodyDiscriminant_apply (ξ₁ ξ₂ : ℝ) :
    twoBodyDiscriminant ξ₁ ξ₂ = 2 * ξ₂ - ξ₁ ^ 2 :=
  rfl

lemma continuous_twoBodyDiscriminant :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ twoBodyDiscriminant p.1 p.2.1) := by
  unfold twoBodyDiscriminant
  fun_prop

/-- Surrounding feature region $\Sigma = \{(\xi_1, \xi_2, \eta) \in \mathbb{R}^3 \mid
D \ge 0 \text{ and } |\eta| \le 2 D^{3/2}\}$ (`main.tex` line 330). -/
def twoBodyFeatureRegion : Set (ℝ × ℝ × ℝ) :=
  { p | 0 ≤ twoBodyDiscriminant p.1 p.2.1 ∧
    |p.2.2| ≤ 2 * (twoBodyDiscriminant p.1 p.2.1) ^ ((3 : ℝ) / 2) }

/-- Exact continuous feature-space representative $f(\xi_1, \xi_2, \eta) = \eta / D$ for $D > 0$
and $0$ for $D = 0$ (`main.tex` line 330). -/
noncomputable def twoBodyFeatureRep (p : ℝ × ℝ × ℝ) : ℝ :=
  if 0 < twoBodyDiscriminant p.1 p.2.1 then p.2.2 / twoBodyDiscriminant p.1 p.2.1 else 0

/-- Smooth approximation $f_\varepsilon(\xi_1, \xi_2, \eta) = \eta D / (D^2 + \varepsilon)$
(`main.tex` line 333). -/
noncomputable def twoBodySmoothApprox (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  p.2.2 * twoBodyDiscriminant p.1 p.2.1 / (twoBodyDiscriminant p.1 p.2.1 ^ 2 + ε)

private lemma sq_rpow_three_halves (x : ℝ) :
    (x ^ 2) ^ ((3 : ℝ) / 2) = |x| ^ 3 := by
  rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
  norm_num

/-- The image of $(x_1, x_2) \mapsto (x_1 + x_2, x_1^2 + x_2^2, (x_1 - x_2)^3)$ lies inside
$\Sigma$ and `twoBodyFeatureRep` recovers $\psi(x_1, x_2) = x_1 - x_2$ exactly. -/
theorem twoBodyFeatureMap_mem_and_recovers (x₁ x₂ : ℝ) :
    let p : ℝ × ℝ × ℝ := (x₁ + x₂, x₁ ^ 2 + x₂ ^ 2, (x₁ - x₂) ^ 3)
    p ∈ twoBodyFeatureRegion ∧ twoBodyFeatureRep p = x₁ - x₂ := by
  intro p
  have hD : twoBodyDiscriminant p.1 p.2.1 = (x₁ - x₂) ^ 2 := by
    simp only [p, twoBodyDiscriminant]
    ring
  have hD_nonneg : 0 ≤ twoBodyDiscriminant p.1 p.2.1 := by
    rw [hD]
    exact sq_nonneg _
  refine ⟨⟨hD_nonneg, ?_⟩, ?_⟩
  · simp only [p]
    rw [hD, sq_rpow_three_halves, abs_pow]
    have hnonneg : 0 ≤ |x₁ - x₂| ^ 3 := pow_nonneg (abs_nonneg _) 3
    linarith
  · simp only [twoBodyFeatureRep, p]
    rw [hD]
    split_ifs with h0
    · have hne : x₁ - x₂ ≠ 0 := by
        intro h
        simp [h] at h0
      field_simp [hne]
    · have hzero : x₁ - x₂ = 0 := by
        by_contra hne
        exact h0 (sq_pos_of_ne_zero hne)
      simp [hzero]

lemma twoBodyFeatureRep_abs_le {p : ℝ × ℝ × ℝ} (hp : p ∈ twoBodyFeatureRegion) :
    |twoBodyFeatureRep p| ≤ 2 * Real.sqrt (twoBodyDiscriminant p.1 p.2.1) := by
  rcases hp with ⟨hD0, hη⟩
  simp only [twoBodyFeatureRep]
  split_ifs with hpos
  · rw [abs_div, abs_of_pos hpos]
    have hrpow : (twoBodyDiscriminant p.1 p.2.1) ^ ((3 : ℝ) / 2) =
        Real.sqrt (twoBodyDiscriminant p.1 p.2.1) * twoBodyDiscriminant p.1 p.2.1 := by
      have h32 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
      rw [h32, Real.rpow_add hpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [hrpow] at hη
    rw [div_le_iff₀ hpos]
    linarith
  · simp only [abs_zero]
    positivity

/-- Continuity of $f(\xi_1, \xi_2, \eta)$ throughout the surrounding region $\Sigma$
(`main.tex` line 331). -/
theorem continuousOn_twoBodyFeatureRep :
    ContinuousOn twoBodyFeatureRep twoBodyFeatureRegion := by
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  by_cases hpos : 0 < twoBodyDiscriminant p.1 p.2.1
  · have hopen : IsOpen { q : ℝ × ℝ × ℝ | 0 < twoBodyDiscriminant q.1 q.2.1 } :=
      isOpen_lt continuous_const continuous_twoBodyDiscriminant
    have hcont_at : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2 / twoBodyDiscriminant q.1 q.2.1) p :=
      continuous_snd.snd.continuousAt.div continuous_twoBodyDiscriminant.continuousAt hpos.ne'
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hpos)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp hcont_at ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q _ hdist ↦ ?_⟩
    have hq_pos : 0 < twoBodyDiscriminant q.1 q.2.1 :=
      hball₁ (Metric.mem_ball.mpr (lt_of_lt_of_le hdist (min_le_left _ _)))
    simp only [twoBodyFeatureRep]
    split_ifs
    exact hball₂ (lt_of_lt_of_le hdist (min_le_right _ _))
  · have hD_zero : twoBodyDiscriminant p.1 p.2.1 = 0 :=
      le_antisymm (not_lt.mp hpos) hp.1
    have hf_zero : twoBodyFeatureRep p = 0 := by
      simp only [twoBodyFeatureRep]
      split_ifs
      rfl
    have hcontD : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ twoBodyDiscriminant q.1 q.2.1) p :=
      continuous_twoBodyDiscriminant.continuousAt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcontD ((ε / 2) ^ 2) (by positivity)
    refine ⟨δ, hδ, fun q hq hdist ↦ ?_⟩
    rw [hf_zero, Real.dist_eq, sub_zero]
    have hD_lt :
        dist (twoBodyDiscriminant q.1 q.2.1) (twoBodyDiscriminant p.1 p.2.1) < (ε / 2) ^ 2 :=
      hball hdist
    rw [hD_zero, Real.dist_eq, sub_zero, abs_of_nonneg hq.1] at hD_lt
    have hsqrt : Real.sqrt (twoBodyDiscriminant q.1 q.2.1) < ε / 2 := by
      calc
        Real.sqrt (twoBodyDiscriminant q.1 q.2.1) < Real.sqrt ((ε / 2) ^ 2) :=
          Real.sqrt_lt_sqrt hq.1 hD_lt
        _ = ε / 2 := Real.sqrt_sq (by positivity)
    calc
      |twoBodyFeatureRep q| ≤ 2 * Real.sqrt (twoBodyDiscriminant q.1 q.2.1) :=
        twoBodyFeatureRep_abs_le hq
      _ < 2 * (ε / 2) := by linarith
      _ = ε := by ring

private lemma not_differentiableAt_abs_zero_aux :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by
  intro hdiff
  have hc := hdiff.hasDerivAt
  have hslope := hc.tendsto_slope_zero
  let posSeq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let negSeq : ℕ → ℝ := fun n ↦ -(((n : ℝ) + 1)⁻¹)
  have hpos : ∀ n : ℕ, 0 < posSeq n := fun n ↦ by simp only [posSeq]; positivity
  have hlim_pos0 : Tendsto posSeq atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim_pos : Tendsto posSeq atTop (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hlim_pos0, Eventually.of_forall fun n ↦ (hpos n).ne'⟩
  have hlim_neg : Tendsto negSeq atTop (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ neg_ne_zero.mpr (hpos n).ne'⟩
    simpa [negSeq] using hlim_pos0.neg
  have h1 : Tendsto (fun n ↦ (posSeq n)⁻¹ • (|posSeq n| - |(0 : ℝ)|)) atTop
      (nhds (deriv (fun t : ℝ ↦ |t|) 0)) := by
    simpa only [Function.comp_def, zero_add] using hslope.comp hlim_pos
  have h2 : Tendsto (fun n ↦ (negSeq n)⁻¹ • (|negSeq n| - |(0 : ℝ)|)) atTop
      (nhds (deriv (fun t : ℝ ↦ |t|) 0)) := by
    simpa only [Function.comp_def, zero_add] using hslope.comp hlim_neg
  have hval1 : ∀ n : ℕ, (posSeq n)⁻¹ • (|posSeq n| - |(0 : ℝ)|) = 1 := by
    intro n
    simp only [abs_zero, sub_zero, smul_eq_mul, abs_of_pos (hpos n)]
    exact inv_mul_cancel₀ (hpos n).ne'
  have hval2 : ∀ n : ℕ, (negSeq n)⁻¹ • (|negSeq n| - |(0 : ℝ)|) = -1 := by
    intro n
    simp only [negSeq, abs_zero, sub_zero, smul_eq_mul, abs_neg]
    rw [abs_of_pos (hpos n)]
    have hnz : (((n : ℝ) + 1)⁻¹) ≠ 0 := (hpos n).ne'
    calc
      (-((n : ℝ) + 1)⁻¹)⁻¹ * ((n : ℝ) + 1)⁻¹ = -((((n : ℝ) + 1)⁻¹)⁻¹ * ((n : ℝ) + 1)⁻¹) := by
        rw [inv_neg, neg_mul]
      _ = -1 := by rw [inv_mul_cancel₀ hnz]
  simp only [hval1] at h1
  simp only [hval2] at h2
  have hc1 : deriv (fun t : ℝ ↦ |t|) 0 = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
  have hc2 : deriv (fun t : ℝ ↦ |t|) 0 = -1 := tendsto_nhds_unique h2 tendsto_const_nhds
  rw [hc1] at hc2
  norm_num at hc2

/-- Non-differentiability at $D = 0$: along the curve $\gamma(t) = (0, t^2/2, 2|t|^3) \in \Sigma$,
$f(\gamma(t)) = 2|t|$, which is not differentiable at $t = 0$. Hence no function agreeing with $f$
on $\Sigma$ can be Fréchet differentiable at $(0, 0, 0)$ (`main.tex` line 331). -/
theorem not_differentiableAt_twoBodyFeatureRep :
    ¬ ∃ F : ℝ × ℝ × ℝ → ℝ, DifferentiableAt ℝ F (0, 0, 0) ∧
      EqOn F twoBodyFeatureRep twoBodyFeatureRegion := by
  rintro ⟨F, hF, heq⟩
  let γ : ℝ → ℝ × ℝ × ℝ := fun t ↦ (0, t ^ 2 / 2, 2 * |t| ^ 3)
  have hγ_mem : ∀ t : ℝ, γ t ∈ twoBodyFeatureRegion := by
    intro t
    have hD : twoBodyDiscriminant (γ t).1 (γ t).2.1 = t ^ 2 := by
      simp only [γ, twoBodyDiscriminant]
      ring
    refine ⟨?_, ?_⟩
    · rw [hD]; exact sq_nonneg _
    · simp only [γ]
      rw [hD, sq_rpow_three_halves, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow,
        abs_abs]
  have hcomp_eq : (fun t ↦ F (γ t)) = (fun t ↦ 2 * |t|) := by
    ext t
    rw [heq (hγ_mem t)]
    have hD : twoBodyDiscriminant (γ t).1 (γ t).2.1 = t ^ 2 := by
      simp only [γ, twoBodyDiscriminant]
      ring
    simp only [twoBodyFeatureRep, γ]
    rw [hD]
    split_ifs with hpos
    · have ht : t ≠ 0 := by
        intro h
        simp [h] at hpos
      have habs : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      rw [habs]
      field_simp [abs_ne_zero.mpr ht]
    · have ht : t = 0 := by
        by_contra hne
        exact hpos (sq_pos_of_ne_zero hne)
      simp [ht]
  have hγ_diff : DifferentiableAt ℝ γ 0 := by
    have habs3 : DifferentiableAt ℝ (fun t : ℝ ↦ |t| ^ 3) 0 := by
      have hderiv : HasDerivAt (fun t : ℝ ↦ |t| ^ 3) 0 0 := by
        rw [hasDerivAt_iff_tendsto_slope]
        have hlim2 : Tendsto (fun t : ℝ ↦ |t| ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
          have hc : Continuous (fun t : ℝ ↦ |t| ^ 2) := continuous_abs.pow 2
          have h0 : |((0 : ℝ))| ^ 2 = 0 := by simp
          conv_rhs => rw [← h0]
          exact hc.continuousWithinAt.tendsto
        refine squeeze_zero_norm (fun t ↦ ?_) hlim2
        simp only [slope_def_field, sub_zero, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, Real.norm_eq_abs, abs_div, abs_pow, abs_abs]
        by_cases ht : t = 0
        · simp [ht]
        · have hnz : |t| ≠ 0 := abs_ne_zero.mpr ht
          field_simp [hnz]
          exact le_rfl
      exact hderiv.differentiableAt
    have hquad : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ 2 / 2) 0 :=
      (differentiableAt_id.pow 2).div_const 2
    exact (differentiableAt_const (0 : ℝ)).prodMk (hquad.prodMk (habs3.const_mul 2))
  have h0 : γ 0 = (0, 0, 0) := by simp [γ]
  have hdiff_abs : DifferentiableAt ℝ (fun t : ℝ ↦ 2 * |t|) 0 := by
    rw [← hcomp_eq]
    exact (h0 ▸ hF).comp 0 hγ_diff
  have habs_only : DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by
    have h := hdiff_abs.const_mul (1 / 2 : ℝ)
    convert h using 1
    ext t
    ring
  exact not_differentiableAt_abs_zero_aux habs_only

/-- For every $\varepsilon > 0$, $f_\varepsilon(\xi_1, \xi_2, \eta) = \eta D / (D^2 + \varepsilon)$
is $C^\infty$ smooth everywhere on $\mathbb{R}^3$ (`main.tex` line 333). -/
theorem contDiff_twoBodySmoothApprox {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ⊤ (twoBodySmoothApprox ε) := by
  have hD : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ twoBodyDiscriminant p.1 p.2.1) := by
    unfold twoBodyDiscriminant
    fun_prop
  have hnum : ContDiff ℝ ⊤
      (fun p : ℝ × ℝ × ℝ ↦ p.2.2 * twoBodyDiscriminant p.1 p.2.1) :=
    (contDiff_snd.comp contDiff_snd).mul hD
  have hden : ContDiff ℝ ⊤
      (fun p : ℝ × ℝ × ℝ ↦ twoBodyDiscriminant p.1 p.2.1 ^ 2 + ε) :=
    (hD.pow 2).add contDiff_const
  exact hnum.div hden fun p ↦ by positivity

/-- Global uniform approximation on $\Sigma$: for every $\varepsilon > 0$ and every $p \in \Sigma$,
$|f_\varepsilon(p) - f(p)| \le 2 \varepsilon^{1/4}$ (`main.tex` line 333). -/
theorem twoBodySmoothApprox_uniform_bound {ε : ℝ} (hε : 0 < ε)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ twoBodyFeatureRegion) :
    |twoBodySmoothApprox ε p - twoBodyFeatureRep p| ≤ 2 * ε ^ ((1 : ℝ) / 4) := by
  rcases hp with ⟨hD0, hη⟩
  set D := twoBodyDiscriminant p.1 p.2.1
  simp only [twoBodySmoothApprox, twoBodyFeatureRep]
  split_ifs with hD_pos
  · have hdiff : p.2.2 * D / (D ^ 2 + ε) - p.2.2 / D =
        -(p.2.2 * ε / (D * (D ^ 2 + ε))) := by
      have hD_ne : D ≠ 0 := hD_pos.ne'
      have hden_ne : D ^ 2 + ε ≠ 0 := by positivity
      field_simp [hD_ne, hden_ne]
      ring
    have hrpow : D ^ ((3 : ℝ) / 2) = Real.sqrt D * D := by
      have h32 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
      rw [h32, Real.rpow_add hD_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [hrpow] at hη
    have habs_eq : |p.2.2 * D / (D ^ 2 + ε) - p.2.2 / D| =
        |p.2.2| * ε / (D * (D ^ 2 + ε)) := by
      rw [hdiff, abs_neg, abs_div, abs_mul, abs_of_pos hε,
        abs_of_pos (mul_pos hD_pos (by positivity))]
    have hstep1 : |p.2.2| * ε / (D * (D ^ 2 + ε)) ≤
        2 * Real.sqrt D * ε / (D ^ 2 + ε) := by
      rw [div_le_div_iff₀ (mul_pos hD_pos (by positivity)) (by positivity)]
      have hmul : |p.2.2| * ε * (D ^ 2 + ε) ≤ 2 * Real.sqrt D * D * ε * (D ^ 2 + ε) := by
        have h1 : |p.2.2| ≤ 2 * Real.sqrt D * D := by linarith
        gcongr
      linarith
    set q := ε ^ ((1 : ℝ) / 4)
    have hq_pos : 0 < q := Real.rpow_pos_of_pos hε _
    have hq4 : q ^ 4 = ε := by
      simp only [q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
      norm_num
    set s := Real.sqrt D
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hD_pos
    have hs2 : s ^ 2 = D := Real.sq_sqrt hD0
    have hpoly : 0 ≤ q * ((s ^ 2 - q ^ 2) ^ 2 + s ^ 4 + q ^ 2 * (s - q) ^ 2 + q ^ 2 * s ^ 2) := by
      positivity
    have hid : 2 * (q * (s ^ 4 + q ^ 4) - s * q ^ 4) =
        q * ((s ^ 2 - q ^ 2) ^ 2 + s ^ 4 + q ^ 2 * (s - q) ^ 2 + q ^ 2 * s ^ 2) := by
      ring
    have hkey : s * q ^ 4 ≤ q * (s ^ 4 + q ^ 4) := by
      linarith
    have hstep2 : 2 * s * ε / (D ^ 2 + ε) ≤ 2 * q := by
      rw [div_le_iff₀ (by positivity)]
      have hD2 : D ^ 2 = s ^ 4 := by
        calc
          D ^ 2 = (s ^ 2) ^ 2 := by rw [hs2]
          _ = s ^ 4 := by ring
      rw [← hq4, hD2]
      linarith
    exact habs_eq.trans_le (hstep1.trans hstep2)
  · have hD_zero : D = 0 := le_antisymm (not_lt.mp hD_pos) hD0
    have hzero : |p.2.2 * D / (D ^ 2 + ε) - 0| = 0 := by
      simp [hD_zero]
    rw [hzero]
    positivity

end FeatureSpaceRegularity

end Papers.arxiv_2510_11431
