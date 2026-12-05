module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elvin Rada, "Fixed Point Theorems for Kannan and Chatterjea-type Mappings in Probabilistic Cone
Metric Spaces", arXiv:2509.06962, https://arxiv.org/abs/2509.06962v1.
Original paper copyright (c) 2025 Elvin Rada, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2509_06962.Preliminaries

/-!
# Main Fixed Point Theorems in Probabilistic Cone Metric Spaces (`arXiv:2509.06962`)

This module formalizes Section 3 (`Main Results`, Theorems 3.1, 3.2, and 3.3) of Elvin Rada,
*"Fixed Point Theorems for Kannan and Chatterjea-type Mappings in Probabilistic Cone Metric
Spaces"* (`arXiv:2509.06962`):

1. **Theorem 3.1**: `kannan_fixed_point_pcm` and the general-cone form
   `kannan_fixed_point_probConeMetric`: every probabilistic Kannan contraction with parameter
   $\alpha \in (0, 1/2)$ on a nonempty complete probabilistic cone metric space with any continuous
   $t$-norm admits a unique fixed point, and every Picard orbit $\tau$-converges to it. Note that
   nonemptiness `[Nonempty X]` is explicitly required so a starting iterate exists.
2. **Theorem 3.2**: `chatterjea_fixed_point_pcm` and
   `chatterjea_fixed_point_probConeMetric`: repaired with the Hadžić $H$-type hypothesis
   `IsHTypeTNorm T` (necessary because Theorem 3.2 fails on `tNormProd` and `tNormLukasiewicz`; see
   `Papers.arxiv_2509_06962.Counterexamples`).
3. **Theorem 3.3**: `zamfirescu_fixed_point_pcm` and
   `zamfirescu_fixed_point_probConeMetric`: hybrid Banach–Kannan–Chatterjea fixed point theorem,
   likewise repaired with `IsHTypeTNorm T`.
4. **Non-vacuity witnesses (`metricDistFun`, `kannanDiscontinuousMap`, `lpDistFun`)**: joint
   intended-domain witnesses showing `kannan_fixed_point_pcm` applies to discontinuous Kannan
   contractions on `(ℝ, metricDistFun, tNormMin)`, `chatterjea_fixed_point_pcm` and
   `zamfirescu_fixed_point_pcm` apply to `x ↦ -x / 4` on `(ℝ, metricDistFun, tNormMin)`, and
   `(Lp E p μ, lpDistFun p μ, tNormLukasiewicz)` satisfies `IsStdProbConeMetric`.

## Main declarations

- `Papers.arxiv_2509_06962.kannan_fixed_point_pcm`,
  `Papers.arxiv_2509_06962.kannan_fixed_point_probConeMetric`,
  `Papers.arxiv_2509_06962.kannan_tauConvergesTo_iterate`.
- `Papers.arxiv_2509_06962.chatterjea_fixed_point_pcm`,
  `Papers.arxiv_2509_06962.chatterjea_fixed_point_probConeMetric`.
- `Papers.arxiv_2509_06962.zamfirescu_fixed_point_pcm`,
  `Papers.arxiv_2509_06962.zamfirescu_fixed_point_probConeMetric`.
- `Papers.arxiv_2509_06962.isStdProbConeMetric_metricDistFun`,
  `Papers.arxiv_2509_06962.kannanDiscontinuousMap_fixedPt_witness`,
  `Papers.arxiv_2509_06962.chatterjeaQuarterNeg_fixedPt_witness`,
  `Papers.arxiv_2509_06962.isStdProbConeMetric_lpDistFun_lukasiewicz`.

## Source correspondence

- `arXiv:2509.06962` (main compiled TeX source):
  - Section 3.1, Theorem 3.1 (`\label{thm:kannan-pcm}`, lines 185–234):
    `Papers.arxiv_2509_06962.kannan_fixed_point_pcm`,
    `Papers.arxiv_2509_06962.kannan_fixed_point_probConeMetric`,
    `Papers.arxiv_2509_06962.kannan_tauConvergesTo_iterate`.
  - Section 3.2, Theorem 3.2 (`\label{thm:chatterjea-pcm}`, lines 238–270):
    `Papers.arxiv_2509_06962.chatterjea_fixed_point_pcm`,
    `Papers.arxiv_2509_06962.chatterjea_fixed_point_probConeMetric`
    (repaired with `IsHTypeTNorm T`).
  - Section 3.3, Theorem 3.3 (`\label{thm:zamfirescu-pcm}`, lines 274–297):
    `Papers.arxiv_2509_06962.zamfirescu_fixed_point_pcm`,
    `Papers.arxiv_2509_06962.zamfirescu_fixed_point_probConeMetric`
    (repaired with `IsHTypeTNorm T`).

## Formalization notes

See `Papers/arxiv_2509_06962/README.md` (`## Formalization Notes`) for Theorem 3.2 and Theorem
3.3 (counterexample on nonempty complete Menger spaces under $T_{\mathrm{prod}}$ and $T_L$ missing
the $H$-type condition) and proof-constant issues in Section 3.
-/

public section

namespace Papers.arxiv_2509_06962

open PaperLib.ConeMetric PaperLib.ProbabilisticMetric
open scoped ENNReal

/-! ### Theorem 3.1: Probabilistic Kannan Fixed-Point Theorem -/

/-- **Theorem 3.1**: Every probabilistic Kannan contraction `f` on a
nonempty complete probabilistic cone metric space `(X, F, T)` over an arbitrary Banach cone `(E, P)`
with continuous `t`-norm `T` admits a unique fixed point `x* : X`. -/
theorem kannan_fixed_point_probConeMetric {X E : Type*} [Nonempty X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {ι : ℝ → E}
    {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ} (hF : IsProbConeMetric P ι F T)
    (hC : IsComplete F) {α : ℝ} {f : X → X} (hf : IsProbKannanContraction F α f) :
    ∃! p : X, Function.IsFixedPt f p :=
  hf.existsUnique_fixedPt hF.isMengerSpace hF.isContinuousTNorm hC

/-- **Theorem 3.1** specialized to the standard real cone
`(E = ℝ, P = [0, ∞), ι = id)`. -/
theorem kannan_fixed_point_pcm {X : Type*} [Nonempty X] {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsStdProbConeMetric F T) (hC : IsComplete F) {α : ℝ} {f : X → X}
    (hf : IsProbKannanContraction F α f) : ∃! p : X, Function.IsFixedPt f p :=
  kannan_fixed_point_probConeMetric hF hC hf

/-- Along any starting point `x₀ : X`, the Picard iterates of a probabilistic Kannan contraction
$\tau$-converge to its unique fixed point. -/
theorem kannan_tauConvergesTo_iterate {X E : Type*} [Nonempty X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {ι : ℝ → E}
    {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ} (hF : IsProbConeMetric P ι F T)
    (hC : IsComplete F) {α : ℝ} {f : X → X} (hf : IsProbKannanContraction F α f) (x₀ : X) :
    TauConvergesTo F (fun n ↦ f^[n] x₀)
      (hf.fixedPoint hF.isMengerSpace hF.isContinuousTNorm hC) :=
  hf.tauConvergesTo_iterate hF.isMengerSpace hF.isContinuousTNorm hC x₀

/-! ### Theorem 3.2: Repaired Probabilistic Chatterjea Fixed-Point Theorem -/

/-- **Theorem 3.2 (`\label{thm:chatterjea-pcm}`, repaired)**: Every probabilistic Chatterjea
contraction `f` on a nonempty complete probabilistic cone metric space `(X, F, T)` with a continuous
Hadžić `H`-type `t`-norm `T` admits a unique fixed point. Without `IsHTypeTNorm T`, the theorem
fails for `tNormProd` and `tNormLukasiewicz`. -/
theorem chatterjea_fixed_point_probConeMetric {X E : Type*} [Nonempty X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {ι : ℝ → E}
    {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ} (hF : IsProbConeMetric P ι F T)
    (hHT : IsHTypeTNorm T) (hC : IsComplete F) {α : ℝ} {f : X → X}
    (hf : IsProbChatterjeaContraction F α f) : ∃! p : X, Function.IsFixedPt f p :=
  hf.existsUnique_fixedPt hF.isMengerSpace hF.isContinuousTNorm hHT hC

/-- **Theorem 3.2 (`\label{thm:chatterjea-pcm}`, repaired)** specialized to the standard real cone.
-/
theorem chatterjea_fixed_point_pcm {X : Type*} [Nonempty X] {F : X → X → ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} (hF : IsStdProbConeMetric F T) (hHT : IsHTypeTNorm T) (hC : IsComplete F)
    {α : ℝ} {f : X → X} (hf : IsProbChatterjeaContraction F α f) :
    ∃! p : X, Function.IsFixedPt f p :=
  chatterjea_fixed_point_probConeMetric hF hHT hC hf

/-! ### Theorem 3.3: Repaired Probabilistic Zamfirescu Hybrid Fixed-Point Theorem -/

/-- **Theorem 3.3 (`\label{thm:zamfirescu-pcm}`, repaired)**: Every probabilistic Zamfirescu
contraction `f` (satisfying at each pair `(x, y)` and `t > 0` at least one of the Banach `α`,
Kannan `β`, or Chatterjea `γ` inequalities) on a nonempty complete probabilistic cone metric space
`(X, F, T)` with a continuous Hadžić `H`-type `t`-norm `T` admits a unique fixed point. Without
`IsHTypeTNorm T`, the theorem fails for `tNormProd` and `tNormLukasiewicz`. -/
theorem zamfirescu_fixed_point_probConeMetric {X E : Type*} [Nonempty X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {ι : ℝ → E}
    {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ} (hF : IsProbConeMetric P ι F T)
    (hHT : IsHTypeTNorm T) (hC : IsComplete F) {α β γ : ℝ} {f : X → X}
    (hf : IsProbZamfirescuContraction F α β γ f) : ∃! p : X, Function.IsFixedPt f p :=
  hf.existsUnique_fixedPt hF.isMengerSpace hF.isContinuousTNorm hHT hC

/-- **Theorem 3.3 (`\label{thm:zamfirescu-pcm}`, repaired)** specialized to the standard real cone.
-/
theorem zamfirescu_fixed_point_pcm {X : Type*} [Nonempty X] {F : X → X → ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} (hF : IsStdProbConeMetric F T) (hHT : IsHTypeTNorm T) (hC : IsComplete F)
    {α β γ : ℝ} {f : X → X} (hf : IsProbZamfirescuContraction F α β γ f) :
    ∃! p : X, Function.IsFixedPt f p :=
  zamfirescu_fixed_point_probConeMetric hF hHT hC hf

/-! ### Non-Vacuity Witnesses on Metric and $L^p$ Probabilistic Cone Metric Spaces -/

/-- Every metric space `(X, dist)` induces a standard probabilistic cone metric space under
`tNormMin`, which is continuous and of Hadžić `H`-type. -/
theorem isStdProbConeMetric_metricDistFun {X : Type*} [MetricSpace X] :
    IsStdProbConeMetric (metricDistFun : X → X → ℝ → ℝ) tNormMin :=
  isStdProbConeMetric_iff_isMengerSpace.mpr
    ⟨isContinuousTNorm_tNormMin, isMengerSpace_metricDistFun⟩

/-- Non-vacuity witness for `kannan_fixed_point_pcm` and `zamfirescu_fixed_point_pcm`: on
`(ℝ, metricDistFun, tNormMin)`, `kannanDiscontinuousMap` is a discontinuous probabilistic Kannan
contraction whose unique fixed point is `0` (and it is not a probabilistic Banach contraction). -/
theorem kannanDiscontinuousMap_fixedPt_witness :
    (∃! p : ℝ, Function.IsFixedPt kannanDiscontinuousMap p) ∧
      (∀ p : ℝ, Function.IsFixedPt kannanDiscontinuousMap p → p = 0) ∧
      (∀ α : ℝ, ¬ IsProbBanachContraction (metricDistFun : ℝ → ℝ → ℝ → ℝ) α
        kannanDiscontinuousMap) := by
  have hfix : Function.IsFixedPt kannanDiscontinuousMap (0 : ℝ) := by
    simp [Function.IsFixedPt, kannanDiscontinuousMap_apply]
  have huniq : ∃! p : ℝ, Function.IsFixedPt kannanDiscontinuousMap p :=
    kannan_fixed_point_pcm isStdProbConeMetric_metricDistFun
      (isComplete_metricDistFun_iff.mpr inferInstance)
      isProbKannanContraction_kannanDiscontinuousMap
  refine ⟨huniq, fun p hp ↦ ?_, not_isProbBanachContraction_kannanDiscontinuousMap⟩
  exact isProbKannanContraction_kannanDiscontinuousMap.eq_of_isFixedPt isMengerSpace_metricDistFun
    hp hfix

/-- Non-vacuity witness for `chatterjea_fixed_point_pcm` and `zamfirescu_fixed_point_pcm`: on
`(ℝ, metricDistFun, tNormMin)`, the linear map `x ↦ -x / 4` is a probabilistic Chatterjea
contraction with parameter `α = 1 / 3` whose unique fixed point is `0`. -/
theorem chatterjeaQuarterNeg_fixedPt_witness :
    let f : ℝ → ℝ := fun x ↦ -x / 4
    IsProbChatterjeaContraction (metricDistFun : ℝ → ℝ → ℝ → ℝ) (1 / 3) f ∧
      (∃! p : ℝ, Function.IsFixedPt f p) ∧
      (∀ p : ℝ, Function.IsFixedPt f p → p = 0) := by
  intro f
  have hchat : IsProbChatterjeaContraction (metricDistFun : ℝ → ℝ → ℝ → ℝ) (1 / 3) f := by
    refine isProbChatterjeaContraction_iff.mpr ⟨by norm_num, by norm_num, fun x y t ht ↦ ?_⟩
    simp only [metricDistFun_apply, unitStepDist_apply]
    have hdiv : t / (2 * (1 / 3 : ℝ)) = 3 * t / 2 := by ring
    rw [hdiv]
    by_cases hx : dist x (f y) < 3 * t / 2 <;>
      by_cases hy : dist y (f x) < 3 * t / 2
    · have h1 : |x - (-y / 4)| < 3 * t / 2 := by
        rw [Real.dist_eq] at hx
        exact hx
      have h2 : |y - (-x / 4)| < 3 * t / 2 := by
        rw [Real.dist_eq] at hy
        exact hy
      have habs : dist (f x) (f y) < t := by
        rw [Real.dist_eq]
        dsimp only [f]
        have htri : |(x - (-y / 4)) - (y - (-x / 4))| ≤ |x - (-y / 4)| + |y - (-x / 4)| :=
          abs_sub _ _
        have hident : (x - (-y / 4)) - (y - (-x / 4)) = (3 / 4 : ℝ) * (x - y) := by ring
        have hdiff : |-x / 4 - -y / 4| = (1 / 4 : ℝ) * |x - y| := by
          have : -x / 4 - -y / 4 = -(1 / 4 : ℝ) * (x - y) := by ring
          rw [this, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        rw [hident, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)] at htri
        linarith
      simp only [hx, hy, habs, ↓reduceIte, min_self, le_refl]
    · simp only [hx, hy, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [hx, hy, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [hx, hy, ↓reduceIte]; split_ifs <;> norm_num
  have huniq : ∃! p : ℝ, Function.IsFixedPt f p :=
    chatterjea_fixed_point_pcm isStdProbConeMetric_metricDistFun isHTypeTNorm_tNormMin
      (isComplete_metricDistFun_iff.mpr inferInstance) hchat
  refine ⟨hchat, huniq, fun p hp ↦ ?_⟩
  change -p / 4 = p at hp
  linarith

/-- Every `Lp E p μ` over a probability measure `μ` induces a standard probabilistic cone metric
space `(Lp E p μ, lpDistFun p μ, tNormLukasiewicz)`. -/
theorem isStdProbConeMetric_lpDistFun_lukasiewicz {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (p : ℝ≥0∞) (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] :
    IsStdProbConeMetric (lpDistFun p μ : MeasureTheory.Lp E p μ →
      MeasureTheory.Lp E p μ → ℝ → ℝ) tNormLukasiewicz :=
  isStdProbConeMetric_iff_isMengerSpace.mpr
    ⟨isContinuousTNorm_tNormLukasiewicz, isMengerSpace_lpDistFun_lukasiewicz p μ⟩

end Papers.arxiv_2509_06962
