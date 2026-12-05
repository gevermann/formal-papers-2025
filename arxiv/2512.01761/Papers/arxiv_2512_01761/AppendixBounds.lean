module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Solal Martin, Emilie Chouzenoux,
Víctor Elvira, "A novel sequential method for building upper and lower bounds of moments
of distributions", arXiv:2512.01761 (v2), https://arxiv.org/abs/2512.01761. Original paper
copyright (c) 2025-2026 Solal Martin, Emilie Chouzenoux, Víctor Elvira, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2512_01761.Convergence
public import Papers.arxiv_2512_01761.ImportanceSampling
public import Papers.arxiv_2512_01761.MultidimEnvelopes
public import Papers.arxiv_2512_01761.TangentBounds

/-!
# Gaussian Ratio Bounds, Dyadic Rates, and Pointwise Extrema (`arXiv:2512.01761`)

Formalization of Appendix B (`Appendix_bounds_p2q.tex`), Appendix C (`Appendix_useful_lemmas.tex`),
Remark 2 (`04_convergence_proofs.tex`, lines 655–681), and the Section 7.3 ratio range conditions
(`07_multidimensionnal_case.tex`, lines 451–459) of Solal Martin, Emilie Chouzenoux, and Víctor
Elvira, *A novel sequential method for building upper and lower bounds of moments of distributions*
(`arXiv:2512.01761v2`), under standard Lean axioms.

## Main declarations

- **Appendix C (Lemma 8)**: `lipschitzOnWith_ciSup`, `lipschitzOnWith_ciInf`,
  `lipschitzOnWith_finset_sup'`, `lipschitzOnWith_finset_inf'`, `lipschitzWith_ciSup`,
  `lipschitzWith_ciInf`, and witness `lipschitzOnWith_ciSup_ciInf_witness`.
- **Appendix B (Lemma 7)**: `ratioLowerSigma`, `ratioLowerMean`, `ratioLowerScale`,
  `ratioUpperSigma`, `ratioUpperMean`, `ratioUpperScale`, positivity/variance identities,
  `ratioLowerBound_eq_gaussMinorant_sq_div`, `ratioUpperBound_eq_gaussMajorant_sq_div`,
  `integral_ratioLowerBound`, `integral_ratioUpperBound`,
  `ratioLowerBound_le_div_gaussDensity_le_ratioUpperBound`,
  `integrable_mul_unnormLogDensity_sq_div_gaussDensity`, and `ratioBounds_bayesianLogistic_witness`.
- **Remark 2 (Dyadic `O(2^{-n})` rate)**: `compactNetRadius`, `dyadicGridIcc`,
  `ambientDyadicGrid`, `remark2_dyadic_geometric_rate_of_lipschitzOnWith`,
  `remark2_dyadic_geometric_rate_pos_neg_abs_of_lipschitzOnWith`, `remark2_dyadicGridIcc_rate`,
  `remark2_dyadicGridIcc_monomialFun_rate`, `remark2_ambientDyadicGrid_and_dyadicTangencySeq_rate`,
  and `remark2_dyadic_bayesianLogistic_witness`.
- **Section 7.3 (Multivariate ratio bounds and `(0, θ/2)` refutations)**:
  `multidimRatioLowerSigma`, `multidimRatioLowerCov`, `multidimRatioLowerMean`,
  `multidimRatioLowerScale`, `multidimRatioUpperSigma`, `multidimRatioUpperCov`,
  `multidimRatioUpperMean`, `multidimRatioUpperScale`,
  `multidimRatioLowerBound_le_div_gaussian_le_multidimRatioUpperBound`,
  `integrable_mul_multidimUnnormLogDensity_sq_div_gaussian`,
  `not_printed_2d_ratio_range_at_paper_params`, `not_ratio_integrable_of_printed_range_1d`,
  `not_ratio_integrable_of_printed_range_2d`, `bayesianLogistic2D_ratio_bounds`, and
  `bayesianLogistic2D_ratio_witness`.

## Source correspondence

- Appendix B (`Appendix_bounds_p2q.tex:1-286`): Lemma 7 (`\ref{lem:bounds_p2_over_q}`,
  `\eqref{eq:boundp2q}`).
- Appendix C (`Appendix_useful_lemmas.tex:1-57`): Lemma 8 (`\ref{lemm:max_min_lip_function}`).
- Section 4.2 (`04_convergence_proofs.tex:655-681`): Remark 2.
- Section 7.3 (`07_multidimensionnal_case.tex:451-459`): 2D Bayesian logistic ratio range;
  printed `(0, θ/2)` is false at the paper's `s₁ = s₂ = 6/5, θ = 2` and insufficient for
  `p² / q` integrability, so the sharp condition `(0, 2θ²)` is formalized alongside the refutations.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_01761

open Set
open scoped NNReal

/-! ### Appendix C: Pointwise Extrema Preserve a Common Lipschitz Constant (Lemma 8) -/
section LipschitzExtrema

/-- **Lemma 8**: pointwise supremum of a uniformly
`L`-Lipschitz family on `E` (bounded above at every point of `E`) is `L`-Lipschitz on `E`. -/
theorem lipschitzOnWith_ciSup {α ι : Type*} [PseudoMetricSpace α] [Nonempty ι]
    {f : ι → α → ℝ} {E : Set α} {L : ℝ≥0} (hlip : ∀ i, LipschitzOnWith L (f i) E)
    (hbdd : ∀ x ∈ E, BddAbove (Set.range fun i ↦ f i x)) :
    LipschitzOnWith L (fun x ↦ ⨆ i, f i x) E := by
  rw [LipschitzOnWith.iff_le_add_mul]; intro x hx y hy
  refine ciSup_le fun i ↦ ?_; linarith [(hlip i).le_add_mul hx hy, le_ciSup (hbdd y hy) i]

/-- Pointwise infimum of a uniformly `L`-Lipschitz family on `E` is `L`-Lipschitz on `E`. -/
theorem lipschitzOnWith_ciInf {α ι : Type*} [PseudoMetricSpace α] [Nonempty ι]
    {f : ι → α → ℝ} {E : Set α} {L : ℝ≥0} (hlip : ∀ i, LipschitzOnWith L (f i) E)
    (hbdd : ∀ x ∈ E, BddBelow (Set.range fun i ↦ f i x)) :
    LipschitzOnWith L (fun x ↦ ⨅ i, f i x) E := by
  rw [LipschitzOnWith.iff_le_add_mul]; intro x hx y hy; rw [← sub_le_iff_le_add]
  refine le_ciInf fun i ↦ ?_; rw [sub_le_iff_le_add]
  exact (ciInf_le (hbdd x hx) i).trans ((hlip i).le_add_mul hx hy)

/-- Global `LipschitzWith` specialization of `lipschitzOnWith_ciSup`. -/
theorem lipschitzWith_ciSup {α ι : Type*} [PseudoMetricSpace α] [Nonempty ι]
    {f : ι → α → ℝ} {L : ℝ≥0} (hlip : ∀ i, LipschitzWith L (f i))
    (hbdd : ∀ x : α, BddAbove (Set.range fun i ↦ f i x)) :
    LipschitzWith L (fun x ↦ ⨆ i, f i x) :=
  lipschitzOnWith_univ.mp
    (lipschitzOnWith_ciSup (fun i ↦ (hlip i).lipschitzOnWith) fun x _ ↦ hbdd x)

/-- Global `LipschitzWith` specialization of `lipschitzOnWith_ciInf`. -/
theorem lipschitzWith_ciInf {α ι : Type*} [PseudoMetricSpace α] [Nonempty ι]
    {f : ι → α → ℝ} {L : ℝ≥0} (hlip : ∀ i, LipschitzWith L (f i))
    (hbdd : ∀ x : α, BddBelow (Set.range fun i ↦ f i x)) :
    LipschitzWith L (fun x ↦ ⨅ i, f i x) :=
  lipschitzOnWith_univ.mp
    (lipschitzOnWith_ciInf (fun i ↦ (hlip i).lipschitzOnWith) fun x _ ↦ hbdd x)

/-- Finite-index supremum corollary: `x ↦ T.sup' hT (fun i ↦ f i x)` is `L`-Lipschitz on `E`. -/
theorem lipschitzOnWith_finset_sup' {α ι : Type*} [PseudoMetricSpace α]
    {f : ι → α → ℝ} {E : Set α} {L : ℝ≥0} (T : Finset ι) (hT : T.Nonempty)
    (hlip : ∀ i ∈ T, LipschitzOnWith L (f i) E) :
    LipschitzOnWith L (fun x ↦ T.sup' hT (fun i ↦ f i x)) E := by
  have : Nonempty T := hT.to_subtype
  rw [show (fun x ↦ T.sup' hT (fun i ↦ f i x)) = fun x ↦ ⨆ i : T, f i.1 x from funext fun x ↦
    le_antisymm (Finset.sup'_le hT _ fun i hi ↦ le_ciSup (Set.finite_range
      fun j : T ↦ f j.1 x).bddAbove (⟨i, hi⟩ : T))
      (ciSup_le fun i ↦ Finset.le_sup' (fun j ↦ f j x) i.2)]
  exact lipschitzOnWith_ciSup (fun i ↦ hlip i.1 i.2) fun _ _ ↦ (Set.finite_range _).bddAbove

/-- Finite-index infimum corollary: `x ↦ T.inf' hT (fun i ↦ f i x)` is `L`-Lipschitz on `E`. -/
theorem lipschitzOnWith_finset_inf' {α ι : Type*} [PseudoMetricSpace α]
    {f : ι → α → ℝ} {E : Set α} {L : ℝ≥0} (T : Finset ι) (hT : T.Nonempty)
    (hlip : ∀ i ∈ T, LipschitzOnWith L (f i) E) :
    LipschitzOnWith L (fun x ↦ T.inf' hT (fun i ↦ f i x)) E := by
  have : Nonempty T := hT.to_subtype
  rw [show (fun x ↦ T.inf' hT (fun i ↦ f i x)) = fun x ↦ ⨅ i : T, f i.1 x from funext fun x ↦
    le_antisymm (le_ciInf fun i ↦ Finset.inf'_le (fun j ↦ f j x) i.2) (Finset.le_inf' hT _
      fun i hi ↦ ciInf_le (Set.finite_range fun j : T ↦ f j.1 x).bddBelow (⟨i, hi⟩ : T))]
  exact lipschitzOnWith_ciInf (fun i ↦ hlip i.1 i.2) fun _ _ ↦ (Set.finite_range _).bddBelow

/-- Concrete non-vacuity witness on `ℝ` for `lipschitzOnWith_ciSup` and `lipschitzOnWith_ciInf`
using an infinite non-constant `1`-Lipschitz family on `Set.Icc (-2) 2`. -/
theorem lipschitzOnWith_ciSup_ciInf_witness :
    let E : Set ℝ := Set.Icc (-2) 2
    let f : ℕ → ℝ → ℝ := fun n x ↦ x / ((n : ℝ) + 1)
    (∀ n, LipschitzOnWith 1 (f n) E) ∧ (∀ x ∈ E, BddAbove (Set.range fun n ↦ f n x)) ∧
    (∀ x ∈ E, BddBelow (Set.range fun n ↦ f n x)) ∧
    LipschitzOnWith 1 (fun x ↦ ⨆ n, f n x) E ∧ LipschitzOnWith 1 (fun x ↦ ⨅ n, f n x) E ∧
    (⨆ n, f n 1) ≠ (⨆ n, f n 0) ∧ (⨅ n, f n (-1)) ≠ (⨅ n, f n 0) := by
  intro E f
  have hlip : ∀ n : ℕ, LipschitzOnWith 1 (f n) E := fun n ↦
    LipschitzOnWith.of_le_add_mul 1 fun x _ y _ ↦ by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiff : f n x - f n y ≤ dist x y := by
        dsimp only [f]; rw [← sub_div, Real.dist_eq]
        exact (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans
          ((div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hn1).trans_eq (div_one _))
      simpa only [NNReal.coe_one, one_mul] using sub_le_iff_le_add'.mp hdiff
  have hbddAbove : ∀ x ∈ E, BddAbove (Set.range fun n ↦ f n x) := fun x hx ↦ ⟨2, by
    rintro _ ⟨n, rfl⟩
    exact (div_le_div_of_nonneg_right hx.2 (by positivity)).trans
      ((div_le_div_of_nonneg_left (by norm_num) zero_lt_one
        (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_eq (div_one _))⟩
  have hbddBelow : ∀ x ∈ E, BddBelow (Set.range fun n ↦ f n x) := fun x hx ↦ ⟨-2, by
    rintro _ ⟨n, rfl⟩
    have hdiv : 2 / ((n : ℝ) + 1) ≤ 2 := (div_le_div_of_nonneg_left (by norm_num) zero_lt_one
      (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_eq (div_one _)
    calc (-2 : ℝ) ≤ -(2 / ((n : ℝ) + 1)) := by linarith
      _ = (-2) / ((n : ℝ) + 1) := by ring
      _ ≤ x / ((n : ℝ) + 1) := div_le_div_of_nonneg_right hx.1 (by positivity)⟩
  have hsup1 : (1 : ℝ) ≤ ⨆ n : ℕ, f n 1 := (show (1 : ℝ) = f 0 1 by simp [f]).trans_le
    (le_ciSup (hbddAbove 1 ⟨by norm_num, by norm_num⟩) 0)
  have hinfm1 : (⨅ n : ℕ, f n (-1)) ≤ -1 :=
    (ciInf_le (hbddBelow (-1) ⟨by norm_num, by norm_num⟩) 0).trans (by simp [f])
  exact ⟨hlip, hbddAbove, hbddBelow, lipschitzOnWith_ciSup hlip hbddAbove,
    lipschitzOnWith_ciInf hlip hbddBelow,
    by simp only [f, zero_div, ciSup_const]; exact (lt_of_lt_of_le zero_lt_one hsup1).ne',
    by simp only [f, zero_div, ciInf_const]; exact (lt_of_le_of_lt hinfm1 (by norm_num)).ne⟩

end LipschitzExtrema

/-! ### Appendix B: Gaussian Lower and Upper Bounds on `p(x)^2 / q(x)` -/
section RatioGaussianBounds

/-- Lower ratio standard deviation `\underline{\rho}(t) = (2 / \underline{\sigma}(t)^2 -
1 / \theta^2)^{-1/2}` for the Gaussian minorant of `p(x)^2 / q(x)`. -/
def ratioLowerSigma (β : ℝ → ℝ) (θ t : ℝ) : ℝ :=
  1 / Real.sqrt (2 / minorantSigma β t ^ 2 - 1 / θ ^ 2)

/-- Lower ratio mean `\underline{v}(t) = \underline{\rho}(t)^2 (2 \underline{u}(t) /
\underline{\sigma}(t)^2 - \mu / \theta^2)` for the Gaussian minorant of `p(x)^2 / q(x)`. -/
def ratioLowerMean (φ β : ℝ → ℝ) (μ θ t : ℝ) : ℝ :=
  ratioLowerSigma β θ t ^ 2 * (2 * minorantMean φ β t / minorantSigma β t ^ 2 - μ / θ ^ 2)

/-- Lower ratio scale `\underline{D}(t)` for the Gaussian minorant of `p(x)^2 / q(x)`. -/
def ratioLowerScale (φ β : ℝ → ℝ) (μ θ t : ℝ) : ℝ :=
  minorantScale φ β t ^ 2 * (ratioLowerSigma β θ t / minorantSigma β t ^ 2) * θ *
    Real.exp (-(minorantMean φ β t ^ 2 / minorantSigma β t ^ 2) + μ ^ 2 / (2 * θ ^ 2) +
      ratioLowerMean φ β μ θ t ^ 2 / (2 * ratioLowerSigma β θ t ^ 2))

/-- Upper ratio standard deviation `\overline{\rho}(t) = (2 / \overline{\sigma}(t)^2 -
1 / \theta^2)^{-1/2}` for the Gaussian majorant of `p(x)^2 / q(x)`. -/
def ratioUpperSigma (ν : ℝ → ℝ) (θ t : ℝ) : ℝ :=
  1 / Real.sqrt (2 / majorantSigma ν t ^ 2 - 1 / θ ^ 2)

/-- Upper ratio mean `\overline{v}(t) = \overline{\rho}(t)^2 (2 \overline{u}(t) /
\overline{\sigma}(t)^2 - \mu / \theta^2)` for the Gaussian majorant of `p(x)^2 / q(x)`. -/
def ratioUpperMean (φ ν : ℝ → ℝ) (μ θ t : ℝ) : ℝ :=
  ratioUpperSigma ν θ t ^ 2 * (2 * majorantMean φ ν t / majorantSigma ν t ^ 2 - μ / θ ^ 2)

/-- Upper ratio scale `\overline{D}(t)` for the Gaussian majorant of `p(x)^2 / q(x)`. -/
def ratioUpperScale (φ ν : ℝ → ℝ) (μ θ t : ℝ) : ℝ :=
  majorantScale φ ν t ^ 2 * (ratioUpperSigma ν θ t / majorantSigma ν t ^ 2) * θ *
    Real.exp (-(majorantMean φ ν t ^ 2 / majorantSigma ν t ^ 2) + μ ^ 2 / (2 * θ ^ 2) +
      ratioUpperMean φ ν μ θ t ^ 2 / (2 * ratioUpperSigma ν θ t ^ 2))

private lemma two_div_sq_sub_one_div_sq_pos {σ θ : ℝ} (hσ : 0 < σ) (hθ : 0 < θ)
    (h_lt : σ ^ 2 < 2 * θ ^ 2) : 0 < 2 / σ ^ 2 - 1 / θ ^ 2 := by
  have hnum : 0 < 2 * θ ^ 2 - σ ^ 2 := sub_pos.mpr h_lt
  rw [show 2 / σ ^ 2 - 1 / θ ^ 2 = (2 * θ ^ 2 - σ ^ 2) / (σ ^ 2 * θ ^ 2) by
    field_simp [hσ.ne', hθ.ne']]; positivity

/-- Positivity of `ratioLowerSigma β θ t` under `minorantSigma β t ^ 2 < 2 * θ ^ 2`. -/
theorem ratioLowerSigma_pos {β : ℝ → ℝ} {θ t : ℝ} (hβt : 0 < β t) (hθ : 0 < θ)
    (h_lt : minorantSigma β t ^ 2 < 2 * θ ^ 2) : 0 < ratioLowerSigma β θ t := by
  have := two_div_sq_sub_one_div_sq_pos (minorantSigma_pos hβt) hθ h_lt
  rw [ratioLowerSigma]; positivity

/-- Variance identity `ratioLowerSigma β θ t ^ 2 = (2 / minorantSigma β t ^ 2 - 1 / θ ^ 2)⁻¹`. -/
theorem ratioLowerSigma_sq {β : ℝ → ℝ} {θ t : ℝ} (hβt : 0 < β t) (hθ : 0 < θ)
    (h_lt : minorantSigma β t ^ 2 < 2 * θ ^ 2) :
    ratioLowerSigma β θ t ^ 2 = (2 / minorantSigma β t ^ 2 - 1 / θ ^ 2)⁻¹ := by
  have hpos := two_div_sq_sub_one_div_sq_pos (minorantSigma_pos hβt) hθ h_lt
  rw [ratioLowerSigma, one_div, inv_pow, Real.sq_sqrt hpos.le]

/-- Precision-weighted mean identity for `ratioLowerMean`. -/
theorem ratioLowerMean_div_ratioLowerSigma_sq (φ : ℝ → ℝ) {β : ℝ → ℝ} {μ θ t : ℝ}
    (hβt : 0 < β t) (hθ : 0 < θ) (h_lt : minorantSigma β t ^ 2 < 2 * θ ^ 2) :
    ratioLowerMean φ β μ θ t / ratioLowerSigma β θ t ^ 2 =
      2 * minorantMean φ β t / minorantSigma β t ^ 2 - μ / θ ^ 2 := by
  rw [ratioLowerMean, mul_div_cancel_left₀ _ (sq_pos_of_pos (ratioLowerSigma_pos hβt hθ h_lt)).ne']

/-- Positivity of `ratioLowerScale φ β μ θ t`. -/
theorem ratioLowerScale_pos (φ : ℝ → ℝ) {β : ℝ → ℝ} {μ θ t : ℝ} (hβt : 0 < β t) (hθ : 0 < θ)
    (h_lt : minorantSigma β t ^ 2 < 2 * θ ^ 2) : 0 < ratioLowerScale φ β μ θ t := by
  have hC := minorantScale_pos φ hβt; have hσ := minorantSigma_pos hβt
  have hρ := ratioLowerSigma_pos hβt hθ h_lt; rw [ratioLowerScale]; positivity

/-- Positivity of `ratioUpperSigma ν θ t`. -/
theorem ratioUpperSigma_pos {ν : ℝ → ℝ} {θ t : ℝ} (hνt : 0 < ν t) (hθ : 0 < θ)
    (h_lt : majorantSigma ν t ^ 2 < 2 * θ ^ 2) : 0 < ratioUpperSigma ν θ t := by
  have := two_div_sq_sub_one_div_sq_pos (majorantSigma_pos hνt) hθ h_lt
  rw [ratioUpperSigma]; positivity

/-- Variance identity `ratioUpperSigma ν θ t ^ 2 = (2 / majorantSigma ν t ^ 2 - 1 / θ ^ 2)⁻¹`. -/
theorem ratioUpperSigma_sq {ν : ℝ → ℝ} {θ t : ℝ} (hνt : 0 < ν t) (hθ : 0 < θ)
    (h_lt : majorantSigma ν t ^ 2 < 2 * θ ^ 2) :
    ratioUpperSigma ν θ t ^ 2 = (2 / majorantSigma ν t ^ 2 - 1 / θ ^ 2)⁻¹ := by
  have hpos := two_div_sq_sub_one_div_sq_pos (majorantSigma_pos hνt) hθ h_lt
  rw [ratioUpperSigma, one_div, inv_pow, Real.sq_sqrt hpos.le]

/-- Precision-weighted mean identity for `ratioUpperMean`. -/
theorem ratioUpperMean_div_ratioUpperSigma_sq (φ : ℝ → ℝ) {ν : ℝ → ℝ} {μ θ t : ℝ}
    (hνt : 0 < ν t) (hθ : 0 < θ) (h_lt : majorantSigma ν t ^ 2 < 2 * θ ^ 2) :
    ratioUpperMean φ ν μ θ t / ratioUpperSigma ν θ t ^ 2 =
      2 * majorantMean φ ν t / majorantSigma ν t ^ 2 - μ / θ ^ 2 := by
  rw [ratioUpperMean, mul_div_cancel_left₀ _ (sq_pos_of_pos (ratioUpperSigma_pos hνt hθ h_lt)).ne']

/-- Positivity of `ratioUpperScale φ ν μ θ t`. -/
theorem ratioUpperScale_pos (φ : ℝ → ℝ) {ν : ℝ → ℝ} {μ θ t : ℝ} (hνt : 0 < ν t) (hθ : 0 < θ)
    (h_lt : majorantSigma ν t ^ 2 < 2 * θ ^ 2) : 0 < ratioUpperScale φ ν μ θ t := by
  have hC := majorantScale_pos φ hνt; have hσ := majorantSigma_pos hνt
  have hρ := ratioUpperSigma_pos hνt hθ h_lt; rw [ratioUpperScale]; positivity

private lemma ratioGaussian_eq_sq_div {C u σ μ θ x : ℝ} (hσ : 0 < σ) (hθ : 0 < θ)
    (h_lt : σ ^ 2 < 2 * θ ^ 2) :
    let ρ : ℝ := 1 / Real.sqrt (2 / σ ^ 2 - 1 / θ ^ 2)
    let v : ℝ := ρ ^ 2 * (2 * u / σ ^ 2 - μ / θ ^ 2)
    let D : ℝ := C ^ 2 * (ρ / σ ^ 2) * θ *
      Real.exp (-(u ^ 2 / σ ^ 2) + μ ^ 2 / (2 * θ ^ 2) + v ^ 2 / (2 * ρ ^ 2))
    D * gaussDensity v ρ x = (C * gaussDensity u σ x) ^ 2 / gaussDensity μ θ x := by
  intro ρ v D
  have hinv_pos : 0 < 2 / σ ^ 2 - 1 / θ ^ 2 := two_div_sq_sub_one_div_sq_pos hσ hθ h_lt
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ_inv_sq : (ρ ^ 2)⁻¹ = 2 / σ ^ 2 - 1 / θ ^ 2 := by
    dsimp only [ρ]; rw [one_div, inv_pow, Real.sq_sqrt hinv_pos.le, inv_inv]
  have hpi := Real.pi_pos; let s2π : ℝ := Real.sqrt (2 * Real.pi)
  have hs2π_pos : 0 < s2π := by dsimp only [s2π]; positivity
  have hs2π_sq : s2π ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hsqrt_θ : Real.sqrt (2 * Real.pi * θ ^ 2) = s2π * θ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hθ.le]
  have hexp_arg : -(u ^ 2 / σ ^ 2) + μ ^ 2 / (2 * θ ^ 2) + v ^ 2 / (2 * ρ ^ 2) +
      -(x - v) ^ 2 / (2 * ρ ^ 2) = -(x - u) ^ 2 / (2 * σ ^ 2) + -(x - u) ^ 2 / (2 * σ ^ 2) -
      -(x - μ) ^ 2 / (2 * θ ^ 2) := by
    have hv_div : v / ρ ^ 2 = 2 * u / σ ^ 2 - μ / θ ^ 2 := by
      dsimp only [v]; field_simp [hρ_pos.ne']
    have hsplit : v ^ 2 / (2 * ρ ^ 2) + -(x - v) ^ 2 / (2 * ρ ^ 2) =
        x * (v / ρ ^ 2) - x ^ 2 / 2 * (ρ ^ 2)⁻¹ := by field_simp [hρ_pos.ne']; ring
    rw [add_assoc, hsplit, hv_div, hρ_inv_sq]; field_simp [hσ.ne', hθ.ne']; ring
  have hlhs : D * gaussDensity v ρ x = (C ^ 2 * (ρ / σ ^ 2) * θ * (s2π * ρ)⁻¹) * Real.exp
      (-(u ^ 2 / σ ^ 2) + μ ^ 2 / (2 * θ ^ 2) + v ^ 2 / (2 * ρ ^ 2) +
        -(x - v) ^ 2 / (2 * ρ ^ 2)) := by
    rw [gaussDensity_apply, Real.sqrt_mul (by positivity), Real.sqrt_sq hρ_pos.le]; dsimp only [D]
    rw [Real.exp_add (-(u ^ 2 / σ ^ 2) + μ ^ 2 / (2 * θ ^ 2) + v ^ 2 / (2 * ρ ^ 2))]; ring
  have hrhs : (C * gaussDensity u σ x) ^ 2 / gaussDensity μ θ x = (C ^ 2 * (s2π ^ 2 * σ ^ 2)⁻¹ *
      (s2π * θ)) * Real.exp (-(x - u) ^ 2 / (2 * σ ^ 2) + -(x - u) ^ 2 / (2 * σ ^ 2) -
        -(x - μ) ^ 2 / (2 * θ ^ 2)) := by
    rw [gaussDensity_apply, gaussDensity_apply, hsqrt_θ, mul_pow, mul_pow, inv_pow,
      Real.sq_sqrt (by positivity), ← hs2π_sq, Real.exp_sub, Real.exp_add]
    have hne1 : s2π * θ ≠ 0 := mul_ne_zero hs2π_pos.ne' hθ.ne'
    have hne2 : Real.exp (-(x - μ) ^ 2 / (2 * θ ^ 2)) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  have hpref : C ^ 2 * (ρ / σ ^ 2) * θ * (s2π * ρ)⁻¹ = C ^ 2 * (s2π ^ 2 * σ ^ 2)⁻¹ * (s2π * θ) := by
    field_simp [hσ.ne', hθ.ne', hρ_pos.ne', hs2π_pos.ne']
  rw [hlhs, hrhs, hpref, hexp_arg]

/-- Lower Gaussian ratio identity for `gaussMinorant φ β t x ^ 2 / gaussDensity μ θ x`. -/
theorem ratioLowerBound_eq_gaussMinorant_sq_div (φ : ℝ → ℝ) {β : ℝ → ℝ} {μ θ t x : ℝ}
    (hβt : 0 < β t) (hθ : 0 < θ) (h_lt : minorantSigma β t ^ 2 < 2 * θ ^ 2) :
    ratioLowerScale φ β μ θ t * gaussDensity (ratioLowerMean φ β μ θ t) (ratioLowerSigma β θ t) x =
      gaussMinorant φ β t x ^ 2 / gaussDensity μ θ x := by
  rw [ratioLowerScale, ratioLowerMean, ratioLowerSigma, gaussMinorant_apply]
  exact ratioGaussian_eq_sq_div (minorantSigma_pos hβt) hθ h_lt

/-- Upper Gaussian ratio identity for `gaussMajorant φ ν t x ^ 2 / gaussDensity μ θ x`. -/
theorem ratioUpperBound_eq_gaussMajorant_sq_div (φ : ℝ → ℝ) {ν : ℝ → ℝ} {μ θ t x : ℝ}
    (hνt : 0 < ν t) (hθ : 0 < θ) (h_lt : majorantSigma ν t ^ 2 < 2 * θ ^ 2) :
    ratioUpperScale φ ν μ θ t * gaussDensity (ratioUpperMean φ ν μ θ t) (ratioUpperSigma ν θ t) x =
      gaussMajorant φ ν t x ^ 2 / gaussDensity μ θ x := by
  rw [ratioUpperScale, ratioUpperMean, ratioUpperSigma, gaussMajorant_apply]
  exact ratioGaussian_eq_sq_div (majorantSigma_pos hνt) hθ h_lt

/-- **Lemma 7** (`\label{lem:bounds_p2_over_q}`, `\eqref{eq:boundp2q}`):
Gaussian ratio envelopes bracket `unnormLogDensity φ x ^ 2 / gaussDensity μ θ x` on `ℝ × ℝ`
whenever `minorantSigma β t ^ 2 < 2 * θ ^ 2` and `majorantSigma ν t ^ 2 < 2 * θ ^ 2`. -/
theorem ratioLowerBound_le_div_gaussDensity_le_ratioUpperBound {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν) {μ θ : ℝ} (hθ : 0 < θ)
    (h_range : ∀ t : ℝ, minorantSigma β t ^ 2 < 2 * θ ^ 2 ∧ majorantSigma ν t ^ 2 < 2 * θ ^ 2)
    (t x : ℝ) :
    ratioLowerScale φ β μ θ t *
        gaussDensity (ratioLowerMean φ β μ θ t) (ratioLowerSigma β θ t) x ≤
      unnormLogDensity φ x ^ 2 / gaussDensity μ θ x ∧
    unnormLogDensity φ x ^ 2 / gaussDensity μ θ x ≤
      ratioUpperScale φ ν μ θ t *
        gaussDensity (ratioUpperMean φ ν μ θ t) (ratioUpperSigma ν θ t) x := by
  obtain ⟨h_lo_lt, h_hi_lt⟩ := h_range t
  have hq_nn : 0 ≤ gaussDensity μ θ x := (gaussDensity_pos hθ μ x).le
  rw [ratioLowerBound_eq_gaussMinorant_sq_div φ (hβ.2.1 t) hθ h_lo_lt,
    ratioUpperBound_eq_gaussMajorant_sq_div φ (hν.2.1 t) hθ h_hi_lt]
  exact ⟨div_le_div_of_nonneg_right (pow_le_pow_left₀ (gaussMinorant_nonneg φ β t x)
      (gaussMinorant_le_unnormLogDensity hβ t x) 2) hq_nn,
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (unnormLogDensity_nonneg φ x)
      (unnormLogDensity_le_gaussMajorant hν t x) 2) hq_nn⟩

/-- Sharpness at `x = t` for the lower ratio envelope. -/
theorem ratioLowerBound_self (φ : ℝ → ℝ) {β : ℝ → ℝ} {μ θ t : ℝ} (hβt : 0 < β t)
    (hθ : 0 < θ) (h_lt : minorantSigma β t ^ 2 < 2 * θ ^ 2) :
    ratioLowerScale φ β μ θ t * gaussDensity (ratioLowerMean φ β μ θ t) (ratioLowerSigma β θ t) t =
      unnormLogDensity φ t ^ 2 / gaussDensity μ θ t := by
  rw [ratioLowerBound_eq_gaussMinorant_sq_div φ hβt hθ h_lt, gaussMinorant_self φ hβt]

/-- Sharpness at `x = t` for the upper ratio envelope. -/
theorem ratioUpperBound_self (φ : ℝ → ℝ) {ν : ℝ → ℝ} {μ θ t : ℝ} (hνt : 0 < ν t)
    (hθ : 0 < θ) (h_lt : majorantSigma ν t ^ 2 < 2 * θ ^ 2) :
    ratioUpperScale φ ν μ θ t * gaussDensity (ratioUpperMean φ ν μ θ t) (ratioUpperSigma ν θ t) t =
      unnormLogDensity φ t ^ 2 / gaussDensity μ θ t := by
  rw [ratioUpperBound_eq_gaussMajorant_sq_div φ hνt hθ h_lt, gaussMajorant_self φ hνt]

/-- Lebesgue integral of the lower Gaussian ratio envelope equals `ratioLowerScale φ β μ θ t`. -/
theorem integral_ratioLowerBound (φ : ℝ → ℝ) {β : ℝ → ℝ} {μ θ t : ℝ} (hβt : 0 < β t)
    (hθ : 0 < θ) (h_lt : minorantSigma β t ^ 2 < 2 * θ ^ 2) :
    ∫ x : ℝ, ratioLowerScale φ β μ θ t *
        gaussDensity (ratioLowerMean φ β μ θ t) (ratioLowerSigma β θ t) x =
      ratioLowerScale φ β μ θ t := by
  rw [MeasureTheory.integral_const_mul,
    integral_gaussDensity_eq_one (ratioLowerSigma_pos hβt hθ h_lt),
    mul_one]

/-- Lebesgue integral of the upper Gaussian ratio envelope equals `ratioUpperScale φ ν μ θ t`. -/
theorem integral_ratioUpperBound (φ : ℝ → ℝ) {ν : ℝ → ℝ} {μ θ t : ℝ} (hνt : 0 < ν t)
    (hθ : 0 < θ) (h_lt : majorantSigma ν t ^ 2 < 2 * θ ^ 2) :
    ∫ x : ℝ, ratioUpperScale φ ν μ θ t *
        gaussDensity (ratioUpperMean φ ν μ θ t) (ratioUpperSigma ν θ t) x =
      ratioUpperScale φ ν μ θ t := by
  rw [MeasureTheory.integral_const_mul, integral_gaussDensity_eq_one
    (ratioUpperSigma_pos hνt hθ h_lt), mul_one]

/-- Automatic integrability of `f x * (unnormLogDensity φ x ^ 2 / gaussDensity μ θ x)` for
polynomially bounded `f` when `majorantSigma ν t₀ ^ 2 < 2 * θ ^ 2` at some `t₀ : ℝ`. -/
theorem integrable_mul_unnormLogDensity_sq_div_gaussDensity {φ ν : ℝ → ℝ}
    (hν : HasMinorantCurvature φ ν) {μ θ : ℝ} (hθ : 0 < θ)
    (h_lt : ∃ t₀ : ℝ, majorantSigma ν t₀ ^ 2 < 2 * θ ^ 2) {f : ℝ → ℝ}
    (hf : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume) {C : ℝ} {k : ℕ}
    (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    MeasureTheory.Integrable
      (fun x : ℝ ↦ f x * (unnormLogDensity φ x ^ 2 / gaussDensity μ θ x)) := by
  obtain ⟨t₀, ht₀⟩ := h_lt
  have hdom := (integrable_mul_gaussDensity_of_abs_le (ratioUpperSigma_pos (hν.2.1 t₀) hθ ht₀)
    (ratioUpperMean φ ν μ θ t₀) (continuous_abs.comp_aestronglyMeasurable hf)
    fun x ↦ by simpa only [abs_abs] using hbound x).const_mul (ratioUpperScale φ ν μ θ t₀)
  have hpi_cont : Continuous (unnormLogDensity φ) := by
    rw [unnormLogDensity_def]; exact Real.continuous_exp.comp hν.1.continuous.neg
  refine hdom.mono' (hf.mul (((hpi_cont.pow 2).div (continuous_gaussDensity μ θ)
      fun x ↦ (gaussDensity_pos hθ μ x).ne').aestronglyMeasurable))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hq_pos : 0 < gaussDensity μ θ x := gaussDensity_pos hθ μ x
  have hratio_le : unnormLogDensity φ x ^ 2 / gaussDensity μ θ x ≤ ratioUpperScale φ ν μ θ t₀ *
      gaussDensity (ratioUpperMean φ ν μ θ t₀) (ratioUpperSigma ν θ t₀) x := by
    rw [ratioUpperBound_eq_gaussMajorant_sq_div φ (hν.2.1 t₀) hθ ht₀]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (unnormLogDensity_nonneg φ x)
      (unnormLogDensity_le_gaussMajorant hν t₀ x) 2) hq_pos.le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hq_pos.le)]
  exact (mul_le_mul_of_nonneg_left hratio_le (abs_nonneg _)).trans_eq (mul_left_comm _ _ _)

/-- Non-degenerate witness instantiating Lemma 7 on `bayesianLogisticPotential` (`A = 1`,
`s = 6 / 5`, `J = 2`, `y = ![1, -1]`, `w = ![1, 2]`, `μ = 2`, `θ = 3 / 2`). -/
theorem ratioBounds_bayesianLogistic_witness :
    let y : Fin 2 → ℝ := ![1, -1]; let w : Fin 2 → ℝ := ![1, 2]
    let φ := bayesianLogisticPotential 1 (6 / 5) y w
    let β := bayesianLogisticBeta (6 / 5) y w; let ν := bayesianLogisticNu (6 / 5)
    let p := bayesianLogisticDensity 1 (6 / 5) y w; let μ : ℝ := 2; let θ : ℝ := 3 / 2
    HasMajorantCurvature φ β ∧ HasMinorantCurvature φ ν ∧
    (∀ t : ℝ, minorantSigma β t ^ 2 < 2 * θ ^ 2 ∧ majorantSigma ν t ^ 2 < 2 * θ ^ 2) ∧
    (∀ t : ℝ, 0 < ratioLowerSigma β θ t ∧ 0 < ratioLowerScale φ β μ θ t ∧
      0 < ratioUpperSigma ν θ t ∧ 0 < ratioUpperScale φ ν μ θ t) ∧
    (∀ t x : ℝ,
      ratioLowerScale φ β μ θ t *
          gaussDensity (ratioLowerMean φ β μ θ t) (ratioLowerSigma β θ t) x ≤
        p x ^ 2 / gaussDensity μ θ x ∧ p x ^ 2 / gaussDensity μ θ x ≤
        ratioUpperScale φ ν μ θ t *
          gaussDensity (ratioUpperMean φ ν μ θ t) (ratioUpperSigma ν θ t) x) := by
  intro y w φ β ν p μ θ
  have hs : (0 : ℝ) < 6 / 5 := by norm_num
  have hθ : (0 : ℝ) < θ := by dsimp only [θ]; norm_num
  have hβ := hasMajorantCurvature_bayesianLogisticPotential 1 hs y w
  have hν := hasMinorantCurvature_bayesianLogisticPotential 1 hs y w
  have h_range : ∀ t : ℝ, minorantSigma β t ^ 2 < 2 * θ ^ 2 ∧ majorantSigma ν t ^ 2 < 2 * θ ^ 2 :=
    fun t ↦ by
      have hν_le_β : ν t ≤ β t := by
        dsimp only [β, ν]; rw [bayesianLogisticNu_apply, bayesianLogisticBeta_apply]
        linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
          mul_nonneg (sq_nonneg (y j * w j)) (logisticPsi_pos (y j * w j * t)).le]
      have hmaj_sq : majorantSigma ν t ^ 2 = (6 / 5 : ℝ) ^ 2 := by
        rw [majorantSigma_sq (hν.2.1 t), bayesianLogisticNu_apply, one_div, inv_inv]
      have hmin_le_maj : minorantSigma β t ^ 2 ≤ majorantSigma ν t ^ 2 := by
        rw [minorantSigma_sq (hβ.2.1 t), majorantSigma_sq (hν.2.1 t)]
        exact inv_anti₀ (hν.2.1 t) hν_le_β
      have hlt : (6 / 5 : ℝ) ^ 2 < 2 * θ ^ 2 := by dsimp only [θ]; norm_num
      exact ⟨hmin_le_maj.trans_lt (hmaj_sq ▸ hlt), hmaj_sq ▸ hlt⟩
  refine ⟨hβ, hν, h_range, fun t ↦ ⟨ratioLowerSigma_pos (hβ.2.1 t) hθ (h_range t).1,
      ratioLowerScale_pos φ (hβ.2.1 t) hθ (h_range t).1,
      ratioUpperSigma_pos (hν.2.1 t) hθ (h_range t).2,
      ratioUpperScale_pos φ (hν.2.1 t) hθ (h_range t).2⟩, fun t x ↦ ?_⟩
  simpa only [unnormLogDensity_bayesianLogisticPotential one_pos (6 / 5) y w x] using
    ratioLowerBound_le_div_gaussDensity_le_ratioUpperBound hβ hν (μ := μ) hθ h_range t x

end RatioGaussianBounds

/-! ### Remark 2: Geometric `O(2^{-n})` Dyadic Convergence Rate on Compact Sets -/
section DyadicRemark2

open Filter MeasureTheory Topology
open scoped BigOperators

/-- Covering / net radius `\eta(K, T) = \sup_{x \in K} \inf_{t \in T} |x - t|` from
`\eqref{eq:H-net_thm}` (`04_convergence_proofs.tex:337`). -/
def compactNetRadius (K : Set ℝ) (T : Finset ℝ) (hT : T.Nonempty) : ℝ :=
  sSup ((fun x : ℝ ↦ T.inf' hT (fun t ↦ |x - t|)) '' K)

theorem compactNetRadius_def (K : Set ℝ) (T : Finset ℝ) (hT : T.Nonempty) :
    compactNetRadius K T hT = sSup ((fun x : ℝ ↦ T.inf' hT (fun t ↦ |x - t|)) '' K) := by rfl

/-- Nonnegativity `0 ≤ compactNetRadius K T hT`. -/
theorem compactNetRadius_nonneg (K : Set ℝ) (T : Finset ℝ) (hT : T.Nonempty) :
    0 ≤ compactNetRadius K T hT := by
  rw [compactNetRadius_def]; rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · by_cases hbdd : BddAbove ((fun y : ℝ ↦ T.inf' hT (fun t ↦ |y - t|)) '' K)
    · exact (Finset.le_inf' hT _ fun t _ ↦ abs_nonneg _).trans (le_csSup hbdd ⟨x, hx, rfl⟩)
    · simp [Real.sSup_of_not_bddAbove hbdd]

/-- For compact `K` and nonempty finite `T`, every `x ∈ K` admits `t ∈ T` within
`compactNetRadius K T hT`. -/
theorem exists_mem_abs_sub_le_compactNetRadius {K : Set ℝ} (hK : IsCompact K)
    {T : Finset ℝ} (hT : T.Nonempty) {x : ℝ} (hx : x ∈ K) :
    ∃ t ∈ T, |x - t| ≤ compactNetRadius K T hT := by
  obtain ⟨t, ht, hmin⟩ := Finset.exists_mem_eq_inf' hT (fun s ↦ |x - s|)
  have hcont : Continuous (fun y : ℝ ↦ T.inf' hT (fun s ↦ |y - s|)) :=
    Continuous.finset_inf'_apply hT fun s _ ↦ (continuous_id.sub continuous_const).abs
  exact ⟨t, ht, hmin.symm.trans_le (by
    rw [compactNetRadius_def]
    exact le_csSup (hK.bddAbove_image hcont.continuousOn) ⟨x, hx, rfl⟩)⟩

/-- Upper bound `compactNetRadius K T hT ≤ r` whenever `0 ≤ r` and every `x ∈ K` lies within `r`
of some `t ∈ T`. -/
theorem compactNetRadius_le_of_forall_exists {K : Set ℝ} {T : Finset ℝ} (hT : T.Nonempty)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ x ∈ K, ∃ t ∈ T, |x - t| ≤ r) :
    compactNetRadius K T hT ≤ r := by
  rw [compactNetRadius_def]; rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [hr]
  · refine csSup_le (hKne.image _) fun _ ⟨x, hx, heq⟩ ↦ ?_
    obtain ⟨t, ht, hxt⟩ := h x hx; exact heq ▸ (Finset.inf'_le (fun s ↦ |x - s|) ht).trans hxt

/-- **Remark 2** (`\label{rk:dyadic}`, `04_convergence_proofs.tex:668-671`): if `x ↦ w x *
envelopeGap φ β ν T hT x` is `L_K`-Lipschitz on `K' ⊇ K ∪ T` and `0 ≤ w x` on `K`, then
`sup_{x ∈ K} w(x) h(x; T) ≤ L_K * compactNetRadius K T hT`. -/
theorem mul_envelopeGap_le_mul_compactNetRadius {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {K K' : Set ℝ} (hK : IsCompact K) (hKK' : K ⊆ K') {T : Finset ℝ} (hT : T.Nonempty)
    (hTK' : (T : Set ℝ) ⊆ K') {w : ℝ → ℝ} (hw_nn : ∀ x ∈ K, 0 ≤ w x) {L_K : ℝ≥0}
    (hlip : LipschitzOnWith L_K (fun x ↦ w x * envelopeGap φ β ν T hT x) K') :
    (∀ x ∈ K, w x * envelopeGap φ β ν T hT x ≤ (L_K : ℝ) * compactNetRadius K T hT) ∧
      sSup ((fun x ↦ w x * envelopeGap φ β ν T hT x) '' K) ≤
        (L_K : ℝ) * compactNetRadius K T hT := by
  have hpt : ∀ x ∈ K, w x * envelopeGap φ β ν T hT x ≤ (L_K : ℝ) * compactNetRadius K T hT := by
    intro x hx; obtain ⟨t, ht, hxt⟩ := exists_mem_abs_sub_le_compactNetRadius hK hT hx
    have hdist := hlip.dist_le_mul x (hKK' hx) t (hTK' ht)
    rw [envelopeGap_mem_eq_zero hβ hν hT ht, mul_zero, Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (hw_nn x hx) (envelopeGap_nonneg hβ hν T hT x)), Real.dist_eq] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_left hxt L_K.coe_nonneg)
  refine ⟨hpt, ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [mul_nonneg L_K.coe_nonneg (compactNetRadius_nonneg ∅ T hT)]
  · exact csSup_le (hKne.image _) fun _ ⟨x, hx, heq⟩ ↦ heq ▸ hpt x hx

/-- **Remark 2** (`\label{rk:dyadic}`, `04_convergence_proofs.tex:658-679`): abstract `O(2^{-n})`
geometric rate on compact `K` when `compactNetRadius K (T n) (hT n) ≤ C / 2 ^ n`. -/
theorem remark2_dyadic_geometric_rate_of_lipschitzOnWith {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {K K' : Set ℝ} (hK : IsCompact K) (hKK' : K ⊆ K') {T : ℕ → Finset ℝ}
    (hT : ∀ n : ℕ, (T n).Nonempty) (hTK' : ∀ n : ℕ, (T n : Set ℝ) ⊆ K')
    {w : ℝ → ℝ} (hw_nn : ∀ x ∈ K, 0 ≤ w x) {L_K : ℝ≥0}
    (hlip : ∀ n : ℕ, LipschitzOnWith L_K (fun x ↦ w x * envelopeGap φ β ν (T n) (hT n) x) K')
    {C : ℝ} (hmesh : ∀ n : ℕ, compactNetRadius K (T n) (hT n) ≤ C / (2 : ℝ) ^ n) (n : ℕ) :
    (∀ x ∈ K, w x * envelopeGap φ β ν (T n) (hT n) x ≤ (L_K : ℝ) * C / (2 : ℝ) ^ n) ∧
      sSup ((fun x ↦ w x * envelopeGap φ β ν (T n) (hT n) x) '' K) ≤
        (L_K : ℝ) * C / (2 : ℝ) ^ n ∧
      ∫ x in K, w x * envelopeGap φ β ν (T n) (hT n) x ≤
        (L_K : ℝ) * C * volume.real K / (2 : ℝ) ^ n := by
  obtain ⟨hpt_rad, hsup_rad⟩ :=
    mul_envelopeGap_le_mul_compactNetRadius hβ hν hK hKK' (hT n) (hTK' n) hw_nn (hlip n)
  have hmul : (L_K : ℝ) * compactNetRadius K (T n) (hT n) ≤ (L_K : ℝ) * C / (2 : ℝ) ^ n := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hmesh n) L_K.coe_nonneg
  have hpt : ∀ x ∈ K, w x * envelopeGap φ β ν (T n) (hT n) x ≤ (L_K : ℝ) * C / (2 : ℝ) ^ n :=
    fun x hx ↦ (hpt_rad x hx).trans hmul
  refine ⟨hpt, hsup_rad.trans hmul, (setIntegral_mono_on (((hlip n).mono
    hKK').continuousOn.integrableOn_compact hK) (integrableOn_const hK.measure_lt_top.ne)
    hK.measurableSet hpt).trans_eq (by rw [setIntegral_const, smul_eq_mul]; ring)⟩

/-- **Remark 2** (`\label{rk:dyadic}`, `04_convergence_proofs.tex:674-681`): simultaneous
`O(2^{-n})` geometric bounds on compact `K` for `funPosPart f`, `funNegPart f`, and `|f|`. -/
theorem remark2_dyadic_geometric_rate_pos_neg_abs_of_lipschitzOnWith {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {K K' : Set ℝ} (hK : IsCompact K) (hKK' : K ⊆ K') {T : ℕ → Finset ℝ}
    (hT : ∀ n : ℕ, (T n).Nonempty) (hTK' : ∀ n : ℕ, (T n : Set ℝ) ⊆ K')
    {f : ℝ → ℝ} {L_K : ℝ≥0}
    (hlip_pos : ∀ n : ℕ,
      LipschitzOnWith L_K (fun x ↦ funPosPart f x * envelopeGap φ β ν (T n) (hT n) x) K')
    (hlip_neg : ∀ n : ℕ,
      LipschitzOnWith L_K (fun x ↦ funNegPart f x * envelopeGap φ β ν (T n) (hT n) x) K')
    {C : ℝ} (hmesh : ∀ n : ℕ, compactNetRadius K (T n) (hT n) ≤ C / (2 : ℝ) ^ n) (n : ℕ) :
    (∀ x ∈ K, funPosPart f x * envelopeGap φ β ν (T n) (hT n) x ≤ (L_K : ℝ) * C / (2 : ℝ) ^ n) ∧
      (∫ x in K, funPosPart f x * envelopeGap φ β ν (T n) (hT n) x ≤
        (L_K : ℝ) * C * volume.real K / (2 : ℝ) ^ n) ∧
      (∀ x ∈ K, funNegPart f x * envelopeGap φ β ν (T n) (hT n) x ≤ (L_K : ℝ) * C / (2 : ℝ) ^ n) ∧
      (∫ x in K, funNegPart f x * envelopeGap φ β ν (T n) (hT n) x ≤
        (L_K : ℝ) * C * volume.real K / (2 : ℝ) ^ n) ∧
      (∀ x ∈ K, |f x| * envelopeGap φ β ν (T n) (hT n) x ≤ 2 * (L_K : ℝ) * C / (2 : ℝ) ^ n) ∧
      (∫ x in K, |f x| * envelopeGap φ β ν (T n) (hT n) x ≤
        2 * (L_K : ℝ) * C * volume.real K / (2 : ℝ) ^ n) := by
  obtain ⟨hpos_pt, _, hpos_int⟩ := remark2_dyadic_geometric_rate_of_lipschitzOnWith hβ hν hK hKK'
    hT hTK' (fun x _ ↦ funPosPart_nonneg f x) hlip_pos hmesh n
  obtain ⟨hneg_pt, _, hneg_int⟩ := remark2_dyadic_geometric_rate_of_lipschitzOnWith hβ hν hK hKK'
    hT hTK' (fun x _ ↦ funNegPart_nonneg f x) hlip_neg hmesh n
  have habs_pt (x : ℝ) : |f x| * envelopeGap φ β ν (T n) (hT n) x = funPosPart f x *
      envelopeGap φ β ν (T n) (hT n) x + funNegPart f x * envelopeGap φ β ν (T n) (hT n) x := by
    rw [← add_mul, funPosPart_add_funNegPart]
  refine ⟨hpos_pt, hpos_int, hneg_pt, hneg_int, fun x hx ↦ ?_, ?_⟩
  · rw [habs_pt]; exact (add_le_add (hpos_pt x hx) (hneg_pt x hx)).trans_eq (by ring)
  · rw [show (fun x ↦ |f x| * envelopeGap φ β ν (T n) (hT n) x) = _ from funext habs_pt,
      integral_add (((hlip_pos n).mono hKK').continuousOn.integrableOn_compact hK)
        (((hlip_neg n).mono hKK').continuousOn.integrableOn_compact hK)]
    exact (add_le_add hpos_int hneg_int).trans_eq (by ring)

private lemma hasDerivAt_exp_neg_quad (φ_t dφ_t c t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-(φ_t + dφ_t * (y - t) + c / 2 * (y - t) ^ 2)))
      (-(dφ_t + c * (x - t)) * Real.exp (-(φ_t + dφ_t * (x - t) + c / 2 * (x - t) ^ 2))) x :=
  (((((hasDerivAt_id x).sub_const t).const_mul dφ_t |>.const_add φ_t).fun_add
    (((hasDerivAt_id x).sub_const t).pow 2 |>.const_mul (c / 2))).fun_neg.exp).congr_deriv (by
      simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
      ring)

private lemma lipschitzOnWith_of_abs_deriv_le_Icc {g g' : ℝ → ℝ} {a b L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ x : ℝ, HasDerivAt g (g' x) x) (hbd : ∀ x ∈ Set.Icc a b, |g' x| ≤ L) :
    LipschitzOnWith (Real.toNNReal L) g (Set.Icc a b) :=
  (convex_Icc a b).lipschitzOnWith_of_nnNorm_deriv_le (fun x _ ↦ (hg x).differentiableAt)
    fun x hx ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal L hL, (hg x).deriv]
      exact hbd x hx

/-- Uniform Lipschitz and upper bounds on `Set.Icc a b` for `gaussMinorant` and `gaussMajorant`
(`t ∈ S ⊆ Set.Icc a b`) when `β` is bounded above on `S` (`04_convergence_proofs.tex:497-562`). -/
theorem exists_lipschitzOnWith_gauss_Icc {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {a b : ℝ} (hab : a ≤ b) {S : Set ℝ} (hS : S ⊆ Set.Icc a b) (hβ_bdd : BddAbove (β '' S)) :
    ∃ (L_b : ℝ≥0) (M_b : ℝ), 0 ≤ M_b ∧ ∀ t ∈ S,
      LipschitzOnWith L_b (gaussMinorant φ β t) (Set.Icc a b) ∧
        LipschitzOnWith L_b (gaussMajorant φ ν t) (Set.Icc a b) ∧
        ∀ x ∈ Set.Icc a b, gaussMinorant φ β t x ≤ M_b ∧ gaussMajorant φ ν t x ≤ M_b := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨0, 0, le_rfl, fun _ h ↦ False.elim h⟩
  · obtain ⟨B, hB⟩ := hβ_bdd
    have hB_pos : 0 < B := lt_of_lt_of_le (hβ.2.1 t₀) (hB ⟨t₀, ht₀, rfl⟩)
    obtain ⟨M_φ, hM_φ⟩ := isCompact_Icc.bddAbove_image
      (continuous_neg.comp hβ.1.continuous).continuousOn
    obtain ⟨M_d, hM_d⟩ := isCompact_Icc.bddAbove_image
      (continuous_abs.comp (continuous_deriv_of_curvatures hβ hν)).continuousOn
    have hM_d_nn : 0 ≤ M_d := (abs_nonneg (deriv φ a)).trans (hM_d ⟨a, left_mem_Icc.mpr hab, rfl⟩)
    let M_b : ℝ := Real.exp (M_φ + M_d * (b - a)); let L_val : ℝ := (M_d + B * (b - a)) * M_b
    have hL_lin_nn : 0 ≤ M_d + B * (b - a) :=
      add_nonneg hM_d_nn (mul_nonneg hB_pos.le (sub_nonneg.mpr hab))
    refine ⟨Real.toNNReal L_val, M_b, (Real.exp_pos _).le, fun t ht ↦ ?_⟩
    have ht_Icc : t ∈ Set.Icc a b := hS ht
    have hφt : -φ t ≤ M_φ := hM_φ ⟨t, ht_Icc, rfl⟩
    have hdφt : |deriv φ t| ≤ M_d := hM_d ⟨t, ht_Icc, rfl⟩
    have hquad_bd : ∀ c : ℝ, 0 < c → c ≤ B →
        let g : ℝ → ℝ := fun y ↦ Real.exp (-(φ t + deriv φ t * (y - t) + c / 2 * (y - t) ^ 2))
        LipschitzOnWith (Real.toNNReal L_val) g (Set.Icc a b) ∧ ∀ x ∈ Set.Icc a b, g x ≤ M_b := by
      intro c hc hcB g
      have hxt : ∀ x ∈ Set.Icc a b, |x - t| ≤ b - a := fun x hx ↦
        abs_le.mpr ⟨by linarith [hx.1, ht_Icc.2], by linarith [hx.2, ht_Icc.1]⟩
      have hg_bd : ∀ x ∈ Set.Icc a b, g x ≤ M_b := fun x hx ↦ Real.exp_le_exp.mpr (by
        have hsq : 0 ≤ c / 2 * (x - t) ^ 2 :=
          mul_nonneg (div_nonneg hc.le zero_le_two) (sq_nonneg _)
        have hmul : -(deriv φ t * (x - t)) ≤ M_d * (b - a) := (neg_le_abs _).trans
          (by rw [abs_mul]; exact mul_le_mul hdφt (hxt x hx) (abs_nonneg _) hM_d_nn)
        linarith)
      refine ⟨lipschitzOnWith_of_abs_deriv_le_Icc (mul_nonneg hL_lin_nn (Real.exp_pos _).le)
        (fun x ↦ hasDerivAt_exp_neg_quad (φ t) (deriv φ t) c t x) fun x hx ↦ ?_, hg_bd⟩
      rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      have hlin : |deriv φ t + c * (x - t)| ≤ M_d + B * (b - a) := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos hc]
        exact add_le_add hdφt (mul_le_mul hcB (hxt x hx) (abs_nonneg _) hB_pos.le)
      exact mul_le_mul hlin (hg_bd x hx) (Real.exp_pos _).le hL_lin_nn
    have hνleβ : ν t ≤ β t := by linarith [hν.2.2 t (t + 1), hβ.2.2 t (t + 1)]
    obtain ⟨hlip_min, hbd_min⟩ := hquad_bd (β t) (hβ.2.1 t) (hB ⟨t, ht, rfl⟩)
    obtain ⟨hlip_maj, hbd_maj⟩ := hquad_bd (ν t) (hν.2.1 t) (hνleβ.trans (hB ⟨t, ht, rfl⟩))
    rw [← funext (gaussMinorant_eq_exp φ (hβ.2.1 t))] at hlip_min hbd_min
    rw [← funext (gaussMajorant_eq_exp φ (hν.2.1 t))] at hlip_maj hbd_maj
    exact ⟨hlip_min, hlip_maj, fun x hx ↦ ⟨hbd_min x hx, hbd_maj x hx⟩⟩

/-- Combining `exists_lipschitzOnWith_gauss_Icc` with **Lemma 8** (`lipschitzOnWith_finset_sup'`,
`lipschitzOnWith_finset_inf'`): uniform Lipschitz and upper bounds for `envelopeGap`. -/
theorem exists_lipschitzOnWith_envelopeGap_Icc {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {a b : ℝ} (hab : a ≤ b) {S : Set ℝ} (hS : S ⊆ Set.Icc a b) (hβ_bdd : BddAbove (β '' S)) :
    ∃ (L_h : ℝ≥0) (M_h : ℝ), 0 ≤ M_h ∧
      ∀ (T : Finset ℝ) (hT : T.Nonempty), (T : Set ℝ) ⊆ S →
        LipschitzOnWith L_h (envelopeGap φ β ν T hT) (Set.Icc a b) ∧
          ∀ x ∈ Set.Icc a b, 0 ≤ envelopeGap φ β ν T hT x ∧ envelopeGap φ β ν T hT x ≤ M_h := by
  obtain ⟨L_b, M_b, hM_b, hgauss⟩ := exists_lipschitzOnWith_gauss_Icc hβ hν hab hS hβ_bdd
  refine ⟨L_b + L_b, M_b, hM_b, fun T hT hTS ↦ ?_⟩
  have hmin : LipschitzOnWith L_b (piecewiseMinorant φ β T hT) (Set.Icc a b) := by
    rw [piecewiseMinorant_def]
    exact lipschitzOnWith_finset_sup' T hT fun t ht ↦ (hgauss t (hTS ht)).1
  have hmaj : LipschitzOnWith L_b (piecewiseMajorant φ ν T hT) (Set.Icc a b) := by
    rw [piecewiseMajorant_def]
    exact lipschitzOnWith_finset_inf' T hT fun t ht ↦ (hgauss t (hTS ht)).2.1
  refine ⟨by rw [envelopeGap_def]; exact hmaj.sub hmin, fun x hx ↦
    ⟨envelopeGap_nonneg hβ hν T hT x, ?_⟩⟩
  rw [envelopeGap_apply]
  have ⟨t₀, ht₀⟩ := hT
  exact ((sub_le_self _ (piecewiseMinorant_nonneg φ β T hT x)).trans
    (piecewiseMajorant_le_gaussMajorant φ ν hT ht₀ x)).trans ((hgauss t₀ (hTS ht₀)).2.2 x hx).2

private lemma abs_max_zero_sub_max_zero_le (u v : ℝ) : |max u 0 - max v 0| ≤ |u - v| := by
  rcases le_total u 0 with hu | hu <;> rcases le_total v 0 with hv | hv
  · simp [max_eq_right hu, max_eq_right hv]
  · rw [max_eq_right hu, max_eq_left hv, zero_sub, abs_neg, abs_of_nonneg hv,
      abs_of_nonpos (by linarith)]; linarith
  · rw [max_eq_left hu, max_eq_right hv, sub_zero, abs_of_nonneg hu,
      abs_of_nonneg (by linarith)]; linarith
  · rw [max_eq_left hu, max_eq_left hv]

private lemma lipschitzOnWith_funPosPart {f : ℝ → ℝ} {E : Set ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f E) : LipschitzOnWith L (funPosPart f) E :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [Real.dist_eq, funPosPart_apply, funPosPart_apply]
    exact (abs_max_zero_sub_max_zero_le (f x) (f y)).trans
      (by simpa only [Real.dist_eq] using hf.dist_le_mul x hx y hy)

private lemma lipschitzOnWith_funNegPart {f : ℝ → ℝ} {E : Set ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f E) : LipschitzOnWith L (funNegPart f) E :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [Real.dist_eq, funNegPart_apply, funNegPart_apply]
    exact (abs_max_zero_sub_max_zero_le (-f x) (-f y)).trans
      (by simpa only [Real.dist_eq, neg_sub_neg, abs_sub_comm] using hf.dist_le_mul x hx y hy)

private lemma lipschitzOnWith_mul_of_bdd {u v : ℝ → ℝ} {E : Set ℝ} {L_u L_v : ℝ≥0} {M_u M_v : ℝ}
    (hM_u : 0 ≤ M_u) (hM_v : 0 ≤ M_v) (hu_lip : LipschitzOnWith L_u u E)
    (hu_bd : ∀ x ∈ E, |u x| ≤ M_u) (hv_lip : LipschitzOnWith L_v v E)
    (hv_bd : ∀ x ∈ E, |v x| ≤ M_v) :
    LipschitzOnWith (Real.toNNReal M_u * L_v + Real.toNNReal M_v * L_u) (fun x ↦ u x * v x) E := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
    Real.coe_toNNReal M_u hM_u, Real.coe_toNNReal M_v hM_v]
  have h1 : |v x - v y| ≤ (L_v : ℝ) * dist x y := by
    simpa only [Real.dist_eq] using hv_lip.dist_le_mul x hx y hy
  have h2 : |u x - u y| ≤ (L_u : ℝ) * dist x y := by
    simpa only [Real.dist_eq] using hu_lip.dist_le_mul x hx y hy
  have hsplit := abs_add_le (u x * (v x - v y)) ((u x - u y) * v y)
  rw [abs_mul, abs_mul,
    show u x * (v x - v y) + (u x - u y) * v y = u x * v x - u y * v y by ring] at hsplit
  nlinarith [mul_le_mul (hu_bd x hx) h1 (abs_nonneg _) hM_u,
    mul_le_mul h2 (hv_bd y hy) (abs_nonneg _) (mul_nonneg L_u.coe_nonneg dist_nonneg)]

/-- Uniform `L_K`-Lipschitz bounds on `Set.Icc a b` for `funPosPart f * envelopeGap`,
`funNegPart f * envelopeGap`, and `|f| * envelopeGap` (`04_convergence_proofs.tex:585-623`). -/
theorem exists_lipschitzOnWith_mul_envelopeGap_Icc {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {a b : ℝ} (hab : a ≤ b) {S : Set ℝ} (hS : S ⊆ Set.Icc a b) (hβ_bdd : BddAbove (β '' S))
    {f : ℝ → ℝ} {L_f : ℝ≥0} (hf_lip : LipschitzOnWith L_f f (Set.Icc a b)) :
    ∃ L_K : ℝ≥0, ∀ (T : Finset ℝ) (hT : T.Nonempty), (T : Set ℝ) ⊆ S →
      LipschitzOnWith L_K (fun x ↦ funPosPart f x * envelopeGap φ β ν T hT x) (Set.Icc a b) ∧
        LipschitzOnWith L_K (fun x ↦ funNegPart f x * envelopeGap φ β ν T hT x) (Set.Icc a b) ∧
        LipschitzOnWith (2 * L_K) (fun x ↦ |f x| * envelopeGap φ β ν T hT x) (Set.Icc a b) := by
  obtain ⟨L_h, M_h, hM_h, hgap⟩ := exists_lipschitzOnWith_envelopeGap_Icc hβ hν hab hS hβ_bdd
  obtain ⟨M_f, hM_f⟩ := isCompact_Icc.bddAbove_image
    (continuous_abs.comp_continuousOn hf_lip.continuousOn)
  have hM_f_nn : 0 ≤ M_f := (abs_nonneg (f a)).trans (hM_f ⟨a, left_mem_Icc.mpr hab, rfl⟩)
  let L_K : ℝ≥0 := Real.toNNReal M_f * L_h + Real.toNNReal M_h * L_f
  refine ⟨L_K, fun T hT hTS ↦ ?_⟩
  obtain ⟨hgap_lip, hgap_bd⟩ := hgap T hT hTS
  have hgap_abs : ∀ x ∈ Set.Icc a b, |envelopeGap φ β ν T hT x| ≤ M_h := fun x hx ↦ by
    rw [abs_of_nonneg (hgap_bd x hx).1]; exact (hgap_bd x hx).2
  have h1 := lipschitzOnWith_mul_of_bdd hM_f_nn hM_h (lipschitzOnWith_funPosPart hf_lip)
    (fun x hx ↦ by
      rw [abs_of_nonneg (funPosPart_nonneg f x), funPosPart_apply]
      exact (max_le (le_abs_self _) (abs_nonneg _)).trans (hM_f ⟨x, hx, rfl⟩)) hgap_lip hgap_abs
  have h2 := lipschitzOnWith_mul_of_bdd hM_f_nn hM_h (lipschitzOnWith_funNegPart hf_lip)
    (fun x hx ↦ by
      rw [abs_of_nonneg (funNegPart_nonneg f x), funNegPart_apply]
      exact (max_le (neg_le_abs _) (abs_nonneg _)).trans (hM_f ⟨x, hx, rfl⟩)) hgap_lip hgap_abs
  refine ⟨h1, h2, ?_⟩
  rw [show (fun x ↦ |f x| * envelopeGap φ β ν T hT x) = fun x ↦
    funPosPart f x * envelopeGap φ β ν T hT x + funNegPart f x * envelopeGap φ β ν T hT x from
    funext fun x ↦ by rw [← add_mul, funPosPart_add_funNegPart], two_mul]
  exact h1.add h2

/-- Every monomial `monomialFun k` is Lipschitz on any compact interval `Set.Icc a b`. -/
theorem exists_lipschitzOnWith_monomialFun_Icc (k : ℕ) (a b : ℝ) :
    ∃ L_f : ℝ≥0, LipschitzOnWith L_f (monomialFun k) (Set.Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · exact ⟨0, LipschitzOnWith.of_dist_le_mul fun x hx ↦
      False.elim (Set.notMem_empty x ((Set.Icc_eq_empty (not_le.mpr hba)) ▸ hx))⟩
  · let M : ℝ := (k : ℝ) * (max (|a|) (|b|)) ^ (k - 1)
    refine ⟨Real.toNNReal M, ?_⟩; rw [monomialFun_def]
    refine lipschitzOnWith_of_abs_deriv_le_Icc (by positivity) (fun x ↦ hasDerivAt_pow k x)
      fun x hx ↦ ?_
    have hxmax : |x| ≤ max (|a|) (|b|) := abs_le.mpr
      ⟨by linarith [neg_abs_le a, le_max_left (|a|) (|b|), hx.1],
       by linarith [le_abs_self b, le_max_right (|a|) (|b|), hx.2]⟩
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_pow]; dsimp only [M]; gcongr

private def uniformGrid (x₀ δ : ℝ) (M n : ℕ) : Finset ℝ :=
  (Finset.range (M * 2 ^ n + 1)).image (fun k : ℕ ↦ x₀ + (k : ℝ) / (2 : ℝ) ^ n * δ)

private lemma uniformGrid_mono (x₀ δ : ℝ) (M : ℕ) : Monotone (uniformGrid x₀ δ M) := by
  intro m n hmn x hx; rw [uniformGrid, Finset.mem_image] at hx ⊢; obtain ⟨k, hk, rfl⟩ := hx
  set d : ℕ := n - m; have hmd : m + d = n := Nat.add_sub_of_le hmn
  refine ⟨k * 2 ^ d, Finset.mem_range.mpr ?_, ?_⟩
  · have hmul := Nat.mul_le_mul_right (2 ^ d) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [Nat.mul_assoc, ← pow_add, hmd] at hmul; exact Nat.lt_succ_of_le hmul
  · rw [← hmd, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : (2 : ℝ) ^ d ≠ 0 := by positivity
    field_simp [h2]

private lemma uniformGrid_subset_Icc {x₀ δ : ℝ} (hδ : 0 ≤ δ) (M n : ℕ) :
    (uniformGrid x₀ δ M n : Set ℝ) ⊆ Set.Icc x₀ (x₀ + (M : ℝ) * δ) := by
  rintro x hx; rw [Finset.mem_coe, uniformGrid, Finset.mem_image] at hx; obtain ⟨k, hk, rfl⟩ := hx
  have hk_le : (k : ℝ) ≤ (M : ℝ) * (2 : ℝ) ^ n := by
    exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) hδ),
    by linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hk_le) hδ]⟩

private lemma compactNetRadius_uniformGrid_le {K : Set ℝ} {x₀ δ : ℝ} (hδ : 0 ≤ δ) (M n : ℕ)
    (hK : K ⊆ Set.Icc x₀ (x₀ + (M : ℝ) * δ)) {T : Finset ℝ} (hT : T.Nonempty)
    (hEq : T = uniformGrid x₀ δ M n) : compactNetRadius K T hT ≤ δ / (2 : ℝ) ^ n := by
  subst hEq; refine compactNetRadius_le_of_forall_exists hT (by positivity) fun x hx ↦ ?_
  have hxI := hK hx
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · exact ⟨x₀, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩,
      by simp [le_antisymm (by simpa using hxI.2) hxI.1]⟩
  · have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    let u : ℝ := (x - x₀) / δ * (2 : ℝ) ^ n
    have hu_nn : 0 ≤ u := mul_nonneg (div_nonneg (sub_nonneg.mpr hxI.1) hδ_pos.le) h2_pos.le
    have hu_le : u ≤ (M : ℝ) * (2 : ℝ) ^ n := by
      have hfrac : (x - x₀) / δ ≤ (M : ℝ) := (div_le_iff₀ hδ_pos).mpr (by linarith [hxI.2])
      dsimp only [u]; nlinarith
    have hk_le : Nat.floor u ≤ M * 2 ^ n := by exact_mod_cast (Nat.floor_le hu_nn).trans hu_le
    refine ⟨x₀ + (Nat.floor u : ℝ) / (2 : ℝ) ^ n * δ,
      Finset.mem_image.mpr ⟨Nat.floor u, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), rfl⟩, ?_⟩
    have hdiff : x - (x₀ + (Nat.floor u : ℝ) / (2 : ℝ) ^ n * δ) =
        (u - (Nat.floor u : ℝ)) / (2 : ℝ) ^ n * δ := by
      dsimp only [u]; field_simp [hδ_pos.ne', h2_pos.ne']; ring
    rw [hdiff, abs_of_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr (Nat.floor_le hu_nn))
      h2_pos.le) hδ_pos.le)]
    calc (u - (Nat.floor u : ℝ)) / (2 : ℝ) ^ n * δ
        ≤ 1 / (2 : ℝ) ^ n * δ := by gcongr; linarith [Nat.lt_floor_add_one u]
      _ = δ / (2 : ℝ) ^ n := by ring

/-- Scaled dyadic grid of level `n` on `Set.Icc a b`: `{a + k / 2^n * (b - a) | 0 ≤ k ≤ 2^n}`. -/
def dyadicGridIcc (a b : ℝ) (n : ℕ) : Finset ℝ :=
  (Finset.range (2 ^ n + 1)).image (fun k : ℕ ↦ a + (k : ℝ) / (2 : ℝ) ^ n * (b - a))

theorem dyadicGridIcc_def (a b : ℝ) (n : ℕ) :
    dyadicGridIcc a b n = (Finset.range (2 ^ n + 1)).image
      (fun k : ℕ ↦ a + (k : ℝ) / (2 : ℝ) ^ n * (b - a)) := by rfl

private lemma dyadicGridIcc_eq_uniformGrid (a b : ℝ) (n : ℕ) :
    dyadicGridIcc a b n = uniformGrid a (b - a) 1 n := by simp [dyadicGridIcc_def, uniformGrid]

/-- `dyadicGridIcc a b n` is nonempty (contains `a`). -/
theorem dyadicGridIcc_nonempty (a b : ℝ) (n : ℕ) : (dyadicGridIcc a b n).Nonempty :=
  ⟨a, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩⟩

/-- `dyadicGridIcc a b` is monotone increasing with `n`. -/
theorem dyadicGridIcc_mono (a b : ℝ) : Monotone (dyadicGridIcc a b) := by
  rw [show dyadicGridIcc a b =
    uniformGrid a (b - a) 1 from funext (dyadicGridIcc_eq_uniformGrid a b)]
  exact uniformGrid_mono a (b - a) 1

/-- Every point of `dyadicGridIcc a b n` lies in `Set.Icc a b` when `a ≤ b`. -/
theorem dyadicGridIcc_subset_Icc {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    (dyadicGridIcc a b n : Set ℝ) ⊆ Set.Icc a b := by
  simpa only [dyadicGridIcc_eq_uniformGrid, Nat.cast_one, one_mul, add_sub_cancel] using
    uniformGrid_subset_Icc (x₀ := a) (sub_nonneg.mpr hab) 1 n

/-- Covering radius `compactNetRadius (Set.Icc a b) (dyadicGridIcc a b n) _ ≤ (b - a) / 2 ^ n`
(`04_convergence_proofs.tex:659`). -/
theorem compactNetRadius_dyadicGridIcc_le {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    compactNetRadius (Set.Icc a b) (dyadicGridIcc a b n) (dyadicGridIcc_nonempty a b n) ≤
      (b - a) / (2 : ℝ) ^ n :=
  compactNetRadius_uniformGrid_le (x₀ := a) (sub_nonneg.mpr hab) 1 n (by simp)
    (dyadicGridIcc_nonempty a b n) (dyadicGridIcc_eq_uniformGrid a b n)

/-- Ambient dyadic grid of mesh `2^{-n}` on `[⌊a⌋, ⌈b⌉]` (`04_convergence_proofs.tex:657, 748`). -/
def ambientDyadicGrid (a b : ℝ) (n : ℕ) : Finset ℝ :=
  (Finset.range ((⌈b⌉ - ⌊a⌋).toNat * 2 ^ n + 1)).image
    (fun k : ℕ ↦ (⌊a⌋ : ℝ) + (k : ℝ) / (2 : ℝ) ^ n)

theorem ambientDyadicGrid_def (a b : ℝ) (n : ℕ) :
    ambientDyadicGrid a b n = (Finset.range ((⌈b⌉ - ⌊a⌋).toNat * 2 ^ n + 1)).image
      (fun k : ℕ ↦ (⌊a⌋ : ℝ) + (k : ℝ) / (2 : ℝ) ^ n) := by rfl

private lemma ambientDyadicGrid_eq_uniformGrid (a b : ℝ) (n : ℕ) :
    ambientDyadicGrid a b n = uniformGrid (⌊a⌋ : ℝ) 1 (⌈b⌉ - ⌊a⌋).toNat n := by
  simp [ambientDyadicGrid_def, uniformGrid]

private lemma ambientDyadic_span_eq {a b : ℝ} (hab : a ≤ b) :
    ((⌈b⌉ - ⌊a⌋).toNat : ℝ) = (⌈b⌉ : ℝ) - (⌊a⌋ : ℝ) := by
  exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr
    (by exact_mod_cast (Int.floor_le a).trans (hab.trans (Int.le_ceil b))))

/-- `ambientDyadicGrid a b n` is nonempty (contains `⌊a⌋`). -/
theorem ambientDyadicGrid_nonempty (a b : ℝ) (n : ℕ) : (ambientDyadicGrid a b n).Nonempty :=
  ⟨(⌊a⌋ : ℝ), Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩⟩

/-- `ambientDyadicGrid a b` is monotone increasing with `n`. -/
theorem ambientDyadicGrid_mono (a b : ℝ) : Monotone (ambientDyadicGrid a b) := by
  rw [show ambientDyadicGrid a b = uniformGrid (⌊a⌋ : ℝ) 1 (⌈b⌉ - ⌊a⌋).toNat from
    funext (ambientDyadicGrid_eq_uniformGrid a b)]
  exact uniformGrid_mono (⌊a⌋ : ℝ) 1 (⌈b⌉ - ⌊a⌋).toNat

/-- Every point of `ambientDyadicGrid a b n` lies in `Set.Icc (⌊a⌋ : ℝ) (⌈b⌉ : ℝ)` if `a ≤ b`. -/
theorem ambientDyadicGrid_subset_Icc {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    (ambientDyadicGrid a b n : Set ℝ) ⊆ Set.Icc (⌊a⌋ : ℝ) (⌈b⌉ : ℝ) := by
  simpa only [ambientDyadicGrid_eq_uniformGrid, mul_one, ambientDyadic_span_eq hab,
    add_sub_cancel] using uniformGrid_subset_Icc (x₀ := (⌊a⌋ : ℝ)) zero_le_one (⌈b⌉ - ⌊a⌋).toNat n

/-- Alignment of `ambientDyadicGrid a b n` with `dyadicCandidatePool` from `PiecewiseEnvelope`. -/
theorem ambientDyadicGrid_eq_dyadicCandidatePool {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    dyadicCandidatePool (max 1 (⌈b⌉ - ⌊a⌋).toNat * 2 ^ n) a b = ambientDyadicGrid a b n := by
  have hle_z : ⌊a⌋ ≤ ⌈b⌉ := by exact_mod_cast (Int.floor_le a).trans (hab.trans (Int.le_ceil b))
  have hdepth : dyadicDepth (max 1 (⌈b⌉ - ⌊a⌋).toNat * 2 ^ n) a b = n := by
    rw [dyadicDepth_def, Nat.mul_div_cancel_left _ (lt_of_lt_of_le Nat.zero_lt_one
      (le_max_left 1 _)), max_eq_right Nat.one_le_two_pow, Nat.log_pow (by norm_num)]
  rw [dyadicCandidatePool_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hle_z hnot,
    hdepth, ambientDyadicGrid_def]

/-- Covering radius `compactNetRadius K (ambientDyadicGrid a b n) _ ≤ 1 / 2 ^ n` for
`K ⊆ Set.Icc a b` (`04_convergence_proofs.tex:659`). -/
theorem compactNetRadius_ambientDyadicGrid_le {K : Set ℝ} {a b : ℝ} (hK : K ⊆ Set.Icc a b)
    (n : ℕ) :
    compactNetRadius K (ambientDyadicGrid a b n) (ambientDyadicGrid_nonempty a b n) ≤
      1 / (2 : ℝ) ^ n := by
  have hsub : K ⊆ Set.Icc (⌊a⌋ : ℝ) ((⌊a⌋ : ℝ) + ((⌈b⌉ - ⌊a⌋).toNat : ℝ) * 1) := by
    rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact empty_subset _
    · rw [mul_one, ambientDyadic_span_eq ((hK hx₀).1.trans (hK hx₀).2), add_sub_cancel]
      exact hK.trans (Set.Icc_subset_Icc (Int.floor_le a) (Int.le_ceil b))
  exact compactNetRadius_uniformGrid_le (x₀ := (⌊a⌋ : ℝ)) zero_le_one (⌈b⌉ - ⌊a⌋).toNat n hsub
    (ambientDyadicGrid_nonempty a b n) (ambientDyadicGrid_eq_uniformGrid a b n)

private lemma surjective_decodeIntNat' : Function.Surjective decodeIntNat := fun z ↦ by
  rcases le_or_gt 0 z with hz | hz
  · exact ⟨2 * z.toNat, by simp [decodeIntNat_def, Nat.mul_mod_right,
      Nat.mul_div_right _ zero_lt_two, Int.toNat_of_nonneg hz]⟩
  · have hm : ((-z - 1).toNat : ℤ) = -z - 1 := Int.toNat_of_nonneg (by omega)
    exact ⟨2 * (-z - 1).toNat + 1, by
      simp only [decodeIntNat_def, show (2 * (-z - 1).toNat + 1) % 2 ≠ 0 by omega, ↓reduceIte,
        show (2 * (-z - 1).toNat + 1) / 2 = (-z - 1).toNat by omega]; push_cast; omega⟩

/-- Every `ambientDyadicGrid a b n` lies in `dyadicTangencySeq t₁ (N n)` along a strictly
monotone index schedule `N : ℕ → ℕ`. -/
theorem exists_strictMono_ambientDyadicGrid_subset_dyadicTangencySeq (t₁ a b : ℝ) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ ∀ n : ℕ, ambientDyadicGrid a b n ⊆ dyadicTangencySeq t₁ (N n) := by
  have hex_k : ∀ n k : ℕ, ∃ idx : ℕ,
      dyadicTangencyPoint t₁ idx = (⌊a⌋ : ℝ) + (k : ℝ) / (2 : ℝ) ^ n := fun n k ↦ by
    obtain ⟨code, hcode⟩ := surjective_decodeIntNat' (⌊a⌋ * (2 ^ n : ℤ) + (k : ℤ))
    refine ⟨Nat.pair n code + 1, ?_⟩
    rw [dyadicTangencyPoint_def]; dsimp only; rw [Nat.unpair_pair, hcode]
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    push_cast; field_simp [h2]
  choose idx hidx using hex_k
  let bound : ℕ → ℕ := fun n ↦ (Finset.range ((⌈b⌉ - ⌊a⌋).toNat * 2 ^ n + 1)).sup (idx n)
  let N : ℕ → ℕ := Nat.rec (bound 0) fun n prev ↦ max (prev + 1) (bound (n + 1))
  refine ⟨N, strictMono_nat_of_lt_succ fun n ↦
      lt_of_lt_of_le (Nat.lt_succ_self (N n)) (le_max_left _ _), fun n x hx ↦ ?_⟩
  rw [ambientDyadicGrid_def, Finset.mem_image] at hx; obtain ⟨k, hk, rfl⟩ := hx
  rw [dyadicTangencySeq_def, Finset.mem_image]
  exact ⟨idx n k, Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.le_sup hk).trans (by
    cases n with | zero => exact le_rfl | succ m => exact le_max_right _ _))), hidx n k⟩

/-- **Remark 2** concrete theorem on `Set.Icc a b` (`\label{rk:dyadic}`,
`04_convergence_proofs.tex:657-681`): `funPosPart f`, `funNegPart f`, and `|f|` achieve `O(2^{-n})`
pointwise and integral convergence for `dyadicGridIcc a b n`. -/
theorem remark2_dyadicGridIcc_rate {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {a b : ℝ} (hab : a ≤ b) (hβ_bdd : BddAbove (β '' Set.Icc a b))
    {f : ℝ → ℝ} {L_f : ℝ≥0} (hf_lip : LipschitzOnWith L_f f (Set.Icc a b)) :
    ∃ L_K : ℝ≥0, ∀ n : ℕ,
      let T := dyadicGridIcc a b n; let hT := dyadicGridIcc_nonempty a b n
      (∀ x ∈ Set.Icc a b, funPosPart f x * envelopeGap φ β ν T hT x ≤
          (L_K : ℝ) * (b - a) / (2 : ℝ) ^ n) ∧
        (∫ x in Set.Icc a b, funPosPart f x * envelopeGap φ β ν T hT x ≤
          (L_K : ℝ) * (b - a) ^ 2 / (2 : ℝ) ^ n) ∧
        (∀ x ∈ Set.Icc a b, funNegPart f x * envelopeGap φ β ν T hT x ≤
          (L_K : ℝ) * (b - a) / (2 : ℝ) ^ n) ∧
        (∫ x in Set.Icc a b, funNegPart f x * envelopeGap φ β ν T hT x ≤
          (L_K : ℝ) * (b - a) ^ 2 / (2 : ℝ) ^ n) ∧
        (∀ x ∈ Set.Icc a b, |f x| * envelopeGap φ β ν T hT x ≤
          2 * (L_K : ℝ) * (b - a) / (2 : ℝ) ^ n) ∧
        (∫ x in Set.Icc a b, |f x| * envelopeGap φ β ν T hT x ≤
          2 * (L_K : ℝ) * (b - a) ^ 2 / (2 : ℝ) ^ n) := by
  obtain ⟨L_K, hL_K⟩ :=
    exists_lipschitzOnWith_mul_envelopeGap_Icc hβ hν hab Subset.rfl hβ_bdd hf_lip
  refine ⟨L_K, fun n ↦ ?_⟩
  have h := remark2_dyadic_geometric_rate_pos_neg_abs_of_lipschitzOnWith hβ hν isCompact_Icc
    Subset.rfl (dyadicGridIcc_nonempty a b) (fun m ↦ dyadicGridIcc_subset_Icc hab m)
    (fun m ↦ (hL_K _ _ (dyadicGridIcc_subset_Icc hab m)).1)
    (fun m ↦ (hL_K _ _ (dyadicGridIcc_subset_Icc hab m)).2.1)
    (fun m ↦ compactNetRadius_dyadicGridIcc_le hab m) n
  rw [Real.volume_real_Icc_of_le hab] at h; simpa only [mul_assoc, sq] using h

/-- Monomial specialization of `remark2_dyadicGridIcc_rate` (`04_convergence_proofs.tex:2, 655`). -/
theorem remark2_dyadicGridIcc_monomialFun_rate {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    (hβ_cont : Continuous β) {a b : ℝ} (hab : a ≤ b) (k : ℕ) :
    ∃ L_K : ℝ≥0, ∀ n : ℕ,
      let T := dyadicGridIcc a b n; let hT := dyadicGridIcc_nonempty a b n
      (∀ x ∈ Set.Icc a b, funPosPart (monomialFun k) x * envelopeGap φ β ν T hT x ≤
          (L_K : ℝ) * (b - a) / (2 : ℝ) ^ n) ∧
        (∫ x in Set.Icc a b, funPosPart (monomialFun k) x * envelopeGap φ β ν T hT x ≤
          (L_K : ℝ) * (b - a) ^ 2 / (2 : ℝ) ^ n) ∧
        (∀ x ∈ Set.Icc a b, funNegPart (monomialFun k) x * envelopeGap φ β ν T hT x ≤
          (L_K : ℝ) * (b - a) / (2 : ℝ) ^ n) ∧
        (∫ x in Set.Icc a b, funNegPart (monomialFun k) x * envelopeGap φ β ν T hT x ≤
          (L_K : ℝ) * (b - a) ^ 2 / (2 : ℝ) ^ n) ∧
        (∀ x ∈ Set.Icc a b, |monomialFun k x| * envelopeGap φ β ν T hT x ≤
          2 * (L_K : ℝ) * (b - a) / (2 : ℝ) ^ n) ∧
        (∫ x in Set.Icc a b, |monomialFun k x| * envelopeGap φ β ν T hT x ≤
          2 * (L_K : ℝ) * (b - a) ^ 2 / (2 : ℝ) ^ n) :=
  remark2_dyadicGridIcc_rate hβ hν hab (isCompact_Icc.bddAbove_image hβ_cont.continuousOn)
    (exists_lipschitzOnWith_monomialFun_Icc k a b).choose_spec

/-- **Remark 2** concrete theorem for `ambientDyadicGrid` and `dyadicTangencySeq` along a strictly
monotone schedule `N : ℕ → ℕ` on compact `K ⊆ Set.Icc a b`. -/
theorem remark2_ambientDyadicGrid_and_dyadicTangencySeq_rate {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {a b : ℝ} (hab : a ≤ b) (hβ_bdd : BddAbove (β '' Set.Icc (⌊a⌋ : ℝ) (⌈b⌉ : ℝ)))
    {K : Set ℝ} (hK : IsCompact K) (hK_sub : K ⊆ Set.Icc a b)
    {f : ℝ → ℝ} {L_f : ℝ≥0} (hf_lip : LipschitzOnWith L_f f (Set.Icc (⌊a⌋ : ℝ) (⌈b⌉ : ℝ)))
    (t₁ : ℝ) :
    ∃ (L_K : ℝ≥0) (N : ℕ → ℕ), StrictMono N ∧ ∀ n : ℕ,
      let T_amb := ambientDyadicGrid a b n; let hT_amb := ambientDyadicGrid_nonempty a b n
      let T_seq := dyadicTangencySeq t₁ (N n); let hT_seq := (dyadicTangencySeq_spec t₁).2.1 (N n)
      (∀ x ∈ K, funPosPart f x * envelopeGap φ β ν T_amb hT_amb x ≤ (L_K : ℝ) / (2 : ℝ) ^ n) ∧
        (∫ x in K, funPosPart f x * envelopeGap φ β ν T_amb hT_amb x ≤
          (L_K : ℝ) * volume.real K / (2 : ℝ) ^ n) ∧
        (∀ x ∈ K, funPosPart f x * envelopeGap φ β ν T_seq hT_seq x ≤ (L_K : ℝ) / (2 : ℝ) ^ n) ∧
        (∫ x in K, funPosPart f x * envelopeGap φ β ν T_seq hT_seq x ≤
          (L_K : ℝ) * volume.real K / (2 : ℝ) ^ n) ∧
        (∀ x ∈ K, funNegPart f x * envelopeGap φ β ν T_seq hT_seq x ≤ (L_K : ℝ) / (2 : ℝ) ^ n) ∧
        (∫ x in K, funNegPart f x * envelopeGap φ β ν T_seq hT_seq x ≤
          (L_K : ℝ) * volume.real K / (2 : ℝ) ^ n) ∧
        (∀ x ∈ K, |f x| * envelopeGap φ β ν T_seq hT_seq x ≤ 2 * (L_K : ℝ) / (2 : ℝ) ^ n) ∧
        (∫ x in K, |f x| * envelopeGap φ β ν T_seq hT_seq x ≤
          2 * (L_K : ℝ) * volume.real K / (2 : ℝ) ^ n) := by
  have hle_z : (⌊a⌋ : ℝ) ≤ (⌈b⌉ : ℝ) := (Int.floor_le a).trans (hab.trans (Int.le_ceil b))
  have hKIcc : K ⊆ Set.Icc (⌊a⌋ : ℝ) (⌈b⌉ : ℝ) :=
    hK_sub.trans (Set.Icc_subset_Icc (Int.floor_le a) (Int.le_ceil b))
  obtain ⟨L_K, hL_K⟩ :=
    exists_lipschitzOnWith_mul_envelopeGap_Icc hβ hν hle_z Subset.rfl hβ_bdd hf_lip
  obtain ⟨N, hN_strict, hN_sub⟩ :=
    exists_strictMono_ambientDyadicGrid_subset_dyadicTangencySeq t₁ a b
  refine ⟨L_K, N, hN_strict, fun n ↦ ?_⟩
  have h := remark2_dyadic_geometric_rate_pos_neg_abs_of_lipschitzOnWith hβ hν hK hKIcc
    (ambientDyadicGrid_nonempty a b) (fun m ↦ ambientDyadicGrid_subset_Icc hab m)
    (fun m ↦ (hL_K _ _ (ambientDyadicGrid_subset_Icc hab m)).1)
    (fun m ↦ (hL_K _ _ (ambientDyadicGrid_subset_Icc hab m)).2.1)
    (fun m ↦ compactNetRadius_ambientDyadicGrid_le hK_sub m) n
  simp only [mul_one] at h
  have hT_seq := (dyadicTangencySeq_spec t₁).2.1
  have hint {w : ℝ → ℝ} (hw : ContinuousOn w K) (hw0 : ∀ x, 0 ≤ w x) {B₁ B₂ : ℝ}
      (hB₁ : ∀ x ∈ K, w x * envelopeGap φ β ν (ambientDyadicGrid a b n)
        (ambientDyadicGrid_nonempty a b n) x ≤ B₁)
      (hB₂ : ∫ x in K, w x * envelopeGap φ β ν (ambientDyadicGrid a b n)
        (ambientDyadicGrid_nonempty a b n) x ≤ B₂) :
      (∀ x ∈ K, w x * envelopeGap φ β ν (dyadicTangencySeq t₁ (N n)) (hT_seq (N n)) x ≤ B₁) ∧
      ∫ x in K, w x * envelopeGap φ β ν (dyadicTangencySeq t₁ (N n)) (hT_seq (N n)) x ≤ B₂ :=
    ⟨fun x hx ↦ (mul_le_mul_of_nonneg_left (envelopeGap_anti φ β ν _ _ (hN_sub n) x)
        (hw0 x)).trans (hB₁ x hx), (setIntegral_mono_on
      ((hw.mul (continuous_envelopeGap φ β ν _ (hT_seq (N n))).continuousOn).integrableOn_compact
        hK) ((hw.mul (continuous_envelopeGap φ β ν _ _).continuousOn).integrableOn_compact hK)
      hK.measurableSet fun x _ ↦ mul_le_mul_of_nonneg_left
        (envelopeGap_anti φ β ν _ _ (hN_sub n) x) (hw0 x)).trans hB₂⟩
  have hpos := hint ((lipschitzOnWith_funPosPart hf_lip).continuousOn.mono hKIcc)
    (funPosPart_nonneg f) h.1 h.2.1
  have hneg := hint ((lipschitzOnWith_funNegPart hf_lip).continuousOn.mono hKIcc)
    (funNegPart_nonneg f) h.2.2.1 h.2.2.2.1
  have habs := hint (continuous_abs.comp_continuousOn (hf_lip.continuousOn.mono hKIcc))
    (fun x ↦ abs_nonneg (f x)) h.2.2.2.2.1 h.2.2.2.2.2
  exact ⟨h.1, h.2.1, hpos.1, hpos.2, hneg.1, hneg.2, habs.1, habs.2⟩

private lemma logisticPotential_strict_tangent {u v : ℝ} (huv : u ≠ v) :
    logisticPotential v + deriv logisticPotential v * (u - v) < logisticPotential u := by
  have hm : StrictMono (deriv logisticPotential) := fun x₁ x₂ hx ↦ by
    rw [deriv_logisticPotential, deriv_logisticPotential, div_lt_div_iff₀ (by positivity)
      (by positivity)]
    linarith [Real.exp_lt_exp.mpr hx]
  have hd (z : ℝ) := (differentiable_logisticPotential z)
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · obtain ⟨_, hc, hs⟩ := exists_hasDerivAt_eq_slope _ _ hlt
      (fun z _ ↦ (hd z).continuousAt.continuousWithinAt) fun z _ ↦ (hd z).hasDerivAt
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hs; nlinarith [hm hc.2, sub_pos.mpr hlt]
  · obtain ⟨_, hc, hs⟩ := exists_hasDerivAt_eq_slope _ _ hgt
      (fun z _ ↦ (hd z).continuousAt.continuousWithinAt) fun z _ ↦ (hd z).hasDerivAt
    rw [eq_div_iff (sub_pos.mpr hgt).ne'] at hs; nlinarith [hm hc.1, sub_pos.mpr hgt]

/-- Concrete non-degenerate witness for Remark 2 on the Bayesian logistic
posterior (`A = 1`, `s = 6 / 5`, `J = 2`, `y = ![1, -1]`, `w = ![1, 2]`, `f = monomialFun 1`)
on `Set.Icc (-1 : ℝ) 2`, showing strict initial gap at `1 / 3` and `O(2^{-n})` convergence. -/
theorem remark2_dyadic_bayesianLogistic_witness :
    let y : Fin 2 → ℝ := ![1, -1]; let w : Fin 2 → ℝ := ![1, 2]
    let φ := bayesianLogisticPotential 1 (6 / 5) y w
    let β := bayesianLogisticBeta (6 / 5) y w; let ν := bayesianLogisticNu (6 / 5)
    let K : Set ℝ := Set.Icc (-1 : ℝ) 2
    ∃ (L_K : ℝ≥0) (N : ℕ → ℕ),
      HasMajorantCurvature φ β ∧ HasMinorantCurvature φ ν ∧ Continuous β ∧
        0 < (L_K : ℝ) ∧ StrictMono N ∧
        0 < envelopeGap φ β ν (dyadicGridIcc (-1) 2 0) (dyadicGridIcc_nonempty (-1) 2 0) (1 / 3) ∧
        ∀ n : ℕ,
          (∫ x in K, funPosPart (monomialFun 1) x * envelopeGap φ β ν
            (dyadicGridIcc (-1) 2 n) (dyadicGridIcc_nonempty (-1) 2 n) x ≤
              (L_K : ℝ) * 9 / (2 : ℝ) ^ n) ∧
          (∫ x in K, funNegPart (monomialFun 1) x * envelopeGap φ β ν
            (dyadicGridIcc (-1) 2 n) (dyadicGridIcc_nonempty (-1) 2 n) x ≤
              (L_K : ℝ) * 9 / (2 : ℝ) ^ n) ∧
          (∫ x in K, |monomialFun 1 x| * envelopeGap φ β ν
            (dyadicTangencySeq 0 (N n)) ((dyadicTangencySeq_spec 0).2.1 (N n)) x ≤
              2 * (L_K : ℝ) * 3 / (2 : ℝ) ^ n) := by
  intro y w φ β ν K
  have hβ := hasMajorantCurvature_bayesianLogisticPotential 1 (by norm_num : (0 : ℝ) < 6 / 5) y w
  have hν := hasMinorantCurvature_bayesianLogisticPotential 1 (by norm_num : (0 : ℝ) < 6 / 5) y w
  have hβ_cont := continuous_bayesianLogisticBeta (6 / 5) y w
  obtain ⟨_, hf_lip⟩ := exists_lipschitzOnWith_monomialFun_Icc 1 (-1) 2
  obtain ⟨L₁, hrate1⟩ := remark2_dyadicGridIcc_rate hβ hν (by norm_num : (-1 : ℝ) ≤ 2)
    (isCompact_Icc.bddAbove_image hβ_cont.continuousOn) hf_lip
  have hIcc_eq : Set.Icc (⌊(-1 : ℝ)⌋ : ℝ) (⌈(2 : ℝ)⌉ : ℝ) = Set.Icc (-1 : ℝ) 2 := by norm_num
  obtain ⟨L₂, N, hN_strict, hrate2⟩ := remark2_ambientDyadicGrid_and_dyadicTangencySeq_rate hβ hν
    (by norm_num : (-1 : ℝ) ≤ 2) (hIcc_eq ▸ isCompact_Icc.bddAbove_image hβ_cont.continuousOn)
    isCompact_Icc Subset.rfl (hIcc_eq ▸ hf_lip) 0
  let L_K : ℝ≥0 := max 1 (max L₁ L₂)
  have hL₁ : (L₁ : ℝ) ≤ L_K := by exact_mod_cast (le_max_left L₁ L₂).trans (le_max_right 1 _)
  have hL₂ : (L₂ : ℝ) ≤ L_K := by exact_mod_cast (le_max_right L₁ L₂).trans (le_max_right 1 _)
  have hgap_pos : 0 < envelopeGap φ β ν (dyadicGridIcc (-1) 2 0)
      (dyadicGridIcc_nonempty (-1) 2 0) (1 / 3) := by
    have hlt_maj : unnormLogDensity φ (1 / 3) < piecewiseMajorant φ ν
        (dyadicGridIcc (-1) 2 0) (dyadicGridIcc_nonempty (-1) 2 0) (1 / 3) := by
      rw [piecewiseMajorant_apply, Finset.lt_inf'_iff]; intro t ht
      have ht_ne : t ≠ (1 / 3 : ℝ) := by
        rw [dyadicGridIcc_def, Finset.mem_image] at ht; obtain ⟨k, hk, rfl⟩ := ht
        have hk2 : k < 2 := by simpa using Finset.mem_range.mp hk
        interval_cases k <;> norm_num
      have hderiv_φ : deriv φ t = t / (6 / 5 : ℝ) ^ 2 +
          ∑ j : Fin 2, (y j * w j) * deriv logisticPotential (y j * w j * t) := by
        rw [show φ = fun x : ℝ ↦ x ^ 2 / (2 * (6 / 5 : ℝ) ^ 2) +
            (∑ j : Fin 2, logisticPotential (y j * w j * x)) - Real.log 1 from funext fun x ↦ by
          simp only [φ, bayesianLogisticPotential_apply, logisticPotential_apply]]
        exact ((((hasDerivAt_id t).pow 2 |>.div_const _).congr_deriv (by simp; ring)).add
          (HasDerivAt.fun_sum fun j _ ↦ ((differentiable_logisticPotential _).hasDerivAt.comp t
            (((hasDerivAt_id t).const_mul _).congr_deriv (mul_one _))).congr_deriv
            (mul_comm _ _)) |>.sub_const _).deriv
      have hlt0 := logisticPotential_strict_tangent (show y 0 * w 0 * (1 / 3) ≠ y 0 * w 0 * t by
        dsimp only [y, w]; norm_num; exact ht_ne.symm)
      have hlt1 := logisticPotential_strict_tangent (show y 1 * w 1 * (1 / 3) ≠ y 1 * w 1 * t by
        dsimp only [y, w]; norm_num; exact fun h ↦ ht_ne (by linarith))
      have hqeq : (1 / 3 : ℝ) ^ 2 / (2 * (6 / 5 : ℝ) ^ 2) = t ^ 2 / (2 * (6 / 5 : ℝ) ^ 2) +
          (t / (6 / 5 : ℝ) ^ 2) * (1 / 3 - t) + ν t / 2 * (1 / 3 - t) ^ 2 := by
        dsimp only [ν]; rw [bayesianLogisticNu_apply]; field_simp; ring
      have hlt_phi : φ t + deriv φ t * (1 / 3 - t) + ν t / 2 * (1 / 3 - t) ^ 2 < φ (1 / 3) := by
        dsimp only [φ]; rw [bayesianLogisticPotential_apply, bayesianLogisticPotential_apply,
          hderiv_φ, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [← logisticPotential_apply] at *; nlinarith [hlt0, hlt1, hqeq]
      rw [gaussMajorant_eq_exp φ (hν.2.1 t) (1 / 3), unnormLogDensity_apply]
      exact Real.exp_lt_exp.mpr (neg_lt_neg hlt_phi)
    have hle_min := piecewiseMinorant_le_unnormLogDensity hβ (dyadicGridIcc (-1) 2 0)
      (dyadicGridIcc_nonempty (-1) 2 0) (1 / 3)
    rw [envelopeGap_apply]; linarith
  refine ⟨L_K, N, hβ, hν, hβ_cont, lt_of_lt_of_le one_pos (by exact_mod_cast le_max_left 1 _),
    hN_strict, hgap_pos, fun n ↦ ?_⟩
  have h1 := hrate1 n; have h2 := hrate2 n
  rw [show volume.real K = 3 from by
    dsimp only [K]; rw [Real.volume_real_Icc_of_le (by norm_num)]; norm_num] at h2
  have hstep1 : (L₁ : ℝ) * (2 - -1) ^ 2 / (2 : ℝ) ^ n ≤ (L_K : ℝ) * 9 / (2 : ℝ) ^ n := by
    rw [show (2 - -1 : ℝ) ^ 2 = 9 by norm_num]; gcongr
  exact ⟨h1.2.1.trans hstep1, h1.2.2.2.1.trans hstep1, h2.2.2.2.2.2.2.2.trans (by gcongr)⟩

end DyadicRemark2

/-! ### Section 7.3: Multivariate Ratio Envelopes and `(0, θ/2)` Counterexamples -/
section RatioBounds2D

open MeasureTheory TauCeti.Probability
open scoped BigOperators

/-- Lower ratio std dev `(2 β_i - 1 / θ^2)^{-1/2}` (`07_multidimensionnal_case.tex:451`). -/
def multidimRatioLowerSigma {d : ℕ} (β : Fin d → ℝ) (θ : ℝ) (i : Fin d) : ℝ :=
  1 / Real.sqrt (2 * β i - 1 / θ ^ 2)

/-- Diagonal covariance matrix `\mathrm{Diag}(\underline{\rho}_i^2)` for the lower ratio bound. -/
def multidimRatioLowerCov {d : ℕ} (β : Fin d → ℝ) (θ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i ↦ multidimRatioLowerSigma β θ i ^ 2

/-- Lower ratio mean vector `\underline{v}(t)` for diagonal curvature `β`. -/
def multidimRatioLowerMean {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (β : Fin d → ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (θ : ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ multidimRatioLowerSigma β θ i ^ 2 *
    (2 * β i * multidimMinorantMean φ (fun _ ↦ Matrix.diagonal β) t i - μ i / θ ^ 2)

/-- Lower ratio normalizing factor `\underline{D}(t)` for diagonal curvature `β`. -/
def multidimRatioLowerScale {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (β : Fin d → ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (θ : ℝ) (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  multidimMinorantScale φ (fun _ ↦ Matrix.diagonal β) t ^ 2 * ∏ i : Fin d,
    (multidimRatioLowerSigma β θ i * β i * θ * Real.exp
      (-(β i * multidimMinorantMean φ (fun _ ↦ Matrix.diagonal β) t i ^ 2) +
        μ i ^ 2 / (2 * θ ^ 2) +
        multidimRatioLowerMean φ β μ θ t i ^ 2 / (2 * multidimRatioLowerSigma β θ i ^ 2)))

/-- Upper ratio std dev `(2 η_i - 1 / θ^2)^{-1/2}` (`07_multidimensionnal_case.tex:451`). -/
def multidimRatioUpperSigma {d : ℕ} (η : Fin d → ℝ) (θ : ℝ) (i : Fin d) : ℝ :=
  1 / Real.sqrt (2 * η i - 1 / θ ^ 2)

/-- Diagonal covariance matrix `\mathrm{Diag}(\overline{\rho}_i^2)` for the upper ratio bound. -/
def multidimRatioUpperCov {d : ℕ} (η : Fin d → ℝ) (θ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i ↦ multidimRatioUpperSigma η θ i ^ 2

/-- Upper ratio mean vector `\overline{v}(t)` for diagonal curvature `η`. -/
def multidimRatioUpperMean {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (η : Fin d → ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (θ : ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ multidimRatioUpperSigma η θ i ^ 2 *
    (2 * η i * multidimMajorantMean φ (fun _ ↦ Matrix.diagonal η) t i - μ i / θ ^ 2)

/-- Upper ratio normalizing factor `\overline{D}(t)` for diagonal curvature `η`. -/
def multidimRatioUpperScale {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (η : Fin d → ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (θ : ℝ) (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  multidimMajorantScale φ (fun _ ↦ Matrix.diagonal η) t ^ 2 * ∏ i : Fin d,
    (multidimRatioUpperSigma η θ i * η i * θ * Real.exp
      (-(η i * multidimMajorantMean φ (fun _ ↦ Matrix.diagonal η) t i ^ 2) +
        μ i ^ 2 / (2 * θ ^ 2) +
        multidimRatioUpperMean φ η μ θ t i ^ 2 / (2 * multidimRatioUpperSigma η θ i ^ 2)))

private lemma multidimRatioSigma_pos_aux {d : ℕ} {κ : Fin d → ℝ} {θ : ℝ} (hκ : ∀ i, 0 < κ i)
    (hθ : 0 < θ) (h_lt : ∀ i, (κ i)⁻¹ < 2 * θ ^ 2) (i : Fin d) :
    0 < 1 / Real.sqrt (2 * κ i - 1 / θ ^ 2) := by
  have hσ2 : (1 / Real.sqrt (κ i)) ^ 2 = (κ i)⁻¹ := by rw [one_div, inv_pow, Real.sq_sqrt (hκ i).le]
  have hpos := two_div_sq_sub_one_div_sq_pos (div_pos one_pos (Real.sqrt_pos.mpr (hκ i))) hθ
    (hσ2.symm ▸ h_lt i)
  rw [hσ2, div_inv_eq_mul] at hpos; positivity

/-- Strict positivity of `multidimRatioLowerSigma β θ i` under `(β i)⁻¹ ∈ (0, 2θ²)`. -/
theorem multidimRatioLowerSigma_pos {d : ℕ} {β : Fin d → ℝ} {θ : ℝ} (hβ : ∀ i, 0 < β i)
    (hθ : 0 < θ) (h_lt : ∀ i, (β i)⁻¹ < 2 * θ ^ 2) (i : Fin d) :
    0 < multidimRatioLowerSigma β θ i := multidimRatioSigma_pos_aux hβ hθ h_lt i

/-- Strict positivity of `multidimRatioUpperSigma η θ i` under `(η i)⁻¹ ∈ (0, 2θ²)`. -/
theorem multidimRatioUpperSigma_pos {d : ℕ} {η : Fin d → ℝ} {θ : ℝ} (hη : ∀ i, 0 < η i)
    (hθ : 0 < θ) (h_lt : ∀ i, (η i)⁻¹ < 2 * θ ^ 2) (i : Fin d) :
    0 < multidimRatioUpperSigma η θ i := multidimRatioSigma_pos_aux hη hθ h_lt i

private lemma multivariateGaussianPDFReal_diag_sq_eq_prod {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i)
    (x : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussianPDFReal m (Matrix.diagonal fun i ↦ σ i ^ 2) x =
      ∏ i : Fin d, gaussDensity (m i) (σ i) (x i) := by
  rw [show (Matrix.diagonal fun i ↦ σ i ^ 2) = Matrix.diagonal fun i ↦ ((σ i ^ 2)⁻¹)⁻¹ from
      congrArg Matrix.diagonal (funext fun i ↦ (inv_inv _).symm),
    multivariateGaussianPDFReal_diagonal_inv_eq_prod _ fun i ↦ inv_pos.mpr (sq_pos_of_pos (hσ i))]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Real.sqrt_inv, Real.sqrt_sq (hσ i).le, one_div, inv_inv]

private lemma ratioGaussian_prod_eq_sq_div {d : ℕ} (C : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {κ : Fin d → ℝ} (hκ : ∀ i, 0 < κ i) (μ : EuclideanSpace ℝ (Fin d)) {θ : ℝ} (hθ : 0 < θ)
    (h_lt : ∀ i, (κ i)⁻¹ < 2 * θ ^ 2) (x : EuclideanSpace ℝ (Fin d)) :
    let ρ : Fin d → ℝ := fun i ↦ 1 / Real.sqrt (2 * κ i - 1 / θ ^ 2)
    let v : EuclideanSpace ℝ (Fin d) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ ρ i ^ 2 * (2 * κ i * u i - μ i / θ ^ 2)
    (C ^ 2 * ∏ i : Fin d, (ρ i * κ i * θ * Real.exp (-(κ i * u i ^ 2) +
        μ i ^ 2 / (2 * θ ^ 2) + v i ^ 2 / (2 * ρ i ^ 2)))) *
        multivariateGaussianPDFReal v (Matrix.diagonal fun i ↦ ρ i ^ 2) x =
      (C * ∏ i : Fin d, gaussDensity (u i) (1 / Real.sqrt (κ i)) (x i)) ^ 2 /
        multivariateGaussianPDFReal μ (Matrix.diagonal fun _ ↦ θ ^ 2) x := by
  intro ρ v
  have hρ : ∀ i, 0 < ρ i := multidimRatioSigma_pos_aux hκ hθ h_lt
  have hcoord : ∀ i : Fin d, (ρ i * κ i * θ * Real.exp (-(κ i * u i ^ 2) +
      μ i ^ 2 / (2 * θ ^ 2) + v i ^ 2 / (2 * ρ i ^ 2))) * gaussDensity (v i) (ρ i) (x i) =
      gaussDensity (u i) (1 / Real.sqrt (κ i)) (x i) ^ 2 / gaussDensity (μ i) θ (x i) := fun i ↦ by
    have hσ2 : (1 / Real.sqrt (κ i)) ^ 2 = (κ i)⁻¹ := by
      rw [one_div, inv_pow, Real.sq_sqrt (hκ i).le]
    have h1d := ratioGaussian_eq_sq_div (C := 1) (u := u i) (μ := μ i) (x := x i)
      (div_pos one_pos (Real.sqrt_pos.mpr (hκ i))) hθ (hσ2.symm ▸ h_lt i)
    simp only [hσ2, div_inv_eq_mul, one_pow, one_mul] at h1d
    rwa [show -(κ i * u i ^ 2) = -(u i ^ 2 * κ i) by ring,
      show v i = ρ i ^ 2 * (2 * u i * κ i - μ i / θ ^ 2) by
        change ρ i ^ 2 * (2 * κ i * u i - μ i / θ ^ 2) = _; ring]
  rw [multivariateGaussianPDFReal_diag_sq_eq_prod v hρ x,
    multivariateGaussianPDFReal_diag_sq_eq_prod μ (fun _ ↦ hθ) x, mul_assoc,
    ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun i _ ↦ hcoord i,
    Finset.prod_div_distrib, Finset.prod_pow, ← mul_div_assoc, ← mul_pow]

/-- Lower ratio identity under diagonal curvature `β`. -/
theorem multidimRatioLowerBound_eq_gaussMinorant_sq_div {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {β : Fin d → ℝ} (hβ : ∀ i, 0 < β i) (μ : EuclideanSpace ℝ (Fin d)) {θ : ℝ} (hθ : 0 < θ)
    (h_lt : ∀ i, (β i)⁻¹ < 2 * θ ^ 2) (t x : EuclideanSpace ℝ (Fin d)) :
    multidimRatioLowerScale φ β μ θ t * multivariateGaussianPDFReal
        (multidimRatioLowerMean φ β μ θ t) (multidimRatioLowerCov β θ) x =
      multidimGaussMinorant φ (fun _ ↦ Matrix.diagonal β) t x ^ 2 /
        multivariateGaussianPDFReal μ (Matrix.diagonal fun _ ↦ θ ^ 2) x := by
  rw [multidimGaussMinorant_diag_eq_prod φ hβ t x]
  exact ratioGaussian_prod_eq_sq_div _ _ hβ μ hθ h_lt x

/-- Upper ratio identity under diagonal curvature `η`. -/
theorem multidimRatioUpperBound_eq_gaussMajorant_sq_div {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {η : Fin d → ℝ} (hη : ∀ i, 0 < η i) (μ : EuclideanSpace ℝ (Fin d)) {θ : ℝ} (hθ : 0 < θ)
    (h_lt : ∀ i, (η i)⁻¹ < 2 * θ ^ 2) (t x : EuclideanSpace ℝ (Fin d)) :
    multidimRatioUpperScale φ η μ θ t * multivariateGaussianPDFReal
        (multidimRatioUpperMean φ η μ θ t) (multidimRatioUpperCov η θ) x =
      multidimGaussMajorant φ (fun _ ↦ Matrix.diagonal η) t x ^ 2 /
        multivariateGaussianPDFReal μ (Matrix.diagonal fun _ ↦ θ ^ 2) x := by
  rw [multidimGaussMajorant_diag_eq_prod φ hη t x]
  exact ratioGaussian_prod_eq_sq_div _ _ hη μ hθ h_lt x

/-- Corrected multivariate Lemma 7 (`07_multidimensionnal_case.tex:451-459`) under `(0, 2θ²)`. -/
theorem multidimRatioLowerBound_le_div_gaussian_le_multidimRatioUpperBound {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {β η : Fin d → ℝ}
    (hcurv : HasMultidimCurvatureBounds φ (fun _ ↦ Matrix.diagonal β) (fun _ ↦ Matrix.diagonal η))
    (hβ : ∀ i, 0 < β i) (hη : ∀ i, 0 < η i) (μ : EuclideanSpace ℝ (Fin d)) {θ : ℝ} (hθ : 0 < θ)
    (h_range : ∀ i, (β i)⁻¹ < 2 * θ ^ 2 ∧ (η i)⁻¹ < 2 * θ ^ 2) (t x : EuclideanSpace ℝ (Fin d)) :
    multidimRatioLowerScale φ β μ θ t * multivariateGaussianPDFReal
        (multidimRatioLowerMean φ β μ θ t) (multidimRatioLowerCov β θ) x ≤
      multidimUnnormLogDensity φ x ^ 2 /
        multivariateGaussianPDFReal μ (Matrix.diagonal fun _ ↦ θ ^ 2) x ∧
    multidimUnnormLogDensity φ x ^ 2 /
        multivariateGaussianPDFReal μ (Matrix.diagonal fun _ ↦ θ ^ 2) x ≤
      multidimRatioUpperScale φ η μ θ t * multivariateGaussianPDFReal
        (multidimRatioUpperMean φ η μ θ t) (multidimRatioUpperCov η θ) x := by
  have hq_nn : 0 ≤ multivariateGaussianPDFReal μ (Matrix.diagonal fun _ ↦ θ ^ 2) x :=
    (multivariateGaussianPDFReal_pos (Matrix.PosDef.diagonal fun _ ↦ sq_pos_of_pos hθ).det_pos
      μ x).le
  rw [multidimRatioLowerBound_eq_gaussMinorant_sq_div φ hβ μ hθ (fun i ↦ (h_range i).1) t x,
    multidimRatioUpperBound_eq_gaussMajorant_sq_div φ hη μ hθ (fun i ↦ (h_range i).2) t x]
  exact ⟨div_le_div_of_nonneg_right (pow_le_pow_left₀ (multidimGaussMinorant_nonneg φ
      (Matrix.PosDef.diagonal hβ) x) (multidimGaussMinorant_le_unnormLogDensity hcurv t x) 2)
      hq_nn,
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (multidimUnnormLogDensity_nonneg φ x)
      (unnormLogDensity_le_multidimGaussMajorant hcurv t x) 2) hq_nn⟩

/-- Automatic `Integrable` bound for `f x * (multidimUnnormLogDensity φ x ^ 2 / q x)` under
`(η i)⁻¹ ∈ (0, 2θ²)` and polynomial growth (`07_multidimensionnal_case.tex:432, 451`). -/
theorem integrable_mul_multidimUnnormLogDensity_sq_div_gaussian {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ) {A : _} {η : Fin d → ℝ}
    (hcurv : HasMultidimCurvatureBounds φ A (fun _ ↦ Matrix.diagonal η)) (hη : ∀ i, 0 < η i)
    (μ : EuclideanSpace ℝ (Fin d)) {θ : ℝ} (hθ : 0 < θ) (h_lt : ∀ i, (η i)⁻¹ < 2 * θ ^ 2)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume) {C : ℝ} {k : ℕ}
    (hbound : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ k)) :
    Integrable (fun x ↦ f x * (multidimUnnormLogDensity φ x ^ 2 /
      multivariateGaussianPDFReal μ (Matrix.diagonal fun _ ↦ θ ^ 2) x)) := by
  have hS : (multidimRatioUpperCov η θ).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ sq_pos_of_pos (multidimRatioUpperSigma_pos hη hθ h_lt i)
  have hdom := (integrable_mul_multivariateGaussianPDFReal_of_norm_le
      (multidimRatioUpperMean φ η μ θ 0) hS (continuous_abs.comp_aestronglyMeasurable hf)
      fun x ↦ by simpa only [abs_abs] using hbound x).const_mul (multidimRatioUpperScale φ η μ θ 0)
  have hq_meas := measurable_multivariateGaussianPDFReal μ (Matrix.diagonal fun _ : Fin d ↦ θ ^ 2)
  refine hdom.mono' (hf.mul (((continuous_multidimUnnormLogDensity hφ).pow 2).measurable.div
    hq_meas).aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ ?_)
  have hq_pos := multivariateGaussianPDFReal_pos
    (Matrix.PosDef.diagonal fun _ : Fin d ↦ sq_pos_of_pos hθ).det_pos μ x
  have hratio_le : multidimUnnormLogDensity φ x ^ 2 /
      multivariateGaussianPDFReal μ (Matrix.diagonal fun _ ↦ θ ^ 2) x ≤
      multidimRatioUpperScale φ η μ θ 0 * multivariateGaussianPDFReal
        (multidimRatioUpperMean φ η μ θ 0) (multidimRatioUpperCov η θ) x := by
    rw [multidimRatioUpperBound_eq_gaussMajorant_sq_div φ hη μ hθ h_lt 0 x]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (multidimUnnormLogDensity_nonneg φ x)
      (unnormLogDensity_le_multidimGaussMajorant hcurv 0 x) 2) hq_pos.le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hq_pos.le)]
  exact (mul_le_mul_of_nonneg_left hratio_le (abs_nonneg _)).trans_eq (mul_left_comm _ _ _)

/-- Disproof of the printed Section 7.3 range `η_i⁻¹ ∈ (0, θ/2)` (`07_multidimensionnal_case.tex`,
lines 451–459) on `bayesianLogistic2DPotential` at `s₁ = s₂ = 6/5`, `θ = 2`, while `(0, 2θ²)`
holds for every `(J, y, W)`. -/
theorem not_printed_2d_ratio_range_at_paper_params (A : ℝ) {J : ℕ} (y : Fin J → ℝ)
    (W : Matrix (Fin J) (Fin 2) ℝ) :
    let s₁ : ℝ := 6 / 5; let s₂ : ℝ := 6 / 5; let θ : ℝ := 2
    let φ := bayesianLogistic2DPotential A s₁ s₂ y W
    let β := bayesianLogistic2DBeta s₁ s₂ y W; let η := bayesianLogistic2DEta s₁ s₂
    HasHomoscedasticMultidimCurvature φ β η ∧
      ¬ (∀ i : Fin 2, (η i)⁻¹ ∈ Set.Ioo 0 (θ / 2)) ∧
      ∀ i : Fin 2, (β i)⁻¹ ∈ Set.Ioo 0 (2 * θ ^ 2) ∧ (η i)⁻¹ ∈ Set.Ioo 0 (2 * θ ^ 2) := by
  intro s₁ s₂ θ φ β η
  have hhom := hasHomoscedasticMultidimCurvature_bayesianLogistic2DPotential A
    (by norm_num : (0 : ℝ) < s₁) (by norm_num : (0 : ℝ) < s₂) y W
  have hη_lt : ∀ i : Fin 2, (η i)⁻¹ < 2 * θ ^ 2 := fun i ↦ by
    fin_cases i
    · change (bayesianLogistic2DEta s₁ s₂ 0)⁻¹ < 2 * θ ^ 2
      rw [bayesianLogistic2DEta_zero]; norm_num [s₁, θ]
    · change (bayesianLogistic2DEta s₁ s₂ 1)⁻¹ < 2 * θ ^ 2
      rw [bayesianLogistic2DEta_one]; norm_num [s₂, θ]
  refine ⟨hhom, fun h ↦ ?_, fun i ↦ ?_⟩
  · have h0 := (h 0).2; change (bayesianLogistic2DEta s₁ s₂ 0)⁻¹ < θ / 2 at h0
    rw [bayesianLogistic2DEta_zero] at h0; norm_num [s₁, θ] at h0
  · refine ⟨⟨inv_pos.mpr (hhom.pos i).1, (inv_anti₀ (hhom.pos i).2
      (bayesianLogistic2DEta_le_bayesianLogistic2DBeta s₁ s₂ y W i)).trans_lt (hη_lt i)⟩,
      ⟨inv_pos.mpr (hhom.pos i).2, hη_lt i⟩⟩

private lemma not_integrable_of_const_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hμ : μ Set.univ = ⊤) {c : ℝ} (hc : 0 < c) {g : α → ℝ} (hle : ∀ x, c ≤ g x)
    (hg : Integrable g μ) : False := by
  rcases integrable_const_iff.mp (hg.mono' aestronglyMeasurable_const
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg hc.le]; exact hle x)) with h0 | hfin
  · exact hc.ne' h0
  · exact not_isFiniteMeasure_iff.mpr hμ hfin

/-- Mathematical insufficiency of `(0, θ/2)` in 1D: at `θ = 1/8, s = 1/5`, `s² ∈ (0, θ/2)`, yet
`p(x)² / q(x)` fails to be Lebesgue integrable on `ℝ`. -/
theorem not_ratio_integrable_of_printed_range_1d :
    let θ : ℝ := 1 / 8; let s : ℝ := 1 / 5; let φ : ℝ → ℝ := fun x ↦ x ^ 2 / (2 * s ^ 2)
    s ^ 2 ∈ Set.Ioo 0 (θ / 2) ∧
      ¬ Integrable (fun x : ℝ ↦ unnormLogDensity φ x ^ 2 / gaussDensity 0 θ x) := by
  intro θ s φ
  refine ⟨by norm_num [s, θ], fun hint ↦ not_integrable_of_const_le Real.volume_univ
    (by positivity : 0 < Real.sqrt (2 * Real.pi * θ ^ 2)) (fun x ↦ ?_) hint⟩
  rw [unnormLogDensity_apply, gaussDensity_apply, ← Real.exp_nat_mul, Nat.cast_ofNat,
    div_eq_mul_inv, mul_inv, inv_inv, ← Real.exp_neg, neg_div, neg_neg,
    mul_left_comm (Real.exp _), ← Real.exp_add]
  refine le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_exp ?_)
  rw [show 2 * -φ x + (x - 0) ^ 2 / (2 * θ ^ 2) = x ^ 2 * (1 / (2 * θ ^ 2) - 1 / s ^ 2) by
    dsimp only [φ]; ring]
  exact mul_nonneg (sq_nonneg x) (by norm_num [θ, s])

/-- Mathematical insufficiency of `(0, θ/2)` in 2D: at `θ = 1/8, s = 1/5`, `s² ∈ (0, θ/2)`, yet
`p(x)² / q(x)` fails to be Lebesgue integrable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_ratio_integrable_of_printed_range_2d :
    let θ : ℝ := 1 / 8; let s : ℝ := 1 / 5
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ((x 0) ^ 2 + (x 1) ^ 2) / (2 * s ^ 2)
    s ^ 2 ∈ Set.Ioo 0 (θ / 2) ∧
      ¬ Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ multidimUnnormLogDensity φ x ^ 2 /
        multivariateGaussianPDFReal 0 (Matrix.diagonal fun _ ↦ θ ^ 2) x) := by
  intro θ s φ
  have hpi : 0 < 2 * Real.pi * θ ^ 2 := by positivity
  have huniv : (volume : Measure (EuclideanSpace ℝ (Fin 2))) Set.univ = ⊤ := by
    rw [show (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) = (MeasurableEquiv.toLp 2
        (Fin 2 → ℝ)).symm ⁻¹' Set.univ by simp,
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
        MeasurableSet.univ.nullMeasurableSet, volume_pi, Measure.pi_univ]; simp
  refine ⟨by norm_num [s, θ], fun hint ↦ not_integrable_of_const_le huniv hpi (fun x ↦ ?_) hint⟩
  have hdens : multidimUnnormLogDensity φ x = Real.exp (-φ x) := by
    rw [← multidimGaussMinorant_self φ (A := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      Matrix.PosDef.one, multidimGaussMinorant_eq_exp φ
      (A := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) Matrix.PosDef.one x]; simp
  have hq : multivariateGaussianPDFReal 0 (Matrix.diagonal fun _ : Fin 2 ↦ θ ^ 2) x =
      (2 * Real.pi * θ ^ 2)⁻¹ * Real.exp ((-(x 0) ^ 2 / (2 * θ ^ 2)) +
        (-(x 1) ^ 2 / (2 * θ ^ 2))) := by
    rw [multivariateGaussianPDFReal_diag_sq_eq_prod 0 (fun _ ↦ by dsimp only [θ]; positivity) x,
      Fin.prod_univ_two]
    simp only [PiLp.zero_apply, sub_zero, gaussDensity_apply, mul_mul_mul_comm, ← mul_inv,
      Real.mul_self_sqrt hpi.le, ← Real.exp_add]
  rw [hdens, hq, ← Real.exp_nat_mul, Nat.cast_ofNat, div_eq_mul_inv, mul_inv, inv_inv,
    ← Real.exp_neg, mul_left_comm (Real.exp _), ← Real.exp_add]
  refine le_mul_of_one_le_right hpi.le (Real.one_le_exp ?_)
  rw [show 2 * -φ x + -((-(x 0) ^ 2 / (2 * θ ^ 2)) + (-(x 1) ^ 2 / (2 * θ ^ 2))) =
      ((x 0) ^ 2 + (x 1) ^ 2) * (1 / (2 * θ ^ 2) - 1 / s ^ 2) by dsimp only [φ]; ring]
  exact mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num [θ, s])

/-- Corrected Section 7.3 ratio brackets and `Integrable` bound for the 2D Bayesian logistic
regression posterior (`07_multidimensionnal_case.tex:430-459`) under `s₁², s₂² < 2θ²`. -/
theorem bayesianLogistic2D_ratio_bounds {A s₁ s₂ : ℝ} (hA : 0 < A) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    {J : ℕ} (y : Fin J → ℝ) (W : Matrix (Fin J) (Fin 2) ℝ) (μ : EuclideanSpace ℝ (Fin 2))
    {θ : ℝ} (hθ : 0 < θ) (hs₁_lt : s₁ ^ 2 < 2 * θ ^ 2) (hs₂_lt : s₂ ^ 2 < 2 * θ ^ 2)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : AEStronglyMeasurable f volume) {C : ℝ} {k : ℕ}
    (hbound : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ k)) :
    let φ := bayesianLogistic2DPotential A s₁ s₂ y W
    let β := bayesianLogistic2DBeta s₁ s₂ y W; let η := bayesianLogistic2DEta s₁ s₂
    let p := bayesianLogistic2DDensity A s₁ s₂ y W
    (∀ t x, multidimRatioLowerScale φ β μ θ t * multivariateGaussianPDFReal
          (multidimRatioLowerMean φ β μ θ t) (multidimRatioLowerCov β θ) x ≤
        p x ^ 2 / multivariateGaussianPDFReal μ (Matrix.diagonal fun _ ↦ θ ^ 2) x ∧
        p x ^ 2 / multivariateGaussianPDFReal μ (Matrix.diagonal fun _ ↦ θ ^ 2) x ≤
        multidimRatioUpperScale φ η μ θ t * multivariateGaussianPDFReal
          (multidimRatioUpperMean φ η μ θ t) (multidimRatioUpperCov η θ) x) ∧
      Integrable (fun x ↦ f x * (p x ^ 2 /
        multivariateGaussianPDFReal μ (Matrix.diagonal fun _ ↦ θ ^ 2) x)) := by
  intro φ β η p
  have hhom := hasHomoscedasticMultidimCurvature_bayesianLogistic2DPotential A hs₁ hs₂ y W
  have hcurv := hhom.curvatureBounds
  have hη_lt : ∀ i : Fin 2, (η i)⁻¹ < 2 * θ ^ 2 := fun i ↦ by
    fin_cases i
    · change (bayesianLogistic2DEta s₁ s₂ 0)⁻¹ < 2 * θ ^ 2
      rw [bayesianLogistic2DEta_zero, one_div, inv_inv]; exact hs₁_lt
    · change (bayesianLogistic2DEta s₁ s₂ 1)⁻¹ < 2 * θ ^ 2
      rw [bayesianLogistic2DEta_one, one_div, inv_inv]; exact hs₂_lt
  have h_range : ∀ i : Fin 2, (β i)⁻¹ < 2 * θ ^ 2 ∧ (η i)⁻¹ < 2 * θ ^ 2 := fun i ↦
    ⟨(inv_anti₀ (hhom.pos i).2
      (bayesianLogistic2DEta_le_bayesianLogistic2DBeta s₁ s₂ y W i)).trans_lt (hη_lt i), hη_lt i⟩
  have hdens : ∀ x, multidimUnnormLogDensity φ x = p x :=
    unnormLogDensity_bayesianLogistic2DPotential hA s₁ s₂ y W
  simp_rw [← hdens]
  exact ⟨multidimRatioLowerBound_le_div_gaussian_le_multidimRatioUpperBound hcurv
    (fun i ↦ (hhom.pos i).1) (fun i ↦ (hhom.pos i).2) μ hθ h_range,
    integrable_mul_multidimUnnormLogDensity_sq_div_gaussian hcurv.differentiable.continuous hcurv
      (fun i ↦ (hhom.pos i).2) μ hθ hη_lt hf hbound⟩

/-- Non-degenerate 2D Bayesian logistic witness (`A = 1`, `s₁ = s₂ = 6/5`, `θ = 2`, `J = 2`,
`f(x) = x₀²`, `f² p² / q` as in `07_multidimensionnal_case.tex:430-459`). -/
theorem bayesianLogistic2D_ratio_witness :
    let A : ℝ := 1; let s₁ : ℝ := 6 / 5; let s₂ : ℝ := 6 / 5; let θ : ℝ := 2
    let y : Fin 2 → ℝ := ![1, -1]
    let W : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1 / 2], ![-1 / 2, 1]]
    let φ := bayesianLogistic2DPotential A s₁ s₂ y W
    let β := bayesianLogistic2DBeta s₁ s₂ y W; let η := bayesianLogistic2DEta s₁ s₂
    let p := bayesianLogistic2DDensity A s₁ s₂ y W; let μ : EuclideanSpace ℝ (Fin 2) := 0
    W ≠ 0 ∧ HasHomoscedasticMultidimCurvature φ β η ∧
      ¬ (∀ i : Fin 2, (η i)⁻¹ ∈ Set.Ioo 0 (θ / 2)) ∧
      (∀ i : Fin 2, (β i)⁻¹ ∈ Set.Ioo 0 (2 * θ ^ 2) ∧ (η i)⁻¹ ∈ Set.Ioo 0 (2 * θ ^ 2)) ∧
      (∀ t x, multidimRatioLowerScale φ β μ θ t * multivariateGaussianPDFReal
          (multidimRatioLowerMean φ β μ θ t) (multidimRatioLowerCov β θ) x ≤
        p x ^ 2 / multivariateGaussianPDFReal μ (Matrix.diagonal fun _ ↦ θ ^ 2) x ∧
        p x ^ 2 / multivariateGaussianPDFReal μ (Matrix.diagonal fun _ ↦ θ ^ 2) x ≤
        multidimRatioUpperScale φ η μ θ t * multivariateGaussianPDFReal
          (multidimRatioUpperMean φ η μ θ t) (multidimRatioUpperCov η θ) x) ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 4 * (p x ^ 2 /
        multivariateGaussianPDFReal μ (Matrix.diagonal fun _ ↦ θ ^ 2) x)) := by
  intro A s₁ s₂ θ y W φ β η p μ
  have hW : W ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h; simp [W] at h0
  obtain ⟨hhom, hnot, hr⟩ := not_printed_2d_ratio_range_at_paper_params A y W
  have hf_m : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 4) volume :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 4).aestronglyMeasurable
  have hf_b : ∀ x : EuclideanSpace ℝ (Fin 2), |(x 0) ^ 4| ≤ 1 * (1 + ‖x‖ ^ 4) := fun x ↦ by
    rw [one_mul, abs_of_nonneg (by positivity : 0 ≤ (x 0) ^ 4),
      show (x 0) ^ 4 = |x 0| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
    linarith [pow_le_pow_left₀ (abs_nonneg (x 0))
      (Real.norm_eq_abs (x 0) ▸ PiLp.norm_apply_le x 0) 4]
  obtain ⟨hbr, hint⟩ := bayesianLogistic2D_ratio_bounds (A := A) (s₁ := s₁) (s₂ := s₂) (θ := θ)
    (by norm_num [A]) (by norm_num [s₁]) (by norm_num [s₂]) y W μ (by norm_num [θ])
    (by norm_num [s₁, θ]) (by norm_num [s₂, θ]) hf_m hf_b
  exact ⟨hW, hhom, hnot, hr, hbr, hint⟩

end RatioBounds2D

end Papers.arxiv_2512_01761
