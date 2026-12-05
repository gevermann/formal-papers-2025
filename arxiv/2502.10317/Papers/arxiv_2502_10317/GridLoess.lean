module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Purkayastha, Peter X. -K. Song, "A
   Framework for Covariate-Adjusted Bivariate Causal Discovery", arXiv:2502.10317 (v1),
   https://arxiv.org/abs/2502.10317. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10317.Estimation
public import PaperLib.Statistics.Nonparametric.Regression
public import PaperLib.Statistics.Nonparametric.LocalPolynomial

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Grid-Based Conditional Asymmetry Evaluation and Weighted LOESS Uncertainty Quantification

Formalization under standard Lean axioms of discrete grid evaluation of the conditional asymmetry
coefficient, almost-sure grid consistency and $\varepsilon$-net Lipschitz approximation bounds,
naive plug-in entropy sample variance, heteroskedasticity-adjusted weighted LOESS smoothing and
confidence intervals, proportional heteroskedasticity invariance, and the exponential
curse-of-dimensionality covering lower bound for covariate-adjusted bivariate causal discovery.

## Main declarations

- `gridCondAsymmetryMin`, `gridCondAsymmetryMax`, `gridCondAsymmetryMin_le_of_mem`,
  `le_gridCondAsymmetryMax_of_mem`, `gridCondAsymmetryMin_le_gridCondAsymmetryMax`,
  `exists_mem_grid_eq_gridCondAsymmetryMin`, `exists_mem_grid_eq_gridCondAsymmetryMax`,
  `condAsymmetryCoeff_le_gridCondAsymmetryMin`, `gridCondAsymmetryMax_le_condAsymmetryCoeffStar`:
  discrete grid minimum/maximum estimators, attainment, and population bounds.
- `tendsto_gridCondAsymmetryMin_ae`, `tendsto_gridCondAsymmetryMax_ae`,
  `abs_gridCondAsymmetryMin_sub_condAsymmetryCoeff_le`,
  `abs_gridCondAsymmetryMax_sub_condAsymmetryCoeffStar_le`,
  `abs_gridCondAsymmetryMin_est_sub_condAsymmetryCoeff_le`,
  `abs_gridCondAsymmetryMax_est_sub_condAsymmetryCoeffStar_le`:
  almost-sure grid consistency, $\varepsilon$-net Lipschitz grid approximation bounds, and combined
  estimation-plus-discretization error bounds.
- `naivePlugInEntropyVar`, `naivePlugInEntropyVar_nonneg`, `naivePlugInEntropyVar_eq_zero_of_const`,
  `naivePlugInAsymmetryVar`, `naivePlugInAsymmetryVar_nonneg`,
  `naivePlugInAsymmetryVar_eq_zero_of_const`:
  naive plug-in sample variance of the $2m$ cross-fitted entropy summands around
  `crossFittedCondEntropy` and of the $2m$ paired asymmetry summands around
  `crossFittedCondAsymmetry`.
- `loessWeight`, `weightedLoessFit`, `weightedLoessFit_const`, `abs_weightedLoessFit_sub_le`,
  `weightedLoessSE`, `loessConfidenceInterval`,
  `mem_loessConfidenceInterval_iff`, `self_mem_loessConfidenceInterval`,
  `loessContractingCI`, `loessExpandingCI`,
  `pos_of_mem_loessConfidenceInterval_of_lower_pos`,
  `neg_of_mem_loessConfidenceInterval_of_upper_neg`, `loessWeight_const_mul_var`,
  `weightedLoessFit_const_mul_var`, `weightedLoessSE_const_mul_var`,
  `weightedLoessFit_eq_linearSmoother`, `weightedLoessFit_eq_sum_lpeWeight_zero`:
  weighted LOESS smoother, constant-reproduction and local Lipschitz approximation bounds,
  standard error, two-sided and one-sided confidence regions, proportional heteroskedasticity
  invariance and SE scaling, and canonical `ProbabilityTheory.linearSmoother` /
  `ProbabilityTheory.lpeWeight` bridges.
- `localPolyLoessWeight`, `localPolyLoessFit`, `localPolyLoessSE`,
  `localPolyLoessFit_zero_eq_weightedLoessFit`, `localPolyLoessSE_zero_eq_weightedLoessSE`,
  `localPolyLoessFit_affine`, `abs_localPolyLoessFit_sub_le_of_second_order`,
  `localPolyLoessWeight_const_mul_var`, `localPolyLoessFit_const_mul_var`,
  `localPolyLoessSE_const_mul_var`, `pow_div_two_mul_le_card_grid_of_cover`,
  `exists_grid_loess_witness`:
  degree-$k$ local-polynomial weighted LOESS weights, smoother, and standard error built on
  `ProbabilityTheory.lpeWeight`, exact degree-$0$ identification with `weightedLoessFit` /
  `weightedLoessSE`, affine reproduction, second-order local approximation bound, proportional
  heteroskedasticity invariance and SE scaling, the exponential
  $(L / (2\varepsilon))^d \le |\mathcal{G}_{\mathbf{Z}}|$ covering lower bound on $[0, L]^d$, and
  a concrete non-vacuity witness.

## Source correspondence

- `01_manuscript.tex`, Section 5:
  Subsection 5.3 (`\label{eq:grid_eval_multi}`, lines 267–295);
  Subsection 5.4 (`\label{subsec:uq_loess}`, lines 296–316).
-/

public section
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace Papers.arxiv_2502_10317
/-! ### Grid-Based Evaluation of the Conditional Asymmetry Coefficient -/
/-- Discrete grid minimum estimator $\hat{C}_{X \rightarrow Y \mid \mathbf{Z}} = \min_{\mathbf{z}
\in \mathcal{G}_{\mathbf{Z}}} \hat{C}_{X \rightarrow Y \mid \mathbf{z}}$ for contracting generating
mechanisms. -/
def gridCondAsymmetryMin {Z : Type*} (G_Z : Finset Z) (hG : G_Z.Nonempty) (C_hat : Z → ℝ) : ℝ :=
  G_Z.inf' hG C_hat
theorem gridCondAsymmetryMin_def {Z : Type*} (G_Z : Finset Z) (hG : G_Z.Nonempty) (C_hat : Z → ℝ) :
    gridCondAsymmetryMin G_Z hG C_hat = G_Z.inf' hG C_hat := by rfl
@[simp, grind =] theorem gridCondAsymmetryMin_apply {Z : Type*} (G_Z : Finset Z) (hG : G_Z.Nonempty)
    (C_hat : Z → ℝ) : gridCondAsymmetryMin G_Z hG C_hat = G_Z.inf' hG C_hat := by rfl
/-- Discrete grid maximum estimator $\hat{C}^\star_{X \rightarrow Y \mid \mathbf{Z}} =
\max_{\mathbf{z} \in \mathcal{G}_{\mathbf{Z}}} \hat{C}_{X \rightarrow Y \mid \mathbf{z}}$ for
expanding generating mechanisms. -/
def gridCondAsymmetryMax {Z : Type*} (G_Z : Finset Z) (hG : G_Z.Nonempty) (C_hat : Z → ℝ) : ℝ :=
  G_Z.sup' hG C_hat
theorem gridCondAsymmetryMax_def {Z : Type*} (G_Z : Finset Z) (hG : G_Z.Nonempty) (C_hat : Z → ℝ) :
    gridCondAsymmetryMax G_Z hG C_hat = G_Z.sup' hG C_hat := by rfl
@[simp, grind =] theorem gridCondAsymmetryMax_apply {Z : Type*} (G_Z : Finset Z) (hG : G_Z.Nonempty)
    (C_hat : Z → ℝ) : gridCondAsymmetryMax G_Z hG C_hat = G_Z.sup' hG C_hat := by rfl
theorem gridCondAsymmetryMin_le_of_mem {Z : Type*} {G_Z : Finset Z} (hG : G_Z.Nonempty)
    (C_hat : Z → ℝ) {z : Z} (hz : z ∈ G_Z) : gridCondAsymmetryMin G_Z hG C_hat ≤ C_hat z := by
  rw [gridCondAsymmetryMin_def]; exact Finset.inf'_le C_hat hz
theorem le_gridCondAsymmetryMax_of_mem {Z : Type*} {G_Z : Finset Z} (hG : G_Z.Nonempty)
    (C_hat : Z → ℝ) {z : Z} (hz : z ∈ G_Z) : C_hat z ≤ gridCondAsymmetryMax G_Z hG C_hat := by
  rw [gridCondAsymmetryMax_def]; exact Finset.le_sup' C_hat hz
theorem gridCondAsymmetryMin_le_gridCondAsymmetryMax {Z : Type*} (G_Z : Finset Z)
    (hG : G_Z.Nonempty) (C_hat : Z → ℝ) :
    gridCondAsymmetryMin G_Z hG C_hat ≤ gridCondAsymmetryMax G_Z hG C_hat :=
  let ⟨_, hz⟩ := hG
  (gridCondAsymmetryMin_le_of_mem hG C_hat hz).trans (le_gridCondAsymmetryMax_of_mem hG C_hat hz)
/-- Existence of a grid location $\mathbf{z}_0 \in \mathcal{G}_{\mathbf{Z}}$ attaining the discrete
minimum conditional asymmetry coefficient $\hat{C}_{X \rightarrow Y \mid \mathbf{Z}}$. -/
theorem exists_mem_grid_eq_gridCondAsymmetryMin {Z : Type*} (G_Z : Finset Z) (hG : G_Z.Nonempty)
    (C_hat : Z → ℝ) : ∃ z₀ ∈ G_Z, C_hat z₀ = gridCondAsymmetryMin G_Z hG C_hat ∧
      ∀ z ∈ G_Z, C_hat z₀ ≤ C_hat z := by
  obtain ⟨z₀, hz₀, heq⟩ := Finset.exists_mem_eq_inf' hG C_hat
  exact ⟨z₀, hz₀, heq.symm.trans (gridCondAsymmetryMin_def _ _ _).symm,
    fun z hz ↦ heq ▸ Finset.inf'_le C_hat hz⟩
/-- Existence of a grid location $\mathbf{z}_0 \in \mathcal{G}_{\mathbf{Z}}$ attaining the discrete
maximum conditional asymmetry coefficient $\hat{C}^\star_{X \rightarrow Y \mid \mathbf{Z}}$. -/
theorem exists_mem_grid_eq_gridCondAsymmetryMax {Z : Type*} (G_Z : Finset Z) (hG : G_Z.Nonempty)
    (C_hat : Z → ℝ) : ∃ z₀ ∈ G_Z, C_hat z₀ = gridCondAsymmetryMax G_Z hG C_hat ∧
      ∀ z ∈ G_Z, C_hat z ≤ C_hat z₀ := by
  obtain ⟨z₀, hz₀, heq⟩ := Finset.exists_mem_eq_sup' hG C_hat
  exact ⟨z₀, hz₀, heq.symm.trans (gridCondAsymmetryMax_def _ _ _).symm,
    fun z hz ↦ heq ▸ Finset.le_sup' C_hat hz⟩
/-- For any finite grid $\mathcal{G}_{\mathbf{Z}} \subseteq \mathcal{Z}$, the population infimum
`condAsymmetryCoeff` is bounded above by the grid minimum of `pointwiseCondAsymmetry`. -/
theorem condAsymmetryCoeff_le_gridCondAsymmetryMin {Z : Type*} {G_Z : Finset Z} (hG : G_Z.Nonempty)
    {f_X f_Y : ℝ → Z → ℝ} {X_supp Y_supp : Z → Set ℝ} {Z_supp : Set Z}
    (hsub : (G_Z : Set Z) ⊆ Z_supp)
    (hbdd : BddBelow (pointwiseCondAsymmetry f_X X_supp f_Y Y_supp '' Z_supp)) :
    condAsymmetryCoeff f_X X_supp f_Y Y_supp Z_supp ≤
      gridCondAsymmetryMin G_Z hG (pointwiseCondAsymmetry f_X X_supp f_Y Y_supp) := by
  rw [condAsymmetryCoeff_def, gridCondAsymmetryMin_def, Finset.le_inf'_iff]
  intro z hz; exact csInf_le hbdd ⟨z, hsub hz, rfl⟩
/-- For any finite grid $\mathcal{G}_{\mathbf{Z}} \subseteq \mathcal{Z}$, the grid maximum of
`pointwiseCondAsymmetry` is bounded above by the population supremum `condAsymmetryCoeffStar`. -/
theorem gridCondAsymmetryMax_le_condAsymmetryCoeffStar {Z : Type*} {G_Z : Finset Z}
    (hG : G_Z.Nonempty) {f_X f_Y : ℝ → Z → ℝ} {X_supp Y_supp : Z → Set ℝ} {Z_supp : Set Z}
    (hsub : (G_Z : Set Z) ⊆ Z_supp)
    (hbdd : BddAbove (pointwiseCondAsymmetry f_X X_supp f_Y Y_supp '' Z_supp)) :
    gridCondAsymmetryMax G_Z hG (pointwiseCondAsymmetry f_X X_supp f_Y Y_supp) ≤
      condAsymmetryCoeffStar f_X X_supp f_Y Y_supp Z_supp := by
  rw [condAsymmetryCoeffStar_def, gridCondAsymmetryMax_def, Finset.sup'_le_iff]
  intro z hz; exact le_csSup hbdd ⟨z, hsub hz, rfl⟩
private lemma abs_inf'_sub_inf'_le {Z : Type*} (G_Z : Finset Z) (hG : G_Z.Nonempty) (f g : Z → ℝ)
    {ε : ℝ} (h : ∀ z ∈ G_Z, |f z - g z| ≤ ε) : |G_Z.inf' hG f - G_Z.inf' hG g| ≤ ε := by
  rw [abs_le]; refine ⟨?_, ?_⟩
  · have h1 : G_Z.inf' hG g - ε ≤ G_Z.inf' hG f :=
      (Finset.le_inf'_iff _ _).mpr fun z hz ↦ by
        linarith [(abs_le.mp (h z hz)).1, Finset.inf'_le g hz]
    linarith
  · have h2 : G_Z.inf' hG f - ε ≤ G_Z.inf' hG g :=
      (Finset.le_inf'_iff _ _).mpr fun z hz ↦ by
        linarith [(abs_le.mp (h z hz)).2, Finset.inf'_le f hz]
    linarith
private lemma abs_sup'_sub_sup'_le {Z : Type*} (G_Z : Finset Z) (hG : G_Z.Nonempty) (f g : Z → ℝ)
    {ε : ℝ} (h : ∀ z ∈ G_Z, |f z - g z| ≤ ε) : |G_Z.sup' hG f - G_Z.sup' hG g| ≤ ε := by
  rw [abs_le]; refine ⟨?_, ?_⟩
  · have h1 : G_Z.sup' hG g ≤ G_Z.sup' hG f + ε :=
      (Finset.sup'_le_iff _ _).mpr fun z hz ↦ by
        linarith [(abs_le.mp (h z hz)).1, Finset.le_sup' f hz]
    linarith
  · have h2 : G_Z.sup' hG f ≤ G_Z.sup' hG g + ε :=
      (Finset.sup'_le_iff _ _).mpr fun z hz ↦ by
        linarith [(abs_le.mp (h z hz)).2, Finset.le_sup' g hz]
    linarith
private lemma eventually_forall_abs_le_of_tendsto {Z : Type*} (G_Z : Finset Z) {u : ℕ → Z → ℝ}
    {C : Z → ℝ} (hω : ∀ z ∈ G_Z, Tendsto (fun m ↦ u m z) atTop (𝓝 (C z))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ z ∈ G_Z, |u m z - C z| ≤ ε / 2 := by
  have hev : ∀ᶠ m in atTop, ∀ z ∈ (G_Z : Set Z), |u m z - C z| ≤ ε / 2 := by
    rw [G_Z.finite_toSet.eventually_all]; intro z hz
    filter_upwards [(hω z hz).eventually (Metric.ball_mem_nhds (C z) (half_pos hε))] with m hm
    exact (Metric.mem_ball.mp hm).le
  exact hev
/-- **Almost-sure consistency of the grid minimum conditional asymmetry estimator**: if
$\hat{C}_m(\omega, \mathbf{z}) \xrightarrow{\text{a.s.}} C(\mathbf{z})$ at every grid point
$\mathbf{z} \in \mathcal{G}_{\mathbf{Z}}$, then `gridCondAsymmetryMin G_Z hG (C_hat m ω)` converges
almost surely to `gridCondAsymmetryMin G_Z hG C`. -/
theorem tendsto_gridCondAsymmetryMin_ae {Ω Z : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (G_Z : Finset Z) (hG : G_Z.Nonempty) {C_hat : ℕ → Ω → Z → ℝ} {C : Z → ℝ}
    (hpt : ∀ z ∈ G_Z, ∀ᵐ ω ∂μ, Tendsto (fun m ↦ C_hat m ω z) atTop (𝓝 (C z))) :
    ∀ᵐ ω ∂μ, Tendsto (fun m ↦ gridCondAsymmetryMin G_Z hG (C_hat m ω)) atTop
      (𝓝 (gridCondAsymmetryMin G_Z hG C)) := by
  filter_upwards [(ae_ball_iff G_Z.countable_toSet).mpr hpt] with ω hω
  rw [Metric.tendsto_atTop]; intro ε hε
  refine Filter.eventually_atTop.mp ((eventually_forall_abs_le_of_tendsto G_Z hω hε).mono
    fun m hm ↦ ?_)
  rw [Real.dist_eq, gridCondAsymmetryMin_def, gridCondAsymmetryMin_def]
  exact (abs_inf'_sub_inf'_le G_Z hG (C_hat m ω) C hm).trans_lt (half_lt_self hε)
/-- **Almost-sure consistency of the grid maximum conditional asymmetry estimator**: if
$\hat{C}_m(\omega, \mathbf{z}) \xrightarrow{\text{a.s.}} C(\mathbf{z})$ at every grid point
$\mathbf{z} \in \mathcal{G}_{\mathbf{Z}}$, then `gridCondAsymmetryMax G_Z hG (C_hat m ω)` converges
almost surely to `gridCondAsymmetryMax G_Z hG C`. -/
theorem tendsto_gridCondAsymmetryMax_ae {Ω Z : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (G_Z : Finset Z) (hG : G_Z.Nonempty) {C_hat : ℕ → Ω → Z → ℝ} {C : Z → ℝ}
    (hpt : ∀ z ∈ G_Z, ∀ᵐ ω ∂μ, Tendsto (fun m ↦ C_hat m ω z) atTop (𝓝 (C z))) :
    ∀ᵐ ω ∂μ, Tendsto (fun m ↦ gridCondAsymmetryMax G_Z hG (C_hat m ω)) atTop
      (𝓝 (gridCondAsymmetryMax G_Z hG C)) := by
  filter_upwards [(ae_ball_iff G_Z.countable_toSet).mpr hpt] with ω hω
  rw [Metric.tendsto_atTop]; intro ε hε
  refine Filter.eventually_atTop.mp ((eventually_forall_abs_le_of_tendsto G_Z hω hε).mono
    fun m hm ↦ ?_)
  rw [Real.dist_eq, gridCondAsymmetryMax_def, gridCondAsymmetryMax_def]
  exact (abs_sup'_sub_sup'_le G_Z hG (C_hat m ω) C hm).trans_lt (half_lt_self hε)
/-- **$\varepsilon$-net Lipschitz grid approximation bound for `gridCondAsymmetryMin`**: if
$\mathcal{G}_{\mathbf{Z}} \subseteq \mathcal{Z}$ is an $\varepsilon$-net of $\mathcal{Z}$ and
`pointwiseCondAsymmetry` is $L$-Lipschitz on $\mathcal{Z}$, then the grid minimum approximates the
population `condAsymmetryCoeff` within $L \varepsilon$. -/
theorem abs_gridCondAsymmetryMin_sub_condAsymmetryCoeff_le {Z : Type*} [PseudoMetricSpace Z]
    {G_Z : Finset Z} (hG : G_Z.Nonempty) {f_X f_Y : ℝ → Z → ℝ} {X_supp Y_supp : Z → Set ℝ}
    {Z_supp : Set Z} (hsub : (G_Z : Set Z) ⊆ Z_supp) {L ε : ℝ} (hL : 0 ≤ L)
    (hnet : ∀ z ∈ Z_supp, ∃ g ∈ G_Z, dist z g ≤ ε)
    (hlip : ∀ z₁ ∈ Z_supp, ∀ z₂ ∈ Z_supp,
      |pointwiseCondAsymmetry f_X X_supp f_Y Y_supp z₁ -
        pointwiseCondAsymmetry f_X X_supp f_Y Y_supp z₂| ≤ L * dist z₁ z₂) :
    |gridCondAsymmetryMin G_Z hG (pointwiseCondAsymmetry f_X X_supp f_Y Y_supp) -
      condAsymmetryCoeff f_X X_supp f_Y Y_supp Z_supp| ≤ L * ε := by
  set C := pointwiseCondAsymmetry f_X X_supp f_Y Y_supp
  have hlow : ∀ z ∈ Z_supp, gridCondAsymmetryMin G_Z hG C - L * ε ≤ C z := fun z hz ↦ by
    obtain ⟨g, hg, hdist⟩ := hnet z hz
    have hdiff := (hlip z hz g (hsub hg)).trans (mul_le_mul_of_nonneg_left hdist hL)
    linarith [(abs_le.mp hdiff).1, gridCondAsymmetryMin_le_of_mem hG C hg]
  have hle : condAsymmetryCoeff f_X X_supp f_Y Y_supp Z_supp ≤ gridCondAsymmetryMin G_Z hG C :=
    condAsymmetryCoeff_le_gridCondAsymmetryMin hG hsub
      ⟨_, by rintro _ ⟨z, hz, rfl⟩; exact hlow z hz⟩
  have hge : gridCondAsymmetryMin G_Z hG C - L * ε ≤
      condAsymmetryCoeff f_X X_supp f_Y Y_supp Z_supp := by
    rw [condAsymmetryCoeff_def]
    refine le_csInf ((hG.to_set.mono hsub).image C) ?_
    rintro _ ⟨z, hz, rfl⟩; exact hlow z hz
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
/-- **$\varepsilon$-net Lipschitz grid approximation bound for `gridCondAsymmetryMax`**: if
$\mathcal{G}_{\mathbf{Z}} \subseteq \mathcal{Z}$ is an $\varepsilon$-net of $\mathcal{Z}$ and
`pointwiseCondAsymmetry` is $L$-Lipschitz on $\mathcal{Z}$, then the grid maximum approximates the
population `condAsymmetryCoeffStar` within $L \varepsilon$. -/
theorem abs_gridCondAsymmetryMax_sub_condAsymmetryCoeffStar_le {Z : Type*} [PseudoMetricSpace Z]
    {G_Z : Finset Z} (hG : G_Z.Nonempty) {f_X f_Y : ℝ → Z → ℝ} {X_supp Y_supp : Z → Set ℝ}
    {Z_supp : Set Z} (hsub : (G_Z : Set Z) ⊆ Z_supp) {L ε : ℝ} (hL : 0 ≤ L)
    (hnet : ∀ z ∈ Z_supp, ∃ g ∈ G_Z, dist z g ≤ ε)
    (hlip : ∀ z₁ ∈ Z_supp, ∀ z₂ ∈ Z_supp,
      |pointwiseCondAsymmetry f_X X_supp f_Y Y_supp z₁ -
        pointwiseCondAsymmetry f_X X_supp f_Y Y_supp z₂| ≤ L * dist z₁ z₂) :
    |condAsymmetryCoeffStar f_X X_supp f_Y Y_supp Z_supp -
      gridCondAsymmetryMax G_Z hG (pointwiseCondAsymmetry f_X X_supp f_Y Y_supp)| ≤ L * ε := by
  set C := pointwiseCondAsymmetry f_X X_supp f_Y Y_supp
  have hhi : ∀ z ∈ Z_supp, C z ≤ gridCondAsymmetryMax G_Z hG C + L * ε := fun z hz ↦ by
    obtain ⟨g, hg, hdist⟩ := hnet z hz
    have hdiff := (hlip z hz g (hsub hg)).trans (mul_le_mul_of_nonneg_left hdist hL)
    linarith [(abs_le.mp hdiff).2, le_gridCondAsymmetryMax_of_mem hG C hg]
  have hle : gridCondAsymmetryMax G_Z hG C ≤ condAsymmetryCoeffStar f_X X_supp f_Y Y_supp Z_supp :=
    gridCondAsymmetryMax_le_condAsymmetryCoeffStar hG hsub
      ⟨_, by rintro _ ⟨z, hz, rfl⟩; exact hhi z hz⟩
  have hge : condAsymmetryCoeffStar f_X X_supp f_Y Y_supp Z_supp ≤
      gridCondAsymmetryMax G_Z hG C + L * ε := by
    rw [condAsymmetryCoeffStar_def]
    refine csSup_le ((hG.to_set.mono hsub).image C) ?_
    rintro _ ⟨z, hz, rfl⟩; exact hhi z hz
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
/-- **Combined estimation and discretization error bound for `gridCondAsymmetryMin`**: combining
uniform pointwise estimation accuracy $\eta$ on the finite grid $\mathcal{G}_{\mathbf{Z}}$ with
the $\varepsilon$-net Lipschitz discretization bound yields a total error of at most
$\eta + L \varepsilon$. -/
theorem abs_gridCondAsymmetryMin_est_sub_condAsymmetryCoeff_le {Z : Type*} [PseudoMetricSpace Z]
    {G_Z : Finset Z} (hG : G_Z.Nonempty) {f_X f_Y : ℝ → Z → ℝ} {X_supp Y_supp : Z → Set ℝ}
    {Z_supp : Set Z} {C_hat : Z → ℝ} (hsub : (G_Z : Set Z) ⊆ Z_supp) {η L ε : ℝ} (hL : 0 ≤ L)
    (hest : ∀ z ∈ G_Z, |C_hat z - pointwiseCondAsymmetry f_X X_supp f_Y Y_supp z| ≤ η)
    (hnet : ∀ z ∈ Z_supp, ∃ g ∈ G_Z, dist z g ≤ ε)
    (hlip : ∀ z₁ ∈ Z_supp, ∀ z₂ ∈ Z_supp,
      |pointwiseCondAsymmetry f_X X_supp f_Y Y_supp z₁ -
        pointwiseCondAsymmetry f_X X_supp f_Y Y_supp z₂| ≤ L * dist z₁ z₂) :
    |gridCondAsymmetryMin G_Z hG C_hat - condAsymmetryCoeff f_X X_supp f_Y Y_supp Z_supp| ≤
      η + L * ε := by
  set C := pointwiseCondAsymmetry f_X X_supp f_Y Y_supp
  have hest_min : |gridCondAsymmetryMin G_Z hG C_hat - gridCondAsymmetryMin G_Z hG C| ≤ η := by
    rw [gridCondAsymmetryMin_def, gridCondAsymmetryMin_def]
    exact abs_inf'_sub_inf'_le G_Z hG C_hat C hest
  have hdisc := abs_gridCondAsymmetryMin_sub_condAsymmetryCoeff_le hG hsub hL hnet hlip
  calc |gridCondAsymmetryMin G_Z hG C_hat - condAsymmetryCoeff f_X X_supp f_Y Y_supp Z_supp|
      = |(gridCondAsymmetryMin G_Z hG C_hat - gridCondAsymmetryMin G_Z hG C) +
          (gridCondAsymmetryMin G_Z hG C -
            condAsymmetryCoeff f_X X_supp f_Y Y_supp Z_supp)| := by ring_nf
    _ ≤ |gridCondAsymmetryMin G_Z hG C_hat - gridCondAsymmetryMin G_Z hG C| +
          |gridCondAsymmetryMin G_Z hG C -
            condAsymmetryCoeff f_X X_supp f_Y Y_supp Z_supp| := abs_add_le _ _
    _ ≤ η + L * ε := add_le_add hest_min hdisc
/-- **Combined estimation and discretization error bound for `gridCondAsymmetryMax`**: combining
uniform pointwise estimation accuracy $\eta$ on the finite grid $\mathcal{G}_{\mathbf{Z}}$ with
the $\varepsilon$-net Lipschitz discretization bound yields a total error of at most
$\eta + L \varepsilon$. -/
theorem abs_gridCondAsymmetryMax_est_sub_condAsymmetryCoeffStar_le {Z : Type*} [PseudoMetricSpace Z]
    {G_Z : Finset Z} (hG : G_Z.Nonempty) {f_X f_Y : ℝ → Z → ℝ} {X_supp Y_supp : Z → Set ℝ}
    {Z_supp : Set Z} {C_hat : Z → ℝ} (hsub : (G_Z : Set Z) ⊆ Z_supp) {η L ε : ℝ} (hL : 0 ≤ L)
    (hest : ∀ z ∈ G_Z, |C_hat z - pointwiseCondAsymmetry f_X X_supp f_Y Y_supp z| ≤ η)
    (hnet : ∀ z ∈ Z_supp, ∃ g ∈ G_Z, dist z g ≤ ε)
    (hlip : ∀ z₁ ∈ Z_supp, ∀ z₂ ∈ Z_supp,
      |pointwiseCondAsymmetry f_X X_supp f_Y Y_supp z₁ -
        pointwiseCondAsymmetry f_X X_supp f_Y Y_supp z₂| ≤ L * dist z₁ z₂) :
    |gridCondAsymmetryMax G_Z hG C_hat - condAsymmetryCoeffStar f_X X_supp f_Y Y_supp Z_supp| ≤
      η + L * ε := by
  set C := pointwiseCondAsymmetry f_X X_supp f_Y Y_supp
  have hest_max : |gridCondAsymmetryMax G_Z hG C_hat - gridCondAsymmetryMax G_Z hG C| ≤ η := by
    rw [gridCondAsymmetryMax_def, gridCondAsymmetryMax_def]
    exact abs_sup'_sub_sup'_le G_Z hG C_hat C hest
  have hdisc := abs_gridCondAsymmetryMax_sub_condAsymmetryCoeffStar_le hG hsub hL hnet hlip
  rw [abs_sub_comm] at hdisc
  calc |gridCondAsymmetryMax G_Z hG C_hat - condAsymmetryCoeffStar f_X X_supp f_Y Y_supp Z_supp|
      = |(gridCondAsymmetryMax G_Z hG C_hat - gridCondAsymmetryMax G_Z hG C) +
          (gridCondAsymmetryMax G_Z hG C -
            condAsymmetryCoeffStar f_X X_supp f_Y Y_supp Z_supp)| := by ring_nf
    _ ≤ |gridCondAsymmetryMax G_Z hG C_hat - gridCondAsymmetryMax G_Z hG C| +
          |gridCondAsymmetryMax G_Z hG C -
            condAsymmetryCoeffStar f_X X_supp f_Y Y_supp Z_supp| := abs_add_le _ _
    _ ≤ η + L * ε := add_le_add hest_max hdisc
/-! ### Naive Plug-In Entropy Sample Variance -/
/-- Naive plug-in sample variance of the $2m$ terms $-\log \hat{f}_2(X_i \mid \mathbf{z})$
($0 \le i < m$) and $-\log \hat{f}_1(X_{m+i} \mid \mathbf{z})$ ($0 \le i < m$) around their sample
mean `crossFittedCondEntropy m X f_hat₁ f_hat₂ z`. -/
def naivePlugInEntropyVar {Z : Type*} (m : ℕ) (X : ℕ → ℝ) (f_hat₁ f_hat₂ : ℝ → Z → ℝ) (z : Z) :
    ℝ :=
  (2 * (m : ℝ))⁻¹ * ((∑ i ∈ Finset.range m,
      (-log (f_hat₂ (X i) z) - crossFittedCondEntropy m X f_hat₁ f_hat₂ z) ^ 2) +
    ∑ i ∈ Finset.range m,
      (-log (f_hat₁ (X (m + i)) z) - crossFittedCondEntropy m X f_hat₁ f_hat₂ z) ^ 2)
theorem naivePlugInEntropyVar_def {Z : Type*} (m : ℕ) (X : ℕ → ℝ) (f_hat₁ f_hat₂ : ℝ → Z → ℝ)
    (z : Z) : naivePlugInEntropyVar m X f_hat₁ f_hat₂ z = (2 * (m : ℝ))⁻¹ *
      ((∑ i ∈ Finset.range m,
          (-log (f_hat₂ (X i) z) - crossFittedCondEntropy m X f_hat₁ f_hat₂ z) ^ 2) +
        ∑ i ∈ Finset.range m,
          (-log (f_hat₁ (X (m + i)) z) - crossFittedCondEntropy m X f_hat₁ f_hat₂ z) ^ 2) := by rfl
@[simp, grind =] theorem naivePlugInEntropyVar_apply {Z : Type*} (m : ℕ) (X : ℕ → ℝ)
    (f_hat₁ f_hat₂ : ℝ → Z → ℝ) (z : Z) : naivePlugInEntropyVar m X f_hat₁ f_hat₂ z =
    (2 * (m : ℝ))⁻¹ * ((∑ i ∈ Finset.range m,
        (-log (f_hat₂ (X i) z) - crossFittedCondEntropy m X f_hat₁ f_hat₂ z) ^ 2) +
      ∑ i ∈ Finset.range m,
        (-log (f_hat₁ (X (m + i)) z) - crossFittedCondEntropy m X f_hat₁ f_hat₂ z) ^ 2) := by rfl
/-- `naivePlugInEntropyVar` is always nonnegative. -/
theorem naivePlugInEntropyVar_nonneg {Z : Type*} (m : ℕ) (X : ℕ → ℝ) (f_hat₁ f_hat₂ : ℝ → Z → ℝ)
    (z : Z) : 0 ≤ naivePlugInEntropyVar m X f_hat₁ f_hat₂ z := by
  rw [naivePlugInEntropyVar_def]
  exact mul_nonneg (inv_nonneg.mpr (by positivity))
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
/-- `naivePlugInEntropyVar` vanishes whenever all $2m$ evaluated density values coincide (for
instance under a uniform conditional density on its support). -/
theorem naivePlugInEntropyVar_eq_zero_of_const {Z : Type*} (m : ℕ) (X : ℕ → ℝ)
    (f_hat₁ f_hat₂ : ℝ → Z → ℝ) (z : Z) {c : ℝ}
    (h₂ : ∀ i < m, f_hat₂ (X i) z = c) (h₁ : ∀ i < m, f_hat₁ (X (m + i)) z = c) :
    naivePlugInEntropyVar m X f_hat₁ f_hat₂ z = 0 := by
  rw [naivePlugInEntropyVar_def]; rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hsum_log : ∀ (g : ℕ → ℝ), (∀ i < m, g i = c) →
        ∑ i ∈ Finset.range m, log (g i) = (m : ℝ) * log c := fun g hg ↦ by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [hg i (Finset.mem_range.mp hi)],
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hmean : crossFittedCondEntropy m X f_hat₁ f_hat₂ z = -log c := by
      rw [crossFittedCondEntropy_eq_neg_inv_two_mul_sum, hsum_log _ h₂, hsum_log _ h₁]
      field_simp [hm_ne]; ring
    rw [Finset.sum_eq_zero fun i hi ↦ by
        rw [h₂ i (Finset.mem_range.mp hi), hmean, sub_self, sq_eq_zero_iff],
      Finset.sum_eq_zero fun i hi ↦ by
        rw [h₁ i (Finset.mem_range.mp hi), hmean, sub_self, sq_eq_zero_iff], add_zero, mul_zero]
/-- Naive plug-in sample variance approximating $\sigma_C^2(\mathbf{z}) =
\mathrm{Var}(\hat{C}_{X \rightarrow Y \mid \mathbf{z}})$ via the sample variance of the $2m$ paired
summands $-\log \hat{f}_{X,2}(X_i \mid \mathbf{z}) + \log \hat{f}_{Y,2}(Y_i \mid \mathbf{z})$ and
$-\log \hat{f}_{X,1}(X_{m+i} \mid \mathbf{z}) + \log \hat{f}_{Y,1}(Y_{m+i} \mid \mathbf{z})$ around
their sample mean `crossFittedCondAsymmetry m X Y f_X₁ f_X₂ f_Y₁ f_Y₂ z`. -/
def naivePlugInAsymmetryVar {Z : Type*} (m : ℕ) (X Y : ℕ → ℝ) (f_X₁ f_X₂ f_Y₁ f_Y₂ : ℝ → Z → ℝ)
    (z : Z) : ℝ :=
  (2 * (m : ℝ))⁻¹ * ((∑ i ∈ Finset.range m,
      ((-log (f_X₂ (X i) z) + log (f_Y₂ (Y i) z)) -
        crossFittedCondAsymmetry m X Y f_X₁ f_X₂ f_Y₁ f_Y₂ z) ^ 2) +
    ∑ i ∈ Finset.range m,
      ((-log (f_X₁ (X (m + i)) z) + log (f_Y₁ (Y (m + i)) z)) -
        crossFittedCondAsymmetry m X Y f_X₁ f_X₂ f_Y₁ f_Y₂ z) ^ 2)
theorem naivePlugInAsymmetryVar_def {Z : Type*} (m : ℕ) (X Y : ℕ → ℝ)
    (f_X₁ f_X₂ f_Y₁ f_Y₂ : ℝ → Z → ℝ) (z : Z) :
    naivePlugInAsymmetryVar m X Y f_X₁ f_X₂ f_Y₁ f_Y₂ z = (2 * (m : ℝ))⁻¹ *
      ((∑ i ∈ Finset.range m,
          ((-log (f_X₂ (X i) z) + log (f_Y₂ (Y i) z)) -
            crossFittedCondAsymmetry m X Y f_X₁ f_X₂ f_Y₁ f_Y₂ z) ^ 2) +
        ∑ i ∈ Finset.range m,
          ((-log (f_X₁ (X (m + i)) z) + log (f_Y₁ (Y (m + i)) z)) -
            crossFittedCondAsymmetry m X Y f_X₁ f_X₂ f_Y₁ f_Y₂ z) ^ 2) := by rfl
@[simp, grind =] theorem naivePlugInAsymmetryVar_apply {Z : Type*} (m : ℕ) (X Y : ℕ → ℝ)
    (f_X₁ f_X₂ f_Y₁ f_Y₂ : ℝ → Z → ℝ) (z : Z) :
    naivePlugInAsymmetryVar m X Y f_X₁ f_X₂ f_Y₁ f_Y₂ z = (2 * (m : ℝ))⁻¹ *
      ((∑ i ∈ Finset.range m,
          ((-log (f_X₂ (X i) z) + log (f_Y₂ (Y i) z)) -
            crossFittedCondAsymmetry m X Y f_X₁ f_X₂ f_Y₁ f_Y₂ z) ^ 2) +
        ∑ i ∈ Finset.range m,
          ((-log (f_X₁ (X (m + i)) z) + log (f_Y₁ (Y (m + i)) z)) -
            crossFittedCondAsymmetry m X Y f_X₁ f_X₂ f_Y₁ f_Y₂ z) ^ 2) := by rfl
/-- `naivePlugInAsymmetryVar` is always nonnegative. -/
theorem naivePlugInAsymmetryVar_nonneg {Z : Type*} (m : ℕ) (X Y : ℕ → ℝ)
    (f_X₁ f_X₂ f_Y₁ f_Y₂ : ℝ → Z → ℝ) (z : Z) :
    0 ≤ naivePlugInAsymmetryVar m X Y f_X₁ f_X₂ f_Y₁ f_Y₂ z := by
  rw [naivePlugInAsymmetryVar_def]
  exact mul_nonneg (inv_nonneg.mpr (by positivity))
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
/-- `naivePlugInAsymmetryVar` vanishes whenever all $2m$ paired log-density differences
$\log \hat{f}_{Y,2}(Y_i \mid \mathbf{z}) - \log \hat{f}_{X,2}(X_i \mid \mathbf{z})$ and
$\log \hat{f}_{Y,1}(Y_{m+i} \mid \mathbf{z}) - \log \hat{f}_{X,1}(X_{m+i} \mid \mathbf{z})$ equal
a common constant $c$. -/
theorem naivePlugInAsymmetryVar_eq_zero_of_const {Z : Type*} (m : ℕ) (X Y : ℕ → ℝ)
    (f_X₁ f_X₂ f_Y₁ f_Y₂ : ℝ → Z → ℝ) (z : Z) {c : ℝ}
    (h₂ : ∀ i < m, log (f_Y₂ (Y i) z) - log (f_X₂ (X i) z) = c)
    (h₁ : ∀ i < m, log (f_Y₁ (Y (m + i)) z) - log (f_X₁ (X (m + i)) z) = c) :
    naivePlugInAsymmetryVar m X Y f_X₁ f_X₂ f_Y₁ f_Y₂ z = 0 := by
  rw [naivePlugInAsymmetryVar_def]; rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hs₂ : (∑ i ∈ Finset.range m, log (f_Y₂ (Y i) z)) -
        ∑ i ∈ Finset.range m, log (f_X₂ (X i) z) = (m : ℝ) * c := by
      rw [← Finset.sum_sub_distrib,
        Finset.sum_congr rfl fun i hi ↦ h₂ i (Finset.mem_range.mp hi),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hs₁ : (∑ i ∈ Finset.range m, log (f_Y₁ (Y (m + i)) z)) -
        ∑ i ∈ Finset.range m, log (f_X₁ (X (m + i)) z) = (m : ℝ) * c := by
      rw [← Finset.sum_sub_distrib,
        Finset.sum_congr rfl fun i hi ↦ h₁ i (Finset.mem_range.mp hi),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hmean : crossFittedCondAsymmetry m X Y f_X₁ f_X₂ f_Y₁ f_Y₂ z = c := by
      rw [crossFittedCondAsymmetry_def, crossFittedCondEntropy_eq_neg_inv_two_mul_sum,
        crossFittedCondEntropy_eq_neg_inv_two_mul_sum]
      have hcomb : -((2 * (m : ℝ))⁻¹) * ((∑ i ∈ Finset.range m, log (f_X₂ (X i) z)) +
            ∑ i ∈ Finset.range m, log (f_X₁ (X (m + i)) z)) -
          -((2 * (m : ℝ))⁻¹) * ((∑ i ∈ Finset.range m, log (f_Y₂ (Y i) z)) +
            ∑ i ∈ Finset.range m, log (f_Y₁ (Y (m + i)) z)) =
          (2 * (m : ℝ))⁻¹ * (((∑ i ∈ Finset.range m, log (f_Y₂ (Y i) z)) -
            ∑ i ∈ Finset.range m, log (f_X₂ (X i) z)) +
            ((∑ i ∈ Finset.range m, log (f_Y₁ (Y (m + i)) z)) -
            ∑ i ∈ Finset.range m, log (f_X₁ (X (m + i)) z))) := by ring
      rw [hcomb, hs₂, hs₁]
      field_simp [hm_ne]
      ring
    rw [Finset.sum_eq_zero fun i hi ↦ by
        rw [neg_add_eq_sub, h₂ i (Finset.mem_range.mp hi), hmean, sub_self, sq_eq_zero_iff],
      Finset.sum_eq_zero fun i hi ↦ by
        rw [neg_add_eq_sub, h₁ i (Finset.mem_range.mp hi), hmean, sub_self, sq_eq_zero_iff],
      add_zero, mul_zero]
/-! ### Heteroskedasticity-Adjusted Weighted LOESS and Curse-of-Dimensionality Covering Bound -/
/-- Combined distance-kernel and inverse-variance LOESS weight $w(\mathbf{z}_0, \mathbf{z}) =
W(\mathrm{dist}(\mathbf{z}, \mathbf{z}_0) / h) / \hat{\sigma}_C^2(\mathbf{z})$ for
$\hat{\sigma}_C^2(\mathbf{z}) > 0$ and bandwidth $h > 0$ ($0$ otherwise). -/
def loessWeight {Z : Type*} [PseudoMetricSpace Z] (W : ℝ → ℝ) (h : ℝ) (σ_sq : Z → ℝ) (z₀ z : Z) :
    ℝ :=
  if 0 < σ_sq z ∧ 0 < h then W (dist z z₀ / h) / σ_sq z else 0
theorem loessWeight_def {Z : Type*} [PseudoMetricSpace Z] (W : ℝ → ℝ) (h : ℝ) (σ_sq : Z → ℝ)
    (z₀ z : Z) : loessWeight W h σ_sq z₀ z =
    if 0 < σ_sq z ∧ 0 < h then W (dist z z₀ / h) / σ_sq z else 0 := by rfl
@[simp, grind =] theorem loessWeight_apply {Z : Type*} [PseudoMetricSpace Z] (W : ℝ → ℝ) (h : ℝ)
    (σ_sq : Z → ℝ) (z₀ z : Z) : loessWeight W h σ_sq z₀ z =
    if 0 < σ_sq z ∧ 0 < h then W (dist z z₀ / h) / σ_sq z else 0 := by rfl
theorem loessWeight_of_pos {Z : Type*} [PseudoMetricSpace Z] (W : ℝ → ℝ) {h : ℝ} {σ_sq : Z → ℝ}
    (z₀ : Z) {z : Z} (hσ : 0 < σ_sq z) (hh : 0 < h) :
    loessWeight W h σ_sq z₀ z = W (dist z z₀ / h) / σ_sq z := by
  rw [loessWeight_def]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hσ, hh⟩ hnot
theorem loessWeight_nonneg {Z : Type*} [PseudoMetricSpace Z] {W : ℝ → ℝ} (hW : ∀ u, 0 ≤ W u)
    (h : ℝ) (σ_sq : Z → ℝ) (z₀ z : Z) : 0 ≤ loessWeight W h σ_sq z₀ z := by
  rw [loessWeight_def]; split_ifs with hpos
  · exact div_nonneg (hW _) hpos.1.le
  · exact le_rfl
/-- Weighted local regression (LOESS) smoother $\tilde{C}(\mathbf{z}_0) = (\sum_{\mathbf{z} \in
\mathcal{G}_{\mathbf{Z}}} w(\mathbf{z}_0, \mathbf{z}) \hat{C}(\mathbf{z})) / (\sum_{\mathbf{z} \in
\mathcal{G}_{\mathbf{Z}}} w(\mathbf{z}_0, \mathbf{z}))$. -/
def weightedLoessFit {Z : Type*} [PseudoMetricSpace Z] (G_Z : Finset Z) (W : ℝ → ℝ) (h : ℝ)
    (σ_sq C_hat : Z → ℝ) (z₀ : Z) : ℝ :=
  (∑ z ∈ G_Z, loessWeight W h σ_sq z₀ z * C_hat z) / ∑ z ∈ G_Z, loessWeight W h σ_sq z₀ z
theorem weightedLoessFit_def {Z : Type*} [PseudoMetricSpace Z] (G_Z : Finset Z) (W : ℝ → ℝ) (h : ℝ)
    (σ_sq C_hat : Z → ℝ) (z₀ : Z) : weightedLoessFit G_Z W h σ_sq C_hat z₀ =
    (∑ z ∈ G_Z, loessWeight W h σ_sq z₀ z * C_hat z) / ∑ z ∈ G_Z, loessWeight W h σ_sq z₀ z := by
  rfl
@[simp, grind =] theorem weightedLoessFit_apply {Z : Type*} [PseudoMetricSpace Z] (G_Z : Finset Z)
    (W : ℝ → ℝ) (h : ℝ) (σ_sq C_hat : Z → ℝ) (z₀ : Z) : weightedLoessFit G_Z W h σ_sq C_hat z₀ =
    (∑ z ∈ G_Z, loessWeight W h σ_sq z₀ z * C_hat z) / ∑ z ∈ G_Z, loessWeight W h σ_sq z₀ z := by
  rfl
/-- If the pointwise asymmetry estimate equals a constant $c$ at every grid point
$\mathbf{z} \in \mathcal{G}_{\mathbf{Z}}$ and the total LOESS weight at $\mathbf{z}_0$ is nonzero,
then `weightedLoessFit` reproduces $c$. -/
theorem weightedLoessFit_const {Z : Type*} [PseudoMetricSpace Z] (G_Z : Finset Z) (W : ℝ → ℝ)
    (h : ℝ) (σ_sq C_hat : Z → ℝ) (z₀ : Z) {c : ℝ}
    (hW_ne : ∑ z ∈ G_Z, loessWeight W h σ_sq z₀ z ≠ 0) (hC : ∀ z ∈ G_Z, C_hat z = c) :
    weightedLoessFit G_Z W h σ_sq C_hat z₀ = c := by
  rw [weightedLoessFit_def]
  have hnum : ∑ z ∈ G_Z, loessWeight W h σ_sq z₀ z * C_hat z =
      (∑ z ∈ G_Z, loessWeight W h σ_sq z₀ z) * c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun z hz ↦ by rw [hC z hz]
  rw [hnum, mul_div_cancel_left₀ c hW_ne]
/-- **Local Lipschitz smoothing approximation bound for `weightedLoessFit`**: when the distance
kernel $W \ge 0$ is supported on $[0, 1]$ ($W(u) = 0$ for $u > 1$), the bandwidth $h > 0$ yields
positive total weight at $\mathbf{z}_0$, and $\hat{C}$ is locally $L$-Lipschitz around
$\mathbf{z}_0$ on $\mathcal{G}_{\mathbf{Z}} \cap \bar{B}(\mathbf{z}_0, h)$, the weighted LOESS
smoother satisfies $|\tilde{C}(\mathbf{z}_0) - \hat{C}(\mathbf{z}_0)| \le L h$. -/
theorem abs_weightedLoessFit_sub_le {Z : Type*} [PseudoMetricSpace Z] (G_Z : Finset Z) {W : ℝ → ℝ}
    {h L : ℝ} (σ_sq C_hat : Z → ℝ) (z₀ : Z) (hh : 0 < h) (hL : 0 ≤ L) (hW_nn : ∀ u, 0 ≤ W u)
    (hW_supp : ∀ u, 1 < u → W u = 0) (hW_pos : 0 < ∑ z ∈ G_Z, loessWeight W h σ_sq z₀ z)
    (hlip : ∀ z ∈ G_Z, dist z z₀ ≤ h → |C_hat z - C_hat z₀| ≤ L * dist z z₀) :
    |weightedLoessFit G_Z W h σ_sq C_hat z₀ - C_hat z₀| ≤ L * h := by
  set S : ℝ := ∑ z ∈ G_Z, loessWeight W h σ_sq z₀ z
  have hsub : weightedLoessFit G_Z W h σ_sq C_hat z₀ - C_hat z₀ =
      (∑ z ∈ G_Z, loessWeight W h σ_sq z₀ z * (C_hat z - C_hat z₀)) / S := by
    rw [weightedLoessFit_def, eq_div_iff hW_pos.ne', sub_mul, div_mul_cancel₀ _ hW_pos.ne',
      mul_comm (C_hat z₀), Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  have hterm : ∀ z ∈ G_Z,
      |loessWeight W h σ_sq z₀ z * (C_hat z - C_hat z₀)| ≤
        loessWeight W h σ_sq z₀ z * (L * h) := fun z hz ↦ by
    have hw_nn : 0 ≤ loessWeight W h σ_sq z₀ z := loessWeight_nonneg hW_nn h σ_sq z₀ z
    rcases le_or_gt (dist z z₀) h with hd | hd
    · rw [abs_mul, abs_of_nonneg hw_nn]
      exact mul_le_mul_of_nonneg_left
        ((hlip z hz hd).trans (mul_le_mul_of_nonneg_left hd hL)) hw_nn
    · have hw_zero : loessWeight W h σ_sq z₀ z = 0 := by
        rw [loessWeight_def]
        split_ifs with hpos
        · rw [hW_supp _ ((one_lt_div hh).mpr hd), zero_div]
        · rfl
      rw [hw_zero, zero_mul, abs_zero, zero_mul]
  rw [hsub, abs_div, abs_of_pos hW_pos, div_le_iff₀ hW_pos]
  calc |∑ z ∈ G_Z, loessWeight W h σ_sq z₀ z * (C_hat z - C_hat z₀)|
      ≤ ∑ z ∈ G_Z, |loessWeight W h σ_sq z₀ z * (C_hat z - C_hat z₀)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ G_Z, loessWeight W h σ_sq z₀ z * (L * h) := Finset.sum_le_sum hterm
    _ = L * h * S := by rw [← Finset.sum_mul, mul_comm]
/-- Standard error $\widehat{\mathrm{SE}}(\tilde{C}(\mathbf{z}_0)) = \sqrt{\sum_{\mathbf{z} \in
\mathcal{G}_{\mathbf{Z}}} w(\mathbf{z}_0, \mathbf{z})^2 \hat{\sigma}_C^2(\mathbf{z})} /
\sum_{\mathbf{z} \in \mathcal{G}_{\mathbf{Z}}} w(\mathbf{z}_0, \mathbf{z})$ of the weighted LOESS
estimator at $\mathbf{z}_0$. -/
def weightedLoessSE {Z : Type*} [PseudoMetricSpace Z] (G_Z : Finset Z) (W : ℝ → ℝ) (h : ℝ)
    (σ_sq : Z → ℝ) (z₀ : Z) : ℝ :=
  sqrt (∑ z ∈ G_Z, (loessWeight W h σ_sq z₀ z) ^ 2 * σ_sq z) / ∑ z ∈ G_Z, loessWeight W h σ_sq z₀ z
theorem weightedLoessSE_def {Z : Type*} [PseudoMetricSpace Z] (G_Z : Finset Z) (W : ℝ → ℝ) (h : ℝ)
    (σ_sq : Z → ℝ) (z₀ : Z) : weightedLoessSE G_Z W h σ_sq z₀ =
    sqrt (∑ z ∈ G_Z, (loessWeight W h σ_sq z₀ z) ^ 2 * σ_sq z) /
      ∑ z ∈ G_Z, loessWeight W h σ_sq z₀ z := by rfl
@[simp, grind =] theorem weightedLoessSE_apply {Z : Type*} [PseudoMetricSpace Z] (G_Z : Finset Z)
    (W : ℝ → ℝ) (h : ℝ) (σ_sq : Z → ℝ) (z₀ : Z) : weightedLoessSE G_Z W h σ_sq z₀ =
    sqrt (∑ z ∈ G_Z, (loessWeight W h σ_sq z₀ z) ^ 2 * σ_sq z) /
      ∑ z ∈ G_Z, loessWeight W h σ_sq z₀ z := by rfl
theorem weightedLoessSE_nonneg {Z : Type*} [PseudoMetricSpace Z] (G_Z : Finset Z) {W : ℝ → ℝ}
    (hW : ∀ u, 0 ≤ W u) (h : ℝ) (σ_sq : Z → ℝ) (z₀ : Z) : 0 ≤ weightedLoessSE G_Z W h σ_sq z₀ := by
  rw [weightedLoessSE_def]
  exact div_nonneg (sqrt_nonneg _) (Finset.sum_nonneg fun z _ ↦ loessWeight_nonneg hW h σ_sq z₀ z)
/-- Two-sided $100(1 - \alpha)\%$ weighted LOESS confidence interval $[\hat{C} - z_{1-\alpha/2}
\cdot \widehat{\mathrm{SE}}, \hat{C} + z_{1-\alpha/2} \cdot \widehat{\mathrm{SE}}]$. -/
def loessConfidenceInterval (C_hat z_crit se : ℝ) : Set ℝ :=
  Set.Icc (C_hat - z_crit * se) (C_hat + z_crit * se)
theorem loessConfidenceInterval_def (C_hat z_crit se : ℝ) : loessConfidenceInterval C_hat z_crit se
    = Set.Icc (C_hat - z_crit * se) (C_hat + z_crit * se) := by rfl
@[simp, grind =] theorem loessConfidenceInterval_apply (C_hat z_crit se : ℝ) :
    loessConfidenceInterval C_hat z_crit se = Set.Icc (C_hat - z_crit * se) (C_hat + z_crit * se) :=
  by rfl
/-- Membership in `loessConfidenceInterval C_hat z_crit se` is equivalent to $|c - \hat{C}| \le
z_{1-\alpha/2} \cdot \widehat{\mathrm{SE}}$. -/
theorem mem_loessConfidenceInterval_iff {C_hat z_crit se c : ℝ} :
    c ∈ loessConfidenceInterval C_hat z_crit se ↔ |c - C_hat| ≤ z_crit * se := by
  rw [loessConfidenceInterval_def, Set.mem_Icc, abs_le]
  constructor <;> intro h <;> constructor <;> linarith
/-- The point estimate $\hat{C}$ belongs to `loessConfidenceInterval C_hat z_crit se` whenever
$z_{\mathrm{crit}} \ge 0$ and $\mathrm{se} \ge 0$. -/
theorem self_mem_loessConfidenceInterval {C_hat z_crit se : ℝ} (hz : 0 ≤ z_crit) (hse : 0 ≤ se) :
    C_hat ∈ loessConfidenceInterval C_hat z_crit se := by
  rw [mem_loessConfidenceInterval_iff, sub_self, abs_zero]; exact mul_nonneg hz hse
/-- One-sided lower confidence region $(\hat{C} - z_{1-\alpha} \cdot \widehat{\mathrm{SE}}, \infty)$
for testing $H_1 : C_{X \rightarrow Y \mid \mathbf{Z}} > 0$ under contracting dynamics. -/
def loessContractingCI (C_hat z_crit se : ℝ) : Set ℝ := Set.Ioi (C_hat - z_crit * se)
theorem loessContractingCI_def (C_hat z_crit se : ℝ) : loessContractingCI C_hat z_crit se = Set.Ioi
    (C_hat - z_crit * se) := by rfl
@[simp, grind =] theorem loessContractingCI_apply (C_hat z_crit se : ℝ) : loessContractingCI C_hat
    z_crit se = Set.Ioi (C_hat - z_crit * se) := by rfl
/-- One-sided upper confidence region $(-\infty, \hat{C}^\star + z_{1-\alpha} \cdot
\widehat{\mathrm{SE}})$ for testing $H_1 : C^\star_{X \rightarrow Y \mid \mathbf{Z}} < 0$ under
expanding dynamics. -/
def loessExpandingCI (C_hat z_crit se : ℝ) : Set ℝ := Set.Iio (C_hat + z_crit * se)
theorem loessExpandingCI_def (C_hat z_crit se : ℝ) : loessExpandingCI C_hat z_crit se = Set.Iio
    (C_hat + z_crit * se) := by rfl
@[simp, grind =] theorem loessExpandingCI_apply (C_hat z_crit se : ℝ) : loessExpandingCI C_hat
    z_crit se = Set.Iio (C_hat + z_crit * se) := by rfl
/-- Rejection of the contracting null hypothesis ($c \le 0$) when the lower confidence bound is
strictly positive. -/
theorem pos_of_mem_loessConfidenceInterval_of_lower_pos {C_hat z_crit se : ℝ}
    (hlow : 0 < C_hat - z_crit * se) {c : ℝ} (hc : c ∈ loessConfidenceInterval C_hat z_crit se) :
    0 < c := by
  rw [loessConfidenceInterval_def] at hc; exact lt_of_lt_of_le hlow hc.1
/-- Rejection of the expanding null hypothesis ($c \ge 0$) when the upper confidence bound is
strictly negative. -/
theorem neg_of_mem_loessConfidenceInterval_of_upper_neg {C_hat z_crit se : ℝ}
    (hhi : C_hat + z_crit * se < 0) {c : ℝ} (hc : c ∈ loessConfidenceInterval C_hat z_crit se) :
    c < 0 := by
  rw [loessConfidenceInterval_def] at hc; exact lt_of_le_of_lt hc.2 hhi
/-- Rescaling the variance function $\sigma^2(\mathbf{z})$ by a positive constant $\kappa > 0$
rescales `loessWeight` by $\kappa^{-1}$. -/
theorem loessWeight_const_mul_var {Z : Type*} [PseudoMetricSpace Z] (W : ℝ → ℝ) (h : ℝ)
    (σ_sq : Z → ℝ) {κ : ℝ} (hκ : 0 < κ) (z₀ z : Z) :
    loessWeight W h (fun w ↦ κ * σ_sq w) z₀ z = κ⁻¹ * loessWeight W h σ_sq z₀ z := by
  rw [loessWeight_def, loessWeight_def]
  have hiff : (0 < κ * σ_sq z ∧ 0 < h) ↔ (0 < σ_sq z ∧ 0 < h) :=
    and_congr_left fun _ ↦ mul_pos_iff_of_pos_left hκ
  split_ifs with h1 h2 h2
  · rw [div_mul_eq_div_div_swap, div_eq_inv_mul]
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rw [mul_zero]
/-- **Proportional heteroskedasticity invariance of `weightedLoessFit`**: if the naive plug-in
variance proxy $\hat{\sigma}_C^2(\mathbf{z}) = \kappa \sigma_C^2(\mathbf{z})$ captures the relative
heteroskedasticity structure up to any positive proportionality constant $\kappa > 0$, the weighted
LOESS smoother `weightedLoessFit` is completely invariant. -/
theorem weightedLoessFit_const_mul_var {Z : Type*} [PseudoMetricSpace Z] (G_Z : Finset Z)
    (W : ℝ → ℝ) (h : ℝ) (σ_sq C_hat : Z → ℝ) {κ : ℝ} (hκ : 0 < κ) (z₀ : Z) :
    weightedLoessFit G_Z W h (fun w ↦ κ * σ_sq w) C_hat z₀ =
      weightedLoessFit G_Z W h σ_sq C_hat z₀ := by
  rw [weightedLoessFit_def, weightedLoessFit_def]
  simp_rw [loessWeight_const_mul_var W h σ_sq hκ z₀, mul_assoc, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (inv_ne_zero hκ.ne')
/-- **Proportional variance scaling of `weightedLoessSE`**: rescaling the variance function
$\sigma^2(\mathbf{z})$ by any positive constant $\kappa > 0$ multiplies the weighted LOESS
standard error by $\sqrt{\kappa}$. -/
theorem weightedLoessSE_const_mul_var {Z : Type*} [PseudoMetricSpace Z] (G_Z : Finset Z)
    (W : ℝ → ℝ) (h : ℝ) (σ_sq : Z → ℝ) {κ : ℝ} (hκ : 0 < κ) (z₀ : Z) :
    weightedLoessSE G_Z W h (fun w ↦ κ * σ_sq w) z₀ =
      sqrt κ * weightedLoessSE G_Z W h σ_sq z₀ := by
  rw [weightedLoessSE_def, weightedLoessSE_def]
  have hnum : ∑ z ∈ G_Z, (loessWeight W h (fun w ↦ κ * σ_sq w) z₀ z) ^ 2 * (κ * σ_sq z) =
      κ⁻¹ * ∑ z ∈ G_Z, (loessWeight W h σ_sq z₀ z) ^ 2 * σ_sq z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [loessWeight_const_mul_var W h σ_sq hκ z₀ z, mul_pow]
    have hκ_ne : κ ≠ 0 := hκ.ne'
    field_simp [hκ_ne]
  have hden : ∑ z ∈ G_Z, loessWeight W h (fun w ↦ κ * σ_sq w) z₀ z =
      κ⁻¹ * ∑ z ∈ G_Z, loessWeight W h σ_sq z₀ z := by
    simp_rw [loessWeight_const_mul_var W h σ_sq hκ z₀, ← Finset.mul_sum]
  rw [hnum, hden, sqrt_mul (inv_nonneg.mpr hκ.le), mul_div_mul_comm]
  have hscale : sqrt κ⁻¹ / κ⁻¹ = sqrt κ := by
    rw [sqrt_inv, div_inv_eq_mul, inv_mul_eq_div, div_sqrt]
  rw [hscale]
private lemma lpeWeight_zero_eq {ι : Type*} (s : Finset ι) (wt t : ι → ℝ) (h x : ℝ) (i : ι)
    (hwt : ∑ w ∈ s, wt w ≠ 0) :
    ProbabilityTheory.lpeWeight 0 s wt t h x i = wt i / ∑ w ∈ s, wt w := by
  set M : Matrix (Fin 1) (Fin 1) ℝ := ProbabilityTheory.lpeGramMatrix 0 s wt t h x
  have hM00 : M 0 0 = ∑ w ∈ s, wt w := by
    change ProbabilityTheory.lpeGramMatrix 0 s wt t h x 0 0 = ∑ w ∈ s, wt w
    simp [ProbabilityTheory.lpeGramMatrix_apply, ProbabilityTheory.lpeBasisVec_apply]
  have hdet : IsUnit M.det := by
    rw [Matrix.det_unique, Fin.default_eq_zero, hM00]
    exact hwt.isUnit
  have hmul : (M * M⁻¹) 0 0 = 1 := by
    rw [Matrix.mul_nonsing_inv M hdet, Matrix.one_apply_eq]
  have hinv00 : M⁻¹ 0 0 = (∑ w ∈ s, wt w)⁻¹ := by
    have h1 : M 0 0 * M⁻¹ 0 0 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_one] using hmul
    rw [hM00] at h1
    exact eq_inv_of_mul_eq_one_right h1
  rw [ProbabilityTheory.lpeWeight_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
  change wt i * (M⁻¹ 0 0 * ProbabilityTheory.lpeBasisVec 0 ((t i - x) / h) 0) =
    wt i / ∑ w ∈ s, wt w
  simp only [ProbabilityTheory.lpeBasisVec_apply, Fin.val_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, hinv00, div_eq_mul_inv, inv_one, mul_one]
/-- `weightedLoessFit` is an instance of the canonical `ProbabilityTheory.linearSmoother` with
normalized distance-kernel and inverse-variance weights. -/
theorem weightedLoessFit_eq_linearSmoother {Z : Type*} [PseudoMetricSpace Z] (G_Z : Finset Z)
    (W : ℝ → ℝ) (h : ℝ) (σ_sq C_hat : Z → ℝ) (z₀ : Z) :
    weightedLoessFit G_Z W h σ_sq C_hat z₀ =
      ProbabilityTheory.linearSmoother
        (fun z : G_Z ↦ loessWeight W h σ_sq z₀ z / ∑ w ∈ G_Z, loessWeight W h σ_sq z₀ w)
        (fun z : G_Z ↦ C_hat z) := by
  rw [weightedLoessFit_def, ProbabilityTheory.linearSmoother_apply, Finset.sum_div,
    ← Finset.sum_coe_sort G_Z]
  exact Finset.sum_congr rfl fun z _ ↦ (div_mul_eq_mul_div _ _ _).symm
/-- On a real evaluation grid with nonzero total LOESS weight, `weightedLoessFit` coincides with
the degree-$0$ local-polynomial smoother formed from `ProbabilityTheory.lpeWeight`. -/
theorem weightedLoessFit_eq_sum_lpeWeight_zero (G_Z : Finset ℝ) (W : ℝ → ℝ) (h : ℝ)
    (σ_sq C_hat : ℝ → ℝ) (z₀ : ℝ) (hW_ne : ∑ w ∈ G_Z, loessWeight W h σ_sq z₀ w ≠ 0) :
    weightedLoessFit G_Z W h σ_sq C_hat z₀ =
      ∑ z ∈ G_Z,
        ProbabilityTheory.lpeWeight 0 G_Z (fun w ↦ loessWeight W h σ_sq z₀ w) id h z₀ z *
          C_hat z := by
  rw [weightedLoessFit_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [lpeWeight_zero_eq G_Z _ id h z₀ z hW_ne, div_mul_eq_mul_div]
/-! ### Local-Polynomial Weighted LOESS Smoothing and Standard Error -/
/-- Degree-$k$ local-polynomial weighted LOESS equivalent kernel weight built directly from
`ProbabilityTheory.lpeWeight` with distance-kernel and inverse-variance weights `loessWeight`. -/
def localPolyLoessWeight (k : ℕ) (G_Z : Finset ℝ) (W : ℝ → ℝ) (h : ℝ) (σ_sq : ℝ → ℝ)
    (z₀ z : ℝ) : ℝ :=
  ProbabilityTheory.lpeWeight k G_Z (fun w ↦ loessWeight W h σ_sq z₀ w) id h z₀ z
theorem localPolyLoessWeight_def (k : ℕ) (G_Z : Finset ℝ) (W : ℝ → ℝ) (h : ℝ) (σ_sq : ℝ → ℝ)
    (z₀ z : ℝ) : localPolyLoessWeight k G_Z W h σ_sq z₀ z =
    ProbabilityTheory.lpeWeight k G_Z (fun w ↦ loessWeight W h σ_sq z₀ w) id h z₀ z := by rfl
@[simp, grind =] theorem localPolyLoessWeight_apply (k : ℕ) (G_Z : Finset ℝ) (W : ℝ → ℝ) (h : ℝ)
    (σ_sq : ℝ → ℝ) (z₀ z : ℝ) : localPolyLoessWeight k G_Z W h σ_sq z₀ z =
    ProbabilityTheory.lpeWeight k G_Z (fun w ↦ loessWeight W h σ_sq z₀ w) id h z₀ z := by rfl
/-- Degree-$k$ local-polynomial weighted LOESS smoother $\tilde{C}_k(z_0) = \sum_{z \in
\mathcal{G}_Z} W_k(z_0, z) \hat{C}(z)$ built from `localPolyLoessWeight`. -/
def localPolyLoessFit (k : ℕ) (G_Z : Finset ℝ) (W : ℝ → ℝ) (h : ℝ) (σ_sq C_hat : ℝ → ℝ)
    (z₀ : ℝ) : ℝ :=
  ∑ z ∈ G_Z, localPolyLoessWeight k G_Z W h σ_sq z₀ z * C_hat z
theorem localPolyLoessFit_def (k : ℕ) (G_Z : Finset ℝ) (W : ℝ → ℝ) (h : ℝ) (σ_sq C_hat : ℝ → ℝ)
    (z₀ : ℝ) : localPolyLoessFit k G_Z W h σ_sq C_hat z₀ =
    ∑ z ∈ G_Z, localPolyLoessWeight k G_Z W h σ_sq z₀ z * C_hat z := by rfl
@[simp, grind =] theorem localPolyLoessFit_apply (k : ℕ) (G_Z : Finset ℝ) (W : ℝ → ℝ) (h : ℝ)
    (σ_sq C_hat : ℝ → ℝ) (z₀ : ℝ) : localPolyLoessFit k G_Z W h σ_sq C_hat z₀ =
    ∑ z ∈ G_Z, localPolyLoessWeight k G_Z W h σ_sq z₀ z * C_hat z := by rfl
/-- Standard error $\widehat{\mathrm{SE}}(\tilde{C}_k(z_0)) = \sqrt{\sum_{z \in \mathcal{G}_Z}
W_k(z_0, z)^2 \hat{\sigma}_C^2(z)}$ of the degree-$k$ local-polynomial weighted LOESS smoother. -/
def localPolyLoessSE (k : ℕ) (G_Z : Finset ℝ) (W : ℝ → ℝ) (h : ℝ) (σ_sq : ℝ → ℝ) (z₀ : ℝ) : ℝ :=
  sqrt (∑ z ∈ G_Z, (localPolyLoessWeight k G_Z W h σ_sq z₀ z) ^ 2 * σ_sq z)
theorem localPolyLoessSE_def (k : ℕ) (G_Z : Finset ℝ) (W : ℝ → ℝ) (h : ℝ) (σ_sq : ℝ → ℝ)
    (z₀ : ℝ) : localPolyLoessSE k G_Z W h σ_sq z₀ =
    sqrt (∑ z ∈ G_Z, (localPolyLoessWeight k G_Z W h σ_sq z₀ z) ^ 2 * σ_sq z) := by rfl
@[simp, grind =] theorem localPolyLoessSE_apply (k : ℕ) (G_Z : Finset ℝ) (W : ℝ → ℝ) (h : ℝ)
    (σ_sq : ℝ → ℝ) (z₀ : ℝ) : localPolyLoessSE k G_Z W h σ_sq z₀ =
    sqrt (∑ z ∈ G_Z, (localPolyLoessWeight k G_Z W h σ_sq z₀ z) ^ 2 * σ_sq z) := by rfl
/-- At degree $k = 0$ with nonzero total LOESS weight, `localPolyLoessFit` agrees exactly with
`weightedLoessFit`. -/
theorem localPolyLoessFit_zero_eq_weightedLoessFit (G_Z : Finset ℝ) (W : ℝ → ℝ) (h : ℝ)
    (σ_sq C_hat : ℝ → ℝ) (z₀ : ℝ) (hW_ne : ∑ w ∈ G_Z, loessWeight W h σ_sq z₀ w ≠ 0) :
    localPolyLoessFit 0 G_Z W h σ_sq C_hat z₀ = weightedLoessFit G_Z W h σ_sq C_hat z₀ := by
  rw [localPolyLoessFit_def]
  simp_rw [localPolyLoessWeight_def]
  exact (weightedLoessFit_eq_sum_lpeWeight_zero G_Z W h σ_sq C_hat z₀ hW_ne).symm
/-- At degree $k = 0$ with positive total LOESS weight, `localPolyLoessSE` agrees exactly with
`weightedLoessSE`. -/
theorem localPolyLoessSE_zero_eq_weightedLoessSE (G_Z : Finset ℝ) (W : ℝ → ℝ) (h : ℝ)
    (σ_sq : ℝ → ℝ) (z₀ : ℝ) (hW_pos : 0 < ∑ w ∈ G_Z, loessWeight W h σ_sq z₀ w) :
    localPolyLoessSE 0 G_Z W h σ_sq z₀ = weightedLoessSE G_Z W h σ_sq z₀ := by
  set S : ℝ := ∑ w ∈ G_Z, loessWeight W h σ_sq z₀ w
  rw [localPolyLoessSE_def, weightedLoessSE_def]
  have hsum : ∑ z ∈ G_Z, (localPolyLoessWeight 0 G_Z W h σ_sq z₀ z) ^ 2 * σ_sq z =
      (∑ z ∈ G_Z, (loessWeight W h σ_sq z₀ z) ^ 2 * σ_sq z) / S ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [localPolyLoessWeight_def, lpeWeight_zero_eq G_Z _ id h z₀ z hW_pos.ne', div_pow,
      div_mul_eq_mul_div]
  rw [hsum, sqrt_div' _ (sq_nonneg S), sqrt_sq hW_pos.le]
/-- **Exact affine reproduction for `localPolyLoessFit`**: whenever $k \ge 1$, $h \ne 0$, and the
local-polynomial Gram matrix is invertible, `localPolyLoessFit` reproduces any affine function
$z \mapsto a + b z$ exactly at $z_0$. -/
theorem localPolyLoessFit_affine {k : ℕ} (hk : 1 ≤ k) (G_Z : Finset ℝ) (W : ℝ → ℝ) {h : ℝ}
    (hh : h ≠ 0) (σ_sq C_hat : ℝ → ℝ) (z₀ : ℝ) {a b : ℝ}
    (hdet : IsUnit (ProbabilityTheory.lpeGramMatrix k G_Z
      (fun w ↦ loessWeight W h σ_sq z₀ w) id h z₀).det)
    (hC : ∀ z ∈ G_Z, C_hat z = a + b * z) :
    localPolyLoessFit k G_Z W h σ_sq C_hat z₀ = a + b * z₀ := by
  have hsum1 : ∑ z ∈ G_Z, localPolyLoessWeight k G_Z W h σ_sq z₀ z = 1 :=
    ProbabilityTheory.sum_lpeWeight_eq_one hdet
  have hsum_lin : ∑ z ∈ G_Z, (z - z₀) * localPolyLoessWeight k G_Z W h σ_sq z₀ z = 0 := by
    simpa [pow_one] using
      ProbabilityTheory.sum_sub_pow_mul_lpeWeight_eq_zero hdet hh (r := 1) le_rfl hk
  rw [localPolyLoessFit_def]
  have hsplit : ∑ z ∈ G_Z, localPolyLoessWeight k G_Z W h σ_sq z₀ z * C_hat z =
      (a + b * z₀) * (∑ z ∈ G_Z, localPolyLoessWeight k G_Z W h σ_sq z₀ z) +
        b * (∑ z ∈ G_Z, (z - z₀) * localPolyLoessWeight k G_Z W h σ_sq z₀ z) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [hC z hz]; ring
  rw [hsplit, hsum1, hsum_lin, mul_one, mul_zero, add_zero]
/-- **Second-order local approximation bound for `localPolyLoessFit`**: when $k \ge 1$, the
distance kernel $W$ vanishes outside $[0, 1]$, the local-polynomial Gram matrix is invertible, and
$\hat{C}$ satisfies a second-order Taylor remainder bound
$|\hat{C}(z) - (\hat{C}(z_0) + d (z - z_0))| \le \tfrac{1}{2} M_2 (z - z_0)^2$ on
$\mathcal{G}_Z \cap [z_0 - h, z_0 + h]$, the smoothing bias is bounded by
$\tfrac{1}{2} M_2 h^2 \sum_{z \in \mathcal{G}_Z} |W_k(z_0, z)|$. -/
theorem abs_localPolyLoessFit_sub_le_of_second_order {k : ℕ} (hk : 1 ≤ k) (G_Z : Finset ℝ)
    {W : ℝ → ℝ} {h d M₂ : ℝ} (σ_sq C_hat : ℝ → ℝ) (z₀ : ℝ) (hh : 0 < h) (hM₂ : 0 ≤ M₂)
    (hW_supp : ∀ u, 1 < u → W u = 0)
    (hdet : IsUnit (ProbabilityTheory.lpeGramMatrix k G_Z
      (fun w ↦ loessWeight W h σ_sq z₀ w) id h z₀).det)
    (htaylor : ∀ z ∈ G_Z, dist z z₀ ≤ h →
      |C_hat z - (C_hat z₀ + d * (z - z₀))| ≤ (1 / 2 : ℝ) * M₂ * (z - z₀) ^ 2) :
    |localPolyLoessFit k G_Z W h σ_sq C_hat z₀ - C_hat z₀| ≤
      (1 / 2 : ℝ) * M₂ * h ^ 2 * ∑ z ∈ G_Z, |localPolyLoessWeight k G_Z W h σ_sq z₀ z| := by
  have hsum1 : ∑ z ∈ G_Z, localPolyLoessWeight k G_Z W h σ_sq z₀ z = 1 :=
    ProbabilityTheory.sum_lpeWeight_eq_one hdet
  have hsum_lin : ∑ z ∈ G_Z, (z - z₀) * localPolyLoessWeight k G_Z W h σ_sq z₀ z = 0 := by
    simpa [pow_one] using
      ProbabilityTheory.sum_sub_pow_mul_lpeWeight_eq_zero hdet hh.ne' (r := 1) le_rfl hk
  have hrem : localPolyLoessFit k G_Z W h σ_sq C_hat z₀ - C_hat z₀ =
      ∑ z ∈ G_Z,
        localPolyLoessWeight k G_Z W h σ_sq z₀ z * (C_hat z - (C_hat z₀ + d * (z - z₀))) := by
    have hexp : ∑ z ∈ G_Z,
        localPolyLoessWeight k G_Z W h σ_sq z₀ z * (C_hat z - (C_hat z₀ + d * (z - z₀))) =
        (∑ z ∈ G_Z, localPolyLoessWeight k G_Z W h σ_sq z₀ z * C_hat z) -
          (C_hat z₀ * (∑ z ∈ G_Z, localPolyLoessWeight k G_Z W h σ_sq z₀ z) +
            d * (∑ z ∈ G_Z, (z - z₀) * localPolyLoessWeight k G_Z W h σ_sq z₀ z)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hexp, localPolyLoessFit_def, hsum1, hsum_lin, mul_one, mul_zero, add_zero]
  have hterm : ∀ z ∈ G_Z,
      |localPolyLoessWeight k G_Z W h σ_sq z₀ z * (C_hat z - (C_hat z₀ + d * (z - z₀)))| ≤
        |localPolyLoessWeight k G_Z W h σ_sq z₀ z| * ((1 / 2 : ℝ) * M₂ * h ^ 2) := fun z hz ↦ by
    rcases le_or_gt (dist z z₀) h with hd | hd
    · rw [abs_mul]
      have hsq : (z - z₀) ^ 2 ≤ h ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (z - z₀), Real.dist_eq z z₀ ▸ hd])
          (Real.dist_eq z z₀ ▸ hd)
      have hrem_le : |C_hat z - (C_hat z₀ + d * (z - z₀))| ≤ (1 / 2 : ℝ) * M₂ * h ^ 2 :=
        (htaylor z hz hd).trans (mul_le_mul_of_nonneg_left hsq (by positivity))
      exact mul_le_mul_of_nonneg_left hrem_le (abs_nonneg _)
    · have hw0 : loessWeight W h σ_sq z₀ z = 0 := by
        rw [loessWeight_def]
        split_ifs with hpos
        · rw [hW_supp _ ((one_lt_div hh).mpr hd), zero_div]
        · rfl
      have hlpe0 : localPolyLoessWeight k G_Z W h σ_sq z₀ z = 0 := by
        rw [localPolyLoessWeight_def, ProbabilityTheory.lpeWeight_apply, hw0, zero_mul]
      rw [hlpe0, zero_mul, abs_zero, zero_mul]
  rw [hrem]
  calc |∑ z ∈ G_Z,
          localPolyLoessWeight k G_Z W h σ_sq z₀ z * (C_hat z - (C_hat z₀ + d * (z - z₀)))|
      ≤ ∑ z ∈ G_Z,
          |localPolyLoessWeight k G_Z W h σ_sq z₀ z * (C_hat z - (C_hat z₀ + d * (z - z₀)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ G_Z, |localPolyLoessWeight k G_Z W h σ_sq z₀ z| * ((1 / 2 : ℝ) * M₂ * h ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (1 / 2 : ℝ) * M₂ * h ^ 2 * ∑ z ∈ G_Z, |localPolyLoessWeight k G_Z W h σ_sq z₀ z| := by
        rw [← Finset.sum_mul, mul_comm]
private lemma lpeGramMatrix_const_mul {ι : Type*} (k : ℕ) (s : Finset ι) (wt t : ι → ℝ)
    (c h x : ℝ) :
    ProbabilityTheory.lpeGramMatrix k s (fun i ↦ c * wt i) t h x =
      c • ProbabilityTheory.lpeGramMatrix k s wt t h x := by
  ext r col
  simp only [ProbabilityTheory.lpeGramMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
private lemma matrix_inv_smul_eq {k : ℕ} (c : ℝ) (hc : c ≠ 0)
    (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  rw [Matrix.inv_def, Matrix.inv_def, Matrix.det_smul, Matrix.adjugate_smul, Fintype.card_fin,
    Nat.add_sub_cancel, smul_smul, smul_smul, Ring.inverse_eq_inv']
  congr 1
  rw [pow_succ, mul_inv, mul_inv]
  calc (c ^ k)⁻¹ * c⁻¹ * A.det⁻¹ * c ^ k
      = ((c ^ k)⁻¹ * c ^ k) * (c⁻¹ * A.det⁻¹) := by ring
    _ = c⁻¹ * A.det⁻¹ := by rw [inv_mul_cancel₀ (pow_ne_zero k hc), one_mul]
/-- **Proportional heteroskedasticity invariance of `localPolyLoessWeight`**: rescaling the
variance function $\sigma^2(z)$ by any positive constant $\kappa > 0$ leaves the degree-$k$
local-polynomial weighted LOESS weights completely unchanged. -/
theorem localPolyLoessWeight_const_mul_var (k : ℕ) (G_Z : Finset ℝ) (W : ℝ → ℝ) (h : ℝ)
    (σ_sq : ℝ → ℝ) {κ : ℝ} (hκ : 0 < κ) (z₀ z : ℝ) :
    localPolyLoessWeight k G_Z W h (fun w ↦ κ * σ_sq w) z₀ z =
      localPolyLoessWeight k G_Z W h σ_sq z₀ z := by
  set M := ProbabilityTheory.lpeGramMatrix k G_Z (fun w ↦ loessWeight W h σ_sq z₀ w) id h z₀
  set v := ProbabilityTheory.lpeBasisVec k ((id z - z₀) / h)
  rw [localPolyLoessWeight_def, localPolyLoessWeight_def, ProbabilityTheory.lpeWeight_apply,
    ProbabilityTheory.lpeWeight_apply]
  have hw : (fun w ↦ loessWeight W h (fun u ↦ κ * σ_sq u) z₀ w) =
      fun w ↦ κ⁻¹ * loessWeight W h σ_sq z₀ w := by
    funext w; exact loessWeight_const_mul_var W h σ_sq hκ z₀ w
  rw [hw, lpeGramMatrix_const_mul, matrix_inv_smul_eq κ⁻¹ (inv_ne_zero hκ.ne'), inv_inv,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, loessWeight_const_mul_var W h σ_sq hκ z₀ z]
  change κ⁻¹ * loessWeight W h σ_sq z₀ z * (κ * (Matrix.mulVec M⁻¹ v) 0) =
    loessWeight W h σ_sq z₀ z * (Matrix.mulVec M⁻¹ v) 0
  calc κ⁻¹ * loessWeight W h σ_sq z₀ z * (κ * (Matrix.mulVec M⁻¹ v) 0)
      = (κ⁻¹ * κ) * (loessWeight W h σ_sq z₀ z * (Matrix.mulVec M⁻¹ v) 0) := by ring
    _ = loessWeight W h σ_sq z₀ z * (Matrix.mulVec M⁻¹ v) 0 := by
        rw [inv_mul_cancel₀ hκ.ne', one_mul]
/-- **Proportional heteroskedasticity invariance of `localPolyLoessFit`**: rescaling the variance
function $\sigma^2(z)$ by any positive constant $\kappa > 0$ leaves the degree-$k$
local-polynomial weighted LOESS smoother completely invariant. -/
theorem localPolyLoessFit_const_mul_var (k : ℕ) (G_Z : Finset ℝ) (W : ℝ → ℝ) (h : ℝ)
    (σ_sq C_hat : ℝ → ℝ) {κ : ℝ} (hκ : 0 < κ) (z₀ : ℝ) :
    localPolyLoessFit k G_Z W h (fun w ↦ κ * σ_sq w) C_hat z₀ =
      localPolyLoessFit k G_Z W h σ_sq C_hat z₀ := by
  rw [localPolyLoessFit_def, localPolyLoessFit_def]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [localPolyLoessWeight_const_mul_var k G_Z W h σ_sq hκ]
/-- **Proportional variance scaling of `localPolyLoessSE`**: rescaling the variance function
$\sigma^2(z)$ by any positive constant $\kappa > 0$ multiplies the degree-$k$ local-polynomial
weighted LOESS standard error by $\sqrt{\kappa}$. -/
theorem localPolyLoessSE_const_mul_var (k : ℕ) (G_Z : Finset ℝ) (W : ℝ → ℝ) (h : ℝ)
    (σ_sq : ℝ → ℝ) {κ : ℝ} (hκ : 0 < κ) (z₀ : ℝ) :
    localPolyLoessSE k G_Z W h (fun w ↦ κ * σ_sq w) z₀ =
      sqrt κ * localPolyLoessSE k G_Z W h σ_sq z₀ := by
  rw [localPolyLoessSE_def, localPolyLoessSE_def]
  have hsum : ∑ z ∈ G_Z,
        (localPolyLoessWeight k G_Z W h (fun w ↦ κ * σ_sq w) z₀ z) ^ 2 * (κ * σ_sq z) =
      κ * ∑ z ∈ G_Z, (localPolyLoessWeight k G_Z W h σ_sq z₀ z) ^ 2 * σ_sq z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [localPolyLoessWeight_const_mul_var k G_Z W h σ_sq hκ z₀ z]; ring
  rw [hsum, sqrt_mul hκ.le]
/-- **Curse-of-dimensionality exponential grid-size lower bound**: in covariate dimension $d$
(modeled on `Fin d → ℝ` with the supremum metric), any finite evaluation grid
$\mathcal{G}_{\mathbf{Z}}$ whose closed $\varepsilon$-balls cover $[0, L]^d$ ($L \ge 0$,
$\varepsilon > 0$) must have cardinality at least $(L / (2\varepsilon))^d$. -/
theorem pow_div_two_mul_le_card_grid_of_cover (d : ℕ) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε)
    (G_Z : Finset (Fin d → ℝ))
    (hcov : Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L) ⊆
      ⋃ g ∈ G_Z, Metric.closedBall g ε) :
    (L / (2 * ε)) ^ d ≤ (G_Z.card : ℝ) := by
  have h2ε : 0 < 2 * ε := by positivity
  have hcube : volume (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) L) =
      ENNReal.ofReal (L ^ d) := by
    rw [MeasureTheory.volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Real.volume_Icc, sub_zero, ← ENNReal.ofReal_pow hL]
  have hball : ∀ g : Fin d → ℝ, volume (Metric.closedBall g ε) = ENNReal.ofReal ((2 * ε) ^ d) := by
    intro g
    have heq : Metric.closedBall g ε =
        Set.pi Set.univ fun i : Fin d ↦ Set.Icc (g i - ε) (g i + ε) :=
      (closedBall_pi _ hε.le).trans (Set.pi_congr rfl fun _ _ ↦ Real.closedBall_eq_Icc)
    rw [heq, MeasureTheory.volume_pi_pi]
    simp_rw [Real.volume_Icc, show ∀ i : Fin d, (g i + ε) - (g i - ε) = 2 * ε by intro; ring]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow h2ε.le]
  have hvol : ENNReal.ofReal (L ^ d) ≤ ENNReal.ofReal ((G_Z.card : ℝ) * (2 * ε) ^ d) := by
    calc ENNReal.ofReal (L ^ d)
        = volume (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) L) := hcube.symm
      _ ≤ volume (⋃ g ∈ G_Z, Metric.closedBall g ε) := measure_mono hcov
      _ ≤ ∑ g ∈ G_Z, volume (Metric.closedBall g ε) := measure_biUnion_finset_le G_Z _
      _ = ENNReal.ofReal ((G_Z.card : ℝ) * (2 * ε) ^ d) := by
          rw [Finset.sum_congr rfl fun g _ ↦ hball g, Finset.sum_const, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [div_pow, div_le_iff₀ (pow_pos h2ε d)]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol
/-- **Concrete non-vacuity witness for weighted LOESS, local-linear smoothing, and grid covering**:
on the three-point grid $\mathcal{G}_Z = \{0, 1/2, 1\}$ with triangular kernel
$W(u) = \max(0, 1 - |u|)$, bandwidth $h = 1$, strictly positive non-constant variance profile
$\sigma^2(z) = 1 + z$, and affine profile $\hat{C}(z) = 5 + z$ centered at $z_0 = 1/2$, the
local-linear Gram matrix is invertible, `localPolyLoessFit` reproduces $\hat{C}(1/2)$,
`weightedLoessSE` is strictly positive, $0$ lies outside the weighted LOESS confidence interval,
and the lifted $1$-dimensional grid satisfies `pow_div_two_mul_le_card_grid_of_cover`. -/
theorem exists_grid_loess_witness :
    ∃ (G_Z : Finset ℝ) (W : ℝ → ℝ) (h : ℝ) (σ_sq C_hat : ℝ → ℝ) (z₀ : ℝ)
      (G₁ : Finset (Fin 1 → ℝ)),
      G_Z = {0, (1 / 2 : ℝ), 1} ∧
      W = (fun u ↦ max 0 (1 - |u|)) ∧
      h = 1 ∧
      (∃ z₁ ∈ G_Z, ∃ z₂ ∈ G_Z, σ_sq z₁ ≠ σ_sq z₂) ∧
      (∃ a b : ℝ, b ≠ 0 ∧ ∀ z ∈ G_Z, C_hat z = a + b * z) ∧
      IsUnit (ProbabilityTheory.lpeGramMatrix 1 G_Z
        (fun w ↦ loessWeight W h σ_sq z₀ w) id h z₀).det ∧
      localPolyLoessFit 1 G_Z W h σ_sq C_hat z₀ = C_hat z₀ ∧
      0 < weightedLoessSE G_Z W h σ_sq z₀ ∧
      (0 : ℝ) ∉ loessConfidenceInterval (weightedLoessFit G_Z W h σ_sq C_hat z₀) 2
        (weightedLoessSE G_Z W h σ_sq z₀) ∧
      (Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) ⊆
        ⋃ g ∈ G₁, Metric.closedBall g (1 / 4 : ℝ)) ∧
      ((1 : ℝ) / (2 * (1 / 4 : ℝ))) ^ 1 ≤ (G₁.card : ℝ) := by
  let G_Z : Finset ℝ := {0, (1 / 2 : ℝ), 1}
  let W : ℝ → ℝ := fun u ↦ max 0 (1 - |u|)
  let h : ℝ := 1
  let σ_sq : ℝ → ℝ := fun z ↦ 1 + z
  let C_hat : ℝ → ℝ := fun z ↦ 5 + z
  let z₀ : ℝ := 1 / 2
  let G₁ : Finset (Fin 1 → ℝ) := {fun _ ↦ 0, fun _ ↦ (1 / 2 : ℝ), fun _ ↦ 1}
  have hsum : ∀ f : ℝ → ℝ, ∑ z ∈ G_Z, f z = f 0 + f (1 / 2) + f 1 := fun f ↦ by
    change ∑ z ∈ ({0, (1 / 2 : ℝ), 1} : Finset ℝ), f z = f 0 + f (1 / 2) + f 1
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc] <;> norm_num
  have hw0 : loessWeight W h σ_sq z₀ 0 = 1 / 2 := by
    rw [loessWeight_of_pos W z₀ (by norm_num [σ_sq]) (by norm_num [h])]
    simp [W, h, σ_sq, z₀, Real.dist_eq]; norm_num
  have hwh : loessWeight W h σ_sq z₀ (1 / 2) = 2 / 3 := by
    rw [loessWeight_of_pos W z₀ (by norm_num [σ_sq]) (by norm_num [h])]
    simp [W, h, σ_sq, z₀]; norm_num
  have hw1 : loessWeight W h σ_sq z₀ 1 = 1 / 4 := by
    rw [loessWeight_of_pos W z₀ (by norm_num [σ_sq]) (by norm_num [h])]
    simp [W, h, σ_sq, z₀, Real.dist_eq]; norm_num
  have hdet : IsUnit (ProbabilityTheory.lpeGramMatrix 1 G_Z
      (fun w ↦ loessWeight W h σ_sq z₀ w) id h z₀).det := by
    rw [Matrix.det_fin_two]
    have h00 : ProbabilityTheory.lpeGramMatrix 1 G_Z
        (fun w ↦ loessWeight W h σ_sq z₀ w) id h z₀ 0 0 = 17 / 12 := by
      rw [ProbabilityTheory.lpeGramMatrix_apply, hsum]
      simp only [ProbabilityTheory.lpeBasisVec_apply, Fin.val_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, hw0, hwh, hw1]
      norm_num
    have h01 : ProbabilityTheory.lpeGramMatrix 1 G_Z
        (fun w ↦ loessWeight W h σ_sq z₀ w) id h z₀ 0 1 = -1 / 8 := by
      rw [ProbabilityTheory.lpeGramMatrix_apply, hsum]
      simp only [ProbabilityTheory.lpeBasisVec_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, id_eq, hw0, hwh, hw1, h, z₀]
      norm_num
    have h10 : ProbabilityTheory.lpeGramMatrix 1 G_Z
        (fun w ↦ loessWeight W h σ_sq z₀ w) id h z₀ 1 0 = -1 / 8 := by
      rw [ProbabilityTheory.lpeGramMatrix_apply, hsum]
      simp only [ProbabilityTheory.lpeBasisVec_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, id_eq, hw0, hwh, hw1, h, z₀]
      norm_num
    have h11 : ProbabilityTheory.lpeGramMatrix 1 G_Z
        (fun w ↦ loessWeight W h σ_sq z₀ w) id h z₀ 1 1 = 3 / 16 := by
      rw [ProbabilityTheory.lpeGramMatrix_apply, hsum]
      simp only [ProbabilityTheory.lpeBasisVec_apply, Fin.val_one, pow_one, Nat.factorial_one,
        Nat.cast_one, div_one, id_eq, hw0, hwh, hw1, h, z₀]
      norm_num
    rw [h00, h01, h10, h11]
    exact (by norm_num : (17 / 12 : ℝ) * (3 / 16) - (-1 / 8) * (-1 / 8) ≠ 0).isUnit
  have hfit_lin : localPolyLoessFit 1 G_Z W h σ_sq C_hat z₀ = C_hat z₀ := by
    have hlin := localPolyLoessFit_affine (k := 1) le_rfl G_Z W (by norm_num [h]) σ_sq C_hat z₀
      (a := 5) (b := 1) hdet (fun z _ ↦ by simp [C_hat])
    simpa [C_hat] using hlin
  have hW_sum : ∑ z ∈ G_Z, loessWeight W h σ_sq z₀ z = 17 / 12 := by
    rw [hsum, hw0, hwh, hw1]; norm_num
  have hse_eq : weightedLoessSE G_Z W h σ_sq z₀ = sqrt (25 / 24) / (17 / 12) := by
    rw [weightedLoessSE_def, hsum, hW_sum, hw0, hwh, hw1]
    simp only [σ_sq]; norm_num
  have hfit_eq : weightedLoessFit G_Z W h σ_sq C_hat z₀ = 92 / 17 := by
    rw [weightedLoessFit_def, hsum, hW_sum, hw0, hwh, hw1]
    simp only [C_hat]; norm_num
  have hse_pos : 0 < weightedLoessSE G_Z W h σ_sq z₀ := by
    rw [hse_eq]; positivity
  have hzero_not_mem : (0 : ℝ) ∉ loessConfidenceInterval
      (weightedLoessFit G_Z W h σ_sq C_hat z₀) 2 (weightedLoessSE G_Z W h σ_sq z₀) := by
    intro hmem
    have hsqrt_lt : sqrt (25 / 24 : ℝ) < 2 := by
      have : sqrt (25 / 24 : ℝ) < sqrt 4 := sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h4 : sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
      linarith
    have hlow : 0 < weightedLoessFit G_Z W h σ_sq C_hat z₀ -
        2 * weightedLoessSE G_Z W h σ_sq z₀ := by
      rw [hfit_eq, hse_eq]; linarith
    exact lt_irrefl (0 : ℝ) (pos_of_mem_loessConfidenceInterval_of_lower_pos hlow hmem)
  have hcov : Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) ⊆
      ⋃ g ∈ G₁, Metric.closedBall g (1 / 4 : ℝ) := by
    intro x hx
    have hx0 : 0 ≤ x 0 ∧ x 0 ≤ 1 := hx 0 (Set.mem_univ 0)
    rw [Set.mem_iUnion₂]
    by_cases h1 : x 0 ≤ 1 / 4
    · refine ⟨fun _ ↦ 0, by simp [G₁], ?_⟩
      rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num)]
      intro i; rw [Fin.eq_zero i, Real.dist_eq, sub_zero, abs_of_nonneg hx0.1]; exact h1
    · by_cases h2 : x 0 ≤ 3 / 4
      · refine ⟨fun _ ↦ 1 / 2, by simp [G₁], ?_⟩
        rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num)]
        intro i; rw [Fin.eq_zero i, Real.dist_eq, abs_le]; constructor <;> linarith
      · refine ⟨fun _ ↦ 1, by simp [G₁], ?_⟩
        rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num)]
        intro i; rw [Fin.eq_zero i, Real.dist_eq, abs_le]; constructor <;> linarith
  refine ⟨G_Z, W, h, σ_sq, C_hat, z₀, G₁, rfl, rfl, rfl,
    ⟨0, by simp [G_Z], 1, by simp [G_Z], by norm_num [σ_sq]⟩,
    ⟨5, 1, one_ne_zero, fun z _ ↦ by simp [C_hat]⟩, hdet, hfit_lin, hse_pos, hzero_not_mem, hcov,
    pow_div_two_mul_le_card_grid_of_cover 1 (L := 1) (ε := 1 / 4) (by norm_num) (by norm_num) G₁
      hcov⟩
end Papers.arxiv_2502_10317
end
