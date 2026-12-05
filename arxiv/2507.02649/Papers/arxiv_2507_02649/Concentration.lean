module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunder Ram Krishnan, "Restricted
   Quasiconvexity Isometry Property for Symmetric $\alpha$-Stable Random Matrices",
   arXiv:2507.02649v1, https://arxiv.org/abs/2507.02649v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02649.Basic
public import TauCeti.Probability.Distributions.Stable.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.RandomMatrix.SpectralConcentration
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Stable.Asymptotics
import TauCeti.Probability.Distributions.Stable.Operations

/-!
# Linear Combinations and Concentration of Empirical Fractional Moments for $S\alpha S$ Variables

Formalization of the linear-combination stability law (Section 2, line 224) and Lemma 2.2
(`\label{lem:concentration}`, lines 228–345) from Sunder Ram Krishnan, *Restricted Quasiconvexity
Isometry Property for Symmetric $\alpha$-Stable Random Matrices* (`arXiv:2507.02649`):

1. **Stability under linear combinations**: If $\omega_1, \dots, \omega_N$ are independent
   $S\alpha S(\gamma)$ random variables ($0 < \alpha \le 2$, $\gamma \ge 0$) and
   $x \in \mathbb{R}^N$, then $\sum_{j=1}^N \omega_j x_j \sim S\alpha S(\gamma \|x\|_\alpha)$
   (`hasLaw_dotProduct_stableMeasure`), and for $0 < p < \alpha$ its $p$-th absolute moment is
   $C_{\alpha,p} (\gamma \|x\|_\alpha)^p$ (`integral_abs_dotProduct_rpow_stableMeasure`).
2. **Row independence for random $S\alpha S$ matrices**: If $\Omega \in \mathbb{R}^{M \times N}$
   has i.i.d. $S\alpha S(\gamma)$ entries, the row inner products
   $(\Omega x)_1, \dots, (\Omega x)_M$ are independent $S\alpha S(\gamma \|x\|_\alpha)$ variables
   (`iIndepFun_row_dotProduct`, `hasLaw_row_dotProduct_stableMeasure`).
3. **Power-law tail and truncated moment decay**: Uniform power-law tail bound
   $\mathbb{P}(|X| > t) \le C_{\mathrm{tail}}(\alpha) \gamma^\alpha t^{-\alpha}$ (`sas_abs_tail_le`)
   and truncated fractional moment decay
   $\mathbb{E}[|X|^p \mathbf{1}_{\{|X|^p > T\}}] \le K_{\alpha,p,\gamma} T^{1 - \alpha/p}$
   (`integral_tailTrunc_rpow_le`).
4. **Truncation concentration (Lemma 2.2)**: Decomposition into bounded part $Y_i^{\le T}$
   (Hoeffding bound `hoeffding_boundedTrunc_bound`) and tail part $Y_i^{> T}$ (Markov bound
   `markov_tailTrunc_bound`), balancing $T = \varepsilon^{-1/(\alpha/p - 1)} M^{1/4}$ to establish
   `concentration_empirical_frac_moment_explicit` and `concentration_empirical_frac_moment`.

## Main declarations

- `Papers.«arxiv-2507.02649».hasLaw_dotProduct_stableMeasure`
- `Papers.«arxiv-2507.02649».integral_abs_dotProduct_rpow_stableMeasure`
- `Papers.«arxiv-2507.02649».iIndepFun_row_dotProduct`
- `Papers.«arxiv-2507.02649».hasLaw_row_dotProduct_stableMeasure`
- `Papers.«arxiv-2507.02649».sasTailConst`, `Papers.«arxiv-2507.02649».sas_abs_tail_le`
- `Papers.«arxiv-2507.02649».conTailMomentConst`,
  `Papers.«arxiv-2507.02649».integral_tailTrunc_rpow_le`
- `Papers.«arxiv-2507.02649».conBaseExp`, `Papers.«arxiv-2507.02649».conExponent`,
  `Papers.«arxiv-2507.02649».conConst`, `Papers.«arxiv-2507.02649».conThreshold`
- `Papers.«arxiv-2507.02649».concentration_empirical_frac_moment_explicit`
- `Papers.«arxiv-2507.02649».concentration_empirical_frac_moment`

## Source correspondence

- `sample.tex`: linear-combination stability and fractional moment
  identity (line 224), and Lemma 2.2 (`\label{lem:concentration}`, lines 228–345).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2507_02649

/-! ### 1. Linear combinations of independent $S\alpha S(\gamma)$ random variables -/

section LinearCombinations

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma iIndepFun_comp_measurable {ι : Type*} {β γ : ι → Type*}
    {mβ : ∀ i, MeasurableSpace (β i)} {mγ : ∀ i, MeasurableSpace (γ i)}
    {f : ∀ i, Ω → β i} (hf : iIndepFun f P) (g : ∀ i, β i → γ i)
    (hg : ∀ i, Measurable (g i)) :
    iIndepFun (fun i ω ↦ g i (f i ω)) P := by
  intro s f_1 hsets
  refine hf s fun i hi ↦ ?_
  have h1 : MeasurableSet[(mγ i).comap (fun ω ↦ g i (f i ω))] (f_1 i) := hsets i hi
  exact MeasurableSpace.comap_mono (hg i).comap_le _ (by
    rw [MeasurableSpace.comap_comp]
    exact h1)

private lemma stableS1Location_zero_beta (α : ℝ) (s : ℝ≥0) (m : ℝ) :
    TauCeti.Probability.stableS1Location α 0 s m = m := by
  by_cases hα1 : α = 1
  · subst hα1
    simp [TauCeti.Probability.stableS1Location_one]
  · simp [TauCeti.Probability.stableS1Location_of_ne_one hα1]

private lemma sum_abs_rpow_insert_rpow {α : ℝ} (hα : 0 < α) {J : Type*} [DecidableEq J]
    (s : Finset J) {a : J} (ha : a ∉ s) (x : J → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    (γ * (∑ j ∈ insert a s, |x j| ^ α) ^ (1 / α)) ^ α =
      (|x a| * γ) ^ α + (γ * (∑ j ∈ s, |x j| ^ α) ^ (1 / α)) ^ α := by
  have hsum_s : 0 ≤ ∑ j ∈ s, |x j| ^ α :=
    Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) α
  have hsum_ins : 0 ≤ |x a| ^ α + ∑ j ∈ s, |x j| ^ α :=
    add_nonneg (Real.rpow_nonneg (abs_nonneg _) α) hsum_s
  rw [Finset.sum_insert ha,
    Real.mul_rpow hγ (Real.rpow_nonneg hsum_ins _),
    ← Real.rpow_mul hsum_ins, one_div_mul_cancel hα.ne', Real.rpow_one,
    Real.mul_rpow (abs_nonneg _) hγ,
    Real.mul_rpow hγ (Real.rpow_nonneg hsum_s _),
    ← Real.rpow_mul hsum_s, one_div_mul_cancel hα.ne', Real.rpow_one]
  ring

private lemma hasLaw_finset_sum_mul_stableMeasure [IsProbabilityMeasure P]
    {α γ : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hγ : 0 ≤ γ)
    {J : Type*} (s : Finset J) {w : J → Ω → ℝ} (hw_indep : iIndepFun w P)
    (hw : ∀ j, HasLaw (w j) (TauCeti.Probability.stableMeasure α 0 ⟨γ, hγ⟩ 0) P)
    (x : J → ℝ) :
    HasLaw (fun ω ↦ ∑ j ∈ s, w j ω * x j)
      (TauCeti.Probability.stableMeasure α 0
        ⟨γ * (∑ j ∈ s, |x j| ^ α) ^ (1 / α),
          mul_nonneg hγ (Real.rpow_nonneg
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) α) _)⟩ 0) P := by
  classical
  have hterm_law : ∀ j : J,
      HasLaw (fun ω ↦ w j ω * x j)
        (TauCeti.Probability.stableMeasure α 0
          ⟨|x j| * γ, mul_nonneg (abs_nonneg _) hγ⟩ 0) P := by
    intro j
    have haff := TauCeti.Probability.hasLaw_affine_stableMeasure (a := 0) (b := x j)
      (Or.inr ⟨⟨hα0, hα2⟩, by simp⟩) (hw j)
    have hfun : (fun ω ↦ 0 + x j * w j ω) = fun ω ↦ w j ω * x j := by
      ext ω; ring
    have hscale : (‖x j‖₊ * ⟨γ, hγ⟩ : ℝ≥0) = ⟨|x j| * γ, mul_nonneg (abs_nonneg _) hγ⟩ := by
      ext
      exact congrArg (· * γ) (coe_nnNorm (x j))
    simpa only [hfun, mul_zero, add_zero, hscale] using haff
  have hterm_indep : iIndepFun (fun j ω ↦ w j ω * x j) P :=
    iIndepFun_comp_measurable hw_indep (fun j t ↦ t * x j)
      (fun j ↦ measurable_id.mul measurable_const)
  induction s using Finset.induction_on with
  | empty =>
    let s₀ : ℝ≥0 := ⟨γ * (∑ j ∈ (∅ : Finset J), |x j| ^ α) ^ (1 / α),
      mul_nonneg hγ (Real.rpow_nonneg
        (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) α) _)⟩
    have hscale0 : s₀ = (0 : ℝ≥0) := by
      ext
      dsimp [s₀]
      simp [inv_ne_zero hα0.ne']
      rfl
    change HasLaw (fun ω ↦ ∑ j ∈ (∅ : Finset J), w j ω * x j)
      (TauCeti.Probability.stableMeasure α 0 s₀ 0) P
    rw [hscale0, TauCeti.Probability.stableMeasure_zero_scale ⟨hα0, hα2⟩ (by simp) 0]
    refine ⟨aemeasurable_const, ?_⟩
    ext t ht
    by_cases h0 : (0 : ℝ) ∈ t <;> simp [h0]
  | @insert a s ha ih =>
    have hind_as : IndepFun (fun ω ↦ ∑ j ∈ s, w j ω * x j) (fun ω ↦ w a ω * x a) P := by
      have h :=
        hterm_indep.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hterm_law j).aemeasurable) ha
      have hsum_fn : (∑ j ∈ s, fun ω ↦ w j ω * x j) = fun ω ↦ ∑ j ∈ s, w j ω * x j := by
        ext ω; simp
      rwa [hsum_fn] at h
    let s_prev : ℝ≥0 := ⟨γ * (∑ j ∈ s, |x j| ^ α) ^ (1 / α),
      mul_nonneg hγ (Real.rpow_nonneg
        (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) α) _)⟩
    let s_a : ℝ≥0 := ⟨|x a| * γ, mul_nonneg (abs_nonneg _) hγ⟩
    let sins : ℝ≥0 := ⟨γ * (∑ j ∈ insert a s, |x j| ^ α) ^ (1 / α),
      mul_nonneg hγ (Real.rpow_nonneg
        (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) α) _)⟩
    have hadd := hind_as.hasLaw_add_stableMeasure ih (hterm_law a) ⟨hα0, hα2⟩
      (by simp) (by simp) (by simp) (β := 0) (s := sins) (m := 0)
      (by
        dsimp [sins]
        rw [add_comm]
        exact sum_abs_rpow_insert_rpow hα0 s ha x hγ)
      (by simp)
      (by
        change TauCeti.Probability.stableS1Location α 0 sins 0 =
          TauCeti.Probability.stableS1Location α 0 s_prev 0 +
            TauCeti.Probability.stableS1Location α 0 s_a 0
        simp only [stableS1Location_zero_beta, add_zero])
    have hsum_eq :
        ((fun ω ↦ ∑ j ∈ s, w j ω * x j) + fun ω ↦ w a ω * x a) =
          fun ω ↦ ∑ j ∈ insert a s, w j ω * x j := by
      ext ω
      simp [Finset.sum_insert ha, add_comm]
    change HasLaw (fun ω ↦ ∑ j ∈ insert a s, w j ω * x j)
      (TauCeti.Probability.stableMeasure α 0 sins 0) P
    simpa only [hsum_eq, add_zero] using hadd

/-- Linear combinations of independent $S\alpha S(\gamma)$ variables are $S\alpha S$:
if $\omega_1, \dots, \omega_N \stackrel{\text{i.i.d.}}{\sim} S\alpha S(\gamma)$
($0 < \alpha \le 2$, $\gamma \ge 0$) and $x \in \mathbb{R}^N$, then
$\sum_{j} \omega_j x_j \sim S\alpha S(\gamma \|x\|_\alpha)$. -/
theorem hasLaw_dotProduct_stableMeasure [IsProbabilityMeasure P]
    {α γ : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hγ : 0 ≤ γ)
    {J : Type*} [Fintype J] {w : J → Ω → ℝ} (hw_indep : iIndepFun w P)
    (hw : ∀ j, HasLaw (w j) (TauCeti.Probability.stableMeasure α 0 ⟨γ, hγ⟩ 0) P)
    (x : J → ℝ) :
    HasLaw (fun ω ↦ ∑ j : J, w j ω * x j)
      (TauCeti.Probability.stableMeasure α 0
        ⟨γ * lpQuasiNorm α x, mul_nonneg hγ (lpQuasiNorm_nonneg α x)⟩ 0) P :=
  hasLaw_finset_sum_mul_stableMeasure hα0 hα2 hγ Finset.univ hw_indep hw x

/-- Fractional moment identity for a linear combination of independent $S\alpha S(\gamma)$
variables ($0 < p < \alpha \le 2$, $\gamma \ge 0$):
$\mathbb{E}\left[\left|\sum_{j} \omega_j x_j\right|^p\right] =
C_{\alpha,p} (\gamma \|x\|_\alpha)^p$. -/
theorem integral_abs_dotProduct_rpow_stableMeasure [IsProbabilityMeasure P]
    {α γ p : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hγ : 0 ≤ γ) (hp0 : 0 < p) (hpα : p < α)
    {J : Type*} [Fintype J] {w : J → Ω → ℝ} (hw_indep : iIndepFun w P)
    (hw : ∀ j, HasLaw (w j) (TauCeti.Probability.stableMeasure α 0 ⟨γ, hγ⟩ 0) P)
    (x : J → ℝ) :
    ∫ ω, |∑ j : J, w j ω * x j| ^ p ∂P = sasMomentConst α p * (γ * lpQuasiNorm α x) ^ p := by
  have hlaw := hasLaw_dotProduct_stableMeasure hα0 hα2 hγ hw_indep hw x
  have hmom := hlaw.integral_abs_sub_rpow_stableMeasure ⟨hα0, hα2⟩ hp0 hpα
  simp only [sub_zero] at hmom
  rw [hmom, sasMomentConst_def]
  change (γ * lpQuasiNorm α x) ^ p * 2 ^ p * Real.Gamma ((p + 1) / 2) * Real.Gamma (1 - p / α) /
      (√Real.pi * Real.Gamma (1 - p / 2)) =
    2 ^ p * Real.Gamma ((p + 1) / 2) * Real.Gamma (1 - p / α) /
      (√Real.pi * Real.Gamma (1 - p / 2)) * (γ * lpQuasiNorm α x) ^ p
  ring

/-- For a random matrix $\Omega \in \mathbb{R}^{M \times N}$ with independent entries and any
fixed vector $x \in \mathbb{R}^N$, the row inner products $(\Omega x)_1, \dots, (\Omega x)_M$
are mutually independent. -/
theorem iIndepFun_row_dotProduct [IsProbabilityMeasure P] {M N : ℕ}
    {Ω_rand : Ω → Matrix (Fin M) (Fin N) ℝ}
    (h_meas : ∀ (i : Fin M) (j : Fin N), AEMeasurable (fun ω ↦ Ω_rand ω i j) P)
    (h_indep : iIndepFun (fun (ij : Fin M × Fin N) ω ↦ Ω_rand ω ij.1 ij.2) P)
    (x : Fin N → ℝ) :
    iIndepFun (fun (i : Fin M) ω ↦ (Ω_rand ω *ᵥ x) i) P := by
  let S : Fin M → Finset (Fin M × Fin N) := fun i ↦ Finset.univ.image fun j : Fin N ↦ (i, j)
  have hdisj : Pairwise (Disjoint on S) := by
    intro i₁ i₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨j₂, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm
  have hblocks := h_indep.finsets_comp (fun ij ↦ h_meas ij.1 ij.2) S hdisj
  let Φ : (i : Fin M) → (S i → ℝ) → ℝ := fun i u ↦
    ∑ j : Fin N, u ⟨(i, j), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ * x j
  have hΦ : ∀ i : Fin M, Measurable (Φ i) := by
    intro i
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact (measurable_pi_apply _).mul measurable_const
  have hcomp := iIndepFun_comp_measurable hblocks Φ hΦ
  have heq : (fun (i : Fin M) ω ↦ Φ i (fun k : S i ↦ Ω_rand ω k.1.1 k.1.2)) =
      fun (i : Fin M) ω ↦ (Ω_rand ω *ᵥ x) i := by
    ext i ω
    simp [Φ, Matrix.mulVec, dotProduct]
  rwa [heq] at hcomp

/-- For a random matrix $\Omega \in \mathbb{R}^{M \times N}$ with independent $S\alpha S(\gamma)$
entries ($0 < \alpha \le 2$, $\gamma \ge 0$), each row inner product $(\Omega x)_i$ has law
$S\alpha S(\gamma \|x\|_\alpha)$. -/
theorem hasLaw_row_dotProduct_stableMeasure [IsProbabilityMeasure P] {M N : ℕ}
    {α γ : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hγ : 0 ≤ γ)
    {Ω_rand : Ω → Matrix (Fin M) (Fin N) ℝ}
    (h_indep : iIndepFun (fun (ij : Fin M × Fin N) ω ↦ Ω_rand ω ij.1 ij.2) P)
    (h_law : ∀ (i : Fin M) (j : Fin N),
      HasLaw (fun ω ↦ Ω_rand ω i j) (TauCeti.Probability.stableMeasure α 0 ⟨γ, hγ⟩ 0) P)
    (x : Fin N → ℝ) (i : Fin M) :
    HasLaw (fun ω ↦ (Ω_rand ω *ᵥ x) i)
      (TauCeti.Probability.stableMeasure α 0
        ⟨γ * lpQuasiNorm α x, mul_nonneg hγ (lpQuasiNorm_nonneg α x)⟩ 0) P := by
  have hrow_indep : iIndepFun (fun (j : Fin N) ω ↦ Ω_rand ω i j) P :=
    h_indep.precomp (g := fun j : Fin N ↦ (i, j)) fun j₁ j₂ h ↦ (Prod.mk.inj h).2
  have heq : (fun ω ↦ ∑ j : Fin N, Ω_rand ω i j * x j) = fun ω ↦ (Ω_rand ω *ᵥ x) i := by
    ext ω; simp [Matrix.mulVec, dotProduct]
  simpa only [heq] using
    hasLaw_dotProduct_stableMeasure hα0 hα2 hγ hrow_indep (fun j ↦ h_law i j) x

end LinearCombinations

/-! ### 2. Power-law tail bound and truncated moment decay for $S\alpha S(\gamma)$ -/

section TailAndTruncatedMoments

private lemma exists_sas_unit_tail_const {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ C > 0, ∀ t : ℝ, 0 < t →
      (TauCeti.Probability.stableMeasure α 0 1 0).real {x : ℝ | t < |x|} ≤ C * t ^ (-α) := by
  let μ₁ : Measure ℝ := TauCeti.Probability.stableMeasure α 0 1 0
  have : IsProbabilityMeasure μ₁ :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨hα0, hα2.le⟩ (by simp) 1 0
  have hpos_lim :
      Tendsto (fun t : ℝ ↦ t ^ α * μ₁.real (Ioi t)) atTop
        (𝓝 (TauCeti.Probability.stableTailConstant α * (1 : ℝ≥0) ^ α * (1 + 0))) :=
    TauCeti.Probability.tendsto_rpow_mul_stableMeasure_real_Ioi (s := 1) (m := 0)
      ⟨hα0, hα2⟩ (by simp)
  have hneg_lim :
      Tendsto (fun t : ℝ ↦ t ^ α * μ₁.real (Iio (-t))) atTop
        (𝓝 (TauCeti.Probability.stableTailConstant α * (1 : ℝ≥0) ^ α * (1 - 0))) :=
    TauCeti.Probability.tendsto_rpow_mul_stableMeasure_real_Iio_neg (s := 1) (m := 0)
      ⟨hα0, hα2⟩ (by simp)
  let L : ℝ := |TauCeti.Probability.stableTailConstant α| + 1
  have hL : 0 < L := by positivity
  have hev1 : ∀ᶠ t : ℝ in atTop,
      t ^ α * μ₁.real (Ioi t) <
        TauCeti.Probability.stableTailConstant α * (1 : ℝ≥0) ^ α * (1 + 0) + 1 :=
    hpos_lim.eventually (gt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ t : ℝ in atTop,
      t ^ α * μ₁.real (Iio (-t)) <
        TauCeti.Probability.stableTailConstant α * (1 : ℝ≥0) ^ α * (1 - 0) + 1 :=
    hneg_lim.eventually (gt_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hev1 hev2
  rcases hev1 with ⟨t₁, ht₁⟩
  rcases hev2 with ⟨t₂, ht₂⟩
  let t₀ : ℝ := max 1 (max t₁ t₂)
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C : ℝ := max (2 * L) (t₀ ^ α)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
  have htp : 0 < t ^ α := Real.rpow_pos_of_pos ht α
  have hbound : t ^ α * μ₁.real {x : ℝ | t < |x|} ≤ C := by
    by_cases hge : t₀ ≤ t
    · have hsub : {x : ℝ | t < |x|} ⊆ Ioi t ∪ Iio (-t) := by
        intro x hx
        rcases lt_abs.mp (show t < |x| from hx) with h | h
        · exact Or.inl h
        · exact Or.inr (lt_neg.mp h)
      have hmeas_le : μ₁.real {x : ℝ | t < |x|} ≤ μ₁.real (Ioi t) + μ₁.real (Iio (-t)) :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
      have h1 : t ^ α * μ₁.real (Ioi t) ≤ L := by
        have := (ht₁ t ((le_max_left t₁ t₂).trans ((le_max_right 1 _).trans hge))).le
        simp only [NNReal.coe_one, one_rpow, mul_one, add_zero] at this
        exact this.trans (by linarith [le_abs_self (TauCeti.Probability.stableTailConstant α)])
      have h2 : t ^ α * μ₁.real (Iio (-t)) ≤ L := by
        have := (ht₂ t ((le_max_right t₁ t₂).trans ((le_max_right 1 _).trans hge))).le
        simp only [NNReal.coe_one, one_rpow, mul_one, sub_zero] at this
        exact this.trans (by linarith [le_abs_self (TauCeti.Probability.stableTailConstant α)])
      calc t ^ α * μ₁.real {x : ℝ | t < |x|}
          ≤ t ^ α * (μ₁.real (Ioi t) + μ₁.real (Iio (-t))) :=
            mul_le_mul_of_nonneg_left hmeas_le htp.le
        _ = t ^ α * μ₁.real (Ioi t) + t ^ α * μ₁.real (Iio (-t)) := mul_add _ _ _
        _ ≤ 2 * L := by linarith
        _ ≤ C := le_max_left _ _
    · push Not at hge
      have hprob_le : μ₁.real {x : ℝ | t < |x|} ≤ 1 :=
        (measureReal_mono (subset_univ _)).trans_eq (by simp [measureReal_def])
      calc t ^ α * μ₁.real {x : ℝ | t < |x|}
          ≤ t ^ α * 1 := mul_le_mul_of_nonneg_left hprob_le htp.le
        _ = t ^ α := mul_one _
        _ ≤ t₀ ^ α := Real.rpow_le_rpow ht.le hge.le hα0.le
        _ ≤ C := le_max_right _ _
  change μ₁.real {x : ℝ | t < |x|} ≤ C * t ^ (-α)
  calc μ₁.real {x : ℝ | t < |x|}
      = (t ^ α * μ₁.real {x : ℝ | t < |x|}) * t ^ (-α) := by
        rw [Real.rpow_neg ht.le, mul_comm (t ^ α), mul_inv_cancel_right₀ htp.ne']
    _ ≤ C * t ^ (-α) := mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg ht.le _)

/-- Canonical power-law tail constant $C_{\mathrm{tail}}(\alpha) > 0$ for standard $S\alpha S(1)$
($0 < \alpha < 2$), satisfying $\mathbb{P}(|Z| > t) \le C_{\mathrm{tail}}(\alpha) t^{-\alpha}$
for all $t > 0$. -/
def sasTailConst (α : ℝ) : ℝ :=
  if h : 0 < α ∧ α < 2 then (exists_sas_unit_tail_const h.1 h.2).choose else 1

lemma sasTailConst_pos (α : ℝ) : 0 < sasTailConst α := by
  dsimp [sasTailConst]
  split_ifs with h
  · exact (exists_sas_unit_tail_const h.1 h.2).choose_spec.1
  · exact zero_lt_one

lemma sas_unit_abs_tail_le {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {t : ℝ} (ht : 0 < t) :
    (TauCeti.Probability.stableMeasure α 0 1 0).real {x : ℝ | t < |x|} ≤
      sasTailConst α * t ^ (-α) := by
  have h : 0 < α ∧ α < 2 := ⟨hα0, hα2⟩
  dsimp [sasTailConst]
  rw [dite_eq_left h]
  exact (exists_sas_unit_tail_const hα0 hα2).choose_spec.2 t ht

/-- Power-law tail bound for $X \sim S\alpha S(\gamma)$ ($0 < \alpha < 2$, $\gamma > 0$):
$\mathbb{P}(|X| > t) \le C_{\mathrm{tail}}(\alpha) \gamma^\alpha t^{-\alpha}$ for all $t > 0$. -/
theorem sas_abs_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α γ : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hγ : 0 < γ) {X : Ω → ℝ}
    (hX : HasLaw X (TauCeti.Probability.stableMeasure α 0 ⟨γ, hγ.le⟩ 0) P)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | t < |X ω|} ≤ sasTailConst α * γ ^ α * t ^ (-α) := by
  let μ₁ : Measure ℝ := TauCeti.Probability.stableMeasure α 0 1 0
  let sγ : ℝ≥0 := ⟨γ, hγ.le⟩
  have hmeas_set : MeasurableSet {x : ℝ | t < |x|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  have haff_meas : Measurable (fun x : ℝ ↦ 0 + (sγ : ℝ) * x) :=
    measurable_const.add (measurable_const.mul measurable_id)
  rw [hX.measureReal_eq (p := fun y ↦ t < |y|) hmeas_set,
    ← TauCeti.Probability.stableMeasure_one_zero_map_affine (α := α) (β := 0)
      (s := sγ) (m := 0)]
  simp only [measureReal_def, Measure.map_apply haff_meas hmeas_set]
  have hpre2 : (fun x : ℝ ↦ 0 + (sγ : ℝ) * x) ⁻¹' {x : ℝ | t < |x|} =
      {x : ℝ | t / γ < |x|} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, zero_add, abs_mul]
    change t < |γ| * |x| ↔ t / γ < |x|
    rw [abs_of_pos hγ, div_lt_iff₀ hγ, mul_comm]
  rw [hpre2]
  have hunit := sas_unit_abs_tail_le hα0 hα2 (div_pos ht hγ)
  calc μ₁.real {x : ℝ | t / γ < |x|}
      ≤ sasTailConst α * (t / γ) ^ (-α) := hunit
    _ = sasTailConst α * γ ^ α * t ^ (-α) := by
        rw [Real.div_rpow ht.le hγ.le, Real.rpow_neg ht.le, Real.rpow_neg hγ.le, div_inv_eq_mul]
        ring

/-- Bounded truncation $Y^{\le T} = |x|^p \mathbf{1}_{\{|x|^p \le T\}}$. -/
def boundedTrunc (p T x : ℝ) : ℝ :=
  if |x| ^ p ≤ T then |x| ^ p else 0

/-- Tail truncation $Y^{> T} = |x|^p \mathbf{1}_{\{|x|^p > T\}}$. -/
def tailTrunc (p T x : ℝ) : ℝ :=
  if T < |x| ^ p then |x| ^ p else 0

lemma boundedTrunc_add_tailTrunc (p T x : ℝ) :
    boundedTrunc p T x + tailTrunc p T x = |x| ^ p := by
  dsimp [boundedTrunc, tailTrunc]
  split_ifs with h1 h2
  · linarith
  · simp
  · simp
  · linarith [lt_or_ge T (|x| ^ p)]

lemma boundedTrunc_nonneg (p T x : ℝ) : 0 ≤ boundedTrunc p T x := by
  dsimp [boundedTrunc]
  split_ifs
  · exact Real.rpow_nonneg (abs_nonneg x) p
  · exact le_rfl

lemma boundedTrunc_le {p T : ℝ} (hT : 0 ≤ T) (x : ℝ) : boundedTrunc p T x ≤ T := by
  dsimp [boundedTrunc]
  split_ifs with h
  · exact h
  · exact hT

lemma tailTrunc_nonneg (p T x : ℝ) : 0 ≤ tailTrunc p T x := by
  dsimp [tailTrunc]
  split_ifs
  · exact Real.rpow_nonneg (abs_nonneg x) p
  · exact le_rfl

lemma tailTrunc_le_abs_rpow (p T x : ℝ) : tailTrunc p T x ≤ |x| ^ p := by
  dsimp [tailTrunc]
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (abs_nonneg x) p

private lemma measurable_boundedTrunc {p : ℝ} (hp : 0 < p) (T : ℝ) :
    Measurable (boundedTrunc p T) := by
  have hm : Measurable (fun x : ℝ ↦ |x| ^ p) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).measurable
  exact Measurable.ite (measurableSet_le hm measurable_const) hm measurable_const

private lemma measurable_tailTrunc {p : ℝ} (hp : 0 < p) (T : ℝ) :
    Measurable (tailTrunc p T) := by
  have hm : Measurable (fun x : ℝ ↦ |x| ^ p) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).measurable
  exact Measurable.ite (measurableSet_lt measurable_const hm) hm measurable_const

/-- Constant
$K_{\alpha,p,\gamma} = \frac{(\alpha/p) C_{\mathrm{tail}}(\alpha) \gamma^\alpha}{\alpha/p - 1}$
for the truncated fractional moment bound
$\mathbb{E}[Y_i^{> T}] \le K_{\alpha,p,\gamma} T^{1 - \alpha/p}$. -/
def conTailMomentConst (α p γ : ℝ) : ℝ :=
  (α / p) * sasTailConst α * γ ^ α / (α / p - 1)

lemma conTailMomentConst_pos {α p γ : ℝ} (hp0 : 0 < p) (hpα : p < α) (hγ : 0 < γ) :
    0 < conTailMomentConst α p γ := by
  dsimp [conTailMomentConst]
  have hα0 : 0 < α := hp0.trans hpα
  have h1 : 1 < α / p := (one_lt_div hp0).mpr hpα
  have h2 : 0 < sasTailConst α := sasTailConst_pos α
  positivity

private lemma rpow_gt_iff_gt_rpow_inv {a u p : ℝ} (ha : 0 ≤ a) (hu : 0 < u) (hp : 0 < p) :
    u < a ^ p ↔ u ^ (1 / p) < a := by
  rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg hu.le _) ha hp,
    ← Real.rpow_mul hu.le, one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Truncated fractional moment decay (Section 2, lines 279–291 of `arXiv:2507.02649`):
for $X \sim S\alpha S(\gamma)$ with $0 < p < \alpha < 1$, $\gamma > 0$, and $T > 0$,
$\mathbb{E}[|X|^p \mathbf{1}_{\{|X|^p > T\}}] \le K_{\alpha,p,\gamma} T^{1 - \alpha/p}$. -/
theorem integral_tailTrunc_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α γ p T : ℝ} (hp0 : 0 < p) (hpα : p < α) (hα1 : α < 1)
    (hγ : 0 < γ) (hT : 0 < T) {X : Ω → ℝ}
    (hX : HasLaw X (TauCeti.Probability.stableMeasure α 0 ⟨γ, hγ.le⟩ 0) P) :
    ∫ ω, tailTrunc p T (X ω) ∂P ≤ conTailMomentConst α p γ * T ^ (1 - α / p) := by
  have hα0 : 0 < α := hp0.trans hpα
  have hα2 : α < 2 := by linarith
  have hint_abs : Integrable (fun ω ↦ |X ω| ^ p) P :=
    (hX.integrable_abs_rpow_iff_stableMeasure ⟨hα0, hα2.le⟩ (by simp) hp0).mpr
      (Or.inr (Or.inr hpα))
  have hint_tail : Integrable (fun ω ↦ tailTrunc p T (X ω)) P :=
    hint_abs.mono'
      ((measurable_tailTrunc hp0 T).comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (tailTrunc_nonneg p T (X ω))]
        exact tailTrunc_le_abs_rpow p T (X ω))
  have hlcake : ENNReal.ofReal (∫ ω, tailTrunc p T (X ω) ∂P) =
      ∫⁻ u in Ioi (0 : ℝ), P {ω | u < tailTrunc p T (X ω)} := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_tail
        (ae_of_all _ fun ω ↦ tailTrunc_nonneg p T (X ω)),
      lintegral_eq_lintegral_meas_lt P (ae_of_all _ fun ω ↦ tailTrunc_nonneg p T (X ω))
        ((measurable_tailTrunc hp0 T).comp_aemeasurable hX.aemeasurable)]
  have hsplit : ∫⁻ u in Ioi (0 : ℝ), P {ω | u < tailTrunc p T (X ω)} =
      (∫⁻ u in Ioc (0 : ℝ) T, P {ω | u < tailTrunc p T (X ω)}) +
        ∫⁻ u in Ioi T, P {ω | u < tailTrunc p T (X ω)} := by
    rw [← Ioc_union_Ioi_eq_Ioi hT.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  have htail_bound : ∀ u : ℝ, 0 < u →
      P {ω | u ^ (1 / p) < |X ω|} ≤
        ENNReal.ofReal (sasTailConst α * γ ^ α * u ^ (-α / p)) := by
    intro u hu
    have hprob := sas_abs_tail_le hα0 hα2 hγ hX (Real.rpow_pos_of_pos hu (1 / p))
    have hpow : (u ^ (1 / p)) ^ (-α) = u ^ (-α / p) := by
      rw [← Real.rpow_mul hu.le, one_div_mul_eq_div, neg_div]
    rw [hpow] at hprob
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hprob
  have htailC : 0 < sasTailConst α := sasTailConst_pos α
  have hpart1 : (∫⁻ u in Ioc (0 : ℝ) T, P {ω | u < tailTrunc p T (X ω)}) ≤
      ENNReal.ofReal (sasTailConst α * γ ^ α * T ^ (1 - α / p)) := by
    have hle_const : ∀ u ∈ Ioc (0 : ℝ) T,
        P {ω | u < tailTrunc p T (X ω)} ≤
          ENNReal.ofReal (sasTailConst α * γ ^ α * T ^ (-α / p)) := by
      intro u hu
      have hev : {ω | u < tailTrunc p T (X ω)} = {ω | T ^ (1 / p) < |X ω|} := by
        ext ω
        simp only [mem_ofPred_eq, tailTrunc]
        split_ifs with h
        · exact ⟨fun _ ↦ (rpow_gt_iff_gt_rpow_inv (abs_nonneg _) hT hp0).mp h,
            fun _ ↦ lt_of_le_of_lt hu.2 h⟩
        · exact ⟨fun hlt ↦ (lt_irrefl _ (hu.1.trans hlt)).elim,
            fun hgt ↦ (h ((rpow_gt_iff_gt_rpow_inv (abs_nonneg _) hT hp0).mpr hgt)).elim⟩
      rw [hev]
      exact htail_bound T hT
    calc (∫⁻ u in Ioc (0 : ℝ) T, P {ω | u < tailTrunc p T (X ω)})
        ≤ ∫⁻ _ in Ioc (0 : ℝ) T, ENNReal.ofReal (sasTailConst α * γ ^ α * T ^ (-α / p)) :=
          setLIntegral_mono' measurableSet_Ioc hle_const
      _ = ENNReal.ofReal (sasTailConst α * γ ^ α * T ^ (-α / p)) * volume (Ioc (0 : ℝ) T) :=
          setLIntegral_const _ _
      _ = ENNReal.ofReal (sasTailConst α * γ ^ α * T ^ (1 - α / p)) := by
          rw [Real.volume_Ioc, sub_zero,
            ← ENNReal.ofReal_mul (by positivity),
            show sasTailConst α * γ ^ α * T ^ (-α / p) * T =
                sasTailConst α * γ ^ α * (T ^ (1 : ℝ) * T ^ (-α / p)) by simp; ring,
            ← Real.rpow_add hT, neg_div, ← sub_eq_add_neg]
  have hpart2 : (∫⁻ u in Ioi T, P {ω | u < tailTrunc p T (X ω)}) ≤
      ENNReal.ofReal (sasTailConst α * γ ^ α * (T ^ (1 - α / p) / (α / p - 1))) := by
    have hle_u : ∀ u ∈ Ioi T,
        P {ω | u < tailTrunc p T (X ω)} ≤
          ENNReal.ofReal (sasTailConst α * γ ^ α * u ^ (-α / p)) := by
      intro u hu
      have hu0 : 0 < u := hT.trans hu
      have hev : {ω | u < tailTrunc p T (X ω)} = {ω | u ^ (1 / p) < |X ω|} := by
        ext ω
        simp only [mem_ofPred_eq, tailTrunc]
        split_ifs with h
        · exact rpow_gt_iff_gt_rpow_inv (abs_nonneg _) hu0 hp0
        · refine ⟨fun hlt ↦ (lt_irrefl _ (hu0.trans hlt)).elim, fun hgt ↦ ?_⟩
          exact (h (hu.trans ((rpow_gt_iff_gt_rpow_inv (abs_nonneg _) hu0 hp0).mpr hgt))).elim
      rw [hev]
      exact htail_bound u hu0
    have hratio : 1 < α / p := (one_lt_div hp0).mpr hpα
    have hneg_lt : -α / p < -1 := by
      rw [neg_div]
      linarith
    have hint_rpow : IntegrableOn (fun u : ℝ ↦ u ^ (-α / p)) (Ioi T) :=
      integrableOn_Ioi_rpow_of_lt hneg_lt hT
    have hcalc_int : ∫ u : ℝ in Ioi T, u ^ (-α / p) = T ^ (1 - α / p) / (α / p - 1) := by
      rw [integral_Ioi_rpow_of_lt hneg_lt hT]
      have h1 : -α / p + 1 = -(α / p - 1) := by ring
      have h2 : 1 - α / p = -(α / p - 1) := by ring
      rw [h1, h2, neg_div_neg_eq]
    have hmeas_u : Measurable (fun u : ℝ ↦ u ^ (-α / p)) :=
      measurable_id.pow_const (-α / p)
    calc (∫⁻ u in Ioi T, P {ω | u < tailTrunc p T (X ω)})
        ≤ ∫⁻ u in Ioi T,
            ENNReal.ofReal (sasTailConst α * γ ^ α) * ENNReal.ofReal (u ^ (-α / p)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun u hu ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact hle_u u hu
      _ = ENNReal.ofReal (sasTailConst α * γ ^ α) *
            ∫⁻ u in Ioi T, ENNReal.ofReal (u ^ (-α / p)) :=
          lintegral_const_mul _ hmeas_u.ennreal_ofReal
      _ = ENNReal.ofReal (sasTailConst α * γ ^ α * (T ^ (1 - α / p) / (α / p - 1))) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_rpow
              ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦
                Real.rpow_nonneg (hT.trans hu).le _),
            hcalc_int, ← ENNReal.ofReal_mul (by positivity)]
  have htot_enn : ENNReal.ofReal (∫ ω, tailTrunc p T (X ω) ∂P) ≤
      ENNReal.ofReal (conTailMomentConst α p γ * T ^ (1 - α / p)) := by
    have hratio1 : 0 < α / p - 1 := sub_pos.mpr ((one_lt_div hp0).mpr hpα)
    rw [hlcake, hsplit]
    calc (∫⁻ u in Ioc (0 : ℝ) T, P {ω | u < tailTrunc p T (X ω)}) +
            ∫⁻ u in Ioi T, P {ω | u < tailTrunc p T (X ω)}
        ≤ ENNReal.ofReal (sasTailConst α * γ ^ α * T ^ (1 - α / p)) +
            ENNReal.ofReal (sasTailConst α * γ ^ α * (T ^ (1 - α / p) / (α / p - 1))) :=
          add_le_add hpart1 hpart2
      _ = ENNReal.ofReal (conTailMomentConst α p γ * T ^ (1 - α / p)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          dsimp [conTailMomentConst]
          field_simp [hratio1.ne']
          ring
  exact (ENNReal.ofReal_le_ofReal_iff (by
    have := conTailMomentConst_pos hp0 hpα hγ
    positivity)).mp htot_enn

end TailAndTruncatedMoments

/-! ### 3. Hoeffding, Markov, and Lemma 2.2 (`lem:concentration`) -/

section ConcentrationLemma

private lemma integrable_sum_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        (fun ω ↦ f a ω) + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [hsum, integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_sum_of_integrable s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Hoeffding bound for the bounded truncation $Y_i^{\le T} \in [0, T]$ (Term (I) of Lemma 2.2):
$\mathbb{P}\left(\left|\frac{1}{M}\sum_{i=1}^M Y_i^{\le T} - \mathbb{E}[Y_0^{\le T}]\right|
> \frac{\varepsilon}{2}\right) \le 2 \exp\left(-\frac{M \varepsilon^2}{8 T^2}\right)$. -/
theorem hoeffding_boundedTrunc_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : ℕ} (hM : 0 < M) {p T ε : ℝ} (hp0 : 0 < p)
    (hT : 0 < T) (hε : 0 < ε)
    {X : Fin M → Ω → ℝ} (h_indep : iIndepFun X P)
    (h_ident : ∀ i : Fin M, IdentDistrib (X i) (X ⟨0, hM⟩) P P)
    (h_meas : ∀ i : Fin M, AEMeasurable (X i) P) :
    P.real {ω | ε / 2 < |(1 / (M : ℝ)) * ∑ i : Fin M, boundedTrunc p T (X i ω) -
        ∫ ω', boundedTrunc p T (X ⟨0, hM⟩ ω') ∂P|} ≤
      2 * Real.exp (-(M : ℝ) * ε ^ 2 / (8 * T ^ 2)) := by
  let Z : Fin M → Ω → ℝ := fun i ω ↦ boundedTrunc p T (X i ω)
  let μ₀ : ℝ := ∫ ω', Z ⟨0, hM⟩ ω' ∂P
  have hZ_meas : ∀ i : Fin M, AEMeasurable (Z i) P :=
    fun i ↦ (measurable_boundedTrunc hp0 T).comp_aemeasurable (h_meas i)
  have hZ_mean : ∀ i : Fin M, ∫ ω', Z i ω' ∂P = μ₀ :=
    fun i ↦ ((h_ident i).comp (measurable_boundedTrunc hp0 T)).integral_eq
  let c : ℝ≥0 := (‖T - 0‖₊ / 2) ^ 2
  have hc_val : (c : ℝ) = T ^ 2 / 4 := by
    dsimp [c]
    simp [abs_of_pos hT]
    ring
  have hsubG_pos : ∀ i : Fin M, HasSubgaussianMGF (fun ω ↦ Z i ω - ∫ ω', Z i ω' ∂P) c P :=
    fun i ↦ hasSubgaussianMGF_of_mem_Icc (a := 0) (b := T) (hZ_meas i)
      (ae_of_all _ fun ω ↦ ⟨boundedTrunc_nonneg p T (X i ω), boundedTrunc_le hT.le (X i ω)⟩)
  have hsubG_neg : ∀ i : Fin M, HasSubgaussianMGF (fun ω ↦ (∫ ω', Z i ω' ∂P) - Z i ω) c P := by
    intro i
    have hneg := (hsubG_pos i).neg
    have heq : -(fun ω ↦ Z i ω - ∫ ω', Z i ω' ∂P) = fun ω ↦ (∫ ω', Z i ω' ∂P) - Z i ω := by
      ext ω; simp
    rwa [heq] at hneg
  have hind_pos : iIndepFun (fun i ω ↦ Z i ω - ∫ ω', Z i ω' ∂P) P :=
    iIndepFun_comp_measurable h_indep
      (fun i t ↦ boundedTrunc p T t - ∫ ω', Z i ω' ∂P)
      (fun i ↦ (measurable_boundedTrunc hp0 T).sub measurable_const)
  have hind_neg : iIndepFun (fun i ω ↦ (∫ ω', Z i ω' ∂P) - Z i ω) P :=
    iIndepFun_comp_measurable h_indep
      (fun i t ↦ (∫ ω', Z i ω' ∂P) - boundedTrunc p T t)
      (fun i ↦ measurable_const.sub (measurable_boundedTrunc hp0 T))
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hdev_pos := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind_pos
    (s := Finset.univ) (fun i _ ↦ hsubG_pos i) (ε := (M : ℝ) * (ε / 2)) (by positivity)
  have hdev_neg := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind_neg
    (s := Finset.univ) (fun i _ ↦ hsubG_neg i) (ε := (M : ℝ) * (ε / 2)) (by positivity)
  have hexp_bound : Real.exp (-((M : ℝ) * (ε / 2)) ^ 2 / (2 * ∑ _ : Fin M, (c : ℝ))) ≤
      Real.exp (-(M : ℝ) * ε ^ 2 / (8 * T ^ 2)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc_val]
    have h1 : -((M : ℝ) * (ε / 2)) ^ 2 / (2 * ((M : ℝ) * (T ^ 2 / 4))) =
        -(M : ℝ) * ε ^ 2 / (2 * T ^ 2) := by
      field_simp [hMpos.ne', hT.ne']
      ring
    rw [h1]
    refine Real.exp_le_exp.mpr ?_
    have hnonpos : -(M : ℝ) * ε ^ 2 ≤ 0 := by nlinarith [sq_nonneg ε]
    have hle1 : -(M : ℝ) * ε ^ 2 / (2 * T ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnonpos (by positivity)
    rw [show -(M : ℝ) * ε ^ 2 / (8 * T ^ 2) = (-(M : ℝ) * ε ^ 2 / (2 * T ^ 2)) / 4 by ring]
    linarith
  have hsub :
      {ω | ε / 2 < |(1 / (M : ℝ)) * ∑ i : Fin M, Z i ω - μ₀|} ⊆
        {ω | (M : ℝ) * (ε / 2) ≤ ∑ i ∈ Finset.univ, (Z i ω - ∫ ω', Z i ω' ∂P)} ∪
          {ω | (M : ℝ) * (ε / 2) ≤ ∑ i ∈ Finset.univ, ((∫ ω', Z i ω' ∂P) - Z i ω)} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union, Finset.sum_sub_distrib, hZ_mean,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hω ⊢
    have hmul : (M : ℝ) * (ε / 2) < |∑ i : Fin M, Z i ω - (M : ℝ) * μ₀| := by
      have hrew : (1 / (M : ℝ)) * ∑ i : Fin M, Z i ω - μ₀ =
          (M : ℝ)⁻¹ * (∑ i : Fin M, Z i ω - (M : ℝ) * μ₀) := by
        field_simp [hMpos.ne']
      rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hMpos)] at hω
      exact (lt_inv_mul_iff₀ hMpos).mp hω
    rcases lt_abs.mp hmul with h | h
    · exact Or.inl h.le
    · exact Or.inr (by linarith)
  have hdev_neg' :
      P.real {ω | (M : ℝ) * (ε / 2) ≤ ∑ i ∈ Finset.univ, ((∫ ω', Z i ω' ∂P) - Z i ω)} ≤
        Real.exp (-((M : ℝ) * (ε / 2)) ^ 2 / (2 * ∑ _ : Fin M, (c : ℝ))) := by
    simpa [NNReal.coe_sum] using hdev_neg
  have hdev_pos' :
      P.real {ω | (M : ℝ) * (ε / 2) ≤ ∑ i ∈ Finset.univ, (Z i ω - ∫ ω', Z i ω' ∂P)} ≤
        Real.exp (-((M : ℝ) * (ε / 2)) ^ 2 / (2 * ∑ _ : Fin M, (c : ℝ))) := by
    simpa [NNReal.coe_sum] using hdev_pos
  calc P.real {ω | ε / 2 < |(1 / (M : ℝ)) * ∑ i : Fin M, Z i ω - μ₀|}
      ≤ P.real ({ω | (M : ℝ) * (ε / 2) ≤ ∑ i ∈ Finset.univ, (Z i ω - ∫ ω', Z i ω' ∂P)} ∪
          {ω | (M : ℝ) * (ε / 2) ≤ ∑ i ∈ Finset.univ, ((∫ ω', Z i ω' ∂P) - Z i ω)}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | (M : ℝ) * (ε / 2) ≤ ∑ i ∈ Finset.univ, (Z i ω - ∫ ω', Z i ω' ∂P)} +
          P.real {ω | (M : ℝ) * (ε / 2) ≤ ∑ i ∈ Finset.univ, ((∫ ω', Z i ω' ∂P) - Z i ω)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-((M : ℝ) * (ε / 2)) ^ 2 / (2 * ∑ _ : Fin M, (c : ℝ))) +
          Real.exp (-((M : ℝ) * (ε / 2)) ^ 2 / (2 * ∑ _ : Fin M, (c : ℝ))) :=
        add_le_add hdev_pos' hdev_neg'
    _ ≤ 2 * Real.exp (-(M : ℝ) * ε ^ 2 / (8 * T ^ 2)) := by linarith

/-- Markov bound for the tail truncation $Y_i^{> T} \ge 0$ (Term (II) of Lemma 2.2):
$\mathbb{P}\left(\left|\frac{1}{M}\sum_{i=1}^M Y_i^{> T} - \mathbb{E}[Y_0^{> T}]\right| >
\frac{\varepsilon}{2}\right) \le \frac{4}{\varepsilon} \mathbb{E}[Y_0^{> T}] \le
\frac{4 K_{\alpha,p,\gamma}}{\varepsilon} T^{1 - \alpha/p}$. -/
theorem markov_tailTrunc_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : ℕ} (hM : 0 < M) {α γ p T ε : ℝ}
    (hp0 : 0 < p) (hpα : p < α) (hα1 : α < 1) (hγ : 0 < γ) (hT : 0 < T) (hε : 0 < ε)
    {X : Fin M → Ω → ℝ}
    (h_law : ∀ i : Fin M, HasLaw (X i) (TauCeti.Probability.stableMeasure α 0 ⟨γ, hγ.le⟩ 0) P) :
    P.real {ω | ε / 2 < |(1 / (M : ℝ)) * ∑ i : Fin M, tailTrunc p T (X i ω) -
        ∫ ω', tailTrunc p T (X ⟨0, hM⟩ ω') ∂P|} ≤
      (4 * conTailMomentConst α p γ / ε) * T ^ (1 - α / p) := by
  let W : Fin M → Ω → ℝ := fun i ω ↦ tailTrunc p T (X i ω)
  let μ₀ : ℝ := ∫ ω', W ⟨0, hM⟩ ω' ∂P
  have hα0 : 0 < α := hp0.trans hpα
  have hα2 : α < 2 := by linarith
  have hW_int : ∀ i : Fin M, Integrable (W i) P := by
    intro i
    have hint_abs : Integrable (fun ω ↦ |X i ω| ^ p) P :=
      ((h_law i).integrable_abs_rpow_iff_stableMeasure ⟨hα0, hα2.le⟩ (by simp) hp0).mpr
        (Or.inr (Or.inr hpα))
    exact hint_abs.mono'
      ((measurable_tailTrunc hp0 T).comp_aemeasurable (h_law i).aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (tailTrunc_nonneg p T (X i ω))]
        exact tailTrunc_le_abs_rpow p T (X i ω))
  have hW_mean : ∀ i : Fin M, ∫ ω', W i ω' ∂P = μ₀ := by
    intro i
    have hid : IdentDistrib (X i) (X ⟨0, hM⟩) P P :=
      ⟨(h_law i).aemeasurable, (h_law ⟨0, hM⟩).aemeasurable,
        (h_law i).map_eq.trans (h_law ⟨0, hM⟩).map_eq.symm⟩
    exact (hid.comp (measurable_tailTrunc hp0 T)).integral_eq
  let G : Ω → ℝ := fun ω ↦ (1 / (M : ℝ)) * ∑ i : Fin M, W i ω + μ₀
  have hμ₀_nonneg : 0 ≤ μ₀ := integral_nonneg fun ω' ↦ tailTrunc_nonneg p T (X ⟨0, hM⟩ ω')
  have hG_nonneg : ∀ ω, 0 ≤ G ω := by
    intro ω
    have hsum : 0 ≤ ∑ i : Fin M, W i ω := Finset.sum_nonneg fun i _ ↦ tailTrunc_nonneg p T (X i ω)
    dsimp [G]
    positivity
  have hG_int : Integrable G P :=
    ((integrable_sum_of_integrable Finset.univ fun i _ ↦ hW_int i).const_mul _).add
      (integrable_const μ₀)
  have hG_mean : ∫ ω, G ω ∂P = 2 * μ₀ := by
    dsimp [G]
    rw [integral_add
        ((integrable_sum_of_integrable Finset.univ fun i _ ↦ hW_int i).const_mul _)
        (integrable_const μ₀),
      integral_const_mul, integral_sum_of_integrable Finset.univ fun i _ ↦ hW_int i,
      integral_const, probReal_univ, one_smul]
    simp only [hW_mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    field_simp [hMpos.ne']
    ring
  have hsub :
      {ω | ε / 2 < |(1 / (M : ℝ)) * ∑ i : Fin M, W i ω - μ₀|} ⊆
        {ω | ENNReal.ofReal (ε / 2) ≤ ENNReal.ofReal (G ω)} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    refine ENNReal.ofReal_le_ofReal (hω.le.trans ?_)
    have hnonneg_avg : 0 ≤ (1 / (M : ℝ)) * ∑ i : Fin M, W i ω :=
      mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg M))
        (Finset.sum_nonneg fun i _ ↦ tailTrunc_nonneg p T (X i ω))
    calc |(1 / (M : ℝ)) * ∑ i : Fin M, W i ω - μ₀|
        ≤ |(1 / (M : ℝ)) * ∑ i : Fin M, W i ω| + |μ₀| := abs_sub _ _
      _ = G ω := by rw [abs_of_nonneg hnonneg_avg, abs_of_nonneg hμ₀_nonneg]
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := P)
    (hG_int.aemeasurable.ennreal_ofReal) (ENNReal.ofReal (ε / 2))
  rw [← ofReal_integral_eq_lintegral_ofReal hG_int (ae_of_all _ hG_nonneg), hG_mean] at hmarkov
  have hprob_enn : ENNReal.ofReal (ε / 2) *
      P {ω | ε / 2 < |(1 / (M : ℝ)) * ∑ i : Fin M, W i ω - μ₀|} ≤
      ENNReal.ofReal (2 * μ₀) :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub) (by positivity)).trans hmarkov
  have hprob_real : (ε / 2) *
      P.real {ω | ε / 2 < |(1 / (M : ℝ)) * ∑ i : Fin M, W i ω - μ₀|} ≤ 2 * μ₀ := by
    rw [← ofReal_measureReal (measure_ne_top P _),
      ← ENNReal.ofReal_mul (by positivity)] at hprob_enn
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hprob_enn
  have hμ_le : μ₀ ≤ conTailMomentConst α p γ * T ^ (1 - α / p) :=
    integral_tailTrunc_rpow_le hp0 hpα hα1 hγ hT (h_law ⟨0, hM⟩)
  calc P.real {ω | ε / 2 < |(1 / (M : ℝ)) * ∑ i : Fin M, W i ω - μ₀|}
      ≤ (2 / ε) * (2 * μ₀) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hε]
        linarith
    _ ≤ (2 / ε) * (2 * (conTailMomentConst α p γ * T ^ (1 - α / p))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ_le (by norm_num)) (by positivity)
    _ = (4 * conTailMomentConst α p γ / ε) * T ^ (1 - α / p) := by ring

/-- Base exponent $c_0 = 1/4 \in (0, 1/2)$ in Lemma 2.2 of `arXiv:2507.02649`. -/
def conBaseExp : ℝ := 1 / 4

lemma conBaseExp_mem_Ioo : conBaseExp ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  dsimp [conBaseExp]
  constructor <;> norm_num

/-- Concentration decay exponent $c_{\mathrm{con}}(\alpha, p) = c_0 (\alpha/p - 1)$
with $c_0 = 1/4$ in Lemma 2.2 of `arXiv:2507.02649`. -/
def conExponent (α p : ℝ) : ℝ :=
  conBaseExp * (α / p - 1)

lemma conExponent_def (α p : ℝ) :
    conExponent α p = conBaseExp * (α / p - 1) := by
  unfold conExponent
  rfl

lemma conExponent_pos {α p : ℝ} (hp0 : 0 < p) (hpα : p < α) :
    0 < conExponent α p := by
  rw [conExponent_def]
  have h1 : 1 < α / p := (one_lt_div hp0).mpr hpα
  have hc0 : 0 < conBaseExp := conBaseExp_mem_Ioo.1
  positivity

/-- Concentration prefactor $C_{\mathrm{con}}(\alpha, p, \gamma) = 5 K_{\alpha,p,\gamma} > 0$
in Lemma 2.2 of `arXiv:2507.02649` (depending only on $\alpha, p, \gamma$, independent of
$\varepsilon$). -/
def conConst (α p γ : ℝ) : ℝ :=
  5 * conTailMomentConst α p γ

lemma conConst_def (α p γ : ℝ) :
    conConst α p γ = 5 * conTailMomentConst α p γ := by
  unfold conConst
  rfl

lemma conConst_pos {α p γ : ℝ} (hp0 : 0 < p) (hpα : p < α) (hγ : 0 < γ) :
    0 < conConst α p γ := by
  rw [conConst_def]
  have hK := conTailMomentConst_pos hp0 hpα hγ
  positivity

private lemma exp_neg_mul_sqrt_le_rpow {A K c : ℝ} (hA : 0 < A) (hK : 0 < K) (hc : 0 < c) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ x : ℝ, M₀ < x →
      2 * Real.exp (-A * x ^ (1 / 2 : ℝ)) ≤ K * x ^ (-c) := by
  let n : ℕ := Nat.ceil (2 * c) + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hn_gt : 2 * c < (n : ℝ) := by
    have hceil : 2 * c ≤ (Nat.ceil (2 * c) : ℝ) := Nat.le_ceil _
    have hsucc : (n : ℝ) = (Nat.ceil (2 * c) : ℝ) + 1 := by simp [n]
    linarith
  let δexp : ℝ := (n : ℝ) / 2 - c
  have hδexp : 0 < δexp := by dsimp [δexp]; linarith
  let B : ℝ := 2 * ((n : ℝ) / A) ^ n / K
  have hB : 0 < B := by positivity
  let M₀ : ℝ := max 1 (B ^ (1 / δexp))
  refine ⟨M₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hxB : B ^ (1 / δexp) < x := lt_of_le_of_lt (le_max_right _ _) hx
  let u : ℝ := A * x ^ (1 / 2 : ℝ)
  have hu : 0 < u := mul_pos hA (Real.rpow_pos_of_pos hx0 _)
  have hexp_ge : (u / (n : ℝ)) ^ n ≤ Real.exp u := by
    have h1 : 1 + u / (n : ℝ) ≤ Real.exp (u / (n : ℝ)) := by
      linarith [Real.add_one_le_exp (u / (n : ℝ))]
    have h2 : u / (n : ℝ) ≤ 1 + u / (n : ℝ) := by linarith
    calc (u / (n : ℝ)) ^ n
        ≤ (Real.exp (u / (n : ℝ))) ^ n :=
          pow_le_pow_left₀ (by positivity) (h2.trans h1) n
      _ = Real.exp ((n : ℝ) * (u / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp u := by congr 1; field_simp [hn_pos.ne']
  have hexp_le : Real.exp (-A * x ^ (1 / 2 : ℝ)) ≤ ((n : ℝ) / A) ^ n * x ^ (-((n : ℝ) / 2)) := by
    have hneg : -A * x ^ (1 / 2 : ℝ) = -u := by dsimp [u]; ring
    rw [hneg, Real.exp_neg]
    have hinv : (Real.exp u)⁻¹ ≤ ((u / (n : ℝ)) ^ n)⁻¹ :=
      inv_anti₀ (pow_pos (by positivity) n) hexp_ge
    have hpow_eq : ((u / (n : ℝ)) ^ n)⁻¹ = ((n : ℝ) / A) ^ n * x ^ (-((n : ℝ) / 2)) := by
      rw [← inv_pow, inv_div]
      dsimp [u]
      rw [div_mul_eq_div_div, div_pow, div_eq_mul_inv,
        ← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) n, ← Real.rpow_mul hx0.le,
        ← Real.rpow_neg hx0.le]
      ring_nf
    rwa [hpow_eq] at hinv
  have hM_ineq : 2 * ((n : ℝ) / A) ^ n * x ^ (-((n : ℝ) / 2)) ≤ K * x ^ (-c) := by
    have hB_lt : B < x ^ δexp := by
      have := Real.rpow_lt_rpow (Real.rpow_nonneg hB.le _) hxB hδexp
      rwa [← Real.rpow_mul hB.le, one_div_mul_cancel hδexp.ne', Real.rpow_one] at this
    have hmulK : 2 * ((n : ℝ) / A) ^ n < K * x ^ δexp := by
      have := (div_lt_iff₀ hK).mp hB_lt
      linarith
    have hx_neg : 0 < x ^ (-((n : ℝ) / 2)) := Real.rpow_pos_of_pos hx0 _
    calc 2 * ((n : ℝ) / A) ^ n * x ^ (-((n : ℝ) / 2))
        ≤ (K * x ^ δexp) * x ^ (-((n : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hmulK.le hx_neg.le
      _ = K * (x ^ δexp * x ^ (-((n : ℝ) / 2))) := by ring
      _ = K * x ^ (-c) := by
          rw [← Real.rpow_add hx0]
          congr 2
          dsimp [δexp]
          ring
  calc 2 * Real.exp (-A * x ^ (1 / 2 : ℝ))
      ≤ 2 * (((n : ℝ) / A) ^ n * x ^ (-((n : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left hexp_le (by norm_num)
    _ = 2 * ((n : ℝ) / A) ^ n * x ^ (-((n : ℝ) / 2)) := by ring
    _ ≤ K * x ^ (-c) := hM_ineq

private lemma exists_conThreshold (ε α p γ : ℝ) :
    ∃ M₀ > 0, ∀ (_ : 0 < ε ∧ 0 < p ∧ p < α ∧ 0 < γ),
      ∀ M : ℕ, M₀ < (M : ℝ) →
        2 * Real.exp (-(ε ^ (2 + 2 / (α / p - 1)) / 8) * (M : ℝ) ^ (1 / 2 : ℝ)) ≤
          conTailMomentConst α p γ * (M : ℝ) ^ (-conExponent α p) := by
  by_cases h : 0 < ε ∧ 0 < p ∧ p < α ∧ 0 < γ
  · rcases h with ⟨hε, hp0, hpα, hγ⟩
    have hratio : 0 < α / p - 1 := sub_pos.mpr ((one_lt_div hp0).mpr hpα)
    have hA : 0 < ε ^ (2 + 2 / (α / p - 1)) / 8 := by positivity
    obtain ⟨M₀, hM₀, hbound⟩ :=
      exp_neg_mul_sqrt_le_rpow hA (conTailMomentConst_pos hp0 hpα hγ) (conExponent_pos hp0 hpα)
    exact ⟨M₀, hM₀, fun _ M hM ↦ hbound (M : ℝ) hM⟩
  · exact ⟨1, zero_lt_one, fun h' ↦ (h h').elim⟩

/-- Sample-size threshold $M_0(\varepsilon, \alpha, p, \gamma) > 0$ from Lemma 2.2 of
`arXiv:2507.02649` beyond which the exponential Hoeffding bound is dominated by the polynomial
tail decay $K_{\alpha,p,\gamma} M^{-c_{\mathrm{con}}}$. -/
def conThreshold (ε α p γ : ℝ) : ℝ :=
  (exists_conThreshold ε α p γ).choose

lemma conThreshold_pos (ε α p γ : ℝ) : 0 < conThreshold ε α p γ := by
  unfold conThreshold
  exact (exists_conThreshold ε α p γ).choose_spec.1

/-- Explicit form of Lemma 2.2 (`\label{lem:concentration}`) of `arXiv:2507.02649`:
for $X_1, \dots, X_M \stackrel{\text{i.i.d.}}{\sim} S\alpha S(\gamma)$ with $0 < p < \alpha < 1$,
$\gamma > 0$, $\varepsilon > 0$, and $M > M_0(\varepsilon, \alpha, p, \gamma)$,
$$\mathbb{P}\left(\left|\frac{1}{M}\sum_{i=1}^M |X_i|^p - \mathbb{E}[|X_0|^p]\right| >
\varepsilon\right) \le C_{\mathrm{con}}(\alpha, p, \gamma) M^{-c_{\mathrm{con}}(\alpha, p)}.$$ -/
theorem concentration_empirical_frac_moment_explicit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} {α γ p ε : ℝ}
    (hp0 : 0 < p) (hpα : p < α) (hα1 : α < 1) (hγ : 0 < γ) (hε : 0 < ε)
    {X : Fin M → Ω → ℝ} (h_indep : iIndepFun X P)
    (h_law : ∀ i : Fin M, HasLaw (X i) (TauCeti.Probability.stableMeasure α 0 ⟨γ, hγ.le⟩ 0) P)
    (hM_large : conThreshold ε α p γ < (M : ℝ)) :
    P.real {ω | ε < |(1 / (M : ℝ)) * ∑ i : Fin M, |X i ω| ^ p -
        ∫ ω', |X ⟨0, Nat.cast_pos.mp ((conThreshold_pos ε α p γ).trans hM_large)⟩ ω'| ^ p ∂P|} ≤
      conConst α p γ * (M : ℝ) ^ (-conExponent α p) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := (conThreshold_pos ε α p γ).trans hM_large
  have hM : 0 < M := Nat.cast_pos.mp hMpos
  have hα0 : 0 < α := hp0.trans hpα
  have hα2 : α < 2 := by linarith
  have hratio : 0 < α / p - 1 := sub_pos.mpr ((one_lt_div hp0).mpr hpα)
  let T : ℝ := (1 / ε) ^ (1 / (α / p - 1)) * (M : ℝ) ^ conBaseExp
  have hT : 0 < T := by positivity
  have hT_rpow : T ^ (1 - α / p) = ε * (M : ℝ) ^ (-conExponent α p) := by
    have h1 : 1 - α / p = -(α / p - 1) := by ring
    have hmul1 : (1 / (α / p - 1)) * (-(α / p - 1)) = -1 := by
      rw [one_div_mul_eq_div, neg_div, div_self hratio.ne']
    dsimp [T]
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hMpos.le _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hMpos.le,
      h1, hmul1, Real.rpow_neg_one, one_div, inv_inv,
      show conBaseExp * -(α / p - 1) = -conExponent α p by rw [conExponent_def]; ring]
  have hT_sq : -(M : ℝ) * ε ^ 2 / (8 * T ^ 2) =
      -(ε ^ (2 + 2 / (α / p - 1)) / 8) * (M : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp [T]
    have hsq1 : ((1 / ε) ^ (1 / (α / p - 1))) ^ 2 = (ε ^ (2 / (α / p - 1)))⁻¹ := by
      rw [one_div, Real.inv_rpow hε.le, inv_pow,
        ← Real.rpow_natCast (ε ^ (1 / (α / p - 1))) 2, ← Real.rpow_mul hε.le]
      congr 2; ring
    have hsq2 : ((M : ℝ) ^ conBaseExp) ^ 2 = (M : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast ((M : ℝ) ^ _) 2, ← Real.rpow_mul hMpos.le]
      congr 1; dsimp [conBaseExp]; norm_num
    rw [mul_pow, hsq1, hsq2, Real.rpow_add hε,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hexp_pos : 0 < ε ^ (2 / (α / p - 1)) := Real.rpow_pos_of_pos hε _
    have hM_half : 0 < (M : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hMpos _
    have hM_div : (M : ℝ) / (M : ℝ) ^ (1 / 2 : ℝ) = (M : ℝ) ^ (1 / 2 : ℝ) := by
      rw [div_eq_iff hM_half.ne', ← Real.rpow_add hMpos]
      norm_num
    calc -(M : ℝ) * ε ^ 2 / (8 * ((ε ^ (2 / (α / p - 1)))⁻¹ * (M : ℝ) ^ (1 / 2 : ℝ)))
        = -(((M : ℝ) / (M : ℝ) ^ (1 / 2 : ℝ)) * ε ^ 2 * ε ^ (2 / (α / p - 1)) / 8) := by
          field_simp [hexp_pos.ne', hM_half.ne']
      _ = -(ε ^ 2 * ε ^ (2 / (α / p - 1)) / 8) * (M : ℝ) ^ (1 / 2 : ℝ) := by
          rw [hM_div]
          ring
  have hident : ∀ i : Fin M, IdentDistrib (X i) (X ⟨0, hM⟩) P P :=
    fun i ↦ ⟨(h_law i).aemeasurable, (h_law ⟨0, hM⟩).aemeasurable,
      (h_law i).map_eq.trans (h_law ⟨0, hM⟩).map_eq.symm⟩
  have hhoeff :=
    hoeffding_boundedTrunc_bound hM hp0 hT hε h_indep hident (fun i ↦ (h_law i).aemeasurable)
  rw [hT_sq] at hhoeff
  have hmark := markov_tailTrunc_bound hM hp0 hpα hα1 hγ hT hε h_law
  rw [hT_rpow] at hmark
  have hmark_simp : (4 * conTailMomentConst α p γ / ε) * (ε * (M : ℝ) ^ (-conExponent α p)) =
      4 * conTailMomentConst α p γ * (M : ℝ) ^ (-conExponent α p) := by
    field_simp [hε.ne']
  rw [hmark_simp] at hmark
  have hexp_dom :
      2 * Real.exp (-(ε ^ (2 + 2 / (α / p - 1)) / 8) * (M : ℝ) ^ (1 / 2 : ℝ)) ≤
        conTailMomentConst α p γ * (M : ℝ) ^ (-conExponent α p) := by
    unfold conThreshold at hM_large
    exact (exists_conThreshold ε α p γ).choose_spec.2 ⟨hε, hp0, hpα, hγ⟩ M hM_large
  have hint_abs : Integrable (fun ω' ↦ |X ⟨0, hM⟩ ω'| ^ p) P :=
    ((h_law ⟨0, hM⟩).integrable_abs_rpow_iff_stableMeasure ⟨hα0, hα2.le⟩ (by simp) hp0).mpr
      (Or.inr (Or.inr hpα))
  have hint_b : Integrable (fun ω' ↦ boundedTrunc p T (X ⟨0, hM⟩ ω')) P :=
    hint_abs.mono'
      ((measurable_boundedTrunc hp0 T).comp_aemeasurable
        (h_law ⟨0, hM⟩).aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun ω' ↦ by
        rw [Real.norm_of_nonneg (boundedTrunc_nonneg p T _)]
        calc boundedTrunc p T (X ⟨0, hM⟩ ω')
            ≤ boundedTrunc p T (X ⟨0, hM⟩ ω') + tailTrunc p T (X ⟨0, hM⟩ ω') :=
              le_add_of_nonneg_right (tailTrunc_nonneg p T _)
          _ = |X ⟨0, hM⟩ ω'| ^ p := boundedTrunc_add_tailTrunc p T _)
  have hint_t : Integrable (fun ω' ↦ tailTrunc p T (X ⟨0, hM⟩ ω')) P :=
    hint_abs.mono'
      ((measurable_tailTrunc hp0 T).comp_aemeasurable
        (h_law ⟨0, hM⟩).aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun ω' ↦ by
        rw [Real.norm_of_nonneg (tailTrunc_nonneg p T _)]
        exact tailTrunc_le_abs_rpow p T _)
  have hmean_split : ∫ ω', |X ⟨0, hM⟩ ω'| ^ p ∂P =
      (∫ ω', boundedTrunc p T (X ⟨0, hM⟩ ω') ∂P) + ∫ ω', tailTrunc p T (X ⟨0, hM⟩ ω') ∂P := by
    rw [← integral_add hint_b hint_t]
    exact integral_congr_ae
      (ae_of_all _ fun ω' ↦ (boundedTrunc_add_tailTrunc p T (X ⟨0, hM⟩ ω')).symm)
  have hsub :
      {ω | ε < |(1 / (M : ℝ)) * ∑ i : Fin M, |X i ω| ^ p -
          ∫ ω', |X ⟨0, hM⟩ ω'| ^ p ∂P|} ⊆
        {ω | ε / 2 < |(1 / (M : ℝ)) * ∑ i : Fin M, boundedTrunc p T (X i ω) -
            ∫ ω', boundedTrunc p T (X ⟨0, hM⟩ ω') ∂P|} ∪
          {ω | ε / 2 < |(1 / (M : ℝ)) * ∑ i : Fin M, tailTrunc p T (X i ω) -
              ∫ ω', tailTrunc p T (X ⟨0, hM⟩ ω') ∂P|} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_contra hnot
    push Not at hnot
    have hsum_split : (1 / (M : ℝ)) * ∑ i : Fin M, |X i ω| ^ p =
        (1 / (M : ℝ)) * ∑ i : Fin M, boundedTrunc p T (X i ω) +
          (1 / (M : ℝ)) * ∑ i : Fin M, tailTrunc p T (X i ω) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ (boundedTrunc_add_tailTrunc p T (X i ω)).symm
    have htri : |(1 / (M : ℝ)) * ∑ i : Fin M, |X i ω| ^ p - ∫ ω', |X ⟨0, hM⟩ ω'| ^ p ∂P| ≤
        |(1 / (M : ℝ)) * ∑ i : Fin M, boundedTrunc p T (X i ω) -
            ∫ ω', boundedTrunc p T (X ⟨0, hM⟩ ω') ∂P| +
          |(1 / (M : ℝ)) * ∑ i : Fin M, tailTrunc p T (X i ω) -
            ∫ ω', tailTrunc p T (X ⟨0, hM⟩ ω') ∂P| := by
      rw [hsum_split, hmean_split,
        show ((1 / (M : ℝ)) * ∑ i : Fin M, boundedTrunc p T (X i ω) +
              (1 / (M : ℝ)) * ∑ i : Fin M, tailTrunc p T (X i ω)) -
            ((∫ ω', boundedTrunc p T (X ⟨0, hM⟩ ω') ∂P) +
              ∫ ω', tailTrunc p T (X ⟨0, hM⟩ ω') ∂P) =
          ((1 / (M : ℝ)) * ∑ i : Fin M, boundedTrunc p T (X i ω) -
              ∫ ω', boundedTrunc p T (X ⟨0, hM⟩ ω') ∂P) +
            ((1 / (M : ℝ)) * ∑ i : Fin M, tailTrunc p T (X i ω) -
              ∫ ω', tailTrunc p T (X ⟨0, hM⟩ ω') ∂P) by ring]
      exact abs_add_le _ _
    linarith [hnot.1, hnot.2]
  calc P.real {ω | ε < |(1 / (M : ℝ)) * ∑ i : Fin M, |X i ω| ^ p -
          ∫ ω', |X ⟨0, hM⟩ ω'| ^ p ∂P|}
      ≤ P.real ({ω | ε / 2 < |(1 / (M : ℝ)) * ∑ i : Fin M, boundedTrunc p T (X i ω) -
              ∫ ω', boundedTrunc p T (X ⟨0, hM⟩ ω') ∂P|} ∪
            {ω | ε / 2 < |(1 / (M : ℝ)) * ∑ i : Fin M, tailTrunc p T (X i ω) -
                ∫ ω', tailTrunc p T (X ⟨0, hM⟩ ω') ∂P|}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | ε / 2 < |(1 / (M : ℝ)) * ∑ i : Fin M, boundedTrunc p T (X i ω) -
              ∫ ω', boundedTrunc p T (X ⟨0, hM⟩ ω') ∂P|} +
          P.real {ω | ε / 2 < |(1 / (M : ℝ)) * ∑ i : Fin M, tailTrunc p T (X i ω) -
              ∫ ω', tailTrunc p T (X ⟨0, hM⟩ ω') ∂P|} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(ε ^ (2 + 2 / (α / p - 1)) / 8) * (M : ℝ) ^ (1 / 2 : ℝ)) +
          4 * conTailMomentConst α p γ * (M : ℝ) ^ (-conExponent α p) :=
        add_le_add hhoeff hmark
    _ ≤ conTailMomentConst α p γ * (M : ℝ) ^ (-conExponent α p) +
          4 * conTailMomentConst α p γ * (M : ℝ) ^ (-conExponent α p) :=
        add_le_add hexp_dom le_rfl
    _ = conConst α p γ * (M : ℝ) ^ (-conExponent α p) := by
        rw [conConst_def]; ring

/-- Lemma 2.2 (`\label{lem:concentration}`, lines 228–235 of `arXiv:2507.02649`):
for $0 < p < \alpha < 1$ and $\gamma > 0$, there exist $C_{\mathrm{con}} > 0$ and
$c_{\mathrm{con}} = c_0 (\alpha/p - 1)$ with $0 < c_0 < 1/2$ such that for every $\varepsilon > 0$,
there exists $M_0 > 0$ so that for every probability space $(\Omega, P)$, every i.i.d. sequence
$X_1, \dots, X_M \sim S\alpha S(\gamma)$ with $M > M_0$,
$$\mathbb{P}\left(\left|\frac{1}{M}\sum_{i=1}^M |X_i|^p - \mathbb{E}[|X_0|^p]\right| >
\varepsilon\right) \le C_{\mathrm{con}} M^{-c_{\mathrm{con}}}.$$ -/
theorem concentration_empirical_frac_moment {α γ p : ℝ}
    (hp0 : 0 < p) (hpα : p < α) (hα1 : α < 1) (hγ : 0 < γ) :
    ∃ C_con > 0, ∃ c₀ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ ε : ℝ, 0 < ε → ∃ (M₀ : ℝ) (hM₀ : 0 < M₀),
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {M : ℕ} {X : Fin M → Ω → ℝ},
          iIndepFun X P →
          (∀ i : Fin M, HasLaw (X i) (TauCeti.Probability.stableMeasure α 0 ⟨γ, hγ.le⟩ 0) P) →
          (hM_large : M₀ < (M : ℝ)) →
          P.real {ω | ε < |(1 / (M : ℝ)) * ∑ i : Fin M, |X i ω| ^ p -
              ∫ ω', |X ⟨0, Nat.cast_pos.mp (hM₀.trans hM_large)⟩ ω'| ^ p ∂P|} ≤
            C_con * (M : ℝ) ^ (-(c₀ * (α / p - 1))) := by
  refine ⟨conConst α p γ, conConst_pos hp0 hpα hγ, conBaseExp, conBaseExp_mem_Ioo, ?_⟩
  intro ε hε
  refine ⟨conThreshold ε α p γ, conThreshold_pos ε α p γ, ?_⟩
  intro Ω _ P _ M X hindep hlaw hM_large
  exact concentration_empirical_frac_moment_explicit hp0 hpα hα1 hγ hε hindep hlaw hM_large

end ConcentrationLemma

end Papers.arxiv_2507_02649
