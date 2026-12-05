module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiliang Deng, Haiyang Liu, Xiaofei Guan,
   Zhiyuan Wang, Xiaomei Yang, "A persistent-homology-based Bayesian prior for potential
   coefficient reconstruction in an elliptic PDE", arXiv:2504.01360,
   https://arxiv.org/abs/2504.01360, DOI: https://doi.org/10.1007/s11222-026-10890-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Papers.arxiv_2504_01360.DelayedAcceptance

/-!
# Delayed-Acceptance MCMC Witnesses and Source Discrepancies (`arXiv:2504.01360`, Section 5)

Continuum and infinite-dimensional $L^2$ witnesses together with Lean disproofs and sharp repairs
of Errata 2–4 in Section 5 (*Delayed Acceptance Metropolis–Hastings Algorithm*,
`sn-article.tex`, lines 1296–1325), building on
`Papers.«arxiv-2504.01360».DelayedAcceptance`.

## Main declarations

* `Papers.«arxiv-2504.01360».not_daStageOneAccept_mul_daStageTwoAccept_eq_standardMH` (Erratum 2).
* `Papers.«arxiv-2504.01360».daPcnKernel_gaussianReal_witness`,
  `Papers.«arxiv-2504.01360».not_da_cost_and_effectiveness_independent_of_a` (Erratum 3),
  `Papers.«arxiv-2504.01360».daPcnKernel_Lp_witness`.
* `Papers.«arxiv-2504.01360».rejectionResamplingKernel`,
  `Papers.«arxiv-2504.01360».rejectionResamplingKernel_apply_of_pos`,
  `Papers.«arxiv-2504.01360».rejectionResamplingKernel_apply_eq_tsum`,
  `Papers.«arxiv-2504.01360».isMarkovKernel_rejectionResamplingKernel`,
  `Papers.«arxiv-2504.01360».twoPointPrior`,
  `Papers.«arxiv-2504.01360».twoPointPhi`,
  `Papers.«arxiv-2504.01360».twoPointGibbsTarget`,
  `Papers.«arxiv-2504.01360».twoPointGibbsTarget_singleton`,
  `Papers.«arxiv-2504.01360».alg1ResamplingKernel`,
  `Papers.«arxiv-2504.01360».alg1ResamplingKernel_transition_probs`,
  `Papers.«arxiv-2504.01360».invariant_alg1ResamplingKernel_iff`,
  `Papers.«arxiv-2504.01360».not_invariant_alg1_resampling_twoPoint` (Erratum 4),
  `Papers.«arxiv-2504.01360».alg1CorrectedKernel_reversible_and_invariant`.

## Source correspondence

* `sn-article.tex`, Section 5 (lines 1296–1325):
  * Eq. (28): `not_daStageOneAccept_mul_daStageTwoAccept_eq_standardMH`.
  * $a$-independence claim & witnesses: `daPcnKernel_gaussianReal_witness`,
    `not_da_cost_and_effectiveness_independent_of_a`, `daPcnKernel_Lp_witness`.
  * Algorithm 1 `\label{alg3}` Step 4 rejection-resampling & repair:
    `rejectionResamplingKernel`, `twoPointGibbsTarget`, `alg1ResamplingKernel`,
    `alg1ResamplingKernel_transition_probs`, `invariant_alg1ResamplingKernel_iff`,
    `not_invariant_alg1_resampling_twoPoint`, `alg1CorrectedKernel_reversible_and_invariant`.

## Source notes

* **Erratum 2 (Eq. (28), lines 1296–1299)**: $\upsilon_1 \upsilon_2 = \upsilon$ fails when
  $a(R(q') - R(q))$ and $\varphi_a(q') - \varphi_a(q)$ have opposite signs; see
  `not_daStageOneAccept_mul_daStageTwoAccept_eq_standardMH` (and the positive upper bound and
  equality criterion in `Papers.«arxiv-2504.01360».DelayedAcceptance`).
* **Erratum 3 ($a$-independence claim, lines 1301–1302)**: Stage-1 screening ($\upsilon_1$),
  expected Stage-1 pass rate, two-stage acceptance ($\upsilon_1 \upsilon_2$), and
  `daPcnKernel` depend strictly on $a \in (0, 1]$ whenever $R$ varies; see
  `not_da_cost_and_effectiveness_independent_of_a`.
* **Erratum 4 (Algorithm 1 Step 4, lines 1317–1318)**: returning to Step 2 and resampling on
  rejection shifts stationary weights from $(2/3, 1/3)$ to $(3/5, 2/5)$ on a two-point prior
  (`not_invariant_alg1_resampling_twoPoint`); MH self-stay $q^{(n)} := q^{(n-1)}$ is required
  (`alg1CorrectedKernel_reversible_and_invariant`).
-/

public section

namespace Papers.arxiv_2504_01360

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

/-! ### 1. Erratum 2 Disproof (Eq. (28)) -/

section Erratum2

/-- **Erratum 2 disproof (Eq. (28))**: $\upsilon_1 \upsilon_2 = \upsilon$ fails on
$R(q) = 2|q|$, $\Phi(q) = 2(q - 1)^2$, $a = 1/2$, $q = 0$, $q' = 1$, where
$\upsilon_1(0, 1)\,\upsilon_2(0, 1) = e^{-1} \ne 1 = \upsilon(0, 1)$. -/
theorem not_daStageOneAccept_mul_daStageTwoAccept_eq_standardMH :
    ¬ ∀ (Φ R : ℝ → ℝ) (a : ℝ), a ∈ Icc 0 1 → ∀ q q' : ℝ,
      daStageOneAccept R a q q' * daStageTwoAccept Φ R a q q' =
        min 1 (Real.exp (-(Φ q' + R q') + (Φ q + R q))) := by
  intro hall
  let Φ : ℝ → ℝ := fun x ↦ 2 * (x - 1) ^ 2; let R : ℝ → ℝ := fun x ↦ 2 * |x|
  have h := hall Φ R (1 / 2) ⟨by norm_num, by norm_num⟩ 0 1
  rw [daStageOneAccept_apply, daStageTwoAccept_apply,
    show -(1 / 2 : ℝ) * (R 1 - R 0) = -1 by simp [R],
    show -(Φ 1 + (1 - 1 / 2) * R 1) + (Φ 0 + (1 - 1 / 2) * R 0) = 1 by simp [Φ, R]; norm_num,
    show -(Φ 1 + R 1) + (Φ 0 + R 0) = 0 by simp [Φ, R],
    min_eq_right (Real.exp_le_one_iff.mpr (by norm_num)),
    min_eq_left (Real.one_le_exp zero_le_one), mul_one, Real.exp_zero, min_self] at h
  exact (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)).ne h

end Erratum2

/-! ### 2. Domain-Authentic Witnesses and Erratum 3 (`a`-Independence Refutation) -/

section WitnessesAndErratum3

private lemma gaussianReal_zero_one_Ioc_pos {a b : ℝ} (hab : a < b) :
    0 < gaussianReal 0 1 (Ioc a b) := by
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  have hvol : volume (Ioc a b) = 0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
  rw [Real.volume_Ioc] at hvol; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hvol

private lemma da_witness_scalar_bounds {t : ℝ} (ht : t ∈ Ioc (1 / 2 : ℝ) (3 / 4)) :
    daStageOneAccept (fun q : ℝ ↦ 2 * |q|) 1 0 t ≤ Real.exp (-1) ∧
      Real.exp (-3 / 4) ≤ daStageOneAccept (fun q : ℝ ↦ 2 * |q|) (1 / 2) 0 t ∧
      daStageTwoAccept (fun q : ℝ ↦ 2 * (q - 1) ^ 2) (fun q : ℝ ↦ 2 * |q|) (1 / 2) 0 t = 1 := by
  have ht_pos : 0 < t := by linarith [ht.1]
  refine ⟨?_, ?_, ?_⟩
  · rw [daStageOneAccept_apply]; refine (min_le_right _ _).trans (Real.exp_le_exp.mpr ?_)
    simp only [abs_zero, mul_zero, sub_zero, abs_of_pos ht_pos]; linarith [ht.1]
  · rw [daStageOneAccept_apply]
    refine le_min (Real.exp_le_one_iff.mpr (by norm_num)) (Real.exp_le_exp.mpr ?_)
    simp only [abs_zero, mul_zero, sub_zero, abs_of_pos ht_pos]; linarith [ht.2]
  · rw [daStageTwoAccept_apply]; exact min_eq_left (Real.one_le_exp (by
      simp only [abs_zero, mul_zero, zero_sub, abs_of_pos ht_pos]; nlinarith [ht.2]))

private lemma da_gaussianReal_half_Ioc :
    pcnProposalKernel (gaussianReal 0 1) (1 / 2) 0 0 (Ioc (1 / 2 : ℝ) (3 / 4)) =
      gaussianReal 0 1 (Ioc (1 : ℝ) (3 / 2)) ∧
      0 < pcnProposalKernel (gaussianReal 0 1) (1 / 2) 0 0 (Ioc (1 / 2 : ℝ) (3 / 4)) := by
  have hP0 : pcnProposalKernel (gaussianReal 0 1) (1 / 2) 0 0 (Ioc (1 / 2 : ℝ) (3 / 4)) =
      gaussianReal 0 1 (Ioc (1 : ℝ) (3 / 2)) := by
    rw [pcnProposalKernel_apply, show pcnProposalMap (1 / 2 : ℝ) 0 0 = fun ξ : ℝ ↦ (1 / 2) * ξ by
        ext ξ; simp, Measure.map_apply (by fun_prop) measurableSet_Ioc]
    congr 1; ext ξ; simp only [mem_preimage, mem_Ioc]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  exact ⟨hP0, hP0 ▸ gaussianReal_zero_one_Ioc_pos (by norm_num)⟩

private lemma daPcnKernel_ne_of_sandwich {E : Type*} [MeasurableSpace E]
    (K₁ K₂ : Kernel E E) (P : E → Measure E) (q : E) (s : Set E)
    (hP_pos : 0 < P q s) (hP_top : P q s ≠ ⊤)
    (h_up : K₂ q s ≤ ENNReal.ofReal (Real.exp (-1)) * P q s)
    (h_lo : ENNReal.ofReal (Real.exp (-3 / 4)) * P q s ≤ K₁ q s) : K₁ ≠ K₂ := by
  have hlt := ENNReal.mul_lt_mul_left hP_pos.ne' hP_top
    ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr (Real.exp_lt_exp.mpr (by norm_num :
      (-1 : ℝ) < -3 / 4)))
  intro heq; exact (h_up.trans_lt (hlt.trans_le h_lo)).ne' (by rw [heq])

private lemma daPcnKernel_gaussianReal_diff_half_one :
    let μ₀ : Measure ℝ := gaussianReal 0 1
    let Φ : ℝ → ℝ := fun q ↦ 2 * (q - 1) ^ 2
    let R : ℝ → ℝ := fun q ↦ 2 * |q|
    daPcnKernel μ₀ (1 / 2) Φ R (1 / 2) ≠ daPcnKernel μ₀ (1 / 2) Φ R 1 := by
  dsimp only
  let μ₀ : Measure ℝ := gaussianReal 0 1
  let Φ : ℝ → ℝ := fun q ↦ 2 * (q - 1) ^ 2; let R : ℝ → ℝ := fun q ↦ 2 * |q|
  have hΦ : Measurable Φ := by fun_prop
  have hR : Measurable R := by fun_prop
  let s : Set ℝ := Ioc (1 / 2 : ℝ) (3 / 4)
  have hs : MeasurableSet s := measurableSet_Ioc
  have h0s : (0 : ℝ) ∉ s := fun h ↦ by linarith [h.1]
  refine daPcnKernel_ne_of_sandwich _ _ (pcnProposalKernel μ₀ (1 / 2) 0) 0 s
    da_gaussianReal_half_Ioc.2 (measure_ne_top _ s) ?_ ?_
  · rw [daPcnKernel_apply_of_notMem μ₀ (1 / 2) hΦ hR 1 hs h0s, ← setLIntegral_const]
    exact setLIntegral_mono' hs fun q' hq' ↦ ENNReal.ofReal_le_ofReal
      ((mul_le_of_le_one_right (daStageOneAccept_nonneg _ _ _ _)
        (daStageTwoAccept_le_one Φ R 1 0 q')).trans (da_witness_scalar_bounds hq').1)
  · rw [daPcnKernel_apply_of_notMem μ₀ (1 / 2) hΦ hR (1 / 2) hs h0s, ← setLIntegral_const]
    refine setLIntegral_mono' hs fun q' hq' ↦ ENNReal.ofReal_le_ofReal ?_
    obtain ⟨_, hs1, hs2⟩ := da_witness_scalar_bounds hq'; rw [hs2, mul_one]; exact hs1

/-- **Domain-authentic continuum witness on $(\mathbb{R}, \mathrm{gaussianReal}\;0\;1)$**: with
centered standard Gaussian prior $\mathcal{N}(0, 1)$, $\rho = 1/2$, $\Phi(q) = 2(q - 1)^2$, and
$R(q) = 2|q|$, the Gibbs posterior is a probability measure, `daPcnKernel` is Markov, reversible,
and invariant for every $a$, and the kernels at $a = 1/2$ and $a = 1$ differ strictly. -/
theorem daPcnKernel_gaussianReal_witness :
    let μ₀ : Measure ℝ := gaussianReal 0 1
    let Φ : ℝ → ℝ := fun q ↦ 2 * (q - 1) ^ 2
    let R : ℝ → ℝ := fun q ↦ 2 * |q|
    IsProbabilityMeasure (gibbsPosterior μ₀ (fun q ↦ Φ q + R q)) ∧
      (∀ a : ℝ, IsMarkovKernel (daPcnKernel μ₀ (1 / 2) Φ R a) ∧
        (daPcnKernel μ₀ (1 / 2) Φ R a).IsReversible (gibbsPosterior μ₀ (fun q ↦ Φ q + R q)) ∧
        (daPcnKernel μ₀ (1 / 2) Φ R a).Invariant (gibbsPosterior μ₀ (fun q ↦ Φ q + R q))) ∧
      daPcnKernel μ₀ (1 / 2) Φ R (1 / 2) ≠ daPcnKernel μ₀ (1 / 2) Φ R 1 := by
  intro μ₀ Φ R
  have hmean : ∫ x, x ∂μ₀ = 0 := by simp [μ₀]
  have hΦ : Measurable Φ := by fun_prop
  have hR : Measurable R := by fun_prop
  have hint : Integrable (fun q ↦ Real.exp (-(Φ q + R q))) μ₀ :=
    Integrable.mono' (integrable_const (1 : ℝ)) (hΦ.add hR).neg.exp.aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
        dsimp only [Φ, R]; positivity)
  refine ⟨isProbabilityMeasure_gibbsPosterior hint, fun a ↦
    ⟨isMarkovKernel_daPcnKernel μ₀ (1 / 2) hΦ hR a,
      isReversible_daPcnKernel_gibbsPosterior hmean (by norm_num) hΦ hR a,
      invariant_daPcnKernel_gibbsPosterior hmean (by norm_num) hΦ hR a⟩,
    daPcnKernel_gaussianReal_diff_half_one⟩

/-- **Erratum 3 disproof ($a$-independence claim, lines 1301–1302)**: for $a = 1/2$ vs. $a = 1$
in $(0, 1]$ on $R(q) = 2|q|$, $\Phi(q) = 2(q - 1)^2$ over $(\mathbb{R},
\mathrm{gaussianReal}\;0\;1)$, Stage-1 acceptance at $(0, 1)$, expected Stage-1 pass rate from
$0$, two-stage acceptance at $(0, 1)$, and `daPcnKernel` all differ strictly. -/
theorem not_da_cost_and_effectiveness_independent_of_a :
    let μ₀ : Measure ℝ := gaussianReal 0 1
    let Φ : ℝ → ℝ := fun q ↦ 2 * (q - 1) ^ 2
    let R : ℝ → ℝ := fun q ↦ 2 * |q|
    (1 / 2 : ℝ) ∈ Ioc 0 1 ∧ (1 : ℝ) ∈ Ioc 0 1 ∧
      daStageOneAccept R (1 / 2) 0 1 ≠ daStageOneAccept R 1 0 1 ∧
      (∫ q', daStageOneAccept R (1 / 2) 0 q' ∂(pcnProposalKernel μ₀ (1 / 2) 0 0) ≠
        ∫ q', daStageOneAccept R 1 0 q' ∂(pcnProposalKernel μ₀ (1 / 2) 0 0)) ∧
      daStageOneAccept R (1 / 2) 0 1 * daStageTwoAccept Φ R (1 / 2) 0 1 ≠
        daStageOneAccept R 1 0 1 * daStageTwoAccept Φ R 1 0 1 ∧
      daPcnKernel μ₀ (1 / 2) Φ R (1 / 2) ≠ daPcnKernel μ₀ (1 / 2) Φ R 1 := by
  intro μ₀ Φ R
  have h1 : daStageOneAccept R (1 / 2) 0 1 = Real.exp (-1) := by
    rw [daStageOneAccept_apply, show -(1 / 2 : ℝ) * (R 1 - R 0) = -1 by simp [R],
      min_eq_right (Real.exp_le_one_iff.mpr (by norm_num))]
  have h2 : daStageOneAccept R 1 0 1 = Real.exp (-2) := by
    rw [daStageOneAccept_apply, show -(1 : ℝ) * (R 1 - R 0) = -2 by simp [R],
      min_eq_right (Real.exp_le_one_iff.mpr (by norm_num))]
  have hs2_half : daStageTwoAccept Φ R (1 / 2) 0 1 = 1 := by
    rw [daStageTwoAccept_apply,
      show -(Φ 1 + (1 - 1 / 2) * R 1) + (Φ 0 + (1 - 1 / 2) * R 0) = 1 by simp [Φ, R]; norm_num,
      min_eq_left (Real.one_le_exp zero_le_one)]
  have hs2_one : daStageTwoAccept Φ R 1 0 1 = 1 := by
    rw [daStageTwoAccept_apply, show -(Φ 1 + (1 - 1) * R 1) + (Φ 0 + (1 - 1) * R 0) = 2 by
        simp [Φ, R], min_eq_left (Real.one_le_exp (by norm_num))]
  have hexp_ne : Real.exp (-1) ≠ Real.exp (-2) := (Real.exp_lt_exp.mpr (by norm_num)).ne'
  have hint_diff :
      ∫ q', daStageOneAccept R (1 / 2) 0 q' ∂(pcnProposalKernel μ₀ (1 / 2) 0 0) ≠
        ∫ q', daStageOneAccept R 1 0 q' ∂(pcnProposalKernel μ₀ (1 / 2) 0 0) := by
    let P := pcnProposalKernel μ₀ (1 / 2) 0 0; have hR : Measurable R := by fun_prop
    have hf : ∀ a : ℝ, Integrable (fun q' ↦ daStageOneAccept R a 0 q') P := fun a ↦
      Integrable.mono' (integrable_const (1 : ℝ))
        (measurable_daStageOneAccept_right hR a 0).aestronglyMeasurable (ae_of_all _ fun q' ↦ by
          rw [Real.norm_of_nonneg (daStageOneAccept_nonneg _ _ _ _)]
          exact daStageOneAccept_le_one _ _ _ _)
    let s : Set ℝ := Ioc (1 / 2 : ℝ) (3 / 4)
    have hP0_pos : 0 < P.real s := by
      rw [Measure.real, da_gaussianReal_half_Ioc.1]
      exact ENNReal.toReal_pos (gaussianReal_zero_one_Ioc_pos (by norm_num)).ne'
        (measure_ne_top _ _)
    let δ : ℝ := Real.exp (-3 / 4) - Real.exp (-1)
    have hlt_int : 0 < ∫ q', daStageOneAccept R (1 / 2) 0 q' - daStageOneAccept R 1 0 q' ∂P :=
      ((mul_pos hP0_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < -3 / 4)))
        ).trans_eq (by
          rw [← smul_eq_mul, ← setIntegral_const,
            ← integral_indicator measurableSet_Ioc])).trans_le
        (integral_mono ((integrable_const δ).indicator measurableSet_Ioc) ((hf _).sub (hf _))
          fun q' ↦ by
            by_cases hq' : q' ∈ s
            · rw [indicator_of_mem hq']; obtain ⟨ha2, ha1, _⟩ := da_witness_scalar_bounds hq'
              dsimp only [δ]; linarith
            · rw [indicator_of_notMem hq']
              exact sub_nonneg.mpr
                (daStageOneAccept_antitone_of_le R (by simp [R]) (by norm_num)))
    rw [integral_sub (hf _) (hf _)] at hlt_int; linarith
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by rw [h1, h2]; exact hexp_ne, hint_diff,
    by rw [h1, h2, hs2_half, hs2_one, mul_one, mul_one]; exact hexp_ne,
    daPcnKernel_gaussianReal_diff_half_one⟩

/-- **Infinite-dimensional $L^2$-space witness on `Lp ℝ 2 μDom`**: for any separable measure
`μDom` on `ℝ` and unit-mass measurable set `sDom` (`μDom sDom = 1`), with
$e_1 = \mathbf{1}_{s_{\mathrm{dom}}}$, centered Gaussian prior
$\mu_0 = (\mathrm{gaussianReal}\;0\;1)_* (t \mapsto t e_1)$, $\Phi(q) = 2\|q - e_1\|^2$, and
$R(q) = 2\|q\|$, the Gibbs posterior is a probability measure, `daPcnKernel` is Markov,
reversible, and invariant for every $a$, and the kernels at $a = 1/2$ and $a = 1$ differ strictly.
-/
theorem daPcnKernel_Lp_witness (μDom : Measure ℝ) [MeasureTheory.IsSeparable μDom]
    [MeasurableSpace (Lp ℝ 2 μDom)] [BorelSpace (Lp ℝ 2 μDom)]
    {sDom : Set ℝ} (hsDom : MeasurableSet sDom) (hμDom_one : μDom sDom = 1) :
    let e₁ : Lp ℝ 2 μDom :=
      MeasureTheory.indicatorConstLp 2 hsDom (by simp [hμDom_one]) (1 : ℝ)
    let L₁ : ℝ →L[ℝ] Lp ℝ 2 μDom := (ContinuousLinearMap.id ℝ ℝ).smulRight e₁
    let μ₀ : Measure (Lp ℝ 2 μDom) := (gaussianReal 0 1).map L₁
    let Φ : Lp ℝ 2 μDom → ℝ := fun q ↦ 2 * ‖q - e₁‖ ^ 2
    let R : Lp ℝ 2 μDom → ℝ := fun q ↦ 2 * ‖q‖
    IsProbabilityMeasure (gibbsPosterior μ₀ (fun q ↦ Φ q + R q)) ∧
      (∀ a : ℝ, IsMarkovKernel (daPcnKernel μ₀ (1 / 2) Φ R a) ∧
        (daPcnKernel μ₀ (1 / 2) Φ R a).IsReversible (gibbsPosterior μ₀ (fun q ↦ Φ q + R q)) ∧
        (daPcnKernel μ₀ (1 / 2) Φ R a).Invariant (gibbsPosterior μ₀ (fun q ↦ Φ q + R q))) ∧
      daPcnKernel μ₀ (1 / 2) Φ R (1 / 2) ≠ daPcnKernel μ₀ (1 / 2) Φ R 1 := by
  intro e₁ L₁ μ₀ Φ R
  have hμ_ne : μDom sDom ≠ ⊤ := by simp [hμDom_one]
  have he₁_norm : ‖e₁‖ = 1 := by
    have he₁_in : ⟪e₁, e₁⟫ = 1 := by
      dsimp only [e₁]
      rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one hsDom hsDom hμ_ne hμ_ne,
        inter_self, Measure.real, hμDom_one, ENNReal.toReal_one]
    nlinarith [norm_nonneg e₁, show ‖e₁‖ ^ 2 = 1 by rw [← real_inner_self_eq_norm_sq, he₁_in]]
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have hL₁_meas : Measurable L₁ := L₁.continuous.measurable
  have hmean : ∫ q, q ∂μ₀ = 0 := by
    change ∫ q, id q ∂((gaussianReal 0 1).map L₁) = 0
    rw [integral_map hL₁_meas.aemeasurable aestronglyMeasurable_id]; simp only [id_eq]
    change ∫ x, L₁ (id x) ∂gaussianReal 0 1 = 0
    rw [L₁.integral_comp_comm ((memLp_id_gaussianReal 1).integrable le_rfl)]
    simp only [id_eq, integral_id_gaussianReal, map_zero]
  have hΦ : Measurable Φ := by fun_prop
  have hR : Measurable R := by fun_prop
  have hint : Integrable (fun q ↦ Real.exp (-(Φ q + R q))) μ₀ :=
    Integrable.mono' (integrable_const (1 : ℝ)) (hΦ.add hR).neg.exp.aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
        dsimp only [Φ, R]; positivity)
  refine ⟨isProbabilityMeasure_gibbsPosterior hint, fun a ↦
    ⟨isMarkovKernel_daPcnKernel μ₀ (1 / 2) hΦ hR a,
      isReversible_daPcnKernel_gibbsPosterior hmean (by norm_num) hΦ hR a,
      invariant_daPcnKernel_gibbsPosterior hmean (by norm_num) hΦ hR a⟩,
    ?_⟩
  let s : Set (Lp ℝ 2 μDom) := (fun q : Lp ℝ 2 μDom ↦ ⟪q, e₁⟫) ⁻¹' Ioc (1 / 2 : ℝ) (3 / 4)
  have hs : MeasurableSet s :=
    measurableSet_Ioc.preimage (continuous_id.inner continuous_const).measurable
  have h0s : (0 : Lp ℝ 2 μDom) ∉ s := by simp [s]
  let g : ℝ → Lp ℝ 2 μDom := fun t ↦ (1 / 2 : ℝ) • L₁ t
  have hg_meas : Measurable g := (continuous_const_smul (1 / 2 : ℝ)).measurable.comp hL₁_meas
  have hP0 : pcnProposalKernel μ₀ (1 / 2) 0 0 = (gaussianReal 0 1).map g := by
    rw [pcnProposalKernel_apply,
      show pcnProposalMap (1 / 2 : ℝ) (0 : Lp ℝ 2 μDom) 0 = fun q : Lp ℝ 2 μDom ↦ (1 / 2 : ℝ) • q
        by ext q; simp,
      show μ₀ = (gaussianReal 0 1).map L₁ from rfl,
      Measure.map_map (continuous_const_smul (1 / 2 : ℝ)).measurable hL₁_meas]; rfl
  have hpre : g ⁻¹' s = Ioc (1 : ℝ) (3 / 2) := by
    ext t; have hgin : ⟪g t, e₁⟫ = (1 / 2 : ℝ) * t := by simp [g, L₁, inner_smul_left, he₁_norm]
    simp only [mem_preimage, s, hgin, mem_Ioc]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hP0_pos : 0 < pcnProposalKernel μ₀ (1 / 2) 0 0 s := by
    rw [hP0, Measure.map_apply hg_meas hs, hpre]
    exact gaussianReal_zero_one_Ioc_pos (by norm_num)
  have : IsProbabilityMeasure (pcnProposalKernel μ₀ (1 / 2) 0 0) :=
    ⟨by rw [hP0, Measure.map_apply hg_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine daPcnKernel_ne_of_sandwich _ _ (pcnProposalKernel μ₀ (1 / 2) 0) 0 s
    hP0_pos (measure_ne_top _ s) ?_ ?_
  · rw [daPcnKernel_apply_of_notMem μ₀ (1 / 2) hΦ hR 1 hs h0s, ← setLIntegral_const]
    refine setLIntegral_mono' hs fun q' hq' ↦ ENNReal.ofReal_le_ofReal ?_
    have hnorm : 1 / 2 < ‖q'‖ := by
      have hcs := abs_real_inner_le_norm q' e₁
      rw [he₁_norm, mul_one] at hcs; linarith [le_abs_self ⟪q', e₁⟫, hq'.1]
    have hs1 : daStageOneAccept R 1 0 q' ≤ Real.exp (-1) := by
      rw [daStageOneAccept_apply]; refine (min_le_right _ _).trans (Real.exp_le_exp.mpr ?_)
      simp only [R, norm_zero, mul_zero, sub_zero]; linarith
    exact (mul_le_of_le_one_right (daStageOneAccept_nonneg _ _ _ _)
      (daStageTwoAccept_le_one Φ R 1 0 q')).trans hs1
  · have hm_prod : Measurable (fun q' ↦ ENNReal.ofReal
        (daStageOneAccept R (1 / 2) 0 q' * daStageTwoAccept Φ R (1 / 2) 0 q')) :=
      ENNReal.measurable_ofReal.comp ((measurable_daStageOneAccept_right hR _ _).mul
        (measurable_daStageTwoAccept_right hΦ hR _ _))
    rw [daPcnKernel_apply_of_notMem μ₀ (1 / 2) hΦ hR (1 / 2) hs h0s, hP0,
      ← lintegral_indicator hs, lintegral_map (hm_prod.indicator hs) hg_meas]
    have h_ind : (fun t : ℝ ↦ s.indicator (fun q' ↦ ENNReal.ofReal
        (daStageOneAccept R (1 / 2) 0 q' * daStageTwoAccept Φ R (1 / 2) 0 q')) (g t)) =
        (Ioc (1 : ℝ) (3 / 2)).indicator (fun t : ℝ ↦ ENNReal.ofReal
          (daStageOneAccept R (1 / 2) 0 (g t) * daStageTwoAccept Φ R (1 / 2) 0 (g t))) := by
      rw [← hpre]; ext t; by_cases ht : g t ∈ s <;> simp [ht]
    rw [h_ind, lintegral_indicator measurableSet_Ioc, Measure.map_apply hg_meas hs, hpre,
      ← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
    have ht_pos : 0 < (1 / 2 : ℝ) * t := by linarith [ht.1]
    have hgt : g t = ((1 / 2 : ℝ) * t) • e₁ := by dsimp [g, L₁]; simp [smul_smul]
    have hgt_n : ‖g t‖ = (1 / 2 : ℝ) * t := by
      rw [hgt, norm_smul, he₁_norm, mul_one, Real.norm_of_nonneg ht_pos.le]
    have hgt_sub : ‖g t - e₁‖ = |(1 / 2 : ℝ) * t - 1| := by
      rw [hgt, show ((1 / 2 : ℝ) * t) • e₁ - e₁ = ((1 / 2 : ℝ) * t - 1) • e₁ by
        rw [sub_smul, one_smul], norm_smul, he₁_norm, mul_one, Real.norm_eq_abs]
    obtain ⟨_, hs1_r, hs2_r⟩ := da_witness_scalar_bounds
      (show (1 / 2 : ℝ) * t ∈ Ioc (1 / 2 : ℝ) (3 / 4) from
        ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have ht_pos' : 0 < t := by linarith [ht.1]
    have hs2 : daStageTwoAccept Φ R (1 / 2) 0 (g t) = 1 :=
      Eq.trans
        (by simp [Φ, R, hgt_sub, hgt_n, sq_abs, he₁_norm, abs_of_pos ht_pos']) hs2_r
    rw [hs2, mul_one]
    exact hs1_r.trans_eq (by simp [R, hgt_n, abs_of_pos ht_pos'])

end WitnessesAndErratum3

/-! ### 3. Erratum 4: Algorithm 1 Step 4 Rejection-Resampling vs. MH Self-Stay -/

section RejectionResamplingAndErratum4

section GeneralResampling

variable {Θ : Type*} [MeasurableSpace Θ]

/-- The **rejection-resampling transition kernel** (`"Otherwise, return step 2"` in literal
Algorithm 1 Step 4): repeats proposal draws $\theta' \sim P(\theta, \cdot)$ with acceptance
probability $\alpha(\theta, \theta')$ until acceptance, yielding $(P\,\theta.\mathrm{withDensity}
(\alpha\,\theta)) / \int_\Theta \alpha(\theta, \theta')\,P(\theta, \mathrm{d}\theta')$ when the
acceptance mass is nonzero (and $\delta_\theta$ otherwise). -/
noncomputable def rejectionResamplingKernel (P : Kernel Θ Θ) (α : Θ → Θ → ℝ≥0∞) :
    Kernel Θ Θ :=
  @dite _ (IsSFiniteKernel P ∧ Measurable (Function.uncurry α)) (Classical.propDecidable _)
    (fun h ↦ let K : Kernel Θ Θ := @Kernel.withDensity Θ Θ _ _ P h.1 α
      { toFun := fun θ ↦ if K θ univ = 0 then Measure.dirac θ else (K θ univ)⁻¹ • K θ
        measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
          have hmU : Measurable (fun θ ↦ K θ univ) := K.measurable_coe .univ
          have heq :
              (fun θ ↦ (if K θ univ = 0 then Measure.dirac θ else (K θ univ)⁻¹ • K θ) s) =
                fun θ ↦ if K θ univ = 0 then Measure.dirac θ s else (K θ univ)⁻¹ * K θ s := by
            ext θ; split_ifs <;> simp
          rw [heq]
          exact Measurable.ite (hmU (measurableSet_singleton 0))
            ((Kernel.id : Kernel Θ Θ).measurable_coe hs)
            (hmU.inv.mul (K.measurable_coe hs)) })
    (fun _ ↦ 0)

/-- Definitional unfolding of `Papers.«arxiv-2504.01360».rejectionResamplingKernel`. -/
theorem rejectionResamplingKernel_def (P : Kernel Θ Θ) (α : Θ → Θ → ℝ≥0∞) :
    rejectionResamplingKernel P α =
      @dite _ (IsSFiniteKernel P ∧ Measurable (Function.uncurry α)) (Classical.propDecidable _)
        (fun h ↦ let K : Kernel Θ Θ := @Kernel.withDensity Θ Θ _ _ P h.1 α
          { toFun := fun θ ↦ if K θ univ = 0 then Measure.dirac θ else (K θ univ)⁻¹ • K θ
            measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
              have hmU : Measurable (fun θ ↦ K θ univ) := K.measurable_coe .univ
              have heq :
                  (fun θ ↦ (if K θ univ = 0 then Measure.dirac θ else (K θ univ)⁻¹ • K θ) s) =
                    fun θ ↦
                      if K θ univ = 0 then Measure.dirac θ s else (K θ univ)⁻¹ * K θ s := by
                ext θ; split_ifs <;> simp
              rw [heq]
              exact Measurable.ite (hmU (measurableSet_singleton 0))
                ((Kernel.id : Kernel Θ Θ).measurable_coe hs)
                (hmU.inv.mul (K.measurable_coe hs)) })
        (fun _ ↦ 0) := by rfl

/-- Pointwise evaluation of `Papers.«arxiv-2504.01360».rejectionResamplingKernel` when the
single-trial acceptance probability is positive. -/
theorem rejectionResamplingKernel_apply_of_pos (P : Kernel Θ Θ) [hP : IsSFiniteKernel P]
    {α : Θ → Θ → ℝ≥0∞} (hα : Measurable (Function.uncurry α)) {θ : Θ}
    (hpos : 0 < ∫⁻ θ', α θ θ' ∂(P θ)) :
    rejectionResamplingKernel P α θ =
      (∫⁻ θ', α θ θ' ∂(P θ))⁻¹ • ((P θ).withDensity (α θ)) := by
  rw [rejectionResamplingKernel_def, dite_eq_left ⟨hP, hα⟩]; dsimp only [Kernel.coe_mk]
  have hK : Kernel.withDensity P α θ = (P θ).withDensity (α θ) := Kernel.withDensity_apply P hα θ
  have hU : Kernel.withDensity P α θ univ = ∫⁻ θ', α θ θ' ∂(P θ) := by
    rw [hK, withDensity_apply' _ univ, Measure.restrict_univ]
  rw [hU, hK, ite_eq_right hpos.ne']

/-- **Geometric retry series identity**: when $P$ is Markov, $\alpha \le 1$, and acceptance mass
is positive, `rejectionResamplingKernel` equals $\sum_{k=0}^\infty r(\theta)^k \int_s
\alpha(\theta, \theta')\,P(\theta, \mathrm{d}\theta')$. -/
theorem rejectionResamplingKernel_apply_eq_tsum (P : Kernel Θ Θ) [IsMarkovKernel P]
    {α : Θ → Θ → ℝ≥0∞} (hα : Measurable (Function.uncurry α)) (hle : ∀ θ θ', α θ θ' ≤ 1)
    {θ : Θ} (hpos : 0 < ∫⁻ θ', α θ θ' ∂(P θ)) {s : Set Θ} (hs : MeasurableSet s) :
    rejectionResamplingKernel P α θ s =
      ∑' k : ℕ, (acceptRejectRejectionProb P α θ) ^ k * ∫⁻ θ' in s, α θ θ' ∂(P θ) := by
  have hZ_le : ∫⁻ θ', α θ θ' ∂(P θ) ≤ 1 :=
    (lintegral_mono (hle θ)).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  rw [rejectionResamplingKernel_apply_of_pos P hα hpos, smul_apply, withDensity_apply _ hs,
    smul_eq_mul, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
    acceptRejectRejectionProb_eq_one_sub P hα θ (hle θ),
    ENNReal.sub_sub_cancel ENNReal.one_ne_top hZ_le]

/-- Markov preservation for `Papers.«arxiv-2504.01360».rejectionResamplingKernel`. -/
theorem isMarkovKernel_rejectionResamplingKernel (P : Kernel Θ Θ) [hP : IsMarkovKernel P]
    {α : Θ → Θ → ℝ≥0∞} (hα : Measurable (Function.uncurry α)) (hle : ∀ θ θ', α θ θ' ≤ 1) :
    IsMarkovKernel (rejectionResamplingKernel P α) := by
  refine ⟨fun θ ↦ ⟨?_⟩⟩
  rw [rejectionResamplingKernel_def, dite_eq_left ⟨inferInstance, hα⟩]; dsimp only [Kernel.coe_mk]
  set K : Kernel Θ Θ := Kernel.withDensity P α
  by_cases h0 : K θ univ = 0
  · simp [h0]
  · rw [ite_eq_right h0, smul_apply, smul_eq_mul]
    have hK_le : K θ univ ≤ 1 := by
      rw [Kernel.withDensity_apply' P hα θ univ, Measure.restrict_univ]
      exact (lintegral_mono (hle θ)).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    exact ENNReal.inv_mul_cancel h0 (ne_top_of_le_ne_top ENNReal.one_ne_top hK_le)

end GeneralResampling

section TwoPointCounterexample

private lemma ennreal_eq_of_toReal {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (h : a.toReal = b.toReal) : a = b := (ENNReal.toReal_eq_toReal_iff' ha hb).mp h

private lemma setLIntegral_singleton_eq {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (μ : Measure Θ) (f : Θ → ℝ≥0∞) (x : Θ) :
    ∫⁻ y in {x}, f y ∂μ = f x * μ {x} := by
  rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm]

/-- Fair two-point prior $\mu_0 = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ on `Fin 2`. -/
noncomputable def twoPointPrior : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

/-- Definitional unfolding of `Papers.«arxiv-2504.01360».twoPointPrior`. -/
theorem twoPointPrior_def :
    twoPointPrior =
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := by rfl

instance instIsProbabilityMeasureTwoPointPrior : IsProbabilityMeasure twoPointPrior :=
  ⟨by simp only [twoPointPrior_def, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
    one_div, ENNReal.inv_two_add_inv_two]⟩

/-- Two-point misfit potential $\Phi_2(0) = 0$, $\Phi_2(1) = \ln 2$. -/
noncomputable def twoPointPhi (i : Fin 2) : ℝ := if i = 0 then 0 else Real.log 2

/-- Definitional unfolding of `Papers.«arxiv-2504.01360».twoPointPhi`. -/
theorem twoPointPhi_def :
    twoPointPhi = fun i : Fin 2 ↦ if i = 0 then 0 else Real.log 2 := by rfl

@[simp] theorem twoPointPhi_zero : twoPointPhi 0 = 0 := by simp [twoPointPhi_def]
@[simp] theorem twoPointPhi_one : twoPointPhi 1 = Real.log 2 := by simp [twoPointPhi_def]

/-- Two-point target Gibbs posterior on `Fin 2` for $\mu_0 = (1/2, 1/2)$, $\Phi_2 = (0, \ln 2)$,
and $R_2 \equiv 0$, with weights $(2/3, 1/3)$. -/
noncomputable def twoPointGibbsTarget : Measure (Fin 2) :=
  gibbsPosterior twoPointPrior (fun q ↦ twoPointPhi q + (0 : Fin 2 → ℝ) q)

/-- Definitional unfolding of `Papers.«arxiv-2504.01360».twoPointGibbsTarget`. -/
theorem twoPointGibbsTarget_def :
    twoPointGibbsTarget =
      gibbsPosterior twoPointPrior (fun q ↦ twoPointPhi q + (0 : Fin 2 → ℝ) q) := by rfl

private lemma twoPointPrior_singleton :
    twoPointPrior {0} = 1 / 2 ∧ twoPointPrior {1} = 1 / 2 := by
  have h01 : (0 : Fin 2) ∉ ({1} : Set (Fin 2)) := by simp
  have h10 : (1 : Fin 2) ∉ ({0} : Set (Fin 2)) := by simp
  constructor <;> rw [twoPointPrior_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  · simp [h10]
  · simp [h01]

/-- Exact singleton masses $(2/3, 1/3)$ of `Papers.«arxiv-2504.01360».twoPointGibbsTarget`. -/
theorem twoPointGibbsTarget_singleton :
    twoPointGibbsTarget {0} = 2 / 3 ∧ twoPointGibbsTarget {1} = 1 / 3 := by
  obtain ⟨hs0, hs1⟩ := twoPointPrior_singleton
  have hi : ∀ i : Fin 2, Integrable (fun q ↦ Real.exp (-(twoPointPhi q + (0 : Fin 2 → ℝ) q)))
      (Measure.dirac i) := fun _ ↦ integrable_dirac (by simp)
  have hZ : gibbsPartition twoPointPrior (fun q ↦ twoPointPhi q + (0 : Fin 2 → ℝ) q) = 3 / 4 := by
    rw [gibbsPartition_eq_integral, twoPointPrior_def,
      integral_add_measure ((hi 0).smul_measure (by simp)) ((hi 1).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul,
      smul_eq_mul]
    simp [twoPointPhi_zero, twoPointPhi_one, Real.exp_neg, Real.exp_log zero_lt_two]; norm_num
  have h12 : (1 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (by simp)
  rw [twoPointGibbsTarget_def, gibbsPosterior_eq_smul_withDensity twoPointPrior
    Measurable.of_discrete, hZ]
  constructor <;> rw [smul_apply, withDensity_apply _ (measurableSet_singleton _),
      setLIntegral_singleton_eq, smul_eq_mul]
  · rw [hs0]; refine ennreal_eq_of_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h12)) (ENNReal.div_ne_top (by simp) (by simp)) ?_
    simp [ENNReal.toReal_div]; norm_num
  · rw [hs1]; refine ennreal_eq_of_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h12)) (ENNReal.div_ne_top (by simp) (by simp)) ?_
    simp [Real.exp_neg, Real.exp_log zero_lt_two]; norm_num

/-- Literal Algorithm 1 Step 4 rejection-resampling kernel on `Fin 2` with proposal
`twoPointPrior`, $R_2 \equiv 0$, and $\Phi_2 = (0, \ln 2)$. -/
noncomputable def alg1ResamplingKernel (a : ℝ) : Kernel (Fin 2) (Fin 2) :=
  rejectionResamplingKernel (Kernel.const (Fin 2) twoPointPrior)
    (fun q q' ↦ ENNReal.ofReal (daStageOneAccept (0 : Fin 2 → ℝ) a q q' *
      daStageTwoAccept twoPointPhi (0 : Fin 2 → ℝ) a q q'))

/-- Definitional unfolding of `Papers.«arxiv-2504.01360».alg1ResamplingKernel`. -/
theorem alg1ResamplingKernel_def (a : ℝ) :
    alg1ResamplingKernel a =
      rejectionResamplingKernel (Kernel.const (Fin 2) twoPointPrior)
        (fun q q' ↦ ENNReal.ofReal (daStageOneAccept (0 : Fin 2 → ℝ) a q q' *
          daStageTwoAccept twoPointPhi (0 : Fin 2 → ℝ) a q q')) := by rfl

/-- Exact transition probabilities of `Papers.«arxiv-2504.01360».alg1ResamplingKernel`:
$P(0 \to 0) = 2/3$, $P(0 \to 1) = 1/3$, $P(1 \to 0) = 1/2$, $P(1 \to 1) = 1/2$. -/
theorem alg1ResamplingKernel_transition_probs (a : ℝ) :
    alg1ResamplingKernel a 0 {0} = 2 / 3 ∧ alg1ResamplingKernel a 0 {1} = 1 / 3 ∧
      alg1ResamplingKernel a 1 {0} = 1 / 2 ∧ alg1ResamplingKernel a 1 {1} = 1 / 2 := by
  let α : Fin 2 → Fin 2 → ℝ≥0∞ := fun q q' ↦
    ENNReal.ofReal (daStageOneAccept (0 : Fin 2 → ℝ) a q q' *
      daStageTwoAccept twoPointPhi (0 : Fin 2 → ℝ) a q q')
  have hα : Measurable (Function.uncurry α) := Measurable.of_discrete
  have hα00 : α 0 0 = 1 := by simp [α]
  have hα01 : α 0 1 = 1 / 2 := by
    simp [α, daStageOneAccept_apply, daStageTwoAccept_apply, Real.exp_neg,
      Real.exp_log zero_lt_two, ENNReal.ofReal_inv_of_pos zero_lt_two, one_div]
  have hα10 : α 1 0 = 1 := by simp [α, daStageTwoAccept_apply, Real.exp_log zero_lt_two]
  have hα11 : α 1 1 = 1 := by simp [α]
  have hlint : ∀ f : Fin 2 → ℝ≥0∞,
      ∫⁻ q', f q' ∂twoPointPrior = (1 / 2 : ℝ≥0∞) * f 0 + (1 / 2 : ℝ≥0∞) * f 1 := fun f ↦ by
    rw [twoPointPrior_def, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul]
  have h12 : (1 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (by simp)
  have hZ0 : ∫⁻ q', α 0 q' ∂twoPointPrior = 3 / 4 := by
    refine ennreal_eq_of_toReal ?_ (ENNReal.div_ne_top (by simp) (by simp)) ?_
    · rw [hlint, hα00, hα01]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top h12 (by simp), ENNReal.mul_ne_top h12 h12⟩
    · rw [hlint, hα00, hα01, ENNReal.toReal_add (ENNReal.mul_ne_top h12 (by simp))
        (ENNReal.mul_ne_top h12 h12)]
      simp [ENNReal.toReal_div]; norm_num
  have hZ1 : ∫⁻ q', α 1 q' ∂twoPointPrior = 1 := by
    rw [hlint, hα10, hα11, mul_one, one_div, ENNReal.inv_two_add_inv_two]
  have hpos0 : 0 < ∫⁻ q', α 0 q' ∂(Kernel.const (Fin 2) twoPointPrior 0) := by
    rw [Kernel.const_apply, hZ0]; exact ENNReal.div_pos (by norm_num) (by norm_num)
  have hpos1 : 0 < ∫⁻ q', α 1 q' ∂(Kernel.const (Fin 2) twoPointPrior 1) := by
    rw [Kernel.const_apply, hZ1]; exact zero_lt_one
  obtain ⟨hs0, hs1⟩ := twoPointPrior_singleton
  have hm : IsMarkovKernel (alg1ResamplingKernel a) :=
    isMarkovKernel_rejectionResamplingKernel _ hα fun q q' ↦ ENNReal.ofReal_le_one.mpr
      ((mul_le_of_le_one_right (daStageOneAccept_nonneg _ _ _ _)
        (daStageTwoAccept_le_one _ _ _ _ _)).trans (daStageOneAccept_le_one _ _ _ _))
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    refine ennreal_eq_of_toReal (measure_ne_top _ _) (ENNReal.div_ne_top (by simp) (by simp)) ?_
  · rw [alg1ResamplingKernel_def, rejectionResamplingKernel_apply_of_pos _ hα hpos0,
      Kernel.const_apply, hZ0, smul_apply, withDensity_apply _ (measurableSet_singleton 0),
      setLIntegral_singleton_eq, hα00, smul_eq_mul, hs0]
    simp [ENNReal.toReal_inv, ENNReal.toReal_div]; norm_num
  · rw [alg1ResamplingKernel_def, rejectionResamplingKernel_apply_of_pos _ hα hpos0,
      Kernel.const_apply, hZ0, smul_apply, withDensity_apply _ (measurableSet_singleton 1),
      setLIntegral_singleton_eq, hα01, smul_eq_mul, hs1]
    simp [ENNReal.toReal_inv, ENNReal.toReal_div]; norm_num
  · rw [alg1ResamplingKernel_def, rejectionResamplingKernel_apply_of_pos _ hα hpos1,
      Kernel.const_apply, hZ1, inv_one, one_smul, withDensity_apply _ (measurableSet_singleton 0),
      setLIntegral_singleton_eq, hα10, hs0]; simp
  · rw [alg1ResamplingKernel_def, rejectionResamplingKernel_apply_of_pos _ hα hpos1,
      Kernel.const_apply, hZ1, inv_one, one_smul, withDensity_apply _ (measurableSet_singleton 1),
      setLIntegral_singleton_eq, hα11, hs1]; simp

/-- Exact characterization of the unique stationary probability distribution $(3/5, 2/5)$ of
`Papers.«arxiv-2504.01360».alg1ResamplingKernel`. -/
theorem invariant_alg1ResamplingKernel_iff (a : ℝ) (π : Measure (Fin 2))
    [IsProbabilityMeasure π] :
    (alg1ResamplingKernel a).Invariant π ↔ π {0} = 3 / 5 ∧ π {1} = 2 / 5 := by
  obtain ⟨p00, p01, p10, p11⟩ := alg1ResamplingKernel_transition_probs a
  have hsum : π {0} + π {1} = 1 := by
    have huniv : ({(0 : Fin 2)} ∪ {1} : Set (Fin 2)) = univ := by ext i; fin_cases i <;> simp
    rw [← measure_union (Set.disjoint_singleton.mpr (by decide)) (measurableSet_singleton 1),
      huniv, measure_univ]
  have hfin0 : π {0} ≠ ⊤ := measure_ne_top π _; have hfin1 : π {1} ≠ ⊤ := measure_ne_top π _
  have h23 : (2 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have h13 : (1 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have h12 : (1 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have h35 : (3 / 5 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have h25 : (2 / 5 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have hbind0 : (π.bind (alg1ResamplingKernel a)) {0} = π {0} * (2 / 3) + π {1} * (1 / 2) := by
    rw [Measure.bind_apply (measurableSet_singleton 0) (Kernel.aemeasurable _), lintegral_fintype,
      Fin.sum_univ_two, p00, p10, mul_comm (2 / 3 : ℝ≥0∞), mul_comm (1 / 2 : ℝ≥0∞)]
  have hbind1 : (π.bind (alg1ResamplingKernel a)) {1} = π {0} * (1 / 3) + π {1} * (1 / 2) := by
    rw [Measure.bind_apply (measurableSet_singleton 1) (Kernel.aemeasurable _), lintegral_fintype,
      Fin.sum_univ_two, p01, p11, mul_comm (1 / 3 : ℝ≥0∞), mul_comm (1 / 2 : ℝ≥0∞)]
  constructor
  · intro hinv
    have heq0 : (π {0} * (2 / 3) + π {1} * (1 / 2)).toReal = (π {0}).toReal := by
      rw [← hbind0, hinv.def]
    have hsumr : (π {0}).toReal + (π {1}).toReal = 1 := by
      rw [← ENNReal.toReal_add hfin0 hfin1, hsum, ENNReal.toReal_one]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top hfin0 h23) (ENNReal.mul_ne_top hfin1 h12),
      ENNReal.toReal_mul, ENNReal.toReal_mul] at heq0
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at heq0
    exact ⟨ennreal_eq_of_toReal hfin0 h35 (by simp [ENNReal.toReal_div]; linarith),
      ennreal_eq_of_toReal hfin1 h25 (by simp [ENNReal.toReal_div]; linarith)⟩
  · rintro ⟨h0, h1⟩
    rw [Kernel.Invariant]
    nth_rw 1 [← Measure.sum_smul_dirac (μ := π.bind (alg1ResamplingKernel a))]
    nth_rw 2 [← Measure.sum_smul_dirac (μ := π)]
    refine congrArg Measure.sum
      (funext fun i ↦ congr_arg (fun x : ℝ≥0∞ ↦ x • Measure.dirac i) ?_)
    fin_cases i
    · change (π.bind (alg1ResamplingKernel a)) {0} = π {0}; rw [hbind0, h0, h1]
      refine ennreal_eq_of_toReal
        (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top h35 h23, ENNReal.mul_ne_top h25 h12⟩) h35 ?_
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top h35 h23) (ENNReal.mul_ne_top h25 h12)]
      simp [ENNReal.toReal_div]; norm_num
    · change (π.bind (alg1ResamplingKernel a)) {1} = π {1}; rw [hbind1, h0, h1]
      refine ennreal_eq_of_toReal
        (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top h35 h13, ENNReal.mul_ne_top h25 h12⟩) h25 ?_
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top h35 h13) (ENNReal.mul_ne_top h25 h12)]
      simp [ENNReal.toReal_div]; norm_num

/-- **Erratum 4 disproof (Algorithm 1 Step 4 rejection-resampling bug, lines 1317–1318)**:
`alg1ResamplingKernel` is **not** invariant with respect to `twoPointGibbsTarget` $(2/3, 1/3)$
for any $a \in \mathbb{R}$, as its unique stationary law is $(3/5, 2/5) \ne (2/3, 1/3)$. -/
theorem not_invariant_alg1_resampling_twoPoint (a : ℝ) :
    ¬ (alg1ResamplingKernel a).Invariant twoPointGibbsTarget := by
  have : IsProbabilityMeasure twoPointGibbsTarget := by
    rw [twoPointGibbsTarget_def]
    refine isProbabilityMeasure_gibbsPosterior (Integrable.mono' (integrable_const (1 : ℝ))
      Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun q ↦ by
        fin_cases q <;> simp [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff,
          Real.log_nonneg one_le_two]))
  intro hinv
  have heq : (3 / 5 : ℝ≥0∞) = 2 / 3 :=
    ((invariant_alg1ResamplingKernel_iff a twoPointGibbsTarget).mp hinv).1.symm.trans
      twoPointGibbsTarget_singleton.1
  have heqr := congrArg ENNReal.toReal heq
  simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat] at heqr; norm_num at heqr

/-- **Repair via Metropolis–Hastings self-stay ($q^{(n)} := q^{(n-1)}$)**: replacing rejection
resampling on the same two-point problem by the Delayed-Acceptance MH kernel with self-stay
yields detailed balance and invariance for `twoPointGibbsTarget`. -/
theorem alg1CorrectedKernel_reversible_and_invariant (a : ℝ) :
    let P : Kernel (Fin 2) (Fin 2) := Kernel.const (Fin 2) twoPointPrior
    let K₁ : Kernel (Fin 2) (Fin 2) :=
      acceptRejectKernel P (gibbsAcceptProb (fun x ↦ a * (0 : Fin 2 → ℝ) x))
    let K_corr : Kernel (Fin 2) (Fin 2) :=
      delayedAcceptanceKernel K₁ (fun x ↦ ENNReal.ofReal (Real.exp (-a * (0 : Fin 2 → ℝ) x)))
        (fun x ↦ ENNReal.ofReal (Real.exp (-(twoPointPhi x + (0 : Fin 2 → ℝ) x))))
    K_corr.IsReversible twoPointGibbsTarget ∧ K_corr.Invariant twoPointGibbsTarget := by
  intro P K₁ K_corr
  let πHat : Fin 2 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-a * (0 : Fin 2 → ℝ) x))
  let πTilde : Fin 2 → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (Real.exp (-(twoPointPhi x + (0 : Fin 2 → ℝ) x)))
  have hP_rev : P.IsReversible twoPointPrior := fun A B _ _ ↦ by
    simp only [P, Kernel.const_apply, lintegral_const, Measure.restrict_apply .univ, univ_inter]
    exact mul_comm _ _
  have : IsMarkovKernel K₁ :=
    isMarkovKernel_acceptRejectKernel P
      (measurable_uncurry_gibbsAcceptProb Measurable.of_discrete) (gibbsAcceptProb_le_one _)
  have hrev₁ : K₁.IsReversible (twoPointPrior.withDensity πHat) := by
    have hα : gibbsAcceptProb (fun x ↦ a * (0 : Fin 2 → ℝ) x) = targetRatioAcceptProb πHat := by
      ext x y; rw [gibbsAcceptProb_eq_targetRatioAcceptProb]; simp only [πHat, neg_mul]
    rw [show K₁ = acceptRejectKernel P (gibbsAcceptProb (fun x ↦ a * (0 : Fin 2 → ℝ) x)) from rfl,
      hα]
    exact isReversible_acceptRejectKernel_withDensity hP_rev Measurable.of_discrete
      fun _ ↦ ENNReal.ofReal_ne_top
  have hrev_wd : K_corr.IsReversible (twoPointPrior.withDensity πTilde) :=
    isReversible_delayedAcceptanceKernel twoPointPrior K₁ Measurable.of_discrete
      Measurable.of_discrete (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ ↦ ENNReal.ofReal_ne_top)
      hrev₁ (ae_of_all _ fun _ hq ↦ absurd hq (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)))
  have hrev : K_corr.IsReversible twoPointGibbsTarget := by
    rw [twoPointGibbsTarget_def,
      gibbsPosterior_eq_smul_withDensity twoPointPrior Measurable.of_discrete]
    exact isReversible_smul_measure hrev_wd _
  have : IsMarkovKernel K_corr :=
    isMarkovKernel_delayedAcceptanceKernel K₁ Measurable.of_discrete Measurable.of_discrete
  exact ⟨hrev, hrev.invariant⟩

end TwoPointCounterexample

end RejectionResamplingAndErratum4

end Papers.arxiv_2504_01360
