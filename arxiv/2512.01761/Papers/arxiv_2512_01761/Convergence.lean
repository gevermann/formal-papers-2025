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

public import Papers.arxiv_2512_01761.GaussianMoments
public import Papers.arxiv_2512_01761.TailControl

import Mathlib.Topology.UniformSpace.Dini

/-!
# Compact-Uniform Envelope Convergence, Quantitative Gap Bounds, and Polynomial Moments

Formalization of Section 4.2 (`04_convergence_proofs.tex`, lines 325–690) of Solal Martin,
Emilie Chouzenoux, and Víctor Elvira, *A novel sequential method for building upper and lower
bounds of moments of distributions* (`arXiv:2512.01761v2`), under standard Lean axioms.

We establish:
1. **Pointwise and compact-uniform envelope convergence (Dini's theorem)**: when `T` is a monotone
   sequence of nonempty finite tangency sets with dense union in `ℝ` and the majorant curvature `β`
   is bounded above on every compact subset of `ℝ` (in particular whenever `β` is continuous, or
   piecewise bounded as for `huberCurvature`), `piecewiseMinorant` and `piecewiseMajorant` converge
   pointwise and uniformly on every compact set to `unnormLogDensity φ`, while `envelopeGap` and
   `|g x| * envelopeGap` (for any continuous `g`) converge uniformly on compacts to `0`, and
   `seqEnvelopeGapLimit = 0`.
2. **Quantitative `G^{(n)}` bound and convergence of monomial bounds**: combining uniform
   inside-compact convergence on `negTailCompact ∪ posTailCompact` with outside-compact Chebyshev
   tail bounds yields the explicit quantitative eventual bound on `|compoundGap (monomialFun k)|`,
   `lim_{n → ∞} compoundGap (monomialFun k) = 0` for all `k : ℕ`, and convergence of both
   `compoundLowerBound` and `compoundUpperBound` to `momentIntegral (monomialFun k) φ` (and to
   `normConst φ` at `k = 0`).
3. **Polynomial and polynomially-bounded extensions & closed-form truncated-Gaussian moments**:
   term-by-term polynomial gap bound `compoundGap_polynomial_le_sum_monomialFun`, convergence of
   `compoundGap`, `compoundLowerBound`, and `compoundUpperBound` for arbitrary polynomials
   `P : Polynomial ℝ` and arbitrary polynomially-bounded `AEStronglyMeasurable` integrands, and
   closed-form evaluation of `∫ x in Set.Icc a b, P.eval x * (C * gaussDensity μ σ x)` via
   `stdNormalCDF` and `truncGaussMoment`.

## Main declarations

- **Pointwise & compact-uniform envelope convergence**:
  `tendsto_piecewiseMinorant_unnormLogDensity`, `tendsto_piecewiseMajorant_unnormLogDensity`,
  `tendsto_envelopeGap_zero`, `seqEnvelopeGapLimit_eq_zero`,
  `tendstoUniformlyOn_envelopeGap_zero`,
  `tendstoUniformlyOn_piecewiseMinorant_unnormLogDensity`,
  `tendstoUniformlyOn_piecewiseMajorant_unnormLogDensity`,
  `tendstoUniformlyOn_mul_envelopeGap_zero`,
  `tendsto_setIntegral_Icc_mul_envelopeGap_zero`.
- **Quantitative `G^{(n)}` bounds & monomial convergence**:
  `eventually_compoundGap_monomialFun_le`,
  `exists_eventually_compoundGap_monomialFun_le_of_pos`,
  `exists_eventually_funPosPart_funNegPart_integral_le_of_odd`,
  `tendsto_compoundGap_monomialFun_zero`,
  `tendsto_compoundGap_monomialFun_zero_of_continuous`,
  `tendsto_compoundBounds_monomialFun`, `tendsto_compoundBounds_const_one`.
- **Polynomial & general integrands + closed-form truncated-Gaussian evaluation**:
  `compoundGap_polynomial_le_sum_monomialFun`, `tendsto_compoundGap_polynomial_zero`,
  `tendsto_compoundBounds_polynomial`, `tendsto_compoundGap_zero_of_abs_le`,
  `tendsto_compoundBounds_of_abs_le`,
  `setIntegral_Icc_polynomial_mul_gaussDensity_eq_sum_truncGaussMoment`,
  `setIntegral_Icc_monomialFun_mul_gaussDensity_eq_truncGaussMoment`,
  `integral_polynomial_mul_gaussDensity_eq_sum`.

## Source correspondence

- Section 4.2 (`04_convergence_proofs.tex`, lines 325–690):
  - `\label{th1:convergence}`, `\eqref{eq:H-net_thm}`, `\eqref{eq:int_outside_compact_f+}`,
    `\eqref{eq:int_outside_compact_f-}`, `\eqref{eq:global_G_bound}`, and proof estimates
    `\eqref{eq:equicont_assumed_thm2}`–`\eqref{eq:int_f+_thm2}`,
    `\eqref{eq:Lip_b_thm2}`–`\eqref{eq:Lip_h_thm2}`:
    `tendstoUniformlyOn_mul_envelopeGap_zero`, `eventually_compoundGap_monomialFun_le`,
    `exists_eventually_compoundGap_monomialFun_le_of_pos`,
    `exists_eventually_funPosPart_funNegPart_integral_le_of_odd`,
    `tendsto_compoundGap_monomialFun_zero`, `tendsto_compoundBounds_monomialFun`.
  - `\label{remarkmonomial}`:
    `compoundGap_polynomial_le_sum_monomialFun`, `tendsto_compoundGap_polynomial_zero`,
    `tendsto_compoundBounds_polynomial`,
    `setIntegral_Icc_polynomial_mul_gaussDensity_eq_sum_truncGaussMoment`,
    `setIntegral_Icc_monomialFun_mul_gaussDensity_eq_truncGaussMoment`,
    `integral_polynomial_mul_gaussDensity_eq_sum`.

## Formalization notes

1. `tendstoUniformlyOn_envelopeGap_zero` and `tendsto_compoundGap_monomialFun_zero` generalize
   `arXiv:2512.01761v2`'s continuity assumption (`04_convergence_proofs.tex:2`, used via
   `\eqref{eq:Lip_b_thm2}`–`\eqref{eq:Lip_h_thm2}` in Theorem `\label{th1:convergence}`,
   lines 333–638) to `∀ K : Set ℝ, IsCompact K → BddAbove (β '' K)` (covering piecewise-bounded
   curvatures such as `huberCurvature`, as well as continuous `β`), while
   `ConvergenceSharpness.not_tendsto_compoundGap_zero_of_unbounded_beta` shows local compact
   boundedness cannot be omitted.
2. `eventually_compoundGap_monomialFun_le` and `exists_eventually_compoundGap_monomialFun_le_of_pos`
   use `max 0 (posTailMean ...)` and `max 0 (-negTailMean ...)` (which simplify to `posTailMean`
   and `-negTailMean` for `1 ≤ k`) so that interval lengths `\mathrm{Leb}(K^+)` and
   `\mathrm{Leb}(K^-)` from `\eqref{eq:size_compact_f+}` and `\eqref{eq:size_compact_f-}`
   (`04_convergence_proofs.tex:130, 143`) remain nonnegative even at `k = 0` when
   `\widetilde{\mu}(s_0) + b_+ < 0` in proof lines `439, 447` of `04_convergence_proofs.tex` (and
   similarly for `K^-` in lines `461–465`).
-/

public section
noncomputable section

namespace Papers.arxiv_2512_01761

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators NNReal ENNReal Polynomial

/-! ### 1. Pointwise and Compact-Uniform Envelope Convergence -/
section EnvelopeConvergence

/-- Pointwise convergence of `piecewiseMinorant φ β (T n) (hT n) x` to `unnormLogDensity φ x` along
any monotone sequence `T` of nonempty finite tangency sets with dense union in `ℝ`, assuming `β` is
bounded above on compact sets. -/
theorem tendsto_piecewiseMinorant_unnormLogDensity {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    (hβ_bdd : ∀ K : Set ℝ, IsCompact K → BddAbove (β '' K))
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    (hdense : Dense (⋃ n : ℕ, (T n : Set ℝ))) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ piecewiseMinorant φ β (T n) (hT n) x) atTop
      (𝓝 (unnormLogDensity φ x)) := by
  obtain ⟨B, hB⟩ := hβ_bdd (Set.Icc (x - 1) (x + 1)) isCompact_Icc
  let M : ℝ := max B 1
  let u_min : ℝ → ℝ := fun t ↦ Real.exp (-(φ t + deriv φ t * (x - t) + M / 2 * (x - t) ^ 2))
  have hu_cont : Continuous u_min := by
    have hφ_cont : Continuous φ := hβ.1.continuous
    have hdφ_cont : Continuous (deriv φ) := continuous_deriv_of_curvatures hβ hν
    dsimp only [u_min]
    exact Real.continuous_exp.comp
      ((hφ_cont.add (hdφ_cont.mul (continuous_const.sub continuous_id))).add
        (continuous_const.mul ((continuous_const.sub continuous_id).pow 2))).neg
  have hu_x : u_min x = unnormLogDensity φ x := by
    dsimp only [u_min]; rw [unnormLogDensity_apply]; simp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hu_cont.continuousAt ε hε
  let δ : ℝ := min 1 δ₀
  have hδ_pos : 0 < δ := lt_min one_pos hδ₀_pos
  obtain ⟨t, ht_ball, ht_union⟩ := Metric.dense_iff.mp hdense x δ hδ_pos
  obtain ⟨N, htN⟩ := Set.mem_iUnion.mp ht_union
  have ht_dist : |t - x| < δ := by rwa [Metric.mem_ball, Real.dist_eq] at ht_ball
  have ht_Icc : t ∈ Set.Icc (x - 1) (x + 1) := by
    have h1 : |t - x| < 1 := ht_dist.trans_le (min_le_left 1 δ₀)
    rw [abs_lt] at h1
    exact ⟨by linarith, by linarith⟩
  have hβt_le : β t ≤ M := (hB ⟨t, ht_Icc, rfl⟩).trans (le_max_left B 1)
  have hu_lt : unnormLogDensity φ x - ε < u_min t := by
    have hlt := hδ₀ (show dist t x < δ₀ by
      rw [Real.dist_eq]; exact ht_dist.trans_le (min_le_right 1 δ₀))
    rw [hu_x, Real.dist_eq, abs_lt] at hlt
    linarith
  have hu_le_min : u_min t ≤ gaussMinorant φ β t x := by
    rw [gaussMinorant_eq_exp φ (hβ.2.1 t) x]
    dsimp only [u_min]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hsq : 0 ≤ (x - t) ^ 2 := sq_nonneg (x - t)
    nlinarith
  refine ⟨N, fun n hn ↦ ?_⟩
  have ht_mem : t ∈ T n := hmono hn (Finset.mem_coe.mp htN)
  have hle_pi : piecewiseMinorant φ β (T n) (hT n) x ≤ unnormLogDensity φ x :=
    piecewiseMinorant_le_unnormLogDensity hβ (T n) (hT n) x
  have hge_u : u_min t ≤ piecewiseMinorant φ β (T n) (hT n) x :=
    hu_le_min.trans (gaussMinorant_le_piecewiseMinorant φ β (hT n) ht_mem x)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Pointwise convergence of `piecewiseMajorant φ ν (T n) (hT n) x` to `unnormLogDensity φ x` along
any monotone sequence `T` of nonempty finite tangency sets with dense union in `ℝ` (requiring no
boundedness assumption on `ν`, since `0 < ν t` makes the quadratic exponent term negative). -/
theorem tendsto_piecewiseMajorant_unnormLogDensity {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    (hdense : Dense (⋃ n : ℕ, (T n : Set ℝ))) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ piecewiseMajorant φ ν (T n) (hT n) x) atTop
      (𝓝 (unnormLogDensity φ x)) := by
  let u_maj : ℝ → ℝ := fun t ↦ Real.exp (-(φ t + deriv φ t * (x - t)))
  have hu_cont : Continuous u_maj := by
    have hφ_cont : Continuous φ := hβ.1.continuous
    have hdφ_cont : Continuous (deriv φ) := continuous_deriv_of_curvatures hβ hν
    dsimp only [u_maj]
    exact Real.continuous_exp.comp
      (hφ_cont.add (hdφ_cont.mul (continuous_const.sub continuous_id))).neg
  have hu_x : u_maj x = unnormLogDensity φ x := by
    dsimp only [u_maj]; rw [unnormLogDensity_apply]; simp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hu_cont.continuousAt ε hε
  obtain ⟨t, ht_ball, ht_union⟩ := Metric.dense_iff.mp hdense x δ hδ_pos
  obtain ⟨N, htN⟩ := Set.mem_iUnion.mp ht_union
  have hu_lt : u_maj t < unnormLogDensity φ x + ε := by
    have hlt := hδ (Metric.mem_ball.mp ht_ball)
    rw [hu_x, Real.dist_eq, abs_lt] at hlt
    linarith
  have hmaj_le_u : gaussMajorant φ ν t x ≤ u_maj t := by
    rw [gaussMajorant_eq_exp φ (hν.2.1 t) x]
    dsimp only [u_maj]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hpos : 0 ≤ ν t / 2 * (x - t) ^ 2 :=
      mul_nonneg (div_nonneg (hν.2.1 t).le zero_le_two) (sq_nonneg _)
    linarith
  refine ⟨N, fun n hn ↦ ?_⟩
  have ht_mem : t ∈ T n := hmono hn (Finset.mem_coe.mp htN)
  have hge_pi : unnormLogDensity φ x ≤ piecewiseMajorant φ ν (T n) (hT n) x :=
    unnormLogDensity_le_piecewiseMajorant hν (T n) (hT n) x
  have hle_u : piecewiseMajorant φ ν (T n) (hT n) x ≤ u_maj t :=
    (piecewiseMajorant_le_gaussMajorant φ ν (hT n) ht_mem x).trans hmaj_le_u
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Pointwise convergence of `envelopeGap φ β ν (T n) (hT n) x` to `0` along a monotone sequence of
nonempty tangency sets with dense union when `β` is bounded above on compact sets. -/
theorem tendsto_envelopeGap_zero {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    (hβ_bdd : ∀ K : Set ℝ, IsCompact K → BddAbove (β '' K))
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    (hdense : Dense (⋃ n : ℕ, (T n : Set ℝ))) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ envelopeGap φ β ν (T n) (hT n) x) atTop (𝓝 0) := by
  simpa only [envelopeGap_apply, sub_self] using
    (tendsto_piecewiseMajorant_unnormLogDensity hβ hν hT hmono hdense x).sub
      (tendsto_piecewiseMinorant_unnormLogDensity hβ hν hβ_bdd hT hmono hdense x)

/-- Identification `seqEnvelopeGapLimit φ β ν T hT x = 0` when `T` is monotone with dense union and
`β` is bounded above on compact sets. -/
theorem seqEnvelopeGapLimit_eq_zero {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    (hβ_bdd : ∀ K : Set ℝ, IsCompact K → BddAbove (β '' K))
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    (hdense : Dense (⋃ n : ℕ, (T n : Set ℝ))) (x : ℝ) :
    seqEnvelopeGapLimit φ β ν T hT x = 0 :=
  tendsto_nhds_unique (tendsto_envelopeGap_seqEnvelopeGapLimit hβ hν hT hmono x)
    (tendsto_envelopeGap_zero hβ hν hβ_bdd hT hmono hdense x)

/-- Uniform convergence on every compact set `K ⊆ ℝ` of `envelopeGap φ β ν (T n) (hT n)` to `0`,
via Dini's theorem (`Antitone.tendstoUniformlyOn_of_forall_tendsto`). -/
theorem tendstoUniformlyOn_envelopeGap_zero {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    (hβ_bdd : ∀ K : Set ℝ, IsCompact K → BddAbove (β '' K))
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    (hdense : Dense (⋃ n : ℕ, (T n : Set ℝ))) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x ↦ envelopeGap φ β ν (T n) (hT n) x) 0 atTop K :=
  Antitone.tendstoUniformlyOn_of_forall_tendsto hK
    (fun n ↦ (continuous_envelopeGap φ β ν (T n) (hT n)).continuousOn)
    (fun x _ _ _ hmn ↦ envelopeGap_anti φ β ν _ _ (hmono hmn) x)
    continuousOn_const
    (fun x _ ↦ tendsto_envelopeGap_zero hβ hν hβ_bdd hT hmono hdense x)

/-- Uniform convergence on every compact set `K ⊆ ℝ` of `piecewiseMinorant` to
`unnormLogDensity φ`. -/
theorem tendstoUniformlyOn_piecewiseMinorant_unnormLogDensity {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    (hβ_bdd : ∀ K : Set ℝ, IsCompact K → BddAbove (β '' K))
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    (hdense : Dense (⋃ n : ℕ, (T n : Set ℝ))) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x ↦ piecewiseMinorant φ β (T n) (hT n) x)
      (unnormLogDensity φ) atTop K :=
  Monotone.tendstoUniformlyOn_of_forall_tendsto hK
    (fun n ↦ (continuous_piecewiseMinorant φ β (T n) (hT n)).continuousOn)
    (fun x _ _ _ hmn ↦ piecewiseMinorant_mono φ β _ _ (hmono hmn) x)
    (by
      rw [unnormLogDensity_def]
      exact (Real.continuous_exp.comp hβ.1.continuous.neg).continuousOn)
    (fun x _ ↦ tendsto_piecewiseMinorant_unnormLogDensity hβ hν hβ_bdd hT hmono hdense x)

/-- Uniform convergence on every compact set `K ⊆ ℝ` of `piecewiseMajorant` to
`unnormLogDensity φ`. -/
theorem tendstoUniformlyOn_piecewiseMajorant_unnormLogDensity {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    (hdense : Dense (⋃ n : ℕ, (T n : Set ℝ))) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x ↦ piecewiseMajorant φ ν (T n) (hT n) x)
      (unnormLogDensity φ) atTop K :=
  Antitone.tendstoUniformlyOn_of_forall_tendsto hK
    (fun n ↦ (continuous_piecewiseMajorant φ ν (T n) (hT n)).continuousOn)
    (fun x _ _ _ hmn ↦ piecewiseMajorant_anti φ ν _ _ (hmono hmn) x)
    (by
      rw [unnormLogDensity_def]
      exact (Real.continuous_exp.comp hβ.1.continuous.neg).continuousOn)
    (fun x _ ↦ tendsto_piecewiseMajorant_unnormLogDensity hβ hν hT hmono hdense x)

/-- For any nonnegative function `w : ℝ → ℝ` continuous on a compact set `K ⊆ ℝ`, the product
`x ↦ w x * envelopeGap φ β ν (T n) (hT n) x` converges uniformly on `K` to `0`. -/
theorem tendstoUniformlyOn_mul_envelopeGap_zero {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    (hβ_bdd : ∀ K : Set ℝ, IsCompact K → BddAbove (β '' K))
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    (hdense : Dense (⋃ n : ℕ, (T n : Set ℝ))) {K : Set ℝ} (hK : IsCompact K)
    {w : ℝ → ℝ} (hw_cont : ContinuousOn w K) (hw_nn : ∀ x ∈ K, 0 ≤ w x) :
    TendstoUniformlyOn (fun n x ↦ w x * envelopeGap φ β ν (T n) (hT n) x) 0 atTop K :=
  Antitone.tendstoUniformlyOn_of_forall_tendsto hK
    (fun n ↦ hw_cont.mul (continuous_envelopeGap φ β ν (T n) (hT n)).continuousOn)
    (fun x hx _ _ hmn ↦ mul_le_mul_of_nonneg_left
      (envelopeGap_anti φ β ν _ _ (hmono hmn) x) (hw_nn x hx))
    continuousOn_const
    (fun x _ ↦ by
      simpa only [Pi.zero_apply, mul_zero] using
        (tendsto_envelopeGap_zero hβ hν hβ_bdd hT hmono hdense x).const_mul (w x))

/-- On any compact interval `Set.Icc a b`, the set integral of `w x * envelopeGap` converges to `0`
for any nonnegative continuous weight `w`. -/
theorem tendsto_setIntegral_Icc_mul_envelopeGap_zero {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    (hβ_bdd : ∀ K : Set ℝ, IsCompact K → BddAbove (β '' K))
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    (hdense : Dense (⋃ n : ℕ, (T n : Set ℝ))) (a b : ℝ)
    {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Set.Icc a b))
    (hw_nn : ∀ x ∈ Set.Icc a b, 0 ≤ w x) :
    Tendsto (fun n : ℕ ↦ ∫ x in Set.Icc a b, w x * envelopeGap φ β ν (T n) (hT n) x)
      atTop (𝓝 0) := by
  rcases lt_or_ge b a with hba | hab
  · simp [Set.Icc_eq_empty (not_le.mpr hba)]
  · have hunif := tendstoUniformlyOn_mul_envelopeGap_zero hβ hν hβ_bdd hT hmono hdense
      isCompact_Icc hw_cont hw_nn
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let η : ℝ := δ / (b - a + 1)
    have hη : 0 < η := div_pos hδ (by linarith)
    have hev := Metric.tendstoUniformlyOn_iff.mp hunif η hη
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun n hn ↦ ?_⟩
    have hpt : ∀ x ∈ Set.Icc a b,
        w x * envelopeGap φ β ν (T n) (hT n) x ≤ η := fun x hx ↦ by
      have h := hN n hn x hx
      rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg (mul_nonneg (hw_nn x hx) (envelopeGap_nonneg hβ hν _ _ x))] at h
      exact h.le
    have hint : IntegrableOn (fun x ↦ w x * envelopeGap φ β ν (T n) (hT n) x) (Set.Icc a b) :=
      (hw_cont.mul (continuous_envelopeGap φ β ν (T n) (hT n)).continuousOn).integrableOn_Icc
    have hnn : 0 ≤ ∫ x in Set.Icc a b, w x * envelopeGap φ β ν (T n) (hT n) x :=
      setIntegral_nonneg measurableSet_Icc fun x hx ↦
        mul_nonneg (hw_nn x hx) (envelopeGap_nonneg hβ hν _ _ x)
    have hle : ∫ x in Set.Icc a b, w x * envelopeGap φ β ν (T n) (hT n) x ≤ η * (b - a) := by
      calc ∫ x in Set.Icc a b, w x * envelopeGap φ β ν (T n) (hT n) x
          ≤ ∫ _x in Set.Icc a b, η :=
            setIntegral_mono_on hint (integrableOn_const (hs := measure_Icc_lt_top.ne))
              measurableSet_Icc hpt
        _ = η * (b - a) := by
            rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul, mul_comm]
    have hlt_δ : η * (b - a) < δ := by
      dsimp only [η]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact hle.trans_lt hlt_δ

end EnvelopeConvergence

/-! ### 2. Quantitative Monomial Gap Bounds and Convergence (Theorem 1) -/
section MonomialConvergence

private lemma mul_sigma_sqrt_two_scale_div_eq {ε σ C : ℝ}
    (hε : 0 < ε) (hσ : 0 ≤ σ) :
    ε * (σ * Real.sqrt (2 * C / ε)) = Real.sqrt ε * Real.sqrt (2 * σ ^ 2 * C) := by
  calc ε * (σ * Real.sqrt (2 * C / ε))
      = Real.sqrt (ε ^ 2) * (Real.sqrt (σ ^ 2) * Real.sqrt (2 * C / ε)) := by
          rw [Real.sqrt_sq hε.le, Real.sqrt_sq hσ]
    _ = Real.sqrt (ε ^ 2 * (σ ^ 2 * (2 * C / ε))) := by
          rw [← Real.sqrt_mul (sq_nonneg σ), ← Real.sqrt_mul (sq_nonneg ε)]
    _ = Real.sqrt (ε * (2 * σ ^ 2 * C)) := by
          congr 1; field_simp [hε.ne']
    _ = Real.sqrt ε * Real.sqrt (2 * σ ^ 2 * C) := Real.sqrt_mul hε.le _

/-- Quantitative eventual bound on `|compoundGap (monomialFun k) φ β ν (T n) (hT n)|` valid for
every monomial degree `k : ℕ`, every `s₀ > 0`, every `s₁ < 0`, and every `ε > 0` under dense
monotone tangency sets and compact-bounded `β`. -/
theorem eventually_compoundGap_monomialFun_le {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    (hβ_bdd : ∀ K : Set ℝ, IsCompact K → BddAbove (β '' K))
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    (hdense : Dense (⋃ n : ℕ, (T n : Set ℝ))) {t₁ : ℝ} (ht₁ : t₁ ∈ T 0)
    (k : ℕ) {s₀ s₁ ε : ℝ} (hs₀ : 0 < s₀) (hs₁ : s₁ < 0) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      |compoundGap (monomialFun k) φ β ν (T n) (hT n)| ≤
        ε * (1 + max 0 (posTailMean φ ν t₁ k s₀) + max 0 (-negTailMean φ ν t₁ k s₁)) +
          Real.sqrt ε *
            (Real.sqrt (2 * negTailSigma ν t₁ s₁ ^ 2 * negTailScale φ ν t₁ k s₁) +
              Real.sqrt (2 * posTailSigma ν t₁ s₀ ^ 2 * posTailScale φ ν t₁ k s₀)) := by
  set b_pos := posTailSigma ν t₁ s₀ * Real.sqrt (2 * posTailScale φ ν t₁ k s₀ / ε)
  set b_neg := negTailSigma ν t₁ s₁ * Real.sqrt (2 * negTailScale φ ν t₁ k s₁ / ε)
  set R_pos := max 0 (posTailMean φ ν t₁ k s₀ + b_pos)
  set L_neg := min 0 (negTailMean φ ν t₁ k s₁ - b_neg)
  set K := negTailCompact φ ν t₁ k ε s₁ ∪ posTailCompact φ ν t₁ k ε s₀
  have hK_eq : K = Set.Icc L_neg R_pos :=
    negTailCompact_union_posTailCompact_eq_Icc φ ν t₁ k ε s₀ s₁
  have hLR : L_neg ≤ R_pos := (min_le_left 0 _).trans (le_max_left 0 _)
  have hw_cont : Continuous (fun x ↦ |monomialFun k x|) := by
    simp_rw [monomialFun_apply]; exact continuous_abs.comp (continuous_pow k)
  have hunif := tendstoUniformlyOn_mul_envelopeGap_zero hβ hν hβ_bdd hT hmono hdense
    (hK_eq ▸ isCompact_Icc) hw_cont.continuousOn (fun x _ ↦ abs_nonneg _)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif ε hε] with n hn
  have hmk : AEStronglyMeasurable (monomialFun k) volume := by
    rw [monomialFun_def]; exact (continuous_pow k).aestronglyMeasurable
  have hg_nn : ∀ x : ℝ, 0 ≤ |monomialFun k x| * envelopeGap φ β ν (T n) (hT n) x := fun x ↦
    mul_nonneg (abs_nonneg _) (envelopeGap_nonneg hβ hν (T n) (hT n) x)
  have hg_int : Integrable (fun x ↦ |monomialFun k x| * envelopeGap φ β ν (T n) (hT n) x) :=
    integrable_abs_mul_envelopeGap hβ hν (hT n) hmk (abs_monomialFun_le k)
  rw [abs_of_nonneg (compoundGap_nonneg hβ hν (hT n) hmk (abs_monomialFun_le k)),
    compoundGap_eq_integral_abs_mul_envelopeGap hβ hν (hT n) hmk (abs_monomialFun_le k),
    ← integral_add_compl (hK_eq ▸ measurableSet_Icc) hg_int]
  have hpt : ∀ x ∈ K, |monomialFun k x| * envelopeGap φ β ν (T n) (hT n) x ≤ ε := fun x hx ↦ by
    have h := hn x hx
    rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hg_nn x)] at h
    exact h.le
  have hint_in : ∫ x in K, |monomialFun k x| * envelopeGap φ β ν (T n) (hT n) x ≤
      ε * (R_pos - L_neg) := by
    rw [hK_eq]
    calc ∫ x in Set.Icc L_neg R_pos, |monomialFun k x| * envelopeGap φ β ν (T n) (hT n) x
        ≤ ∫ _x in Set.Icc L_neg R_pos, ε :=
          setIntegral_mono_on hg_int.integrableOn
            (integrableOn_const (hs := measure_Icc_lt_top.ne))
            measurableSet_Icc (hK_eq ▸ hpt)
      _ = ε * (R_pos - L_neg) := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le hLR, smul_eq_mul, mul_comm]
  have hint_out : ∫ x in Kᶜ, |monomialFun k x| * envelopeGap φ β ν (T n) (hT n) x ≤ ε :=
    setIntegral_compl_union_tailCompacts_abs_le hβ hν hT hmono ht₁ k n hε hs₀ hs₁
  have hb_pos_nn : 0 ≤ b_pos := by
    dsimp only [b_pos]
    exact mul_nonneg (by rw [posTailSigma_apply]; exact (majorantSigma_pos (hν.2.1 t₁)).le)
      (Real.sqrt_nonneg _)
  have hb_neg_nn : 0 ≤ b_neg := by
    dsimp only [b_neg]
    exact mul_nonneg (by rw [negTailSigma_apply]; exact (majorantSigma_pos (hν.2.1 t₁)).le)
      (Real.sqrt_nonneg _)
  have hR_le : R_pos ≤ max 0 (posTailMean φ ν t₁ k s₀) + b_pos := by
    dsimp only [R_pos]
    exact max_le (add_nonneg (le_max_left 0 _) hb_pos_nn)
      (add_le_add_left (le_max_right 0 _) b_pos)
  have hL_ge : -(max 0 (-negTailMean φ ν t₁ k s₁) + b_neg) ≤ L_neg := by
    dsimp only [L_neg]
    refine le_min ?_ ?_
    · linarith [le_max_left 0 (-negTailMean φ ν t₁ k s₁)]
    · linarith [le_max_right 0 (-negTailMean φ ν t₁ k s₁)]
  have hrad_pos : ε * b_pos = Real.sqrt ε *
      Real.sqrt (2 * posTailSigma ν t₁ s₀ ^ 2 * posTailScale φ ν t₁ k s₀) :=
    mul_sigma_sqrt_two_scale_div_eq hε
      (by rw [posTailSigma_apply]; exact (majorantSigma_pos (hν.2.1 t₁)).le)
  have hrad_neg : ε * b_neg = Real.sqrt ε *
      Real.sqrt (2 * negTailSigma ν t₁ s₁ ^ 2 * negTailScale φ ν t₁ k s₁) :=
    mul_sigma_sqrt_two_scale_div_eq hε
      (by rw [negTailSigma_apply]; exact (majorantSigma_pos (hν.2.1 t₁)).le)
  have hwidth : ε * (R_pos - L_neg) ≤
      ε * (max 0 (posTailMean φ ν t₁ k s₀) + max 0 (-negTailMean φ ν t₁ k s₁)) +
        (ε * b_neg + ε * b_pos) := by
    nlinarith
  linarith

/-- For nonconstant monomials (`1 ≤ k`), there exist `s₀ > 0` (`0 < posTailMean φ ν t₁ k s₀`) and
`s₁ < 0` (`negTailMean φ ν t₁ k s₁ < 0`) independent of `ε` such that for every `ε > 0`,
`|compoundGap (monomialFun k) φ β ν (T n) (hT n)|` eventually satisfies the repaired quantitative
bound with `1 + posTailMean φ ν t₁ k s₀ - negTailMean φ ν t₁ k s₁`. -/
theorem exists_eventually_compoundGap_monomialFun_le_of_pos {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    (hβ_bdd : ∀ K : Set ℝ, IsCompact K → BddAbove (β '' K))
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    (hdense : Dense (⋃ n : ℕ, (T n : Set ℝ))) {t₁ : ℝ} (ht₁ : t₁ ∈ T 0)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ s₀ > 0, ∃ s₁ < 0,
      0 < posTailMean φ ν t₁ k s₀ ∧ negTailMean φ ν t₁ k s₁ < 0 ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        |compoundGap (monomialFun k) φ β ν (T n) (hT n)| ≤
          ε * (1 + posTailMean φ ν t₁ k s₀ - negTailMean φ ν t₁ k s₁) +
            Real.sqrt ε *
              (Real.sqrt (2 * negTailSigma ν t₁ s₁ ^ 2 * negTailScale φ ν t₁ k s₁) +
                Real.sqrt (2 * posTailSigma ν t₁ s₀ ^ 2 * posTailScale φ ν t₁ k s₀)) := by
  obtain ⟨s₀, hs₀, hμ₀⟩ := exists_pos_posTailMean φ (hν.2.1 t₁) hk
  obtain ⟨s₁, hs₁, hμ₁⟩ := exists_neg_negTailMean φ (hν.2.1 t₁) hk
  refine ⟨s₀, hs₀, s₁, hs₁, hμ₀, hμ₁, fun ε hε ↦ ?_⟩
  filter_upwards [eventually_compoundGap_monomialFun_le hβ hν hβ_bdd hT hmono hdense ht₁ k
    hs₀ hs₁ hε] with n hn
  rwa [max_eq_right hμ₀.le, max_eq_right (neg_pos.mpr hμ₁).le, ← sub_eq_add_neg] at hn

/-- Separate eventual global bounds on `∫ x, funPosPart (monomialFun k) x * envelopeGap` and
`∫ x, funNegPart (monomialFun k) x * envelopeGap` when `Odd k`. -/
theorem exists_eventually_funPosPart_funNegPart_integral_le_of_odd {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    (hβ_bdd : ∀ K : Set ℝ, IsCompact K → BddAbove (β '' K))
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    (hdense : Dense (⋃ n : ℕ, (T n : Set ℝ))) {t₁ : ℝ} (ht₁ : t₁ ∈ T 0)
    {k : ℕ} (hk : Odd k) :
    ∃ s₀ > 0, ∃ s₁ < 0,
      0 < posTailMean φ ν t₁ k s₀ ∧ negTailMean φ ν t₁ k s₁ < 0 ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        (∫ x : ℝ, funPosPart (monomialFun k) x * envelopeGap φ β ν (T n) (hT n) x) ≤
            ε / 2 + ε * (posTailMean φ ν t₁ k s₀ +
              Real.sqrt (2 * posTailSigma ν t₁ s₀ ^ 2 * posTailScale φ ν t₁ k s₀ / ε)) ∧
          (∫ x : ℝ, funNegPart (monomialFun k) x * envelopeGap φ β ν (T n) (hT n) x) ≤
            ε / 2 + ε * (-negTailMean φ ν t₁ k s₁ +
              Real.sqrt (2 * negTailSigma ν t₁ s₁ ^ 2 * negTailScale φ ν t₁ k s₁ / ε)) := by
  have hk_pos : 1 ≤ k := by obtain ⟨m, rfl⟩ := hk; omega
  obtain ⟨s₀, hs₀, hμ₀⟩ := exists_pos_posTailMean φ (hν.2.1 t₁) hk_pos
  obtain ⟨s₁, hs₁, hμ₁⟩ := exists_neg_negTailMean φ (hν.2.1 t₁) hk_pos
  refine ⟨s₀, hs₀, s₁, hs₁, hμ₀, hμ₁, fun ε hε ↦ ?_⟩
  set K_pos := posTailCompact φ ν t₁ k ε s₀
  set K_neg := negTailCompact φ ν t₁ k ε s₁
  have hmk_cont : Continuous (monomialFun k) := by rw [monomialFun_def]; exact continuous_pow k
  have hpos_cont : Continuous (funPosPart (monomialFun k)) := by
    rw [funPosPart_def]; exact (continuous_id.max continuous_const).comp hmk_cont
  have hneg_cont : Continuous (funNegPart (monomialFun k)) := by
    rw [funNegPart_def]; exact (continuous_neg.max continuous_const).comp hmk_cont
  have hunif_pos := tendstoUniformlyOn_mul_envelopeGap_zero hβ hν hβ_bdd hT hmono hdense
    (isCompact_posTailCompact φ ν t₁ k ε s₀) hpos_cont.continuousOn
    (fun x _ ↦ funPosPart_nonneg _ x)
  have hunif_neg := tendstoUniformlyOn_mul_envelopeGap_zero hβ hν hβ_bdd hT hmono hdense
    (isCompact_negTailCompact φ ν t₁ k ε s₁) hneg_cont.continuousOn
    (fun x _ ↦ funNegPart_nonneg _ x)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_pos ε hε,
    Metric.tendstoUniformlyOn_iff.mp hunif_neg ε hε] with n hn_pos hn_neg
  have hmk : AEStronglyMeasurable (monomialFun k) volume := hmk_cont.aestronglyMeasurable
  have hint_pos : Integrable
      (fun x ↦ funPosPart (monomialFun k) x * envelopeGap φ β ν (T n) (hT n) x) :=
    ((integrable_funPosPart_mul_piecewiseMajorant φ (hT n) (fun r _ ↦ hν.2.1 r)
      hmk (abs_monomialFun_le k)).sub
      (integrable_funPosPart_mul_piecewiseMinorant hβ hν (hT n)
        hmk (abs_monomialFun_le k))).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply, envelopeGap_apply, mul_sub])
  have hint_neg : Integrable
      (fun x ↦ funNegPart (monomialFun k) x * envelopeGap φ β ν (T n) (hT n) x) :=
    ((integrable_funNegPart_mul_piecewiseMajorant φ (hT n) (fun r _ ↦ hν.2.1 r)
      hmk (abs_monomialFun_le k)).sub
      (integrable_funNegPart_mul_piecewiseMinorant hβ hν (hT n)
        hmk (abs_monomialFun_le k))).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply, envelopeGap_apply, mul_sub])
  constructor
  · have hK_meas : MeasurableSet K_pos := by
      dsimp only [K_pos]; rw [posTailCompact_def]; exact measurableSet_Icc
    rw [← integral_add_compl hK_meas hint_pos]
    have hout : ∫ x in K_posᶜ,
        funPosPart (monomialFun k) x * envelopeGap φ β ν (T n) (hT n) x ≤ ε / 2 :=
      setIntegral_compl_posTailCompact_funPosPart_le_of_odd hβ hν hT hmono ht₁ hk n hε hs₀
    set b₀ := posTailSigma ν t₁ s₀ * Real.sqrt (2 * posTailScale φ ν t₁ k s₀ / ε)
    have hb₀_nn : 0 ≤ b₀ := mul_nonneg
      (by rw [posTailSigma_apply]; exact (majorantSigma_pos (hν.2.1 t₁)).le) (Real.sqrt_nonneg _)
    have hK_eq : K_pos = Set.Icc 0 (posTailMean φ ν t₁ k s₀ + b₀) := by
      dsimp only [K_pos]; rw [posTailCompact_def, max_eq_right (by linarith)]
    have hpt : ∀ x ∈ K_pos,
        funPosPart (monomialFun k) x * envelopeGap φ β ν (T n) (hT n) x ≤ ε := fun x hx ↦ by
      have h := hn_pos x hx
      rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg (mul_nonneg (funPosPart_nonneg _ x) (envelopeGap_nonneg hβ hν _ _ x))] at h
      exact h.le
    have hin : ∫ x in K_pos,
        funPosPart (monomialFun k) x * envelopeGap φ β ν (T n) (hT n) x ≤
        ε * (posTailMean φ ν t₁ k s₀ + b₀) := by
      rw [hK_eq]
      calc ∫ x in Set.Icc 0 (posTailMean φ ν t₁ k s₀ + b₀),
            funPosPart (monomialFun k) x * envelopeGap φ β ν (T n) (hT n) x
          ≤ ∫ _x in Set.Icc 0 (posTailMean φ ν t₁ k s₀ + b₀), ε :=
            setIntegral_mono_on hint_pos.integrableOn
              (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc (hK_eq ▸ hpt)
        _ = ε * (posTailMean φ ν t₁ k s₀ + b₀) := by
            rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
            ring
    have hb₀_eq : b₀ =
        Real.sqrt (2 * posTailSigma ν t₁ s₀ ^ 2 * posTailScale φ ν t₁ k s₀ / ε) := by
      dsimp only [b₀]
      have hσ_nn : 0 ≤ posTailSigma ν t₁ s₀ := by
        rw [posTailSigma_apply]; exact (majorantSigma_pos (hν.2.1 t₁)).le
      conv_lhs => rw [← Real.sqrt_sq hσ_nn]
      rw [← Real.sqrt_mul (sq_nonneg _)]
      congr 1; ring
    rw [← hb₀_eq]
    linarith
  · have hK_meas : MeasurableSet K_neg := by
      dsimp only [K_neg]; rw [negTailCompact_def]; exact measurableSet_Icc
    rw [← integral_add_compl hK_meas hint_neg]
    have hout : ∫ x in K_negᶜ,
        funNegPart (monomialFun k) x * envelopeGap φ β ν (T n) (hT n) x ≤ ε / 2 :=
      setIntegral_compl_negTailCompact_funNegPart_le hβ hν hT hmono ht₁ k n hε hs₁
    set b₁ := negTailSigma ν t₁ s₁ * Real.sqrt (2 * negTailScale φ ν t₁ k s₁ / ε)
    have hb₁_nn : 0 ≤ b₁ := mul_nonneg
      (by rw [negTailSigma_apply]; exact (majorantSigma_pos (hν.2.1 t₁)).le) (Real.sqrt_nonneg _)
    have hK_eq : K_neg = Set.Icc (negTailMean φ ν t₁ k s₁ - b₁) 0 := by
      dsimp only [K_neg]; rw [negTailCompact_def, min_eq_right (by linarith)]
    have hpt : ∀ x ∈ K_neg,
        funNegPart (monomialFun k) x * envelopeGap φ β ν (T n) (hT n) x ≤ ε := fun x hx ↦ by
      have h := hn_neg x hx
      rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg (mul_nonneg (funNegPart_nonneg _ x) (envelopeGap_nonneg hβ hν _ _ x))] at h
      exact h.le
    have hin : ∫ x in K_neg,
        funNegPart (monomialFun k) x * envelopeGap φ β ν (T n) (hT n) x ≤
        ε * (-negTailMean φ ν t₁ k s₁ + b₁) := by
      rw [hK_eq]
      calc ∫ x in Set.Icc (negTailMean φ ν t₁ k s₁ - b₁) 0,
            funNegPart (monomialFun k) x * envelopeGap φ β ν (T n) (hT n) x
          ≤ ∫ _x in Set.Icc (negTailMean φ ν t₁ k s₁ - b₁) 0, ε :=
            setIntegral_mono_on hint_neg.integrableOn
              (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc (hK_eq ▸ hpt)
        _ = ε * (-negTailMean φ ν t₁ k s₁ + b₁) := by
            rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
            ring
    have hb₁_eq : b₁ =
        Real.sqrt (2 * negTailSigma ν t₁ s₁ ^ 2 * negTailScale φ ν t₁ k s₁ / ε) := by
      dsimp only [b₁]
      have hσ_nn : 0 ≤ negTailSigma ν t₁ s₁ := by
        rw [negTailSigma_apply]; exact (majorantSigma_pos (hν.2.1 t₁)).le
      conv_lhs => rw [← Real.sqrt_sq hσ_nn]
      rw [← Real.sqrt_mul (sq_nonneg _)]
      congr 1; ring
    rw [← hb₁_eq]
    linarith

/-- Convergence `lim_{n → ∞} compoundGap (monomialFun k) φ β ν (T n) (hT n) = 0` for every monomial
degree `k : ℕ` (including `k = 0`) along any monotone sequence of nonempty finite tangency sets with
dense union in `ℝ`, when `β` is bounded above on compact sets. -/
theorem tendsto_compoundGap_monomialFun_zero {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    (hβ_bdd : ∀ K : Set ℝ, IsCompact K → BddAbove (β '' K))
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    (hdense : Dense (⋃ n : ℕ, (T n : Set ℝ))) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ compoundGap (monomialFun k) φ β ν (T n) (hT n)) atTop (𝓝 0) := by
  obtain ⟨t₁, ht₁⟩ := hT 0
  let A : ℝ := 1 + max 0 (posTailMean φ ν t₁ k 1) + max 0 (-negTailMean φ ν t₁ k (-1))
  let B : ℝ := Real.sqrt (2 * negTailSigma ν t₁ (-1) ^ 2 * negTailScale φ ν t₁ k (-1)) +
    Real.sqrt (2 * posTailSigma ν t₁ 1 ^ 2 * posTailScale φ ν t₁ k 1)
  have hA_pos : 0 < A := by
    dsimp only [A]
    linarith [le_max_left 0 (posTailMean φ ν t₁ k 1), le_max_left 0 (-negTailMean φ ν t₁ k (-1))]
  have hB_nn : 0 ≤ B := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε : ℝ := min (δ / (3 * A)) ((δ / (3 * (B + 1))) ^ 2)
  have hε_pos : 0 < ε :=
    lt_min (div_pos hδ (mul_pos (by norm_num) hA_pos))
      (sq_pos_of_pos (div_pos hδ (by positivity)))
  have hev := eventually_compoundGap_monomialFun_le hβ hν hβ_bdd hT hmono hdense ht₁ k
    one_pos (by norm_num : (-1 : ℝ) < 0) hε_pos
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn ↦ ?_⟩
  have hbd : |compoundGap (monomialFun k) φ β ν (T n) (hT n)| ≤ ε * A + Real.sqrt ε * B := hN n hn
  have h1 : ε * A ≤ δ / 3 := by
    have hle : ε ≤ δ / (3 * A) := min_le_left _ _
    calc ε * A ≤ δ / (3 * A) * A := mul_le_mul_of_nonneg_right hle hA_pos.le
      _ = δ / 3 := by field_simp [hA_pos.ne']
  have h2 : Real.sqrt ε * B ≤ δ / 3 := by
    have hle : ε ≤ (δ / (3 * (B + 1))) ^ 2 := min_le_right _ _
    have hrt : Real.sqrt ε ≤ δ / (3 * (B + 1)) :=
      (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (div_pos hδ (by positivity)).le)
    calc Real.sqrt ε * B ≤ δ / (3 * (B + 1)) * (B + 1) :=
          mul_le_mul hrt (by linarith) hB_nn (div_pos hδ (by positivity)).le
      _ = δ / 3 := by
          have hne : B + 1 ≠ 0 := by linarith
          field_simp [hne]
  rw [Real.dist_eq, sub_zero]
  linarith

/-- Specialization of `tendsto_compoundGap_monomialFun_zero` when `Continuous β`. -/
theorem tendsto_compoundGap_monomialFun_zero_of_continuous {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν) (hβ_cont : Continuous β)
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    (hdense : Dense (⋃ n : ℕ, (T n : Set ℝ))) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ compoundGap (monomialFun k) φ β ν (T n) (hT n)) atTop (𝓝 0) :=
  tendsto_compoundGap_monomialFun_zero hβ hν (fun _ hK ↦ hK.bddAbove_image hβ_cont.continuousOn)
    hT hmono hdense k

private lemma tendsto_lower_upper_of_gap_zero {L U : ℕ → ℝ} {I : ℝ}
    (hL : ∀ n : ℕ, L n ≤ I) (hU : ∀ n : ℕ, I ≤ U n)
    (hgap : Tendsto (fun n : ℕ ↦ U n - L n) atTop (𝓝 0)) :
    Tendsto L atTop (𝓝 I) ∧ Tendsto U atTop (𝓝 I) := by
  constructor
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by
        rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hL n))]
        linarith [hU n]) hgap
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hU n))]
        linarith [hL n]) hgap

/-- Both `compoundLowerBound (monomialFun k)` and `compoundUpperBound (monomialFun k)` converge to
`momentIntegral (monomialFun k) φ` along any monotone sequence of nonempty finite tangency sets with
dense union when `β` is bounded above on compact sets. -/
theorem tendsto_compoundBounds_monomialFun {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    (hβ_bdd : ∀ K : Set ℝ, IsCompact K → BddAbove (β '' K))
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    (hdense : Dense (⋃ n : ℕ, (T n : Set ℝ))) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ compoundLowerBound (monomialFun k) φ β ν (T n) (hT n))
        atTop (𝓝 (momentIntegral (monomialFun k) φ)) ∧
      Tendsto (fun n : ℕ ↦ compoundUpperBound (monomialFun k) φ β ν (T n) (hT n))
        atTop (𝓝 (momentIntegral (monomialFun k) φ)) :=
  tendsto_lower_upper_of_gap_zero
    (fun n ↦ (compoundLowerBound_monomialFun_le_momentIntegral hβ hν (hT n) k).1)
    (fun n ↦ (compoundLowerBound_monomialFun_le_momentIntegral hβ hν (hT n) k).2)
    (by simpa only [compoundGap_def] using
      tendsto_compoundGap_monomialFun_zero hβ hν hβ_bdd hT hmono hdense k)

/-- Convergence of `compoundLowerBound (fun _ ↦ 1)` and `compoundUpperBound (fun _ ↦ 1)` to the
normalization constant `normConst φ`. -/
theorem tendsto_compoundBounds_const_one {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    (hβ_bdd : ∀ K : Set ℝ, IsCompact K → BddAbove (β '' K))
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    (hdense : Dense (⋃ n : ℕ, (T n : Set ℝ))) :
    Tendsto (fun n : ℕ ↦ compoundLowerBound (fun _ ↦ 1) φ β ν (T n) (hT n))
        atTop (𝓝 (normConst φ)) ∧
      Tendsto (fun n : ℕ ↦ compoundUpperBound (fun _ ↦ 1) φ β ν (T n) (hT n))
        atTop (𝓝 (normConst φ)) := by
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) = monomialFun 0 := by ext x; simp [monomialFun_apply]
  simpa only [h1, momentIntegral_monomialFun_zero] using
    tendsto_compoundBounds_monomialFun hβ hν hβ_bdd hT hmono hdense 0

end MonomialConvergence

/-! ### 3. Polynomial & Polynomially Bounded Extensions and Truncated-Gaussian Decomposition -/
section PolynomialExtension

private lemma integrable_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {μ : Measure ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {μ : Measure ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Term-by-term polynomial gap bound: for every `P : ℝ[X]` and nonempty finite tangency set `T`,
`compoundGap (fun x ↦ P.eval x) φ β ν T hT ≤ ∑ i ∈ Finset.range (P.natDegree + 1),
|P.coeff i| * compoundGap (monomialFun i) φ β ν T hT`. -/
theorem compoundGap_polynomial_le_sum_monomialFun {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    {T : Finset ℝ} (hT : T.Nonempty) (P : ℝ[X]) :
    compoundGap (fun x ↦ P.eval x) φ β ν T hT ≤
      ∑ i ∈ Finset.range (P.natDegree + 1),
        |P.coeff i| * compoundGap (monomialFun i) φ β ν T hT := by
  obtain ⟨C, hC⟩ := exists_abs_polynomial_eval_le P
  rw [compoundGap_eq_integral_abs_mul_envelopeGap hβ hν hT P.continuous.aestronglyMeasurable hC]
  have hint_i : ∀ i : ℕ, Integrable (fun x : ℝ ↦
      |P.coeff i| * (|monomialFun i x| * envelopeGap φ β ν T hT x)) := fun i ↦
    (integrable_abs_mul_envelopeGap hβ hν hT
      (by rw [monomialFun_def]; exact (continuous_pow i).aestronglyMeasurable)
      (abs_monomialFun_le i)).const_mul |P.coeff i|
  calc ∫ x : ℝ, |P.eval x| * envelopeGap φ β ν T hT x
      ≤ ∫ x : ℝ, ∑ i ∈ Finset.range (P.natDegree + 1),
          |P.coeff i| * (|monomialFun i x| * envelopeGap φ β ν T hT x) := by
        refine integral_mono (integrable_abs_mul_envelopeGap hβ hν hT
          P.continuous.aestronglyMeasurable hC)
          (integrable_finsetSum _ fun i _ ↦ hint_i i) fun x ↦ ?_
        have hsum : |P.eval x| ≤
            ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * |monomialFun i x| := by
          rw [Polynomial.eval_eq_sum_range]
          exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, monomialFun_apply])
        calc |P.eval x| * envelopeGap φ β ν T hT x
            ≤ (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * |monomialFun i x|) *
                envelopeGap φ β ν T hT x :=
              mul_le_mul_of_nonneg_right hsum (envelopeGap_nonneg hβ hν T hT x)
          _ = ∑ i ∈ Finset.range (P.natDegree + 1),
                |P.coeff i| * (|monomialFun i x| * envelopeGap φ β ν T hT x) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    _ = ∑ i ∈ Finset.range (P.natDegree + 1),
          |P.coeff i| * compoundGap (monomialFun i) φ β ν T hT := by
        rw [integral_finsetSum _ fun i _ ↦ hint_i i]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_const_mul, compoundGap_eq_integral_abs_mul_envelopeGap hβ hν hT
          (by rw [monomialFun_def]; exact (continuous_pow i).aestronglyMeasurable)
          (abs_monomialFun_le i)]

/-- For any polynomially bounded `AEStronglyMeasurable` integrand `f`, `compoundGap f` converges to
`0` along any monotone sequence of nonempty finite tangency sets with dense union when `β` is
bounded above on compact sets. -/
theorem tendsto_compoundGap_zero_of_abs_le {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    (hβ_bdd : ∀ K : Set ℝ, IsCompact K → BddAbove (β '' K))
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    (hdense : Dense (⋃ n : ℕ, (T n : Set ℝ)))
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    Tendsto (fun n : ℕ ↦ compoundGap f φ β ν (T n) (hT n)) atTop (𝓝 0) := by
  let M : ℝ := max C 0
  have hdom : ∀ n : ℕ, compoundGap f φ β ν (T n) (hT n) ≤
      M * (compoundGap (monomialFun 0) φ β ν (T n) (hT n) +
        compoundGap (monomialFun k) φ β ν (T n) (hT n)) := fun n ↦ by
    have hm0 : AEStronglyMeasurable (monomialFun 0) volume :=
      (by rw [monomialFun_def]; exact (continuous_pow 0).aestronglyMeasurable)
    have hmk : AEStronglyMeasurable (monomialFun k) volume :=
      (by rw [monomialFun_def]; exact (continuous_pow k).aestronglyMeasurable)
    rw [compoundGap_eq_integral_abs_mul_envelopeGap hβ hν (hT n) hf hbound,
      compoundGap_eq_integral_abs_mul_envelopeGap hβ hν (hT n) hm0 (abs_monomialFun_le 0),
      compoundGap_eq_integral_abs_mul_envelopeGap hβ hν (hT n) hmk (abs_monomialFun_le k),
      ← integral_add (integrable_abs_mul_envelopeGap hβ hν (hT n) hm0 (abs_monomialFun_le 0))
        (integrable_abs_mul_envelopeGap hβ hν (hT n) hmk (abs_monomialFun_le k)),
      ← integral_const_mul]
    refine integral_mono (integrable_abs_mul_envelopeGap hβ hν (hT n) hf hbound)
      (((integrable_abs_mul_envelopeGap hβ hν (hT n) hm0 (abs_monomialFun_le 0)).add
        (integrable_abs_mul_envelopeGap hβ hν (hT n) hmk (abs_monomialFun_le k))).const_mul M)
      fun x ↦ ?_
    have hfx : |f x| ≤ M * (|monomialFun 0 x| + |monomialFun k x|) := by
      have h1 : 0 ≤ 1 + |x| ^ k := by positivity
      calc |f x| ≤ C * (1 + |x| ^ k) := hbound x
        _ ≤ M * (1 + |x| ^ k) := mul_le_mul_of_nonneg_right (le_max_left C 0) h1
        _ = M * (|monomialFun 0 x| + |monomialFun k x|) := by
            simp [monomialFun_apply, abs_pow]
    calc |f x| * envelopeGap φ β ν (T n) (hT n) x
        ≤ M * (|monomialFun 0 x| + |monomialFun k x|) * envelopeGap φ β ν (T n) (hT n) x :=
          mul_le_mul_of_nonneg_right hfx (envelopeGap_nonneg hβ hν _ _ x)
      _ = M * (|monomialFun 0 x| * envelopeGap φ β ν (T n) (hT n) x +
            |monomialFun k x| * envelopeGap φ β ν (T n) (hT n) x) := by ring
  have hrhs : Tendsto (fun n : ℕ ↦ M * (compoundGap (monomialFun 0) φ β ν (T n) (hT n) +
      compoundGap (monomialFun k) φ β ν (T n) (hT n))) atTop (𝓝 0) := by
    simpa using ((tendsto_compoundGap_monomialFun_zero hβ hν hβ_bdd hT hmono hdense 0).add
      (tendsto_compoundGap_monomialFun_zero hβ hν hβ_bdd hT hmono hdense k)).const_mul M
  exact squeeze_zero (fun n ↦ compoundGap_nonneg hβ hν (hT n) hf hbound) hdom hrhs

/-- Both `compoundLowerBound f` and `compoundUpperBound f` converge to `momentIntegral f φ` for any
polynomially bounded `AEStronglyMeasurable` integrand `f`. -/
theorem tendsto_compoundBounds_of_abs_le {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    (hβ_bdd : ∀ K : Set ℝ, IsCompact K → BddAbove (β '' K))
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    (hdense : Dense (⋃ n : ℕ, (T n : Set ℝ)))
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} {k : ℕ} (hbound : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ k)) :
    Tendsto (fun n : ℕ ↦ compoundLowerBound f φ β ν (T n) (hT n))
        atTop (𝓝 (momentIntegral f φ)) ∧
      Tendsto (fun n : ℕ ↦ compoundUpperBound f φ β ν (T n) (hT n))
        atTop (𝓝 (momentIntegral f φ)) :=
  tendsto_lower_upper_of_gap_zero
    (fun n ↦ (compoundLowerBound_le_momentIntegral_le_compoundUpperBound hβ hν (hT n) hf hbound).1)
    (fun n ↦ (compoundLowerBound_le_momentIntegral_le_compoundUpperBound hβ hν (hT n) hf hbound).2)
    (by simpa only [compoundGap_def] using
      tendsto_compoundGap_zero_of_abs_le hβ hν hβ_bdd hT hmono hdense hf hbound)

/-- Convergence `lim_{n → ∞} compoundGap (fun x ↦ P.eval x) = 0` for any polynomial `P : ℝ[X]`. -/
theorem tendsto_compoundGap_polynomial_zero {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    (hβ_bdd : ∀ K : Set ℝ, IsCompact K → BddAbove (β '' K))
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    (hdense : Dense (⋃ n : ℕ, (T n : Set ℝ))) (P : ℝ[X]) :
    Tendsto (fun n : ℕ ↦ compoundGap (fun x ↦ P.eval x) φ β ν (T n) (hT n)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_abs_polynomial_eval_le P
  exact tendsto_compoundGap_zero_of_abs_le hβ hν hβ_bdd hT hmono hdense
    P.continuous.aestronglyMeasurable hC

/-- Convergence of `compoundLowerBound` and `compoundUpperBound` to
`momentIntegral (fun x ↦ P.eval x) φ` for any polynomial `P : ℝ[X]`. -/
theorem tendsto_compoundBounds_polynomial {φ β ν : ℝ → ℝ}
    (hβ : HasMajorantCurvature φ β) (hν : HasMinorantCurvature φ ν)
    (hβ_bdd : ∀ K : Set ℝ, IsCompact K → BddAbove (β '' K))
    {T : ℕ → Finset ℝ} (hT : ∀ n : ℕ, (T n).Nonempty) (hmono : Monotone T)
    (hdense : Dense (⋃ n : ℕ, (T n : Set ℝ))) (P : ℝ[X]) :
    Tendsto (fun n : ℕ ↦ compoundLowerBound (fun x ↦ P.eval x) φ β ν (T n) (hT n))
        atTop (𝓝 (momentIntegral (fun x ↦ P.eval x) φ)) ∧
      Tendsto (fun n : ℕ ↦ compoundUpperBound (fun x ↦ P.eval x) φ β ν (T n) (hT n))
        atTop (𝓝 (momentIntegral (fun x ↦ P.eval x) φ)) := by
  obtain ⟨C, hC⟩ := exists_abs_polynomial_eval_le P
  exact tendsto_compoundBounds_of_abs_le hβ hν hβ_bdd hT hmono hdense
    P.continuous.aestronglyMeasurable hC

/-- Closed-form polynomial decomposition on each truncated-Gaussian piece `[a, b]` (`a < b`,
`0 < σ`): the set integral of `P.eval x * (C * gaussDensity μ σ x)` over `Set.Icc a b` equals
`C * (stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ))` times the finite linear combination
`∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * truncGaussMoment μ σ a b i`. -/
theorem setIntegral_Icc_polynomial_mul_gaussDensity_eq_sum_truncGaussMoment
    (P : ℝ[X]) (C : ℝ) {μ σ a b : ℝ} (hσ : 0 < σ) (hab : a < b) :
    ∫ x in Set.Icc a b, P.eval x * (C * gaussDensity μ σ x) =
      C * (stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ)) *
        ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * truncGaussMoment μ σ a b i := by
  set Z := stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ)
  have hZ : Z ≠ 0 :=
    (stdNormalCDF_sub_pos (div_lt_div_of_pos_right (sub_lt_sub_right hab μ) hσ)).ne'
  have hint_i : ∀ i : ℕ,
      IntegrableOn (fun x : ℝ ↦ C * P.coeff i * (x ^ i * gaussDensity μ σ x)) (Set.Icc a b) :=
    fun i ↦ (continuous_const.mul
      ((continuous_pow i).mul (continuous_gaussDensity μ σ))).continuousOn.integrableOn_Icc
  have hcongr : (∫ x in Set.Icc a b, P.eval x * (C * gaussDensity μ σ x)) =
      ∫ x in Set.Icc a b,
        ∑ i ∈ Finset.range (P.natDegree + 1), C * P.coeff i * (x ^ i * gaussDensity μ σ x) := by
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcongr, integral_finsetSum _ fun i _ ↦ hint_i i]
  have hterm : ∀ i : ℕ,
      (∫ x in Set.Icc a b, C * P.coeff i * (x ^ i * gaussDensity μ σ x)) =
        C * Z * (P.coeff i * truncGaussMoment μ σ a b i) := fun i ↦ by
    rw [integral_const_mul, truncGaussMoment_eq_setIntegral_div hσ hab i]
    dsimp only [Z] at hZ ⊢
    field_simp [hZ]
  calc ∑ i ∈ Finset.range (P.natDegree + 1),
        ∫ x in Set.Icc a b, C * P.coeff i * (x ^ i * gaussDensity μ σ x)
      = ∑ i ∈ Finset.range (P.natDegree + 1),
          C * Z * (P.coeff i * truncGaussMoment μ σ a b i) :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = C * Z * ∑ i ∈ Finset.range (P.natDegree + 1),
          P.coeff i * truncGaussMoment μ σ a b i := (Finset.mul_sum _ _ _).symm

/-- Closed-form monomial evaluation on each truncated-Gaussian piece `[a, b]` (`a < b`,
`0 < σ`): the set integral of `monomialFun k x * (C * gaussDensity μ σ x)` over `Set.Icc a b`
equals `C * (stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ)) *
truncGaussMoment μ σ a b k`. -/
theorem setIntegral_Icc_monomialFun_mul_gaussDensity_eq_truncGaussMoment
    (k : ℕ) (C : ℝ) {μ σ a b : ℝ} (hσ : 0 < σ) (hab : a < b) :
    ∫ x in Set.Icc a b, monomialFun k x * (C * gaussDensity μ σ x) =
      C * (stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ)) *
        truncGaussMoment μ σ a b k := by
  have hZ : stdNormalCDF ((b - μ) / σ) - stdNormalCDF ((a - μ) / σ) ≠ 0 :=
    (stdNormalCDF_sub_pos (div_lt_div_of_pos_right (sub_lt_sub_right hab μ) hσ)).ne'
  have hcongr : (∫ x in Set.Icc a b, monomialFun k x * (C * gaussDensity μ σ x)) =
      C * ∫ x in Set.Icc a b, x ^ k * gaussDensity μ σ x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    rw [monomialFun_apply]
    ring
  rw [hcongr, truncGaussMoment_eq_setIntegral_div hσ hab k]
  field_simp [hZ]

/-- Closed-form global Gaussian polynomial moment evaluation (`0 < σ`): the Lebesgue integral
`∫ x : ℝ, P.eval x * (C * gaussDensity μ σ x)` equals `C` times the finite
binomial–double-factorial expansion `∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i *
∑ j ∈ Finset.range (i / 2 + 1), (i.choose (2 * j) : ℝ) * μ ^ (i - 2 * j) * σ ^ (2 * j) *
((2 * j - 1)‼ : ℝ)`. -/
theorem integral_polynomial_mul_gaussDensity_eq_sum
    (P : ℝ[X]) (C : ℝ) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, P.eval x * (C * gaussDensity μ σ x) =
      C * ∑ i ∈ Finset.range (P.natDegree + 1),
        P.coeff i *
          ∑ j ∈ Finset.range (i / 2 + 1),
            (i.choose (2 * j) : ℝ) * μ ^ (i - 2 * j) * σ ^ (2 * j) *
              ((2 * j - 1).doubleFactorial : ℝ) := by
  have hint_pow : ∀ i : ℕ, Integrable (fun x : ℝ ↦ x ^ i * gaussDensity μ σ x) := fun i ↦ by
    refine (integrable_abs_pow_mul_gaussDensity hσ μ i).mono'
      ((continuous_pow i).mul (continuous_gaussDensity μ σ)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (gaussDensity_nonneg μ σ x)]
  have hint_i : ∀ i : ℕ,
      Integrable (fun x : ℝ ↦ C * P.coeff i * (x ^ i * gaussDensity μ σ x)) :=
    fun i ↦ (hint_pow i).const_mul (C * P.coeff i)
  have hcongr : (∫ x : ℝ, P.eval x * (C * gaussDensity μ σ x)) =
      ∫ x : ℝ,
        ∑ i ∈ Finset.range (P.natDegree + 1), C * P.coeff i * (x ^ i * gaussDensity μ σ x) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcongr, integral_finsetSum _ fun i _ ↦ hint_i i]
  calc ∑ i ∈ Finset.range (P.natDegree + 1),
        ∫ x : ℝ, C * P.coeff i * (x ^ i * gaussDensity μ σ x)
      = ∑ i ∈ Finset.range (P.natDegree + 1),
          C * (P.coeff i *
            ∑ j ∈ Finset.range (i / 2 + 1),
              (i.choose (2 * j) : ℝ) * μ ^ (i - 2 * j) * σ ^ (2 * j) *
                ((2 * j - 1).doubleFactorial : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_const_mul, integral_pow_mul_gaussianPDFReal_eq_sum μ hσ i]
        ring
    _ = C * ∑ i ∈ Finset.range (P.natDegree + 1),
          P.coeff i *
            ∑ j ∈ Finset.range (i / 2 + 1),
              (i.choose (2 * j) : ℝ) * μ ^ (i - 2 * j) * σ ^ (2 * j) *
                ((2 * j - 1).doubleFactorial : ℝ) := (Finset.mul_sum _ _ _).symm

end PolynomialExtension

end Papers.arxiv_2512_01761
