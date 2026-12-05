module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Wang, Gennady Samorodnitsky,
   "Clustering of large deviations events in heavy-tailed moving average processes: The
   catastrophe principle in the short-memory case", arXiv:2506.10256,
   https://arxiv.org/abs/2506.10256, DOI: https://doi.org/10.1016/j.spa.2025.104850. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2506_10256.Defs
import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Probability.ConditionalProbability

/-!
# Distributional and Functional-Limit Criteria for Heavy-Tailed Catastrophe Processes

This module develops the measurability, compact-support Laplace-functional calculus, conditional
exponential-averaging limit, and two-dimensional quadrant survival convergence criterion used to
establish point-process vague convergence and cluster-size weak convergence for heavy-tailed
short-memory moving average processes (`arXiv:2506.10256v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.10256».measurable_rescaledPointProcess`,
  `Papers.«arxiv-2506.10256».aemeasurable_rescaledPointProcess`: Borel measurability and
  almost-everywhere measurability of the empirical rescaled Radon point process $N_n$.
* `Papers.«arxiv-2506.10256».euclideanTestLift`,
  `Papers.«arxiv-2506.10256».exists_support_bounds_euclideanTestLift`,
  `Papers.«arxiv-2506.10256».integral_singlePointMeasure_eq_euclideanTestLift`,
  `Papers.«arxiv-2506.10256».integral_rescaledPointProcess_eq_tsum`,
  `Papers.«arxiv-2506.10256».integral_rescaledPointProcess_eq_sum`,
  `Papers.«arxiv-2506.10256».tendsto_singleJumpPointProcessLaw_of_laplace`: Euclidean pullback of
  compactly supported test functions on $\mathbb{R} \times ([-\infty, \infty]^d \setminus \{0\})$,
  support bounds away from zero and infinity, finite-sum evaluation of $\int f \, dN_n$, and
  Laplace-functional convergence criterion to `singleJumpPointProcessLaw`.
* `Papers.«arxiv-2506.10256».tendsto_avg_cond_exp_neg`,
  `Papers.«arxiv-2506.10256».tendsto_uncond_ratio_exp_neg`: conditional average convergence
  $\frac{1}{n} \sum_{i=0}^{n-1} E[\exp(-f(i/n, \mathcal{A} Z_i / n)) \mid \mathcal{A} Z_i \in
  n\Gamma] \to E[\exp(-f(U, X))]$ and its unconditioned ratio form.
* `Papers.«arxiv-2506.10256».condTailMeasure_real_apply`,
  `Papers.«arxiv-2506.10256».clusterSizeLimitMeasure_real_Ici_prod`,
  `Papers.«arxiv-2506.10256».clusterSizeLimitMeasure_real_Ici_prod_of_ne_zero`,
  `Papers.«arxiv-2506.10256».tendsto_clusterSizeLimitLaw_of_quadrant_and_marginal_limsup`,
  `Papers.«arxiv-2506.10256».tendsto_clusterSizeLimitLaw_of_quadrant_survival`: explicit quadrant
  survival probabilities of `clusterSizeLimitMeasure` and weak convergence criterion to
  `clusterSizeLimitLaw` on $\mathbb{R}^2$.

## Source correspondence

Corresponds to `ClusteringLDPheavy0609.tex` (`arXiv:2506.10256v1`):
* `\label{lemma:equiExp2}`, `\label{e:ave.cond}`: `tendsto_avg_cond_exp_neg`,
  `tendsto_uncond_ratio_exp_neg`.
* `\label{sec:proof_thm1}`, `\label{e:Laplace.conv}`: `measurable_rescaledPointProcess`,
  `aemeasurable_rescaledPointProcess`, `euclideanTestLift`,
  `exists_support_bounds_euclideanTestLift`, `integral_singlePointMeasure_eq_euclideanTestLift`,
  `integral_rescaledPointProcess_eq_tsum`, `integral_rescaledPointProcess_eq_sum`,
  `tendsto_singleJumpPointProcessLaw_of_laplace`.
* `\label{sec:proof_thm2}`, `\label{e:upper.quad}`, `\label{thm:cluster_size}`:
  `condTailMeasure_real_apply`, `clusterSizeLimitMeasure_real_Ici_prod`,
  `clusterSizeLimitMeasure_real_Ici_prod_of_ne_zero`,
  `tendsto_clusterSizeLimitLaw_of_quadrant_and_marginal_limsup`,
  `tendsto_clusterSizeLimitLaw_of_quadrant_survival`.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal Pointwise ProbabilityTheory
  Topology

namespace Papers.arxiv_2506_10256

/-! ### 1. Point-Process Measurability and Compact-Support Integral Calculus -/

/-- Borel measurability of the empirical rescaled Radon point process $N_n$ when every innovation
vector $Z_i$ is measurable. -/
theorem measurable_rescaledPointProcess {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)} (hZ : ∀ i : ℤ, Measurable (Z i)) (n : ℕ) :
    Measurable (rescaledPointProcess 𝒜 Z n) := by
  rw [LocallyFiniteMeasure.measurable_iff_toMeasure]
  have hfun : (fun ω ↦ (rescaledPointProcess 𝒜 Z n ω : Measure (ℝ × PuncturedERealSpace d))) =
      fun ω ↦ if 1 ≤ n then
        Measure.sum fun i : ℤ ↦
          (singlePointMeasure ((i : ℝ) / (n : ℝ), (n : ℝ)⁻¹ • 𝒜 (Z i ω)) :
            Measure (ℝ × PuncturedERealSpace d))
      else 0 := funext (rescaledPointProcess_def 𝒜 Z n)
  rw [hfun]
  by_cases hn : 1 ≤ n
  · simp only [hn, ↓reduceIte]
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have h_atom (i : ℤ) : Measurable fun ω ↦
        (singlePointMeasure ((i : ℝ) / (n : ℝ), (n : ℝ)⁻¹ • 𝒜 (Z i ω)) :
          Measure (ℝ × PuncturedERealSpace d)) := by
      refine LocallyFiniteMeasure.measurable_toMeasure.comp ?_
      refine (measurable_singlePointMeasure d).comp ?_
      exact measurable_const.prodMk
        (((continuous_const_smul (n : ℝ)⁻¹).measurable.comp 𝒜.continuous.measurable).comp (hZ i))
    have hsum_apply : (fun ω ↦ (Measure.sum fun i : ℤ ↦
        (singlePointMeasure ((i : ℝ) / (n : ℝ), (n : ℝ)⁻¹ • 𝒜 (Z i ω)) :
          Measure (ℝ × PuncturedERealSpace d))) s) =
        fun ω ↦ ∑' i : ℤ,
          (singlePointMeasure ((i : ℝ) / (n : ℝ), (n : ℝ)⁻¹ • 𝒜 (Z i ω)) :
            Measure (ℝ × PuncturedERealSpace d)) s :=
      funext fun _ ↦ Measure.sum_apply _ hs
    rw [hsum_apply]
    exact Measurable.tsum fun i ↦ (Measure.measurable_coe hs).comp (h_atom i)
  · simp [hn, measurable_const]

/-- Almost-everywhere measurability of the empirical rescaled Radon point process $N_n$ when every
innovation vector $Z_i$ is almost-everywhere measurable. -/
theorem aemeasurable_rescaledPointProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)} (hZ : ∀ i : ℤ, AEMeasurable (Z i) P) (n : ℕ) :
    AEMeasurable (rescaledPointProcess 𝒜 Z n) P := by
  let Z_mk : ℤ → Ω → EuclideanSpace ℝ (Fin d) := fun i ↦ (hZ i).mk (Z i)
  have hmeas : Measurable (rescaledPointProcess 𝒜 Z_mk n) :=
    measurable_rescaledPointProcess 𝒜 (fun i ↦ (hZ i).measurable_mk) n
  refine ⟨rescaledPointProcess 𝒜 Z_mk n, hmeas, ?_⟩
  have hae : ∀ᵐ ω ∂P, ∀ i : ℤ, Z i ω = Z_mk i ω := ae_all_iff.mpr fun i ↦ (hZ i).ae_eq_mk
  filter_upwards [hae] with ω hω
  ext s hs
  rw [rescaledPointProcess_def, rescaledPointProcess_def]
  by_cases hn : 1 ≤ n
  · simp only [hn, ↓reduceIte, Measure.sum_apply _ hs]
    exact tsum_congr fun i ↦ by rw [hω i]
  · simp [hn]

/-- Pullback of a compactly supported continuous function on
$\mathbb{R} \times ([-\infty, \infty]^d \setminus \{0\})$ to $\mathbb{R} \times \mathbb{R}^d$,
extended by $0$ along $\mathbb{R} \times \{0\}$. -/
def euclideanTestLift {d : ℕ} (f : C_c(ℝ × PuncturedERealSpace d, ℝ))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  if hx : p.2 ≠ 0 then f (p.1, ofEuclideanNE ⟨p.2, hx⟩) else 0

/-- Unapplied definitional unfolding of `euclideanTestLift`. -/
theorem euclideanTestLift_def {d : ℕ} (f : C_c(ℝ × PuncturedERealSpace d, ℝ)) :
    euclideanTestLift f =
      fun p ↦ if hx : p.2 ≠ 0 then f (p.1, ofEuclideanNE ⟨p.2, hx⟩) else 0 := by
  rfl

/-- Pointwise definitional unfolding of `euclideanTestLift`. -/
theorem euclideanTestLift_apply {d : ℕ} (f : C_c(ℝ × PuncturedERealSpace d, ℝ))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    euclideanTestLift f p = if hx : p.2 ≠ 0 then f (p.1, ofEuclideanNE ⟨p.2, hx⟩) else 0 := by
  rfl

/-- Evaluation of `euclideanTestLift` at a pair $(t, x)$ with $x \ne 0$. -/
@[simp, grind =]
theorem euclideanTestLift_of_ne_zero {d : ℕ} (f : C_c(ℝ × PuncturedERealSpace d, ℝ)) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    euclideanTestLift f (t, x) = f (t, ofEuclideanNE ⟨x, hx⟩) := by
  simp [euclideanTestLift, hx]

/-- Evaluation of `euclideanTestLift` along $\mathbb{R} \times \{0\}$. -/
@[simp, grind =]
theorem euclideanTestLift_zero {d : ℕ} (f : C_c(ℝ × PuncturedERealSpace d, ℝ)) (t : ℝ) :
    euclideanTestLift f (t, (0 : EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [euclideanTestLift]

/-- Nonnegativity preservation under `euclideanTestLift`. -/
theorem euclideanTestLift_nonneg {d : ℕ} {f : C_c(ℝ × PuncturedERealSpace d, ℝ)}
    (hf : ∀ z, 0 ≤ f z) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    0 ≤ euclideanTestLift f p := by
  rcases p with ⟨t, x⟩
  by_cases hx : x = 0
  · simp [hx]
  · simp [hx, hf]

/-- Every compactly supported test function on $\mathbb{R} \times ([-\infty, \infty]^d \setminus
\{0\})$ lifts to a continuous function on $\mathbb{R} \times \mathbb{R}^d$ supported in
$[-M, M] \times B_0(\theta)^c$ for some $M > 0$ and $\theta > 0$. -/
theorem exists_support_bounds_euclideanTestLift {d : ℕ}
    (f : C_c(ℝ × PuncturedERealSpace d, ℝ)) :
    ∃ M > 0, ∃ θ > 0,
      Continuous (euclideanTestLift f) ∧
      (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
        (|t| > M ∨ ‖x‖ ≤ θ) → euclideanTestLift f (t, x) = 0) ∧
      ((∀ z, 0 ≤ f z) → ∀ p, 0 ≤ euclideanTestLift f p) := by
  have hK : IsCompact (tsupport f) := f.hasCompactSupport
  have hK₁ : IsCompact (Prod.fst '' tsupport f) := hK.image continuous_fst
  obtain ⟨M₀, hM₀_sub⟩ := hK₁.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_max_of_lt_right zero_lt_one
  have hK₂ : IsCompact (Prod.snd '' tsupport f) := hK.image continuous_snd
  obtain ⟨-, θ, hθ_pos, hθ_sub⟩ :=
    exists_pos_preimageEuclidean_subset_compl_closedBall hK₂
  have hvanish : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      (|t| > M ∨ ‖x‖ ≤ θ) → euclideanTestLift f (t, x) = 0 := by
    intro t x hor
    by_cases hx : x = 0
    · simp [hx]
    · rw [euclideanTestLift_of_ne_zero f t hx]
      by_contra hne
      have hmem_tsupp : (t, ofEuclideanNE ⟨x, hx⟩) ∈ tsupport f :=
        subset_tsupport f (Function.mem_support.mpr hne)
      rcases hor with ht | hxθ
      · have ht_mem : t ∈ Metric.closedBall (0 : ℝ) M₀ :=
          hM₀_sub ⟨(t, ofEuclideanNE ⟨x, hx⟩), hmem_tsupp, rfl⟩
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ht_mem
        have : |t| ≤ M := ht_mem.trans (le_max_left M₀ 1)
        linarith
      · have hx_pre : x ∈ preimageEuclidean (Prod.snd '' tsupport f) :=
          mem_preimageEuclidean.mpr ⟨hx, ⟨(t, ofEuclideanNE ⟨x, hx⟩), hmem_tsupp, rfl⟩⟩
        have hx_out : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) θ := hθ_sub hx_pre
        apply hx_out
        simpa [Metric.mem_closedBall, dist_zero_right] using hxθ
  have hcont : Continuous (euclideanTestLift f) := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p.2 = 0
    · have hU : {q : ℝ × EuclideanSpace ℝ (Fin d) | ‖q.2‖ < θ} ∈ 𝓝 p := by
        refine (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds ?_
        simp [hp, hθ_pos]
      refine ContinuousAt.congr (f := fun _ ↦ (0 : ℝ)) continuousAt_const ?_
      filter_upwards [hU] with q hq
      exact (hvanish q.1 q.2 (Or.inr (le_of_lt hq))).symm
    · let U : Set (ℝ × EuclideanSpace ℝ (Fin d)) := {q | q.2 ≠ 0}
      have hU_open : IsOpen U :=
        (isClosed_singleton (x := (0 : EuclideanSpace ℝ (Fin d)))).isOpen_compl.preimage
          continuous_snd
      have hcontU : Continuous fun q : U ↦ f (q.1.1, ofEuclideanNE ⟨q.1.2, q.2⟩) :=
        f.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
          (isOpenEmbedding_ofEuclideanNE.continuous.comp
            (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) fun q ↦ q.2)))
      have hcontOn : ContinuousOn (euclideanTestLift f) U := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine hcontU.congr fun q ↦ ?_
        rcases q with ⟨⟨t, x⟩, hx⟩
        exact (euclideanTestLift_of_ne_zero f t hx).symm
      exact hcontOn.continuousAt (hU_open.mem_nhds hp)
  exact ⟨M, hM_pos, θ, hθ_pos, hcont, hvanish, euclideanTestLift_nonneg⟩

/-- Continuity of `euclideanTestLift f` on $\mathbb{R} \times \mathbb{R}^d$. -/
theorem continuous_euclideanTestLift {d : ℕ} (f : C_c(ℝ × PuncturedERealSpace d, ℝ)) :
    Continuous (euclideanTestLift f) :=
  let ⟨_, _, _, _, hcont, _, _⟩ := exists_support_bounds_euclideanTestLift f
  hcont

/-- Integral of a compactly supported test function against `singlePointMeasure` equals
`euclideanTestLift`. -/
theorem integral_singlePointMeasure_eq_euclideanTestLift {d : ℕ}
    (f : C_c(ℝ × PuncturedERealSpace d, ℝ)) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    ∫ z, f z ∂(singlePointMeasure p : Measure (ℝ × PuncturedERealSpace d)) =
      euclideanTestLift f p := by
  rcases p with ⟨t, x⟩
  by_cases hx : x = 0
  · simp [hx, LocallyFiniteMeasure.toMeasure_zero]
  · simp [hx, LocallyFiniteMeasure.toMeasure_dirac]

/-- Integral of a compactly supported test function against the empirical rescaled Radon point
process $N_n(\omega)$ ($n \ge 1$) equals the series of `euclideanTestLift` values. -/
theorem integral_rescaledPointProcess_eq_tsum {Ω : Type*} {d : ℕ}
    (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d))
    (f : C_c(ℝ × PuncturedERealSpace d, ℝ)) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    ∫ z, f z ∂(rescaledPointProcess 𝒜 Z n ω : Measure (ℝ × PuncturedERealSpace d)) =
      ∑' i : ℤ, euclideanTestLift f ((i : ℝ) / (n : ℝ), (n : ℝ)⁻¹ • 𝒜 (Z i ω)) := by
  have hint : Integrable f (rescaledPointProcess 𝒜 Z n ω : Measure (ℝ × PuncturedERealSpace d)) :=
    f.integrable
  rw [toMeasure_rescaledPointProcess_of_one_le 𝒜 Z hn ω] at hint ⊢
  rw [integral_sum_measure hint]
  exact tsum_congr fun i ↦ integral_singlePointMeasure_eq_euclideanTestLift f _

/-- If `euclideanTestLift f` vanishes outside $[-M, M] \times \mathbb{R}^d$, then for $n \ge 1$ the
summands $i \mapsto \mathrm{euclideanTestLift}\,f(i/n, \mathcal{A} Z_i(\omega)/n)$ vanish outside
`Finset.Icc ⌈-(n : ℝ) * M⌉ ⌊(n : ℝ) * M⌋`, and $\int f \, dN_n(\omega)$ reduces to that finite
sum. -/
theorem integral_rescaledPointProcess_eq_sum {Ω : Type*} {d : ℕ}
    (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d))
    (f : C_c(ℝ × PuncturedERealSpace d, ℝ)) {M : ℝ}
    (hM : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)), |t| > M → euclideanTestLift f (t, x) = 0)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    (∀ i ∉ Finset.Icc ⌈-(n : ℝ) * M⌉ ⌊(n : ℝ) * M⌋,
      euclideanTestLift f ((i : ℝ) / (n : ℝ), (n : ℝ)⁻¹ • 𝒜 (Z i ω)) = 0) ∧
    (Function.support fun i : ℤ ↦
      euclideanTestLift f ((i : ℝ) / (n : ℝ), (n : ℝ)⁻¹ • 𝒜 (Z i ω))).Finite ∧
    ∫ z, f z ∂(rescaledPointProcess 𝒜 Z n ω : Measure (ℝ × PuncturedERealSpace d)) =
      ∑ i ∈ Finset.Icc ⌈-(n : ℝ) * M⌉ ⌊(n : ℝ) * M⌋,
        euclideanTestLift f ((i : ℝ) / (n : ℝ), (n : ℝ)⁻¹ • 𝒜 (Z i ω)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hvanish : ∀ i ∉ Finset.Icc ⌈-(n : ℝ) * M⌉ ⌊(n : ℝ) * M⌋,
      euclideanTestLift f ((i : ℝ) / (n : ℝ), (n : ℝ)⁻¹ • 𝒜 (Z i ω)) = 0 := by
    intro i hi
    refine hM ((i : ℝ) / (n : ℝ)) _ ?_
    by_contra hle
    push Not at hle
    rw [abs_le] at hle
    apply hi
    rw [Finset.mem_Icc]
    have h1 : -(n : ℝ) * M ≤ (i : ℝ) := by
      have := (le_div_iff₀ hn_pos).mp hle.1
      linarith
    have h2 : (i : ℝ) ≤ (n : ℝ) * M := by
      have := (div_le_iff₀ hn_pos).mp hle.2
      linarith
    exact ⟨Int.ceil_le.mpr h1, Int.le_floor.mpr h2⟩
  have hfin : (Function.support fun i : ℤ ↦
      euclideanTestLift f ((i : ℝ) / (n : ℝ), (n : ℝ)⁻¹ • 𝒜 (Z i ω))).Finite :=
    (Finset.finite_toSet (Finset.Icc ⌈-(n : ℝ) * M⌉ ⌊(n : ℝ) * M⌋)).subset fun i hi ↦ by
      by_contra hnot
      exact hi (hvanish i hnot)
  refine ⟨hvanish, hfin, ?_⟩
  rw [integral_rescaledPointProcess_eq_tsum 𝒜 Z f hn ω, tsum_eq_sum hvanish]

/-- Laplace-functional criterion for weak convergence in the vague topology to
`singleJumpPointProcessLaw`. -/
theorem tendsto_singleJumpPointProcessLaw_of_laplace {d : ℕ}
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)}
    {𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    {μs : ℕ → ProbabilityMeasure (LocallyFiniteMeasure (ℝ × PuncturedERealSpace d))}
    (hlap : ∀ f : C_c(ℝ × PuncturedERealSpace d, ℝ), (∀ z, 0 ≤ f z) →
      Tendsto
        (fun n ↦ ∫ η, Real.exp (- ∫ z, f z ∂(η : Measure (ℝ × PuncturedERealSpace d)))
          ∂(μs n : Measure (LocallyFiniteMeasure (ℝ × PuncturedERealSpace d))))
        atTop
        (𝓝 (∫ p, Real.exp (- euclideanTestLift f p)
          ∂(stdUniformMeasure.prod (condTailMeasure ν 𝒜 Γ))))) :
    Tendsto μs atTop (𝓝 (singleJumpPointProcessLaw ν 𝒜 hΓ)) := by
  let _ : IsProbabilityMeasure (condTailMeasure ν 𝒜 Γ) := isProbabilityMeasure_condTailMeasure hΓ
  let P₀ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin d)) :=
    ⟨stdUniformMeasure.prod (condTailMeasure ν 𝒜 Γ), inferInstance⟩
  let νs : ℕ → ProbabilityMeasure (LocallyFiniteMeasure (ℝ × PuncturedERealSpace d)) :=
    fun n ↦ ⟨(μs n : Measure (LocallyFiniteMeasure (ℝ × PuncturedERealSpace d))), inferInstance⟩
  have hmap_id (n : ℕ) : ProbabilityMeasure.map (νs n) id = μs n := by
    refine ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq _ _ fun s hs ↦ ?_
    rw [ProbabilityMeasure.map_apply' (νs n) measurable_id.aemeasurable hs]
    rfl
  have hlaw_eq : ProbabilityMeasure.map P₀ (singlePointMeasure (d := d)) =
      singleJumpPointProcessLaw ν 𝒜 hΓ := by
    refine ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq _ _ fun s hs ↦ ?_
    rw [singleJumpPointProcessLaw_toMeasure,
      ProbabilityMeasure.map_apply' P₀ (measurable_singlePointMeasure d).aemeasurable hs,
      Measure.map_apply (measurable_singlePointMeasure d) hs]
    rfl
  have hiff := tendsto_probabilityMeasure_map_iff_forall_laplace_compactlySupported
    (P := fun n ↦ (μs n : Measure (LocallyFiniteMeasure (ℝ × PuncturedERealSpace d))))
    (P' := stdUniformMeasure.prod (condTailMeasure ν 𝒜 Γ))
    (ξ := fun _ ↦ id) (ξ' := singlePointMeasure (d := d))
    (fun _ ↦ measurable_id) (measurable_singlePointMeasure d)
  have hconv : Tendsto (fun n ↦ ProbabilityMeasure.map (νs n) id)
      atTop (𝓝 (ProbabilityMeasure.map P₀ (singlePointMeasure (d := d)))) := by
    refine hiff.mpr fun f hf ↦ ?_
    simpa only [id_eq, integral_singlePointMeasure_eq_euclideanTestLift] using hlap f hf
  rw [← hlaw_eq]
  simpa only [hmap_id] using hconv

/-! ### 2. Conditional Exponential Averaging Limit -/

private lemma abs_integral_sub_le_of_compl_le {d : ℕ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g)
    (hg_bdd : ∀ p, 0 ≤ g p ∧ g p ≤ 1)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ]
    {η : ℝ} (hη : 0 ≤ η) (hρK : ρ Kᶜ ≤ ENNReal.ofReal η)
    {t s : ℝ} (hK_diff : ∀ x ∈ K, |g (t, x) - g (s, x)| ≤ η) :
    |(∫ x, g (t, x) ∂ρ) - (∫ x, g (s, x) ∂ρ)| ≤ 2 * η := by
  have hint (r : ℝ) : Integrable (fun x ↦ g (r, x)) ρ := by
    refine Integrable.of_bound
      (hg_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_bdd (r, x)).1]
      exact (hg_bdd (r, x)).2
  have hdiff_int : Integrable (fun x ↦ |g (t, x) - g (s, x)|) ρ := (hint t).sub (hint s) |>.abs
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hρK_le : ρ.real K ≤ 1 :=
    (measureReal_mono (Set.subset_univ K)).trans_eq (by simp [measureReal_def])
  calc
    |(∫ x, g (t, x) ∂ρ) - (∫ x, g (s, x) ∂ρ)|
        = |∫ x, (g (t, x) - g (s, x)) ∂ρ| := by rw [integral_sub (hint t) (hint s)]
    _ ≤ ∫ x, |g (t, x) - g (s, x)| ∂ρ := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm fun x ↦ g (t, x) - g (s, x)
    _ = (∫ x in K, |g (t, x) - g (s, x)| ∂ρ) + (∫ x in Kᶜ, |g (t, x) - g (s, x)| ∂ρ) :=
        (integral_add_compl hK_meas hdiff_int).symm
    _ ≤ η * ρ.real K + 1 * ρ.real Kᶜ := by
        refine add_le_add ?_ ?_
        · have hle : ∀ x ∈ K, ‖|g (t, x) - g (s, x)|‖ ≤ η := fun x hx ↦ by
            simpa [Real.norm_eq_abs] using hK_diff x hx
          have hnorm := norm_setIntegral_le_of_norm_le_const (measure_lt_top ρ K) hle
          exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs, mul_comm] using hnorm)
        · have hle : ∀ x ∈ Kᶜ, ‖|g (t, x) - g (s, x)|‖ ≤ (1 : ℝ) := fun x _ ↦ by
            rw [Real.norm_eq_abs, abs_abs, abs_le]
            have ht := hg_bdd (t, x)
            have hs := hg_bdd (s, x)
            constructor <;> linarith
          have hnorm := norm_setIntegral_le_of_norm_le_const (measure_lt_top ρ Kᶜ) hle
          exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs, mul_comm] using hnorm)
    _ ≤ η * 1 + 1 * η := by
        refine add_le_add (mul_le_mul_of_nonneg_left hρK_le hη) ?_
        rw [one_mul, one_mul, measureReal_def]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hρK).trans_eq (ENNReal.toReal_ofReal hη)
    _ = 2 * η := by ring

private lemma tendsto_riemann_weak_prod {d : ℕ}
    {μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ_lim : Tendsto μs atTop (𝓝 μ))
    {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g)
    (hg_bdd : ∀ p, 0 ≤ g p ∧ g p ≤ 1) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Ico (0 : ℤ) (n : ℤ),
        ∫ x, g ((i : ℝ) / (n : ℝ), x) ∂(μs n : Measure (EuclideanSpace ℝ (Fin d))))
      atTop
      (𝓝 (∫ p, g p ∂(stdUniformMeasure.prod (μ : Measure (EuclideanSpace ℝ (Fin d)))))) := by
  let Φ : ℕ → ℝ → ℝ := fun n t ↦
    ∫ x, g (t, x) ∂(μs n : Measure (EuclideanSpace ℝ (Fin d)))
  let φ : ℝ → ℝ := fun t ↦ ∫ x, g (t, x) ∂(μ : Measure (EuclideanSpace ℝ (Fin d)))
  have hg_int_prod : Integrable g
      (stdUniformMeasure.prod (μ : Measure (EuclideanSpace ℝ (Fin d)))) := by
    refine Integrable.of_bound hg_cont.aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_bdd p).1]
      exact (hg_bdd p).2
  have hprod_eq : ∫ p, g p ∂(stdUniformMeasure.prod (μ : Measure (EuclideanSpace ℝ (Fin d)))) =
      ∫ t, φ t ∂stdUniformMeasure := integral_prod g hg_int_prod
  rw [hprod_eq, Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / 8
  have hη_pos : 0 < η := by positivity
  have htight_range :
      IsTightMeasureSet (Set.range fun n ↦ (μs n : Measure (EuclideanSpace ℝ (Fin d)))) :=
    (ProbabilityMeasure.tendsto_iff_isTightMeasureSet_and_subseq_tendsto.mp hμ_lim).1
  have htight_all : IsTightMeasureSet
      ((Set.range fun n ↦ (μs n : Measure (EuclideanSpace ℝ (Fin d)))) ∪
        {(μ : Measure (EuclideanSpace ℝ (Fin d)))}) :=
    htight_range.union isTightMeasureSet_singleton
  obtain ⟨K, hK_comp, hK_compl⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight_all
      (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη_pos)
  have hK_μs (n : ℕ) : (μs n : Measure (EuclideanSpace ℝ (Fin d))) Kᶜ ≤ ENNReal.ofReal η :=
    hK_compl _ (Or.inl ⟨n, rfl⟩)
  have hK_μ : (μ : Measure (EuclideanSpace ℝ (Fin d))) Kᶜ ≤ ENNReal.ofReal η :=
    hK_compl _ (Or.inr rfl)
  have huc : UniformContinuousOn g (Set.Icc (0 : ℝ) 1 ×ˢ K) :=
    (isCompact_Icc.prod hK_comp).uniformContinuousOn_of_continuous hg_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := huc η hη_pos
  have hΦ_lip (n : ℕ) {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
      (hts : |t - s| < δ) : |Φ n t - Φ n s| ≤ 2 * η := by
    refine abs_integral_sub_le_of_compl_le hg_cont hg_bdd hK_comp hη_pos.le (hK_μs n) fun x hx ↦ ?_
    have hdist : dist (t, x) (s, x) < δ := by
      simpa [Prod.dist_eq, Real.dist_eq] using hts
    exact (hδ_uc (t, x) ⟨ht, hx⟩ (s, x) ⟨hs, hx⟩ hdist).le
  have hφ_lip {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
      (hts : |t - s| < δ) : |φ t - φ s| ≤ 2 * η := by
    refine abs_integral_sub_le_of_compl_le hg_cont hg_bdd hK_comp hη_pos.le hK_μ fun x hx ↦ ?_
    have hdist : dist (t, x) (s, x) < δ := by
      simpa [Prod.dist_eq, Real.dist_eq] using hts
    exact (hδ_uc (t, x) ⟨ht, hx⟩ (s, x) ⟨hs, hx⟩ hdist).le
  have hφ_contOn : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε' hε'
    obtain ⟨K', hK'_comp, hK'_μ⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (isTightMeasureSet_singleton (μ := (μ : Measure (EuclideanSpace ℝ (Fin d)))))
        (ENNReal.ofReal (ε' / 4)) (ENNReal.ofReal_pos.mpr (by positivity))
    have huc' : UniformContinuousOn g (Set.Icc (0 : ℝ) 1 ×ˢ K') :=
      (isCompact_Icc.prod hK'_comp).uniformContinuousOn_of_continuous hg_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc'
    obtain ⟨δ', hδ'_pos, hδ'_uc⟩ := huc' (ε' / 4) (by positivity)
    refine ⟨δ', hδ'_pos, fun s hs hst ↦ ?_⟩
    have hle := abs_integral_sub_le_of_compl_le hg_cont hg_bdd hK'_comp (by positivity)
      (hK'_μ _ rfl) (t := s) (s := t) fun x hx ↦ by
        have hdist : dist (s, x) (t, x) < δ' := by simpa [Prod.dist_eq] using hst
        exact (hδ'_uc (s, x) ⟨hs, hx⟩ (t, x) ⟨ht, hx⟩ hdist).le
    rw [Real.dist_eq]
    linarith
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := isCompact_Icc.elim_finite_subcover_image
    (b := Set.Icc (0 : ℝ) 1) (c := fun r ↦ Metric.ball r δ)
    (fun r _ ↦ Metric.isOpen_ball)
    (fun t ht ↦ Set.mem_biUnion ht (Metric.mem_ball_self hδ_pos))
  have hptwise : ∀ r : ℝ, Tendsto (fun n ↦ Φ n r) atTop (𝓝 (φ r)) := by
    intro r
    let gr : EuclideanSpace ℝ (Fin d) →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun x ↦ g (r, x), hg_cont.comp (continuous_const.prodMk continuous_id)⟩ 1
        fun x y ↦ by
          simp only [ContinuousMap.coe_mk, Real.dist_eq, abs_le]
          have hx := hg_bdd (r, x)
          have hy := hg_bdd (r, y)
          constructor <;> linarith
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ_lim) gr
  have hev_net : ∀ᶠ n in atTop, ∀ r ∈ hF_fin.toFinset, |Φ n r - φ r| < η := by
    rw [eventually_all_finset]
    intro r _
    exact ((hptwise r).eventually (Metric.ball_mem_nhds _ hη_pos)).mono fun n hn ↦ by
      simpa [Metric.mem_ball, Real.dist_eq] using hn
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hev_net.and ((eventually_ge_atTop (1 : ℕ)).and
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).eventually
        (gt_mem_nhds hδ_pos))))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hnet, hn1, hnδ⟩ := hN₀ n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)
  have hIco_eq : ∑ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), Φ n ((i : ℝ) / (n : ℝ)) =
      ∑ k ∈ Finset.range n, Φ n ((k : ℝ) / (n : ℝ)) := by
    refine Finset.sum_bij (fun (i : ℤ) _ ↦ i.toNat) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Ico] at hi
      rw [Finset.mem_range]
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_Ico] at hi₁ hi₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨(k : ℤ), Finset.mem_Ico.mpr ⟨Int.natCast_nonneg k, Int.ofNat_lt.mpr hk⟩,
        Int.toNat_natCast k⟩
    · intro i hi
      rw [Finset.mem_Ico] at hi
      have hi_eq : ((i.toNat : ℤ) : ℝ) = (i : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hi.1
      rw [Int.cast_natCast] at hi_eq
      rw [hi_eq]
  rw [hIco_eq]
  have hunif_n : ∀ t ∈ Set.Icc (0 : ℝ) 1, |Φ n t - φ t| ≤ 5 * η := by
    intro t ht
    obtain ⟨r, hrF, htr⟩ := Set.mem_iUnion₂.mp (hF_cov ht)
    have hr_Icc : r ∈ Set.Icc (0 : ℝ) 1 := hF_sub hrF
    have htr' : |t - r| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using htr
    have h1 := hΦ_lip n ht hr_Icc htr'
    have h2 : |Φ n r - φ r| ≤ η := (hnet r (hF_fin.mem_toFinset.mpr hrF)).le
    have h3 := hφ_lip hr_Icc ht (by rwa [abs_sub_comm])
    calc
      |Φ n t - φ t| = |(Φ n t - Φ n r) + (Φ n r - φ r) + (φ r - φ t)| := by ring_nf
      _ ≤ |Φ n t - Φ n r| + |Φ n r - φ r| + |φ r - φ t| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 2 * η + η + 2 * η := by linarith
      _ = 5 * η := by ring
  have hterm1 : |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Φ n ((k : ℝ) / (n : ℝ)) -
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, φ ((k : ℝ) / (n : ℝ))| ≤ 5 * η := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (inv_nonneg.mpr hn_pos.le)).trans ?_
    have hsum_le : ∑ k ∈ Finset.range n, |Φ n ((k : ℝ) / (n : ℝ)) - φ ((k : ℝ) / (n : ℝ))| ≤
        ∑ _k ∈ Finset.range n, (5 * η) := by
      refine Finset.sum_le_sum fun k hk ↦ hunif_n _ ⟨by positivity, ?_⟩
      rw [Finset.mem_range] at hk
      exact div_le_one_of_le₀ (by exact_mod_cast hk.le) hn_pos.le
    refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
    simp [Finset.sum_const, hn_pos.ne']
  have hφ_int_Ico : IntegrableOn φ (Set.Ico (0 : ℝ) 1) volume :=
    (hφ_contOn.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  have hstd_eq : ∫ t, φ t ∂stdUniformMeasure = ∫ t in Set.Ico (0 : ℝ) 1, φ t := by
    have hdiff : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Set.Ico (0 : ℝ) 1 := by
      filter_upwards [ae_iff.mpr (by simp :
        volume {x : ℝ | ¬ x ≠ (1 : ℝ)} = 0)] with x hx
      exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, lt_of_le_of_ne h1 hx⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, h1.le⟩⟩
    rw [stdUniformMeasure_def, Measure.restrict_congr_set hdiff]
  have hpart_eq : Set.Ico (0 : ℝ) 1 =
      ⋃ k ∈ Finset.range n, Set.Ico ((k : ℝ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ)) := by
    ext t
    simp only [Set.mem_Ico, Set.mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨ht0, ht1⟩
      have hnt_nonneg : 0 ≤ (n : ℝ) * t := mul_nonneg hn_pos.le ht0
      have hnt_lt : (n : ℝ) * t < n := by nlinarith
      let k : ℕ := ⌊(n : ℝ) * t⌋₊
      have hk_lt : k < n := (Nat.floor_lt hnt_nonneg).mpr hnt_lt
      refine ⟨k, hk_lt, ?_, ?_⟩
      · exact (div_le_iff₀ hn_pos).mpr (by simpa [k, mul_comm] using Nat.floor_le hnt_nonneg)
      · exact (lt_div_iff₀ hn_pos).mpr (by simpa [k, mul_comm] using Nat.lt_floor_add_one _)
    · rintro ⟨k, hk, h1, h2⟩
      refine ⟨le_trans (by positivity) h1, h2.trans_le ?_⟩
      rw [div_le_one hn_pos]
      have hk1 : k + 1 ≤ n := hk
      exact_mod_cast hk1
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ)
      (fun k : ℕ ↦ Set.Ico ((k : ℝ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ))) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_iff]
    intro t ⟨ht₁, ht₂⟩
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hk12 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have : ((k₁ : ℝ) + 1) / (n : ℝ) ≤ (k₂ : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right hk12 hn_pos.le
      linarith [ht₁.2, ht₂.1]
    · exact hne rfl
    · have hk21 : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have : ((k₂ : ℝ) + 1) / (n : ℝ) ≤ (k₁ : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right hk21 hn_pos.le
      linarith [ht₂.2, ht₁.1]
  have hint_sum : ∫ t, φ t ∂stdUniformMeasure =
      ∑ k ∈ Finset.range n,
        ∫ t in Set.Ico ((k : ℝ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ)), φ t := by
    rw [hstd_eq, hpart_eq,
      integral_biUnion_finset (Finset.range n) (fun _ _ ↦ measurableSet_Ico) hdisj]
    intro k hk
    refine hφ_int_Ico.mono_set fun t ht ↦ ?_
    rw [hpart_eq]
    exact Set.mem_iUnion₂.mpr ⟨k, hk, ht⟩
  have hconst_sum : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, φ ((k : ℝ) / (n : ℝ)) =
      ∑ k ∈ Finset.range n,
        ∫ _t in Set.Ico ((k : ℝ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ)),
          φ ((k : ℝ) / (n : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [setIntegral_const, Real.volume_real_Ico]
    have hlen : ((k : ℝ) + 1) / (n : ℝ) - (k : ℝ) / (n : ℝ) = (n : ℝ)⁻¹ := by
      field_simp [hn_pos.ne']
      ring
    rw [hlen, max_eq_left (inv_nonneg.mpr hn_pos.le), smul_eq_mul]
  have hterm2 : |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, φ ((k : ℝ) / (n : ℝ)) -
      ∫ t, φ t ∂stdUniformMeasure| ≤ 2 * η := by
    rw [hconst_sum, hint_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hcell (k : ℕ) (hk : k ∈ Finset.range n) :
        |(∫ _t in Set.Ico ((k : ℝ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ)),
            φ ((k : ℝ) / (n : ℝ))) -
          ∫ t in Set.Ico ((k : ℝ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ)), φ t| ≤
          (n : ℝ)⁻¹ * (2 * η) := by
      let Ik : Set ℝ := Set.Ico ((k : ℝ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ))
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hIk_sub : Ik ⊆ Set.Icc (0 : ℝ) 1 := by
        intro t ht
        refine ⟨le_trans (by positivity) ht.1, ht.2.le.trans ?_⟩
        rw [div_le_one hn_pos]
        exact_mod_cast hk_lt
      have hIk_int : IntegrableOn φ Ik volume := hφ_contOn.integrableOn_Icc.mono_set hIk_sub
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ φ ((k : ℝ) / (n : ℝ))) Ik volume := by
        refine integrableOn_const (hs := ?_)
        rw [Real.volume_Ico]
        exact ENNReal.ofReal_ne_top
      rw [← integral_sub hconst_int hIk_int]
      have hvol : volume.real Ik = (n : ℝ)⁻¹ := by
        simp only [Ik, Real.volume_real_Ico]
        have hlen : ((k : ℝ) + 1) / (n : ℝ) - (k : ℝ) / (n : ℝ) = (n : ℝ)⁻¹ := by
          field_simp [hn_pos.ne']
          ring
        rw [hlen, max_eq_left (inv_nonneg.mpr hn_pos.le)]
      have hbd : ∀ t ∈ Ik, ‖φ ((k : ℝ) / (n : ℝ)) - φ t‖ ≤ 2 * η := by
        intro t ht
        rw [Real.norm_eq_abs]
        have hk_Icc : (k : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk_lt.le) hn_pos.le⟩
        have hdiff_lt : |(k : ℝ) / (n : ℝ) - t| < δ := by
          have hle1 : (k : ℝ) / (n : ℝ) ≤ t := ht.1
          have hlt2 : t < (k : ℝ) / (n : ℝ) + (n : ℝ)⁻¹ := by
            have hrewrite : ((k : ℝ) + 1) / (n : ℝ) = (k : ℝ) / (n : ℝ) + (n : ℝ)⁻¹ := by
              field_simp [hn_pos.ne']
            linarith [ht.2]
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle1)]
          have hnδ' : (n : ℝ)⁻¹ < δ := hnδ
          linarith
        exact hφ_lip hk_Icc (hIk_sub ht) hdiff_lt
      have hnorm := norm_setIntegral_le_of_norm_le_const
        (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top) hbd
      simpa [Real.norm_eq_abs, hvol, mul_comm] using hnorm
    refine (Finset.sum_le_sum hcell).trans_eq ?_
    simp [Finset.sum_const, hn_pos.ne']
  rw [Real.dist_eq]
  have htri : |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Φ n ((k : ℝ) / (n : ℝ)) -
      ∫ t, φ t ∂stdUniformMeasure| ≤ 7 * η := by
    calc
      |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Φ n ((k : ℝ) / (n : ℝ)) -
          ∫ t, φ t ∂stdUniformMeasure|
          = |((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Φ n ((k : ℝ) / (n : ℝ)) -
              (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, φ ((k : ℝ) / (n : ℝ))) +
            ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, φ ((k : ℝ) / (n : ℝ)) -
              ∫ t, φ t ∂stdUniformMeasure)| := by ring_nf
      _ ≤ |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Φ n ((k : ℝ) / (n : ℝ)) -
            (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, φ ((k : ℝ) / (n : ℝ))| +
          |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, φ ((k : ℝ) / (n : ℝ)) -
            ∫ t, φ t ∂stdUniformMeasure| := abs_add_le _ _
      _ ≤ 5 * η + 2 * η := add_le_add hterm1 hterm2
      _ = 7 * η := by ring
  have h78 : 7 * η < ε := by
    dsimp [η]
    linarith
  exact htri.trans_lt h78

private lemma cond_setIntegral_identDistrib_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {Z₁ Z₂ : Ω → EuclideanSpace ℝ (Fin d)} (h_ident : IdentDistrib Z₁ Z₂ P P)
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ_meas : MeasurableSet Γ)
    {u : ℝ} (hu : 0 < u) {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh_cont : Continuous h) :
    P {ω | 𝒜 (Z₁ ω) ∈ u • Γ} = P {ω | 𝒜 (Z₂ ω) ∈ u • Γ} ∧
    (∫ ω in {ω | 𝒜 (Z₁ ω) ∈ u • Γ}, h (u⁻¹ • 𝒜 (Z₁ ω)) ∂P) =
      (∫ ω in {ω | 𝒜 (Z₂ ω) ∈ u • Γ}, h (u⁻¹ • 𝒜 (Z₂ ω)) ∂P) ∧
    (∫ ω, h (u⁻¹ • 𝒜 (Z₁ ω)) ∂(P[|{ω | 𝒜 (Z₁ ω) ∈ u • Γ}])) =
      (∫ ω, h (u⁻¹ • 𝒜 (Z₂ ω)) ∂(P[|{ω | 𝒜 (Z₂ ω) ∈ u • Γ}])) := by
  let Z₁_mk := h_ident.aemeasurable_fst.mk Z₁
  let Z₂_mk := h_ident.aemeasurable_snd.mk Z₂
  have h_ident_mk : IdentDistrib Z₁_mk Z₂_mk P P :=
    h_ident.aemeasurable_fst.identDistrib_mk.symm.trans
      (h_ident.trans h_ident.aemeasurable_snd.identDistrib_mk)
  have hY_ident : IdentDistrib (fun ω ↦ 𝒜 (Z₁_mk ω)) (fun ω ↦ 𝒜 (Z₂_mk ω)) P P :=
    h_ident_mk.comp 𝒜.continuous.measurable
  have hS_meas : MeasurableSet (u • Γ) :=
    ((Homeomorph.smulOfNeZero u hu.ne').isOpenEmbedding.measurableEmbedding.measurableSet_image).mpr
      hΓ_meas
  have hae₁ : {ω | 𝒜 (Z₁ ω) ∈ u • Γ} =ᵐ[P] {ω | 𝒜 (Z₁_mk ω) ∈ u • Γ} := by
    filter_upwards [h_ident.aemeasurable_fst.ae_eq_mk] with ω hω
    change Z₁ ω = Z₁_mk ω at hω
    simp [hω]
  have hae₂ : {ω | 𝒜 (Z₂ ω) ∈ u • Γ} =ᵐ[P] {ω | 𝒜 (Z₂_mk ω) ∈ u • Γ} := by
    filter_upwards [h_ident.aemeasurable_snd.ae_eq_mk] with ω hω
    change Z₂ ω = Z₂_mk ω at hω
    simp [hω]
  have hmeas_eq : P {ω | 𝒜 (Z₁ ω) ∈ u • Γ} = P {ω | 𝒜 (Z₂ ω) ∈ u • Γ} := by
    rw [measure_congr hae₁, measure_congr hae₂]
    exact hY_ident.measure_mem_eq hS_meas
  have hset_int_eq :
      (∫ ω in {ω | 𝒜 (Z₁ ω) ∈ u • Γ}, h (u⁻¹ • 𝒜 (Z₁ ω)) ∂P) =
        (∫ ω in {ω | 𝒜 (Z₂ ω) ∈ u • Γ}, h (u⁻¹ • 𝒜 (Z₂ ω)) ∂P) := by
    have hr₁ : (∫ ω in {ω | 𝒜 (Z₁ ω) ∈ u • Γ}, h (u⁻¹ • 𝒜 (Z₁ ω)) ∂P) =
        ∫ ω in {ω | 𝒜 (Z₁_mk ω) ∈ u • Γ}, h (u⁻¹ • 𝒜 (Z₁_mk ω)) ∂P := by
      rw [Measure.restrict_congr_set hae₁]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae h_ident.aemeasurable_fst.ae_eq_mk] with ω hω
      change Z₁ ω = Z₁_mk ω at hω
      simp [hω]
    have hr₂ : (∫ ω in {ω | 𝒜 (Z₂ ω) ∈ u • Γ}, h (u⁻¹ • 𝒜 (Z₂ ω)) ∂P) =
        ∫ ω in {ω | 𝒜 (Z₂_mk ω) ∈ u • Γ}, h (u⁻¹ • 𝒜 (Z₂_mk ω)) ∂P := by
      rw [Measure.restrict_congr_set hae₂]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae h_ident.aemeasurable_snd.ae_eq_mk] with ω hω
      change Z₂ ω = Z₂_mk ω at hω
      simp [hω]
    rw [hr₁, hr₂]
    have hm₁ : MeasurableSet {ω | 𝒜 (Z₁_mk ω) ∈ u • Γ} :=
      hS_meas.preimage (𝒜.continuous.measurable.comp h_ident.aemeasurable_fst.measurable_mk)
    have hm₂ : MeasurableSet {ω | 𝒜 (Z₂_mk ω) ∈ u • Γ} :=
      hS_meas.preimage (𝒜.continuous.measurable.comp h_ident.aemeasurable_snd.measurable_mk)
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ :=
      (u • Γ).indicator fun y ↦ h (u⁻¹ • y)
    have hψ_meas : Measurable ψ :=
      (hh_cont.comp (continuous_const_smul u⁻¹)).measurable.indicator hS_meas
    rw [← integral_indicator hm₁, ← integral_indicator hm₂]
    have hind₁ : ({ω | 𝒜 (Z₁_mk ω) ∈ u • Γ}).indicator (fun ω ↦ h (u⁻¹ • 𝒜 (Z₁_mk ω))) =
        fun ω ↦ ψ (𝒜 (Z₁_mk ω)) := by
      funext ω
      by_cases hmem : 𝒜 (Z₁_mk ω) ∈ u • Γ <;> simp [ψ, hmem]
    have hind₂ : ({ω | 𝒜 (Z₂_mk ω) ∈ u • Γ}).indicator (fun ω ↦ h (u⁻¹ • 𝒜 (Z₂_mk ω))) =
        fun ω ↦ ψ (𝒜 (Z₂_mk ω)) := by
      funext ω
      by_cases hmem : 𝒜 (Z₂_mk ω) ∈ u • Γ <;> simp [ψ, hmem]
    change ∫ ω, ({ω | 𝒜 (Z₁_mk ω) ∈ u • Γ}).indicator (fun ω ↦ h (u⁻¹ • 𝒜 (Z₁_mk ω))) ω ∂P =
      ∫ ω, ({ω | 𝒜 (Z₂_mk ω) ∈ u • Γ}).indicator (fun ω ↦ h (u⁻¹ • 𝒜 (Z₂_mk ω))) ω ∂P
    rw [hind₁, hind₂]
    exact (hY_ident.comp hψ_meas).integral_eq
  refine ⟨hmeas_eq, hset_int_eq, ?_⟩
  by_cases h0 : P {ω | 𝒜 (Z₂ ω) ∈ u • Γ} = 0
  · have h1 : P {ω | 𝒜 (Z₁ ω) ∈ u • Γ} = 0 := hmeas_eq.trans h0
    rw [cond_eq_zero_of_meas_eq_zero h1, cond_eq_zero_of_meas_eq_zero h0,
      integral_zero_measure, integral_zero_measure]
  · have hsmul₁ := Measure.toNNReal_smul_integral_cond_eq_setIntegral P
      {ω | 𝒜 (Z₁ ω) ∈ u • Γ} (fun ω ↦ h (u⁻¹ • 𝒜 (Z₁ ω))) (measure_ne_top P _)
    have hsmul₂ := Measure.toNNReal_smul_integral_cond_eq_setIntegral P
      {ω | 𝒜 (Z₂ ω) ∈ u • Γ} (fun ω ↦ h (u⁻¹ • 𝒜 (Z₂ ω))) (measure_ne_top P _)
    have hnn_eq : (P {ω | 𝒜 (Z₁ ω) ∈ u • Γ}).toNNReal = (P {ω | 𝒜 (Z₂ ω) ∈ u • Γ}).toNNReal :=
      congrArg ENNReal.toNNReal hmeas_eq
    have hnn_ne : ((P {ω | 𝒜 (Z₂ ω) ∈ u • Γ}).toNNReal : ℝ) ≠ 0 :=
      NNReal.coe_ne_zero.mpr ((ENNReal.toNNReal_pos h0 (measure_ne_top P _)).ne')
    rw [NNReal.smul_def, smul_eq_mul, hnn_eq] at hsmul₁
    rw [NNReal.smul_def, smul_eq_mul] at hsmul₂
    exact mul_left_cancel₀ hnn_ne (hsmul₁.trans (hset_int_eq.trans hsmul₂.symm))

/-- Conditional exponential-averaging limit: for identically distributed regularly varying
innovations $(Z_i)_{i \in \mathbb{Z}}$, an invertible operator $\mathcal{A}$, an admissible failure
set $\Gamma$, and any nonnegative continuous function $f : \mathbb{R} \times \mathbb{R}^d \to
\mathbb{R}$, the average of $E[\exp(-f(i/n, \mathcal{A} Z_i / n)) \mid \mathcal{A} Z_i \in n\Gamma]$
over $0 \le i < n$ converges to $\int \exp(-f) \, d(\mathrm{Uniform}[0, 1] \otimes
\mathrm{condTailMeasure})$. -/
theorem tendsto_avg_cond_exp_neg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α)
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_nonneg : ∀ p, 0 ≤ f p) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Ico (0 : ℤ) (n : ℤ),
        ∫ ω, Real.exp (-f ((i : ℝ) / (n : ℝ), (n : ℝ)⁻¹ • 𝒜 (Z i ω)))
          ∂(P[|{ω | 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}]))
      atTop
      (𝓝 (∫ p, Real.exp (-f p) ∂(stdUniformMeasure.prod (condTailMeasure ν 𝒜 Γ)))) := by
  have hZ0 : AEMeasurable (Z 0) P := (h_ident 0).aemeasurable_fst
  obtain ⟨hΓ_meas, hΓ_bdd, hΓ_pos, hΓ_front⟩ := isFailureSet_iff.mp hΓ
  let μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
    ⟨condTailMeasure ν 𝒜 Γ, isProbabilityMeasure_condTailMeasure hΓ⟩
  let μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun n ↦
    FiniteMeasure.normalize
      (⟨(P[|{ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ}]).map (fun ω ↦ (n : ℝ)⁻¹ • 𝒜 (Z 0 ω)),
        inferInstance⟩ : FiniteMeasure (EuclideanSpace ℝ (Fin d)))
  have hμ_lim : Tendsto μs atTop (𝓝 μ) := by
    have hreal := hRV.tendsto_probabilityMeasure_cond_smul_map hZ0 𝒜 hΓ_meas hΓ_bdd hΓ_pos hΓ_front
    have hμ_eq : μ = ⟨((tailMeasureEuclidean ν).map 𝒜)[|Γ],
        isProbabilityMeasure_cond_map_tailMeasureEuclidean ν 𝒜 hΓ_meas hΓ_pos⟩ :=
      ProbabilityMeasure.toMeasure_injective (condTailMeasure_def ν 𝒜 Γ)
    rw [hμ_eq]
    exact (hreal.comp tendsto_natCast_atTop_atTop).congr fun n ↦ rfl
  let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ Real.exp (-f p)
  have hg_cont : Continuous g := Real.continuous_exp.comp hf_cont.neg
  have hg_bdd : ∀ p, 0 ≤ g p ∧ g p ≤ 1 := fun p ↦
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf_nonneg p))⟩
  have hbase := tendsto_riemann_weak_prod hμ_lim hg_cont hg_bdd
  refine hbase.congr' ?_
  have hev_pos := tendsto_natCast_atTop_atTop.eventually
    (hRV.eventually_pos_measure_mem_smul_map hZ0 𝒜 hΓ_meas hΓ_bdd hΓ_pos hΓ_front)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hev_pos] with n hn1 hcond
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)
  let νn : FiniteMeasure (EuclideanSpace ℝ (Fin d)) :=
    ⟨(P[|{ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ}]).map (fun ω ↦ (n : ℝ)⁻¹ • 𝒜 (Z 0 ω)), inferInstance⟩
  have hae_map : AEMeasurable (fun ω ↦ (n : ℝ)⁻¹ • 𝒜 (Z 0 ω))
      (P[|{ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ}]) :=
    ((continuous_const_smul (n : ℝ)⁻¹).measurable.comp 𝒜.continuous.measurable).comp_aemeasurable
      (hZ0.mono_ac cond_absolutelyContinuous)
  have hprob_map : IsProbabilityMeasure (νn : Measure (EuclideanSpace ℝ (Fin d))) :=
    ⟨by change ((P[|{ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ}]).map (fun ω ↦ (n : ℝ)⁻¹ • 𝒜 (Z 0 ω)))
          Set.univ = 1
        rw [Measure.map_apply_of_aemeasurable hae_map MeasurableSet.univ, Set.preimage_univ]
        exact hcond.2.measure_univ⟩
  have hμs_eq : (μs n : Measure (EuclideanSpace ℝ (Fin d))) =
      (P[|{ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ}]).map (fun ω ↦ (n : ℝ)⁻¹ • 𝒜 (Z 0 ω)) :=
    congr_arg ProbabilityMeasure.toMeasure (ProbabilityMeasure.toFiniteMeasure_normalize_eq_self
      (⟨(νn : Measure (EuclideanSpace ℝ (Fin d))), hprob_map⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin d))))
  refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [hμs_eq, integral_map hae_map (f := fun x ↦ g ((i : ℝ) / (n : ℝ), x))
    (hg_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable]
  exact ((cond_setIntegral_identDistrib_eq (h_ident i) 𝒜 hΓ_meas hn_pos
    (hg_cont.comp (continuous_const.prodMk continuous_id))).2.2).symm

/-- Unconditioned ratio form of the conditional exponential-averaging limit:
$\bigl(n P(\mathcal{A} Z_0 \in n\Gamma)\bigr)^{-1} \sum_{i=0}^{n-1} \int_{\{\mathcal{A} Z_i \in
n\Gamma\}} \exp(-f(i/n, \mathcal{A} Z_i / n)) \, dP \to E[\exp(-f(U, X))]$. -/
theorem tendsto_uncond_ratio_exp_neg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α)
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_nonneg : ∀ p, 0 ≤ f p) :
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})⁻¹ *
        ∑ i ∈ Finset.Ico (0 : ℤ) (n : ℤ),
          ∫ ω in {ω | 𝒜 (Z i ω) ∈ (n : ℝ) • Γ},
            Real.exp (-f ((i : ℝ) / (n : ℝ), (n : ℝ)⁻¹ • 𝒜 (Z i ω))) ∂P)
      atTop
      (𝓝 (∫ p, Real.exp (-f p) ∂(stdUniformMeasure.prod (condTailMeasure ν 𝒜 Γ)))) := by
  have hZ0 : AEMeasurable (Z 0) P := (h_ident 0).aemeasurable_fst
  obtain ⟨hΓ_meas, hΓ_bdd, hΓ_pos, hΓ_front⟩ := isFailureSet_iff.mp hΓ
  have hev_pos := tendsto_natCast_atTop_atTop.eventually
    (hRV.eventually_pos_measure_mem_smul_map hZ0 𝒜 hΓ_meas hΓ_bdd hΓ_pos hΓ_front)
  refine (tendsto_avg_cond_exp_neg h_ident hRV 𝒜 hΓ hf_cont hf_nonneg).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), hev_pos] with n hn1 hcond
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)
  have hp0_ne : P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ} ≠ 0 :=
    (ENNReal.toReal_pos hcond.1 (measure_ne_top P _)).ne'
  rw [mul_inv, mul_assoc]
  refine congrArg ((n : ℝ)⁻¹ * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmeas_eq := (cond_setIntegral_identDistrib_eq (h_ident i) 𝒜 hΓ_meas hn_pos
    (h := fun _ ↦ (0 : ℝ)) continuous_const).1
  have hsmul := Measure.toNNReal_smul_integral_cond_eq_setIntegral P
    {ω | 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}
    (fun ω ↦ Real.exp (-f ((i : ℝ) / (n : ℝ), (n : ℝ)⁻¹ • 𝒜 (Z i ω))))
    (measure_ne_top P _)
  have hreal_eq : ((P {ω | 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}).toNNReal : ℝ) =
      P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ} := by
    rw [hmeas_eq, measureReal_def]
    rfl
  rw [NNReal.smul_def, smul_eq_mul, hreal_eq] at hsmul
  rw [← hsmul, inv_mul_cancel_left₀ hp0_ne]

/-! ### 3. Two-Dimensional Quadrant Survival Criterion for `clusterSizeLimitLaw` -/

/-- Evaluation of `condTailMeasure` on a measurable set $\Psi$ equals `failureOverlapProb`. -/
theorem condTailMeasure_real_apply {d : ℕ}
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)}
    {𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΨ : MeasurableSet Ψ) :
    (condTailMeasure ν 𝒜 Γ).real Ψ = failureOverlapProb ν 𝒜 Γ Ψ := by
  obtain ⟨hΓ_meas, -, _, _⟩ := isFailureSet_iff.mp hΓ
  rw [condTailMeasure_def, failureOverlapProb_def, measureReal_def, cond_apply hΓ_meas,
    Measure.map_apply 𝒜.continuous.measurable hΓ_meas,
    Measure.map_apply 𝒜.continuous.measurable (hΓ_meas.inter hΨ),
    Set.inter_comm Γ Ψ, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    ← measureReal_def, div_eq_inv_mul]

/-- Universal closed-form evaluation of `uniformSimplexMeasure` on upper quadrants
$[\theta_1, \infty) \times [\theta_2, \infty) \subset \mathbb{R}^2$. -/
theorem uniformSimplexMeasure_real_Ici_prod (θ₁ θ₂ : ℝ) :
    uniformSimplexMeasure.real (Set.Ici θ₁ ×ˢ Set.Ici θ₂) =
      max 0 (min (1 - θ₂) 1 - max θ₁ 0) := by
  have hm : Measurable fun u : ℝ ↦ (u, 1 - u) :=
    continuous_id.prodMk (continuous_const.sub continuous_id) |>.measurable
  have hpre : (fun u : ℝ ↦ (u, 1 - u)) ⁻¹' (Set.Ici θ₁ ×ˢ Set.Ici θ₂) ∩ Set.Icc (0 : ℝ) 1 =
      Set.Icc (max θ₁ 0) (min (1 - θ₂) 1) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_Ici, Set.mem_Icc,
      max_le_iff, le_min_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨h1, h3⟩, ⟨by linarith, h4⟩⟩,
      fun ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩ ↦ ⟨⟨h1, by linarith⟩, ⟨h3, h4⟩⟩⟩
  rw [uniformSimplexMeasure_def, measureReal_def,
    Measure.map_apply hm (measurableSet_Ici.prod measurableSet_Ici), stdUniformMeasure_def,
    Measure.restrict_apply' measurableSet_Icc, hpre, Real.volume_Icc]
  rcases le_total 0 (min (1 - θ₂) 1 - max θ₁ 0) with h | h
  · rw [ENNReal.toReal_ofReal h, max_eq_right h]
  · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero, max_eq_left h]

/-- Universal closed-form evaluation of `clusterSizeLimitMeasure` on upper quadrants
$[\theta_1, \infty) \times [\theta_2, \infty)$ for all $(\theta_1, \theta_2) \in \mathbb{R}^2$. -/
theorem clusterSizeLimitMeasure_real_Ici_prod_all {d : ℕ}
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)}
    {𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    (Ψ : Set (EuclideanSpace ℝ (Fin d))) (θ₁ θ₂ : ℝ) :
    (clusterSizeLimitMeasure ν 𝒜 Γ Ψ).real (Set.Ici θ₁ ×ˢ Set.Ici θ₂) =
      if θ₁ ≤ 0 ∧ θ₂ ≤ 0 then 1
      else max 0 (min (1 - θ₂) 1 - max θ₁ 0) * failureOverlapProb ν 𝒜 Γ Ψ := by
  obtain ⟨hc0, hc1⟩ := failureOverlapProb_mem_Icc hΓ Ψ
  have hmeas : MeasurableSet (Set.Ici θ₁ ×ˢ Set.Ici θ₂) :=
    measurableSet_Ici.prod measurableSet_Ici
  rw [clusterSizeLimitMeasure_def, measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hc1), ← measureReal_def,
    uniformSimplexMeasure_real_Ici_prod, Measure.dirac_apply' _ hmeas]
  split_ifs with h0
  · have hmem : ((0 : ℝ), (0 : ℝ)) ∈ Set.Ici θ₁ ×ˢ Set.Ici θ₂ := h0
    rw [Set.indicator_of_mem hmem, Pi.one_apply, ENNReal.toReal_one, mul_one, max_eq_right h0.1,
      min_eq_right (by linarith [h0.2]), sub_zero, max_eq_right zero_le_one, mul_one,
      add_sub_cancel]
  · have hnotmem : ((0 : ℝ), (0 : ℝ)) ∉ Set.Ici θ₁ ×ˢ Set.Ici θ₂ := h0
    rw [Set.indicator_of_notMem hnotmem, ENNReal.toReal_zero, mul_zero, add_zero, mul_comm]

/-- Interior-simplex quadrant survival identity for `clusterSizeLimitMeasure`: for
$\theta_1, \theta_2 \ge 0$ with $\theta_1 + \theta_2 < 1$ and $(\theta_1, \theta_2) \ne (0, 0)$,
the quadrant mass is $(1 - \theta_1 - \theta_2) \mu(\Psi)$. -/
theorem clusterSizeLimitMeasure_real_Ici_prod {d : ℕ}
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)}
    {𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    (Ψ : Set (EuclideanSpace ℝ (Fin d))) {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hsum : θ₁ + θ₂ < 1) (hne : (θ₁, θ₂) ≠ (0, 0)) :
    (clusterSizeLimitMeasure ν 𝒜 Γ Ψ).real (Set.Ici θ₁ ×ˢ Set.Ici θ₂) =
      (1 - θ₁ - θ₂) * failureOverlapProb ν 𝒜 Γ Ψ := by
  rw [clusterSizeLimitMeasure_real_Ici_prod_all hΓ Ψ θ₁ θ₂]
  have hnot : ¬ (θ₁ ≤ 0 ∧ θ₂ ≤ 0) := fun ⟨h1, h2⟩ ↦
    hne (Prod.ext (le_antisymm h1 hθ₁) (le_antisymm h2 hθ₂))
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, max_eq_left hθ₁, min_eq_left (by linarith),
    max_eq_right (by linarith : 0 ≤ 1 - θ₂ - θ₁)]
  ring

/-- Explicit four-regime quadrant formula for `clusterSizeLimitMeasure` whenever $\theta_1 \ne 0$
and $\theta_2 \ne 0$. -/
theorem clusterSizeLimitMeasure_real_Ici_prod_of_ne_zero {d : ℕ}
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)}
    {𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    (Ψ : Set (EuclideanSpace ℝ (Fin d))) {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0) :
    (clusterSizeLimitMeasure ν 𝒜 Γ Ψ).real (Set.Ici θ₁ ×ˢ Set.Ici θ₂) =
      if θ₁ < 0 ∧ θ₂ < 0 then 1
      else if 0 < θ₁ ∧ θ₂ < 0 then (1 - min θ₁ 1) * failureOverlapProb ν 𝒜 Γ Ψ
      else if θ₁ < 0 ∧ 0 < θ₂ then (1 - min θ₂ 1) * failureOverlapProb ν 𝒜 Γ Ψ
      else max 0 (1 - θ₁ - θ₂) * failureOverlapProb ν 𝒜 Γ Ψ := by
  rw [clusterSizeLimitMeasure_real_Ici_prod_all hΓ Ψ θ₁ θ₂]
  rcases lt_or_gt_of_ne hθ₁ with h1 | h1 <;> rcases lt_or_gt_of_ne hθ₂ with h2 | h2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1.le, h2.le⟩ h,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h]
  · have hnot0 : ¬ (θ₁ ≤ 0 ∧ θ₂ ≤ 0) := fun h ↦ not_lt_of_ge h.2 h2
    have hnot1 : ¬ (θ₁ < 0 ∧ θ₂ < 0) := fun h ↦ not_lt_of_gt h2 h.2
    have hnot2 : ¬ (0 < θ₁ ∧ θ₂ < 0) := fun h ↦ not_lt_of_gt h.1 h1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot0,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot2,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h,
      max_eq_right h1.le, min_eq_left (by linarith), sub_zero]
    congr 1
    rcases le_total θ₂ 1 with hle | hge
    · rw [min_eq_left hle, max_eq_right (sub_nonneg.mpr hle)]
    · rw [min_eq_right hge, sub_self, max_eq_left (sub_nonpos.mpr hge)]
  · have hnot0 : ¬ (θ₁ ≤ 0 ∧ θ₂ ≤ 0) := fun h ↦ not_lt_of_ge h.1 h1
    have hnot1 : ¬ (θ₁ < 0 ∧ θ₂ < 0) := fun h ↦ not_lt_of_gt h1 h.1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot0,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h,
      max_eq_left h1.le, min_eq_right (by linarith)]
    congr 1
    rcases le_total θ₁ 1 with hle | hge
    · rw [min_eq_left hle, max_eq_right (sub_nonneg.mpr hle)]
    · rw [min_eq_right hge, sub_self, max_eq_left (sub_nonpos.mpr hge)]
  · have hnot0 : ¬ (θ₁ ≤ 0 ∧ θ₂ ≤ 0) := fun h ↦ not_lt_of_ge h.1 h1
    have hnot1 : ¬ (θ₁ < 0 ∧ θ₂ < 0) := fun h ↦ not_lt_of_gt h1 h.1
    have hnot2 : ¬ (0 < θ₁ ∧ θ₂ < 0) := fun h ↦ not_lt_of_gt h2 h.2
    have hnot3 : ¬ (θ₁ < 0 ∧ 0 < θ₂) := fun h ↦ not_lt_of_gt h1 h.1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot0,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot2,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot3,
      max_eq_left h1.le, min_eq_left (by linarith)]
    ring_nf

/-- Both marginals of `clusterSizeLimitMeasure` have zero atom mass at every nonzero coordinate
$t \ne 0$. -/
theorem clusterSizeLimitMeasure_marginal_singleton_eq_zero {d : ℕ}
    (ν : LocallyFiniteMeasure (PuncturedERealSpace d))
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (Γ Ψ : Set (EuclideanSpace ℝ (Fin d))) {t : ℝ} (ht : t ≠ 0) :
    clusterSizeLimitMeasure ν 𝒜 Γ Ψ ({t} ×ˢ Set.univ) = 0 ∧
      clusterSizeLimitMeasure ν 𝒜 Γ Ψ (Set.univ ×ˢ {t}) = 0 := by
  have hm : Measurable fun u : ℝ ↦ (u, 1 - u) :=
    continuous_id.prodMk (continuous_const.sub continuous_id) |>.measurable
  have h1 : uniformSimplexMeasure ({t} ×ˢ Set.univ) = 0 := by
    rw [uniformSimplexMeasure_def,
      Measure.map_apply hm ((measurableSet_singleton t).prod MeasurableSet.univ)]
    have hpre : (fun u : ℝ ↦ (u, 1 - u)) ⁻¹' ({t} ×ˢ Set.univ) = {t} := by
      ext u; simp
    rw [hpre, stdUniformMeasure_def]
    exact Measure.restrict_apply_le _ _ |>.trans_eq Real.volume_singleton |> le_bot_iff.mp
  have h2 : uniformSimplexMeasure (Set.univ ×ˢ {t}) = 0 := by
    rw [uniformSimplexMeasure_def,
      Measure.map_apply hm (MeasurableSet.univ.prod (measurableSet_singleton t))]
    have hpre : (fun u : ℝ ↦ (u, 1 - u)) ⁻¹' (Set.univ ×ˢ {t}) = {1 - t} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
      constructor <;> intro hu <;> linarith
    rw [hpre, stdUniformMeasure_def]
    exact Measure.restrict_apply_le _ _ |>.trans_eq Real.volume_singleton |> le_bot_iff.mp
  have hd1 : (Measure.dirac ((0 : ℝ), (0 : ℝ))) ({t} ×ˢ Set.univ) = 0 := by
    rw [Measure.dirac_apply' _ ((measurableSet_singleton t).prod MeasurableSet.univ)]
    simp [ht.symm]
  have hd2 : (Measure.dirac ((0 : ℝ), (0 : ℝ))) (Set.univ ×ˢ {t}) = 0 := by
    rw [Measure.dirac_apply' _ (MeasurableSet.univ.prod (measurableSet_singleton t))]
    simp [ht.symm]
  rw [clusterSizeLimitMeasure_def]
  simp [h1, h2, hd1, hd2]

private lemma measureReal_Ico_prod_eq_quadrants (m : Measure (ℝ × ℝ)) [IsFiniteMeasure m]
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    m.real (Set.Ico a₁ b₁ ×ˢ Set.Ico a₂ b₂) =
      (m.real (Set.Ici a₁ ×ˢ Set.Ici a₂) - m.real (Set.Ici b₁ ×ˢ Set.Ici a₂)) -
        (m.real (Set.Ici a₁ ×ˢ Set.Ici b₂) - m.real (Set.Ici b₁ ×ˢ Set.Ici b₂)) := by
  have hstrip (c : ℝ) :
      m.real (Set.Ico a₁ b₁ ×ˢ Set.Ici c) =
        m.real (Set.Ici a₁ ×ˢ Set.Ici c) - m.real (Set.Ici b₁ ×ˢ Set.Ici c) := by
    have hunion : (Set.Ico a₁ b₁ ×ˢ Set.Ici c) ∪ (Set.Ici b₁ ×ˢ Set.Ici c) =
        Set.Ici a₁ ×ˢ Set.Ici c := by
      rw [← Set.union_prod, Set.Ico_union_Ici_eq_Ici h₁.le]
    have hdisj : Disjoint (Set.Ico a₁ b₁ ×ˢ Set.Ici c) (Set.Ici b₁ ×ˢ Set.Ici c) := by
      rw [Set.disjoint_iff]
      rintro ⟨x, _⟩ ⟨⟨hx1, _⟩, ⟨hx2, _⟩⟩
      exact not_lt_of_ge hx2 hx1.2
    have hadd := measureReal_union (μ := m) hdisj (measurableSet_Ici.prod measurableSet_Ici)
    rw [hunion] at hadd
    linarith
  have hunion2 : (Set.Ico a₁ b₁ ×ˢ Set.Ico a₂ b₂) ∪ (Set.Ico a₁ b₁ ×ˢ Set.Ici b₂) =
      Set.Ico a₁ b₁ ×ˢ Set.Ici a₂ := by
    rw [← Set.prod_union, Set.Ico_union_Ici_eq_Ici h₂.le]
  have hdisj2 : Disjoint (Set.Ico a₁ b₁ ×ˢ Set.Ico a₂ b₂) (Set.Ico a₁ b₁ ×ˢ Ici b₂) := by
    rw [Set.disjoint_iff]
    rintro ⟨_, y⟩ ⟨⟨_, hy1⟩, ⟨_, hy2⟩⟩
    exact not_lt_of_ge hy2 hy1.2
  have hadd2 := measureReal_union (μ := m) hdisj2 (measurableSet_Ico.prod measurableSet_Ici)
  rw [hunion2, hstrip a₂, hstrip b₂] at hadd2
  linarith

private lemma exists_nonzero_radius (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧ x - r ≠ 0 ∧ x + r ≠ 0 := by
  by_cases hx : x = 0
  · refine ⟨δ / 2, half_pos hδ, half_lt_self hδ, ?_, ?_⟩ <;> simp [hx, (half_pos hδ).ne']
  · have hxpos : 0 < |x| := abs_pos.mpr hx
    let r : ℝ := min (δ / 2) (|x| / 2)
    have hr_pos : 0 < r := lt_min (half_pos hδ) (half_pos hxpos)
    have hr_lt : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hr_x : r ≤ |x| / 2 := min_le_right _ _
    refine ⟨r, hr_pos, hr_lt, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have hxeq : x = r := sub_eq_zero.mp h0
      have habs : |x| = r := by rw [hxeq, abs_of_pos hr_pos]
      linarith
    · have hxeq : -x = r := by linarith
      have habs : |x| = r := by rw [← abs_neg, hxeq, abs_of_pos hr_pos]
      linarith

private lemma tendsto_marginal_of_bounds
    {f : ℝ → ℕ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hf_bdd : ∀ θ n, 0 ≤ f θ n ∧ f θ n ≤ 1)
    (hf_anti : ∀ {a b : ℝ}, a ≤ b → ∀ n, f b n ≤ f a n)
    (hup : ∀ θ, 0 < θ → θ < 1 → limsup (f θ) atTop ≤ (1 - θ) * c)
    (hlow : ∀ θ > 0, ∀ δ > 0, θ + δ < 1 →
      ∀ᶠ n in atTop, (1 - θ - δ) * c - δ < f θ n)
    {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (f θ) atTop (𝓝 ((1 - min θ 1) * c)) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  rcases lt_or_ge θ 1 with hlt | hge
  · rw [min_eq_left hlt.le]
    let δ : ℝ := min ((1 - θ) / 2) (ε / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
    have hδ_sum : θ + δ < 1 := by
      have : δ ≤ (1 - θ) / 2 := min_le_left _ _
      linarith
    have hev_lo := hlow θ hθ δ hδ_pos hδ_sum
    have hev_hi : ∀ᶠ n in atTop, f θ n < (1 - θ) * c + ε :=
      eventually_lt_of_limsup_lt ((hup θ hθ hlt).trans_lt (lt_add_of_pos_right _ hε))
        ⟨1, eventually_map.mpr (Filter.Eventually.of_forall fun n ↦ (hf_bdd θ n).2)⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_lo.and hev_hi)
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hN n hn
    rw [Real.dist_eq, abs_lt]
    have hδ_le : δ ≤ ε / 4 := min_le_right _ _
    have hδc : δ * c ≤ ε / 4 := by nlinarith
    constructor <;> linarith
  · rw [min_eq_right hge, sub_self, zero_mul]
    let θ' : ℝ := max (1 / 2) (1 - ε / 2)
    have hθ'_pos : 0 < θ' := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hθ'_lt : θ' < 1 := max_lt (by norm_num) (by linarith)
    have hev_hi : ∀ᶠ n in atTop, f θ' n < (1 - θ') * c + ε / 2 :=
      eventually_lt_of_limsup_lt
        ((hup θ' hθ'_pos hθ'_lt).trans_lt (lt_add_of_pos_right _ (half_pos hε)))
        ⟨1, eventually_map.mpr (Filter.Eventually.of_forall fun n ↦ (hf_bdd θ' n).2)⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev_hi
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_bdd θ n).1]
    have hmono : f θ n ≤ f θ' n := hf_anti (hθ'_lt.le.trans hge) n
    have hhi := hN n hn
    have h1m : 1 - θ' ≤ ε / 2 := by
      have : 1 - ε / 2 ≤ θ' := le_max_right _ _
      linarith
    have h1mc : (1 - θ') * c ≤ ε / 2 := by nlinarith
    linarith

/-- Weak convergence criterion to `clusterSizeLimitLaw` from interior-simplex quadrant survival
probabilities ($\theta_1, \theta_2 > 0$, $\theta_1 + \theta_2 < 1$), support on $[0, \infty)^2$,
and marginal upper bounds on $(0, 1)$. -/
theorem tendsto_clusterSizeLimitLaw_of_quadrant_and_marginal_limsup {d : ℕ}
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)}
    {𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    (Ψ : Set (EuclideanSpace ℝ (Fin d)))
    {μs : ℕ → ProbabilityMeasure (ℝ × ℝ)}
    (hsupp : ∀ᶠ n in atTop, (μs n : Measure (ℝ × ℝ)) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))ᶜ = 0)
    (hquad : ∀ θ₁ > 0, ∀ θ₂ > 0, θ₁ + θ₂ < 1 →
      Tendsto (fun n ↦ (μs n : Measure (ℝ × ℝ)).real (Set.Ici θ₁ ×ˢ Set.Ici θ₂))
        atTop (𝓝 ((1 - θ₁ - θ₂) * failureOverlapProb ν 𝒜 Γ Ψ)))
    (hmarg₁ : ∀ θ₁, 0 < θ₁ → θ₁ < 1 →
      limsup (fun n ↦ (μs n : Measure (ℝ × ℝ)).real (Set.Ici θ₁ ×ˢ Set.univ)) atTop ≤
        (1 - θ₁) * failureOverlapProb ν 𝒜 Γ Ψ)
    (hmarg₂ : ∀ θ₂, 0 < θ₂ → θ₂ < 1 →
      limsup (fun n ↦ (μs n : Measure (ℝ × ℝ)).real (Set.univ ×ˢ Set.Ici θ₂)) atTop ≤
        (1 - θ₂) * failureOverlapProb ν 𝒜 Γ Ψ) :
    Tendsto μs atTop (𝓝 (clusterSizeLimitLaw ν 𝒜 hΓ Ψ)) := by
  obtain ⟨hc0, hc1⟩ := failureOverlapProb_mem_Icc hΓ Ψ
  have hprob_le_one (n : ℕ) (s : Set (ℝ × ℝ)) : (μs n : Measure (ℝ × ℝ)).real s ≤ 1 :=
    (measureReal_mono (Set.subset_univ s)).trans_eq (by simp [measureReal_def])
  have hall_quad : ∀ {θ₁ θ₂ : ℝ}, θ₁ ≠ 0 → θ₂ ≠ 0 →
      Tendsto (fun n ↦ (μs n : Measure (ℝ × ℝ)).real (Set.Ici θ₁ ×ˢ Set.Ici θ₂))
        atTop (𝓝 ((clusterSizeLimitMeasure ν 𝒜 Γ Ψ).real (Set.Ici θ₁ ×ˢ Set.Ici θ₂))) := by
    intro θ₁ θ₂ hθ₁ hθ₂
    rw [clusterSizeLimitMeasure_real_Ici_prod_of_ne_zero hΓ Ψ hθ₁ hθ₂]
    rcases lt_or_gt_of_ne hθ₁ with h1 | h1 <;> rcases lt_or_gt_of_ne hθ₂ with h2 | h2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsupp] with n hn
      have hcompl_zero : (μs n : Measure (ℝ × ℝ)) (Set.Ici θ₁ ×ˢ Set.Ici θ₂)ᶜ = 0 := by
        refine measure_mono_null (Set.compl_subset_compl.mpr ?_) hn
        exact Set.prod_mono (Set.Ici_subset_Ici.mpr h1.le) (Set.Ici_subset_Ici.mpr h2.le)
      have hadd := measureReal_union (μ := (μs n : Measure (ℝ × ℝ)))
        (disjoint_compl_right (a := Set.Ici θ₁ ×ˢ Set.Ici θ₂))
        (measurableSet_Ici.prod measurableSet_Ici).compl
      have hc_real : (μs n : Measure (ℝ × ℝ)).real (Set.Ici θ₁ ×ˢ Set.Ici θ₂)ᶜ = 0 := by
        rw [measureReal_def, hcompl_zero, ENNReal.toReal_zero]
      have huniv_real : (μs n : Measure (ℝ × ℝ)).real Set.univ = 1 := by
        rw [measureReal_def, measure_univ, ENNReal.toReal_one]
      rw [Set.union_compl_self, huniv_real, hc_real, add_zero] at hadd
      exact hadd
    · have hnot1 : ¬ (θ₁ < 0 ∧ θ₂ < 0) := fun h ↦ not_lt_of_gt h2 h.2
      have hnot2 : ¬ (0 < θ₁ ∧ θ₂ < 0) := fun h ↦ not_lt_of_gt h.1 h1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot2,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h]
      have hev_eq : ∀ᶠ n in atTop,
          (μs n : Measure (ℝ × ℝ)).real (Set.univ ×ˢ Set.Ici θ₂) =
            (μs n : Measure (ℝ × ℝ)).real (Set.Ici θ₁ ×ˢ Set.Ici θ₂) := by
        filter_upwards [hsupp] with n hn
        have hsub : (Set.univ ×ˢ Set.Ici θ₂) \ (Set.Ici θ₁ ×ˢ Set.Ici θ₂) ⊆
            (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))ᶜ := by
          rintro ⟨x, y⟩ ⟨⟨_, hy⟩, hnot⟩ ⟨hx0, _⟩
          exact hnot ⟨h1.le.trans hx0, hy⟩
        have hd : (μs n : Measure (ℝ × ℝ)).real
            ((Set.univ ×ˢ Set.Ici θ₂) \ (Set.Ici θ₁ ×ˢ Set.Ici θ₂)) = 0 := by
          rw [measureReal_def, measure_mono_null hsub hn, ENNReal.toReal_zero]
        have hm := measureReal_sdiff (μ := (μs n : Measure (ℝ × ℝ)))
          (Set.prod_mono (Set.subset_univ (Set.Ici θ₁)) (Subset.refl (Set.Ici θ₂)))
          (measurableSet_Ici.prod measurableSet_Ici)
        linarith
      refine (tendsto_marginal_of_bounds (f := fun θ n ↦
          (μs n : Measure (ℝ × ℝ)).real (Set.univ ×ˢ Set.Ici θ)) hc0 hc1
        (fun θ n ↦ ⟨measureReal_nonneg, hprob_le_one n _⟩)
        (fun hab n ↦ measureReal_mono (Set.prod_mono Subset.rfl (Set.Ici_subset_Ici.mpr hab)))
        hmarg₂ (fun θ hθ δ hδ hsum ↦ ?_) h2).congr' hev_eq
      have hlim := (hquad δ hδ θ hθ (by linarith)).eventually
        (lt_mem_nhds (sub_lt_self ((1 - δ - θ) * failureOverlapProb ν 𝒜 Γ Ψ) hδ))
      filter_upwards [hlim] with n hn
      have hmono : (μs n : Measure (ℝ × ℝ)).real (Set.Ici δ ×ˢ Set.Ici θ) ≤
          (μs n : Measure (ℝ × ℝ)).real (Set.univ ×ˢ Set.Ici θ) :=
        measureReal_mono (Set.prod_mono (Set.subset_univ _) Subset.rfl)
      have heq : (1 - δ - θ) * failureOverlapProb ν 𝒜 Γ Ψ =
          (1 - θ - δ) * failureOverlapProb ν 𝒜 Γ Ψ := by ring
      linarith
    · have hnot1 : ¬ (θ₁ < 0 ∧ θ₂ < 0) := fun h ↦ not_lt_of_gt h1 h.1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h]
      have hev_eq : ∀ᶠ n in atTop,
          (μs n : Measure (ℝ × ℝ)).real (Set.Ici θ₁ ×ˢ Set.univ) =
            (μs n : Measure (ℝ × ℝ)).real (Set.Ici θ₁ ×ˢ Set.Ici θ₂) := by
        filter_upwards [hsupp] with n hn
        have hsub : (Set.Ici θ₁ ×ˢ Set.univ) \ (Set.Ici θ₁ ×ˢ Set.Ici θ₂) ⊆
            (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))ᶜ := by
          rintro ⟨x, y⟩ ⟨⟨hx, _⟩, hnot⟩ ⟨_, hy0⟩
          exact hnot ⟨hx, h2.le.trans hy0⟩
        have hd : (μs n : Measure (ℝ × ℝ)).real
            ((Set.Ici θ₁ ×ˢ Set.univ) \ (Set.Ici θ₁ ×ˢ Set.Ici θ₂)) = 0 := by
          rw [measureReal_def, measure_mono_null hsub hn, ENNReal.toReal_zero]
        have hm := measureReal_sdiff (μ := (μs n : Measure (ℝ × ℝ)))
          (Set.prod_mono (Subset.refl (Set.Ici θ₁)) (Set.subset_univ (Set.Ici θ₂)))
          (measurableSet_Ici.prod measurableSet_Ici)
        linarith
      refine (tendsto_marginal_of_bounds (f := fun θ n ↦
          (μs n : Measure (ℝ × ℝ)).real (Set.Ici θ ×ˢ Set.univ)) hc0 hc1
        (fun θ n ↦ ⟨measureReal_nonneg, hprob_le_one n _⟩)
        (fun hab n ↦ measureReal_mono (Set.prod_mono (Set.Ici_subset_Ici.mpr hab) Subset.rfl))
        hmarg₁ (fun θ hθ δ hδ hsum ↦ ?_) h1).congr' hev_eq
      have hlim := (hquad θ hθ δ hδ hsum).eventually
        (lt_mem_nhds (sub_lt_self ((1 - θ - δ) * failureOverlapProb ν 𝒜 Γ Ψ) hδ))
      filter_upwards [hlim] with n hn
      have hmono : (μs n : Measure (ℝ × ℝ)).real (Set.Ici θ ×ˢ Set.Ici δ) ≤
          (μs n : Measure (ℝ × ℝ)).real (Set.Ici θ ×ˢ Set.univ) :=
        measureReal_mono (Set.prod_mono Subset.rfl (Set.subset_univ _))
      linarith
    · have hnot1 : ¬ (θ₁ < 0 ∧ θ₂ < 0) := fun h ↦ not_lt_of_gt h1 h.1
      have hnot2 : ¬ (0 < θ₁ ∧ θ₂ < 0) := fun h ↦ not_lt_of_gt h2 h.2
      have hnot3 : ¬ (θ₁ < 0 ∧ 0 < θ₂) := fun h ↦ not_lt_of_gt h1 h.1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot2,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot3]
      rcases lt_or_ge (θ₁ + θ₂) 1 with hsum_lt | hsum_ge
      · rw [max_eq_right (by linarith : 0 ≤ 1 - θ₁ - θ₂)]
        exact hquad θ₁ h1 θ₂ h2 hsum_lt
      · rw [max_eq_left (by linarith : 1 - θ₁ - θ₂ ≤ 0), zero_mul]
        refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
        let s : ℝ := θ₁ + θ₂
        have hs_pos : 0 < s := by linarith
        let r : ℝ := max (1 / 2) (1 - ε / 2)
        have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
        have hr_lt : r < 1 := max_lt (by norm_num) (by linarith)
        let θ₁' : ℝ := (r / s) * θ₁
        let θ₂' : ℝ := (r / s) * θ₂
        have hθ₁'_pos : 0 < θ₁' := by positivity
        have hθ₂'_pos : 0 < θ₂' := by positivity
        have hsum' : θ₁' + θ₂' = r := by
          dsimp [θ₁', θ₂', s]
          field_simp [hs_pos.ne']
        have hle1 : θ₁' ≤ θ₁ := by
          have hrs : r / s ≤ 1 := (div_le_one hs_pos).mpr (hr_lt.le.trans hsum_ge)
          nlinarith
        have hle2 : θ₂' ≤ θ₂ := by
          have hrs : r / s ≤ 1 := (div_le_one hs_pos).mpr (hr_lt.le.trans hsum_ge)
          nlinarith
        have hlim' := (hquad θ₁' hθ₁'_pos θ₂' hθ₂'_pos (hsum'.trans_lt hr_lt)).eventually
          (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))
        obtain ⟨N, hN⟩ := eventually_atTop.mp hlim'
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
        have hmono : (μs n : Measure (ℝ × ℝ)).real (Set.Ici θ₁ ×ˢ Set.Ici θ₂) ≤
            (μs n : Measure (ℝ × ℝ)).real (Set.Ici θ₁' ×ˢ Set.Ici θ₂') :=
          measureReal_mono (Set.prod_mono (Set.Ici_subset_Ici.mpr hle1)
            (Set.Ici_subset_Ici.mpr hle2))
        have hhi := hN n hn
        have hsub_r : 1 - θ₁' - θ₂' = 1 - r := by linarith
        have h1r : 1 - r ≤ ε / 2 := by
          have : 1 - ε / 2 ≤ r := le_max_right _ _
          linarith
        have hrc : (1 - θ₁' - θ₂') * failureOverlapProb ν 𝒜 Γ Ψ ≤ ε / 2 := by
          rw [hsub_r]
          nlinarith
        linarith
  let S : Set (Set (ℝ × ℝ)) :=
    {s | ∃ (a₁ b₁ a₂ b₂ : ℝ), a₁ ≠ 0 ∧ b₁ ≠ 0 ∧ a₂ ≠ 0 ∧ b₂ ≠ 0 ∧
      s = Set.Ico a₁ b₁ ×ˢ Set.Ico a₂ b₂}
  have hpi : IsPiSystem S := by
    rintro s₁ ⟨a₁, b₁, a₂, b₂, ha₁, hb₁, ha₂, hb₂, rfl⟩
      s₂ ⟨c₁, d₁, c₂, d₂, hc₁, hd₁, hc₂, hd₂, rfl⟩ _
    refine ⟨max a₁ c₁, min b₁ d₁, max a₂ c₂, min b₂ d₂, ?_, ?_, ?_, ?_, ?_⟩
    · rcases max_choice a₁ c₁ with h | h <;> simpa [h]
    · rcases min_choice b₁ d₁ with h | h <;> simpa [h]
    · rcases max_choice a₂ c₂ with h | h <;> simpa [h]
    · rcases min_choice b₂ d₂ with h | h <;> simpa [h]
    · rw [Set.prod_inter_prod, Set.Ico_inter_Ico, Set.Ico_inter_Ico]
  have hS_meas : ∀ s ∈ S, MeasurableSet s := by
    rintro _ ⟨_, _, _, _, _, _, _, _, rfl⟩
    exact measurableSet_Ico.prod measurableSet_Ico
  have hS_nhds : ∀ (u : Set (ℝ × ℝ)), IsOpen u → ∀ p ∈ u, ∃ s ∈ S, s ∈ 𝓝 p ∧ s ⊆ u := by
    intro u hu ⟨x, y⟩ hp
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hu (x, y) hp
    obtain ⟨r₁, hr₁_pos, hr₁_lt, hx_sub, hx_add⟩ := exists_nonzero_radius x hδ_pos
    obtain ⟨r₂, hr₂_pos, hr₂_lt, hy_sub, hy_add⟩ := exists_nonzero_radius y hδ_pos
    refine ⟨Set.Ico (x - r₁) (x + r₁) ×ˢ Set.Ico (y - r₂) (y + r₂),
      ⟨x - r₁, x + r₁, y - r₂, y + r₂, hx_sub, hx_add, hy_sub, hy_add, rfl⟩, ?_, ?_⟩
    · have hmem1 : Set.Ioo (x - r₁) (x + r₁) ∈ 𝓝 x :=
        Ioo_mem_nhds (by linarith) (by linarith)
      have hmem2 : Set.Ioo (y - r₂) (y + r₂) ∈ 𝓝 y :=
        Ioo_mem_nhds (by linarith) (by linarith)
      exact Filter.mem_of_superset (prod_mem_nhds hmem1 hmem2)
        (Set.prod_mono Set.Ioo_subset_Ico_self Set.Ioo_subset_Ico_self)
    · rintro ⟨x', y'⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      refine hball ?_
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine hpi.tendsto_probabilityMeasure_of_tendsto_of_mem hS_meas hS_nhds ?_
  rintro s ⟨a₁, b₁, a₂, b₂, ha₁, hb₁, ha₂, hb₂, rfl⟩
  suffices hreal :
      Tendsto (fun n ↦ (μs n : Measure (ℝ × ℝ)).real (Set.Ico a₁ b₁ ×ˢ Set.Ico a₂ b₂))
        atTop
        (𝓝 ((clusterSizeLimitLaw ν 𝒜 hΓ Ψ : Measure (ℝ × ℝ)).real
          (Set.Ico a₁ b₁ ×ˢ Set.Ico a₂ b₂))) by
    have hnn := continuous_real_toNNReal.continuousAt.tendsto.comp hreal
    simpa only [Function.comp_def, ProbabilityMeasure.toNNReal_measureReal_eq_coeFn] using hnn
  rw [clusterSizeLimitLaw_toMeasure]
  let _ : IsProbabilityMeasure (clusterSizeLimitMeasure ν 𝒜 Γ Ψ) :=
    isProbabilityMeasure_clusterSizeLimitMeasure hΓ Ψ
  by_cases hab : a₁ < b₁ ∧ a₂ < b₂
  · simp_rw [measureReal_Ico_prod_eq_quadrants _ hab.1 hab.2]
    exact ((hall_quad ha₁ ha₂).sub (hall_quad hb₁ ha₂)).sub
      ((hall_quad ha₁ hb₂).sub (hall_quad hb₁ hb₂))
  · have hempty : Set.Ico a₁ b₁ ×ˢ Set.Ico a₂ b₂ = ∅ := by
      rcases not_and_or.mp hab with h1 | h2
      · rw [Set.Ico_eq_empty h1, Set.empty_prod]
      · rw [Set.Ico_eq_empty h2, Set.prod_empty]
    simp [hempty]

/-- Weak convergence criterion to `clusterSizeLimitLaw` from interior-simplex quadrant survival
probabilities ($\theta_1, \theta_2 > 0$, $\theta_1 + \theta_2 < 1$), support on $[0, \infty)^2$,
and marginal limits on $(0, 1)$. -/
theorem tendsto_clusterSizeLimitLaw_of_quadrant_survival {d : ℕ}
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)}
    {𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    (Ψ : Set (EuclideanSpace ℝ (Fin d)))
    {μs : ℕ → ProbabilityMeasure (ℝ × ℝ)}
    (hsupp : ∀ᶠ n in atTop, (μs n : Measure (ℝ × ℝ)) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))ᶜ = 0)
    (hquad : ∀ θ₁ > 0, ∀ θ₂ > 0, θ₁ + θ₂ < 1 →
      Tendsto (fun n ↦ (μs n : Measure (ℝ × ℝ)).real (Set.Ici θ₁ ×ˢ Set.Ici θ₂))
        atTop (𝓝 ((1 - θ₁ - θ₂) * failureOverlapProb ν 𝒜 Γ Ψ)))
    (hmarg₁ : ∀ θ₁, 0 < θ₁ → θ₁ < 1 →
      Tendsto (fun n ↦ (μs n : Measure (ℝ × ℝ)).real (Set.Ici θ₁ ×ˢ Set.univ))
        atTop (𝓝 ((1 - θ₁) * failureOverlapProb ν 𝒜 Γ Ψ)))
    (hmarg₂ : ∀ θ₂, 0 < θ₂ → θ₂ < 1 →
      Tendsto (fun n ↦ (μs n : Measure (ℝ × ℝ)).real (Set.univ ×ˢ Set.Ici θ₂))
        atTop (𝓝 ((1 - θ₂) * failureOverlapProb ν 𝒜 Γ Ψ))) :
    Tendsto μs atTop (𝓝 (clusterSizeLimitLaw ν 𝒜 hΓ Ψ)) :=
  tendsto_clusterSizeLimitLaw_of_quadrant_and_marginal_limsup hΓ Ψ hsupp hquad
    (fun θ₁ h0 h1 ↦ (hmarg₁ θ₁ h0 h1).limsup_eq.le)
    (fun θ₂ h0 h1 ↦ (hmarg₂ θ₂ h0 h1).limsup_eq.le)

end Papers.arxiv_2506_10256
