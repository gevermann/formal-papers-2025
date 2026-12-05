/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden, Robert C. Griffiths, "The
   Feller diffusion conditioned on a single ancestral founder", arXiv:2504.19428,
   https://arxiv.org/abs/2504.19428, DOI: https://doi.org/10.1016/j.tpb.2025.09.001. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19428.ImproperPriors
public import Papers.arxiv_2504_19428.InfT1Limit

/-!
# Coalescent Poisson Realization, Joint Densities, and Index Shift Under Uniform $T_1$

Formalizes the explicit decreasing-intensity Poisson random measure realization (via
`fellerInvBetaTimeChange`), marginal and joint coalescent density normalizations, conditional-to-
joint posterior factorization, derivative representation, and $k \mapsto k + 1$ index-shift
correspondence with the infinite-horizon $T_1 \to \infty$ laws under an improper uniform prior on
$T_1$ in Burden and Griffiths, *The Feller diffusion conditioned on a single ancestral founder*
(`arXiv:2504.19428`), proved under standard Lean axioms in `Papers.«arxiv-2504.19428»`.

## Main declarations

* Explicit decreasing Poisson point-process realization and density normalizations on $(0, \infty)$:
  `Papers.«arxiv-2504.19428».exists_unifT1TimeChange`,
  `Papers.«arxiv-2504.19428».hasLaw_unifT1_ancestorCount`,
  `Papers.«arxiv-2504.19428».hasLaw_unifT1_coalescentTime`,
  `Papers.«arxiv-2504.19428».hasLaw_unifT1_jointCoalescentTimes`,
  `Papers.«arxiv-2504.19428».integral_unifT1CoalescentDensity_eq_one`,
  `Papers.«arxiv-2504.19428».integral_unifT1JointCoalescentDensity_eq_one`.
* Conditional-to-joint factorization and derivative representation:
  `Papers.«arxiv-2504.19428».unifT1JointCoalescentDensity_eq_posterior_mul_singleFounder`,
  `Papers.«arxiv-2504.19428».unifT1JointCoalescentDensity_hasDeriv_factor`,
  `Papers.«arxiv-2504.19428».unifT1JointCoalescentDensity_printed_line770_counterexample`.
* Index-shift ($k \mapsto k + 1$) correspondence with infinite-horizon $T_1 \to \infty$ laws:
  `Papers.«arxiv-2504.19428».unifT1AncestorProb_eq_infT1_succ`,
  `Papers.«arxiv-2504.19428».unifT1AncestorMeasure_eq_infT1_map`,
  `Papers.«arxiv-2504.19428».unifT1CoalescentDensity_eq_infT1_succ`,
  `Papers.«arxiv-2504.19428».unifT1JointCoalescentDensity_eq_infT1_succ`.

## Source correspondence

* Section 5 (`\label{sec:UnifT1}`):
  - Theorem 7 (`\label{theorem:unifT1Distribs}`, `\label{PoisAncestors}`):
    `exists_unifT1TimeChange`, `hasLaw_unifT1_ancestorCount`, `hasLaw_unifT1_coalescentTime`,
    `hasLaw_unifT1_jointCoalescentTimes`, `integral_unifT1CoalescentDensity_eq_one`,
    `integral_unifT1JointCoalescentDensity_eq_one`,
    `unifT1JointCoalescentDensity_eq_posterior_mul_singleFounder`,
    `unifT1JointCoalescentDensity_hasDeriv_factor`.
  - Section 5 concluding paragraph ($k \mapsto k + 1$ correspondence with Section 4):
    `unifT1AncestorProb_eq_infT1_succ`, `unifT1AncestorMeasure_eq_infT1_map`,
    `unifT1CoalescentDensity_eq_infT1_succ`, `unifT1JointCoalescentDensity_eq_infT1_succ`.

## Formalization notes

* In Theorem 7 (`\label{theorem:unifT1Distribs}`, line 770 of
  `paper_SingleFounder_v56_arxiv.tex`), the alternative derivative form of the joint density
  $f_{T_1, \ldots, T_k \mid X(T_1) = x}^{\mathrm{unif}\,T_1}(s_1, \ldots, s_k)$ prints
  $\left(\prod_{j = 1}^k \frac{d}{ds_j} e^{-x / \beta(s_j; |\alpha|)}\right)
  e^{-x / \beta(s_k; |\alpha|)}$, which includes an extra $e^{-x / \beta(s_j; |\alpha|)}$ factor
  for every $j = 1, \ldots, k$. Since $\frac{d}{ds_j}(-x / \beta(s_j; |\alpha|)) =
  x \mu(s_j; |\alpha|) / (2 \beta(s_j; |\alpha|))$, the exact identity is
  `unifT1JointCoalescentDensity_hasDeriv_factor`, while
  `unifT1JointCoalescentDensity_printed_line770_counterexample` exhibits a concrete strict
  inequality at $\alpha = 0$, $x = 1$, $k = 1$, $s_1 = 2$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Nat NNReal Topology

namespace Papers.arxiv_2504_19428

/-! ### Explicit Poisson Realization and Density Normalizations Under Uniform $T_1$ -/

private lemma unifT1Phi_deriv (α : ℝ) {x : ℝ} (hx : 0 < x) :
    ∀ s > 0, HasDerivAt (fun u ↦ x / fellerBeta |α| u)
        (-(x * fellerMu |α| s / (2 * fellerBeta |α| s))) s ∧
      0 < x * fellerMu |α| s / (2 * fellerBeta |α| s) := by
  intro s hs
  have h1 : HasDerivAt (fun u ↦ x * (fellerBeta |α| u)⁻¹)
      (x * -(fellerMu |α| s / (2 * fellerBeta |α| s))) s :=
    (hasDerivAt_inv_fellerBeta |α| hs).const_mul x
  have hfun : (fun u ↦ x * (fellerBeta |α| u)⁻¹) = fun u ↦ x / fellerBeta |α| u := by
    ext u; rw [div_eq_mul_inv]
  rw [hfun] at h1
  have hderiv : x * -(fellerMu |α| s / (2 * fellerBeta |α| s)) =
      -(x * fellerMu |α| s / (2 * fellerBeta |α| s)) := by ring
  rw [hderiv] at h1
  have hμ := fellerMu_pos |α| hs
  have hβ := fellerBeta_pos |α| hs
  exact ⟨h1, by positivity⟩

private lemma unifT1Phi_nhdsGT_zero (α : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun u ↦ x / fellerBeta |α| u) (𝓝[>] 0) atTop := by
  refine ((tendsto_inv_fellerBeta_nhdsGT_zero |α|).const_mul_atTop hx).congr fun u ↦ ?_
  rw [div_eq_mul_inv, mul_comm]

private lemma unifT1Phi_atTop (α : ℝ) (x : ℝ) :
    Tendsto (fun u ↦ x / fellerBeta |α| u) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_inv_fellerBeta_abs_atTop α).const_mul x

/-- Existence of the strictly decreasing time-change $G : (0, \infty) \to (0, \infty)$ inverting
$\Phi(s) = x / \beta(s; |\alpha|)$ for the uniform-$T_1$ coalescent process. -/
theorem exists_unifT1TimeChange (α : ℝ) {x : ℝ} (hx : 0 < x) :
    ∃ G : ℝ → ℝ,
      Measurable G ∧ ContinuousOn G (Ioi 0) ∧ StrictAntiOn G (Ioi 0) ∧
      (∀ u > 0, 0 < G u) ∧ (∀ s > 0, G (x / fellerBeta |α| s) = s) ∧
      (∀ u > 0, x / fellerBeta |α| (G u) = u) :=
  ⟨fellerInvBetaTimeChange α x, measurable_fellerInvBetaTimeChange α x,
    continuousOn_fellerInvBetaTimeChange α hx, strictAntiOn_fellerInvBetaTimeChange α hx,
    fun _ hu ↦ fellerInvBetaTimeChange_pos α hx hu,
    fun _ hs ↦ fellerInvBetaTimeChange_left α hx hs,
    fun _ hu ↦ fellerInvBetaTimeChange_right α hx hu⟩

/-- Poisson law of the ancestor count $A_\infty(s) = N((s, \infty))$ realized via the explicit
decreasing time-change `fellerInvBetaTimeChange α x` of a unit-rate Poisson random measure `M` on
`ℝ≥0`. -/
theorem hasLaw_unifT1_ancestorCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} (hM : IsPoissonRandomMeasure P M nnvolume)
    (α : ℝ) {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    HasLaw
      (fun ω ↦
        ⌊(((M ω).map fun u : ℝ≥0 ↦ fellerInvBetaTimeChange α x (u : ℝ)) (Ioi s)).toNNReal⌋₊)
      (unifT1AncestorMeasure α x s) P := by
  rw [unifT1AncestorMeasure_def]
  exact hasLaw_decreasing_count_Ioi hM (unifT1Phi_deriv α hx) (unifT1Phi_nhdsGT_zero α hx)
    (unifT1Phi_atTop α x) (measurable_fellerInvBetaTimeChange α x)
    (fun _ hu ↦ fellerInvBetaTimeChange_pos α hx hu)
    (fun _ hs' ↦ fellerInvBetaTimeChange_left α hx hs')
    (fun _ hu ↦ fellerInvBetaTimeChange_right α hx hu) hs

/-- Marginal density law of the $k$-th coalescent time
$T_k = \text{`fellerInvBetaTimeChange α x`}((M(\omega)).\text{occurrenceTime}(k - 1))$ ($k \ge 1$)
under an improper uniform prior on $T_1$ as a pushforward of a unit-rate Poisson random measure on
`ℝ≥0`. -/
theorem hasLaw_unifT1_coalescentTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} (hM : IsPoissonRandomMeasure P M nnvolume)
    (α : ℝ) {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (fun ω ↦ fellerInvBetaTimeChange α x ((M ω).occurrenceTime (k - 1)).toReal)
      (volume.withDensity fun s : ℝ ↦ ENNReal.ofReal (unifT1CoalescentDensity α x k s)) P := by
  have hlaw := hasLaw_decreasing_time_Ioi hM (unifT1Phi_deriv α hx) (unifT1Phi_nhdsGT_zero α hx)
    (unifT1Phi_atTop α x) (measurable_fellerInvBetaTimeChange α x)
    (fun _ hs ↦ fellerInvBetaTimeChange_left α hx hs) hk
  have heq : (fun s : ℝ ↦ ENNReal.ofReal (if 0 < s then
      (x / fellerBeta |α| s) ^ (k - 1) / ((k - 1)! : ℝ) *
        (x * fellerMu |α| s / (2 * fellerBeta |α| s)) *
        Real.exp (-(x / fellerBeta |α| s)) else 0)) =
      fun s : ℝ ↦ ENNReal.ofReal (unifT1CoalescentDensity α x k s) := by
    ext s; rw [unifT1CoalescentDensity_def]; simp only [hk, true_and, neg_div]
  rwa [heq] at hlaw

/-- Joint density law of $(T_1, \ldots, T_k)$ ($k \ge 1$) under an improper uniform prior on $T_1$
as a pushforward of a unit-rate Poisson random measure on `ℝ≥0` along
`fellerInvBetaTimeChange α x`. -/
theorem hasLaw_unifT1_jointCoalescentTimes {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} (hM : IsPoissonRandomMeasure P M nnvolume)
    (α : ℝ) {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (fun ω (i : Fin k) ↦ fellerInvBetaTimeChange α x ((M ω).occurrenceTime i.1).toReal)
      (volume.withDensity fun s : Fin k → ℝ ↦
        ENNReal.ofReal (unifT1JointCoalescentDensity α x k hk s)) P := by
  have hlaw := hasLaw_decreasing_times_joint_Ioi hM (unifT1Phi_deriv α hx)
    (unifT1Phi_nhdsGT_zero α hx) (unifT1Phi_atTop α x) (measurable_fellerInvBetaTimeChange α x)
    (fun _ hs ↦ fellerInvBetaTimeChange_left α hx hs)
    (fun _ hu ↦ fellerInvBetaTimeChange_right α hx hu) hk
  have heq : (fun s : Fin k → ℝ ↦ ENNReal.ofReal ((orderedAntiPos k).indicator
      (fun v ↦ (∏ j : Fin k, x * fellerMu |α| (v j) / (2 * fellerBeta |α| (v j))) *
        Real.exp (-(x / fellerBeta |α| (v ⟨k - 1, by omega⟩)))) s)) =
      fun s : Fin k → ℝ ↦ ENNReal.ofReal (unifT1JointCoalescentDensity α x k hk s) := by
    ext s; rw [unifT1JointCoalescentDensity_def]; simp only [neg_div]
  rwa [heq] at hlaw

private lemma measurable_unifT1CoalescentDensity (α x : ℝ) (k : ℕ) :
    Measurable (unifT1CoalescentDensity α x k) := by
  by_cases hk : 1 ≤ k
  · have hEq : unifT1CoalescentDensity α x k =
        (Set.Ioi (0 : ℝ)).indicator fun s ↦
          (x / fellerBeta |α| s) ^ (k - 1) / ((k - 1)! : ℝ) *
            (x * fellerMu |α| s / (2 * fellerBeta |α| s)) * Real.exp (-x / fellerBeta |α| s) := by
      ext s; by_cases hs : 0 < s <;> simp [unifT1CoalescentDensity_def, hk, hs]
    rw [hEq]
    have hΦ : Measurable (fun s ↦ x / fellerBeta |α| s) :=
      measurable_const.div (measurable_fellerBeta |α|)
    have hr : Measurable (fun s ↦ x * fellerMu |α| s / (2 * fellerBeta |α| s)) :=
      (measurable_const.mul (measurable_fellerMu |α|)).div
        (measurable_const.mul (measurable_fellerBeta |α|))
    exact ((((hΦ.pow_const (k - 1)).div_const _).mul hr).mul
      (Real.measurable_exp.comp (measurable_const.div (measurable_fellerBeta |α|)))).indicator
      measurableSet_Ioi
  · rw [show unifT1CoalescentDensity α x k = fun _ ↦ 0 by
      ext s; simp [unifT1CoalescentDensity_def, hk]]
    exact measurable_const

private lemma measurable_unifT1JointCoalescentDensity (α x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Measurable (unifT1JointCoalescentDensity α x k hk) := by
  let last : Fin k := ⟨k - 1, by omega⟩
  have hEq : unifT1JointCoalescentDensity α x k hk =
      (orderedAntiPos k).indicator fun s ↦
        (∏ j : Fin k, x * fellerMu |α| (s j) / (2 * fellerBeta |α| (s j))) *
          Real.exp (-x / fellerBeta |α| (s last)) := by
    ext s; rw [unifT1JointCoalescentDensity_def]
  rw [hEq]
  refine ((Finset.measurable_prod _ fun j _ ↦ ?_).mul ?_).indicator
    (measurableSet_orderedAntiPos k)
  · exact (measurable_const.mul ((measurable_fellerMu |α|).comp (measurable_pi_apply j))).div
      (measurable_const.mul ((measurable_fellerBeta |α|).comp (measurable_pi_apply j)))
  · exact Real.measurable_exp.comp
      (measurable_const.div ((measurable_fellerBeta |α|).comp (measurable_pi_apply last)))

/-- Unit normalization of `unifT1CoalescentDensity`: for $k \ge 1$ and $x > 0$,
$\int_0^\infty f_{T_k \mid X(T_1) = x}^{\mathrm{unif}\,T_1}(s)\,ds = 1$. -/
theorem integral_unifT1CoalescentDensity_eq_one (α : ℝ) {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : 1 ≤ k) :
    ∫ s in Set.Ioi (0 : ℝ), unifT1CoalescentDensity α x k s = 1 := by
  have hM := isPoissonRandomMeasure_poissonLaw nnvolume
  let _ := hM.isProbabilityMeasure
  have hprob : IsProbabilityMeasure (volume.withDensity fun s : ℝ ↦
      ENNReal.ofReal (unifT1CoalescentDensity α x k s)) :=
    (hasLaw_unifT1_coalescentTime hM α hx hk).isProbabilityMeasure_iff.mp inferInstance
  have hlint : ∫⁻ s : ℝ, ENNReal.ofReal (unifT1CoalescentDensity α x k s) = 1 := by
    simpa [withDensity_apply _ MeasurableSet.univ] using hprob.measure_univ
  have hind : (Set.Ioi (0 : ℝ)).indicator (unifT1CoalescentDensity α x k) =
      unifT1CoalescentDensity α x k := by
    ext s; by_cases hs : 0 < s <;> simp [unifT1CoalescentDensity_def, hk, hs]
  rw [← integral_indicator measurableSet_Ioi, hind,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun s ↦ unifT1CoalescentDensity_nonneg α hx.le k s)
      (measurable_unifT1CoalescentDensity α x k).aestronglyMeasurable,
    hlint, ENNReal.toReal_one]

/-- Unit normalization of `unifT1JointCoalescentDensity`: for $k \ge 1$ and $x > 0$, the integral
of `unifT1JointCoalescentDensity α x k hk` over `orderedAntiPos k` equals $1$. -/
theorem integral_unifT1JointCoalescentDensity_eq_one (α : ℝ) {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hk : 1 ≤ k) :
    ∫ s in orderedAntiPos k, unifT1JointCoalescentDensity α x k hk s = 1 := by
  have hM := isPoissonRandomMeasure_poissonLaw nnvolume
  let _ := hM.isProbabilityMeasure
  have hprob : IsProbabilityMeasure (volume.withDensity fun s : Fin k → ℝ ↦
      ENNReal.ofReal (unifT1JointCoalescentDensity α x k hk s)) :=
    (hasLaw_unifT1_jointCoalescentTimes hM α hx hk).isProbabilityMeasure_iff.mp inferInstance
  have hlint : ∫⁻ s : Fin k → ℝ,
      ENNReal.ofReal (unifT1JointCoalescentDensity α x k hk s) = 1 := by
    simpa [withDensity_apply _ MeasurableSet.univ] using hprob.measure_univ
  have hind : (orderedAntiPos k).indicator (unifT1JointCoalescentDensity α x k hk) =
      unifT1JointCoalescentDensity α x k hk := by
    ext s
    by_cases hs : s ∈ orderedAntiPos k
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs, unifT1JointCoalescentDensity_of_notMem α x hk hs]
  rw [← integral_indicator (measurableSet_orderedAntiPos k), hind,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun s ↦ unifT1JointCoalescentDensity_nonneg α hx.le hk s)
      (measurable_unifT1JointCoalescentDensity α x hk).aestronglyMeasurable,
    hlint, ENNReal.toReal_one]

/-! ### Joint Density Factorization, Derivative Representation, and Inequality Witness -/

/-- Conditional factorization of the joint coalescent density under an improper uniform prior on
$T_1$: for $k \ge 2$ and $s \in \mathrm{orderedAntiPos}\,k$,
$$f_{T_1, \ldots, T_k \mid X(T_1) = x}^{\mathrm{unif}\,T_1}(s_1, \ldots, s_k) =
f_{T_1 \mid X(T_1) = x}^{\mathrm{unif}\,T_1}(s_1)\,
f_{T_2, \ldots, T_k \mid T_1 = s_1, X(s_1) = x}(s_2, \ldots, s_k).$$ -/
theorem unifT1JointCoalescentDensity_eq_posterior_mul_singleFounder (α x : ℝ) {k : ℕ} (hk : 2 ≤ k)
    {s : Fin k → ℝ} (hs : s ∈ orderedAntiPos k) :
    unifT1JointCoalescentDensity α x k (by omega) s =
      unifT1PosteriorDensity α x (s ⟨0, by omega⟩) *
        singleFounderJointCoalescentDensity α (s ⟨0, by omega⟩) x k hk
          (fun j : Fin (k - 1) ↦ s ⟨j.1 + 1, by omega⟩) := by
  have hmem := mem_orderedAntiPos_iff.mp hs
  have hs0_pos : 0 < s ⟨0, by omega⟩ := hmem.1 ⟨0, by omega⟩
  let tail : Fin (k - 1) → ℝ := fun j ↦ s ⟨j.1 + 1, by omega⟩
  have htail_mem : tail ∈ orderedAntiInterval (s ⟨0, by omega⟩) (k - 1) := by
    refine mem_orderedAntiInterval_iff.mpr ⟨fun j ↦ ⟨hmem.1 ⟨j.1 + 1, by omega⟩, ?_⟩,
      fun a b hab ↦ ?_⟩
    · exact hmem.2 (show (⟨0, by omega⟩ : Fin k) < ⟨j.1 + 1, by omega⟩ from by
        change (0 : ℕ) < j.1 + 1; omega)
    · exact hmem.2 (show (⟨a.1 + 1, by omega⟩ : Fin k) < ⟨b.1 + 1, by omega⟩ from by
        change a.1 + 1 < b.1 + 1; exact Nat.add_lt_add_right hab 1)
  rw [unifT1JointCoalescentDensity_of_mem α x (by omega) hs,
    unifT1PosteriorDensity_of_pos α x hs0_pos,
    singleFounderJointCoalescentDensity_of_mem α (s ⟨0, by omega⟩) x hk htail_mem]
  have hprod_split :
      (∏ j : Fin k, x * fellerMu |α| (s j) / (2 * fellerBeta |α| (s j))) =
        (x * fellerMu |α| (s ⟨0, by omega⟩) / (2 * fellerBeta |α| (s ⟨0, by omega⟩))) *
          ∏ j : Fin (k - 1), x * fellerMu |α| (tail j) / (2 * fellerBeta |α| (tail j)) := by
    let s' : Fin ((k - 1) + 1) → ℝ := fun i ↦ s ⟨i.1, by omega⟩
    have hs'_prod : (∏ j : Fin k, x * fellerMu |α| (s j) / (2 * fellerBeta |α| (s j))) =
        ∏ i : Fin ((k - 1) + 1), x * fellerMu |α| (s' i) / (2 * fellerBeta |α| (s' i)) :=
      Finset.prod_equiv (Fin.castOrderIso (by omega : k = (k - 1) + 1)).toEquiv
        (fun _ ↦ by simp) (fun i _ ↦ rfl)
    rw [hs'_prod, Fin.prod_univ_succ]
    rfl
  have hlast : tail ⟨k - 2, by omega⟩ = s ⟨k - 1, by omega⟩ := by
    dsimp only [tail]; congr 1; ext; simp; omega
  rw [hprod_split, hlast, singleFounderEta_def]
  have hexp : Real.exp (-x / fellerBeta |α| (s ⟨0, by omega⟩)) *
      Real.exp (-(x * ((fellerBeta |α| (s ⟨k - 1, by omega⟩))⁻¹ -
        (fellerBeta |α| (s ⟨0, by omega⟩))⁻¹))) =
      Real.exp (-x / fellerBeta |α| (s ⟨k - 1, by omega⟩)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    ((x * fellerMu |α| (s ⟨0, by omega⟩) / (2 * fellerBeta |α| (s ⟨0, by omega⟩))) *
        ∏ j : Fin (k - 1), x * fellerMu |α| (tail j) / (2 * fellerBeta |α| (tail j))) *
        Real.exp (-x / fellerBeta |α| (s ⟨k - 1, by omega⟩))
      = (x / 2 * (fellerMu |α| (s ⟨0, by omega⟩) / fellerBeta |α| (s ⟨0, by omega⟩)) *
          ∏ j : Fin (k - 1), x * fellerMu |α| (tail j) / (2 * fellerBeta |α| (tail j))) *
          (Real.exp (-x / fellerBeta |α| (s ⟨0, by omega⟩)) *
            Real.exp (-(x * ((fellerBeta |α| (s ⟨k - 1, by omega⟩))⁻¹ -
              (fellerBeta |α| (s ⟨0, by omega⟩))⁻¹)))) := by rw [hexp]; ring
    _ = _ := by ring

/-- Derivative factorization of `unifT1JointCoalescentDensity`: for $k \ge 1$ and
$s \in \mathrm{orderedAntiPos}\,k$,
$$f_{T_1, \ldots, T_k \mid X(T_1) = x}^{\mathrm{unif}\,T_1}(s_1, \ldots, s_k) =
\left(\prod_{j = 1}^k \frac{d}{ds_j}\left(-\frac{x}{\beta(s_j; |\alpha|)}\right)\right)
e^{-x / \beta(s_k; |\alpha|)}.$$ -/
theorem unifT1JointCoalescentDensity_hasDeriv_factor (α x : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {s : Fin k → ℝ} (hs : s ∈ orderedAntiPos k) :
    unifT1JointCoalescentDensity α x k hk s =
      (∏ j : Fin k, deriv (fun u ↦ -(x / fellerBeta |α| u)) (s j)) *
        Real.exp (-x / fellerBeta |α| (s ⟨k - 1, by omega⟩)) := by
  have hmem := (mem_orderedAntiPos_iff.mp hs).1
  rw [unifT1JointCoalescentDensity_of_mem α x hk hs]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h1 : HasDerivAt (fun u ↦ -(x * (fellerBeta |α| u)⁻¹))
      (-(x * -(fellerMu |α| (s j) / (2 * fellerBeta |α| (s j))))) (s j) :=
    ((hasDerivAt_inv_fellerBeta |α| (hmem j)).const_mul x).neg
  have hfun : (fun u ↦ -(x * (fellerBeta |α| u)⁻¹)) = fun u ↦ -(x / fellerBeta |α| u) := by
    ext u; rw [div_eq_mul_inv]
  rw [hfun] at h1
  rw [h1.deriv]
  ring

/-- At $\alpha = 0$, $x = 1$, $k = 1$, and $s_1 = 2$, the product
$\left(\frac{d}{ds_1} e^{-1 / \beta(s_1; 0)}\right)\big|_{s_1 = 2} \cdot e^{-1 / \beta(2; 0)}
= \frac{1}{2} e^{-2}$ is strictly smaller than the joint coalescent density
$f_{T_1 \mid X(T_1) = 1}^{\mathrm{unif}\,T_1}(2) = \frac{1}{2} e^{-1}$. -/
theorem unifT1JointCoalescentDensity_printed_line770_counterexample :
    let s : Fin 1 → ℝ := fun _ ↦ 2
    s ∈ orderedAntiPos 1 ∧
      (∏ j : Fin 1, deriv (fun u ↦ Real.exp (-1 / fellerBeta |(0 : ℝ)| u)) (s j)) *
          Real.exp (-1 / fellerBeta |(0 : ℝ)| (s ⟨0, by omega⟩)) <
        unifT1JointCoalescentDensity 0 1 1 le_rfl s := by
  intro s
  have hs : s ∈ orderedAntiPos 1 :=
    mem_orderedAntiPos_iff.mpr ⟨fun _ ↦ by norm_num, fun (a b : Fin 1) hab ↦
      (lt_irrefl _ (by omega : (a : ℕ) < (a : ℕ))).elim⟩
  refine ⟨hs, ?_⟩
  have hderiv : deriv (fun u ↦ Real.exp (-1 / fellerBeta |(0 : ℝ)| u)) 2 =
      (1 / 2 : ℝ) * Real.exp (-1) := by
    have h := (hasDerivAt_exp_neg_div_fellerBeta |(0 : ℝ)| (x := (1 : ℝ)) (t := (2 : ℝ))
      (by norm_num)).deriv
    simpa [abs_zero, fellerMu_zero_left, fellerBeta_zero_left] using h
  rw [Fin.prod_univ_one, hderiv, unifT1JointCoalescentDensity_of_mem 0 1 le_rfl hs,
    Fin.prod_univ_one]
  simp only [abs_zero, fellerMu_zero_left, fellerBeta_zero_left, s]
  norm_num
  have hexp_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  nlinarith

/-! ### Index-Shift Correspondence ($k \mapsto k + 1$) With the $T_1 \to \infty$ Laws -/

/-- Index-shift identity for ancestor counts: for all $\alpha, x, s \in \mathbb{R}$ and
$k \in \mathbb{N}$,
$$\mathbb{P}^{\mathrm{unif}\,T_1}(A_\infty(s) = k \mid X(T_1) = x) =
\mathbb{P}(M_\infty(s; x) = k + 1).$$ -/
theorem unifT1AncestorProb_eq_infT1_succ (α x s : ℝ) (k : ℕ) :
    unifT1AncestorProb α x s k = infT1AncestorProb α x s (k + 1) := by
  rw [unifT1AncestorProb_def, infT1AncestorProb_of_pos α x s (Nat.succ_le_succ (Nat.zero_le k)),
    Nat.succ_sub_one]

/-- Measure-level index-shift identity: pushing `unifT1AncestorMeasure α x s` forward by `· + 1`
recovers `infT1AncestorMeasure α x s`. -/
theorem unifT1AncestorMeasure_eq_infT1_map (α x s : ℝ) :
    (unifT1AncestorMeasure α x s).map (· + 1) = infT1AncestorMeasure α x s := by
  rw [unifT1AncestorMeasure_def, infT1AncestorMeasure_def]

/-- Index-shift identity for marginal coalescent densities: for all $\alpha, x \in \mathbb{R}$,
$k \ge 1$, and $s \in \mathbb{R}$,
$$f_{T_k \mid X(T_1) = x}^{\mathrm{unif}\,T_1}(s) = f_{T_{k + 1}}^{\mathrm{inf}\,T_1}(s; x).$$ -/
theorem unifT1CoalescentDensity_eq_infT1_succ (α x : ℝ) {k : ℕ} (hk : 1 ≤ k) (s : ℝ) :
    unifT1CoalescentDensity α x k s = infT1CoalescentDensity α x (k + 1) s := by
  rw [unifT1CoalescentDensity_def, infT1CoalescentDensity_def]
  have hk1 : 2 ≤ k + 1 := by omega
  simp only [hk, true_and, hk1, show k + 1 - 2 = k - 1 by omega]

/-- Index-shift identity for joint coalescent densities: for all $\alpha, x \in \mathbb{R}$,
$k \ge 1$, and $s : \mathrm{Fin}\,k \to \mathbb{R}$,
$$f_{T_1, \ldots, T_k \mid X(T_1) = x}^{\mathrm{unif}\,T_1}(s_1, \ldots, s_k) =
f_{T_2, \ldots, T_{k + 1}}^{\mathrm{inf}\,T_1}(s_1, \ldots, s_k; x).$$ -/
theorem unifT1JointCoalescentDensity_eq_infT1_succ (α x : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (s : Fin k → ℝ) :
    unifT1JointCoalescentDensity α x k hk s =
      infT1JointCoalescentDensity α x (k + 1) (by omega)
        (fun j : Fin ((k + 1) - 1) ↦ s ⟨j.1, by omega⟩) := by
  rw [unifT1JointCoalescentDensity_def, infT1JointCoalescentDensity_def]
  have hmem : (fun j : Fin ((k + 1) - 1) ↦ s ⟨j.1, by omega⟩) ∈
      orderedAntiPos ((k + 1) - 1) ↔ s ∈ orderedAntiPos k := by
    simp only [mem_orderedAntiPos_iff]
    constructor
    · rintro ⟨hpos, hanti⟩
      refine ⟨fun i ↦ hpos ⟨i.1, by omega⟩, fun a b hab ↦ ?_⟩
      exact hanti (show (⟨a.1, by omega⟩ : Fin ((k + 1) - 1)) < ⟨b.1, by omega⟩ from hab)
    · rintro ⟨hpos, hanti⟩
      refine ⟨fun i ↦ hpos ⟨i.1, by omega⟩, fun a b hab ↦ ?_⟩
      exact hanti (show (⟨a.1, by omega⟩ : Fin k) < ⟨b.1, by omega⟩ from hab)
  by_cases hs : s ∈ orderedAntiPos k
  · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hmem.mpr hs)]
    refine congrArg₂ (· * ·) ?_ ?_
    · exact Finset.prod_equiv (Fin.castOrderIso (by omega : k = (k + 1) - 1)).toEquiv
        (fun _ ↦ by simp) (fun i _ ↦ rfl)
    · rfl
  · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (hmem.not.mpr hs)]

end Papers.arxiv_2504_19428

end
