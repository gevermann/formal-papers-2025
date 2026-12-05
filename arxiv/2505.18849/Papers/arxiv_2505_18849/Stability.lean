module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Aly Bouke, "Fractal Attractors in
   Random Nonlinear Iterated Function Systems: Existence, Stability, and Dimensional
   Properties", arXiv:2505.18849 (v1), https://arxiv.org/abs/2505.18849v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2505_18849.InvariantMeasure

import PaperLib.Dynamics.IteratedFunctionSystem.RandomIteration

/-!
# Trajectory Law Evolution and Weak Convergence Stability

This module formalizes Section 3.2 of Mohamed Aly Bouke,
*Fractal Attractors in Random Nonlinear Iterated Function Systems: Existence, Stability, and
Dimensional Properties* (`arXiv:2505.18849v1`), establishing:

1. **Trajectory law evolution (`RNIFS.orbitLaw_eq_iterate_hutchinsonOp`)**: For an i.i.d. symbol
   sequence $\omega \sim \mathbb{P}^{\otimes \mathbb{N}}$ and any initial point $x_0 \in X$,
   the marginal law of the RNIFS trajectory $x_{n+1} = f_{\omega_n}(x_n)$ at step $n$ equals the
   $n$-th iterate $W^n(\delta_{x_0})$ of the Hutchinson operator.
2. **Weak convergence under average contractivity
   (`RNIFS.tendsto_orbitLaw_of_contractiveOnAverage`)**:
   Under branchwise or average contractivity ($\sum_{i \in \iota} p_i s_i < 1$),
   $\mathrm{Law}(x_n) \xrightarrow{w} \mu^*$ as $n \to \infty$ in `ProbabilityMeasure X` for
   every $x_0 \in X$.
3. **Differential Mean Value Theorem bridge and sharp repaired Theorem 2**:
   As documented in `README.md#formalization-notes` and proved by counterexample in
   `Errata.lean`, the pointwise-in-$x$ condition
   $\sup_{x \in X} \mathbb{E}[\log \|Df_\omega(x)\|] < 0$ does not by itself imply uniqueness of
   $\mu^*$ or initial-state-independent weak convergence. Strengthening the hypothesis to the
   uniform derivative-norm bound $\|Df_i(x)\| \le L_i$ ($L_i > 0$) on a nonempty compact convex
   set $s \subseteq E$ with $\sum_{i \in \iota} p_i \log L_i < 0$ yields an exponent
   $\alpha \in (0, 1]$ with $\sum_{i \in \iota} p_i L_i^\alpha < 1$, uniqueness of $\mu^*$, and
   weak convergence $\mathrm{Law}(x_n) \xrightarrow{w} \mu^*$ for every $x_0 \in s$.

## Main declarations

- `Papers.arxiv_2505_18849.RNIFS.orbitLaw`: marginal probability law $\mathrm{Law}(x_n)$ of the
  RNIFS trajectory starting from $x_0$.
- `Papers.arxiv_2505_18849.RNIFS.orbitLaw_eq_iterate_hutchinsonOp`: identity
  $\mathrm{Law}(x_n) = W^n(\delta_{x_0})$.
- `Papers.arxiv_2505_18849.RNIFS.tendsto_orbitLaw_of_contractiveOnAverage`,
  `Papers.arxiv_2505_18849.RNIFS.tendsto_orbitLaw_of_contractive`: weak convergence
  $\mathrm{Law}(x_n) \xrightarrow{w} \mu^*$ under average and branchwise contractivity.
- `Papers.arxiv_2505_18849.exists_alpha_sum_rpow_lt_one_of_log_sum_lt_zero`: existence of a
  fractional contraction exponent $\alpha \in (0, 1]$ when $\sum p_i \log L_i < 0$.
- `Papers.arxiv_2505_18849.tendsto_orbitLaw_of_deriv_contractive`: sharp repaired version of
  Theorem 2.

## Source correspondence

- `subsec:stability_measure`, `eq:rnifs_orbit`: `RNIFS.orbitLaw`,
  `RNIFS.orbitLaw_eq_iterate_hutchinsonOp`.
- `thm:stability` (repaired): `RNIFS.tendsto_orbitLaw_of_contractiveOnAverage`,
  `tendsto_orbitLaw_of_deriv_contractive`.

## Formalization Notes

- `thm:stability` (`arXiv:2505.18849v1`, Section 3.2): requires uniform-in-$x$ Lipschitz/derivative
  bounds $\sum_i p_i \log L_i < 0$ (or $\sum_i p_i L_i < 1$) rather than pointwise-in-$x$
  $\sum_i p_i \log \|Df_i(x)\| < 0$; see `README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2505_18849

section PrefixReversal

private def revWindowIndex (k j : ℕ) : ℕ :=
  if j ≤ k then k - j else j

private lemma revWindowIndex_involutive (k : ℕ) : Function.Involutive (revWindowIndex k) := by
  intro j
  unfold revWindowIndex
  split_ifs with h1 h2
  · omega
  · omega
  · rfl

private def revWindow {ι : Type*} (k : ℕ) (ω : ℕ → ι) : ℕ → ι :=
  fun j ↦ ω (revWindowIndex k j)

private lemma measurable_revWindow {ι : Type*} [MeasurableSpace ι] (k : ℕ) :
    Measurable (revWindow (ι := ι) k) :=
  measurable_pi_iff.2 fun j ↦ measurable_pi_apply (revWindowIndex k j)

private lemma measurePreserving_revWindow {ι : Type*} [MeasurableSpace ι]
    (μ : Measure ι) [IsProbabilityMeasure μ] (k : ℕ) :
    MeasurePreserving (revWindow (ι := ι) k)
      (Measure.infinitePi (fun _ : ℕ ↦ μ))
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
  refine ⟨measurable_revWindow k, ?_⟩
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ μ) fun s t ht ↦ ?_
  rw [Measure.map_apply (measurable_revWindow k)
    (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
  let σ : ℕ ↪ ℕ := ⟨revWindowIndex k, (revWindowIndex_involutive k).injective⟩
  have hpre : (revWindow (ι := ι) k) ⁻¹' Set.pi s t =
      Set.pi (s.map σ) (fun j ↦ t (revWindowIndex k j)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map, revWindow, σ,
      Function.Embedding.coeFn_mk]
    constructor
    · intro h j ⟨i, hi, hij⟩
      subst hij
      rw [revWindowIndex_involutive k i]
      exact h i hi
    · intro h i hi
      have h' := h (revWindowIndex k i) ⟨i, hi, rfl⟩
      rwa [revWindowIndex_involutive k i] at h'
  rw [hpre, Measure.infinitePi_pi _ (fun j hj ↦ by
    rcases Finset.mem_map.1 hj with ⟨i, hi, rfl⟩
    dsimp [σ]
    rw [revWindowIndex_involutive k i]
    exact ht i)]
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [σ, Function.Embedding.coeFn_mk, revWindowIndex_involutive k i]

end PrefixReversal

namespace RNIFS

section TrajectoryLaw

variable {ι : Type*} [Fintype ι] {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
private lemma orbit_succ_eq_iifsCylinderPrefix_revWindow (sys : RNIFS ι X) (ω : ℕ → ι)
    (x₀ : X) (k : ℕ) :
    sys.orbit ω x₀ (k + 1) =
      Dynamics.iifsCylinderPrefix sys.maps (revWindow k ω) k x₀ := by
  have hgen : ∀ (m : ℕ) (x : X), m ≤ k →
      Dynamics.iifsCylinderPrefix sys.maps (revWindow k ω) m x =
        sys.orbit (fun r ↦ ω (k - m + r)) x (m + 1) := by
    intro m
    induction m with
    | zero =>
      intro x hj
      simp [Dynamics.iifsCylinderPrefix_zero, revWindow, revWindowIndex, hj]
    | succ m ih =>
      intro x hm
      rw [Dynamics.iifsCylinderPrefix_succ,
        ih (sys.maps (revWindow k ω (m + 1)) x) (Nat.le_of_succ_le hm)]
      have h0 : revWindow k ω (m + 1) = ω (k - (m + 1)) := by
        simp [revWindow, revWindowIndex, hm]
      rw [h0]
      have hshift : ∀ r : ℕ, r ≤ m + 1 →
          sys.orbit (fun n ↦ ω (k - m + n)) (sys.maps (ω (k - (m + 1))) x) r =
            sys.orbit (fun n ↦ ω (k - (m + 1) + n)) x (r + 1) := by
        intro r
        induction r with
        | zero =>
          intro _
          simp only [orbit_zero, orbit_succ, add_zero]
        | succ r ihr =>
          intro hr
          rw [orbit_succ, ihr (Nat.le_of_succ_le hr),
            orbit_succ (n := r + 1)]
          congr 2
          omega
      exact hshift (m + 1) le_rfl
  have h0 := hgen k x₀ le_rfl
  simp only [Nat.sub_self, zero_add] at h0
  exact h0.symm

/-- Measurability of $\omega \mapsto x_n(\omega, x_0)$ when $\iota$ carries the discrete
measurable structure. -/
theorem measurable_orbit [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [BorelSpace ι] (sys : RNIFS ι X) (x₀ : X) (n : ℕ) :
    Measurable (fun ω : ℕ → ι ↦ sys.orbit ω x₀ n) :=
  ((sys.continuous_orbit n).comp (continuous_id.prodMk continuous_const)).measurable

/-- The marginal probability distribution $\mathrm{Law}(x_n) \in \mathcal{P}(X)$ of the RNIFS
trajectory starting from $x_0 \in X$ at step $n \in \mathbb{N}$. -/
noncomputable def orbitLaw [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [BorelSpace ι] (sys : RNIFS ι X) (x₀ : X) (n : ℕ) :
    ProbabilityMeasure X :=
  ⟨sys.pathMeasure.map (fun ω : ℕ → ι ↦ sys.orbit ω x₀ n),
    (Measure.isProbabilityMeasure_map_iff (sys.measurable_orbit x₀ n).aemeasurable).2
      inferInstance⟩

/-- Definitional equality for `RNIFS.orbitLaw`. -/
lemma orbitLaw_def [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [BorelSpace ι] (sys : RNIFS ι X) (x₀ : X) (n : ℕ) :
    (sys.orbitLaw x₀ n : Measure X) =
      sys.pathMeasure.map (fun ω : ℕ → ι ↦ sys.orbit ω x₀ n) := rfl

/-- Underlying measure of `RNIFS.orbitLaw`. -/
@[simp, grind =]
lemma coe_orbitLaw [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [BorelSpace ι] (sys : RNIFS ι X) (x₀ : X) (n : ℕ) :
    (sys.orbitLaw x₀ n : Measure X) =
      sys.pathMeasure.map (fun ω : ℕ → ι ↦ sys.orbit ω x₀ n) := rfl

/-- At $n = 0$, the trajectory distribution is the Dirac mass $\delta_{x_0}$. -/
@[simp, grind =]
theorem orbitLaw_zero [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [BorelSpace ι] (sys : RNIFS ι X) (x₀ : X) :
    sys.orbitLaw x₀ 0 = MeasureTheory.diracProba x₀ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_orbitLaw]
  simp only [orbit_zero, Measure.map_const, measure_univ, one_smul]
  rfl

variable [CompactSpace X]

/-- **Trajectory law evolution**: for every initial point $x_0 \in X$ and every time $n \in
\mathbb{N}$, the distribution $\mathrm{Law}(x_n)$ equals the $n$-th iterate $W^n(\delta_{x_0})$
of the Hutchinson operator. -/
theorem orbitLaw_eq_iterate_hutchinsonOp [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [BorelSpace ι] (sys : RNIFS ι X) (x₀ : X) (n : ℕ) :
    sys.orbitLaw x₀ n = (sys.hutchinsonOp)^[n] (MeasureTheory.diracProba x₀) := by
  cases n with
  | zero => simp
  | succ k =>
    refine tendsto_nhds_unique (l := (atTop : Filter ℕ))
      (tendsto_const_nhds (x := sys.orbitLaw x₀ (k + 1))) ?_
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    suffices h : ∫ x, f x ∂(sys.orbitLaw x₀ (k + 1) : Measure X) =
        ∫ x, f x ∂(((sys.hutchinsonOp)^[k + 1] (MeasureTheory.diracProba x₀) :
          ProbabilityMeasure X) : Measure X) by
      rw [h]
      exact tendsto_const_nhds
    have hmarkov : ∀ m : ℕ,
        (sys.hutchinsonOp)^[m] (MeasureTheory.diracProba x₀) =
          (Dynamics.iifsMarkovOp sys.maps sys.continuous_uncurry_maps.measurable
            sys.probMeasure)^[m] (MeasureTheory.diracProba x₀) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm,
          sys.hutchinsonOp_eq_iifsMarkovOp]
    rw [hmarkov (k + 1),
      Dynamics.integral_iterate_succ_iifsMarkovOp sys.continuous_uncurry_maps sys.probMeasure
        (MeasureTheory.diracProba x₀) f.continuous k]
    change ∫ x, f x ∂(sys.orbitLaw x₀ (k + 1) : Measure X) =
      ∫ x, (∫ ω, f (Dynamics.iifsCylinderPrefix sys.maps ω k x)
        ∂Measure.infinitePi fun _ : ℕ ↦ (sys.probMeasure : Measure ι)) ∂Measure.dirac x₀
    rw [integral_dirac]
    rw [coe_orbitLaw,
      integral_map (sys.measurable_orbit x₀ (k + 1)).aemeasurable
        f.continuous.measurable.aestronglyMeasurable]
    have hrev : ∀ ω : ℕ → ι, f (sys.orbit ω x₀ (k + 1)) =
        f (Dynamics.iifsCylinderPrefix sys.maps (revWindow k ω) k x₀) := fun ω ↦ by
      rw [sys.orbit_succ_eq_iifsCylinderPrefix_revWindow]
    simp_rw [hrev]
    have hmp := measurePreserving_revWindow (sys.probMeasure : Measure ι) k
    have hcont_cyl : Continuous (fun ω : ℕ → ι ↦
        f (Dynamics.iifsCylinderPrefix sys.maps ω k x₀)) :=
      f.continuous.comp ((Dynamics.continuous_iifsCylinderPrefix sys.continuous_uncurry_maps k).comp
        (continuous_id.prodMk continuous_const))
    have hmap_eq : sys.pathMeasure.map (revWindow k) = sys.pathMeasure := hmp.map_eq
    rw [← sys.pathMeasure_def]
    nth_rw 2 [← hmap_eq]
    rw [integral_map (measurable_revWindow k).aemeasurable
      hcont_cyl.measurable.aestronglyMeasurable]

/-- Weak convergence $\mathrm{Law}(x_n) \xrightarrow{w} \mu^*$ as $n \to \infty$ for every
initial state $x_0 \in X$ under average contractivity. -/
theorem tendsto_orbitLaw_of_contractiveOnAverage [Nonempty X] [TopologicalSpace ι]
    [DiscreteTopology ι] [MeasurableSpace ι] [BorelSpace ι] (sys : RNIFS ι X) {s : ι → ℝ}
    (hc : IsContractiveOnAverageRNIFSWith s sys) (x₀ : X) :
    Tendsto (sys.orbitLaw x₀) atTop (𝓝 (sys.invariantMeasure hc)) := by
  have heq : sys.orbitLaw x₀ =
      fun n : ℕ ↦ (sys.hutchinsonOp)^[n] (MeasureTheory.diracProba x₀) :=
    funext (sys.orbitLaw_eq_iterate_hutchinsonOp x₀)
  rw [heq]
  exact sys.tendsto_iterate_hutchinsonOp hc (MeasureTheory.diracProba x₀)

/-- Weak convergence $\mathrm{Law}(x_n) \xrightarrow{w} \mu^*$ as $n \to \infty$ for every
initial state $x_0 \in X$ under Assumption (A1) (`IsContractiveRNIFSWith s sys`). -/
theorem tendsto_orbitLaw_of_contractive [Nonempty X] [TopologicalSpace ι]
    [DiscreteTopology ι] [MeasurableSpace ι] [BorelSpace ι] (sys : RNIFS ι X) {s : ι → ℝ}
    (hc : IsContractiveRNIFSWith s sys) (x₀ : X) :
    Tendsto (sys.orbitLaw x₀) atTop
      (𝓝 (sys.invariantMeasure hc.isContractiveOnAverage)) :=
  sys.tendsto_orbitLaw_of_contractiveOnAverage hc.isContractiveOnAverage x₀

end TrajectoryLaw

end RNIFS

section RepairedStability

/-- If $\sum_{i \in \iota} p_i = 1$, $L_i > 0$, and $\sum_{i \in \iota} p_i \log L_i < 0$,
then there exists a fractional exponent $\alpha \in (0, 1]$ such that
$\sum_{i \in \iota} p_i L_i^\alpha < 1$. -/
theorem exists_alpha_sum_rpow_lt_one_of_log_sum_lt_zero {ι : Type*} [Fintype ι]
    {p L : ι → ℝ} (hpsum : ∑ i : ι, p i = 1)
    (hL : ∀ i : ι, 0 < L i) (hlog : ∑ i : ι, p i * Real.log (L i) < 0) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∑ i : ι, p i * (L i) ^ α < 1 := by
  let g : ℝ → ℝ := fun α ↦ ∑ i : ι, p i * (L i) ^ α
  have hderiv : HasDerivAt g (∑ i : ι, p i * Real.log (L i)) 0 := by
    have hterm : ∀ i ∈ (Finset.univ : Finset ι),
        HasDerivAt (fun α : ℝ ↦ p i * (L i) ^ α) (p i * Real.log (L i)) 0 := by
      intro i _
      have hr : HasDerivAt (fun α : ℝ ↦ (L i) ^ α)
          (Real.log (L i) * 1 * (L i) ^ id (0 : ℝ)) 0 :=
        (hasDerivAt_id (0 : ℝ)).const_rpow (hL i)
      simpa [Real.rpow_zero, mul_comm] using hr.const_mul (p i)
    simpa [g] using HasDerivAt.fun_sum hterm
  have hlim : Tendsto (slope g 0) (𝓝[≠] 0)
      (𝓝 (∑ i : ι, p i * Real.log (L i))) :=
    hasDerivAt_iff_tendsto_slope.1 hderiv
  obtain ⟨δ, hδpos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.1 hlim
    (-(∑ i : ι, p i * Real.log (L i)) / 2) (by linarith)
  let α : ℝ := min 1 (δ / 2)
  have hα_pos : 0 < α := lt_min zero_lt_one (half_pos hδpos)
  have hα_le_one : α ≤ 1 := min_le_left 1 (δ / 2)
  have hα_lt_δ : dist α 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos]
    exact lt_of_le_of_lt (min_le_right 1 (δ / 2)) (half_lt_self hδpos)
  have hslope := hδ hα_pos.ne' hα_lt_δ
  rw [slope_def_field, sub_zero, Real.dist_eq, abs_lt] at hslope
  have hdiv : (g α - g 0) / α < (∑ i : ι, p i * Real.log (L i)) / 2 := by
    linarith [hslope.2]
  rw [div_lt_iff₀ hα_pos] at hdiv
  have hg0 : g 0 = 1 := by
    simp [g, Real.rpow_zero, hpsum]
  have hneg_rhs : (∑ i : ι, p i * Real.log (L i)) / 2 * α < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hlog zero_lt_two) hα_pos
  refine ⟨α, hα_pos, hα_le_one, ?_⟩
  linarith [hg0]

/-- Restricting a family of maps $f_i : E \to E$ leaving $s \subseteq E$ invariant to an RNIFS
on the subtype $s$. -/
def restrictRNIFS {ι : Type*} [Fintype ι] {E : Type*} [TopologicalSpace E]
    (f : ι → E → E) (p : ι → ℝ) (hf_cont : ∀ i : ι, Continuous (f i))
    (hp_pos : ∀ i : ι, 0 < p i) (hpsum : ∑ i : ι, p i = 1)
    {s : Set E} (hinv : ∀ (i : ι) (x : E), x ∈ s → f i x ∈ s) :
    RNIFS ι s where
  maps i x := ⟨f i x.1, hinv i x.1 x.2⟩
  weights := p
  continuous_maps i := ((hf_cont i).comp continuous_subtype_val).subtype_mk _
  weights_pos := hp_pos
  sum_weights := hpsum

@[simp]
lemma restrictRNIFS_weights {ι : Type*} [Fintype ι] {E : Type*} [TopologicalSpace E]
    (f : ι → E → E) (p : ι → ℝ) (hf_cont : ∀ i : ι, Continuous (f i))
    (hp_pos : ∀ i : ι, 0 < p i) (hpsum : ∑ i : ι, p i = 1)
    {s : Set E} (hinv : ∀ (i : ι) (x : E), x ∈ s → f i x ∈ s) :
    (restrictRNIFS f p hf_cont hp_pos hpsum hinv).weights = p := rfl

@[simp]
lemma restrictRNIFS_maps {ι : Type*} [Fintype ι] {E : Type*} [TopologicalSpace E]
    (f : ι → E → E) (p : ι → ℝ) (hf_cont : ∀ i : ι, Continuous (f i))
    (hp_pos : ∀ i : ι, 0 < p i) (hpsum : ∑ i : ι, p i = 1)
    {s : Set E} (hinv : ∀ (i : ι) (x : E), x ∈ s → f i x ∈ s) (i : ι) (x : s) :
    (restrictRNIFS f p hf_cont hp_pos hpsum hinv).maps i x = ⟨f i x.1, hinv i x.1 x.2⟩ := rfl

/-- **Repaired Theorem 2 (Uniform derivative-norm contractivity)**: On a nonempty compact convex
subset $s \subseteq E$, if each $f_i$ maps $s$ into $s$, is differentiable on $s$ with
$\|Df_i(x)\| \le L_i$, and $\sum_{i \in \iota} p_i L_i < 1$, then the induced RNIFS admits a unique
invariant probability measure $\mu^* \in \mathcal{P}(s)$ and $\mathrm{Law}(x_n) \xrightarrow{w}
\mu^*$ for every $x_0 \in s$. -/
theorem tendsto_orbitLaw_of_deriv_contractive {ι : Type*} [Fintype ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [BorelSpace ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {s : Set E} (hs_ne : s.Nonempty) (hs_comp : IsCompact s) (hs_conv : Convex ℝ s)
    {f : ι → E → E} {p L : ι → ℝ} (hf_cont : ∀ i : ι, Continuous (f i))
    (hp_pos : ∀ i : ι, 0 < p i) (hpsum : ∑ i : ι, p i = 1)
    (hinv : ∀ (i : ι) (x : E), x ∈ s → f i x ∈ s)
    (hf_diff : ∀ (i : ι) (x : E), x ∈ s → DifferentiableAt ℝ (f i) x)
    (hL_nonneg : ∀ i : ι, 0 ≤ L i)
    (hbound : ∀ (i : ι) (x : E), x ∈ s → ‖fderiv ℝ (f i) x‖ ≤ L i)
    (havg : ∑ i : ι, p i * L i < 1) :
    let sys := restrictRNIFS f p hf_cont hp_pos hpsum hinv
    have : CompactSpace s := isCompact_iff_compactSpace.1 hs_comp
    have : Nonempty s := hs_ne.to_subtype
    ∃! μStar : ProbabilityMeasure s,
      sys.IsInvariantMeasure μStar ∧
        ∀ x₀ : s, Tendsto (sys.orbitLaw x₀) atTop (𝓝 μStar) := by
  intro sys
  have : CompactSpace s := isCompact_iff_compactSpace.1 hs_comp
  have : Nonempty s := hs_ne.to_subtype
  have hLip : ∀ (i : ι) (x y : s),
      dist (sys.maps i x) (sys.maps i y) ≤ L i * dist x y := by
    intro i x y
    have hL_on : LipschitzOnWith ⟨L i, hL_nonneg i⟩ (f i) s :=
      hs_conv.lipschitzOnWith_of_nnNorm_fderiv_le (hf_diff i)
        (fun z hz ↦ Subtype.mk_le_mk.2 (hbound i z hz))
    exact hL_on.dist_le_mul x.1 x.2 y.1 y.2
  have hc : IsContractiveOnAverageRNIFSWith L sys := ⟨hL_nonneg, hLip, havg⟩
  refine ⟨sys.invariantMeasure hc,
    ⟨sys.isInvariantMeasure_invariantMeasure hc,
      fun x₀ ↦ sys.tendsto_orbitLaw_of_contractiveOnAverage hc x₀⟩, ?_⟩
  rintro μ ⟨hμ, _⟩
  exact sys.eq_invariantMeasure_of_hutchinsonOp_eq hc hμ

end RepairedStability

end Papers.arxiv_2505_18849
