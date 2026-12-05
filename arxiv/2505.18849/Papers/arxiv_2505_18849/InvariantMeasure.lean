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

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import Papers.arxiv_2505_18849.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Existence and Uniqueness of the Invariant Measure in the 1-Wasserstein Metric

This module formalizes Section 3.1 of Mohamed Aly Bouke,
*Fractal Attractors in Random Nonlinear Iterated Function Systems: Existence, Stability, and
Dimensional Properties* (`arXiv:2505.18849v1`), proving Theorem 1
via the exact Wasserstein contraction argument of the paper:

1. **Convexity / mixture inequality (`wassersteinEDist_one_hutchinsonOp_le`)**:
   $W_1(W(\mu_1), W(\mu_2)) \le \sum_{i \in \iota} p_i W_1(f_i \# \mu_1, f_i \# \mu_2)$.
2. **Lipschitz pushforward inequality (`wassersteinEDist_one_map_le`)**:
   $W_1(f_i \# \mu_1, f_i \# \mu_2) \le s_i W_1(\mu_1, \mu_2)$.
3. **Strict contraction on $(\mathcal{P}(X), W_1)$ (`contractingWith_wassersteinOp`)**:
   $W_1(W(\mu_1), W(\mu_2)) \le (\sum_{i \in \iota} p_i s_i) W_1(\mu_1, \mu_2)$ with
   $s = \sum_{i \in \iota} p_i s_i < 1$.
4. **Banach fixed point (`existsUnique_invariantMeasure_of_contractive`)**:
   Existence and uniqueness of $\mu^* \in \mathcal{P}(X)$ satisfying $W(\mu^*) = \mu^*$,
   geometric convergence $W_1(W^n(\mu_0), \mu^*) \le s^n W_1(\mu_0, \mu^*)$, weak convergence
   $W^n(\mu_0) \xrightarrow{w} \mu^*$, and self-covering invariance
   $\bigcup_{i \in \iota} f_i(\mathrm{supp}(\mu^*)) = \mathrm{supp}(\mu^*)$.

## Main declarations

- `Papers.arxiv_2505_18849.RNIFS.wassersteinEDist_one_hutchinsonOp_le`: mixture bound for $W_1$.
- `Papers.arxiv_2505_18849.RNIFS.wassersteinEDist_one_map_le`: pushforward Lipschitz bound.
- `Papers.arxiv_2505_18849.RNIFS.dist_wassersteinOp_le`,
  `Papers.arxiv_2505_18849.RNIFS.contractingWith_wassersteinOp`: strict $W_1$-contraction of $W$.
- `Papers.arxiv_2505_18849.RNIFS.invariantMeasure`,
  `Papers.arxiv_2505_18849.RNIFS.existsUnique_invariantMeasure_of_contractive`,
  `Papers.arxiv_2505_18849.RNIFS.existsUnique_invariantMeasure_of_contractiveOnAverage`:
  existence and uniqueness of the invariant measure $\mu^*$.
- `Papers.arxiv_2505_18849.RNIFS.tendsto_iterate_hutchinsonOp`: weak convergence of Hutchinson
  iterates to $\mu^*$.
- `Papers.arxiv_2505_18849.RNIFS.iUnion_image_attractor_eq`,
  `Papers.arxiv_2505_18849.RNIFS.attractor_eq_hutchinsonAttractor`: self-covering invariance and
  attractor identification for $\mathrm{supp}(\mu^*)$.

## Source correspondence

- `subsec:existence_measure`, `thm:invariant_measure`:
  `RNIFS.wassersteinEDist_one_hutchinsonOp_le`, `RNIFS.wassersteinEDist_one_map_le`,
  `RNIFS.dist_wassersteinOp_le`, `RNIFS.contractingWith_wassersteinOp`,
  `RNIFS.invariantMeasure`, `RNIFS.hutchinsonOp_invariantMeasure`,
  `RNIFS.eq_invariantMeasure_of_hutchinsonOp_eq`,
  `RNIFS.existsUnique_invariantMeasure_of_contractive`,
  `RNIFS.existsUnique_invariantMeasure_of_contractiveOnAverage`.
- `subsec:attractor`: `RNIFS.iUnion_image_attractor_eq`,
  `RNIFS.attractor_eq_hutchinsonAttractor`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_18849

namespace RNIFS

section WassersteinContraction

variable {ι : Type*} [Fintype ι] {X : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Step 1 of Theorem 1: convexity / mixture upper bound for the $1$-Wasserstein distance under
the Hutchinson operator,
$$W_1(W(\mu_1), W(\mu_2)) \le \sum_{i \in \iota} p_i \, W_1(f_i \# \mu_1, f_i \# \mu_2).$$ -/
theorem wassersteinEDist_one_hutchinsonOp_le (sys : RNIFS ι X) (μ₁ μ₂ : ProbabilityMeasure X) :
    wassersteinEDist 1 (sys.hutchinsonOp μ₁ : Measure X) (sys.hutchinsonOp μ₂ : Measure X) ≤
      ∑ i : ι, ENNReal.ofReal (sys.weights i) *
        wassersteinEDist 1 ((μ₁ : Measure X).map (sys.maps i))
          ((μ₂ : Measure X).map (sys.maps i)) := by
  have h := wassersteinEDist_finset_sum_smul_rpow_le
    (measurable_edist (α := X)) one_ne_zero ENNReal.one_ne_top
    Finset.univ (a := fun i : ι ↦ ENNReal.ofReal (sys.weights i))
    (fun _ _ ↦ ENNReal.ofReal_ne_top)
    (fun i : ι ↦ (μ₁ : Measure X).map (sys.maps i))
    (fun i : ι ↦ (μ₂ : Measure X).map (sys.maps i))
  simpa only [ENNReal.toReal_one, ENNReal.rpow_one, coe_hutchinsonOp] using h

/-- Step 2 of Theorem 1: for an $s_i$-Lipschitz branch map $f_i$ ($s_i \ge 0$),
$$W_1(f_i \# \mu_1, f_i \# \mu_2) \le s_i \, W_1(\mu_1, \mu_2).$$ -/
theorem wassersteinEDist_one_map_le (sys : RNIFS ι X) (i : ι) {sᵢ : ℝ} (hs₀ : 0 ≤ sᵢ)
    (hLip : ∀ x y : X, dist (sys.maps i x) (sys.maps i y) ≤ sᵢ * dist x y)
    (μ₁ μ₂ : ProbabilityMeasure X) :
    wassersteinEDist 1 ((μ₁ : Measure X).map (sys.maps i))
        ((μ₂ : Measure X).map (sys.maps i)) ≤
      ENNReal.ofReal sᵢ * wassersteinEDist 1 (μ₁ : Measure X) (μ₂ : Measure X) := by
  have hL : LipschitzWith ⟨sᵢ, hs₀⟩ (sys.maps i) := LipschitzWith.of_dist_le_mul hLip
  calc wassersteinEDist 1 ((μ₁ : Measure X).map (sys.maps i))
        ((μ₂ : Measure X).map (sys.maps i))
      ≤ ENNReal.ofNNReal ⟨sᵢ, hs₀⟩ *
          wassersteinEDist 1 (μ₁ : Measure X) (μ₂ : Measure X) :=
        wassersteinEDist_map_le_mul (p := 1) (measurable_edist (α := X))
          (sys.continuous_maps i).measurable hL (μ₁ : Measure X) (μ₂ : Measure X)
    _ = ENNReal.ofReal sᵢ * wassersteinEDist 1 (μ₁ : Measure X) (μ₂ : Measure X) := by
        rw [ENNReal.ofReal_eq_coe_nnreal hs₀]
        rfl

/-- Combined $1$-Wasserstein Lipschitz bound for `RNIFS.wassersteinOp`:
$$W_1(W(\mu_1), W(\mu_2)) \le \left(\sum_{i \in \iota} p_i s_i\right) W_1(\mu_1, \mu_2).$$ -/
theorem dist_wassersteinOp_le (sys : RNIFS ι X) {s : ι → ℝ} (hs₀ : ∀ i : ι, 0 ≤ s i)
    (hLip : ∀ (i : ι) (x y : X), dist (sys.maps i x) (sys.maps i y) ≤ s i * dist x y)
    (μ₁ μ₂ : WassersteinSpace 1 X) :
    dist (sys.wassersteinOp μ₁) (sys.wassersteinOp μ₂) ≤
      (∑ i : ι, sys.weights i * s i) * dist μ₁ μ₂ := by
  have hfin12 : wassersteinEDist 1
      ((μ₁ : ProbabilityMeasure X) : Measure X)
      ((μ₂ : ProbabilityMeasure X) : Measure X) ≠ ⊤ :=
    WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ₁ μ₂
  have hed : wassersteinEDist 1
      ((sys.wassersteinOp μ₁ : ProbabilityMeasure X) : Measure X)
      ((sys.wassersteinOp μ₂ : ProbabilityMeasure X) : Measure X) ≤
      ENNReal.ofReal (∑ i : ι, sys.weights i * s i) *
        wassersteinEDist 1 ((μ₁ : ProbabilityMeasure X) : Measure X)
          ((μ₂ : ProbabilityMeasure X) : Measure X) := by
    rw [coe_wassersteinOp, coe_wassersteinOp]
    calc wassersteinEDist 1 (sys.hutchinsonOp (μ₁ : ProbabilityMeasure X) : Measure X)
          (sys.hutchinsonOp (μ₂ : ProbabilityMeasure X) : Measure X)
        ≤ ∑ i : ι, ENNReal.ofReal (sys.weights i) *
            wassersteinEDist 1 (((μ₁ : ProbabilityMeasure X) : Measure X).map (sys.maps i))
              (((μ₂ : ProbabilityMeasure X) : Measure X).map (sys.maps i)) :=
          sys.wassersteinEDist_one_hutchinsonOp_le _ _
      _ ≤ ∑ i : ι, ENNReal.ofReal (sys.weights i) *
            (ENNReal.ofReal (s i) * wassersteinEDist 1
              ((μ₁ : ProbabilityMeasure X) : Measure X)
              ((μ₂ : ProbabilityMeasure X) : Measure X)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_right (sys.wassersteinEDist_one_map_le i (hs₀ i) (hLip i) _ _) _
      _ = (∑ i : ι, ENNReal.ofReal (sys.weights i) * ENNReal.ofReal (s i)) *
            wassersteinEDist 1 ((μ₁ : ProbabilityMeasure X) : Measure X)
              ((μ₂ : ProbabilityMeasure X) : Measure X) := by
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul]
      _ = ENNReal.ofReal (∑ i : ι, sys.weights i * s i) *
            wassersteinEDist 1 ((μ₁ : ProbabilityMeasure X) : Measure X)
              ((μ₂ : ProbabilityMeasure X) : Measure X) := by
          congr 1
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (sys.weights_nonneg i) (hs₀ i))]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ENNReal.ofReal_mul (sys.weights_nonneg i)]
  have hsum_nonneg : 0 ≤ ∑ i : ι, sys.weights i * s i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sys.weights_nonneg i) (hs₀ i)
  rw [WassersteinSpace.dist_def, WassersteinSpace.dist_def,
    ← ENNReal.toReal_ofReal hsum_nonneg, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin12) hed

/-- Under average contractivity $\sum_{i \in \iota} p_i s_i < 1$, `RNIFS.wassersteinOp` is a
strict contraction on `TauCeti.WassersteinSpace 1 X`. -/
theorem contractingWith_wassersteinOp_of_contractiveOnAverage (sys : RNIFS ι X) {s : ι → ℝ}
    (hc : IsContractiveOnAverageRNIFSWith s sys) :
    ContractingWith
      ⟨∑ i : ι, sys.weights i * s i,
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (sys.weights_nonneg i) (hc.1 i)⟩
      sys.wassersteinOp := by
  refine ⟨Subtype.mk_lt_mk.2 hc.2.2, LipschitzWith.of_dist_le_mul fun μ₁ μ₂ ↦ ?_⟩
  exact sys.dist_wassersteinOp_le hc.1 hc.2.1 μ₁ μ₂

/-- Under Assumption (A1) (`IsContractiveRNIFSWith s sys`), `RNIFS.wassersteinOp` is a strict
contraction on `TauCeti.WassersteinSpace 1 X` with contraction constant
$s = \sum_{i \in \iota} p_i s_i \in (0, 1)$. -/
theorem contractingWith_wassersteinOp (sys : RNIFS ι X) {s : ι → ℝ}
    (hc : IsContractiveRNIFSWith s sys) :
    ContractingWith
      ⟨∑ i : ι, sys.weights i * s i, hc.weighted_sum_bounds.1.le⟩
      sys.wassersteinOp :=
  sys.contractingWith_wassersteinOp_of_contractiveOnAverage hc.isContractiveOnAverage

/-- Iterates of `RNIFS.wassersteinOp` correspond to iterates of `RNIFS.hutchinsonOp`. -/
lemma iterate_wassersteinOp_equiv (sys : RNIFS ι X) (k : ℕ) (μ : ProbabilityMeasure X) :
    (sys.wassersteinOp)^[k] (Dynamics.equivWassersteinOneOfCompact X μ) =
      Dynamics.equivWassersteinOneOfCompact X ((sys.hutchinsonOp)^[k] μ) := by
  induction k generalizing μ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, wassersteinOp_equiv, ih]

section FixedPoint

variable [Nonempty X]

/-- The unique invariant measure $\mu^* \in \mathcal{P}(X)$ of an average-contractive RNIFS,
constructed as the Banach fixed point of `RNIFS.wassersteinOp` on
`TauCeti.WassersteinSpace 1 X`. -/
noncomputable def invariantMeasure (sys : RNIFS ι X) {s : ι → ℝ}
    (hc : IsContractiveOnAverageRNIFSWith s sys) : ProbabilityMeasure X :=
  have : Nonempty (WassersteinSpace 1 X) :=
    ⟨Dynamics.equivWassersteinOneOfCompact X (MeasureTheory.diracProba (Classical.arbitrary X))⟩
  WassersteinSpace.toProbabilityMeasure
    ((sys.contractingWith_wassersteinOp_of_contractiveOnAverage hc).fixedPoint sys.wassersteinOp)

/-- Definitional equality for `RNIFS.invariantMeasure`. -/
lemma invariantMeasure_def (sys : RNIFS ι X) {s : ι → ℝ}
    (hc : IsContractiveOnAverageRNIFSWith s sys) :
    have : Nonempty (WassersteinSpace 1 X) :=
      ⟨Dynamics.equivWassersteinOneOfCompact X (MeasureTheory.diracProba (Classical.arbitrary X))⟩
    sys.invariantMeasure hc = WassersteinSpace.toProbabilityMeasure
      ((sys.contractingWith_wassersteinOp_of_contractiveOnAverage hc).fixedPoint
        sys.wassersteinOp) := rfl

/-- `RNIFS.invariantMeasure` is a fixed point of the Hutchinson operator: $W(\mu^*) = \mu^*$. -/
@[simp, grind =]
theorem hutchinsonOp_invariantMeasure (sys : RNIFS ι X) {s : ι → ℝ}
    (hc : IsContractiveOnAverageRNIFSWith s sys) :
    sys.hutchinsonOp (sys.invariantMeasure hc) = sys.invariantMeasure hc := by
  have : Nonempty (WassersteinSpace 1 X) :=
    ⟨Dynamics.equivWassersteinOneOfCompact X (MeasureTheory.diracProba (Classical.arbitrary X))⟩
  have hfp :=
    (sys.contractingWith_wassersteinOp_of_contractiveOnAverage hc).fixedPoint_isFixedPt
  have hcoe := congrArg WassersteinSpace.toProbabilityMeasure hfp
  simpa only [invariantMeasure_def, coe_wassersteinOp] using hcoe

/-- `RNIFS.invariantMeasure` satisfies `RNIFS.IsInvariantMeasure`. -/
theorem isInvariantMeasure_invariantMeasure (sys : RNIFS ι X) {s : ι → ℝ}
    (hc : IsContractiveOnAverageRNIFSWith s sys) :
    sys.IsInvariantMeasure (sys.invariantMeasure hc) :=
  sys.hutchinsonOp_invariantMeasure hc

/-- Uniqueness of the invariant measure: any fixed point of $W$ coincides with
`RNIFS.invariantMeasure`. -/
theorem eq_invariantMeasure_of_hutchinsonOp_eq (sys : RNIFS ι X) {s : ι → ℝ}
    (hc : IsContractiveOnAverageRNIFSWith s sys) {μ : ProbabilityMeasure X}
    (hμ : sys.hutchinsonOp μ = μ) :
    μ = sys.invariantMeasure hc := by
  have : Nonempty (WassersteinSpace 1 X) :=
    ⟨Dynamics.equivWassersteinOneOfCompact X (MeasureTheory.diracProba (Classical.arbitrary X))⟩
  let μW : WassersteinSpace 1 X := Dynamics.equivWassersteinOneOfCompact X μ
  have hfp : Function.IsFixedPt sys.wassersteinOp μW := by
    rw [Function.IsFixedPt, wassersteinOp_equiv, hμ]
  have heq :=
    (sys.contractingWith_wassersteinOp_of_contractiveOnAverage hc).fixedPoint_unique hfp
  have hcoe := congrArg WassersteinSpace.toProbabilityMeasure heq
  simpa only [μW, Dynamics.coe_equivWassersteinOneOfCompact, invariantMeasure_def] using hcoe

/-- Existence and uniqueness of the invariant measure $\mu^* \in \mathcal{P}(X)$ for an
average-contractive RNIFS on a nonempty compact metric space. -/
theorem existsUnique_invariantMeasure_of_contractiveOnAverage (sys : RNIFS ι X) {s : ι → ℝ}
    (hc : IsContractiveOnAverageRNIFSWith s sys) :
    ∃! μ : ProbabilityMeasure X, sys.hutchinsonOp μ = μ :=
  ⟨sys.invariantMeasure hc, sys.hutchinsonOp_invariantMeasure hc,
    fun _ hμ ↦ sys.eq_invariantMeasure_of_hutchinsonOp_eq hc hμ⟩

/-- **Theorem 1**: For a contractive RNIFS
(`IsContractiveRNIFS sys`) on a nonempty compact metric space $(X, d)$, there exists a unique
invariant probability measure $\mu^* \in \mathcal{P}(X)$ satisfying $W(\mu^*) = \mu^*$. -/
theorem existsUnique_invariantMeasure_of_contractive (sys : RNIFS ι X)
    (hc : IsContractiveRNIFS sys) :
    ∃! μ : ProbabilityMeasure X, sys.hutchinsonOp μ = μ := by
  obtain ⟨s, hs⟩ := hc
  exact sys.existsUnique_invariantMeasure_of_contractiveOnAverage hs.isContractiveOnAverage

/-- Geometric $W_1$-convergence of Hutchinson iterates toward `RNIFS.invariantMeasure`:
$$W_1(W^k(\mu_0), \mu^*) \le \left(\sum_{i \in \iota} p_i s_i\right)^k W_1(\mu_0, \mu^*).$$ -/
theorem dist_iterate_wassersteinOp_le (sys : RNIFS ι X) {s : ι → ℝ}
    (hc : IsContractiveOnAverageRNIFSWith s sys) (μ₀ : WassersteinSpace 1 X) (k : ℕ) :
    dist ((sys.wassersteinOp)^[k] μ₀)
        (Dynamics.equivWassersteinOneOfCompact X (sys.invariantMeasure hc)) ≤
      (∑ i : ι, sys.weights i * s i) ^ k *
        dist μ₀ (Dynamics.equivWassersteinOneOfCompact X (sys.invariantMeasure hc)) := by
  set μStarW : WassersteinSpace 1 X :=
    Dynamics.equivWassersteinOneOfCompact X (sys.invariantMeasure hc)
  have hfix : sys.wassersteinOp μStarW = μStarW := by
    rw [wassersteinOp_equiv, sys.hutchinsonOp_invariantMeasure hc]
  have hsum_nonneg : 0 ≤ ∑ i : ι, sys.weights i * s i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sys.weights_nonneg i) (hc.1 i)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    nth_rw 1 [← hfix]
    calc dist (sys.wassersteinOp ((sys.wassersteinOp)^[k] μ₀)) (sys.wassersteinOp μStarW)
        ≤ (∑ i : ι, sys.weights i * s i) * dist ((sys.wassersteinOp)^[k] μ₀) μStarW :=
          sys.dist_wassersteinOp_le hc.1 hc.2.1 _ _
      _ ≤ (∑ i : ι, sys.weights i * s i) *
            ((∑ i : ι, sys.weights i * s i) ^ k * dist μ₀ μStarW) :=
          mul_le_mul_of_nonneg_left ih hsum_nonneg
      _ = (∑ i : ι, sys.weights i * s i) ^ (k + 1) * dist μ₀ μStarW := by ring

/-- Weak convergence $W^k(\mu_0) \xrightarrow{w} \mu^*$ in `MeasureTheory.ProbabilityMeasure X`
for every initial probability measure $\mu_0$. -/
theorem tendsto_iterate_hutchinsonOp (sys : RNIFS ι X) {s : ι → ℝ}
    (hc : IsContractiveOnAverageRNIFSWith s sys) (μ₀ : ProbabilityMeasure X) :
    Tendsto (fun k : ℕ ↦ (sys.hutchinsonOp)^[k] μ₀) atTop
      (𝓝 (sys.invariantMeasure hc)) := by
  have : Nonempty (WassersteinSpace 1 X) :=
    ⟨Dynamics.equivWassersteinOneOfCompact X (MeasureTheory.diracProba (Classical.arbitrary X))⟩
  have hcw := sys.contractingWith_wassersteinOp_of_contractiveOnAverage hc
  have htend : Tendsto
      (fun k : ℕ ↦ (sys.wassersteinOp)^[k] (Dynamics.equivWassersteinOneOfCompact X μ₀))
      atTop (𝓝 (hcw.fixedPoint sys.wassersteinOp)) :=
    hcw.tendsto_iterate_fixedPoint (Dynamics.equivWassersteinOneOfCompact X μ₀)
  have hcont : Continuous (Dynamics.equivWassersteinOneOfCompact X).symm :=
    Dynamics.continuous_symm_equivWassersteinOneOfCompact
  have hcomp := (hcont.tendsto _).comp htend
  have heq : (fun k : ℕ ↦ (Dynamics.equivWassersteinOneOfCompact X).symm
      ((sys.wassersteinOp)^[k] (Dynamics.equivWassersteinOneOfCompact X μ₀))) =
      fun k : ℕ ↦ (sys.hutchinsonOp)^[k] μ₀ := by
    ext k
    rw [iterate_wassersteinOp_equiv, Equiv.symm_apply_apply]
  have hlim : (Dynamics.equivWassersteinOneOfCompact X).symm
      (hcw.fixedPoint sys.wassersteinOp) = sys.invariantMeasure hc := by
    rw [invariantMeasure_def, Dynamics.equivWassersteinOneOfCompact_symm_apply]
  rwa [Function.comp_def, heq, hlim] at hcomp

end FixedPoint

section AttractorInvariance

/-- Self-covering invariance of the statistical attractor $\mathrm{supp}(\mu^*)$ for any
invariant measure $\mu^*$ of an RNIFS on a compact metric space:
$$\bigcup_{i \in \iota} f_i(\mathrm{supp}(\mu^*)) = \mathrm{supp}(\mu^*).$$ -/
theorem iUnion_image_attractor_eq (sys : RNIFS ι X) {μ : ProbabilityMeasure X}
    (hμ : sys.IsInvariantMeasure μ) :
    (⋃ i : ι, sys.maps i '' attractor μ) = attractor μ := by
  apply Set.Subset.antisymm
  · intro y hy
    rw [Set.mem_iUnion] at hy
    obtain ⟨i, x, hx, rfl⟩ := hy
    rw [mem_attractor_iff] at hx ⊢
    intro U hfxU hU
    have hpre_open : IsOpen (sys.maps i ⁻¹' U) := hU.preimage (sys.continuous_maps i)
    have hpos_pre : 0 < (μ : Measure X) (sys.maps i ⁻¹' U) := hx (sys.maps i ⁻¹' U) hfxU hpre_open
    have hpos_w : 0 < ENNReal.ofReal (sys.weights i) := ENNReal.ofReal_pos.2 (sys.weights_pos i)
    have hterm_pos :
        0 < ENNReal.ofReal (sys.weights i) * (μ : Measure X) (sys.maps i ⁻¹' U) :=
      ENNReal.mul_pos hpos_w.ne' hpos_pre.ne'
    have hle : ENNReal.ofReal (sys.weights i) * (μ : Measure X) (sys.maps i ⁻¹' U) ≤
        ∑ j : ι, ENNReal.ofReal (sys.weights j) * (μ : Measure X) (sys.maps j ⁻¹' U) :=
      Finset.single_le_sum
        (f := fun j : ι ↦ ENNReal.ofReal (sys.weights j) * (μ : Measure X) (sys.maps j ⁻¹' U))
        (fun _ _ ↦ bot_le) (Finset.mem_univ i)
    calc (0 : ℝ≥0∞)
        < ENNReal.ofReal (sys.weights i) * (μ : Measure X) (sys.maps i ⁻¹' U) := hterm_pos
      _ ≤ ∑ j : ι, ENNReal.ofReal (sys.weights j) * (μ : Measure X) (sys.maps j ⁻¹' U) := hle
      _ = (sys.hutchinsonOp μ : Measure X) U :=
          (sys.hutchinsonOp_apply_of_measurableSet μ hU.measurableSet).symm
      _ = (μ : Measure X) U := by rw [hμ]
  · set K : Set X := ⋃ i : ι, sys.maps i '' attractor μ
    have hK_compact : IsCompact K := isCompact_iUnion fun i ↦
      (isCompact_attractor μ).image (sys.continuous_maps i)
    refine Measure.support_subset_of_isClosed hK_compact.isClosed ?_
    rw [mem_ae_iff]
    have hW : (sys.hutchinsonOp μ : Measure X) Kᶜ = (μ : Measure X) Kᶜ := by rw [hμ]
    rw [← hW,
      sys.hutchinsonOp_apply_of_measurableSet μ hK_compact.isClosed.isOpen_compl.measurableSet]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hsub : sys.maps i ⁻¹' Kᶜ ⊆ (attractor μ)ᶜ := by
      intro x hx hxa
      apply hx
      exact Set.mem_iUnion.2 ⟨i, mem_image_of_mem (sys.maps i) hxa⟩
    have hnull : (μ : Measure X) (sys.maps i ⁻¹' Kᶜ) = 0 :=
      measure_mono_null hsub (Measure.measure_compl_support (μ := (μ : Measure X)))
    rw [hnull, mul_zero]

/-- For a contractive RNIFS on a nonempty compact metric space, the support of the unique
invariant measure $\mu^*$ equals the deterministic Hutchinson–Barnsley compact attractor. -/
theorem attractor_eq_hutchinsonAttractor [Nonempty ι] [Nonempty X] (sys : RNIFS ι X) {s : ι → ℝ}
    (hc : IsContractiveRNIFSWith s sys) :
    ∃ hHyp : Dynamics.IsHyperbolicIFS sys.maps,
      attractor (sys.invariantMeasure hc.isContractiveOnAverage) =
        (hHyp.attractor : Set X) := by
  let g : ι → ℝ≥0 := fun i ↦ ⟨s i, (hc.1 i).1.le⟩
  let r : ℝ≥0 := Finset.univ.sup g
  have hr : r < 1 := (Finset.sup_lt_iff zero_lt_one).2 fun i _ ↦ Subtype.mk_lt_mk.2 (hc.1 i).2
  have hHyp : Dynamics.IsHyperbolicIFS sys.maps :=
    ⟨r, hr, fun i ↦ (hc.lipschitzWith i).weaken (Finset.le_sup (f := g) (Finset.mem_univ i))⟩
  refine ⟨hHyp, ?_⟩
  set μStar := sys.invariantMeasure hc.isContractiveOnAverage
  let K : TopologicalSpace.NonemptyCompacts X :=
    ⟨⟨attractor μStar, isCompact_attractor μStar⟩, nonempty_attractor μStar⟩
  have hK : (⋃ i : ι, sys.maps i '' (K : Set X)) = (K : Set X) :=
    sys.iUnion_image_attractor_eq
      (sys.isInvariantMeasure_invariantMeasure hc.isContractiveOnAverage)
  have heq : K = hHyp.attractor := Dynamics.eq_attractor_of_iUnion_image_eq hHyp hK
  exact congrArg (fun C : TopologicalSpace.NonemptyCompacts X ↦ (C : Set X)) heq

end AttractorInvariance

end WassersteinContraction

end RNIFS

end Papers.arxiv_2505_18849
