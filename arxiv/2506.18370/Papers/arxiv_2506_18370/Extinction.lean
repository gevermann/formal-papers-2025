module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor J. Maciá, "Galton-Watson
   processes, simple varieties of trees and Khinchin families", arXiv:2506.18370,
   https://arxiv.org/abs/2506.18370. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18370.ParametricGW

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Extinction Probability, Analyticity, Asymptotics, and Phase Transition at the Apex

This module formalizes Section 6.3 (`\label{subsec: extinction_tree}`,
`main.tex:719-934`) of `arXiv:2506.18370` (Víctor J. Maciá,
*"Galton-Watson processes, simple varieties of trees and Khinchin families"*):

1. **Extinction probability and Theorem 1 (`main.tex:734-765`)**: `extinctionProb`, identification
   with `gwExtinctionProb (khinchinLaw ψ t)`, the Lagrange coefficient series
   $q(t) = \sum_{n=1}^\infty A_n t^{n-1} / \psi(t)^n = g(t/\psi(t)) / t = g_t(1)$
   (`extinctionProb_eq_tsum`, `extinctionProb_eq_evalAt_lagrangeSolution_div`,
   `extinctionProb_eq_evalAt_rescaledLagrange_one`), the fixed-point identity
   $\psi(t q(t)) = q(t) \psi(t)$ (`evalAt_mul_extinctionProb_eq`), and the phase transition
   ($q(t) = 1$ for $\psi \notin \mathcal{K}^\star$ or $t \le \tau$, while $0 < q(t) < 1$ for
   $\psi \in \mathcal{K}^\star$ and $t \in (\tau, R_\psi)$).
2. **Continuity and boundary asymptotics (Propositions 6.3 & 6.4 and Remark,
   `main.tex:768-830`)**: continuity of $q$ on $[0, R_\psi)$ (`continuousOn_extinctionProb`),
   asymptotic equivalence $q(t) \sim \psi(0) / \psi(t)$ as $t \uparrow R_\psi$ whenever
   $\psi(t)/t \to +\infty$ (`tendsto_mul_extinctionProb_nhdsLT`,
   `isEquivalent_extinctionProb_nhdsLT`), and characterization of bounded $\psi(t)/t$ regimes
   (degree-`1` polynomial when $R_\psi = \infty$, boundary extension to $R_\psi$ when
   $R_\psi < \infty$).
3. **Upper bound, jump discontinuity at the apex, and strict monotonicity (Lemma 6.2, Theorem 2,
   and Remark, `main.tex:833-933`)**: $q(t) \le \tau / t$ (`extinctionProb_le_apex_div`, strict for
   $t > \tau$), closed-form derivative $q'(t)$ on $(0, R_\psi) \setminus \{\tau\}$
   (`hasDerivAt_extinctionProb_of_ne_apex`), left slope `0`, right slope and right derivative
   limit `-2 / τ` (`tendsto_slope_extinctionProb_nhdsGT_apex`,
   `tendsto_deriv_extinctionProb_nhdsGT_apex`), non-differentiability at $\tau$
   (`not_differentiableAt_extinctionProb_apex`), and strict decrease on $[\tau, R_\psi)$
   (`strictAntiOn_extinctionProb`).

## Main declarations

- `Papers.arxiv_2506_18370.extinctionProb`,
  `Papers.arxiv_2506_18370.extinctionProb_eq_tsum`,
  `Papers.arxiv_2506_18370.extinctionProb_eq_evalAt_lagrangeSolution_div`,
  `Papers.arxiv_2506_18370.evalAt_rescaledSeries_one`,
  `Papers.arxiv_2506_18370.evalAt_mul_extinctionProb_eq`
- `Papers.arxiv_2506_18370.extinctionProb_eq_one_of_not_star`,
  `Papers.arxiv_2506_18370.extinctionProb_eq_one_of_le_apex`,
  `Papers.arxiv_2506_18370.extinctionProb_lt_one_of_apex_lt`
- `Papers.arxiv_2506_18370.continuousOn_extinctionProb`,
  `Papers.arxiv_2506_18370.isEquivalent_extinctionProb_nhdsLT`,
  `Papers.arxiv_2506_18370.tendsto_evalAt_nhdsLT_of_radius_lt_top_of_bounded`
- `Papers.arxiv_2506_18370.extinctionProb_le_apex_div`,
  `Papers.arxiv_2506_18370.hasDerivAt_extinctionProb_of_ne_apex`,
  `Papers.arxiv_2506_18370.tendsto_slope_extinctionProb_nhdsGT_apex`,
  `Papers.arxiv_2506_18370.tendsto_slope_extinctionProb_nhdsLT_apex`,
  `Papers.arxiv_2506_18370.not_differentiableAt_extinctionProb_apex`,
  `Papers.arxiv_2506_18370.strictAntiOn_extinctionProb`

## Source correspondence

- Section 6.3 (`main.tex:719-934`):
  - `main.tex:734-737`: `extinctionProb`, `extinctionProb_eq_gwExtinctionProb`.
  - Theorem 1 (`thm:extinction_tree`, `main.tex:740-765`):
    `summable_extinctionProb_series`, `extinctionProb_eq_tsum`,
    `extinctionProb_eq_evalAt_rescaledLagrange_one`,
    `extinctionProb_eq_evalAt_lagrangeSolution_div`, `evalAt_rescaledSeries_one`,
    `evalAt_rescaledSeries_extinctionProb_eq`, `evalAt_mul_extinctionProb_eq`,
    `extinctionProb_eq_one_of_not_star`, `extinctionProb_eq_one_of_le_apex`,
    `extinctionProb_lt_one_of_apex_lt`, `extinctionProb_pos`.
  - Proposition 6.3 (`main.tex:768-786`): `continuousOn_extinctionProb`.
  - Proposition 6.4 (`main.tex:791-813`): `tendsto_mul_extinctionProb_nhdsLT`,
    `isEquivalent_extinctionProb_nhdsLT`.
  - Remark (`main.tex:815-830`): `deg_eq_one_and_extinctionProb_eq_one_of_bounded_atTop`,
    `tendsto_extinctionProb_nhdsLT_of_radius_lt_top_of_bounded`,
    `tendsto_evalAt_nhdsLT_of_radius_lt_top_of_bounded`.
  - Lemma 6.2 (`lemma: bound_q`, `main.tex:833-842`): `extinctionProb_le_apex_div`,
    `mul_extinctionProb_lt_apex_of_apex_lt`, `extinctionProb_lt_apex_div_of_apex_lt`.
  - Theorem 2 (`main.tex:846-923`): `deriv_evalAt_lagrangeSolution_of_star`,
    `hasDerivAt_extinctionProb_of_ne_apex`, `differentiableOn_extinctionProb_compl_apex`,
    `tendsto_slope_extinctionProb_nhdsLT_apex`, `tendsto_slope_extinctionProb_nhdsGT_apex`,
    `tendsto_deriv_extinctionProb_nhdsGT_apex`, `not_differentiableAt_extinctionProb_apex`.
  - Remark (`main.tex:925-933`): `deriv_extinctionProb_neg_of_apex_lt`,
    `strictAntiOn_extinctionProb`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2506_18370

open Asymptotics Filter MeasureTheory PowerSeries ProbabilityTheory Set
open scoped ENNReal NNReal PowerSeries Topology

/-! ### Extinction Probability and Theorem 1 -/

section TheoremOne

/-- Extinction probability $q(t) = \mathbf{P}(T_t \in \mathcal{G})$ of the parametric
Galton–Watson tree with offspring law `khinchinLaw ψ t` (`main.tex:734-737`). -/
noncomputable def extinctionProb (ψ : ℝ⟦X⟧) (t : ℝ) : ℝ :=
  (parametricGWTreeMeasure ψ t).real finitePlaneTreeSet

/-- Definitional unfolding of `extinctionProb`. -/
theorem extinctionProb_def (ψ : ℝ⟦X⟧) (t : ℝ) :
    extinctionProb ψ t = (parametricGWTreeMeasure ψ t).real finitePlaneTreeSet := by
  rw [extinctionProb]

/-- Identification of `extinctionProb ψ t` with `ProbabilityTheory.gwExtinctionProb` of
`khinchinLaw ψ t`. -/
theorem extinctionProb_eq_gwExtinctionProb (ψ : ℝ⟦X⟧) (t : ℝ) :
    extinctionProb ψ t = gwExtinctionProb (khinchinLaw ψ t) := by
  rw [extinctionProb_def, parametricGWTreeMeasure_def, gwPlaneTreeMeasure_real_finitePlaneTreeSet]

/-- Nonnegativity `0 ≤ extinctionProb ψ t`. -/
theorem extinctionProb_nonneg (ψ : ℝ⟦X⟧) (t : ℝ) : 0 ≤ extinctionProb ψ t :=
  measureReal_nonneg

/-- Upper bound `extinctionProb ψ t ≤ 1`. -/
theorem extinctionProb_le_one (ψ : ℝ⟦X⟧) (t : ℝ) : extinctionProb ψ t ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Boundary value $q(0) = 1$ at $t = 0$. -/
@[simp]
theorem extinctionProb_zero (ψ : ℝ⟦X⟧) : extinctionProb ψ 0 = 1 := by
  rw [extinctionProb_eq_gwExtinctionProb, khinchinLaw_zero]
  have hsub : IsSubcriticalOffspring (Measure.dirac (0 : ℕ)) :=
    { toHasFiniteOffspringMean := inferInstance
      offspringMean_lt_one := by simp [offspringMean_dirac] }
  exact gwExtinctionProb_eq_one_of_subcritical _

/-- Summability of the Lagrange-coefficient extinction series
$\sum_{k \ge 0} A_{k+1} t^k / \psi(t)^{k+1}$ for $\psi \in \mathcal{K}$ and $t \in (0, R_\psi)$. -/
theorem summable_extinctionProb_series {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) :
    Summable fun k : ℕ ↦
      coeff (k + 1) (lagrangeSolution ψ) * t ^ k / ψ.evalAt t ^ (k + 1) := by
  refine summable_of_sum_range_le (c := 1) (fun k ↦ ?_) (fun N ↦ ?_)
  · exact div_nonneg (mul_nonneg ((hasNonnegCoeffs_lagrangeSolution hψ).coeff_nonneg (k + 1))
      (pow_nonneg ht0.le k)) (pow_nonneg (hψ.evalAt_pos ht0.le htR).le (k + 1))
  · have hterm : ∀ k : ℕ,
        coeff (k + 1) (lagrangeSolution ψ) * t ^ k / ψ.evalAt t ^ (k + 1) =
          (parametricGWTreeMeasure ψ t).real (finiteTreesOfSize (k + 1)) := fun k ↦ by
      have hp := parametricGWTreeMeasure_real_finiteTreesOfSize hψ ht0 htR (Nat.succ_pos k)
      simpa only [Nat.succ_sub_one, Nat.succ_eq_add_one] using hp.symm
    simp_rw [hterm]
    have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint
        (fun k ↦ finiteTreesOfSize (k + 1)) := fun i _ j _ hij ↦
      pairwise_disjoint_finiteTreesOfSize (by omega)
    have hbi :
        (parametricGWTreeMeasure ψ t) (⋃ k ∈ Finset.range N, finiteTreesOfSize (k + 1)) =
          ∑ k ∈ Finset.range N, (parametricGWTreeMeasure ψ t) (finiteTreesOfSize (k + 1)) :=
      measure_biUnion_finset hdisj fun k _ ↦ measurableSet_finiteTreesOfSize (k + 1)
    have hreal : ∑ k ∈ Finset.range N,
          (parametricGWTreeMeasure ψ t).real (finiteTreesOfSize (k + 1)) =
        (parametricGWTreeMeasure ψ t).real (⋃ k ∈ Finset.range N, finiteTreesOfSize (k + 1)) := by
      simp_rw [Measure.real, hbi]
      exact (ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _).symm
    rw [hreal]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- **Theorem 1 (`thm:extinction_tree`, series formula, `main.tex:743`)**: for $\psi \in
\mathcal{K}$ and $t \in (0, R_\psi)$,
$q(t) = \sum_{k=0}^\infty A_{k+1} t^k / \psi(t)^{k+1}$. -/
theorem extinctionProb_eq_tsum {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) :
    extinctionProb ψ t =
      ∑' k : ℕ, coeff (k + 1) (lagrangeSolution ψ) * t ^ k / ψ.evalAt t ^ (k + 1) := by
  have hUnion : (parametricGWTreeMeasure ψ t) finitePlaneTreeSet =
      ∑' k : ℕ, (parametricGWTreeMeasure ψ t) (finiteTreesOfSize (k + 1)) := by
    rw [finitePlaneTreeSet_eq_iUnion_succ, measure_iUnion]
    · intro i j hij
      exact pairwise_disjoint_finiteTreesOfSize (by omega)
    · intro k
      exact measurableSet_finiteTreesOfSize (k + 1)
  rw [extinctionProb_def, Measure.real, hUnion,
    ENNReal.tsum_toReal_eq fun k ↦ measure_ne_top _ _]
  refine tsum_congr fun k ↦ ?_
  have hp := parametricGWTreeMeasure_real_finiteTreesOfSize hψ ht0 htR (Nat.succ_pos k)
  simpa only [Measure.real, Nat.succ_sub_one, Nat.succ_eq_add_one] using hp

/-- **Theorem 1 (rescaled Lagrange evaluation, `main.tex:761`)**: for $\psi \in \mathcal{K}$ and
$t \in (0, R_\psi)$, $q(t) = g_t(1)$. -/
theorem extinctionProb_eq_evalAt_rescaledLagrange_one {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) :
    extinctionProb ψ t = (rescaledLagrange ψ t).evalAt (1 : ℝ) := by
  have hsum_k := summable_extinctionProb_series hψ ht0 htR
  have hsum_n : Summable fun n : ℕ ↦ coeff n (rescaledLagrange ψ t) • (1 : ℝ) ^ n := by
    rw [← summable_nat_add_iff 1]
    refine hsum_k.congr fun k ↦ ?_
    rw [smul_eq_mul, one_pow, mul_one, coeff_rescaledLagrange hψ ht0 htR (k + 1)]
    simp
  rw [extinctionProb_eq_tsum hψ ht0 htR]
  conv_rhs =>
    rw [evalAt_def, hsum_n.tsum_eq_zero_add, smul_eq_mul, pow_zero, mul_one]
    simp only [coeff_rescaledLagrange hψ ht0 htR 0, ↓reduceIte, zero_add]
  refine tsum_congr fun k ↦ ?_
  rw [smul_eq_mul, one_pow, mul_one, coeff_rescaledLagrange hψ ht0 htR (k + 1)]
  simp

/-- **Theorem 1 (`thm:extinction_tree`, closed-form Lagrange formula, `main.tex:743`)**: for
$\psi \in \mathcal{K}$ and $t \in (0, R_\psi)$,
$q(t) = g(t / \psi(t)) / t$. -/
theorem extinctionProb_eq_evalAt_lagrangeSolution_div {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    {t : ℝ} (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) :
    extinctionProb ψ t = (lagrangeSolution ψ).evalAt (t / ψ.evalAt t) / t := by
  rw [extinctionProb_eq_evalAt_rescaledLagrange_one hψ ht0 htR,
    evalAt_rescaledLagrange_real hψ ht0 htR (by simp), mul_one]

/-- Probability-generating normalization $\psi_t(1) = 1$ (`main.tex:761`). -/
theorem evalAt_rescaledSeries_one {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 ≤ t) (htR : ENNReal.ofReal t < ψ.radius) :
    (rescaledSeries ψ t).evalAt (1 : ℝ) = 1 := by
  rw [evalAt_rescaledSeries_real hψ ht0 htR (by simp), mul_one,
    div_self (hψ.evalAt_pos ht0 htR).ne']

/-- Fixed-point property $\psi_t(q(t)) = q(t)$ for $\psi \in \mathcal{K}$ and
$t \in [0, R_\psi)$ (`main.tex:761`). -/
theorem evalAt_rescaledSeries_extinctionProb_eq {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 ≤ t) (htR : ENNReal.ofReal t < ψ.radius) :
    (rescaledSeries ψ t).evalAt (extinctionProb ψ t) = extinctionProb ψ t := by
  have hmem : |extinctionProb ψ t| ≤ 1 :=
    abs_le.mpr ⟨by linarith [extinctionProb_nonneg ψ t], extinctionProb_le_one ψ t⟩
  rw [← rescaledSeries_eq_pgf hψ ht0 htR hmem, extinctionProb_eq_gwExtinctionProb,
    pgf_gwExtinctionProb]

/-- Fixed-point identity $\psi(t q(t)) = q(t) \psi(t)$ for $\psi \in \mathcal{K}$ and
$t \in [0, R_\psi)$ (`main.tex:807`). -/
theorem evalAt_mul_extinctionProb_eq {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 ≤ t) (htR : ENNReal.ofReal t < ψ.radius) :
    ψ.evalAt (t * extinctionProb ψ t) = extinctionProb ψ t * ψ.evalAt t := by
  have hmem : |extinctionProb ψ t| ≤ 1 :=
    abs_le.mpr ⟨by linarith [extinctionProb_nonneg ψ t], extinctionProb_le_one ψ t⟩
  have h1 := evalAt_rescaledSeries_real hψ ht0 htR hmem
  rw [evalAt_rescaledSeries_extinctionProb_eq hψ ht0 htR] at h1
  exact (div_eq_iff (hψ.evalAt_pos ht0 htR).ne').mp h1.symm

/-- Almost-sure extinction $q(t) = 1$ whenever $m_\psi(t) \le 1$. -/
theorem extinctionProb_eq_one_of_tiltedMean_le_one {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 ≤ t) (htR : ENNReal.ofReal t < ψ.radius) (hm : ψ.tiltedMean t ≤ 1) :
    extinctionProb ψ t = 1 := by
  rw [extinctionProb_eq_gwExtinctionProb]
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [khinchinLaw_zero]
    have hsub : IsSubcriticalOffspring (Measure.dirac (0 : ℕ)) :=
      { toHasFiniteOffspringMean := inferInstance
        offspringMean_lt_one := by simp [offspringMean_dirac] }
    exact gwExtinctionProb_eq_one_of_subcritical _
  · rcases lt_or_eq_of_le hm with hlt | heq
    · have hsub : IsSubcriticalOffspring (khinchinLaw ψ t) :=
        { toHasFiniteOffspringMean := hasFiniteOffspringMean_khinchinLaw hψ ht0 htR
          offspringMean_lt_one := by rwa [offspringMean_khinchinLaw hψ ht0 htR] }
      exact gwExtinctionProb_eq_one_of_subcritical _
    · have hcrit : IsCriticalOffspring (khinchinLaw ψ t) :=
        { toHasFiniteOffspringMean := hasFiniteOffspringMean_khinchinLaw hψ ht0 htR
          offspringMean_eq_one := by rwa [offspringMean_khinchinLaw hψ ht0 htR] }
      have h1 : (khinchinLaw ψ t).real {1} < 1 := by
        have hlt := khinchinLaw_singleton_lt_one hψ ht_pos htR 1
        rw [Measure.real, ← ENNReal.toReal_one]
        exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt
      exact gwExtinctionProb_eq_one_of_critical _ h1

/-- Subcriticality throughout $[0, R_\psi)$ for $\psi \in \mathcal{K} \setminus \mathcal{K}^\star$:
$q(t) = 1$. -/
theorem extinctionProb_eq_one_of_not_star {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    (hnot : ¬ InKhinchinStarClass ψ) {t : ℝ} (ht0 : 0 ≤ t) (htR : ENNReal.ofReal t < ψ.radius) :
    extinctionProb ψ t = 1 :=
  extinctionProb_eq_one_of_tiltedMean_le_one hψ ht0 htR
    (tiltedMean_lt_one_of_not_inKhinchinStarClass hψ hnot ht0 htR).le

/-- Subcritical/critical extinction regime for $\psi \in \mathcal{K}^\star$: $q(t) = 1$ for every
$t \in [0, \tau]$. -/
theorem extinctionProb_eq_one_of_le_apex {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) {t : ℝ}
    (ht0 : 0 ≤ t) (htτ : t ≤ apex ψ) : extinctionProb ψ t = 1 := by
  have hk := hψ.inKhinchinClass
  have htR : ENNReal.ofReal t < ψ.radius :=
    (ENNReal.ofReal_le_ofReal htτ).trans_lt (ofReal_apex_lt_radius hψ)
  have hm : ψ.tiltedMean t ≤ 1 := by
    rw [← tiltedMean_apex hψ]
    exact hk.strictMonoOn_tiltedMean.monotoneOn ⟨ht0, htR⟩
      ⟨(apex_pos hψ).le, ofReal_apex_lt_radius hψ⟩ htτ
  exact extinctionProb_eq_one_of_tiltedMean_le_one hk ht0 htR hm

/-- Supercritical phase transition for $\psi \in \mathcal{K}^\star$: $q(t) < 1$ for every
$t \in (\tau, R_\psi)$. -/
theorem extinctionProb_lt_one_of_apex_lt {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) {t : ℝ}
    (htτ : apex ψ < t) (htR : ENNReal.ofReal t < ψ.radius) : extinctionProb ψ t < 1 := by
  have hk := hψ.inKhinchinClass
  have ht0 : 0 ≤ t := (apex_pos hψ).le.trans htτ.le
  have hm_gt : 1 < ψ.tiltedMean t := by
    rw [← tiltedMean_apex hψ]
    exact hk.strictMonoOn_tiltedMean ⟨(apex_pos hψ).le, ofReal_apex_lt_radius hψ⟩ ⟨ht0, htR⟩ htτ
  have hsup : IsSupercriticalOffspring (khinchinLaw ψ t) :=
    { toHasFiniteOffspringMean := hasFiniteOffspringMean_khinchinLaw hk ht0 htR
      one_lt_offspringMean := by rwa [offspringMean_khinchinLaw hk ht0 htR] }
  rw [extinctionProb_eq_gwExtinctionProb]
  exact gwExtinctionProb_lt_one_of_supercritical _

/-- Strict positivity $q(t) > 0$ for every $\psi \in \mathcal{K}$ and $t \in [0, R_\psi)$. -/
theorem extinctionProb_pos {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 ≤ t) (htR : ENNReal.ofReal t < ψ.radius) : 0 < extinctionProb ψ t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  · rw [extinctionProb_eq_tsum hψ ht_pos htR]
    have h0 : 0 < coeff 1 (lagrangeSolution ψ) * t ^ 0 / ψ.evalAt t ^ 1 := by
      rw [coeff_one_lagrangeSolution hψ.isUnit_constantCoeff, pow_zero, pow_one, mul_one]
      exact div_pos hψ.coeff_zero_pos (hψ.evalAt_pos ht0 htR)
    refine h0.trans_le ((summable_extinctionProb_series hψ ht_pos htR).le_tsum 0 fun k _ ↦ ?_)
    exact div_nonneg (mul_nonneg ((hasNonnegCoeffs_lagrangeSolution hψ).coeff_nonneg (k + 1))
      (pow_nonneg ht_pos.le k)) (pow_nonneg (hψ.evalAt_pos ht0 htR).le (k + 1))

end TheoremOne

/-! ### Continuity and Asymptotics at $R_\psi$ (Propositions 6.3, 6.4, and Remark) -/

section ContinuityAndBoundary

private lemma exists_onOpenDisc_lagrangeSolution {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ENNReal.ofReal R₀ ≤ (lagrangeSolution ψ).radius ∧
      (lagrangeSolution ψ).OnOpenDisc R₀ := by
  have hrad := radius_pos_lagrangeSolution hψ
  rcases eq_or_ne (lagrangeSolution ψ).radius ⊤ with htop | hfin
  · refine ⟨1, one_pos, htop ▸ le_top, onOpenDisc_of_ofReal_le_radius (htop ▸ le_top)⟩
  · have hR₀ : 0 < (lagrangeSolution ψ).radius.toReal :=
      ENNReal.toReal_pos hrad.ne' hfin
    have hle : ENNReal.ofReal (lagrangeSolution ψ).radius.toReal ≤ (lagrangeSolution ψ).radius :=
      (ENNReal.ofReal_toReal hfin).le
    exact ⟨(lagrangeSolution ψ).radius.toReal, hR₀, hle, onOpenDisc_of_ofReal_le_radius hle⟩

/-- **Proposition 6.3 (`main.tex:768-786`)**: for every $\psi \in \mathcal{K}$, the extinction
probability $q$ is continuous on $[0, R_\psi)$. -/
theorem continuousOn_extinctionProb {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) :
    ContinuousOn (extinctionProb ψ) {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ψ.radius} := by
  set S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ψ.radius}
  by_cases hstar : InKhinchinStarClass ψ
  · have hpos_cont : ContinuousOn (extinctionProb ψ)
        {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ψ.radius} := by
      set Spos : Set ℝ := {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ψ.radius}
      have hratio_cont : ContinuousOn (fun t : ℝ ↦ t / ψ.evalAt t) Spos := by
        intro t ht
        obtain ⟨R₀, htR₀, _, hdisc⟩ := hψ.exists_onOpenDisc_gt ht.2
        have htabs : |t| < R₀ := by rwa [abs_of_pos ht.1]
        have hcont : ContinuousAt (fun x : ℝ ↦ x / ψ.evalAt x) t :=
          (hasDerivAt_div_evalAt hdisc htabs (hψ.evalAt_pos ht.1.le ht.2).ne').continuousAt
        exact hcont.continuousWithinAt
      have hmaps : Set.MapsTo (fun t : ℝ ↦ t / ψ.evalAt t) Spos (Set.Icc 0 (rho ψ)) := by
        intro t ht
        refine ⟨div_nonneg ht.1.le (hψ.evalAt_pos ht.1.le ht.2).le, ?_⟩
        rw [rho_def]
        exact div_evalAt_le_apex_of_star hstar ht.1.le ht.2
      have hg_cont : ContinuousOn (fun t : ℝ ↦ (lagrangeSolution ψ).evalAt (t / ψ.evalAt t))
          Spos := (continuousOn_evalAt_lagrangeSolution_Icc_rho hstar).comp hratio_cont hmaps
      have hdiv_cont : ContinuousOn
          (fun t : ℝ ↦ (lagrangeSolution ψ).evalAt (t / ψ.evalAt t) / t) Spos :=
        hg_cont.div continuousOn_id fun t ht ↦ ht.1.ne'
      exact hdiv_cont.congr fun t ht ↦
        extinctionProb_eq_evalAt_lagrangeSolution_div hψ ht.1 ht.2
    intro t ht
    by_cases htτ : t < apex ψ
    · have hIio : Set.Iio (apex ψ) ∈ 𝓝 t := IsOpen.mem_nhds isOpen_Iio htτ
      have hcongr : extinctionProb ψ =ᶠ[𝓝[S] t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [nhdsWithin_le_nhds hIio, self_mem_nhdsWithin] with x hx hxs
        exact extinctionProb_eq_one_of_le_apex hstar hxs.1 hx.le
      exact (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq hcongr
        (extinctionProb_eq_one_of_le_apex hstar ht.1 htτ.le)
    · have hpos_t : 0 < t := lt_of_lt_of_le (apex_pos hstar) (not_lt.mp htτ)
      have hIoi : Set.Ioi (0 : ℝ) ∈ 𝓝 t := IsOpen.mem_nhds isOpen_Ioi hpos_t
      have heq_nhds : 𝓝[{t : ℝ | 0 < t ∧ ENNReal.ofReal t < ψ.radius}] t = 𝓝[S] t := by
        rw [show {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ψ.radius} = Set.Ioi (0 : ℝ) ∩ S by
          ext x; exact ⟨fun h ↦ ⟨h.1, h.1.le, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩]
        exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds hIoi)
      rw [ContinuousWithinAt, ← heq_nhds]
      exact hpos_cont t ⟨hpos_t, ht.2⟩
  · refine (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) S).congr fun t ht ↦ ?_
    exact extinctionProb_eq_one_of_not_star hψ hstar ht.1 ht.2

/-- **Proposition 6.4 (part 1, Eq. (6.5), `main.tex:802`)**: if $\psi \in \mathcal{K}$ satisfies
$\lim_{t \uparrow R_\psi} \psi(t) / t = +\infty$, then $\lim_{t \uparrow R_\psi} t q(t) = 0$. -/
theorem tendsto_mul_extinctionProb_nhdsLT {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    (hlim : Tendsto (fun t : ℝ ↦ ψ.evalAt t / t) (nhdsLT ψ.radius) atTop) :
    Tendsto (fun t : ℝ ↦ t * extinctionProb ψ t) (nhdsLT ψ.radius) (𝓝 0) := by
  have hinv : Tendsto (fun t : ℝ ↦ t / ψ.evalAt t) (nhdsLT ψ.radius) (𝓝 0) := by
    have heq : (fun t : ℝ ↦ t / ψ.evalAt t) = fun t : ℝ ↦ (ψ.evalAt t / t)⁻¹ := by
      ext t
      rw [inv_div]
    rw [heq]
    exact tendsto_inv_atTop_zero.comp hlim
  have hg_cont : ContinuousAt (fun r : ℝ ↦ (lagrangeSolution ψ).evalAt r) 0 := by
    obtain ⟨R₀, hR₀, _, hdisc_g⟩ := exists_onOpenDisc_lagrangeSolution hψ
    exact (hdisc_g.hasDerivAt_evalAt
      (by simpa only [abs_zero] using hR₀ : |(0 : ℝ)| < R₀)).continuousAt
  have hg0 : (lagrangeSolution ψ).evalAt (0 : ℝ) = 0 := by
    rw [evalAt_at_zero (A := ℝ), Algebra.algebraMap_self, RingHom.id_apply,
      constantCoeff_lagrangeSolution]
  have hcomp : Tendsto (fun t : ℝ ↦ (lagrangeSolution ψ).evalAt (t / ψ.evalAt t))
      (nhdsLT ψ.radius) (𝓝 0) := by
    rw [← hg0]
    exact hg_cont.tendsto.comp hinv
  refine hcomp.congr' ?_
  filter_upwards [eventually_lt_radius_of_le (le_refl ψ.radius)] with t ⟨ht0, htR⟩
  rw [extinctionProb_eq_evalAt_lagrangeSolution_div hψ ht0 htR, mul_div_cancel₀ _ ht0.ne']

/-- **Proposition 6.4 (part 2, `main.tex:791-813`)**: if $\psi \in \mathcal{K}$ satisfies
$\lim_{t \uparrow R_\psi} \psi(t) / t = +\infty$, then
$q(t) \sim \psi(0) / \psi(t)$ as $t \uparrow R_\psi$. -/
theorem isEquivalent_extinctionProb_nhdsLT {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    (hlim : Tendsto (fun t : ℝ ↦ ψ.evalAt t / t) (nhdsLT ψ.radius) atTop) :
    extinctionProb ψ ~[nhdsLT ψ.radius] fun t : ℝ ↦ coeff 0 ψ / ψ.evalAt t := by
  have hcont0 : ContinuousAt (fun t : ℝ ↦ ψ.evalAt t) 0 := by
    obtain ⟨R₀, h0R₀, _, hdisc⟩ := hψ.exists_onOpenDisc_gt
      (by simpa only [ENNReal.ofReal_zero] using hψ.radius_pos : ENNReal.ofReal (0 : ℝ) < ψ.radius)
    exact (hdisc.hasDerivAt_evalAt
      (by simpa only [abs_zero] using h0R₀ : |(0 : ℝ)| < R₀)).continuousAt
  have hψ0 : ψ.evalAt (0 : ℝ) = coeff 0 ψ := by
    rw [evalAt_at_zero (A := ℝ), Algebra.algebraMap_self, RingHom.id_apply,
      coeff_zero_eq_constantCoeff_apply]
  have hlim_num : Tendsto (fun t : ℝ ↦ ψ.evalAt (t * extinctionProb ψ t) / coeff 0 ψ)
      (nhdsLT ψ.radius) (𝓝 1) := by
    have hcomp := (hcont0.tendsto.comp (tendsto_mul_extinctionProb_nhdsLT hψ hlim)).div_const
      (coeff 0 ψ)
    rwa [hψ0, div_self hψ.coeff_zero_pos.ne'] at hcomp
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · refine hlim_num.congr' ?_
    filter_upwards [eventually_lt_radius_of_le (le_refl ψ.radius)] with t ⟨ht0, htR⟩
    have hψt : 0 < ψ.evalAt t := hψ.evalAt_pos ht0.le htR
    have hfp := evalAt_mul_extinctionProb_eq hψ ht0.le htR
    rw [Pi.div_apply, div_div_eq_mul_div, ← hfp]
  · filter_upwards [eventually_lt_radius_of_le (le_refl ψ.radius)] with t ⟨ht0, htR⟩
    exact div_ne_zero hψ.coeff_zero_pos.ne' (hψ.evalAt_pos ht0.le htR).ne'

/-- **Remark (entire bounded ratio case, `main.tex:818`)**: if $\psi \in \mathcal{K}$ has
infinite radius of convergence $R_\psi = \infty$ and $\psi(t)/t$ remains bounded as $t \to \infty$,
then $\psi$ is a polynomial of degree `1`, $M_\psi = 1$, and $q(t) = 1$ for all $t \ge 0$. -/
theorem deg_eq_one_and_extinctionProb_eq_one_of_bounded_atTop {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    (hinf : ψ.radius = ⊤) (hbdd : ∃ C : ℝ, ∀ᶠ t : ℝ in nhdsLT ψ.radius, ψ.evalAt t / t ≤ C) :
    (∀ n ≥ 2, coeff n ψ = 0) ∧ limTiltedMean ψ = 1 ∧ ∀ t : ℝ, 0 ≤ t → extinctionProb ψ t = 1 := by
  rcases hbdd with ⟨C, hC⟩
  rw [hinf, nhdsLT_top] at hC
  have hdeg : ∀ n ≥ 2, coeff n ψ = 0 := by
    intro n hn
    by_contra hne
    have hpos : 0 < coeff n ψ := lt_of_le_of_ne (hψ.hasNonnegCoeffs.coeff_nonneg n) (Ne.symm hne)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hpow : Tendsto (fun t : ℝ ↦ coeff (m + 2) ψ * t ^ (m + 1)) atTop atTop :=
      (tendsto_pow_atTop (Nat.succ_ne_zero m)).const_mul_atTop hpos
    have hev_big : ∀ᶠ t : ℝ in atTop, C + 1 ≤ coeff (m + 2) ψ * t ^ (m + 1) :=
      tendsto_atTop.mp hpow (C + 1)
    have hev_one : ∀ᶠ t : ℝ in atTop, (1 : ℝ) ≤ t := eventually_ge_atTop 1
    obtain ⟨t, ⟨hle_C, hbig⟩, ht1⟩ := ((hC.and hev_big).and hev_one).exists
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    have hdisc : ψ.OnOpenDisc (t + 1) := hψ.onOpenDisc_of_le_radius (hinf ▸ le_top)
    have hnn := hψ.hasNonnegCoeffs
    have hcoeff_le : coeff (m + 2) ψ * t ^ (m + 2) ≤ ψ.evalAt t :=
      coeff_mul_pow_le_evalAt hdisc ht0.le (lt_add_one t) (m + 2)
    have hdiv_le : coeff (m + 2) ψ * t ^ (m + 1) ≤ ψ.evalAt t / t := by
      rw [le_div_iff₀ ht0, mul_assoc, ← pow_succ]
      exact hcoeff_le
    linarith
  obtain ⟨k, hk1, hkpos⟩ := hψ.exists_pos_coeff_pos
  have h1pos : 0 < coeff 1 ψ := by
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · exact hkpos
    · exact absurd (hdeg k hk2) hkpos.ne'
  have heval_lin : ∀ t : ℝ, ψ.evalAt t = coeff 0 ψ + coeff 1 ψ * t := fun t ↦ by
    rw [evalAt_def, tsum_eq_sum (s := Finset.range 2)]
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        smul_eq_mul, pow_zero, mul_one, pow_one]
    · intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      rw [hdeg k hk, zero_smul]
  have hderiv_lin : ∀ t : ℝ, (d⁄dX ψ).evalAt t = coeff 1 ψ := fun t ↦ by
    rw [evalAt_def, tsum_eq_single 0]
    · simp [coeff_derivative]
    · intro k hk
      rw [coeff_derivative, hdeg (k + 1) (by omega), zero_mul, zero_smul]
  have hm_eq : ∀ t : ℝ, ψ.tiltedMean t = t * coeff 1 ψ / (coeff 0 ψ + coeff 1 ψ * t) := fun t ↦ by
    rw [tiltedMean_def, heval_lin, hderiv_lin]
  have hm_tendsto : Tendsto (fun t : ℝ ↦ (ψ.tiltedMean t : EReal)) atTop (𝓝 (1 : EReal)) := by
    have hr : Tendsto (fun t : ℝ ↦ ψ.tiltedMean t) atTop (𝓝 1) := by
      have hev : (fun t : ℝ ↦ ψ.tiltedMean t) =ᶠ[atTop]
          fun t : ℝ ↦ coeff 1 ψ / (coeff 0 ψ / t + coeff 1 ψ) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
        rw [hm_eq]
        field_simp [ht0.ne']
      refine Tendsto.congr' hev.symm ?_
      have hden : Tendsto (fun t : ℝ ↦ coeff 0 ψ / t + coeff 1 ψ) atTop (𝓝 (0 + coeff 1 ψ)) :=
        (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
      have hdiv := (tendsto_const_nhds (x := coeff 1 ψ)).div hden (by simpa using h1pos.ne')
      simpa only [Pi.div_def, zero_add, div_self h1pos.ne'] using hdiv
    exact EReal.tendsto_coe.mpr hr
  have hlim_eq : limTiltedMean ψ = 1 := by
    have ht_lt := hψ.tendsto_tiltedMean_nhdsLT
    rw [hinf, nhdsLT_top] at ht_lt
    exact tendsto_nhds_unique ht_lt hm_tendsto
  have hnot : ¬ InKhinchinStarClass ψ := by
    rw [inKhinchinStarClass_def, hlim_eq]
    exact fun h ↦ lt_irrefl (1 : EReal) h.2
  refine ⟨hdeg, hlim_eq, fun t ht0 ↦ ?_⟩
  exact extinctionProb_eq_one_of_not_star hψ hnot ht0 (hinf ▸ ENNReal.ofReal_lt_top)

/-- **Remark (finite-radius bounded ratio case, `main.tex:819`)**: if $\psi \in \mathcal{K}$ has
finite radius of convergence $R_\psi < \infty$ and $\psi(t)/t$ remains bounded as
$t \uparrow R_\psi$, then $\psi$ extends continuously to $R_\psi$ ($\sum b_n R_\psi^n < \infty$)
and $\lim_{t \uparrow R_\psi} q(t)$ exists in $\mathbb{R}$. -/
theorem tendsto_extinctionProb_nhdsLT_of_radius_lt_top_of_bounded {ψ : ℝ⟦X⟧}
    (hψ : InKhinchinClass ψ) (hfin : ψ.radius < ⊤)
    (hbdd : ∃ C : ℝ, ∀ᶠ t : ℝ in nhdsLT ψ.radius, ψ.evalAt t / t ≤ C) :
    Summable (fun n : ℕ ↦ coeff n ψ * ψ.radius.toReal ^ n) ∧
      ∃ q_end : ℝ, Tendsto (extinctionProb ψ) (nhdsLT ψ.radius) (𝓝 q_end) := by
  set R : ℝ := ψ.radius.toReal
  have hR_pos : 0 < R := ENNReal.toReal_pos hψ.radius_pos.ne' hfin.ne
  have hR_eq : ENNReal.ofReal R = ψ.radius := ENNReal.ofReal_toReal hfin.ne
  rcases hbdd with ⟨C, hC⟩
  rw [← hR_eq, nhdsLT_ofReal hR_pos] at hC
  rw [eventually_nhdsWithin_iff] at hC
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hC
  set t₀ : ℝ := max (R / 2) (R - δ / 2)
  have ht₀_pos : 0 < t₀ := lt_max_of_lt_left (half_pos hR_pos)
  have ht₀_lt : t₀ < R := max_lt (half_lt_self hR_pos) (by linarith)
  have ht₀_rad : ENNReal.ofReal t₀ < ψ.radius := by
    rw [← hR_eq, ENNReal.ofReal_lt_ofReal_iff hR_pos]
    exact ht₀_lt
  set B : ℝ := max (ψ.evalAt t₀) (max C 0 * R)
  have hB : ∀ t ∈ Set.Ioo 0 R, ψ.evalAt t ≤ B := by
    intro t ⟨ht0, htR⟩
    by_cases hle : t ≤ t₀
    · have htsum_t : ψ.evalAt t ≤ ψ.evalAt t₀ := by
        have ht_rad : ENNReal.ofReal t < ψ.radius := by
          rw [← hR_eq, ENNReal.ofReal_lt_ofReal_iff hR_pos]
          exact htR
        rw [evalAt_def, evalAt_def]
        refine (hψ.summable_of_lt_radius ht0.le ht_rad).tsum_le_tsum (fun n ↦ ?_)
          (hψ.summable_of_lt_radius ht₀_pos.le ht₀_rad)
        simpa only [smul_eq_mul] using mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ ht0.le hle n) (hψ.hasNonnegCoeffs.coeff_nonneg n)
      exact htsum_t.trans (le_max_left _ _)
    · push Not at hle
      have hmem_ball : t ∈ Metric.ball R δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr htR), neg_sub]
        have : R - δ / 2 ≤ t₀ := le_max_right _ _
        linarith
      have hdivC : ψ.evalAt t / t ≤ C := hδ hmem_ball htR
      have hmul : ψ.evalAt t ≤ max C 0 * R := by
        rw [div_le_iff₀ ht0] at hdivC
        exact hdivC.trans (mul_le_mul (le_max_left C 0) htR.le ht0.le (le_max_right C 0))
      exact hmul.trans (le_max_right _ _)
  have hsumR : Summable fun n : ℕ ↦ coeff n ψ * R ^ n := by
    refine summable_of_sum_range_le (c := B)
      (fun n ↦ mul_nonneg (hψ.hasNonnegCoeffs.coeff_nonneg n) (pow_nonneg hR_pos.le n))
      fun N ↦ ?_
    have hcontN : Continuous (fun t : ℝ ↦ ∑ n ∈ Finset.range N, coeff n ψ * t ^ n) := by
      fun_prop
    have hle_ev : ∀ᶠ t : ℝ in 𝓝[<] R, ∑ n ∈ Finset.range N, coeff n ψ * t ^ n ≤ B := by
      filter_upwards [Ioo_mem_nhdsLT hR_pos] with t ht
      have ht_rad : ENNReal.ofReal t < ψ.radius := by
        rw [← hR_eq, ENNReal.ofReal_lt_ofReal_iff hR_pos]
        exact ht.2
      have hsum_t := hψ.summable_of_lt_radius ht.1.le ht_rad
      have hval_t : ∑' n : ℕ, coeff n ψ * t ^ n = ψ.evalAt t := by
        rw [evalAt_def]
        simp only [smul_eq_mul]
      calc
        ∑ n ∈ Finset.range N, coeff n ψ * t ^ n ≤ ∑' n : ℕ, coeff n ψ * t ^ n :=
          hsum_t.sum_le_tsum (Finset.range N) fun n _ ↦
            mul_nonneg (hψ.hasNonnegCoeffs.coeff_nonneg n) (pow_nonneg ht.1.le n)
        _ = ψ.evalAt t := hval_t
        _ ≤ B := hB t ht
    exact le_of_tendsto (hcontN.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hle_ev
  refine ⟨hsumR, ?_⟩
  rw [← hR_eq, nhdsLT_ofReal hR_pos]
  by_cases hstar : InKhinchinStarClass ψ
  · have hcont_eval : ContinuousOn ψ.evalAt (Set.Icc 0 R) := by
      have hfun : ψ.evalAt = fun t : ℝ ↦ ∑' n : ℕ, coeff n ψ * t ^ n := by
        ext t; rw [evalAt_def]; simp only [smul_eq_mul]
      rw [hfun]
      refine continuousOn_tsum (fun n ↦ (continuous_const.mul (continuous_pow n)).continuousOn)
        hsumR fun n t ht ↦ ?_
      rw [norm_mul, norm_pow, Real.norm_of_nonneg (hψ.hasNonnegCoeffs.coeff_nonneg n),
        Real.norm_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 n)
        (hψ.hasNonnegCoeffs.coeff_nonneg n)
    have hlim_eval : Tendsto ψ.evalAt (𝓝[<] R) (𝓝 (ψ.evalAt R)) :=
      (hcont_eval R ⟨hR_pos.le, le_rfl⟩).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hR_pos)
          Set.Ioo_subset_Icc_self))
    have hψR_pos : 0 < ψ.evalAt R := hψ.evalAt_pos_of_summable hR_pos.le hsumR
    have hratio_lim : Tendsto (fun t : ℝ ↦ t / ψ.evalAt t) (𝓝[<] R) (𝓝 (R / ψ.evalAt R)) :=
      (continuousWithinAt_id.tendsto).div hlim_eval hψR_pos.ne'
    have hmem_Icc : R / ψ.evalAt R ∈ Set.Icc 0 (rho ψ) := by
      refine ⟨div_nonneg hR_pos.le hψR_pos.le, le_of_tendsto hratio_lim ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hR_pos] with t ⟨ht0, htR⟩
      have ht_rad : ENNReal.ofReal t < ψ.radius := by
        rw [← hR_eq, ENNReal.ofReal_lt_ofReal_iff hR_pos]
        exact htR
      rw [rho_def]
      exact div_evalAt_le_apex_of_star hstar ht0.le ht_rad
    have hratio_within : Tendsto (fun t : ℝ ↦ t / ψ.evalAt t) (𝓝[<] R)
        (𝓝[Set.Icc 0 (rho ψ)] (R / ψ.evalAt R)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hratio_lim ?_
      filter_upwards [Ioo_mem_nhdsLT hR_pos] with t ⟨ht0, htR⟩
      have ht_rad : ENNReal.ofReal t < ψ.radius := by
        rw [← hR_eq, ENNReal.ofReal_lt_ofReal_iff hR_pos]
        exact htR
      refine ⟨div_nonneg ht0.le (hψ.evalAt_pos ht0.le ht_rad).le, ?_⟩
      rw [rho_def]
      exact div_evalAt_le_apex_of_star hstar ht0.le ht_rad
    have hg_lim : Tendsto (fun t : ℝ ↦ (lagrangeSolution ψ).evalAt (t / ψ.evalAt t) / t)
        (𝓝[<] R) (𝓝 ((lagrangeSolution ψ).evalAt (R / ψ.evalAt R) / R)) := by
      have hg_c := (continuousOn_evalAt_lagrangeSolution_Icc_rho hstar _ hmem_Icc).tendsto
      exact (hg_c.comp hratio_within).div
        (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds) hR_pos.ne'
    refine ⟨(lagrangeSolution ψ).evalAt (R / ψ.evalAt R) / R, hg_lim.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hR_pos] with t ⟨ht0, htR⟩
    have ht_rad : ENNReal.ofReal t < ψ.radius := by
      rw [← hR_eq, ENNReal.ofReal_lt_ofReal_iff hR_pos]
      exact htR
    exact (extinctionProb_eq_evalAt_lagrangeSolution_div hψ ht0 ht_rad).symm
  · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hR_pos] with t ⟨ht0, htR⟩
    have ht_rad : ENNReal.ofReal t < ψ.radius := by
      rw [← hR_eq, ENNReal.ofReal_lt_ofReal_iff hR_pos]
      exact htR
    exact (extinctionProb_eq_one_of_not_star hψ hstar ht0.le ht_rad).symm

/-- **Remark (finite-radius bounded ratio limit of $\psi$, `main.tex:819`)**: if
$\psi \in \mathcal{K}$ has $R_\psi < \infty$ and $\psi(t)/t$ remains bounded as
$t \uparrow R_\psi$, then $\lim_{t \uparrow R_\psi} \psi(t) = \psi(R_\psi) < \infty$. -/
theorem tendsto_evalAt_nhdsLT_of_radius_lt_top_of_bounded {ψ : ℝ⟦X⟧}
    (hψ : InKhinchinClass ψ) (hfin : ψ.radius < ⊤)
    (hbdd : ∃ C : ℝ, ∀ᶠ t : ℝ in nhdsLT ψ.radius, ψ.evalAt t / t ≤ C) :
    Tendsto ψ.evalAt (nhdsLT ψ.radius) (𝓝 (ψ.evalAt ψ.radius.toReal)) := by
  set R : ℝ := ψ.radius.toReal
  have hR_pos : 0 < R := ENNReal.toReal_pos hψ.radius_pos.ne' hfin.ne
  have hR_eq : ENNReal.ofReal R = ψ.radius := ENNReal.ofReal_toReal hfin.ne
  have hsumR : Summable (fun n : ℕ ↦ coeff n ψ * R ^ n) :=
    (tendsto_extinctionProb_nhdsLT_of_radius_lt_top_of_bounded hψ hfin hbdd).1
  have hcont_eval : ContinuousOn ψ.evalAt (Set.Icc 0 R) := by
    have hfun : ψ.evalAt = fun t : ℝ ↦ ∑' n : ℕ, coeff n ψ * t ^ n := by
      ext t; rw [evalAt_def]; simp only [smul_eq_mul]
    rw [hfun]
    refine continuousOn_tsum (fun n ↦ (continuous_const.mul (continuous_pow n)).continuousOn)
      hsumR fun n t ht ↦ ?_
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (hψ.hasNonnegCoeffs.coeff_nonneg n),
      Real.norm_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 n)
      (hψ.hasNonnegCoeffs.coeff_nonneg n)
  rw [← hR_eq, nhdsLT_ofReal hR_pos]
  exact (hcont_eval R ⟨hR_pos.le, le_rfl⟩).tendsto.mono_left
    (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hR_pos)
      Set.Ioo_subset_Icc_self))

end ContinuityAndBoundary

/-! ### Lemma 6.2, Theorem 2 (Jump Discontinuity at $\tau$), and Strict Monotonicity -/

section Lemma62AndTheorem2

/-- **Lemma 6.2 (`lemma: bound_q`, `main.tex:833-842`)**: for $\psi \in \mathcal{K}^\star$ and
every $t \in (0, R_\psi)$, $q(t) \le \tau / t$. -/
theorem extinctionProb_le_apex_div {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) {t : ℝ}
    (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) :
    extinctionProb ψ t ≤ apex ψ / t := by
  have hk := hψ.inKhinchinClass
  set r : ℝ := t / ψ.evalAt t
  set Rgt : ℝ := rho ψ / r
  have hψt : 0 < ψ.evalAt t := hk.evalAt_pos ht0.le htR
  have hr0 : 0 < r := div_pos ht0 hψt
  have h1_le : 1 ≤ Rgt := one_le_rho_div_of_star hψ ht0 htR
  have hc_nn : ∀ n : ℕ, 0 ≤ coeff n (rescaledLagrange ψ t) := fun n ↦ by
    rw [coeff_rescaledLagrange hk ht0 htR n]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg ((hasNonnegCoeffs_lagrangeSolution hk).coeff_nonneg n)
        (pow_nonneg ht0.le _)) (pow_nonneg hψt.le n)
  have hsum_Rgt : Summable fun n : ℕ ↦ coeff n (rescaledLagrange ψ t) * Rgt ^ n := by
    rw [← summable_nat_add_iff 1]
    have hcongr : (fun k : ℕ ↦ coeff (k + 1) (rescaledLagrange ψ t) * Rgt ^ (k + 1)) =
        fun k : ℕ ↦ (1 / t) * (coeff (k + 1) (lagrangeSolution ψ) * rho ψ ^ (k + 1)) := by
      ext k
      rw [coeff_rescaledLagrange hk ht0 htR (k + 1),
        ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero k)), Nat.add_sub_cancel]
      dsimp only [Rgt, r]
      rw [div_pow, div_pow]
      field_simp [ht0.ne', hψt.ne']
      ring
    rw [hcongr]
    exact ((summable_nat_add_iff 1).mpr (summable_coeff_lagrangeSolution_mul_rho_pow hψ)).mul_left
      (1 / t)
  have hsum_one : Summable fun n : ℕ ↦ coeff n (rescaledLagrange ψ t) * (1 : ℝ) ^ n := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (hc_nn n) (pow_nonneg zero_le_one n))
      (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one h1_le n) (hc_nn n))
      hsum_Rgt
  rw [extinctionProb_eq_evalAt_rescaledLagrange_one hk ht0 htR,
    ← evalAt_rescaledLagrange_radius_of_star hψ ht0 htR, evalAt_def, evalAt_def]
  refine hsum_one.tsum_le_tsum (fun n ↦ ?_) hsum_Rgt
  simpa only [smul_eq_mul] using
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one h1_le n) (hc_nn n)

/-- Strict supercritical bound $t q(t) < \tau$ for $\psi \in \mathcal{K}^\star$ and
$t \in (\tau, R_\psi)$. -/
theorem mul_extinctionProb_lt_apex_of_apex_lt {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) {t : ℝ}
    (htτ : apex ψ < t) (htR : ENNReal.ofReal t < ψ.radius) :
    t * extinctionProb ψ t < apex ψ := by
  have ht0 : 0 < t := (apex_pos hψ).trans htτ
  have hle : t * extinctionProb ψ t ≤ apex ψ :=
    (le_div_iff₀' ht0).mp (extinctionProb_le_apex_div hψ ht0 htR)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hk := hψ.inKhinchinClass
  have hq_pos : 0 < extinctionProb ψ t := extinctionProb_pos hk ht0.le htR
  have hψt_pos : 0 < ψ.evalAt t := hk.evalAt_pos ht0.le htR
  have hfp := evalAt_mul_extinctionProb_eq hk ht0.le htR
  rw [heq] at hfp
  have hdiv : t / ψ.evalAt t = apex ψ / ψ.evalAt (apex ψ) := by
    have hψτ_pos : 0 < ψ.evalAt (apex ψ) :=
      hk.evalAt_pos (apex_pos hψ).le (ofReal_apex_lt_radius hψ)
    rw [div_eq_div_iff hψt_pos.ne' hψτ_pos.ne', hfp, ← heq]
    ring
  exact (div_evalAt_lt_apex_of_star hψ ht0.le htR htτ.ne').ne hdiv

/-- Strict upper bound $q(t) < \tau / t$ for $\psi \in \mathcal{K}^\star$ and
$t \in (\tau, R_\psi)$. -/
theorem extinctionProb_lt_apex_div_of_apex_lt {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) {t : ℝ}
    (htτ : apex ψ < t) (htR : ENNReal.ofReal t < ψ.radius) :
    extinctionProb ψ t < apex ψ / t :=
  (lt_div_iff₀' ((apex_pos hψ).trans htτ)).mpr (mul_extinctionProb_lt_apex_of_apex_lt hψ htτ htR)

/-- Eq. (6.7) (`main.tex:872-873`): derivative of the Lagrange branch $g(r)$ for
$\psi \in \mathcal{K}^\star$ and $r \in [0, \rho)$:
$g'(r) = \frac{\psi(g(r))}{1 - r \psi'(g(r))}$ with $1 - r \psi'(g(r)) > 0$. -/
theorem deriv_evalAt_lagrangeSolution_of_star {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < rho ψ) :
    0 < 1 - r * (d⁄dX ψ).evalAt ((lagrangeSolution ψ).evalAt r) ∧
      HasDerivAt (lagrangeSolution ψ).evalAt
        (ψ.evalAt ((lagrangeSolution ψ).evalAt r) /
          (1 - r * (d⁄dX ψ).evalAt ((lagrangeSolution ψ).evalAt r))) r := by
  have hk := hψ.inKhinchinClass
  set g : ℝ⟦X⟧ := lagrangeSolution ψ
  set u : ℝ := g.evalAt r
  have hg_rad : g.radius = ENNReal.ofReal (rho ψ) := radius_lagrangeSolution_of_star hψ
  have hg_disc : g.OnOpenDisc (rho ψ) := onOpenDisc_of_ofReal_le_radius hg_rad.ge
  have hg_nn : HasNonnegCoeffs g := hasNonnegCoeffs_lagrangeSolution hk
  have hu0 : 0 ≤ u := evalAt_nonneg hg_disc hr0 hr
  have hsum_r : Summable fun n : ℕ ↦ coeff n g * r ^ n := by
    have hnorm : ‖r‖ < rho ψ := by rwa [Real.norm_of_nonneg hr0]
    simpa only [smul_eq_mul] using (hg_disc.hasSum_evalAt hnorm).summable
  have hsum_rho : Summable fun n : ℕ ↦ coeff n g * rho ψ ^ n :=
    summable_coeff_lagrangeSolution_mul_rho_pow hψ
  have hu_lt : u < apex ψ := by
    have hval_u : u = ∑' n : ℕ, coeff n g * r ^ n := by
      rw [show u = g.evalAt r from rfl, evalAt_def]; simp only [smul_eq_mul]
    have hval_τ : apex ψ = ∑' n : ℕ, coeff n g * rho ψ ^ n := by
      dsimp only [g]
      rw [← evalAt_lagrangeSolution_rho hψ, evalAt_def]; simp only [smul_eq_mul]
    rw [hval_u, hval_τ]
    have hlt1 : coeff 1 g * r ^ 1 < coeff 1 g * rho ψ ^ 1 := by
      dsimp only [g]
      rw [pow_one, pow_one, coeff_one_lagrangeSolution hk.isUnit_constantCoeff]
      exact mul_lt_mul_of_pos_left hr hk.coeff_zero_pos
    have hle_all : ∀ n : ℕ, coeff n g * r ^ n ≤ coeff n g * rho ψ ^ n := fun n ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr.le n) (hg_nn.coeff_nonneg n)
    have hdiff : HasSum (fun n : ℕ ↦ coeff n g * rho ψ ^ n - coeff n g * r ^ n)
        (∑' n : ℕ, coeff n g * rho ψ ^ n - ∑' n : ℕ, coeff n g * r ^ n) :=
      hsum_rho.hasSum.sub hsum_r.hasSum
    have hpos_diff : 0 < ∑' n : ℕ, coeff n g * rho ψ ^ n - ∑' n : ℕ, coeff n g * r ^ n := by
      rw [← hdiff.tsum_eq]
      exact hdiff.summable.tsum_pos (fun n ↦ sub_nonneg.mpr (hle_all n)) 1 (sub_pos.mpr hlt1)
    linarith
  have huR : ENNReal.ofReal u < ψ.radius :=
    (ENNReal.ofReal_le_ofReal hu_lt.le).trans_lt (ofReal_apex_lt_radius hψ)
  have hmul_eq : u = r * ψ.evalAt u := by
    refine evalAt_lagrangeSolution_eq_mul_real hk ?_
    rw [hg_rad, Real.eNorm_eq_ofReal hr0]
    exact (ENNReal.ofReal_lt_ofReal_iff (rho_pos hψ)).mpr hr
  have hden_pos : 0 < 1 - r * (d⁄dX ψ).evalAt u := by
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · norm_num
    · have hψu_pos : 0 < ψ.evalAt u := hk.evalAt_pos hu0 huR
      have hr_eq : r = u / ψ.evalAt u := (eq_div_iff hψu_pos.ne').mpr hmul_eq.symm
      have hm_lt : ψ.tiltedMean u < 1 := by
        rw [← tiltedMean_apex hψ]
        exact hk.strictMonoOn_tiltedMean ⟨hu0, huR⟩ ⟨(apex_pos hψ).le, ofReal_apex_lt_radius hψ⟩
          hu_lt
      have hterm_eq : r * (d⁄dX ψ).evalAt u = ψ.tiltedMean u := by
        rw [hr_eq, tiltedMean_def]
        ring
      rw [hterm_eq]
      exact sub_pos.mpr hm_lt
  refine ⟨hden_pos, ?_⟩
  have htabs_r : |r| < rho ψ := by rwa [abs_of_nonneg hr0]
  have hd_g : HasDerivAt g.evalAt ((d⁄dX g).evalAt r) r := hg_disc.hasDerivAt_evalAt htabs_r
  obtain ⟨R₀, huR₀, _, hdisc_ψ⟩ := hk.exists_onOpenDisc_gt huR
  have htabs_u : |u| < R₀ := by rwa [abs_of_nonneg hu0]
  have hd_ψ : HasDerivAt ψ.evalAt ((d⁄dX ψ).evalAt u) u := hdisc_ψ.hasDerivAt_evalAt htabs_u
  have hd_comp : HasDerivAt (fun x : ℝ ↦ x * ψ.evalAt (g.evalAt x))
      (1 * ψ.evalAt u + r * ((d⁄dX ψ).evalAt u * (d⁄dX g).evalAt r)) r :=
    (hasDerivAt_id r).mul (hd_ψ.comp r hd_g)
  have hball : Metric.ball (0 : ℝ) (rho ψ) ∈ 𝓝 r :=
    Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs])
  have hev_eq : g.evalAt =ᶠ[𝓝 r] fun x : ℝ ↦ x * ψ.evalAt (g.evalAt x) := by
    filter_upwards [hball] with x hx
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    refine evalAt_lagrangeSolution_eq_mul_real hk ?_
    change ‖x‖ₑ < g.radius
    rw [hg_rad, Real.eNorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_lt_ofReal_iff (rho_pos hψ)).mpr hx
  have hd_prod : HasDerivAt g.evalAt
      (1 * ψ.evalAt u + r * ((d⁄dX ψ).evalAt u * (d⁄dX g).evalAt r)) r :=
    hd_comp.congr_of_eventuallyEq hev_eq
  have heq_d : (d⁄dX g).evalAt r =
      ψ.evalAt u + r * ((d⁄dX ψ).evalAt u * (d⁄dX g).evalAt r) := by
    simpa only [one_mul] using hd_g.unique hd_prod
  have hmul : (d⁄dX g).evalAt r * (1 - r * (d⁄dX ψ).evalAt u) = ψ.evalAt u := by
    calc
      (d⁄dX g).evalAt r * (1 - r * (d⁄dX ψ).evalAt u)
          = (d⁄dX g).evalAt r - r * ((d⁄dX ψ).evalAt u * (d⁄dX g).evalAt r) := by ring
      _ = ψ.evalAt u := sub_eq_iff_eq_add.mpr heq_d
  have hsol : (d⁄dX g).evalAt r = ψ.evalAt u / (1 - r * (d⁄dX ψ).evalAt u) :=
    eq_div_of_mul_eq hden_pos.ne' hmul
  exact hsol ▸ hd_g

/-- **Theorem 2 (closed-form derivative, Eq. (6.8), `main.tex:853-857, 875-879`)**: for
$\psi \in \mathcal{K}^\star$ and $t \in (0, R_\psi) \setminus \{\tau\}$, `extinctionProb ψ` is
differentiable at $t$ with derivative
$$q'(t) = \frac{q(t)}{t}\left(\frac{1 - m_\psi(t)}{1 - m_\psi(t q(t))} - 1\right).$$ -/
theorem hasDerivAt_extinctionProb_of_ne_apex {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) {t : ℝ}
    (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) (htne : t ≠ apex ψ) :
    HasDerivAt (extinctionProb ψ)
      ((extinctionProb ψ t / t) *
        ((1 - ψ.tiltedMean t) / (1 - ψ.tiltedMean (t * extinctionProb ψ t)) - 1)) t := by
  have hk := hψ.inKhinchinClass
  rcases lt_or_gt_of_ne htne with htτ | htτ
  · have hq_eq : extinctionProb ψ t = 1 := extinctionProb_eq_one_of_le_apex hψ ht0.le htτ.le
    have hm_lt : ψ.tiltedMean t < 1 := by
      rw [← tiltedMean_apex hψ]
      exact hk.strictMonoOn_tiltedMean ⟨ht0.le, htR⟩
        ⟨(apex_pos hψ).le, ofReal_apex_lt_radius hψ⟩ htτ
    have hm_ne : 1 - ψ.tiltedMean t ≠ 0 := sub_ne_zero.mpr hm_lt.ne'
    have hval : (extinctionProb ψ t / t) *
        ((1 - ψ.tiltedMean t) / (1 - ψ.tiltedMean (t * extinctionProb ψ t)) - 1) = 0 := by
      rw [hq_eq, mul_one, div_self hm_ne, sub_self, mul_zero]
    rw [hval]
    have hev : extinctionProb ψ =ᶠ[𝓝 t] fun _ : ℝ ↦ (1 : ℝ) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo ⟨ht0, htτ⟩] with x hx
      exact extinctionProb_eq_one_of_le_apex hψ hx.1.le hx.2.le
    exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
  · set q : ℝ := extinctionProb ψ t
    set u : ℝ := t * q
    set r : ℝ := t / ψ.evalAt t
    have hψt : 0 < ψ.evalAt t := hk.evalAt_pos ht0.le htR
    have hq_pos : 0 < q := extinctionProb_pos hk ht0.le htR
    have hr0 : 0 ≤ r := div_nonneg ht0.le hψt.le
    have hr_lt : r < rho ψ := by
      rw [rho_def]
      exact div_evalAt_lt_apex_of_star hψ ht0.le htR htne
    obtain ⟨_, hd_g⟩ := deriv_evalAt_lagrangeSolution_of_star hψ hr0 hr_lt
    have hd_ratio := hasDerivAt_div_evalAt_eq_one_sub_tiltedMean hk ht0.le htR
    have hd_comp := hd_g.comp t hd_ratio
    have hd_quot := hd_comp.div (hasDerivAt_id t) ht0.ne'
    have hq_formula : (lagrangeSolution ψ).evalAt r / t = q :=
      (extinctionProb_eq_evalAt_lagrangeSolution_div hk ht0 htR).symm
    have hgr_eq_u : (lagrangeSolution ψ).evalAt r = u := by
      calc
        (lagrangeSolution ψ).evalAt r = t * ((lagrangeSolution ψ).evalAt r / t) := by
          field_simp [ht0.ne']
        _ = u := by rw [hq_formula]
    have hu0 : 0 ≤ u := mul_nonneg ht0.le hq_pos.le
    have hu_lt : u < apex ψ := mul_extinctionProb_lt_apex_of_apex_lt hψ htτ htR
    have huR : ENNReal.ofReal u < ψ.radius :=
      (ENNReal.ofReal_le_ofReal hu_lt.le).trans_lt (ofReal_apex_lt_radius hψ)
    have hψu : 0 < ψ.evalAt u := hk.evalAt_pos hu0 huR
    have hfp : ψ.evalAt u = q * ψ.evalAt t := evalAt_mul_extinctionProb_eq hk ht0.le htR
    have hmu_lt : ψ.tiltedMean u < 1 := by
      rw [← tiltedMean_apex hψ]
      exact hk.strictMonoOn_tiltedMean ⟨hu0, huR⟩
        ⟨(apex_pos hψ).le, ofReal_apex_lt_radius hψ⟩ hu_lt
    have hmu_ne : 1 - ψ.tiltedMean u ≠ 0 := sub_ne_zero.mpr hmu_lt.ne'
    have hrx_eq : r * (d⁄dX ψ).evalAt u = ψ.tiltedMean u := by
      rw [tiltedMean_def, hfp]
      dsimp only [r, u]
      field_simp [hψt.ne', hq_pos.ne']
    have hderiv_eq :
        ((ψ.evalAt ((lagrangeSolution ψ).evalAt r) /
            (1 - r * (d⁄dX ψ).evalAt ((lagrangeSolution ψ).evalAt r))) *
          ((1 - ψ.tiltedMean t) / ψ.evalAt t) * t -
          (lagrangeSolution ψ).evalAt r * 1) / t ^ 2 =
          (q / t) * ((1 - ψ.tiltedMean t) / (1 - ψ.tiltedMean u) - 1) := by
      rw [hgr_eq_u, hrx_eq, hfp]
      field_simp [ht0.ne', hψt.ne', hmu_ne]
      ring
    have hd_quot' : HasDerivAt (fun x : ℝ ↦ (lagrangeSolution ψ).evalAt (x / ψ.evalAt x) / x)
        ((q / t) * ((1 - ψ.tiltedMean t) / (1 - ψ.tiltedMean u) - 1)) t :=
      hd_quot.congr_deriv hderiv_eq
    obtain ⟨R₀, htR₀, hR₀, _⟩ := hk.exists_onOpenDisc_gt htR
    have hev_eq :
        extinctionProb ψ =ᶠ[𝓝 t] fun x : ℝ ↦ (lagrangeSolution ψ).evalAt (x / ψ.evalAt x) / x := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo ⟨ht0, htR₀⟩] with x ⟨hx0, hxR₀⟩
      have hxR : ENNReal.ofReal x < ψ.radius :=
        ((ENNReal.ofReal_lt_ofReal_iff (hx0.trans hxR₀)).mpr hxR₀).trans_le hR₀
      exact extinctionProb_eq_evalAt_lagrangeSolution_div hk hx0 hxR
    exact hd_quot'.congr_of_eventuallyEq hev_eq

/-- **Theorem 2 (differentiability away from the apex, `main.tex:847`)**: for
$\psi \in \mathcal{K}^\star$, `extinctionProb ψ` is differentiable on
$(0, R_\psi) \setminus \{\tau\}$. -/
theorem differentiableOn_extinctionProb_compl_apex {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) :
    DifferentiableOn ℝ (extinctionProb ψ)
      {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ψ.radius ∧ t ≠ apex ψ} :=
  fun _ ht ↦
    (hasDerivAt_extinctionProb_of_ne_apex hψ ht.1 ht.2.1
      ht.2.2).differentiableAt.differentiableWithinAt

/-- **Theorem 2 (left slope at the apex, `main.tex:851`)**: for $\psi \in \mathcal{K}^\star$,
$\lim_{t \uparrow \tau} \frac{q(t) - 1}{t - \tau} = 0$. -/
theorem tendsto_slope_extinctionProb_nhdsLT_apex {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) :
    Tendsto (fun t : ℝ ↦ (extinctionProb ψ t - 1) / (t - apex ψ)) (𝓝[<] (apex ψ)) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (apex_pos hψ)] with t ⟨ht0, htτ⟩
  rw [extinctionProb_eq_one_of_le_apex hψ ht0.le htτ.le, sub_self, zero_div]

private lemma tendsto_h_lhopital_at_apex {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) :
    Tendsto (fun x : ℝ ↦ (ψ.evalAt x / x - ψ.evalAt (apex ψ) / apex ψ) / (x - apex ψ) ^ 2)
      (𝓝[≠] (apex ψ)) (𝓝 ((ψ.tiltedVar (apex ψ) * ψ.evalAt (apex ψ) / (apex ψ) ^ 3) / 2)) := by
  have hk := hψ.inKhinchinClass
  have hτ0 : 0 < apex ψ := apex_pos hψ
  have hτR : ENNReal.ofReal (apex ψ) < ψ.radius := ofReal_apex_lt_radius hψ
  have hψτ : 0 < ψ.evalAt (apex ψ) := hk.evalAt_pos hτ0.le hτR
  obtain ⟨R₀, hτR₀, hR₀, hdisc⟩ := hk.exists_onOpenDisc_gt hτR
  let τ : ℝ := apex ψ
  let h : ℝ → ℝ := fun x ↦ ψ.evalAt x / x
  let h' : ℝ → ℝ := fun x ↦ (ψ.tiltedMean x - 1) * (ψ.evalAt x / x ^ 2)
  have hIoo_mem : Set.Ioo 0 R₀ ∈ 𝓝[≠] τ :=
    nhdsWithin_le_nhds (IsOpen.mem_nhds isOpen_Ioo ⟨hτ0, hτR₀⟩)
  have hh_deriv : ∀ᶠ x : ℝ in 𝓝[≠] τ, HasDerivAt (fun y : ℝ ↦ h y - h τ) (h' x) x := by
    filter_upwards [hIoo_mem] with x ⟨hx0, hxR₀⟩
    have hxR : ENNReal.ofReal x < ψ.radius :=
      ((ENNReal.ofReal_lt_ofReal_iff (hx0.trans hxR₀)).mpr hxR₀).trans_le hR₀
    have hψx : 0 < ψ.evalAt x := hk.evalAt_pos hx0.le hxR
    have hxabs : |x| < R₀ := by rwa [abs_of_pos hx0]
    have hd_eval := hdisc.hasDerivAt_evalAt hxabs
    have hd_div := (hd_eval.div (hasDerivAt_id x) hx0.ne').sub_const (h τ)
    refine hd_div.congr_deriv ?_
    dsimp only [h']
    rw [tiltedMean_def]
    simp only [id_eq]
    field_simp [hx0.ne', hψx.ne']
  have hden_deriv : ∀ᶠ x : ℝ in 𝓝[≠] τ,
      HasDerivAt (fun y : ℝ ↦ (y - τ) ^ 2) (2 * (x - τ)) x := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    refine (((hasDerivAt_id x).sub_const τ).pow 2).congr_deriv ?_
    norm_num
  have hden_ne : ∀ᶠ x : ℝ in 𝓝[≠] τ, 2 * (x - τ) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx)
  have hfa : Tendsto (fun x : ℝ ↦ h x - h τ) (𝓝[≠] τ) (𝓝 0) := by
    have hτabs : |τ| < R₀ := by rwa [abs_of_pos hτ0]
    have hcont : ContinuousAt h τ :=
      ((hdisc.hasDerivAt_evalAt hτabs).div (hasDerivAt_id τ) hτ0.ne').continuousAt
    simpa only [sub_self] using (hcont.sub_const (h τ)).mono_left nhdsWithin_le_nhds
  have hga : Tendsto (fun x : ℝ ↦ (x - τ) ^ 2) (𝓝[≠] τ) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ (x - τ) ^ 2) τ := by fun_prop
    simpa only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hslope_m : Tendsto (slope ψ.tiltedMean τ) (𝓝[≠] τ) (𝓝 (ψ.tiltedVar τ / τ)) :=
    hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_tiltedMean hdisc hτ0 hτR₀ hψτ.ne')
  have hcont_tail : ContinuousAt (fun x : ℝ ↦ ψ.evalAt x / (2 * x ^ 2)) τ := by
    have hτabs : |τ| < R₀ := by rwa [abs_of_pos hτ0]
    exact (hdisc.hasDerivAt_evalAt hτabs).continuousAt.div (by fun_prop)
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hτ0.ne'))
  have hprod_lim :
      Tendsto (fun x : ℝ ↦ slope ψ.tiltedMean τ x * (ψ.evalAt x / (2 * x ^ 2))) (𝓝[≠] τ)
        (𝓝 ((ψ.tiltedVar τ / τ) * (ψ.evalAt τ / (2 * τ ^ 2)))) :=
    hslope_m.mul (hcont_tail.tendsto.mono_left nhdsWithin_le_nhds)
  have hdiv_lim : Tendsto (fun x : ℝ ↦ h' x / (2 * (x - τ))) (𝓝[≠] τ)
      (𝓝 ((ψ.tiltedVar τ * ψ.evalAt τ / τ ^ 3) / 2)) := by
    have heq_val :
        (ψ.tiltedVar τ / τ) * (ψ.evalAt τ / (2 * τ ^ 2)) =
          (ψ.tiltedVar τ * ψ.evalAt τ / τ ^ 3) / 2 := by
      field_simp [hτ0.ne']
    rw [← heq_val]
    refine hprod_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    dsimp only [h']
    rw [slope_def_field, tiltedMean_apex hψ]
    field_simp [sub_ne_zero.mpr hx]
  exact HasDerivAt.lhopital_zero_nhdsNE hh_deriv hden_deriv hden_ne hfa hga hdiv_lim

private lemma tendsto_extinctionProb_nhdsGT_apex {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) :
    Tendsto (extinctionProb ψ) (𝓝[>] (apex ψ)) (𝓝 1) := by
  have hk := hψ.inKhinchinClass
  have hτ0 : 0 < apex ψ := apex_pos hψ
  have hτR : ENNReal.ofReal (apex ψ) < ψ.radius := ofReal_apex_lt_radius hψ
  obtain ⟨R₀, hτR₀, hR₀, _⟩ := hk.exists_onOpenDisc_gt hτR
  have hq_cont : ContinuousWithinAt (extinctionProb ψ)
      {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ψ.radius} (apex ψ) :=
    continuousOn_extinctionProb hk (apex ψ) ⟨hτ0.le, hτR⟩
  have hS_mem : {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ψ.radius} ∈ 𝓝 (apex ψ) := by
    refine Filter.mem_of_superset (IsOpen.mem_nhds isOpen_Ioo ⟨hτ0, hτR₀⟩) fun x hx ↦ ?_
    exact ⟨hx.1.le, ((ENNReal.ofReal_lt_ofReal_iff (hx.1.trans hx.2)).mpr hx.2).trans_le hR₀⟩
  have hca : ContinuousAt (extinctionProb ψ) (apex ψ) := hq_cont.continuousAt hS_mem
  have hqτ : extinctionProb ψ (apex ψ) = 1 := extinctionProb_eq_one_of_le_apex hψ hτ0.le le_rfl
  simpa only [hqτ] using hca.tendsto.mono_left nhdsWithin_le_nhds

private lemma eventually_mul_extinctionProb_lt_apex_nhdsGT {ψ : ℝ⟦X⟧}
    (hψ : InKhinchinStarClass ψ) :
    ∀ᶠ t : ℝ in 𝓝[>] (apex ψ), t * extinctionProb ψ t < apex ψ := by
  have hτ0 : 0 < apex ψ := apex_pos hψ
  obtain ⟨R₀, hτR₀, hR₀, _⟩ := hψ.inKhinchinClass.exists_onOpenDisc_gt (ofReal_apex_lt_radius hψ)
  filter_upwards [Ioo_mem_nhdsGT hτR₀] with t ⟨htτ, htR₀⟩
  have htR : ENNReal.ofReal t < ψ.radius :=
    ((ENNReal.ofReal_lt_ofReal_iff ((hτ0.trans htτ).trans htR₀)).mpr htR₀).trans_le hR₀
  exact mul_extinctionProb_lt_apex_of_apex_lt hψ htτ htR

private lemma tendsto_mul_extinctionProb_nhdsNE_apex {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) :
    Tendsto (fun t : ℝ ↦ t * extinctionProb ψ t) (𝓝[>] (apex ψ)) (𝓝[≠] (apex ψ)) := by
  have hu_lim : Tendsto (fun t : ℝ ↦ t * extinctionProb ψ t) (𝓝[>] (apex ψ)) (𝓝 (apex ψ)) := by
    have hmul := (continuousWithinAt_id.tendsto).mul (tendsto_extinctionProb_nhdsGT_apex hψ)
    simpa only [id_eq, mul_one] using hmul
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
    ((eventually_mul_extinctionProb_lt_apex_nhdsGT hψ).mono fun _ h ↦ h.ne)

private lemma tendsto_mul_extinctionProb_sub_apex_div {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) :
    Tendsto (fun t : ℝ ↦ (t * extinctionProb ψ t - apex ψ) / (t - apex ψ))
      (𝓝[>] (apex ψ)) (𝓝 (-1)) := by
  set τ : ℝ := apex ψ
  have hk := hψ.inKhinchinClass
  have hτ0 : 0 < τ := apex_pos hψ
  have hτR : ENNReal.ofReal τ < ψ.radius := ofReal_apex_lt_radius hψ
  obtain ⟨R₀, hτR₀, hR₀, _⟩ := hk.exists_onOpenDisc_gt hτR
  set c : ℝ := ψ.tiltedVar τ * ψ.evalAt τ / τ ^ 3
  have hc_pos : 0 < c := by
    have hψτ : 0 < ψ.evalAt τ := hk.evalAt_pos hτ0.le hτR
    have hvar : 0 < ψ.tiltedVar τ := hk.tiltedVar_pos hτ0 hτR
    positivity
  have hlhop := tendsto_h_lhopital_at_apex hψ
  have hlhop_gt : Tendsto (fun x : ℝ ↦ (ψ.evalAt x / x - ψ.evalAt τ / τ) / (x - τ) ^ 2)
      (𝓝[>] τ) (𝓝 (c / 2)) :=
    hlhop.mono_left (nhdsWithin_mono τ fun _ h ↦ ne_of_gt h)
  let u : ℝ → ℝ := fun t ↦ t * extinctionProb ψ t
  have hIoo_mem : Set.Ioo τ R₀ ∈ 𝓝[>] τ := Ioo_mem_nhdsGT hτR₀
  have hu_ne : ∀ᶠ t : ℝ in 𝓝[>] τ, u t < τ := eventually_mul_extinctionProb_lt_apex_nhdsGT hψ
  have hu_nhdsNE : Tendsto u (𝓝[>] τ) (𝓝[≠] τ) := tendsto_mul_extinctionProb_nhdsNE_apex hψ
  have hlhop_u : Tendsto (fun t : ℝ ↦ (ψ.evalAt (u t) / u t - ψ.evalAt τ / τ) / (u t - τ) ^ 2)
      (𝓝[>] τ) (𝓝 (c / 2)) :=
    hlhop.comp hu_nhdsNE
  have hu_pos_ev : ∀ᶠ t : ℝ in 𝓝[>] τ,
      0 < (ψ.evalAt (u t) / u t - ψ.evalAt τ / τ) / (u t - τ) ^ 2 :=
    hlhop_u.eventually (lt_mem_nhds (half_pos hc_pos))
  have hsq_lim : Tendsto (fun t : ℝ ↦ ((u t - τ) / (t - τ)) ^ 2) (𝓝[>] τ) (𝓝 1) := by
    have hdiv := hlhop_gt.div hlhop_u (half_pos hc_pos).ne'
    rw [div_self (half_pos hc_pos).ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hIoo_mem, hu_pos_ev] with t ⟨htτ, htR₀⟩ hden_pos
    have ht0 : 0 < t := hτ0.trans htτ
    have htR : ENNReal.ofReal t < ψ.radius :=
      ((ENNReal.ofReal_lt_ofReal_iff (ht0.trans htR₀)).mpr htR₀).trans_le hR₀
    have hq_pos : 0 < extinctionProb ψ t := extinctionProb_pos hk ht0.le htR
    have hh_eq : ψ.evalAt (u t) / u t = ψ.evalAt t / t := by
      dsimp only [u]
      rw [evalAt_mul_extinctionProb_eq hk ht0.le htR]
      field_simp [ht0.ne', hq_pos.ne']
    have hnum_ne : ψ.evalAt (u t) / u t - ψ.evalAt τ / τ ≠ 0 := by
      intro hz
      rw [hz, zero_div] at hden_pos
      exact lt_irrefl 0 hden_pos
    have ht_ne : t - τ ≠ 0 := sub_ne_zero.mpr htτ.ne'
    have hut_ne : u t - τ ≠ 0 :=
      sub_ne_zero.mpr (mul_extinctionProb_lt_apex_of_apex_lt hψ htτ htR).ne
    rw [Pi.div_apply]
    rw [hh_eq] at hnum_ne ⊢
    field_simp [ht_ne, hut_ne]
    exact div_self fun h ↦ hnum_ne (by rw [div_sub_div _ _ ht0.ne' hτ0.ne', h, zero_div])
  have hsqrt_lim :
      Tendsto (fun t : ℝ ↦ -Real.sqrt (((u t - τ) / (t - τ)) ^ 2)) (𝓝[>] τ) (𝓝 (-1)) := by
    have hs := (Real.continuous_sqrt.tendsto 1).comp hsq_lim
    simpa only [Function.comp_apply, Real.sqrt_one] using hs.neg
  refine hsqrt_lim.congr' ?_
  filter_upwards [hIoo_mem, hu_ne] with t ⟨htτ, _⟩ hut_lt
  have hneg : (u t - τ) / (t - τ) ≤ 0 :=
    (div_neg_of_neg_of_pos (sub_neg.mpr hut_lt) (sub_pos.mpr htτ)).le
  rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hneg, neg_neg]

/-- **Theorem 2 (right slope at the apex, `main.tex:849`)**: for $\psi \in \mathcal{K}^\star$,
$\lim_{t \downarrow \tau} \frac{q(t) - 1}{t - \tau} = -\frac{2}{\tau}$. -/
theorem tendsto_slope_extinctionProb_nhdsGT_apex {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) :
    Tendsto (fun t : ℝ ↦ (extinctionProb ψ t - 1) / (t - apex ψ))
      (𝓝[>] (apex ψ)) (𝓝 (-2 / apex ψ)) := by
  set τ : ℝ := apex ψ
  have hτ0 : 0 < τ := apex_pos hψ
  have hratio : Tendsto (fun t : ℝ ↦ ((t * extinctionProb ψ t - τ) / (t - τ) - 1) / t)
      (𝓝[>] τ) (𝓝 (-2 / τ)) := by
    have hnum := (tendsto_mul_extinctionProb_sub_apex_div hψ).sub_const 1
    have hdiv := hnum.div (continuousWithinAt_id.tendsto) hτ0.ne'
    simp only [id_eq] at hdiv
    have heq : (-1 - 1 : ℝ) / τ = -2 / τ := by ring
    rwa [heq] at hdiv
  refine hratio.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_add_one τ)] with t ⟨htτ, _⟩
  have ht0 : 0 < t := hτ0.trans htτ
  have hsub : t - τ ≠ 0 := sub_ne_zero.mpr htτ.ne'
  field_simp [ht0.ne', hsub]
  ring

/-- **Theorem 2 (right derivative limit at the apex, `main.tex:919-921`)**: for
$\psi \in \mathcal{K}^\star$, $\lim_{t \downarrow \tau} q'(t) = -\frac{2}{\tau}$. -/
theorem tendsto_deriv_extinctionProb_nhdsGT_apex {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) :
    Tendsto (deriv (extinctionProb ψ)) (𝓝[>] (apex ψ)) (𝓝 (-2 / apex ψ)) := by
  have hk := hψ.inKhinchinClass
  have hτ0 : 0 < apex ψ := apex_pos hψ
  have hτR : ENNReal.ofReal (apex ψ) < ψ.radius := ofReal_apex_lt_radius hψ
  have hψτ : 0 < ψ.evalAt (apex ψ) := hk.evalAt_pos hτ0.le hτR
  obtain ⟨R₀, hτR₀, hR₀, hdisc⟩ := hk.exists_onOpenDisc_gt hτR
  set τ : ℝ := apex ψ
  have hIoo_mem : Set.Ioo τ R₀ ∈ 𝓝[>] τ := Ioo_mem_nhdsGT hτR₀
  have hq_lim : Tendsto (extinctionProb ψ) (𝓝[>] τ) (𝓝 1) :=
    tendsto_extinctionProb_nhdsGT_apex hψ
  let u : ℝ → ℝ := fun t ↦ t * extinctionProb ψ t
  have hu_lt : ∀ᶠ t : ℝ in 𝓝[>] τ, u t < τ := eventually_mul_extinctionProb_lt_apex_nhdsGT hψ
  have hu_nhdsNE : Tendsto u (𝓝[>] τ) (𝓝[≠] τ) := tendsto_mul_extinctionProb_nhdsNE_apex hψ
  set m' : ℝ := ψ.tiltedVar τ / τ
  have hm'_pos : 0 < m' := div_pos (hk.tiltedVar_pos hτ0 hτR) hτ0
  have hslope : Tendsto (slope ψ.tiltedMean τ) (𝓝[≠] τ) (𝓝 m') :=
    hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_tiltedMean hdisc hτ0 hτR₀ hψτ.ne')
  have hslope_t : Tendsto (slope ψ.tiltedMean τ) (𝓝[>] τ) (𝓝 m') :=
    hslope.mono_left (nhdsWithin_mono τ fun _ h ↦ ne_of_gt h)
  have hslope_u : Tendsto (fun t : ℝ ↦ slope ψ.tiltedMean τ (u t)) (𝓝[>] τ) (𝓝 m') :=
    hslope.comp hu_nhdsNE
  have hinv_ratio : Tendsto (fun t : ℝ ↦ ((u t - τ) / (t - τ))⁻¹) (𝓝[>] τ) (𝓝 (-1)) := by
    have hi := (tendsto_mul_extinctionProb_sub_apex_div hψ).inv₀ (by norm_num)
    rwa [inv_neg, inv_one] at hi
  have hfront : Tendsto (fun t : ℝ ↦ extinctionProb ψ t / t) (𝓝[>] τ) (𝓝 (1 / τ)) :=
    hq_lim.div (continuousWithinAt_id.tendsto) hτ0.ne'
  have hquot_mean : Tendsto (fun t : ℝ ↦
      (slope ψ.tiltedMean τ t / slope ψ.tiltedMean τ (u t)) * ((u t - τ) / (t - τ))⁻¹)
      (𝓝[>] τ) (𝓝 (-1)) := by
    have hmul := (hslope_t.div hslope_u hm'_pos.ne').mul hinv_ratio
    simpa only [Pi.div_apply, Pi.mul_apply, div_self hm'_pos.ne', one_mul] using hmul
  have hbig : Tendsto (fun t : ℝ ↦
      (extinctionProb ψ t / t) *
        ((slope ψ.tiltedMean τ t / slope ψ.tiltedMean τ (u t)) * ((u t - τ) / (t - τ))⁻¹ - 1))
      (𝓝[>] τ) (𝓝 (-2 / τ)) := by
    have hsub := hquot_mean.sub_const (1 : ℝ)
    have hmul := hfront.mul hsub
    have heq : (1 / τ) * (-1 - 1 : ℝ) = -2 / τ := by ring
    rwa [heq] at hmul
  refine hbig.congr' ?_
  filter_upwards [hIoo_mem, hu_lt] with t ⟨htτ, htR₀⟩ hut_lt
  have ht0 : 0 < t := hτ0.trans htτ
  have htR : ENNReal.ofReal t < ψ.radius :=
    ((ENNReal.ofReal_lt_ofReal_iff (ht0.trans htR₀)).mpr htR₀).trans_le hR₀
  rw [(hasDerivAt_extinctionProb_of_ne_apex hψ ht0 htR htτ.ne').deriv]
  have hu0 : 0 ≤ u t := mul_nonneg ht0.le (extinctionProb_nonneg ψ t)
  have huR : ENNReal.ofReal (u t) < ψ.radius :=
    (ENNReal.ofReal_le_ofReal hut_lt.le).trans_lt hτR
  have hmu_lt : ψ.tiltedMean (t * extinctionProb ψ t) < 1 := by
    rw [← tiltedMean_apex hψ]
    exact hk.strictMonoOn_tiltedMean ⟨hu0, huR⟩ ⟨hτ0.le, hτR⟩ hut_lt
  have hmu_ne : 1 - ψ.tiltedMean (t * extinctionProb ψ t) ≠ 0 := sub_ne_zero.mpr hmu_lt.ne'
  have ht_sub : t - τ ≠ 0 := sub_ne_zero.mpr htτ.ne'
  have hu_sub : t * extinctionProb ψ t - τ ≠ 0 := sub_ne_zero.mpr hut_lt.ne
  have hm_u_sub : ψ.tiltedMean (t * extinctionProb ψ t) - 1 ≠ 0 := sub_ne_zero.mpr hmu_lt.ne
  have hratio_eq :
      ((ψ.tiltedMean t - 1) / (t - τ) /
        ((ψ.tiltedMean (t * extinctionProb ψ t) - 1) /
          (t * extinctionProb ψ t - τ))) *
        ((t * extinctionProb ψ t - τ) / (t - τ))⁻¹ =
        (1 - ψ.tiltedMean t) / (1 - ψ.tiltedMean (t * extinctionProb ψ t)) := by
    rw [div_div_eq_mul_div, inv_div]
    field_simp [ht_sub, hu_sub, hm_u_sub, hmu_ne]
    ring
  dsimp only [u]
  rw [slope_def_field, slope_def_field, tiltedMean_apex hψ, hratio_eq]

/-- **Theorem 2 (non-differentiability at the apex, `main.tex:867`)**: for
$\psi \in \mathcal{K}^\star$, `extinctionProb ψ` is not differentiable at
$\tau = \mathrm{apex}\,\psi$. -/
theorem not_differentiableAt_extinctionProb_apex {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) :
    ¬ DifferentiableAt ℝ (extinctionProb ψ) (apex ψ) := by
  intro hd
  have hslope : Tendsto (slope (extinctionProb ψ) (apex ψ)) (𝓝[≠] (apex ψ))
      (𝓝 (deriv (extinctionProb ψ) (apex ψ))) :=
    hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
  have hqτ : extinctionProb ψ (apex ψ) = 1 :=
    extinctionProb_eq_one_of_le_apex hψ (apex_pos hψ).le le_rfl
  have hslope_eq : slope (extinctionProb ψ) (apex ψ) =
      fun t : ℝ ↦ (extinctionProb ψ t - 1) / (t - apex ψ) := by
    ext t
    rw [slope_def_field, hqτ]
  rw [hslope_eq] at hslope
  have hleft : deriv (extinctionProb ψ) (apex ψ) = 0 :=
    tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono _ fun _ h ↦ ne_of_lt h))
      (tendsto_slope_extinctionProb_nhdsLT_apex hψ)
  have hright : deriv (extinctionProb ψ) (apex ψ) = -2 / apex ψ :=
    tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h))
      (tendsto_slope_extinctionProb_nhdsGT_apex hψ)
  have hzero : -2 / apex ψ = 0 := hright.symm.trans hleft
  exact div_ne_zero (by norm_num) (apex_pos hψ).ne' hzero

/-- **Remark (negative derivative on $(\tau, R_\psi)$, `main.tex:925-932`)**: for
$\psi \in \mathcal{K}^\star$ and $t \in (\tau, R_\psi)$, $q'(t) < 0$. -/
theorem deriv_extinctionProb_neg_of_apex_lt {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) {t : ℝ}
    (htτ : apex ψ < t) (htR : ENNReal.ofReal t < ψ.radius) :
    deriv (extinctionProb ψ) t < 0 := by
  have hk := hψ.inKhinchinClass
  have ht0 : 0 < t := (apex_pos hψ).trans htτ
  rw [(hasDerivAt_extinctionProb_of_ne_apex hψ ht0 htR htτ.ne').deriv]
  have hq_pos : 0 < extinctionProb ψ t := extinctionProb_pos hk ht0.le htR
  have hm_gt : 1 < ψ.tiltedMean t := by
    rw [← tiltedMean_apex hψ]
    exact hk.strictMonoOn_tiltedMean ⟨(apex_pos hψ).le, ofReal_apex_lt_radius hψ⟩
      ⟨ht0.le, htR⟩ htτ
  have hu_lt : t * extinctionProb ψ t < apex ψ := mul_extinctionProb_lt_apex_of_apex_lt hψ htτ htR
  have hu0 : 0 ≤ t * extinctionProb ψ t := mul_nonneg ht0.le hq_pos.le
  have huR : ENNReal.ofReal (t * extinctionProb ψ t) < ψ.radius :=
    (ENNReal.ofReal_le_ofReal hu_lt.le).trans_lt (ofReal_apex_lt_radius hψ)
  have hmu_lt : ψ.tiltedMean (t * extinctionProb ψ t) < 1 := by
    rw [← tiltedMean_apex hψ]
    exact hk.strictMonoOn_tiltedMean ⟨hu0, huR⟩
      ⟨(apex_pos hψ).le, ofReal_apex_lt_radius hψ⟩ hu_lt
  have hquot_neg : (1 - ψ.tiltedMean t) / (1 - ψ.tiltedMean (t * extinctionProb ψ t)) < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hm_gt) (sub_pos.mpr hmu_lt)
  exact mul_neg_of_pos_of_neg (div_pos hq_pos ht0) (by linarith)

/-- **Remark (strict decrease on $[\tau, R_\psi)$, `main.tex:931`)**: for
$\psi \in \mathcal{K}^\star$, $q(t)$ is strictly decreasing on $\{t : \tau \le t < R_\psi\}$. -/
theorem strictAntiOn_extinctionProb {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) :
    StrictAntiOn (extinctionProb ψ) {t : ℝ | apex ψ ≤ t ∧ ENNReal.ofReal t < ψ.radius} := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hk := hψ.inKhinchinClass
  have hcont : ContinuousOn (extinctionProb ψ) (Set.Icc t₁ t₂) := by
    refine (continuousOn_extinctionProb hk).mono fun t ht ↦ ?_
    exact ⟨(apex_pos hψ).le.trans (ht₁.1.trans ht.1),
      (ENNReal.ofReal_le_ofReal ht.2).trans_lt ht₂.2⟩
  refine strictAntiOn_of_deriv_neg (convex_Icc t₁ t₂) hcont (fun t ht ↦ ?_)
    ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  rw [interior_Icc] at ht
  exact deriv_extinctionProb_neg_of_apex_lt hψ (ht₁.1.trans_lt ht.1)
    ((ENNReal.ofReal_le_ofReal ht.2.le).trans_lt ht₂.2)

end Lemma62AndTheorem2

end Papers.arxiv_2506_18370
