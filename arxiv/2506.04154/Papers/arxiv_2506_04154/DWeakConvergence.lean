module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armando W. Gutiérrez, Olavi Nevanlinna,
   "Metric functionals and weak convergence", arXiv:2506.04154 (v1),
   https://arxiv.org/abs/2506.04154, DOI: https://doi.org/10.4171/zaa/1828. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Horofunction.Normed
public import Mathlib.Analysis.Convex.Uniform
public import Papers.arxiv_2506_04154.Defs
public import Papers.arxiv_2506_04154.MetricFunctionals
public import Papers.arxiv_2506_04154.SequenceExamples

import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Properties and Examples of $d$-Weak Convergence

Formalization of Section 2.3 (sequential compactness and compact-space metric compactifications)
and Section 3 (basepoint invariance, lower bounds, alternating sequences, discrete metric spaces,
closed balls, metric hulls, strong vs. $d$-weak convergence in proper and uniformly convex spaces,
$\ell_1$ subset examples, and $\Delta$-convergence vs. $d$-weak convergence) from
Armando W. Gutiérrez and Olavi Nevanlinna, *Metric functionals and weak convergence*
(`dWeakConvergence.tex`, `arXiv:2506.04154v1`).

## Main declarations

Inside `namespace Papers.arxiv_2506_04154`:
- **Separable sequential compactness and compact spaces**:
  `exists_subseq_tendsto_metricInternalMap`,
  `closure_range_metricInternalMap_eq_range_of_compactSpace`.
- **Basepoint invariance and distance lower bound**:
  `metricInternalMap_eq_add_base_shift`,
  `sub_apply_mem_closure_range_metricInternalMap`,
  `exists_eq_add_apply_mem_closure_range_metricInternalMap`,
  `dWeakTendstoAt_iff_dWeakTendstoAt`, `dWeakTendsto_iff_dWeakTendstoAt`,
  `dWeakTendsto_iff_dWeakTendstoAt_self`, `dist_le_liminf_of_dWeakTendsto`.
- **Alternating sequences and discrete metric spaces**:
  `not_dWeakTendsto_of_frequently_eq`, `not_dWeakTendsto_alternating`,
  `IsDiscreteMetric`, `DiscreteMetric`,
  `closure_range_metricInternalMap_eq_insert_zero_of_isDiscreteMetric`,
  `eventually_eq_iff_tendsto_of_isDiscreteMetric`,
  `dWeakTendsto_of_eventually_eq`,
  `dWeakTendsto_of_unique_frequently_eq_of_isDiscreteMetric`,
  `dWeakLimits_eq_singleton_of_unique_frequently_eq_of_isDiscreteMetric`,
  `exists_dWeakTendsto_not_tendsto_of_isDiscreteMetric`,
  `exists_dWeakTendsto_not_tendsto_discreteMetric_nat`,
  `dWeakTendsto_of_forall_not_frequently_eq_of_isDiscreteMetric`,
  `dWeakLimits_eq_univ_of_forall_not_frequently_eq_of_isDiscreteMetric`.
- **$d$-weakly closed balls, metric hulls, and discrete hulls**:
  `isSeqClosed_dWeak_closedBall`, `isSeqClosed_dWeak_metricHull`,
  `metricHull_eq_self_of_subsingleton`,
  `metricHull_eq_univ_of_isDiscreteMetric_of_nontrivial`,
  `metricHull_eq_self_or_univ_of_isDiscreteMetric`.
- **Relations between strong and $d$-weak convergence**:
  `dWeakTendsto_of_tendsto`, `tendsto_of_dWeakTendsto_of_properSpace`,
  `tendsto_of_dWeakTendsto_closedBall_uniformConvexSpace`,
  `tendsto_of_dWeakTendsto_uniformConvexSpace`.
- **$\ell_1$ subset examples and $\Delta$-convergence comparison**:
  `lpOneZeroBasisSet`, `closure_range_metricInternalMap_lpOneZeroBasisSet`,
  `dWeakLimits_lpOneZeroBasisSet_single`,
  `tendsto_metricInternalMap_closedBall_lpOne_half_single`,
  `mem_dWeakLimits_closedBall_lpOne_half_single_iff`,
  `deltaTendsto_lpOne_single`, `not_dWeakTendsto_lpOne_single`.

## Source correspondence

In `dWeakConvergence.tex` (`arXiv:2506.04154v1`):
- Proposition 2.4 (lines 286--316): `exists_subseq_tendsto_metricInternalMap`.
- Section 2.3 compact-space remark (lines 318--320):
  `closure_range_metricInternalMap_eq_range_of_compactSpace`.
- Proposition 3.1 (lines 564--590) and Remark 3.2 (lines 592--600):
  `metricInternalMap_eq_add_base_shift`, `sub_apply_mem_closure_range_metricInternalMap`,
  `exists_eq_add_apply_mem_closure_range_metricInternalMap`, `dWeakTendstoAt_iff_dWeakTendstoAt`,
  `dWeakTendsto_iff_dWeakTendstoAt`, `dWeakTendsto_iff_dWeakTendstoAt_self`.
- Proposition 3.3 (`\label{eq:LimInfBoundedBelow}`, lines 605--617):
  `dist_le_liminf_of_dWeakTendsto`.
- Proposition 3.5 (lines 625--639): `not_dWeakTendsto_alternating`.
- Proposition 3.6 (lines 641--663):
  `closure_range_metricInternalMap_eq_insert_zero_of_isDiscreteMetric`,
  `eventually_eq_iff_tendsto_of_isDiscreteMetric`, `dWeakTendsto_of_eventually_eq`,
  `not_dWeakTendsto_of_frequently_eq`,
  `dWeakTendsto_of_unique_frequently_eq_of_isDiscreteMetric`,
  `dWeakLimits_eq_singleton_of_unique_frequently_eq_of_isDiscreteMetric`,
  `exists_dWeakTendsto_not_tendsto_of_isDiscreteMetric`,
  `exists_dWeakTendsto_not_tendsto_discreteMetric_nat`,
  `dWeakTendsto_of_forall_not_frequently_eq_of_isDiscreteMetric`,
  `dWeakLimits_eq_univ_of_forall_not_frequently_eq_of_isDiscreteMetric`.
- Proposition 3.7 (lines 665--682): `isSeqClosed_dWeak_closedBall`.
- Remark 3.8 (lines 684--688): `isSeqClosed_dWeak_metricHull`.
- Example 3.9 (lines 690--700): `metricHull_eq_self_of_subsingleton`,
  `metricHull_eq_univ_of_isDiscreteMetric_of_nontrivial`,
  `metricHull_eq_self_or_univ_of_isDiscreteMetric`.
- Proposition 3.10 (lines 704--717): `dWeakTendsto_of_tendsto`.
- Proposition 3.11 (lines 725--740): `tendsto_of_dWeakTendsto_of_properSpace`.
- Proposition 3.13 (lines 787--828) and Remark 3.14 (lines 830--834):
  `tendsto_of_dWeakTendsto_closedBall_uniformConvexSpace`,
  `tendsto_of_dWeakTendsto_uniformConvexSpace`.
- Example 3.17 (lines 865--870): `closure_range_metricInternalMap_lpOneZeroBasisSet`,
  `dWeakLimits_lpOneZeroBasisSet_single`.
- Example 3.18 (lines 872--880): `tendsto_metricInternalMap_closedBall_lpOne_half_single`,
  `mem_dWeakLimits_closedBall_lpOne_half_single_iff`.
- Section 3 conclusion ($\Delta$-convergence vs. $d$-weak convergence on $\ell_1$,
  lines 882--894): `deltaTendsto_lpOne_single`, `not_dWeakTendsto_lpOne_single`.

(Remark 3.4 on weakly convergent sequences in normed spaces is formalized in
`Papers/arxiv_2506_04154/MainTheorems.lean`, and Example 3.16 on the closed unit ball of
$\ell_2$ is formalized in `Papers/arxiv_2506_04154/HilbertBallExamples.lean`.)

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_04154

/-! ### Internal `EReal` lower-limit helpers -/

private lemma ereal_add_liminf_const_le (u : ℕ → ℝ) (c : ℝ) :
    Filter.liminf (fun n ↦ (u n : EReal)) atTop + (c : EReal) ≤
      Filter.liminf (fun n ↦ ((u n + c : ℝ) : EReal)) atTop := by
  have hconst : Filter.liminf (fun _ : ℕ ↦ (c : EReal)) atTop = (c : EReal) :=
    liminf_const (c : EReal)
  calc Filter.liminf (fun n ↦ (u n : EReal)) atTop + (c : EReal)
      = Filter.liminf (fun n ↦ (u n : EReal)) atTop +
          Filter.liminf (fun _ : ℕ ↦ (c : EReal)) atTop := by rw [hconst]
    _ ≤ Filter.liminf (fun n ↦ (u n : EReal) + (c : EReal)) atTop := EReal.le_liminf_add
    _ = Filter.liminf (fun n ↦ ((u n + c : ℝ) : EReal)) atTop := by
          simp_rw [← EReal.coe_add]

private lemma ereal_liminf_add_const (u : ℕ → ℝ) (c : ℝ) :
    Filter.liminf (fun n ↦ ((u n + c : ℝ) : EReal)) atTop =
      Filter.liminf (fun n ↦ (u n : EReal)) atTop + (c : EReal) := by
  refine le_antisymm ?_ (ereal_add_liminf_const_le u c)
  have hsub := ereal_add_liminf_const_le (fun n ↦ u n + c) (-c)
  simp only [add_neg_cancel_right] at hsub
  have hadd := add_le_add_left hsub (c : EReal)
  have hcancel : ∀ e : EReal, e + ((-c : ℝ) : EReal) + (c : EReal) = e := by
    intro e
    cases e using EReal.rec with
    | bot => simp
    | top => simp
    | coe r =>
      rw [← EReal.coe_add, ← EReal.coe_add]
      congr 1
      ring
  simpa only [add_comm (c : EReal), hcancel] using hadd

private lemma ereal_liminf_le_of_frequently_le {u : ℕ → ℝ} {c : ℝ}
    (h : ∃ᶠ n in atTop, u n ≤ c) :
    Filter.liminf (fun n ↦ (u n : EReal)) atTop ≤ (c : EReal) := by
  by_contra hlt
  push Not at hlt
  have hev := Filter.eventually_lt_of_lt_liminf hlt
  obtain ⟨n, hn1, hn2⟩ := (h.and_eventually hev).exists
  exact not_lt_of_ge hn1 (EReal.coe_lt_coe_iff.mp hn2)

private lemma ereal_le_liminf_of_eventually_le {u : ℕ → ℝ} {c : ℝ}
    (h : ∀ᶠ n in atTop, c ≤ u n) :
    (c : EReal) ≤ Filter.liminf (fun n ↦ (u n : EReal)) atTop := by
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h] with n hn
  exact EReal.coe_le_coe_iff.mpr hn

private lemma ereal_liminf_eq_of_tendsto {u : ℕ → ℝ} {c : ℝ}
    (h : Tendsto u atTop (𝓝 c)) :
    Filter.liminf (fun n ↦ (u n : EReal)) atTop = (c : EReal) :=
  (EReal.tendsto_coe.mpr h).liminf_eq

/-! ### Separable sequential compactness and compact spaces -/

section CompactnessProperties

/-- In a separable pseudometric space $X$, every sequence $(x_n)$ has a subsequence along which
the internal functionals converge in the metric compactification $\overline{X^\vee}$. -/
theorem exists_subseq_tendsto_metricInternalMap {X : Type*} [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace X] (o : X) (x : ℕ → X) :
    ∃ h ∈ closure (Set.range (Metric.metricInternalMap o)),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun i ↦ Metric.metricInternalMap o (x (φ i))) atTop (𝓝 h) := by
  obtain ⟨h, hh, φ, hφ, hpt⟩ := Metric.exists_subseq_tendsto_metricInternalMap o x
  exact ⟨h, hh, φ, hφ, tendsto_pi_nhds.mpr hpt⟩

/-- In a compact pseudometric space $X$, every metric functional is internal
($X^\diamondsuit = X^\vee$). -/
theorem closure_range_metricInternalMap_eq_range_of_compactSpace {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] (o : X) :
    closure (Set.range (Metric.metricInternalMap o)) = Set.range (Metric.metricInternalMap o) :=
  Metric.closure_range_metricInternalMap_eq_range_of_isCompact o

end CompactnessProperties

/-! ### Basepoint invariance and distance lower bound -/

section BasepointInvariance

variable {X : Type*} [PseudoMetricSpace X]

/-- Internal distance functionals based at $o$ and $b$ differ by the constant
`Metric.metricInternalMap o w b = -Metric.metricInternalMap b w o`. -/
theorem metricInternalMap_eq_add_base_shift (o b w x : X) :
    Metric.metricInternalMap o w x =
      Metric.metricInternalMap b w x + Metric.metricInternalMap o w b := by
  simp only [Metric.metricInternalMap_apply]
  ring

/-- Shifting any metric functional $\eta$ based at $b$ by $-\eta(o)$ produces a metric functional
based at $o$. -/
theorem sub_apply_mem_closure_range_metricInternalMap (o b : X) {η : X → ℝ}
    (hη : η ∈ closure (Set.range (Metric.metricInternalMap b))) :
    (fun x ↦ η x - η o) ∈ closure (Set.range (Metric.metricInternalMap o)) := by
  let Φ : (X → ℝ) → (X → ℝ) := fun f x ↦ f x - f o
  have hΦ : Continuous Φ := continuous_pi fun x ↦ (continuous_apply x).sub (continuous_apply o)
  have himg : Φ '' Set.range (Metric.metricInternalMap b) =
      Set.range (Metric.metricInternalMap o) := by
    ext g
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨w, ?_⟩⟩
    · rw [← hw]; ext x; simp only [Φ, Metric.metricInternalMap_apply]; ring
    · rw [← hw]; ext x; simp only [Φ, Metric.metricInternalMap_apply]; ring
  rw [← himg]
  exact image_closure_subset_closure_image hΦ ⟨η, hη, rfl⟩

/-- Every metric functional $\eta$ based at $b$ is of the form $x \mapsto h(x) - h(b)$ for a
metric functional $h$ based at $o$. -/
theorem exists_eq_add_apply_mem_closure_range_metricInternalMap (o b : X) {η : X → ℝ}
    (hη : η ∈ closure (Set.range (Metric.metricInternalMap b))) :
    ∃ h ∈ closure (Set.range (Metric.metricInternalMap o)), ∀ x : X, h x = η x + h b := by
  refine ⟨fun x ↦ η x - η o, sub_apply_mem_closure_range_metricInternalMap o b hη, fun x ↦ ?_⟩
  have hηb : η b = 0 := Metric.apply_base_of_mem_closure_range_metricInternalMap hη
  linarith

/-- Basepoint invariance of `DWeakTendstoAt`: testing $d$-weak convergence at basepoint $o$ is
equivalent to testing at any other basepoint $b$. -/
theorem dWeakTendstoAt_iff_dWeakTendstoAt (o b : X) (x : ℕ → X) (z : X) :
    DWeakTendstoAt o x z ↔ DWeakTendstoAt b x z := by
  have imp_of (p q : X) (hp : DWeakTendstoAt p x z) : DWeakTendstoAt q x z := by
    rw [dWeakTendstoAt_iff]
    intro η hη
    obtain ⟨h, hh, hrel⟩ := exists_eq_add_apply_mem_closure_range_metricInternalMap p q hη
    have hz_le := dWeakTendstoAt_iff.mp hp h hh
    have hη_eq (y : X) : η y = h y + (-h q) := by linarith [hrel y]
    simp_rw [hη_eq]
    rw [ereal_liminf_add_const, EReal.coe_add]
    exact add_le_add_left hz_le ((-h q : ℝ) : EReal)
  exact ⟨imp_of o b, imp_of b o⟩

/-- $d$-weak convergence is equivalent to `DWeakTendstoAt o` at any single chosen basepoint $o$. -/
theorem dWeakTendsto_iff_dWeakTendstoAt (o : X) (x : ℕ → X) (z : X) :
    DWeakTendsto x z ↔ DWeakTendstoAt o x z :=
  ⟨fun h ↦ dWeakTendsto_iff.mp h o,
    fun h ↦ dWeakTendsto_iff.mpr fun b ↦ (dWeakTendstoAt_iff_dWeakTendstoAt o b x z).mp h⟩

/-- Choosing the candidate limit $z$ itself as the basepoint reduces $d$-weak convergence to
$\liminf_{n\to\infty} \eta(x_n) \ge 0$ for every metric functional $\eta$ based at $z$. -/
theorem dWeakTendsto_iff_dWeakTendstoAt_self (x : ℕ → X) (z : X) :
    DWeakTendsto x z ↔
      ∀ η ∈ closure (Set.range (Metric.metricInternalMap z)),
        (0 : EReal) ≤ Filter.liminf (fun n ↦ (η (x n) : EReal)) Filter.atTop := by
  rw [dWeakTendsto_iff_dWeakTendstoAt z, dWeakTendstoAt_iff]
  refine forall₂_congr fun η hη ↦ ?_
  rw [Metric.apply_base_of_mem_closure_range_metricInternalMap hη, EReal.coe_zero]

/-- If $(x_n)$ converges $d$-weakly to $z$, then $d(z, w) \le \liminf_{n\to\infty} d(x_n, w)$ for
every point $w \in X$. -/
theorem dist_le_liminf_of_dWeakTendsto {x : ℕ → X} {z : X} (hx : DWeakTendsto x z) (w : X) :
    (dist z w : EReal) ≤ Filter.liminf (fun n ↦ (dist (x n) w : EReal)) Filter.atTop := by
  have hw_mem : Metric.metricInternalMap z w ∈ closure (Set.range (Metric.metricInternalMap z)) :=
    subset_closure ⟨w, rfl⟩
  have hle := dWeakTendstoAt_iff.mp (dWeakTendsto_iff.mp hx z) _ hw_mem
  have hadd := add_le_add_left hle (dist z w : EReal)
  rw [← EReal.coe_add, ← ereal_liminf_add_const] at hadd
  simpa only [Metric.metricInternalMap_apply, sub_add_cancel] using hadd

end BasepointInvariance

/-! ### Alternating sequences and discrete metric spaces -/

section DiscreteAndAlternating

/-- No sequence taking two distinct values $p \neq q$ infinitely often in a metric space can
converge $d$-weakly. -/
theorem not_dWeakTendsto_of_frequently_eq {X : Type*} [MetricSpace X] {x : ℕ → X} {p q : X}
    (hpq : p ≠ q) (hp : ∃ᶠ n in atTop, x n = p) (hq : ∃ᶠ n in atTop, x n = q) (z : X) :
    ¬ DWeakTendsto x z := by
  intro hz
  have hzp : z = p := by
    have h1 := dist_le_liminf_of_dWeakTendsto hz p
    have h2 : Filter.liminf (fun n ↦ (dist (x n) p : EReal)) atTop ≤ (0 : EReal) :=
      ereal_liminf_le_of_frequently_le (hp.mono fun n hn ↦ by simp [hn])
    exact dist_le_zero.mp (EReal.coe_le_coe_iff.mp (h1.trans h2))
  have hzq : z = q := by
    have h1 := dist_le_liminf_of_dWeakTendsto hz q
    have h2 : Filter.liminf (fun n ↦ (dist (x n) q : EReal)) atTop ≤ (0 : EReal) :=
      ereal_liminf_le_of_frequently_le (hq.mono fun n hn ↦ by simp [hn])
    exact dist_le_zero.mp (EReal.coe_le_coe_iff.mp (h1.trans h2))
  exact hpq (hzp.symm.trans hzq)

/-- For distinct points $p \neq q$ in a metric space, the alternating sequence
`n ↦ if Even n then p else q` does not converge $d$-weakly to any point $z \in X$. -/
theorem not_dWeakTendsto_alternating {X : Type*} [MetricSpace X] {p q : X} (hpq : p ≠ q)
    (z : X) : ¬ DWeakTendsto (fun n ↦ if Even n then p else q) z := by
  refine not_dWeakTendsto_of_frequently_eq hpq ?_ ?_ z
  · rw [Filter.frequently_atTop]
    exact fun N ↦ ⟨2 * N, by omega, by simp⟩
  · rw [Filter.frequently_atTop]
    refine fun N ↦ ⟨2 * N + 1, by omega, ?_⟩
    have hodd : ¬ Even (2 * N + 1) := by simp
    simp [hodd]

/-- Predicate asserting that a pseudometric space carries the $0$-$1$ discrete metric
($d(x, y) = 1$ whenever $x \neq y$). -/
def IsDiscreteMetric (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x y : X, x ≠ y → dist x y = 1

/-- Definitional unfolding of `IsDiscreteMetric`. -/
theorem isDiscreteMetric_def (X : Type*) [PseudoMetricSpace X] :
    IsDiscreteMetric X = (∀ x y : X, x ≠ y → dist x y = 1) :=
  (rfl)

/-- Logical characterization of `IsDiscreteMetric`. -/
@[simp, grind =]
theorem isDiscreteMetric_iff {X : Type*} [PseudoMetricSpace X] :
    IsDiscreteMetric X ↔ ∀ x y : X, x ≠ y → dist x y = 1 :=
  Iff.rfl

private lemma dist_le_one_of_isDiscreteMetric {X : Type*} [PseudoMetricSpace X]
    (hd : IsDiscreteMetric X) (x y : X) : dist x y ≤ 1 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [isDiscreteMetric_iff.mp hd x y hxy]

/-- Type copy equipping any type $\alpha$ with the canonical $0$-$1$ discrete metric. -/
@[expose]
def DiscreteMetric (α : Type*) : Type _ := α

/-- Equivalence between `α` and `DiscreteMetric α`. -/
def toDiscreteMetric {α : Type*} : α ≃ DiscreteMetric α := Equiv.refl α

instance instNonemptyDiscreteMetric {α : Type*} [Nonempty α] : Nonempty (DiscreteMetric α) :=
  ‹Nonempty α›

instance instInfiniteDiscreteMetric {α : Type*} [Infinite α] : Infinite (DiscreteMetric α) :=
  ‹Infinite α›

noncomputable instance instMetricSpaceDiscreteMetric (α : Type*) :
    MetricSpace (DiscreteMetric α) := by
  classical
  let d : DiscreteMetric α → DiscreteMetric α → ℝ := fun x y ↦ if x = y then 0 else 1
  let _ : TopologicalSpace (DiscreteMetric α) := ⊥
  refine MetricSpace.ofDistTopology d (fun x ↦ by simp [d])
    (fun x y ↦ by
      dsimp [d]
      by_cases hxy : x = y
      · subst hxy; rfl
      · have hyx : y ≠ x := fun h ↦ hxy (Eq.symm h)
        simp [hxy, hyx])
    (fun x y z ↦ by
      have hd_nonneg (a b : DiscreteMetric α) : 0 ≤ d a b := by dsimp [d]; split_ifs <;> norm_num
      by_cases hxz : x = z
      · have h0 : d x z = 0 := by simp [d, hxz]
        linarith [hd_nonneg x y, hd_nonneg y z]
      · by_cases hxy : x = y
        · have hyz : y ≠ z := fun h ↦ hxz (Eq.trans hxy h)
          have h1 : d x z = 1 := by simp [d, hxz]
          have h2 : d y z = 1 := by simp [d, hyz]
          linarith [hd_nonneg x y]
        · have h1 : d x z = 1 := by simp [d, hxz]
          have h2 : d x y = 1 := by simp [d, hxy]
          linarith [hd_nonneg y z])
    (fun s ↦ ?_) (fun x y hxy ↦ ?_)
  · refine ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ ?_⟩, fun _ ↦ trivial⟩
    dsimp [d] at hy
    split_ifs at hy with hxy
    · exact hxy ▸ hx
    · linarith
  · dsimp [d] at hxy
    by_contra hne
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hxy
    norm_num at hxy

@[simp]
theorem dist_toDiscreteMetric_of_ne {α : Type*} {x y : α} (hxy : x ≠ y) :
    dist (toDiscreteMetric x) (toDiscreteMetric y) = 1 := by
  classical
  change (if toDiscreteMetric x = toDiscreteMetric y then (0 : ℝ) else 1) = 1
  exact ite_eq_right_iff.mpr fun h ↦ absurd (toDiscreteMetric.injective h) hxy

/-- `DiscreteMetric α` satisfies `IsDiscreteMetric` for every type `α`. -/
theorem isDiscreteMetric_discreteMetric (α : Type*) : IsDiscreteMetric (DiscreteMetric α) := by
  rw [isDiscreteMetric_iff]
  intro x y hxy
  exact dist_toDiscreteMetric_of_ne hxy

/-- On an infinite discrete metric space, the metric compactification consists precisely of the
internal functionals together with the zero functional. -/
theorem closure_range_metricInternalMap_eq_insert_zero_of_isDiscreteMetric
    {X : Type*} [MetricSpace X] [Infinite X] (hd : IsDiscreteMetric X) (o : X) :
    closure (Set.range (Metric.metricInternalMap o)) =
      insert (0 : X → ℝ) (Set.range (Metric.metricInternalMap o)) := by
  apply Subset.antisymm
  · intro h hh
    by_cases h0 : h = 0
    · exact Or.inl h0
    · right
      have hex : ∃ x₀ : X, h x₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact h0 (funext hall)
      obtain ⟨x₀, hx₀⟩ := hex
      have ho0 : h o = 0 := Metric.apply_base_of_mem_closure_range_metricInternalMap hh
      have hx₀_ne : x₀ ≠ o := fun heq ↦ hx₀ (heq ▸ ho0)
      obtain ⟨l, hl, hlim⟩ := exists_tendsto_metricInternalMap_of_mem_closure hh
      let _ : l.NeBot := hl
      have hex_w₀ : ∃ w₀ : X, ∀ᶠ w in l, w = w₀ := by
        rcases lt_or_gt_of_ne hx₀ with hneg | hpos
        · refine ⟨x₀, ((hlim x₀).eventually (gt_mem_nhds hneg)).mono fun w hw ↦ ?_⟩
          by_contra hne
          have hval : Metric.metricInternalMap o w x₀ ≥ 0 := by
            simp only [Metric.metricInternalMap_apply]
            by_cases hwo : w = o
            · subst hwo; rw [isDiscreteMetric_iff.mp hd x₀ w hx₀_ne, dist_self]; norm_num
            · rw [isDiscreteMetric_iff.mp hd x₀ w (Ne.symm hne),
                isDiscreteMetric_iff.mp hd o w (Ne.symm hwo)]; norm_num
          linarith
        · refine ⟨o, ((hlim x₀).eventually (lt_mem_nhds hpos)).mono fun w hw ↦ ?_⟩
          by_contra hwo
          have hval : Metric.metricInternalMap o w x₀ ≤ 0 := by
            simp only [Metric.metricInternalMap_apply]
            by_cases hwx : w = x₀
            · subst hwx; rw [dist_self, isDiscreteMetric_iff.mp hd o w (Ne.symm hwo)]; norm_num
            · rw [isDiscreteMetric_iff.mp hd x₀ w (Ne.symm hwx),
                isDiscreteMetric_iff.mp hd o w (Ne.symm hwo)]; norm_num
          linarith
      obtain ⟨w₀, hw₀⟩ := hex_w₀
      refine ⟨w₀, funext fun x ↦ ?_⟩
      have hconst : Tendsto (fun w ↦ Metric.metricInternalMap o w x) l
          (𝓝 (Metric.metricInternalMap o w₀ x)) :=
        tendsto_const_nhds.congr' (hw₀.mono fun w hw ↦ by rw [hw])
      exact (tendsto_nhds_unique (hlim x) hconst).symm
  · refine Set.insert_subset ?_ subset_closure
    let e : ℕ ↪ X := Infinite.natEmbedding X
    refine mem_closure_range_metricInternalMap_of_tendsto (l := atTop) (w := fun n ↦ e n)
      fun x ↦ ?_
    have hev_ne (y : X) : ∀ᶠ n in atTop, e n ≠ y := by
      by_cases hex : ∃ m : ℕ, e m = y
      · obtain ⟨m, hm⟩ := hex
        filter_upwards [eventually_gt_atTop m] with n hn heq
        exact hn.ne' (e.injective (heq.trans hm.symm))
      · push Not at hex
        exact Filter.Eventually.of_forall hex
    rw [Pi.zero_apply]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev_ne x, hev_ne o] with n hnx hno
    simp only [Metric.metricInternalMap_apply, isDiscreteMetric_iff.mp hd x (e n) hnx.symm,
      isDiscreteMetric_iff.mp hd o (e n) hno.symm, sub_self]

/-- In a discrete metric space, a sequence converges strongly to $z$ if and only if it is
eventually constant at $z$. -/
theorem eventually_eq_iff_tendsto_of_isDiscreteMetric {X : Type*} [MetricSpace X]
    (hd : IsDiscreteMetric X) {x : ℕ → X} {z : X} :
    (∀ᶠ n in atTop, x n = z) ↔ Tendsto x atTop (𝓝 z) := by
  refine ⟨fun hev ↦ tendsto_const_nhds.congr' (hev.mono fun _ hn ↦ hn.symm), fun hlim ↦ ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hlim 1 zero_lt_one] with n hn
  by_contra hne
  rw [isDiscreteMetric_iff.mp hd (x n) z hne] at hn
  exact lt_irrefl (1 : ℝ) hn

/-- Every eventually constant sequence in a pseudometric space converges $d$-weakly. -/
theorem dWeakTendsto_of_eventually_eq {X : Type*} [PseudoMetricSpace X] {x : ℕ → X} {z : X}
    (h : ∀ᶠ n in atTop, x n = z) : DWeakTendsto x z := by
  rw [dWeakTendsto_iff]
  intro o
  rw [dWeakTendstoAt_iff]
  intro f _
  exact ereal_le_liminf_of_eventually_le (h.mono fun _ hn ↦ by rw [hn])

/-- On an infinite discrete metric space, if $z$ is the unique point visited infinitely often by
$(x_n)$ (or even if no point other than $z$ is visited infinitely often), then $(x_n)$ converges
$d$-weakly to $z$. -/
theorem dWeakTendsto_of_unique_frequently_eq_of_isDiscreteMetric {X : Type*} [MetricSpace X]
    [Infinite X] (hd : IsDiscreteMetric X) {x : ℕ → X} {z : X}
    (huniq : ∀ y : X, y ≠ z → ¬ ∃ᶠ n in atTop, x n = y) :
    DWeakTendsto x z := by
  rw [dWeakTendsto_iff_dWeakTendstoAt_self,
    closure_range_metricInternalMap_eq_insert_zero_of_isDiscreteMetric hd z]
  rintro η (rfl | ⟨w, rfl⟩)
  · exact ereal_le_liminf_of_eventually_le (Filter.Eventually.of_forall fun _ ↦ le_rfl)
  · by_cases hwz : w = z
    · subst hwz
      refine ereal_le_liminf_of_eventually_le (Filter.Eventually.of_forall fun n ↦ ?_)
      simp only [Metric.metricInternalMap_apply, dist_self, sub_zero, dist_nonneg]
    · have hev : ∀ᶠ n in atTop, x n ≠ w := Filter.not_frequently.mp (huniq w hwz)
      refine ereal_le_liminf_of_eventually_le (hev.mono fun n hn ↦ ?_)
      simp only [Metric.metricInternalMap_apply, isDiscreteMetric_iff.mp hd (x n) w hn,
        isDiscreteMetric_iff.mp hd z w (Ne.symm hwz), sub_self, le_rfl]

/-- On an infinite discrete metric space, if $z$ is visited infinitely often and no other point is
visited infinitely often, then $z$ is the unique $d$-weak limit of $(x_n)$. -/
theorem dWeakLimits_eq_singleton_of_unique_frequently_eq_of_isDiscreteMetric
    {X : Type*} [MetricSpace X] [Infinite X] (hd : IsDiscreteMetric X) {x : ℕ → X} {z : X}
    (hz : ∃ᶠ n in atTop, x n = z)
    (huniq : ∀ y : X, y ≠ z → ¬ ∃ᶠ n in atTop, x n = y) :
    dWeakLimits x = {z} := by
  ext y
  rw [mem_dWeakLimits_iff, Set.mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ dWeakTendsto_of_unique_frequently_eq_of_isDiscreteMetric
    hd huniq⟩
  by_contra hyz
  have h1 := dist_le_liminf_of_dWeakTendsto hy z
  have h2 : Filter.liminf (fun n ↦ (dist (x n) z : EReal)) atTop ≤ (0 : EReal) :=
    ereal_liminf_le_of_frequently_le (hz.mono fun _ hn ↦ by simp [hn])
  exact hyz (dist_le_zero.mp (EReal.coe_le_coe_iff.mp (h1.trans h2)))

/-- On every infinite discrete metric space, there exists a sequence with a unique $d$-weak limit
$z$ (visited infinitely often, with no other value repeated infinitely often) that does not
converge strongly to $z$. -/
theorem exists_dWeakTendsto_not_tendsto_of_isDiscreteMetric {X : Type*} [MetricSpace X]
    [Infinite X] (hd : IsDiscreteMetric X) :
    ∃ (x : ℕ → X) (z : X),
      (∃ᶠ n in atTop, x n = z) ∧
      (∀ y : X, y ≠ z → ¬ ∃ᶠ n in atTop, x n = y) ∧
      DWeakTendsto x z ∧
      ¬ Tendsto x atTop (𝓝 z) := by
  let e : ℕ ↪ X := Infinite.natEmbedding X
  let x : ℕ → X := fun n ↦ if Even n then e 0 else e (n + 1)
  have hz : ∃ᶠ n in atTop, x n = e 0 := by
    rw [Filter.frequently_atTop]
    exact fun N ↦ ⟨2 * N, by omega, by simp [x]⟩
  have huniq : ∀ y : X, y ≠ e 0 → ¬ ∃ᶠ n in atTop, x n = y := by
    intro y hy hfreq
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨n₁, _, hn₁⟩ := hfreq 0
    obtain ⟨n₂, hn₂_ge, hn₂⟩ := hfreq (n₁ + 1)
    have hodd₁ : ¬ Even n₁ := fun hev ↦ hy (by simpa [x, hev] using hn₁.symm)
    have hodd₂ : ¬ Even n₂ := fun hev ↦ hy (by simpa [x, hev] using hn₂.symm)
    simp only [x, hodd₁, hodd₂, ↓reduceIte] at hn₁ hn₂
    have heq := e.injective (hn₁.trans hn₂.symm)
    omega
  refine ⟨x, e 0, hz, huniq, dWeakTendsto_of_unique_frequently_eq_of_isDiscreteMetric hd huniq,
    fun hlim ↦ ?_⟩
  have hev := (eventually_eq_iff_tendsto_of_isDiscreteMetric hd).mpr hlim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hodd : ¬ Even (2 * N + 1) := by simp
  have hval := hN (2 * N + 1) (by omega)
  simp only [x, hodd, ↓reduceIte] at hval
  exact Nat.succ_ne_zero (2 * N + 1) (e.injective hval)

/-- Concrete witness on `DiscreteMetric ℕ` of a $d$-weakly convergent sequence that does not
converge strongly. -/
theorem exists_dWeakTendsto_not_tendsto_discreteMetric_nat :
    ∃ (x : ℕ → DiscreteMetric ℕ) (z : DiscreteMetric ℕ),
      (∃ᶠ n in atTop, x n = z) ∧
      (∀ y : DiscreteMetric ℕ, y ≠ z → ¬ ∃ᶠ n in atTop, x n = y) ∧
      DWeakTendsto x z ∧
      ¬ Tendsto x atTop (𝓝 z) :=
  exists_dWeakTendsto_not_tendsto_of_isDiscreteMetric (isDiscreteMetric_discreteMetric ℕ)

/-- On an infinite discrete metric space, if no point is visited infinitely often by $(x_n)$, then
$(x_n)$ converges $d$-weakly to every point in $X$. -/
theorem dWeakTendsto_of_forall_not_frequently_eq_of_isDiscreteMetric {X : Type*} [MetricSpace X]
    [Infinite X] (hd : IsDiscreteMetric X) {x : ℕ → X}
    (hnone : ∀ y : X, ¬ ∃ᶠ n in atTop, x n = y) (z : X) :
    DWeakTendsto x z := by
  rw [dWeakTendsto_iff_dWeakTendstoAt_self,
    closure_range_metricInternalMap_eq_insert_zero_of_isDiscreteMetric hd z]
  rintro η (rfl | ⟨w, rfl⟩)
  · exact ereal_le_liminf_of_eventually_le (Filter.Eventually.of_forall fun _ ↦ le_rfl)
  · have hev : ∀ᶠ n in atTop, x n ≠ w := Filter.not_frequently.mp (hnone w)
    refine ereal_le_liminf_of_eventually_le (hev.mono fun n hn ↦ ?_)
    simp only [Metric.metricInternalMap_apply, isDiscreteMetric_iff.mp hd (x n) w hn, sub_nonneg]
    exact dist_le_one_of_isDiscreteMetric hd z w

/-- On an infinite discrete metric space, if no point is visited infinitely often by $(x_n)$, then
$\Lambda_d(x_n) = X$. -/
theorem dWeakLimits_eq_univ_of_forall_not_frequently_eq_of_isDiscreteMetric
    {X : Type*} [MetricSpace X] [Infinite X] (hd : IsDiscreteMetric X) {x : ℕ → X}
    (hnone : ∀ y : X, ¬ ∃ᶠ n in atTop, x n = y) :
    dWeakLimits x = Set.univ :=
  Set.eq_univ_of_forall fun z ↦
    mem_dWeakLimits_iff.mpr
      (dWeakTendsto_of_forall_not_frequently_eq_of_isDiscreteMetric hd hnone z)

end DiscreteAndAlternating

/-! ### $d$-weak sequential closedness of closed balls and metric hulls -/

section ClosedBallsAndMetricHulls

/-- Every closed ball `Metric.closedBall q r` in a pseudometric space is $d$-weakly sequentially
closed. -/
theorem isSeqClosed_dWeak_closedBall {X : Type*} [PseudoMetricSpace X] {q z : X} {r : ℝ}
    {x : ℕ → X} (hx : ∀ n : ℕ, x n ∈ Metric.closedBall q r) (hlim : DWeakTendsto x z) :
    z ∈ Metric.closedBall q r := by
  rw [Metric.mem_closedBall]
  have h1 := dist_le_liminf_of_dWeakTendsto hlim q
  have h2 : Filter.liminf (fun n ↦ (dist (x n) q : EReal)) atTop ≤ (r : EReal) :=
    ereal_liminf_le_of_frequently_le
      ((Filter.Eventually.of_forall fun n ↦ Metric.mem_closedBall.mp (hx n)).frequently)
  exact EReal.coe_le_coe_iff.mp (h1.trans h2)

/-- For every subset $A$ of a pseudometric space, `metricHull A` is $d$-weakly sequentially
closed. -/
theorem isSeqClosed_dWeak_metricHull {X : Type*} [PseudoMetricSpace X] {A : Set X} {z : X}
    {x : ℕ → X} (hx : ∀ n : ℕ, x n ∈ metricHull A) (hlim : DWeakTendsto x z) :
    z ∈ metricHull A := by
  rw [mem_metricHull_iff]
  intro q r hA
  exact isSeqClosed_dWeak_closedBall (fun n ↦ mem_metricHull_iff.mp (hx n) q r hA) hlim

/-- Any nonempty subsingleton subset of a metric space equals its metric hull. -/
theorem metricHull_eq_self_of_subsingleton {X : Type*} [MetricSpace X] {A : Set X}
    (hne : A.Nonempty) (hsub : A.Subsingleton) :
    metricHull A = A := by
  apply Subset.antisymm _ (subset_metricHull A)
  obtain ⟨a, ha⟩ := hne
  intro x hx
  have hA_ball : A ⊆ Metric.closedBall a 0 := fun y hy ↦ by
    rw [hsub hy ha, Metric.mem_closedBall, dist_self]
  have hx_ball := mem_metricHull_iff.mp hx a 0 hA_ball
  rw [Metric.mem_closedBall, dist_le_zero] at hx_ball
  exact hx_ball ▸ ha

/-- In a discrete metric space, any subset containing at least two distinct points has metric hull
equal to `Set.univ`. -/
theorem metricHull_eq_univ_of_isDiscreteMetric_of_nontrivial {X : Type*} [PseudoMetricSpace X]
    (hd : IsDiscreteMetric X) {A : Set X} (hnt : A.Nontrivial) :
    metricHull A = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ mem_metricHull_iff.mpr fun q r hA ↦ ?_
  obtain ⟨a, ha, b, hb, hab⟩ := hnt
  have hr1 : 1 ≤ r := by
    by_cases haq : a = q
    · have hbq : b ≠ q := fun h ↦ hab (haq.trans h.symm)
      have hb_mem := Metric.mem_closedBall.mp (hA hb)
      rwa [isDiscreteMetric_iff.mp hd b q hbq] at hb_mem
    · have ha_mem := Metric.mem_closedBall.mp (hA ha)
      rwa [isDiscreteMetric_iff.mp hd a q haq] at ha_mem
  exact Metric.mem_closedBall.mpr ((dist_le_one_of_isDiscreteMetric hd x q).trans hr1)

/-- Exhaustive metric-hull dichotomy for nonempty subsets of a discrete metric space: either
`|A| = 1` (`A.Subsingleton`) and `metricHull A = A`, or `|A| > 1` (`A.Nontrivial`) and
`metricHull A = Set.univ`. -/
theorem metricHull_eq_self_or_univ_of_isDiscreteMetric {X : Type*} [MetricSpace X]
    (hd : IsDiscreteMetric X) {A : Set X} (hne : A.Nonempty) :
    (A.Subsingleton ∧ metricHull A = A) ∨ (A.Nontrivial ∧ metricHull A = Set.univ) := by
  rcases A.subsingleton_or_nontrivial with hsub | hnt
  · exact Or.inl ⟨hsub, metricHull_eq_self_of_subsingleton hne hsub⟩
  · exact Or.inr ⟨hnt, metricHull_eq_univ_of_isDiscreteMetric_of_nontrivial hd hnt⟩

end ClosedBallsAndMetricHulls

/-! ### Strong convergence vs. $d$-weak convergence -/

section StrongAndDWeak

/-- Every strongly convergent sequence in a pseudometric space converges $d$-weakly to the same
limit. -/
theorem dWeakTendsto_of_tendsto {X : Type*} [PseudoMetricSpace X] {x : ℕ → X} {z : X}
    (hx : Tendsto x atTop (𝓝 z)) : DWeakTendsto x z := by
  rw [dWeakTendsto_iff]
  intro o
  rw [dWeakTendstoAt_iff]
  intro h hh
  have hcont := (Metric.lipschitzWith_one_of_mem_closure_range_metricInternalMap hh).continuous
  have hlim : Tendsto (fun n ↦ h (x n)) atTop (𝓝 (h z)) := (hcont.tendsto z).comp hx
  rw [ereal_liminf_eq_of_tendsto hlim]

/-- In a proper metric space (all closed balls are compact), every bounded $d$-weakly convergent
sequence converges strongly. -/
theorem tendsto_of_dWeakTendsto_of_properSpace {X : Type*} [MetricSpace X] [ProperSpace X]
    {x : ℕ → X} {z : X} (hbdd : Bornology.IsBounded (Set.range x)) (hlim : DWeakTendsto x z) :
    Tendsto x atTop (𝓝 z) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  choose nextN hnextN_ge hnextN_dist using hfreq
  let ψ : ℕ → ℕ := Nat.rec (nextN 0) fun _ m ↦ nextN (m + 1)
  have hψ_mono : StrictMono ψ :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hnextN_ge (ψ k + 1))
  have hψ_dist (k : ℕ) : ε ≤ dist (x (ψ k)) z := by
    cases k with
    | zero => exact hnextN_dist 0
    | succ k => exact hnextN_dist (ψ k + 1)
  have hK : IsCompact (closure (Set.range x)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  obtain ⟨p, -, φ, hφ, hp_lim⟩ :=
    hK.tendsto_subseq fun k ↦ subset_closure ⟨ψ k, rfl⟩
  have hzp : z = p := by
    refine dist_le_zero.mp (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
    rw [zero_add]
    have hev := Metric.tendsto_atTop.mp hp_lim δ hδ
    obtain ⟨I, hI⟩ := hev
    have hfreq_p : ∃ᶠ n in atTop, dist (x n) p ≤ δ := by
      rw [Filter.frequently_atTop]
      intro N
      let i := max I N
      have hi_ge : N ≤ ψ (φ i) :=
        (le_max_right I N).trans ((hφ.id_le i).trans (hψ_mono.id_le (φ i)))
      exact ⟨ψ (φ i), hi_ge, (hI i (le_max_left I N)).le⟩
    have h1 := dist_le_liminf_of_dWeakTendsto hlim p
    have h2 := ereal_liminf_le_of_frequently_le hfreq_p
    exact EReal.coe_le_coe_iff.mp (h1.trans h2)
  subst hzp
  obtain ⟨I, hI⟩ := Metric.tendsto_atTop.mp hp_lim ε hε
  exact absurd (hI I le_rfl) (not_lt_of_ge (hψ_dist (φ I)))

private lemma tendsto_of_norm_tendsto_of_two_norm_le_liminf_add {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E] {x : ℕ → E} {xhat : E}
    (hnorm : Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 ‖xhat‖))
    (hadd : ((2 * ‖xhat‖ : ℝ) : EReal) ≤
      Filter.liminf (fun n ↦ (‖x n + xhat‖ : EReal)) atTop) :
    Tendsto x atTop (𝓝 xhat) := by
  by_cases hx0 : xhat = 0
  · subst hx0
    rw [norm_zero] at hnorm
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  · have hr : 0 < ‖xhat‖ := norm_pos_iff.mpr hx0
    let y : ℕ → E := fun n ↦ (‖xhat‖ / ‖x n‖) • x n
    have hyx_lim : Tendsto (fun n ↦ ‖y n - x n‖) atTop (𝓝 0) := by
      have hdiff_abs : Tendsto (fun n ↦ |‖xhat‖ - ‖x n‖|) atTop (𝓝 0) := by
        simpa only [sub_self, abs_zero] using ((tendsto_const_nhds (x := ‖xhat‖)).sub hnorm).abs
      refine hdiff_abs.congr' ?_
      filter_upwards [hnorm.eventually (lt_mem_nhds hr)] with n hn
      have hsub : y n - x n = (‖xhat‖ / ‖x n‖ - 1) • x n := by
        simp only [y, sub_smul, one_smul]
      calc |‖xhat‖ - ‖x n‖|
          = |‖xhat‖ / ‖x n‖ - 1| * |‖x n‖| := by
              rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hn.ne', one_mul]
        _ = |‖xhat‖ / ‖x n‖ - 1| * ‖x n‖ := by rw [abs_of_pos hn]
        _ = ‖y n - x n‖ := by rw [hsub, norm_smul, Real.norm_eq_abs]
    have hy_lim : Tendsto y atTop (𝓝 xhat) := by
      by_contra hnot
      rw [Metric.tendsto_atTop] at hnot
      push Not at hnot
      obtain ⟨ε, hε, hfreq⟩ := hnot
      obtain ⟨δ, hδ, hunif⟩ := exists_forall_closed_ball_dist_add_le_two_mul_sub E hε ‖xhat‖
      have hev_pos : ∀ᶠ n in atTop, 0 < ‖x n‖ := hnorm.eventually (lt_mem_nhds hr)
      have hev_yx : ∀ᶠ n in atTop, ‖y n - x n‖ < δ / 2 :=
        hyx_lim.eventually (gt_mem_nhds (by positivity))
      have hfreq' : ∃ᶠ n in atTop, ‖x n + xhat‖ ≤ 2 * ‖xhat‖ - δ / 2 := by
        rw [Filter.frequently_atTop]
        obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hev_pos.and hev_yx)
        intro N
        obtain ⟨n, hn_ge, hn_dist⟩ := hfreq (max N N₁)
        have hn1 := hN₁ n ((le_max_right N N₁).trans hn_ge)
        have hyn_norm : ‖y n‖ ≤ ‖xhat‖ := by
          simp only [y, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hn1.1),
            div_mul_cancel₀ _ hn1.1.ne', le_rfl]
        have hsum_le : ‖y n + xhat‖ ≤ 2 * ‖xhat‖ - δ :=
          hunif hyn_norm le_rfl (by simpa only [dist_eq_norm] using hn_dist)
        have htri : ‖x n + xhat‖ ≤ ‖y n + xhat‖ + ‖y n - x n‖ := by
          have heq : x n + xhat = (y n + xhat) - (y n - x n) := by abel
          rw [heq]
          exact norm_sub_le _ _
        exact ⟨n, (le_max_left N N₁).trans hn_ge, by linarith [hn1.2]⟩
      have hlim_le := ereal_liminf_le_of_frequently_le hfreq'
      have hbad := EReal.coe_le_coe_iff.mp (hadd.trans hlim_le)
      linarith
    have hxy_zero : Tendsto (fun n ↦ x n - y n) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [norm_sub_rev] using hyx_lim)
    simpa only [sub_add_cancel, zero_add] using hxy_zero.add hy_lim

/-- On the closed unit ball $B_E$ of a uniformly convex real normed space $E$, if
$\|x_n\| \to \|\hat{x}\|$ and $\liminf_{n\to\infty} \mathbf{h}_w(x_n) \ge \mathbf{h}_w(\hat{x})$
for all internal functionals $w \in B_E$, then $\|x_n - \hat{x}\| \to 0$. -/
theorem tendsto_of_dWeakTendsto_closedBall_uniformConvexSpace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]
    {x : ℕ → Metric.closedBall (0 : E) 1} {xhat : Metric.closedBall (0 : E) 1}
    (hnorm : Tendsto (fun n ↦ ‖(x n).1‖) atTop (𝓝 ‖xhat.1‖))
    (hint : ∀ w : Metric.closedBall (0 : E) 1,
      ((Metric.metricInternalMap (0 : Metric.closedBall (0 : E) 1) w xhat : ℝ) : EReal) ≤
        Filter.liminf
          (fun n ↦ ((Metric.metricInternalMap (0 : Metric.closedBall (0 : E) 1) w (x n) : ℝ) :
            EReal))
          atTop) :
    Tendsto (fun n ↦ (x n).1) atTop (𝓝 xhat.1) := by
  let w₀ : Metric.closedBall (0 : E) 1 :=
    ⟨-xhat.1, by simp [mem_closedBall_zero_iff.mp xhat.2]⟩
  have hw₀ := hint w₀
  have hadd := add_le_add_left hw₀ (‖xhat.1‖ : EReal)
  rw [← EReal.coe_add, ← ereal_liminf_add_const] at hadd
  have h0 : (0 : Metric.closedBall (0 : E) 1).1 = 0 := rfl
  have hlhs : Metric.metricInternalMap (0 : Metric.closedBall (0 : E) 1) w₀ xhat + ‖xhat.1‖ =
      2 * ‖xhat.1‖ := by
    have h2 : xhat.1 + xhat.1 = (2 : ℝ) • xhat.1 := by module
    simp only [Metric.metricInternalMap_apply, Subtype.dist_eq, dist_eq_norm, w₀, h0,
      sub_neg_eq_add, zero_add, sub_add_cancel, h2, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  have hrhs (n : ℕ) :
      Metric.metricInternalMap (0 : Metric.closedBall (0 : E) 1) w₀ (x n) + ‖xhat.1‖ =
        ‖(x n).1 + xhat.1‖ := by
    simp only [Metric.metricInternalMap_apply, Subtype.dist_eq, dist_eq_norm, w₀, h0,
      sub_neg_eq_add, zero_add, sub_add_cancel]
  simp only [hlhs, hrhs] at hadd
  exact tendsto_of_norm_tendsto_of_two_norm_le_liminf_add hnorm hadd

/-- On the whole of a uniformly convex real normed space $E$, if $\|x_n\| \to \|\hat{x}\|$ and
$\liminf_{n\to\infty} \mathbf{h}_w(x_n) \ge \mathbf{h}_w(\hat{x})$ for all internal functionals
$w \in E$, then $\|x_n - \hat{x}\| \to 0$. -/
theorem tendsto_of_dWeakTendsto_uniformConvexSpace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]
    {x : ℕ → E} {xhat : E}
    (hnorm : Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 ‖xhat‖))
    (hint : ∀ w : E,
      ((Metric.metricInternalMap (0 : E) w xhat : ℝ) : EReal) ≤
        Filter.liminf (fun n ↦ ((Metric.metricInternalMap (0 : E) w (x n) : ℝ) : EReal)) atTop) :
    Tendsto x atTop (𝓝 xhat) := by
  have hw₀ := hint (-xhat)
  have hadd := add_le_add_left hw₀ (‖xhat‖ : EReal)
  rw [← EReal.coe_add, ← ereal_liminf_add_const] at hadd
  have hlhs : Metric.metricInternalMap (0 : E) (-xhat) xhat + ‖xhat‖ = 2 * ‖xhat‖ := by
    have h2 : xhat + xhat = (2 : ℝ) • xhat := by module
    simp only [Metric.metricInternalMap_apply, dist_eq_norm, sub_neg_eq_add, zero_add,
      sub_add_cancel, h2, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  have hrhs (n : ℕ) :
      Metric.metricInternalMap (0 : E) (-xhat) (x n) + ‖xhat‖ = ‖x n + xhat‖ := by
    simp only [Metric.metricInternalMap_apply, dist_eq_norm, sub_neg_eq_add, zero_add,
      sub_add_cancel]
  simp only [hlhs, hrhs] at hadd
  exact tendsto_of_norm_tendsto_of_two_norm_le_liminf_add hnorm hadd

end StrongAndDWeak

/-! ### $\ell_1$ subset examples and $\Delta$-convergence comparison -/

section LpOneExamplesAndDelta

/-- The subset $\{0\} \cup \{e_n \mid n \in \mathbb{N}\}$ of $\ell_1$. -/
@[expose]
noncomputable def lpOneZeroBasisSet : Set (lp (fun _ : ℕ ↦ ℝ) 1) :=
  insert 0 (Set.range fun n : ℕ ↦ lp.single 1 n (1 : ℝ))

/-- Definitional unfolding of `lpOneZeroBasisSet`. -/
theorem lpOneZeroBasisSet_def :
    lpOneZeroBasisSet = insert 0 (Set.range fun n : ℕ ↦ lp.single 1 n (1 : ℝ)) :=
  (rfl)

/-- Membership characterization for `lpOneZeroBasisSet`. -/
@[simp, grind =]
theorem mem_lpOneZeroBasisSet_iff {x : lp (fun _ : ℕ ↦ ℝ) 1} :
    x ∈ lpOneZeroBasisSet ↔ x = 0 ∨ ∃ n : ℕ, lp.single 1 n (1 : ℝ) = x :=
  Iff.rfl

private lemma norm_single_lpOne (n : ℕ) :
    ‖(lp.single 1 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 1)‖ = 1 := by
  simp [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := 1) zero_lt_one n (1 : ℝ)]

private lemma norm_single_sub_single_lpOne {m n : ℕ} (hmn : m ≠ n) :
    ‖(lp.single 1 m (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 1) - lp.single 1 n (1 : ℝ)‖ = 2 := by
  have hp1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  have hid := norm_sub_smul_single_rpow hp1 (lp.single 1 m (1 : ℝ)) n 1
  simp only [ENNReal.toReal_one, Real.rpow_one, one_smul, norm_single_lpOne m] at hid
  have hmn_zero : (lp.single (E := fun _ : ℕ ↦ ℝ) 1 m (1 : ℝ)) n = 0 := by
    simp [Pi.single_eq_of_ne hmn.symm]
  rw [hmn_zero] at hid
  norm_num at hid
  exact hid

private lemma norm_le_one_of_mem_lpOneZeroBasisSet (x : lpOneZeroBasisSet) : ‖x.1‖ ≤ 1 := by
  rcases mem_lpOneZeroBasisSet_iff.mp x.2 with hx | ⟨n, hn⟩
  · rw [hx, norm_zero]; exact zero_le_one
  · rw [← hn, norm_single_lpOne]

/-- Every metric functional on $\{0\} \cup \{e_n \mid n \in \mathbb{N}\} \subseteq \ell_1$ is
internal. -/
theorem closure_range_metricInternalMap_lpOneZeroBasisSet :
    closure (Set.range (Metric.metricInternalMap (⟨0, Or.inl rfl⟩ : lpOneZeroBasisSet))) =
      Set.range (Metric.metricInternalMap (⟨0, Or.inl rfl⟩ : lpOneZeroBasisSet)) := by
  let o : lpOneZeroBasisSet := ⟨0, Or.inl rfl⟩
  let eb (k : ℕ) : lpOneZeroBasisSet := ⟨lp.single 1 k (1 : ℝ), Or.inr ⟨k, rfl⟩⟩
  apply Subset.antisymm _ subset_closure
  intro h hh
  by_cases hex : ∃ k : ℕ, h (eb k) < 1
  · obtain ⟨k, hk⟩ := hex
    obtain ⟨l, hl, hlim⟩ := exists_tendsto_metricInternalMap_of_mem_closure hh
    let _ : l.NeBot := hl
    have hev : ∀ᶠ w in l, w = eb k := by
      refine ((hlim (eb k)).eventually (gt_mem_nhds hk)).mono fun w hw ↦ ?_
      rcases mem_lpOneZeroBasisSet_iff.mp w.2 with hw0 | ⟨n, hn⟩
      · exfalso
        have hval : Metric.metricInternalMap o w (eb k) = 1 := by
          simp [Metric.metricInternalMap_apply, Subtype.dist_eq, dist_eq_norm, o, eb, hw0]
        linarith
      · by_cases hnk : n = k
        · subst hnk
          exact Subtype.ext hn.symm
        · exfalso
          have hval : Metric.metricInternalMap o w (eb k) = 1 := by
            simp only [Metric.metricInternalMap_apply, Subtype.dist_eq, dist_eq_norm, o, eb, ← hn,
              zero_sub, norm_neg, norm_single_lpOne, norm_single_sub_single_lpOne (Ne.symm hnk)]
            norm_num
          linarith
    refine ⟨eb k, funext fun x ↦ ?_⟩
    have hconst : Tendsto (fun w ↦ Metric.metricInternalMap o w x) l
        (𝓝 (Metric.metricInternalMap o (eb k) x)) :=
      tendsto_const_nhds.congr' (hev.mono fun w hw ↦ by rw [hw])
    exact (tendsto_nhds_unique (hlim x) hconst).symm
  · push Not at hex
    refine ⟨o, funext fun x ↦ ?_⟩
    rcases mem_lpOneZeroBasisSet_iff.mp x.2 with hx0 | ⟨k, hk⟩
    · have hxo : x = o := Subtype.ext hx0
      rw [hxo, Metric.metricInternalMap_apply_base,
        Metric.apply_base_of_mem_closure_range_metricInternalMap hh]
    · have hxk : x = eb k := Subtype.ext hk.symm
      rw [hxk]
      have hle : h (eb k) ≤ 1 := by
        have habs := Metric.abs_le_of_mem_closure_range_metricInternalMap hh (eb k)
        have hdo : dist (eb k) o = 1 := by
          simp [Subtype.dist_eq, dist_eq_norm, eb, o]
        linarith [(abs_le.mp (habs.trans_eq hdo)).2]
      have hval : Metric.metricInternalMap o o (eb k) = 1 := by
        simp [Metric.metricInternalMap_apply, Subtype.dist_eq, dist_eq_norm, o, eb]
      linarith [hex k]

/-- On $S = \{0\} \cup \{e_n \mid n \in \mathbb{N}\} \subseteq \ell_1$, the basis sequence
$(e_n)$ converges $d$-weakly to every point of $S$ ($\Lambda_d(e_n) = S$). -/
theorem dWeakLimits_lpOneZeroBasisSet_single :
    dWeakLimits (fun n : ℕ ↦ (⟨lp.single 1 n (1 : ℝ), Or.inr ⟨n, rfl⟩⟩ : lpOneZeroBasisSet)) =
      Set.univ := by
  let o : lpOneZeroBasisSet := ⟨0, Or.inl rfl⟩
  let eb (n : ℕ) : lpOneZeroBasisSet := ⟨lp.single 1 n (1 : ℝ), Or.inr ⟨n, rfl⟩⟩
  refine Set.eq_univ_of_forall fun z ↦ mem_dWeakLimits_iff.mpr ?_
  rw [dWeakTendsto_iff_dWeakTendstoAt o, dWeakTendstoAt_iff,
    closure_range_metricInternalMap_lpOneZeroBasisSet]
  rintro _ ⟨w, rfl⟩
  have hz_le : Metric.metricInternalMap o w z ≤ 1 := by
    calc Metric.metricInternalMap o w z = dist z w - dist o w := rfl
      _ ≤ dist z o := by linarith [dist_triangle z o w]
      _ = ‖z.1‖ := by simp [Subtype.dist_eq, dist_eq_norm, o]
      _ ≤ 1 := norm_le_one_of_mem_lpOneZeroBasisSet z
  have hev_one : ∀ᶠ n in atTop, Metric.metricInternalMap o w (eb n) = 1 := by
    rcases mem_lpOneZeroBasisSet_iff.mp w.2 with hw0 | ⟨k, hk⟩
    · refine Filter.Eventually.of_forall fun n ↦ ?_
      simp [Metric.metricInternalMap_apply, Subtype.dist_eq, dist_eq_norm, o, eb, hw0]
    · filter_upwards [eventually_gt_atTop k] with n hn
      simp only [Metric.metricInternalMap_apply, Subtype.dist_eq, dist_eq_norm, o, eb, ← hk,
        zero_sub, norm_neg, norm_single_lpOne, norm_single_sub_single_lpOne hn.ne']
      norm_num
  have hlim_one :
      Filter.liminf (fun n ↦ (Metric.metricInternalMap o w (eb n) : EReal)) atTop = (1 : EReal) :=
    ereal_liminf_eq_of_tendsto (tendsto_const_nhds.congr' (hev_one.mono fun _ h ↦ h.symm))
  rw [hlim_one]
  exact EReal.coe_le_coe_iff.mpr hz_le

/-- For every $n \in \mathbb{N}$, $2^{-1} e_n$ belongs to the closed unit ball of $\ell_1$. -/
theorem half_single_mem_closedBall_lpOne (n : ℕ) :
    (1 / 2 : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ) ∈
      Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, norm_single_lpOne, Real.norm_of_nonneg (by positivity)]
  norm_num

/-- On the closed unit ball $B_{\ell_1}$ of $\ell_1$, for every $w \in B_{\ell_1}$ we have
$\mathbf{h}_w(2^{-1} e_n) \to 1 / 2$ as $n \to \infty$. -/
theorem tendsto_metricInternalMap_closedBall_lpOne_half_single
    (w : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) :
    Tendsto
      (fun n : ℕ ↦
        Metric.metricInternalMap (0 : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) w
          ⟨(1 / 2 : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ),
            half_single_mem_closedBall_lpOne n⟩)
      atTop (𝓝 (1 / 2)) := by
  have hp1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  have hdecay := tendsto_lp_apply_zero hp1 w.1
  have hlim : Tendsto (fun n : ℕ ↦ -|w.1 n| + |w.1 n - 1 / 2|) atTop (𝓝 (1 / 2)) := by
    have h0 : (-|(0 : ℝ)| + |(0 : ℝ) - 1 / 2|) = 1 / 2 := by norm_num
    rw [← h0]
    exact (hdecay.abs.neg).add ((hdecay.sub tendsto_const_nhds).abs)
  have hb0 : (0 : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1).1 = 0 := rfl
  refine hlim.congr fun n ↦ ?_
  simp only [Metric.metricInternalMap_apply, Subtype.dist_eq, dist_eq_norm, hb0, zero_sub, norm_neg]
  rw [norm_sub_rev]
  have hid := norm_sub_smul_single_rpow hp1 w.1 n (1 / 2)
  simp only [ENNReal.toReal_one, Real.rpow_one] at hid
  linarith

/-- On the closed unit ball $X = B_{\ell_1}$ of $\ell_1$, the $d$-weak limit set of
$(2^{-1} e_n)$ is $\Lambda_d(2^{-1} e_n) = 2^{-1} X = \{u \in X \mid \|u\|_1 \le 1 / 2\}$. -/
theorem mem_dWeakLimits_closedBall_lpOne_half_single_iff
    (u : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) :
    u ∈ dWeakLimits (fun n : ℕ ↦
        (⟨(1 / 2 : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ),
          half_single_mem_closedBall_lpOne n⟩ :
          Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1)) ↔
      ‖u.1‖ ≤ 1 / 2 := by
  let b0 : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 := 0
  have hb0 : b0.1 = 0 := rfl
  rw [mem_dWeakLimits_iff, dWeakTendsto_iff_dWeakTendstoAt b0, dWeakTendstoAt_iff,
    closure_range_metricInternalMap_closedBall_lpOne_eq_range b0]
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · have h0 := hu (Metric.metricInternalMap b0 b0) ⟨b0, rfl⟩
    rw [ereal_liminf_eq_of_tendsto (tendsto_metricInternalMap_closedBall_lpOne_half_single b0)]
      at h0
    have h0' := EReal.coe_le_coe_iff.mp h0
    simpa only [Metric.metricInternalMap_apply, Subtype.dist_eq, dist_eq_norm, hb0, norm_zero,
      sub_zero] using h0'
  · rintro _ ⟨w, rfl⟩
    rw [ereal_liminf_eq_of_tendsto (tendsto_metricInternalMap_closedBall_lpOne_half_single w)]
    refine EReal.coe_le_coe_iff.mpr ?_
    simp only [Metric.metricInternalMap_apply, Subtype.dist_eq, dist_eq_norm, hb0, zero_sub,
      norm_neg]
    linarith [norm_sub_le u.1 w.1]

/-- The standard unit basis $(e_n)$ in $\ell_1$ $\Delta$-converges to $0$. -/
theorem deltaTendsto_lpOne_single :
    DeltaTendsto (fun n : ℕ ↦ (lp.single 1 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 1))
      (0 : lp (fun _ : ℕ ↦ ℝ) 1) := by
  rw [deltaTendsto_iff]
  intro y ε hε
  have hp1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  have hdecay := tendsto_lp_apply_zero hp1 y
  have hlim : Tendsto (fun n : ℕ ↦ ‖y‖ - |y n| + |y n - 1|) atTop (𝓝 (‖y‖ + 1)) := by
    have h0 : ‖y‖ - |(0 : ℝ)| + |(0 : ℝ) - 1| = ‖y‖ + 1 := by norm_num
    rw [← h0]
    exact (tendsto_const_nhds.sub hdecay.abs).add ((hdecay.sub tendsto_const_nhds).abs)
  filter_upwards [hlim.eventually (lt_mem_nhds (by linarith : ‖y‖ + 1 - ε < ‖y‖ + 1))] with n hn
  have hid := norm_sub_smul_single_rpow hp1 y n 1
  simp only [ENNReal.toReal_one, Real.rpow_one, one_smul] at hid
  simp only [dist_eq_norm, zero_sub, norm_neg, norm_single_lpOne, hid]
  linarith [norm_nonneg y]

/-- The standard unit basis $(e_n)$ in $\ell_1$ does not converge $d$-weakly to any point
$z \in \ell_1$ (hence $\Delta$-convergence does not agree with weak / $d$-weak convergence on
bounded sequences in $\ell_1$). -/
theorem not_dWeakTendsto_lpOne_single (z : lp (fun _ : ℕ ↦ ℝ) 1) :
    ¬ DWeakTendsto (fun n : ℕ ↦ (lp.single 1 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 1)) z := by
  intro hz
  have hstrong := tendsto_of_dWeakTendsto_lpOne hz
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hstrong (1 / 2) (by positivity)
  have h1 := hN N le_rfl
  have h2 := hN (N + 1) (Nat.le_succ N)
  have h2dist : dist (lp.single (E := fun _ : ℕ ↦ ℝ) 1 N (1 : ℝ))
      (lp.single 1 (N + 1) (1 : ℝ)) = 2 := by
    rw [dist_eq_norm, norm_single_sub_single_lpOne (Nat.ne_of_lt (Nat.lt_succ_self N))]
  have htri := dist_triangle (lp.single (E := fun _ : ℕ ↦ ℝ) 1 N (1 : ℝ)) z
    (lp.single 1 (N + 1) (1 : ℝ))
  rw [h2dist, dist_comm z] at htri
  linarith

end LpOneExamplesAndDelta

end Papers.arxiv_2506_04154
