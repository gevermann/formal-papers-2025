module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ancona, Mohamed Bentaibi, Francesco
   Rossi, "Exponential convergence of multiagent systems with lack of connection",
   arXiv:2510.11334, https://arxiv.org/abs/2510.11334. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Order.Lattice
import Papers.arxiv_2510_11334.Defs
import Papers.arxiv_2510_11334.WellPosedness
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Exponential Barrier Functions and Multi-Step Connectivity Estimates

Quantitative lower-barrier and graph-propagation estimates for one-dimensional linear Carathéodory
consensus systems with unit-bounded measurable interaction weights on $[0, +\infty)$, formalized in
standard Lean axioms:

$$\dot{x}_i(t) = \frac{1}{N} \sum_{j=1}^N M_{ij}(t) (x_j(t) - x_i(t)),
  \qquad M_{ij}(t) \in [0, 1].$$

We establish invariance of scalar lower and upper support bounds, forward persistence of the left
exponential barrier $\Psi_L(\bar{x}, \alpha, t) = \alpha + e^{-\frac{N-1}{N} t}(\bar{x} - \alpha)$,
one-step positivity transfer across any directed edge of the $(T, \mu)$-connectivity graph,
inductive multi-step propagation along directed vertex sequences active over consecutive intervals
$[mT, (m+1)T]$, backward oscillation growth bounds, and concrete non-degenerate benchmark
trajectories.

## Main declarations

* `Papers.arxiv_2510_11334.IsScalarUnitLinearSol`: Carathéodory solution predicate for the
  one-dimensional unit-weight linear multiagent system on $[0, +\infty)$, with integral-equation
  equivalence, time-shift invariance, and affine symmetries.
* `Papers.arxiv_2510_11334.scalar_lower_bound_preserved`,
  `Papers.arxiv_2510_11334.scalar_upper_bound_preserved`,
  `Papers.arxiv_2510_11334.scalar_interval_trapping_lower`,
  `Papers.arxiv_2510_11334.scalar_interval_trapping_upper`: scalar support trapping via quadratic
  truncation and $L^1$ Grönwall estimates.
* `Papers.arxiv_2510_11334.leftBarrier`,
  `Papers.arxiv_2510_11334.leftBarrier_le_of_le`,
  `Papers.arxiv_2510_11334.leftBarrier_le_of_mem_Icc`: left exponential barrier $\Psi_L$ and
  forward barrier persistence.
* `Papers.arxiv_2510_11334.stepEta`,
  `Papers.arxiv_2510_11334.one_step_barrier_bound`,
  `Papers.arxiv_2510_11334.one_step_barrier_bound_shift`: one-step connectivity gain
  $\eta = \frac{\mu T}{N + \mu T}$ and edge propagation bound.
* `Papers.arxiv_2510_11334.path_sequence_barrier_bound_step`,
  `Papers.arxiv_2510_11334.path_sequence_barrier_bound`,
  `Papers.arxiv_2510_11334.path_sequence_barrier_bound_inf`,
  `Papers.arxiv_2510_11334.path_sequence_barrier_bound_shift`,
  `Papers.arxiv_2510_11334.path_sequence_barrier_bound_of_le_length`: multi-step path propagation
  estimates across time-stepped connectivity sequences.
* `Papers.arxiv_2510_11334.scalar_abs_sub_le_of_bounds`,
  `Papers.arxiv_2510_11334.scalar_abs_sub_le_mul_exp_of_le`: forward and backward pairwise
  oscillation bounds.
* `Papers.arxiv_2510_11334.constUnitTrajectory`,
  `Papers.arxiv_2510_11334.isScalarUnitLinearSol_constUnitTrajectory`,
  `Papers.arxiv_2510_11334.exists_nontrivial_scalarUnitLinearSol_with_edge`: explicit
  all-to-all linear consensus solutions witnessing joint hypothesis satisfiability.

## Source correspondence

* `PE1st2ndArxiv.tex` (`arXiv:2510.11334v1`):
  * Equation `\eqref{e-ODEmain}`: `IsScalarUnitLinearSol`, `isScalarUnitLinearSol_def`,
    `isScalarUnitLinearSol_iff`, `isScalarUnitLinearSol_iff_eq_add_intervalIntegral`.
  * Proposition `\label{p-contractive}` (scalar interval invariance used in Section 3):
    `scalar_lower_bound_preserved`, `scalar_upper_bound_preserved`,
    `scalar_interval_trapping_lower`, `scalar_interval_trapping_upper`.
  * Section `\label{s-barrier}`, Proposition `\label{p-barrier}`: `leftBarrier`,
    `leftBarrier_le_of_le`, `leftBarrier_le_of_mem_Icc`, `leftBarrier_shift_le_of_le`.
  * Section `\label{s-graph}`, Proposition `\label{p-1step}`: `stepEta`,
    `one_step_barrier_bound`, `one_step_barrier_bound_shift`.
  * Section `\label{s-graph}`, Proposition `\label{p-keylemma}`:
    `path_sequence_barrier_bound_step`, `path_sequence_barrier_bound`,
    `path_sequence_barrier_bound_inf`, `path_sequence_barrier_bound_shift`,
    `path_sequence_barrier_bound_of_le_length`.
  * Section `\label{s-proof}`, Equations `\eqref{e-stimaL}`–`\eqref{e-stimaR}`:
    `scalar_abs_sub_le_of_bounds`, `scalar_abs_sub_le_mul_exp_of_le`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_11334

/-! ### Private analytic and algebraic helpers -/

section Helpers

private lemma barrier_hasDerivAt_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {t : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun r ↦ ∑ i ∈ s, f i r) (∑ i ∈ s, f' i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℝ)
  | insert i s hi ih =>
    have hsum : (fun r ↦ ∑ j ∈ insert i s, f j r) = fun r ↦ f i r + ∑ j ∈ s, f j r := by
      ext r; exact Finset.sum_insert hi
    rw [hsum, Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma barrier_absolutelyContinuousOnInterval_const (c a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) a b :=
  (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval

private lemma barrier_contDiff_max_zero_sq :
    ContDiff ℝ 1 (fun v : ℝ ↦ (max 0 v) ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_posPartSq u).differentiableAt, ?_⟩
  have hderiv : deriv (fun v : ℝ ↦ (max 0 v) ^ 2) = fun u ↦ 2 * max 0 u := by
    ext u; exact (hasDerivAt_posPartSq u).deriv
  rw [hderiv]
  exact continuous_const.mul (continuous_const.max continuous_id)

private lemma barrier_max_zero_mul_self (u : ℝ) :
    max 0 u * u = (max 0 u) ^ 2 := by
  rcases le_total 0 u with hu | hu
  · simp [max_eq_right hu, sq]
  · simp [max_eq_left hu]

private lemma barrier_max_zero_mul_sub_le_sq (u v : ℝ) :
    max 0 u * (v - u) ≤ (max 0 v) ^ 2 := by
  set a : ℝ := max 0 u
  set b : ℝ := max 0 v
  have ha0 : 0 ≤ a := le_max_left 0 u
  have hvb : v ≤ b := le_max_right 0 v
  have hau : a * u = a ^ 2 := barrier_max_zero_mul_self u
  have hab : a * v ≤ a * b := mul_le_mul_of_nonneg_left hvb ha0
  nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]

private lemma barrier_measurePreserving_add_left_Ici {t₀ : ℝ} :
    MeasurePreserving (fun t ↦ t₀ + t)
      (volume.restrict (Ici 0)) (volume.restrict (Ici t₀)) := by
  have hpre : (fun t ↦ t₀ + t) ⁻¹' Ici t₀ = Ici (0 : ℝ) := by ext t; simp [mem_Ici]
  have hmp := (measurePreserving_add_left (volume : Measure ℝ) t₀).restrict_preimage
    (s := Ici t₀) measurableSet_Ici
  rwa [hpre] at hmp

end Helpers

/-! ### One-dimensional unit-bounded linear Carathéodory consensus solutions -/

section ScalarLinearSol

/-- `IsScalarUnitLinearSol M x` states that `x : ℝ → Fin N → ℝ` is a Carathéodory solution on
`[0, +∞)` of the one-dimensional linear consensus system
`x'_i(t) = (1 / N) * ∑ j, M i j t * (x t j - x t i)` with measurable interaction weights
`M i j : ℝ → ℝ` taking values in `[0, 1]` on `[0, +∞)`. -/
def IsScalarUnitLinearSol {N : ℕ} (M : Fin N → Fin N → ℝ → ℝ) (x : ℝ → Fin N → ℝ) : Prop :=
  (∀ i j, AEStronglyMeasurable (M i j) (MeasureTheory.volume.restrict (Set.Ici 0))) ∧
    (∀ i j, ∀ t ≥ 0, M i j t ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ a b, 0 ≤ a → a ≤ b → ∀ i, AbsolutelyContinuousOnInterval (fun t ↦ x t i) a b) ∧
    (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici 0),
      ∀ i, HasDerivAt (fun s ↦ x s i)
        ((1 / (N : ℝ)) * ∑ j : Fin N, M i j t * (x t j - x t i)) t)

/-- Definitional unfolding of `IsScalarUnitLinearSol`. -/
theorem isScalarUnitLinearSol_def {N : ℕ} (M : Fin N → Fin N → ℝ → ℝ) (x : ℝ → Fin N → ℝ) :
    IsScalarUnitLinearSol M x =
      ((∀ i j, AEStronglyMeasurable (M i j) (MeasureTheory.volume.restrict (Set.Ici 0))) ∧
        (∀ i j, ∀ t ≥ 0, M i j t ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ a b, 0 ≤ a → a ≤ b → ∀ i, AbsolutelyContinuousOnInterval (fun t ↦ x t i) a b) ∧
        (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici 0),
          ∀ i, HasDerivAt (fun s ↦ x s i)
            ((1 / (N : ℝ)) * ∑ j : Fin N, M i j t * (x t j - x t i)) t)) := rfl

@[simp, grind =]
theorem isScalarUnitLinearSol_iff {N : ℕ} (M : Fin N → Fin N → ℝ → ℝ) (x : ℝ → Fin N → ℝ) :
    IsScalarUnitLinearSol M x ↔
      (∀ i j, AEStronglyMeasurable (M i j) (MeasureTheory.volume.restrict (Set.Ici 0))) ∧
        (∀ i j, ∀ t ≥ 0, M i j t ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ a b, 0 ≤ a → a ≤ b → ∀ i, AbsolutelyContinuousOnInterval (fun t ↦ x t i) a b) ∧
        (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici 0),
          ∀ i, HasDerivAt (fun s ↦ x s i)
            ((1 / (N : ℝ)) * ∑ j : Fin N, M i j t * (x t j - x t i)) t) := Iff.rfl

section Accessors

variable {N : ℕ} {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → ℝ}

/-- Almost-everywhere strong measurability of each weight `M i j` on `[0, +∞)`. -/
theorem IsScalarUnitLinearSol.aestronglyMeasurable (h : IsScalarUnitLinearSol M x)
    (i j : Fin N) : AEStronglyMeasurable (M i j) (volume.restrict (Ici 0)) := h.1 i j

/-- Pointwise unit-interval bound `M i j t ∈ [0, 1]` for `t ≥ 0`. -/
theorem IsScalarUnitLinearSol.mem_Icc (h : IsScalarUnitLinearSol M x)
    (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) : M i j t ∈ Icc (0 : ℝ) 1 := h.2.1 i j t ht

/-- Nonnegativity `0 ≤ M i j t` for `t ≥ 0`. -/
theorem IsScalarUnitLinearSol.weight_nonneg (h : IsScalarUnitLinearSol M x)
    (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ M i j t := (h.mem_Icc i j ht).1

/-- Upper bound `M i j t ≤ 1` for `t ≥ 0`. -/
theorem IsScalarUnitLinearSol.weight_le_one (h : IsScalarUnitLinearSol M x)
    (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) : M i j t ≤ 1 := (h.mem_Icc i j ht).2

/-- Absolute continuity of each coordinate `t ↦ x t i` on `[a, b]` for `0 ≤ a ≤ b`. -/
theorem IsScalarUnitLinearSol.absolutelyContinuousOnInterval (h : IsScalarUnitLinearSol M x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (i : Fin N) :
    AbsolutelyContinuousOnInterval (fun t ↦ x t i) a b := h.2.2.1 a b ha hab i

/-- Continuity of each coordinate `t ↦ x t i` on `[a, b]` for `0 ≤ a ≤ b`. -/
theorem IsScalarUnitLinearSol.continuousOn (h : IsScalarUnitLinearSol M x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (i : Fin N) :
    ContinuousOn (fun t ↦ x t i) (Icc a b) :=
  uIcc_of_le hab ▸ (h.absolutelyContinuousOnInterval ha hab i).continuousOn'

/-- Continuity of each coordinate `t ↦ x t i` on `[0, +∞)`. -/
theorem IsScalarUnitLinearSol.continuousOn_Ici (h : IsScalarUnitLinearSol M x) (i : Fin N) :
    ContinuousOn (fun t ↦ x t i) (Ici 0) := by
  intro t ht
  have ht0 : 0 ≤ t := ht
  have hmem : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici 0] t :=
    mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, mem_Iio.mpr (by linarith),
      fun _ hs ↦ ⟨hs.2, hs.1.le⟩⟩
  exact ((h.continuousOn (a := 0) (b := t + 1) le_rfl (by linarith) i) t
    ⟨ht0, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- Almost-everywhere differential equation on `[0, +∞)`. -/
theorem IsScalarUnitLinearSol.ae_hasDerivAt (h : IsScalarUnitLinearSol M x) :
    ∀ᵐ t ∂volume.restrict (Ici 0),
      ∀ i, HasDerivAt (fun s ↦ x s i)
        ((1 / (N : ℝ)) * ∑ j : Fin N, M i j t * (x t j - x t i)) t := h.2.2.2

/-- Almost-everywhere differential equation restricted to `[a, b]` for `0 ≤ a`. -/
theorem IsScalarUnitLinearSol.ae_hasDerivAt_Icc (h : IsScalarUnitLinearSol M x)
    {a b : ℝ} (ha : 0 ≤ a) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      ∀ i, HasDerivAt (fun s ↦ x s i)
        ((1 / (N : ℝ)) * ∑ j : Fin N, M i j t * (x t j - x t i)) t :=
  ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ha.trans ht.1) h.ae_hasDerivAt

private lemma barrier_integrableOn_weight_aux
    {M : Fin N → Fin N → ℝ → ℝ}
    (hmeas : ∀ i j, AEStronglyMeasurable (M i j) (volume.restrict (Ici 0)))
    (hbnd : ∀ i j, ∀ t ≥ 0, M i j t ∈ Icc (0 : ℝ) 1)
    (i j : Fin N) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (M i j) (Icc a b) := by
  have hsub : Icc a b ⊆ Ici (0 : ℝ) := fun _ ht ↦ ha.trans ht.1
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
    ((hmeas i j).mono_set hsub) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hm := hbnd i j t (hsub ht)
  rw [Real.norm_of_nonneg hm.1]
  exact hm.2

/-- Integrability of each weight `M i j` on `[a, b]` for `0 ≤ a`. -/
theorem IsScalarUnitLinearSol.integrableOn_weight (h : IsScalarUnitLinearSol M x)
    (i j : Fin N) {a b : ℝ} (ha : 0 ≤ a) : IntegrableOn (M i j) (Icc a b) :=
  barrier_integrableOn_weight_aux h.aestronglyMeasurable h.2.1 i j ha

/-- Interval integrability of each weight `M i j` on `a..b` for `0 ≤ a ≤ b`. -/
theorem IsScalarUnitLinearSol.intervalIntegrable_weight (h : IsScalarUnitLinearSol M x)
    (i j : Fin N) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (M i j) volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (h.integrableOn_weight i j ha)

private lemma barrier_integrableOn_rhs_aux
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → ℝ}
    (hmeas : ∀ i j, AEStronglyMeasurable (M i j) (volume.restrict (Ici 0)))
    (hbnd : ∀ i j, ∀ t ≥ 0, M i j t ∈ Icc (0 : ℝ) 1)
    {a b : ℝ} (ha : 0 ≤ a) (hcont : ∀ j, ContinuousOn (fun t ↦ x t j) (Icc a b))
    (i : Fin N) :
    IntegrableOn
      (fun t ↦ (1 / (N : ℝ)) * ∑ j : Fin N, M i j t * (x t j - x t i)) (Icc a b) := by
  have hsum : IntegrableOn (fun t ↦ ∑ j : Fin N, M i j t * (x t j - x t i)) (Icc a b) :=
    integrableOn_sum Finset.univ fun j _ ↦ by
      have hc : ContinuousOn (fun t ↦ x t j - x t i) (Icc a b) := (hcont j).sub (hcont i)
      simpa only [smul_eq_mul] using integrableOn_smul_continuousOn
        (barrier_integrableOn_weight_aux hmeas hbnd i j ha) hc
  exact Integrable.const_mul hsum (1 / (N : ℝ))

/-- Integrability of the consensus vector field on `[a, b]` for `0 ≤ a ≤ b`. -/
theorem IsScalarUnitLinearSol.integrableOn_rhs (h : IsScalarUnitLinearSol M x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (i : Fin N) :
    IntegrableOn
      (fun t ↦ (1 / (N : ℝ)) * ∑ j : Fin N, M i j t * (x t j - x t i)) (Icc a b) :=
  barrier_integrableOn_rhs_aux h.aestronglyMeasurable h.2.1 ha
    (fun j ↦ h.continuousOn ha hab j) i

/-- Forward integral equation satisfied by `IsScalarUnitLinearSol` on `[a, b]` (`0 ≤ a ≤ b`). -/
theorem IsScalarUnitLinearSol.eq_add_intervalIntegral (h : IsScalarUnitLinearSol M x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (i : Fin N) :
    ∀ t ∈ Icc a b,
      x t i = x a i +
        ∫ s in a..t, (1 / (N : ℝ)) * ∑ j : Fin N, M i j s * (x s j - x s i) := by
  refine (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
    (h.integrableOn_rhs ha hab i)).mp ⟨h.absolutelyContinuousOnInterval ha hab i, ?_⟩
  filter_upwards [h.ae_hasDerivAt_Icc ha] with t ht
  exact ht i

/-- Backward integral equation satisfied by `IsScalarUnitLinearSol` on `[a, b]` (`0 ≤ a ≤ b`). -/
theorem IsScalarUnitLinearSol.eq_sub_intervalIntegral_right (h : IsScalarUnitLinearSol M x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (i : Fin N) :
    ∀ t ∈ Icc a b,
      x t i = x b i -
        ∫ s in t..b, (1 / (N : ℝ)) * ∑ j : Fin N, M i j s * (x s j - x s i) := by
  refine (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
    hab (h.integrableOn_rhs ha hab i)).mp ⟨h.absolutelyContinuousOnInterval ha hab i, ?_⟩
  filter_upwards [h.ae_hasDerivAt_Icc ha] with t ht
  exact ht i

/-- Integral-equation characterization of `IsScalarUnitLinearSol`: for unit-bounded measurable
weights on `[0, +∞)`, `x` is a Carathéodory solution if and only if each coordinate is continuous
on compact intervals `[a, b] ⊆ [0, +∞)` and satisfies the interval integral equation. -/
theorem isScalarUnitLinearSol_iff_eq_add_intervalIntegral
    (hmeas : ∀ i j, AEStronglyMeasurable (M i j) (volume.restrict (Ici 0)))
    (hbnd : ∀ i j, ∀ t ≥ 0, M i j t ∈ Icc (0 : ℝ) 1) :
    IsScalarUnitLinearSol M x ↔
      (∀ a b, 0 ≤ a → a ≤ b → ∀ i, ContinuousOn (fun t ↦ x t i) (Icc a b)) ∧
        ∀ a b, 0 ≤ a → a ≤ b → ∀ i, ∀ t ∈ Icc a b,
          x t i = x a i +
            ∫ s in a..t, (1 / (N : ℝ)) * ∑ j : Fin N, M i j s * (x s j - x s i) := by
  constructor
  · exact fun h ↦ ⟨fun a b ha hab i ↦ h.continuousOn ha hab i,
      fun a b ha hab i ↦ h.eq_add_intervalIntegral ha hab i⟩
  · rintro ⟨hcont, hint⟩
    have hac_deriv : ∀ a b, 0 ≤ a → a ≤ b → ∀ i,
        AbsolutelyContinuousOnInterval (fun t ↦ x t i) a b ∧
          ∀ᵐ t ∂volume.restrict (Icc a b),
            HasDerivAt (fun s ↦ x s i)
              ((1 / (N : ℝ)) * ∑ j : Fin N, M i j t * (x t j - x t i)) t := fun a b ha hab i ↦
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
        (barrier_integrableOn_rhs_aux hmeas hbnd ha (fun j ↦ hcont a b ha hab j) i)).mpr
        (hint a b ha hab i)
    refine ⟨hmeas, hbnd, fun a b ha hab i ↦ (hac_deriv a b ha hab i).1, ?_⟩
    have hcover : Ici (0 : ℝ) = ⋃ n : ℕ, Icc (0 : ℝ) ((n : ℝ) + 1) := by
      ext t; simp only [mem_Ici, mem_iUnion, mem_Icc]
      exact ⟨fun ht ↦ ⟨⌊t⌋₊, ht, (Nat.lt_floor_add_one t).le⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
    rw [hcover, ae_restrict_iUnion_iff]
    exact fun n ↦ ae_all_iff.mpr fun i ↦ (hac_deriv 0 ((n : ℝ) + 1) le_rfl (by positivity) i).2

/-- Time-shift invariance: if `x` solves the unit-bounded linear system with weights `M` and
`0 ≤ t₀`, then `t ↦ x (t₀ + t)` solves the system with shifted weights `t ↦ M i j (t₀ + t)`. -/
theorem IsScalarUnitLinearSol.timeShift (h : IsScalarUnitLinearSol M x)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsScalarUnitLinearSol (fun i j t ↦ M i j (t₀ + t)) (fun t ↦ x (t₀ + t)) := by
  have hmp := barrier_measurePreserving_add_left_Ici (t₀ := t₀)
  have hsub : Ici t₀ ⊆ Ici (0 : ℝ) := Ici_subset_Ici.mpr ht₀
  have hmeas' : ∀ i j,
      AEStronglyMeasurable (fun t ↦ M i j (t₀ + t)) (volume.restrict (Ici 0)) := fun i j ↦
    ((h.aestronglyMeasurable i j).mono_set hsub).comp_quasiMeasurePreserving
      hmp.quasiMeasurePreserving
  have hbnd' : ∀ i j, ∀ t ≥ 0, M i j (t₀ + t) ∈ Icc (0 : ℝ) 1 := fun i j t ht ↦
    h.mem_Icc i j (add_nonneg ht₀ ht)
  rw [isScalarUnitLinearSol_iff_eq_add_intervalIntegral hmeas' hbnd']
  refine ⟨fun a b ha hab i ↦ ?_, fun a b ha hab i t ht ↦ ?_⟩
  · have hab' : t₀ + a ≤ t₀ + b := by linarith
    exact (h.continuousOn (a := t₀ + a) (b := t₀ + b) (add_nonneg ht₀ ha) hab' i).comp
      (continuous_const.add continuous_id).continuousOn
      (fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  · have hab' : t₀ + a ≤ t₀ + b := by linarith
    have ht' : t₀ + t ∈ Icc (t₀ + a) (t₀ + b) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have heq := h.eq_add_intervalIntegral (a := t₀ + a) (b := t₀ + b)
      (add_nonneg ht₀ ha) hab' i (t₀ + t) ht'
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun u ↦ (1 / (N : ℝ)) * ∑ j : Fin N, M i j u * (x u j - x u i)) t₀ (a := a) (b := t)
    rwa [hcomp]

/-- Affine reflection invariance: if `x` solves the unit-bounded linear system with weights `M`,
then for any scalar `c : ℝ`, `t ↦ fun i ↦ c - x t i` solves the system with the same weights `M`. -/
theorem IsScalarUnitLinearSol.const_sub (h : IsScalarUnitLinearSol M x) (c : ℝ) :
    IsScalarUnitLinearSol M (fun t i ↦ c - x t i) := by
  refine ⟨h.aestronglyMeasurable, h.2.1, fun a b ha hab i ↦ ?_, ?_⟩
  · exact (barrier_absolutelyContinuousOnInterval_const c a b).sub
      (h.absolutelyContinuousOnInterval ha hab i)
  · filter_upwards [h.ae_hasDerivAt] with t ht i
    refine ((hasDerivAt_const t c).sub (ht i)).congr_deriv ?_
    simp only [zero_sub, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Sign-reversal invariance: if `x` solves the unit-bounded linear system with weights `M`,
then `t ↦ -x t` solves the system with the same weights `M`. -/
theorem IsScalarUnitLinearSol.neg (h : IsScalarUnitLinearSol M x) :
    IsScalarUnitLinearSol M (fun t i ↦ -x t i) := by
  simpa only [zero_sub] using h.const_sub 0

/-- Translation invariance in state space: adding a common constant `c` to all agents preserves
`IsScalarUnitLinearSol`. -/
theorem IsScalarUnitLinearSol.add_const (h : IsScalarUnitLinearSol M x) (c : ℝ) :
    IsScalarUnitLinearSol M (fun t i ↦ x t i + c) := by
  simpa only [zero_sub, sub_neg_eq_add, add_comm c] using (h.const_sub 0).const_sub c

end Accessors
end ScalarLinearSol

/-! ### Scalar support trapping and pairwise oscillation bounds -/

section SupportTrapping

/-- Lower support invariance for the 1D linear Carathéodory consensus system: if `1 ≤ N` and
`α ≤ x 0 i` for all agents `i`, then `α ≤ x t i` for all `t ≥ 0` and all `i`. -/
theorem scalar_lower_bound_preserved {N : ℕ} (hN : 1 ≤ N)
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → ℝ} {α : ℝ}
    (hsol : IsScalarUnitLinearSol M x) (h0 : ∀ i : Fin N, α ≤ x 0 i)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    α ≤ x t i := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let φ : ℝ → ℝ := fun u ↦ (max 0 u) ^ 2
  let g : ℝ → ℝ := fun s ↦ ∑ k : Fin N, φ (α - x s k)
  have hg_ac : AbsolutelyContinuousOnInterval g 0 t := by
    refine ac_finset_sum Finset.univ (g := fun k s ↦ φ (α - x s k)) fun k _ ↦ ?_
    exact ((barrier_absolutelyContinuousOnInterval_const α 0 t).sub
      (hsol.absolutelyContinuousOnInterval le_rfl ht k)).comp_of_contDiffAt (φ := φ)
      fun _ _ ↦ barrier_contDiff_max_zero_sq.contDiffAt
  have hg0 : g 0 = 0 := Finset.sum_eq_zero fun k _ ↦ by
    simp [φ, max_eq_left (sub_nonpos.mpr (h0 k))]
  have hg_cont : ContinuousOn g (Icc 0 t) := uIcc_of_le ht ▸ hg_ac.continuousOn'
  have hderiv_le : ∀ᵐ s ∂volume.restrict (Icc 0 t), deriv g s ≤ 2 * g s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hsol.ae_hasDerivAt_Icc le_rfl)]
      with s hs hst
    have hdg : HasDerivAt g
        (∑ k : Fin N,
          (2 * max 0 (α - x s k)) *
            (-((1 / (N : ℝ)) * ∑ j : Fin N, M k j s * (x s j - x s k)))) s := by
      refine barrier_hasDerivAt_finset_sum Finset.univ fun k _ ↦ ?_
      have huk : HasDerivAt (fun r ↦ α - x r k)
          (-((1 / (N : ℝ)) * ∑ j : Fin N, M k j s * (x s j - x s k))) s :=
        ((hasDerivAt_const s α).sub (hs hst k)).congr_deriv (zero_sub _)
      exact (hasDerivAt_posPartSq (α - x s k)).comp s huk
    rw [hdg.deriv]
    have hterm : ∀ k j : Fin N,
        M k j s * (max 0 (α - x s k) * (x s k - x s j)) ≤ φ (α - x s j) := by
      intro k j
      have h1 : max 0 (α - x s k) * (x s k - x s j) ≤ φ (α - x s j) := by
        rw [show x s k - x s j = (α - x s j) - (α - x s k) by ring]
        exact barrier_max_zero_mul_sub_le_sq (α - x s k) (α - x s j)
      calc M k j s * (max 0 (α - x s k) * (x s k - x s j))
        _ ≤ M k j s * φ (α - x s j) :=
            mul_le_mul_of_nonneg_left h1 (hsol.weight_nonneg k j hst.1)
        _ ≤ 1 * φ (α - x s j) :=
            mul_le_mul_of_nonneg_right (hsol.weight_le_one k j hst.1) (sq_nonneg _)
        _ = φ (α - x s j) := one_mul _
    have hrewrite :
        (∑ k : Fin N,
          (2 * max 0 (α - x s k)) *
            (-((1 / (N : ℝ)) * ∑ j : Fin N, M k j s * (x s j - x s k)))) =
        (2 / (N : ℝ)) *
          ∑ k : Fin N, ∑ j : Fin N, M k j s * (max 0 (α - x s k) * (x s k - x s j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrewrite]
    have hsum_le :
        (∑ k : Fin N, ∑ j : Fin N, M k j s * (max 0 (α - x s k) * (x s k - x s j))) ≤
          (N : ℝ) * g s := by
      calc ∑ k : Fin N, ∑ j : Fin N, M k j s * (max 0 (α - x s k) * (x s k - x s j))
        _ ≤ ∑ _k : Fin N, ∑ j : Fin N, φ (α - x s j) :=
            Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ hterm k j
        _ = (N : ℝ) * g s := by simp [g]
    calc (2 / (N : ℝ)) *
          ∑ k : Fin N, ∑ j : Fin N, M k j s * (max 0 (α - x s k) * (x s k - x s j))
      _ ≤ (2 / (N : ℝ)) * ((N : ℝ) * g s) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 * g s := by field_simp [hN_pos.ne']
  have h2g_int : IntegrableOn (fun s ↦ 2 * g s) (Icc 0 t) := by
    simpa only [smul_eq_mul] using integrableOn_smul_continuousOn
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) hg_cont
  have hg_int_ineq : ∀ r ∈ Icc 0 t, g r ≤ 0 + ∫ s in (0 : ℝ)..r, 2 * g s := by
    intro r hr
    have hsub_u : uIcc 0 r ⊆ uIcc 0 t := by
      rw [uIcc_of_le hr.1, uIcc_of_le ht]; exact Icc_subset_Icc_right hr.2
    have hsub_Icc : Icc 0 r ⊆ Icc 0 t := Icc_subset_Icc_right hr.2
    have hgr_ac : AbsolutelyContinuousOnInterval g 0 r := hg_ac.mono hsub_u
    have h2g_ri : IntervalIntegrable (fun s ↦ 2 * g s) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr (h2g_int.mono_set hsub_Icc)
    linarith [hgr_ac.integral_deriv_eq_sub,
      intervalIntegral.integral_mono_ae_restrict hr.1 hgr_ac.intervalIntegrable_deriv h2g_ri
        (ae_restrict_of_ae_restrict_of_subset hsub_Icc hderiv_le)]
  have hgt_le : g t ≤ 0 * Real.exp (∫ _s in (0 : ℝ)..t, (2 : ℝ)) :=
    ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hg_cont
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ by positivity) hg_int_ineq t ⟨ht, le_rfl⟩
  rw [zero_mul] at hgt_le
  have hsq0 : (max 0 (α - x t i)) ^ 2 ≤ 0 :=
    (Finset.single_le_sum (fun k _ ↦ sq_nonneg (max 0 (α - x t k)))
      (Finset.mem_univ i)).trans hgt_le
  have hmax0 : max 0 (α - x t i) = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
  linarith [le_max_right 0 (α - x t i)]

/-- Upper support invariance for the 1D linear Carathéodory consensus system: if `1 ≤ N` and
`x 0 i ≤ β` for all agents `i`, then `x t i ≤ β` for all `t ≥ 0` and all `i`. -/
theorem scalar_upper_bound_preserved {N : ℕ} (hN : 1 ≤ N)
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → ℝ} {β : ℝ}
    (hsol : IsScalarUnitLinearSol M x) (h0 : ∀ i : Fin N, x 0 i ≤ β)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    x t i ≤ β := by
  have hneg := scalar_lower_bound_preserved hN hsol.neg (α := -β)
    (fun k ↦ neg_le_neg (h0 k)) ht i
  linarith

/-- Time-shifted lower support trapping: if `1 ≤ N`, `0 ≤ t₀`, and `α ≤ x t₀ i` for all `i`,
then `α ≤ x t i` for all `t ≥ t₀` and all `i`. -/
theorem scalar_interval_trapping_lower {N : ℕ} (hN : 1 ≤ N)
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → ℝ} {α t₀ t : ℝ}
    (hsol : IsScalarUnitLinearSol M x) (ht₀ : 0 ≤ t₀)
    (h0 : ∀ i : Fin N, α ≤ x t₀ i) (ht : t₀ ≤ t) (i : Fin N) :
    α ≤ x t i := by
  have hshift := scalar_lower_bound_preserved hN (hsol.timeShift ht₀)
    (fun k ↦ by simpa only [add_zero] using h0 k) (sub_nonneg.mpr ht) i
  simpa only [add_sub_cancel] using hshift

/-- Time-shifted upper support trapping: if `1 ≤ N`, `0 ≤ t₀`, and `x t₀ i ≤ β` for all `i`,
then `x t i ≤ β` for all `t ≥ t₀` and all `i`. -/
theorem scalar_interval_trapping_upper {N : ℕ} (hN : 1 ≤ N)
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → ℝ} {β t₀ t : ℝ}
    (hsol : IsScalarUnitLinearSol M x) (ht₀ : 0 ≤ t₀)
    (h0 : ∀ i : Fin N, x t₀ i ≤ β) (ht : t₀ ≤ t) (i : Fin N) :
    x t i ≤ β := by
  have hshift := scalar_upper_bound_preserved hN (hsol.timeShift ht₀)
    (fun k ↦ by simpa only [add_zero] using h0 k) (sub_nonneg.mpr ht) i
  simpa only [add_sub_cancel] using hshift

/-- Forward pairwise oscillation bound: if `1 ≤ N`, `0 ≤ t₀ ≤ t`, and every coordinate at `t₀`
lies in `[α, β]`, then `|x t i - x t j| ≤ β - α` for all `i, j`. -/
theorem scalar_abs_sub_le_of_bounds {N : ℕ} (hN : 1 ≤ N)
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → ℝ} {α β t₀ t : ℝ}
    (hsol : IsScalarUnitLinearSol M x) (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t)
    (hlow : ∀ k : Fin N, α ≤ x t₀ k) (hhigh : ∀ k : Fin N, x t₀ k ≤ β)
    (i j : Fin N) :
    |x t i - x t j| ≤ β - α := by
  have hi_l := scalar_interval_trapping_lower hN hsol ht₀ hlow ht i
  have hi_u := scalar_interval_trapping_upper hN hsol ht₀ hhigh ht i
  have hj_l := scalar_interval_trapping_lower hN hsol ht₀ hlow ht j
  have hj_u := scalar_interval_trapping_upper hN hsol ht₀ hhigh ht j
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Backward pairwise oscillation growth bound: for `1 ≤ N` and `0 ≤ t₀ ≤ t₁`, if `B` bounds
all pairwise differences `|x t₁ p - x t₁ q|` at time `t₁`, then every pairwise difference at `t₀`
satisfies `|x t₀ i - x t₀ j| ≤ Real.exp (2 * (((N : ℝ) - 1) / (N : ℝ)) * (t₁ - t₀)) * B`. -/
theorem scalar_abs_sub_le_mul_exp_of_le {N : ℕ} (hN : 1 ≤ N)
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → ℝ} {t₀ t₁ B : ℝ}
    (hsol : IsScalarUnitLinearSol M x) (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁)
    (hB : ∀ p q : Fin N, |x t₁ p - x t₁ q| ≤ B) (i j : Fin N) :
    |x t₀ i - x t₀ j| ≤
      Real.exp (2 * (((N : ℝ) - 1) / (N : ℝ)) * (t₁ - t₀)) * B := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hne : (Finset.univ : Finset (Fin N × Fin N)).Nonempty :=
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
  let D : ℝ → ℝ := fun s ↦
    Finset.univ.sup' hne (fun pq : Fin N × Fin N ↦ |x s pq.1 - x s pq.2|)
  have hfg : ∀ pq ∈ (Finset.univ : Finset (Fin N × Fin N)),
      ContinuousOn (fun s ↦ |x s pq.1 - x s pq.2|) (Icc t₀ t₁) := fun pq _ ↦
    ((hsol.continuousOn ht₀ ht pq.1).sub (hsol.continuousOn ht₀ ht pq.2)).abs
  have hD_cont : ContinuousOn D (Icc t₀ t₁) :=
    (ContinuousOn.finset_sup' hne hfg).congr
      fun s _ ↦ (Finset.sup'_apply hne (fun pq r ↦ |x r pq.1 - x r pq.2|) s).symm
  let c : ℝ := 2 * (((N : ℝ) - 1) / (N : ℝ))
  have hc_nonneg : 0 ≤ c := by positivity
  let rhs : Fin N → ℝ → ℝ := fun p r ↦
    (1 / (N : ℝ)) * ∑ k : Fin N, M p k r * (x r k - x r p)
  have hrhs_bound : ∀ p : Fin N, ∀ r ≥ 0,
      |rhs p r| ≤ (((N : ℝ) - 1) / (N : ℝ)) * D r := by
    intro p r hr
    have hsum_er :
        (∑ k : Fin N, M p k r * (x r k - x r p)) =
          ∑ k ∈ Finset.univ.erase p, M p k r * (x r k - x r p) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]; simp
    dsimp only [rhs]
    rw [hsum_er, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ))]
    have hcard : ((Finset.univ.erase p).card : ℝ) = (N : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_fin, Nat.cast_sub hN,
        Nat.cast_one]
    have hle_sum :
        |∑ k ∈ Finset.univ.erase p, M p k r * (x r k - x r p)| ≤
          ((N : ℝ) - 1) * D r := by
      calc |∑ k ∈ Finset.univ.erase p, M p k r * (x r k - x r p)|
        _ ≤ ∑ k ∈ Finset.univ.erase p, |M p k r * (x r k - x r p)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.univ.erase p, D r := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hsol.weight_nonneg p k hr)]
            simpa only [one_mul] using mul_le_mul (hsol.weight_le_one p k hr)
              (Finset.le_sup' (f := fun pq : Fin N × Fin N ↦ |x r pq.1 - x r pq.2|)
                (Finset.mem_univ (k, p))) (abs_nonneg _) zero_le_one
        _ = ((N : ℝ) - 1) * D r := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
    calc (1 / (N : ℝ)) * |∑ k ∈ Finset.univ.erase p, M p k r * (x r k - x r p)|
      _ ≤ (1 / (N : ℝ)) * (((N : ℝ) - 1) * D r) :=
          mul_le_mul_of_nonneg_left hle_sum (by positivity)
      _ = (((N : ℝ) - 1) / (N : ℝ)) * D r := by ring
  have hcD_int : IntegrableOn (fun r ↦ c * D r) (Icc t₀ t₁) := by
    simpa only [smul_eq_mul] using integrableOn_smul_continuousOn
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) hD_cont
  have hD_ineq : ∀ s ∈ Icc t₀ t₁, D s ≤ D t₁ + ∫ r in s..t₁, c * D r := by
    intro s hs
    refine Finset.sup'_le hne _ fun pq _ ↦ ?_
    have heq1 : x s pq.1 = x t₁ pq.1 - ∫ r in s..t₁, rhs pq.1 r :=
      hsol.eq_sub_intervalIntegral_right ht₀ ht pq.1 s hs
    have heq2 : x s pq.2 = x t₁ pq.2 - ∫ r in s..t₁, rhs pq.2 r :=
      hsol.eq_sub_intervalIntegral_right ht₀ ht pq.2 s hs
    have hi1 : IntervalIntegrable (rhs pq.1) volume s t₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr
        ((hsol.integrableOn_rhs ht₀ ht pq.1).mono_set (Icc_subset_Icc_left hs.1))
    have hi2 : IntervalIntegrable (rhs pq.2) volume s t₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr
        ((hsol.integrableOn_rhs ht₀ ht pq.2).mono_set (Icc_subset_Icc_left hs.1))
    have hcD_si : IntervalIntegrable (fun r ↦ c * D r) volume s t₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr
        (hcD_int.mono_set (Icc_subset_Icc_left hs.1))
    have hdiff : x s pq.1 - x s pq.2 =
        (x t₁ pq.1 - x t₁ pq.2) - ∫ r in s..t₁, (rhs pq.1 r - rhs pq.2 r) := by
      rw [heq1, heq2, intervalIntegral.integral_sub hi1 hi2]; ring
    have hpt : ∀ᵐ r, r ∈ Ioc s t₁ → ‖rhs pq.1 r - rhs pq.2 r‖ ≤ c * D r := by
      refine Eventually.of_forall fun r hr ↦ ?_
      have hr0 : 0 ≤ r := ht₀.trans (hs.1.trans hr.1.le)
      rw [Real.norm_eq_abs]
      calc |rhs pq.1 r - rhs pq.2 r|
        _ ≤ |rhs pq.1 r| + |rhs pq.2 r| := abs_sub _ _
        _ ≤ (((N : ℝ) - 1) / (N : ℝ)) * D r + (((N : ℝ) - 1) / (N : ℝ)) * D r :=
            add_le_add (hrhs_bound pq.1 r hr0) (hrhs_bound pq.2 r hr0)
        _ = c * D r := by dsimp only [c]; ring
    have hint_norm : ‖∫ r in s..t₁, (rhs pq.1 r - rhs pq.2 r)‖ ≤ ∫ r in s..t₁, c * D r :=
      intervalIntegral.norm_integral_le_of_norm_le hs.2 hpt hcD_si
    rw [Real.norm_eq_abs] at hint_norm
    have hdt1 : |x t₁ pq.1 - x t₁ pq.2| ≤ D t₁ :=
      Finset.le_sup' (f := fun uv : Fin N × Fin N ↦ |x t₁ uv.1 - x t₁ uv.2|)
        (Finset.mem_univ pq)
    rw [hdiff]
    exact (abs_sub _ _).trans (add_le_add hdt1 hint_norm)
  have hgronwall := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right hD_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ hc_nonneg) hD_ineq t₀ ⟨le_rfl, ht⟩
  have hint_c : (∫ _r in t₀..t₁, c) = c * (t₁ - t₀) := by
    simp [intervalIntegral.integral_const, mul_comm]
  rw [hint_c] at hgronwall
  have hDt1_le : D t₁ ≤ B := Finset.sup'_le hne _ fun pq _ ↦ hB pq.1 pq.2
  have hij_le : |x t₀ i - x t₀ j| ≤ D t₀ :=
    Finset.le_sup' (f := fun pq : Fin N × Fin N ↦ |x t₀ pq.1 - x t₀ pq.2|)
      (Finset.mem_univ (i, j))
  calc |x t₀ i - x t₀ j|
    _ ≤ D t₁ * Real.exp (c * (t₁ - t₀)) := hij_le.trans hgronwall
    _ ≤ B * Real.exp (c * (t₁ - t₀)) :=
        mul_le_mul_of_nonneg_right hDt1_le (Real.exp_nonneg _)
    _ = Real.exp (c * (t₁ - t₀)) * B := mul_comm _ _

end SupportTrapping

/-! ### Left exponential barrier function and persistence -/

section LeftBarrier

/-- Left exponential barrier function
`leftBarrier N xBar α t = α + Real.exp (-(((N : ℝ) - 1) / (N : ℝ)) * t) * (xBar - α)`. -/
noncomputable def leftBarrier (N : ℕ) (xBar α t : ℝ) : ℝ :=
  α + Real.exp (-(((N : ℝ) - 1) / (N : ℝ)) * t) * (xBar - α)

/-- Definitional unfolding of `leftBarrier`. -/
theorem leftBarrier_def (N : ℕ) (xBar α t : ℝ) :
    leftBarrier N xBar α t =
      α + Real.exp (-(((N : ℝ) - 1) / (N : ℝ)) * t) * (xBar - α) := rfl

@[simp, grind =]
theorem leftBarrier_zero (N : ℕ) (xBar α : ℝ) :
    leftBarrier N xBar α 0 = xBar := by simp [leftBarrier]

@[simp, grind =]
theorem leftBarrier_self (N : ℕ) (α t : ℝ) :
    leftBarrier N α α t = α := by simp [leftBarrier]

/-- Excess of `leftBarrier` above the floor `α`. -/
theorem leftBarrier_sub_alpha (N : ℕ) (xBar α t : ℝ) :
    leftBarrier N xBar α t - α =
      Real.exp (-(((N : ℝ) - 1) / (N : ℝ)) * t) * (xBar - α) := by simp [leftBarrier]

/-- Semigroup composition identity for `leftBarrier` across time `s + t`. -/
theorem leftBarrier_add_time (N : ℕ) (xBar α s t : ℝ) :
    leftBarrier N (leftBarrier N xBar α s) α t = leftBarrier N xBar α (s + t) := by
  simp only [leftBarrier, add_sub_cancel_left, ← mul_assoc, ← Real.exp_add]
  have hexp : -(((N : ℝ) - 1) / (N : ℝ)) * t + -(((N : ℝ) - 1) / (N : ℝ)) * s =
      -(((N : ℝ) - 1) / (N : ℝ)) * (s + t) := by ring
  rw [hexp]

/-- Whenever `α ≤ xBar`, `leftBarrier N xBar α t` remains bounded below by `α` for all `t`. -/
theorem alpha_le_leftBarrier {N : ℕ} {xBar α : ℝ} (hα : α ≤ xBar) (t : ℝ) :
    α ≤ leftBarrier N xBar α t := by
  rw [leftBarrier]
  linarith [mul_nonneg (Real.exp_nonneg (-(((N : ℝ) - 1) / (N : ℝ)) * t)) (sub_nonneg.mpr hα)]

/-- For `1 ≤ N` and `α ≤ xBar`, `leftBarrier N xBar α` is antitone on `ℝ`. -/
theorem antitone_leftBarrier {N : ℕ} (hN : 1 ≤ N) {xBar α : ℝ} (hα : α ≤ xBar) :
    Antitone (leftBarrier N xBar α) := by
  intro t₁ t₂ ht
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hc : 0 ≤ ((N : ℝ) - 1) / (N : ℝ) :=
    div_nonneg (sub_nonneg.mpr hN1) (zero_le_one.trans hN1)
  have hexp : Real.exp (-(((N : ℝ) - 1) / (N : ℝ)) * t₂) ≤
      Real.exp (-(((N : ℝ) - 1) / (N : ℝ)) * t₁) :=
    Real.exp_le_exp.mpr (by nlinarith)
  dsimp only [leftBarrier]
  linarith [mul_le_mul_of_nonneg_right hexp (sub_nonneg.mpr hα)]

/-- For `1 ≤ N` and `α ≤ xBar`, `leftBarrier N xBar α` is antitone on `Set.univ`. -/
theorem antitoneOn_leftBarrier {N : ℕ} (hN : 1 ≤ N) {xBar α : ℝ} (hα : α ≤ xBar) :
    AntitoneOn (leftBarrier N xBar α) Set.univ :=
  (antitone_leftBarrier hN hα).antitoneOn Set.univ

/-- Time derivative of `leftBarrier N xBar α` at `t`. -/
theorem hasDerivAt_leftBarrier (N : ℕ) (xBar α t : ℝ) :
    HasDerivAt (leftBarrier N xBar α)
      (-(((N : ℝ) - 1) / (N : ℝ)) *
        Real.exp (-(((N : ℝ) - 1) / (N : ℝ)) * t) * (xBar - α)) t := by
  have hd := (((hasDerivAt_id t).const_mul
    (-(((N : ℝ) - 1) / (N : ℝ)))).exp.mul_const (xBar - α)).const_add α
  exact hd.congr_deriv (by dsimp only [id]; ring)

/-- Continuous differentiability of `leftBarrier N xBar α`. -/
theorem contDiff_leftBarrier (N : ℕ) (xBar α : ℝ) :
    ContDiff ℝ 1 (leftBarrier N xBar α) := by
  unfold leftBarrier
  exact contDiff_const.add
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)

/-- Absolute continuity of `leftBarrier N xBar α` on any interval `[a, b]`. -/
theorem absolutelyContinuousOnInterval_leftBarrier (N : ℕ) (xBar α a b : ℝ) :
    AbsolutelyContinuousOnInterval (leftBarrier N xBar α) a b :=
  ((LipschitzWith.id).lipschitzOnWith.absolutelyContinuousOnInterval).comp_of_contDiffAt
    fun _ _ ↦ (contDiff_leftBarrier N xBar α).contDiffAt

/-- Persistence of the left exponential barrier: if `1 ≤ N`, `x` solves the 1D unit-bounded linear
system with `α ≤ x 0 i` for all `i`, `α ≤ xBar`, `0 ≤ τ`, and `leftBarrier N xBar α τ ≤ x τ I`,
then `leftBarrier N xBar α t ≤ x t I` for all `t ≥ τ`. -/
theorem leftBarrier_le_of_le {N : ℕ} (hN : 1 ≤ N)
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → ℝ} {xBar α τ t : ℝ} {I : Fin N}
    (hsol : IsScalarUnitLinearSol M x) (h0 : ∀ i : Fin N, α ≤ x 0 i)
    (hα : α ≤ xBar) (hτ : 0 ≤ τ) (hI : leftBarrier N xBar α τ ≤ x τ I) (ht : τ ≤ t) :
    leftBarrier N xBar α t ≤ x t I := by
  let ψ : ℝ → ℝ := leftBarrier N xBar α
  let f : ℝ → ℝ := fun s ↦ x s I - ψ s
  let r : ℝ → ℝ := fun s ↦ (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase I, M I j s
  have hr_int : IntegrableOn r (Icc τ t) :=
    (integrableOn_sum _ fun j _ ↦ hsol.integrableOn_weight I j hτ).const_mul _
  have hr_i : IntervalIntegrable r volume τ t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hr_int
  let R : ℝ → ℝ := fun s ↦ ∫ u in τ..s, r u
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (R s) * f s
  have hexpR_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (R s)) τ t :=
    (hr_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).comp_of_contDiffAt
      fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hf_ac : AbsolutelyContinuousOnInterval f τ t :=
    (hsol.absolutelyContinuousOnInterval hτ ht I).sub
      (absolutelyContinuousOnInterval_leftBarrier N xBar α τ t)
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ τ t := hexpR_ac.mul hf_ac
  have hcard : ((Finset.univ.erase I).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ I), Finset.card_fin, Nat.cast_sub hN,
      Nat.cast_one]
  have hd_nonneg : ∀ᵐ s ∂volume.restrict (Icc τ t), 0 ≤ deriv Φ s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hr_i.ae_hasDerivAt_integral,
      (ae_restrict_iff' measurableSet_Icc).mp (hsol.ae_hasDerivAt_Icc hτ)] with s hsR hsx hst
    have hs0 : 0 ≤ s := hτ.trans hst.1
    have hdexp : HasDerivAt (fun u ↦ Real.exp (R u)) (Real.exp (R s) * r s) s :=
      (hsR (uIcc_of_le ht ▸ hst) τ left_mem_uIcc).exp
    let ψ' : ℝ :=
      -(((N : ℝ) - 1) / (N : ℝ)) * Real.exp (-(((N : ℝ) - 1) / (N : ℝ)) * s) * (xBar - α)
    have hdf : HasDerivAt f
        ((1 / (N : ℝ)) * (∑ j : Fin N, M I j s * (x s j - x s I)) - ψ') s :=
      (hsx hst I).sub (hasDerivAt_leftBarrier N xBar α s)
    have hdΦ : HasDerivAt Φ
        (Real.exp (R s) *
          (((1 / (N : ℝ)) * (∑ j : Fin N, M I j s * (x s j - x s I)) - ψ') + r s * f s)) s :=
      (hdexp.mul hdf).congr_deriv (by ring)
    rw [hdΦ.deriv]
    refine mul_nonneg (Real.exp_nonneg _) ?_
    have hsum_er :
        (∑ j : Fin N, M I j s * (x s j - x s I)) =
          ∑ j ∈ Finset.univ.erase I, M I j s * (x s j - x s I) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I)]; simp
    have hcomb :
        (1 / (N : ℝ)) * (∑ j : Fin N, M I j s * (x s j - x s I)) + r s * f s =
          (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase I, M I j s * (x s j - ψ s) := by
      rw [hsum_er]
      dsimp only [r, f]
      rw [mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
    set E : ℝ := Real.exp (-(((N : ℝ) - 1) / (N : ℝ)) * s) * (xBar - α)
    have hE_nonneg : 0 ≤ E := mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr hα)
    have hψ_eq : α - ψ s = -E := by dsimp only [ψ, E]; rw [leftBarrier]; ring
    have hsum_ge :
        (∑ j ∈ Finset.univ.erase I, -M I j s * E) ≤
          ∑ j ∈ Finset.univ.erase I, M I j s * (x s j - ψ s) :=
      Finset.sum_le_sum fun j _ ↦ by
        have hxj : α ≤ x s j := scalar_lower_bound_preserved hN hsol h0 hs0 j
        have hM0 : 0 ≤ M I j s := hsol.weight_nonneg I j hs0
        nlinarith [hψ_eq]
    have h1_sum : (∑ _j ∈ Finset.univ.erase I, E) = ((N : ℝ) - 1) * E := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have hψ'_eq : -ψ' = (1 / (N : ℝ)) * (((N : ℝ) - 1) * E) := by dsimp only [ψ', E]; ring
    have htot_eq :
        (1 / (N : ℝ)) * (∑ j ∈ Finset.univ.erase I, -M I j s * E) + (-ψ') =
          (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase I, (1 - M I j s) * E := by
      rw [hψ'_eq, ← h1_sum, ← mul_add, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hrem_nonneg :
        0 ≤ (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase I, (1 - M I j s) * E :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (sub_nonneg.mpr (hsol.weight_le_one I j hs0)) hE_nonneg)
    have h1 : (1 / (N : ℝ)) * (∑ j ∈ Finset.univ.erase I, -M I j s * E) ≤
        (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase I, M I j s * (x s j - ψ s) :=
      mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    linarith [hcomb, htot_eq, hrem_nonneg]
  have hint_nonneg : 0 ≤ Φ t - Φ τ := by
    rw [← hΦ_ac.integral_deriv_eq_sub, ← intervalIntegral.integral_zero (a := τ) (b := t)]
    exact intervalIntegral.integral_mono_ae_restrict ht intervalIntegrable_const
      hΦ_ac.intervalIntegrable_deriv hd_nonneg
  have hΦτ : Φ τ = x τ I - leftBarrier N xBar α τ := by simp [Φ, R, f, ψ]
  have hΦt_nonneg : 0 ≤ Real.exp (R t) * (x t I - leftBarrier N xBar α t) := by
    change 0 ≤ Φ t; linarith [sub_nonneg.mpr hI]
  linarith [nonneg_of_mul_nonneg_right hΦt_nonneg (Real.exp_pos (R t))]

/-- Corollary of `leftBarrier_le_of_le` for a crossing time `τ ∈ [0, T]`. -/
theorem leftBarrier_le_of_mem_Icc {N : ℕ} (hN : 1 ≤ N)
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → ℝ} {xBar α τ T t : ℝ} {I : Fin N}
    (hsol : IsScalarUnitLinearSol M x) (h0 : ∀ i : Fin N, α ≤ x 0 i)
    (hα : α ≤ xBar) (hτ : τ ∈ Icc 0 T)
    (hI : leftBarrier N xBar α τ ≤ x τ I) (ht : τ ≤ t) :
    leftBarrier N xBar α t ≤ x t I :=
  leftBarrier_le_of_le hN hsol h0 hα hτ.1 hI ht

/-- Time-shifted left barrier persistence starting from `t₀ ≥ 0`: if `α ≤ x t₀ i` for all `i`,
`α ≤ xBar`, and `xBar ≤ x t₀ I`, then `leftBarrier N xBar α (t - t₀) ≤ x t I` for all `t ≥ t₀`. -/
theorem leftBarrier_shift_le_of_le {N : ℕ} (hN : 1 ≤ N)
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → ℝ} {xBar α t₀ t : ℝ} {I : Fin N}
    (hsol : IsScalarUnitLinearSol M x) (ht₀ : 0 ≤ t₀)
    (h0 : ∀ i : Fin N, α ≤ x t₀ i) (hα : α ≤ xBar)
    (hI : xBar ≤ x t₀ I) (ht : t₀ ≤ t) :
    leftBarrier N xBar α (t - t₀) ≤ x t I := by
  have hshift := leftBarrier_le_of_le (I := I) hN (hsol.timeShift ht₀)
    (fun k ↦ by simpa only [add_zero] using h0 k) hα le_rfl
    (by simpa only [leftBarrier_zero, add_zero] using hI) (sub_nonneg.mpr ht)
  simpa only [add_sub_cancel] using hshift

end LeftBarrier

/-! ### One-step connectivity gain and edge propagation estimate -/

section OneStep

/-- One-step connectivity gain `stepEta N T μ = (μ * T) / ((N : ℝ) + μ * T)`. -/
noncomputable def stepEta (N : ℕ) (T μ : ℝ) : ℝ :=
  (μ * T) / ((N : ℝ) + μ * T)

/-- Definitional unfolding of `stepEta`. -/
theorem stepEta_def (N : ℕ) (T μ : ℝ) :
    stepEta N T μ = (μ * T) / ((N : ℝ) + μ * T) := rfl

/-- Strict positivity of `stepEta N T μ` for `0 < T` and `0 < μ`. -/
theorem stepEta_pos {N : ℕ} {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) :
    0 < stepEta N T μ := by unfold stepEta; positivity

/-- Nonnegativity of `stepEta N T μ` for `0 ≤ T` and `0 ≤ μ`. -/
theorem stepEta_nonneg {N : ℕ} {T μ : ℝ} (hT : 0 ≤ T) (hμ : 0 ≤ μ) :
    0 ≤ stepEta N T μ := by unfold stepEta; positivity

/-- Upper bound `stepEta N T μ < 1` for `1 ≤ N`, `0 < T`, and `0 < μ`. -/
theorem stepEta_lt_one {N : ℕ} (hN : 1 ≤ N) {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) :
    stepEta N T μ < 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold stepEta
  rw [div_lt_one (by positivity)]
  linarith

/-- Algebraic identity `1 - (1 + μ * T / N)⁻¹ = stepEta N T μ` for `1 ≤ N`, `0 < T`, `0 < μ`. -/
theorem one_sub_inv_one_add_eq_stepEta {N : ℕ} (hN : 1 ≤ N) {T μ : ℝ}
    (hT : 0 < T) (hμ : 0 < μ) :
    1 - (1 + μ * T / (N : ℝ))⁻¹ = stepEta N T μ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden1 : (N : ℝ) + μ * T ≠ 0 := by positivity
  have hden2 : 1 + μ * T / (N : ℝ) ≠ 0 := by positivity
  unfold stepEta
  field_simp [hN_pos.ne', hden1, hden2]
  ring

private lemma one_step_barrier_strict_lt_absurd {N : ℕ} (hN : 1 ≤ N) {T μ : ℝ}
    (hT : 0 < T) (hμ : 0 < μ) {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → ℝ} {α : ℝ}
    (hsol : IsScalarUnitLinearSol M x) (h0 : ∀ k : Fin N, α ≤ x 0 k)
    {i j : Fin N} (hij : i ≠ j) (hedge : μ ≤ (1 / T) * ∫ s in (0 : ℝ)..T, M i j s)
    {γj : ℝ → ℝ} (hγj_le_xj : ∀ s ∈ Icc 0 T, γj T ≤ x s j)
    {q l : ℝ} (hq_eq : q = (1 + μ * T / (N : ℝ))⁻¹) (hl_eq : l = q * (γj T - x 0 i))
    (hl_nn : 0 ≤ l) (hα_base : α ≤ γj T - l)
    (hcross : ∀ τ ∈ Icc 0 T, x τ i < leftBarrier N (γj T - l) α τ) : False := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let c : ℝ := ((N : ℝ) - 1) / (N : ℝ)
  let γi : ℝ → ℝ := leftBarrier N (γj T - l) α
  let f : ℝ → ℝ := fun s ↦ x s i - γi s
  have hf_ac : AbsolutelyContinuousOnInterval f 0 T :=
    (hsol.absolutelyContinuousOnInterval le_rfl hT.le i).sub
      (absolutelyContinuousOnInterval_leftBarrier N (γj T - l) α 0 T)
  let S : Finset (Fin N) := (Finset.univ.erase i).erase j
  have hj_mem_er : j ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  have hcard_er : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.cast_sub hN,
      Nat.cast_one]
  have hcard_S : (S.card : ℝ) ≤ (N : ℝ) - 1 := by
    rw [← hcard_er]
    exact Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset j _))
  have hdf_ge : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      (l / (N : ℝ)) * M i j s ≤ deriv f s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hsol.ae_hasDerivAt_Icc le_rfl)]
      with s hsx hs_mem
    have hdf : HasDerivAt f
        ((1 / (N : ℝ)) * (∑ k : Fin N, M i k s * (x s k - x s i)) -
          (-c * Real.exp (-c * s) * (γj T - l - α))) s :=
      (hsx hs_mem i).sub (hasDerivAt_leftBarrier N (γj T - l) α s)
    rw [hdf.deriv]
    have hsplit :
        (∑ k : Fin N, M i k s * (x s k - x s i)) =
          M i j s * (x s j - x s i) + ∑ k ∈ S, M i k s * (x s k - x s i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [sub_self, mul_zero, zero_add]
      rw [← Finset.add_sum_erase _ _ hj_mem_er]
    have hγi_le0 : γi s ≤ γj T - l := by
      simpa only [γi, leftBarrier_zero] using antitone_leftBarrier hN hα_base hs_mem.1
    have hj_diff : l ≤ x s j - x s i := by
      linarith [hcross s hs_mem, hγj_le_xj s hs_mem]
    have hj_term : M i j s * l ≤ M i j s * (x s j - x s i) :=
      mul_le_mul_of_nonneg_left hj_diff (hsol.weight_nonneg i j hs_mem.1)
    set E : ℝ := Real.exp (-c * s) * (γj T - l - α)
    have hE_nn : 0 ≤ E := mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr hα_base)
    have hk_term : ∀ k ∈ S, -E ≤ M i k s * (x s k - x s i) := fun k _ ↦ by
      have hxk : α ≤ x s k := scalar_lower_bound_preserved hN hsol h0 hs_mem.1 k
      have hdiff_k : -E ≤ x s k - x s i := by
        have hγis_eq : γi s = α + E := rfl
        linarith [hcross s hs_mem]
      have hM0 : 0 ≤ M i k s := hsol.weight_nonneg i k hs_mem.1
      have hM1 : M i k s ≤ 1 := hsol.weight_le_one i k hs_mem.1
      calc -E ≤ M i k s * (-E) := by nlinarith
        _ ≤ M i k s * (x s k - x s i) := mul_le_mul_of_nonneg_left hdiff_k hM0
    have hS_sum : -((N : ℝ) - 1) * E ≤ ∑ k ∈ S, M i k s * (x s k - x s i) := by
      calc -((N : ℝ) - 1) * E
        _ ≤ -(S.card : ℝ) * E := by nlinarith
        _ = ∑ _k ∈ S, (-E) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ k ∈ S, M i k s * (x s k - x s i) := Finset.sum_le_sum hk_term
    have htot_sum : M i j s * l - ((N : ℝ) - 1) * E ≤
        ∑ k : Fin N, M i k s * (x s k - x s i) := by rw [hsplit]; linarith
    have hmul_div : (1 / (N : ℝ)) * (M i j s * l - ((N : ℝ) - 1) * E) ≤
        (1 / (N : ℝ)) * ∑ k : Fin N, M i k s * (x s k - x s i) :=
      mul_le_mul_of_nonneg_left htot_sum (by positivity)
    have hcancel : (1 / (N : ℝ)) * (M i j s * l - ((N : ℝ) - 1) * E) - (-c * E) =
        (l / (N : ℝ)) * M i j s := by dsimp only [c]; ring
    linarith
  have hlM_i : IntervalIntegrable (fun s ↦ (l / (N : ℝ)) * M i j s) volume 0 T :=
    (hsol.intervalIntegrable_weight i j le_rfl hT.le).const_mul (l / (N : ℝ))
  have hint_ge : (∫ s in (0 : ℝ)..T, (l / (N : ℝ)) * M i j s) ≤ f T - f 0 := by
    rw [← hf_ac.integral_deriv_eq_sub]
    exact intervalIntegral.integral_mono_ae_restrict hT.le hlM_i
      hf_ac.intervalIntegrable_deriv hdf_ge
  rw [intervalIntegral.integral_const_mul] at hint_ge
  have hint_M : μ * T ≤ ∫ s in (0 : ℝ)..T, M i j s := by
    have h1 := mul_le_mul_of_nonneg_left hedge hT.le
    have h2 : T * ((1 / T) * ∫ s in (0 : ℝ)..T, M i j s) =
        ∫ s in (0 : ℝ)..T, M i j s := by field_simp [hT.ne']
    linarith
  have hmul_M : (l / (N : ℝ)) * (μ * T) ≤ (l / (N : ℝ)) * ∫ s in (0 : ℝ)..T, M i j s :=
    mul_le_mul_of_nonneg_left hint_M (by positivity)
  have hf0 : f 0 = x 0 i - (γj T - l) := by simp [f, γi]
  have halg : x 0 i - (γj T - l) + (l / (N : ℝ)) * (μ * T) = 0 := by
    rw [hl_eq, hq_eq]
    have hden : 1 + μ * T / (N : ℝ) ≠ 0 := by positivity
    field_simp [hN_pos.ne', hden]; ring
  linarith [sub_neg.mpr (hcross T ⟨hT.le, le_rfl⟩)]

/-- One-step connectivity barrier estimate: if `1 ≤ N`, `0 < T`, `0 < μ`, `x` solves the 1D
unit-bounded linear system with `α ≤ x 0 k` for all `k`, and the directed interaction weight from
`j` to `i` satisfies `μ ≤ (1 / T) * ∫ s in 0..T, M i j s`, then
`α + stepEta N T μ * Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * T) * (x 0 j - α) ≤ x T i`. -/
theorem one_step_barrier_bound {N : ℕ} (hN : 1 ≤ N) {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ)
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → ℝ} {α : ℝ}
    (hsol : IsScalarUnitLinearSol M x) (h0 : ∀ k : Fin N, α ≤ x 0 k)
    {i j : Fin N} (hedge : μ ≤ (1 / T) * ∫ s in (0 : ℝ)..T, M i j s) :
    α + stepEta N T μ * Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * T) * (x 0 j - α) ≤
      x T i := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let c : ℝ := ((N : ℝ) - 1) / (N : ℝ)
  have hc_nonneg : 0 ≤ c := div_nonneg (sub_nonneg.mpr hN1) hN_pos.le
  have hη_pos : 0 < stepEta N T μ := stepEta_pos hT hμ
  have hη_le_one : stepEta N T μ ≤ 1 := (stepEta_lt_one hN hT hμ).le
  have hxj0 : 0 ≤ x 0 j - α := sub_nonneg.mpr (h0 j)
  have hxi0 : 0 ≤ x 0 i - α := sub_nonneg.mpr (h0 i)
  by_cases hij : i = j
  · subst hij
    have hbar := leftBarrier_le_of_le (I := i) hN hsol h0 (h0 i) le_rfl (by simp) hT.le
    have hexp_le : Real.exp (-2 * c * T) ≤ Real.exp (-c * T) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hprod_le :
        stepEta N T μ * Real.exp (-2 * c * T) * (x 0 i - α) ≤
          Real.exp (-c * T) * (x 0 i - α) :=
      mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hη_le_one (Real.exp_nonneg _)).trans
          (by simpa only [one_mul] using hexp_le)) hxi0
    dsimp only [leftBarrier] at hbar
    change α + stepEta N T μ * Real.exp (-2 * c * T) * (x 0 i - α) ≤ x T i
    linarith
  · let γj : ℝ → ℝ := leftBarrier N (x 0 j) α
    have hγj_le_xj : ∀ s ∈ Icc 0 T, γj T ≤ x s j := fun s hs ↦
      (antitone_leftBarrier hN (h0 j) hs.2).trans
        (leftBarrier_le_of_le (I := j) hN hsol h0 (h0 j) le_rfl (by simp) hs.1)
    have hα_γjT : α ≤ γj T := alpha_le_leftBarrier (h0 j) T
    by_cases hcase1 : γj T ≤ x 0 i
    · have hbar := leftBarrier_le_of_le (I := i) hN hsol h0 hα_γjT le_rfl
        (by simpa only [leftBarrier_zero] using hcase1) hT.le
      rw [leftBarrier_add_time] at hbar
      have hexpTT : -(((N : ℝ) - 1) / (N : ℝ)) * (T + T) = -2 * c * T := by dsimp only [c]; ring
      simp only [leftBarrier, hexpTT] at hbar
      have hprod_le :
          stepEta N T μ * Real.exp (-2 * c * T) * (x 0 j - α) ≤
            Real.exp (-2 * c * T) * (x 0 j - α) :=
        mul_le_mul_of_nonneg_right
          (by simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hη_le_one (Real.exp_nonneg (-2 * c * T))) hxj0
      change α + stepEta N T μ * Real.exp (-2 * c * T) * (x 0 j - α) ≤ x T i
      linarith
    · push Not at hcase1
      let q : ℝ := (1 + μ * T / (N : ℝ))⁻¹
      let l : ℝ := q * (γj T - x 0 i)
      have hq_pos : 0 < q := by dsimp only [q]; positivity
      have hq_lt_one : q < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [div_pos (mul_pos hμ hT) hN_pos])
      have hl_pos : 0 < l := mul_pos hq_pos (sub_pos.mpr hcase1)
      have hα_base : α ≤ γj T - l := by
        have h1 : l ≤ q * (γj T - α) :=
          mul_le_mul_of_nonneg_left (by linarith [h0 i]) hq_pos.le
        have h2 : q * (γj T - α) ≤ 1 * (γj T - α) :=
          mul_le_mul_of_nonneg_right hq_lt_one.le (sub_nonneg.mpr hα_γjT)
        linarith
      let γi : ℝ → ℝ := leftBarrier N (γj T - l) α
      have hγiT_ge :
          α + stepEta N T μ * Real.exp (-2 * c * T) * (x 0 j - α) ≤ γi T := by
        have h1mq : 1 - q = stepEta N T μ := one_sub_inv_one_add_eq_stepEta hN hT hμ
        have hexp2 : Real.exp (-c * T) * Real.exp (-c * T) = Real.exp (-2 * c * T) := by
          rw [← Real.exp_add]; congr 1; ring
        have hγiT_eq :
            γi T = α + stepEta N T μ * Real.exp (-2 * c * T) * (x 0 j - α) +
              Real.exp (-c * T) * q * (x 0 i - α) := by
          dsimp only [γi, γj, l]
          simp only [leftBarrier]
          change α + Real.exp (-c * T) *
              (α + Real.exp (-c * T) * (x 0 j - α) -
                q * (α + Real.exp (-c * T) * (x 0 j - α) - x 0 i) - α) = _
          rw [← h1mq]
          calc α + Real.exp (-c * T) *
                (α + Real.exp (-c * T) * (x 0 j - α) -
                  q * (α + Real.exp (-c * T) * (x 0 j - α) - x 0 i) - α)
            _ = α + (1 - q) * (Real.exp (-c * T) * Real.exp (-c * T)) * (x 0 j - α) +
                  Real.exp (-c * T) * q * (x 0 i - α) := by ring
            _ = α + (1 - q) * Real.exp (-2 * c * T) * (x 0 j - α) +
                  Real.exp (-c * T) * q * (x 0 i - α) := by rw [hexp2]
        have hrem_nn : 0 ≤ Real.exp (-c * T) * q * (x 0 i - α) :=
          mul_nonneg (mul_nonneg (Real.exp_nonneg _) hq_pos.le) hxi0
        linarith
      by_cases hcross : ∃ τ ∈ Icc 0 T, γi τ ≤ x τ i
      · obtain ⟨τ, hτ_mem, hτ_le⟩ := hcross
        exact hγiT_ge.trans
          (leftBarrier_le_of_mem_Icc (I := i) hN hsol h0 hα_base hτ_mem hτ_le hτ_mem.2)
      · push Not at hcross
        exact (one_step_barrier_strict_lt_absurd hN hT hμ hsol h0 hij hedge
          (γj := γj) hγj_le_xj (q := q) (l := l) rfl rfl hl_pos.le hα_base hcross).elim

/-- Time-shifted one-step connectivity barrier estimate on `[t₀, t₀ + T]` for `0 ≤ t₀`. -/
theorem one_step_barrier_bound_shift {N : ℕ} (hN : 1 ≤ N) {T μ t₀ : ℝ}
    (hT : 0 < T) (hμ : 0 < μ) (ht₀ : 0 ≤ t₀)
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → ℝ} {α : ℝ}
    (hsol : IsScalarUnitLinearSol M x) (h0 : ∀ k : Fin N, α ≤ x t₀ k)
    {i j : Fin N} (hedge : μ ≤ (1 / T) * ∫ s in t₀..(t₀ + T), M i j s) :
    α + stepEta N T μ * Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * T) * (x t₀ j - α) ≤
      x (t₀ + T) i := by
  have hedge' : μ ≤ (1 / T) * ∫ s in (0 : ℝ)..T, M i j (t₀ + s) := by
    have hcomp : (∫ s in (0 : ℝ)..T, M i j (t₀ + s)) = ∫ u in t₀..(t₀ + T), M i j u := by
      simpa only [add_zero] using intervalIntegral.integral_comp_add_left (M i j) t₀
        (a := 0) (b := T)
    rwa [hcomp]
  have hres := one_step_barrier_bound (i := i) (j := j) hN hT hμ (hsol.timeShift ht₀)
    (fun k ↦ by simpa only [add_zero] using h0 k) hedge'
  simpa only [add_zero] using hres

end OneStep

/-! ### Multi-step path sequence propagation estimates -/

section PathSequence

/-- Multi-step path barrier bound under a single active edge per step: if at each step `m < k`
the directed edge `seq (k - 1 - m) → seq (k - m)` has average weight at least `μ` on
`[m * T, m * T + T]`, then for all `t ≥ k * T` and all `l : Fin (k + 1)`, the state `x t (seq l)`
is bounded below by `α + (stepEta N T μ) ^ k * exp(-2 * ((N - 1) / N) * t) * (x 0 (seq k) - α)`. -/
theorem path_sequence_barrier_bound_step {N : ℕ} (hN : 1 ≤ N) {T μ : ℝ}
    (hT : 0 < T) (hμ : 0 < μ)
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → ℝ} {α : ℝ}
    (hsol : IsScalarUnitLinearSol M x) (h0 : ∀ i : Fin N, α ≤ x 0 i)
    {k : ℕ} (seq : Fin (k + 1) → Fin N)
    (hstep : ∀ (m : ℕ) (hm : m < k),
      μ ≤ (1 / T) * ∫ s in ((m : ℝ) * T)..((m : ℝ) * T + T),
        M (seq ⟨k - 1 - m, by omega⟩) (seq ⟨k - m, by omega⟩) s)
    {t : ℝ} (ht : (k : ℝ) * T ≤ t) (l : Fin (k + 1)) :
    α + (stepEta N T μ) ^ k * Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * t) *
      (x 0 (seq (Fin.last k)) - α) ≤ x t (seq l) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  let c : ℝ := ((N : ℝ) - 1) / (N : ℝ)
  have hc_nn : 0 ≤ c := div_nonneg (sub_nonneg.mpr hN1) (zero_le_one.trans hN1)
  let η : ℝ := stepEta N T μ
  have hη_pos : 0 < η := stepEta_pos hT hμ
  have hη_le_one : η ≤ 1 := (stepEta_lt_one hN hT hμ).le
  have hxk0_nn : 0 ≤ x 0 (seq (Fin.last k)) - α := sub_nonneg.mpr (h0 _)
  have hind : ∀ (m : ℕ) (hm : m ≤ k),
      α + η ^ m * Real.exp (-2 * c * ((m : ℝ) * T)) * (x 0 (seq (Fin.last k)) - α) ≤
        x ((m : ℝ) * T) (seq ⟨k - m, by omega⟩) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hidx : (⟨k - 0, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (Nat.sub_zero k)
      rw [hidx]; simp
    | succ m ih =>
      intro hm1
      have hm : m < k := Nat.lt_of_succ_le hm1
      have hm_nn : 0 ≤ (m : ℝ) * T := by positivity
      have hlow_m : ∀ p : Fin N, α ≤ x ((m : ℝ) * T) p :=
        fun p ↦ scalar_lower_bound_preserved hN hsol h0 hm_nn p
      have h1step := one_step_barrier_bound_shift hN hT hμ hm_nn hsol hlow_m (hstep m hm)
      have hidx1 : (⟨k - 1 - m, by omega⟩ : Fin (k + 1)) = ⟨k - (m + 1), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have htime : (m : ℝ) * T + T = ((m + 1 : ℕ) : ℝ) * T := by push_cast; ring
      rw [hidx1, htime] at h1step
      have hih_sub :
          η ^ m * Real.exp (-2 * c * ((m : ℝ) * T)) * (x 0 (seq (Fin.last k)) - α) ≤
            x ((m : ℝ) * T) (seq ⟨k - m, by omega⟩) - α := by linarith [ih hm.le]
      have hmul_ih :
          η * Real.exp (-2 * c * T) *
              (η ^ m * Real.exp (-2 * c * ((m : ℝ) * T)) * (x 0 (seq (Fin.last k)) - α)) ≤
            η * Real.exp (-2 * c * T) * (x ((m : ℝ) * T) (seq ⟨k - m, by omega⟩) - α) :=
        mul_le_mul_of_nonneg_left hih_sub (mul_nonneg hη_pos.le (Real.exp_nonneg _))
      have hexp_eq :
          Real.exp (-2 * c * T) * Real.exp (-2 * c * ((m : ℝ) * T)) =
            Real.exp (-2 * c * (((m + 1 : ℕ) : ℝ) * T)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have hpow_exp :
          η * Real.exp (-2 * c * T) *
              (η ^ m * Real.exp (-2 * c * ((m : ℝ) * T)) * (x 0 (seq (Fin.last k)) - α)) =
            η ^ (m + 1) * Real.exp (-2 * c * (((m + 1 : ℕ) : ℝ) * T)) *
              (x 0 (seq (Fin.last k)) - α) := by
        rw [pow_succ', ← hexp_eq]; ring
      change α + η ^ (m + 1) * Real.exp (-2 * c * (((m + 1 : ℕ) : ℝ) * T)) *
          (x 0 (seq (Fin.last k)) - α) ≤ _
      change α + η * Real.exp (-2 * c * T) *
          (x ((m : ℝ) * T) (seq ⟨k - m, by omega⟩) - α) ≤ _ at h1step
      linarith
  let m : ℕ := k - l.val
  have hm_le : m ≤ k := Nat.sub_le k l.val
  have hl_lt : l.val < k + 1 := l.isLt
  have hl_eq : (⟨k - m, by omega⟩ : Fin (k + 1)) = l := Fin.ext (by dsimp only [m]; omega)
  let τ : ℝ := (m : ℝ) * T
  have hτ_nn : 0 ≤ τ := by dsimp only [τ]; positivity
  have hτ_le_t : τ ≤ t :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_le) hT.le).trans ht
  let xBar : ℝ := α + η ^ m * Real.exp (-2 * c * τ) * (x 0 (seq (Fin.last k)) - α)
  have hα_xBar : α ≤ xBar := by
    dsimp only [xBar]
    linarith [mul_nonneg (mul_nonneg (pow_nonneg hη_pos.le m)
      (Real.exp_nonneg (-2 * c * τ))) hxk0_nn]
  have hxBar_le : xBar ≤ x τ (seq l) := hl_eq ▸ hind m hm_le
  have hbar := leftBarrier_shift_le_of_le hN hsol hτ_nn
    (fun p ↦ scalar_lower_bound_preserved hN hsol h0 hτ_nn p) hα_xBar hxBar_le hτ_le_t
  have hexp_eq : Real.exp (-c * (t - τ)) * Real.exp (-2 * c * τ) = Real.exp (-c * (t + τ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hbar_eq :
      leftBarrier N xBar α (t - τ) =
        α + η ^ m * Real.exp (-c * (t + τ)) * (x 0 (seq (Fin.last k)) - α) := by
    dsimp only [xBar, leftBarrier]
    change α + Real.exp (-c * (t - τ)) *
        (α + η ^ m * Real.exp (-2 * c * τ) * (x 0 (seq (Fin.last k)) - α) - α) = _
    rw [← hexp_eq]; ring
  rw [hbar_eq] at hbar
  have hpow_le : η ^ k ≤ η ^ m := pow_le_pow_of_le_one hη_pos.le hη_le_one hm_le
  have hexp_le : Real.exp (-2 * c * t) ≤ Real.exp (-c * (t + τ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hprod_le :
      η ^ k * Real.exp (-2 * c * t) * (x 0 (seq (Fin.last k)) - α) ≤
        η ^ m * Real.exp (-c * (t + τ)) * (x 0 (seq (Fin.last k)) - α) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul hpow_le hexp_le (Real.exp_nonneg _) (pow_nonneg hη_pos.le m)) hxk0_nn
  change α + η ^ k * Real.exp (-2 * c * t) * (x 0 (seq (Fin.last k)) - α) ≤ x t (seq l)
  linarith

/-- Multi-step path sequence barrier estimate: if `1 ≤ N`, `0 < T`, `0 < μ`, `x` solves the 1D
unit-bounded linear system with `α ≤ x 0 i` for all `i`, and the directed sequence
`seq 0 → seq 1 → ⋯ → seq k` belongs to the `(T, μ)`-connectivity graph at times
`0, T, …, (k - 1) * T`, then for all `t ≥ k * T` and all `l : Fin (k + 1)`, the state
`x t (seq l)` satisfies the exponential lower bound with `(stepEta N T μ) ^ k`. -/
theorem path_sequence_barrier_bound {N : ℕ} (hN : 1 ≤ N) {T μ : ℝ}
    (hT : 0 < T) (hμ : 0 < μ)
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → ℝ} {α : ℝ}
    (hsol : IsScalarUnitLinearSol M x) (h0 : ∀ i : Fin N, α ≤ x 0 i)
    {k : ℕ} (seq : Fin (k + 1) → Fin N)
    (hpath : ∀ m : ℕ, m < k → ∀ r : Fin k,
      μ ≤ (1 / T) * ∫ s in ((m : ℝ) * T)..((m : ℝ) * T + T),
        M (seq r.castSucc) (seq r.succ) s)
    {t : ℝ} (ht : (k : ℝ) * T ≤ t) (l : Fin (k + 1)) :
    α + (stepEta N T μ) ^ k * Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * t) *
      (x 0 (seq (Fin.last k)) - α) ≤ x t (seq l) := by
  refine path_sequence_barrier_bound_step hN hT hμ hsol h0 seq (fun m hm ↦ ?_) ht l
  let r : Fin k := ⟨k - 1 - m, by omega⟩
  have hcast : r.castSucc = (⟨k - 1 - m, by omega⟩ : Fin (k + 1)) := Fin.ext rfl
  have hsucc : r.succ = (⟨k - m, by omega⟩ : Fin (k + 1)) :=
    Fin.ext (by dsimp only [r, Fin.val_succ]; omega)
  simpa only [hcast, hsucc] using hpath m hm r

/-- Specialization of `path_sequence_barrier_bound` to the initial minimum
`α = Finset.univ.inf' hne (x 0)`. -/
theorem path_sequence_barrier_bound_inf {N : ℕ} (hN : 1 ≤ N) {T μ : ℝ}
    (hT : 0 < T) (hμ : 0 < μ)
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → ℝ}
    (hsol : IsScalarUnitLinearSol M x)
    (hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩)
    {k : ℕ} (seq : Fin (k + 1) → Fin N)
    (hpath : ∀ m : ℕ, m < k → ∀ r : Fin k,
      μ ≤ (1 / T) * ∫ s in ((m : ℝ) * T)..((m : ℝ) * T + T),
        M (seq r.castSucc) (seq r.succ) s)
    {t : ℝ} (ht : (k : ℝ) * T ≤ t) (l : Fin (k + 1)) :
    let α := Finset.univ.inf' hne (x 0)
    α + (stepEta N T μ) ^ k * Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * t) *
      (x 0 (seq (Fin.last k)) - α) ≤ x t (seq l) :=
  path_sequence_barrier_bound hN hT hμ hsol
    (fun i ↦ Finset.inf'_le (x 0) (Finset.mem_univ i)) seq hpath ht l

/-- Time-shifted multi-step path barrier bound starting at any `t₀ ≥ 0`. -/
theorem path_sequence_barrier_bound_shift {N : ℕ} (hN : 1 ≤ N) {T μ t₀ : ℝ}
    (hT : 0 < T) (hμ : 0 < μ) (ht₀ : 0 ≤ t₀)
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → ℝ} {α : ℝ}
    (hsol : IsScalarUnitLinearSol M x) (h0 : ∀ i : Fin N, α ≤ x t₀ i)
    {k : ℕ} (seq : Fin (k + 1) → Fin N)
    (hpath : ∀ m : ℕ, m < k → ∀ r : Fin k,
      μ ≤ (1 / T) * ∫ s in (t₀ + (m : ℝ) * T)..(t₀ + (m : ℝ) * T + T),
        M (seq r.castSucc) (seq r.succ) s)
    {t : ℝ} (ht : (k : ℝ) * T ≤ t) (l : Fin (k + 1)) :
    α + (stepEta N T μ) ^ k * Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * t) *
      (x t₀ (seq (Fin.last k)) - α) ≤ x (t₀ + t) (seq l) := by
  have hres :
      α + (stepEta N T μ) ^ k * Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * t) *
        (x (t₀ + 0) (seq (Fin.last k)) - α) ≤ x (t₀ + t) (seq l) := by
    refine path_sequence_barrier_bound hN hT hμ (hsol.timeShift ht₀)
      (fun i ↦ by simpa only [add_zero] using h0 i) seq (fun m hm r ↦ ?_) ht l
    have hcomp :
        (∫ s in ((m : ℝ) * T)..((m : ℝ) * T + T),
          M (seq r.castSucc) (seq r.succ) (t₀ + s)) =
        ∫ u in (t₀ + (m : ℝ) * T)..(t₀ + (m : ℝ) * T + T),
          M (seq r.castSucc) (seq r.succ) u := by
      simpa only [add_assoc] using intervalIntegral.integral_comp_add_left
        (M (seq r.castSucc) (seq r.succ)) t₀ (a := (m : ℝ) * T) (b := (m : ℝ) * T + T)
    simpa only [hcomp] using hpath m hm r
  simpa only [add_zero] using hres

/-- Uniform path-length barrier bound: if `k ≤ d` and `(d : ℝ) * T ≤ t`, then the `k`-step path
bound weakens monotonically to exponent `d` on `stepEta N T μ`. -/
theorem path_sequence_barrier_bound_of_le_length {N : ℕ} (hN : 1 ≤ N) {T μ : ℝ}
    (hT : 0 < T) (hμ : 0 < μ)
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → ℝ} {α : ℝ}
    (hsol : IsScalarUnitLinearSol M x) (h0 : ∀ i : Fin N, α ≤ x 0 i)
    {k d : ℕ} (hkd : k ≤ d) (seq : Fin (k + 1) → Fin N)
    (hpath : ∀ m : ℕ, m < k → ∀ r : Fin k,
      μ ≤ (1 / T) * ∫ s in ((m : ℝ) * T)..((m : ℝ) * T + T),
        M (seq r.castSucc) (seq r.succ) s)
    {t : ℝ} (ht : (d : ℝ) * T ≤ t) (l : Fin (k + 1)) :
    α + (stepEta N T μ) ^ d * Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * t) *
      (x 0 (seq (Fin.last k)) - α) ≤ x t (seq l) := by
  have hkT : (k : ℝ) * T ≤ t :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkd) hT.le).trans ht
  have hbase := path_sequence_barrier_bound hN hT hμ hsol h0 seq hpath hkT l
  have hpow : (stepEta N T μ) ^ d ≤ (stepEta N T μ) ^ k :=
    pow_le_pow_of_le_one (stepEta_pos hT hμ).le (stepEta_lt_one hN hT hμ).le hkd
  have hmul :
      (stepEta N T μ) ^ d * Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * t) *
          (x 0 (seq (Fin.last k)) - α) ≤
        (stepEta N T μ) ^ k * Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * t) *
          (x 0 (seq (Fin.last k)) - α) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _))
      (sub_nonneg.mpr (h0 _))
  linarith

end PathSequence

/-! ### Explicit all-to-all linear consensus solutions and joint satisfiability -/

section Benchmark

/-- Exact trajectory of the all-to-all unit-weight linear consensus system (`M i j t = 1`) starting
from initial configuration `x₀ : Fin N → ℝ`:
`constUnitTrajectory x₀ t i = avg + Real.exp (-t) * (x₀ i - avg)`. -/
noncomputable def constUnitTrajectory {N : ℕ} (x₀ : Fin N → ℝ) (t : ℝ) (i : Fin N) : ℝ :=
  let avg := (1 / (N : ℝ)) * ∑ k : Fin N, x₀ k
  avg + Real.exp (-t) * (x₀ i - avg)

/-- For every `1 ≤ N` and initial vector `x₀ : Fin N → ℝ`, `constUnitTrajectory x₀` solves the
1D unit-bounded linear Carathéodory consensus system with constant unit weights `M i j t = 1`. -/
theorem isScalarUnitLinearSol_constUnitTrajectory {N : ℕ} (hN : 1 ≤ N) (x₀ : Fin N → ℝ) :
    IsScalarUnitLinearSol (fun _ _ _ ↦ (1 : ℝ)) (constUnitTrajectory x₀) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let avg : ℝ := (1 / (N : ℝ)) * ∑ k : Fin N, x₀ k
  refine ⟨fun _ _ ↦ aestronglyMeasurable_const,
    fun _ _ _ _ ↦ ⟨zero_le_one, le_rfl⟩,
    fun a b _ _ i ↦ ?_,
    Eventually.of_forall fun t i ↦ ?_⟩
  · have hcd : ContDiff ℝ 1 (fun s ↦ constUnitTrajectory x₀ s i) := by
      unfold constUnitTrajectory
      exact contDiff_const.add ((Real.contDiff_exp.comp contDiff_id.neg).mul contDiff_const)
    exact ((LipschitzWith.id).lipschitzOnWith.absolutelyContinuousOnInterval).comp_of_contDiffAt
      fun _ _ ↦ hcd.contDiffAt
  · have hd : HasDerivAt (fun s ↦ constUnitTrajectory x₀ s i)
        (-Real.exp (-t) * (x₀ i - avg)) t := by
      have h1 := (((hasDerivAt_id t).neg.exp).mul_const (x₀ i - avg)).const_add avg
      exact h1.congr_deriv (by dsimp only [Pi.neg_apply, id]; ring)
    refine hd.congr_deriv ?_
    simp only [one_mul, constUnitTrajectory]
    change -Real.exp (-t) * (x₀ i - avg) =
      (1 / (N : ℝ)) * ∑ j : Fin N,
        ((avg + Real.exp (-t) * (x₀ j - avg)) - (avg + Real.exp (-t) * (x₀ i - avg)))
    have hsum_x0 : ∑ j : Fin N, x₀ j = (N : ℝ) * avg := by
      dsimp only [avg]; field_simp [hN_pos.ne']
    have hsum :
        (∑ j : Fin N,
          ((avg + Real.exp (-t) * (x₀ j - avg)) - (avg + Real.exp (-t) * (x₀ i - avg)))) =
        -(N : ℝ) * Real.exp (-t) * (x₀ i - avg) := by
      calc ∑ j : Fin N,
            ((avg + Real.exp (-t) * (x₀ j - avg)) - (avg + Real.exp (-t) * (x₀ i - avg)))
        _ = ∑ j : Fin N, (Real.exp (-t) * x₀ j - Real.exp (-t) * x₀ i) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ j : Fin N, Real.exp (-t) * x₀ j) - ∑ _j : Fin N, Real.exp (-t) * x₀ i :=
            Finset.sum_sub_distrib _ _
        _ = Real.exp (-t) * ((∑ j : Fin N, x₀ j) - (N : ℝ) * x₀ i) := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
        _ = -(N : ℝ) * Real.exp (-t) * (x₀ i - avg) := by rw [hsum_x0]; ring
    rw [hsum]
    field_simp [hN_pos.ne']

/-- Non-degenerate two-agent witness simultaneously satisfying `IsScalarUnitLinearSol`, strict
initial separation `x 0 0 < x 0 1`, and positive `(T, μ)`-connectivity on every directed edge. -/
theorem exists_nontrivial_scalarUnitLinearSol_with_edge :
    ∃ (M : Fin 2 → Fin 2 → ℝ → ℝ) (x : ℝ → Fin 2 → ℝ),
      IsScalarUnitLinearSol M x ∧
        x 0 0 < x 0 1 ∧
        (∀ k : Fin 2, 0 ≤ x 0 k) ∧
        ∀ i j : Fin 2, (1 : ℝ) ≤ (1 / (1 : ℝ)) * ∫ _s in (0 : ℝ)..1, M i j _s := by
  let x₀ : Fin 2 → ℝ := fun k ↦ (k.val : ℝ)
  refine ⟨fun _ _ _ ↦ 1, constUnitTrajectory x₀,
    isScalarUnitLinearSol_constUnitTrajectory (by decide) x₀, ?_, ?_, ?_⟩
  · simp [constUnitTrajectory, x₀]
  · intro k
    fin_cases k <;> simp [constUnitTrajectory, x₀]
  · intro _ _
    simp

end Benchmark

end Papers.arxiv_2510_11334
