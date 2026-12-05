module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongjin Wu, Ulrik Brandes, "Global
   synchronization beyond dense graphs: the case of threshold graphs", arXiv:2511.12646,
   https://arxiv.org/abs/2511.12646. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2511_12646.KuramotoCalculus

import PaperLib.Optimization.VariationalAnalysis.AnalyticKL
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import TauCeti.Analysis.Calculus.Morse.GradientFlow
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Kuramoto Stability, Second-Order Optimality, and the Absil–Kurdyka Equivalence

This module formalizes the local optimality and Lyapunov stability theory of Section 3 of
Wu–Brandes (`arXiv:2511.12646`) under standard Lean axioms, establishing:

1. **Local Minima are Second-Order Stationary Points**: every local minimum of `kuramotoEnergy G`
   is a first-order stationary point (`IsLocalMinimum.isFOSP`), an equilibrium
   (`IsLocalMinimum.isEquilibrium`), and a second-order stationary point (`IsLocalMinimum.isSOSP`).
2. **Counterexample to Unrepaired Jacobian Semidefiniteness on `C_4`**: at the twisted state
   `θ* = (0, π/2, π, 3π/2)` on the connected 4-cycle `SimpleGraph.cycleGraph 4`, `θ*` is an
   equilibrium with identically zero Jacobian `kuramotoJacobian G θ* = 0` (hence negative
   semidefinite), yet `θ*` is Lyapunov unstable (`not_prop_second_order1_cycleGraph_four`).
3. **Nondegenerate Second-Order Stability Repair**: when `θ*` is an equilibrium with positive
   semidefinite Hessian (equivalently, negative semidefinite Jacobian) whose kernel is contained in
   the rotational subspace `span {1}`, `θ*` is both a local minimum of `kuramotoEnergy G` and
   Lyapunov stable (`isLyapunovStable_of_nondegenerate_posSemidef`,
   `isLyapunovStable_of_nondegenerate_jacobian`).
   4. **Absil–Kurdyka Equivalence**: for every finite simple graph `G` and configuration `θ*`, `θ*`
      is Lyapunov stable for the homogeneous Kuramoto flow if and only if `θ*` is a local minimum
      of the real-analytic energy `kuramotoEnergy G` (`isLyapunovStable_iff_isLocalMinimum`),
      proved via the Łojasiewicz gradient inequality
      (`VariationalAnalysis.exists_lojasiewicz_gradient_ineq_of_analyticAt`).

## Main declarations

- `Papers.arxiv_2511_12646.IsLocalMinimum.isFOSP`,
  `Papers.arxiv_2511_12646.IsLocalMinimum.isEquilibrium`,
  `Papers.arxiv_2511_12646.IsLocalMinimum.isSOSP`.
- `Papers.arxiv_2511_12646.not_prop_second_order1_cycleGraph_four`.
- `Papers.arxiv_2511_12646.isLyapunovStable_of_nondegenerate_posSemidef`,
  `Papers.arxiv_2511_12646.isLyapunovStable_of_nondegenerate_jacobian`.
- `Papers.arxiv_2511_12646.isLyapunovStable_iff_isLocalMinimum`,
  `Papers.arxiv_2511_12646.IsLyapunovStable.isSOSP`,
  `Papers.arxiv_2511_12646.isSOSP_and_not_isLocalMinimum_cycleGraph_four`.

## Source correspondence

- `03_kuramoto.tex`: Proposition `\label{second-order1}` and rotational-degeneracy remark
  (`03_kuramoto.tex:20-32`), Absil–Kurdyka stability/local-minimum equivalence
  (`03_kuramoto.tex:83-91`), and Figure `\label{equivalence-gradient}` (`03_kuramoto.tex:93-108`).

## Formalization Notes

- Proposition `\label{second-order1}` (`03_kuramoto.tex:20-28`) states without a nondegeneracy
  hypothesis that negative semidefiniteness of the Jacobian `J(θ)` suffices for Lyapunov stability,
  and its proof computes only the entries of `J(θ)`. On `C_4` at `θ* = (0, π/2, π, 3π/2)`,
  `not_prop_second_order1_cycleGraph_four` disproves the literal statement,
  `isLyapunovStable_of_nondegenerate_posSemidef` and `isLyapunovStable_of_nondegenerate_jacobian`
  establish the sharp second-order sufficient condition under `ker H(θ*) ⊆ span 1`, and
  `isLyapunovStable_iff_isLocalMinimum` establishes the exact analytic characterization cited later
  in Section 3.3.
-/

public section

namespace Papers.arxiv_2511_12646

open MeasureTheory Filter Metric Set
open scoped Matrix NNReal Topology

/-! ### Local Minima are Second-Order Stationary Points -/

section LocalMinimumSOSP

variable {V : Type*} [Fintype V]

/-- Every local minimum of `kuramotoEnergy G` is a first-order stationary point. -/
theorem IsLocalMinimum.isFOSP {G : SimpleGraph V} {θ : EuclideanSpace ℝ V}
    (h : IsLocalMinimum (kuramotoEnergy G) θ) :
    IsFOSP G θ := by
  rw [isLocalMinimum_def] at h
  have hf0 := h.hasFDerivAt_eq_zero (hasGradientAt_kuramotoEnergy G θ).hasFDerivAt
  rw [(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ V)).map_eq_zero_iff] at hf0
  rw [isFOSP_iff, gradient_kuramotoEnergy_eq_neg_kuramotoRHS]
  exact hf0

/-- Every local minimum of `kuramotoEnergy G` is an equilibrium of the homogeneous Kuramoto ODE. -/
theorem IsLocalMinimum.isEquilibrium {G : SimpleGraph V} {θ : EuclideanSpace ℝ V}
    (h : IsLocalMinimum (kuramotoEnergy G) θ) :
    IsEquilibrium G θ :=
  (isEquilibrium_iff_isFOSP G θ).mpr h.isFOSP

/-- Every local minimum of `kuramotoEnergy G` is a second-order stationary point. -/
theorem IsLocalMinimum.isSOSP {G : SimpleGraph V} {θ : EuclideanSpace ℝ V}
    (h : IsLocalMinimum (kuramotoEnergy G) θ) :
    IsSOSP G θ := by
  have hgrad : gradient (kuramotoEnergy G) θ = 0 := (isFOSP_iff G).mp h.isFOSP
  rw [isSOSP_iff]
  refine ⟨hgrad, fun x ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  let H := TauCeti.hessianOperator (kuramotoEnergy G) θ
  let q : ℝ := inner ℝ (H x) x
  have hq_neg : q < 0 := hlt
  have hx_ne : x ≠ 0 := by
    intro hx0
    simp [q, hx0] at hq_neg
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  obtain ⟨ε, hε, hmin⟩ := isLocalMinimum_iff_norm.mp h
  let ρ : ℝ := 2 * (Fintype.card V : ℝ)
  have hden_pos : 0 < (ρ / 6) * ‖x‖ ^ 3 + 1 := by positivity
  let t : ℝ := min (ε / (2 * ‖x‖)) ((-q) / (4 * ((ρ / 6) * ‖x‖ ^ 3 + 1)))
  have ht_pos : 0 < t :=
    lt_min (div_pos hε (by positivity)) (div_pos (neg_pos.mpr hq_neg) (by positivity))
  have hdist : ‖(θ + t • x) - θ‖ < ε := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have ht1 : t ≤ ε / (2 * ‖x‖) := min_le_left _ _
    calc t * ‖x‖ ≤ (ε / (2 * ‖x‖)) * ‖x‖ := mul_le_mul_of_nonneg_right ht1 hx_pos.le
      _ = ε / 2 := by field_simp [hx_pos.ne']
      _ < ε := half_lt_self hε
  have hle : kuramotoEnergy G θ ≤ kuramotoEnergy G (θ + t • x) := hmin (θ + t • x) hdist
  have htaylor :=
    (hasLipschitzHessian_kuramotoEnergy G).apply_le_add_inner_add_half_hessian_add_cubic
      θ (θ + t • x)
  rw [add_sub_cancel_left, hgrad, inner_zero_left, add_zero, map_smul, real_inner_smul_left,
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le] at htaylor
  change kuramotoEnergy G (θ + t • x) ≤
    kuramotoEnergy G θ + (1 / 2) * (t * (t * q)) + ρ / 6 * (t * ‖x‖) ^ 3 at htaylor
  have ht2 : t * ((ρ / 6) * ‖x‖ ^ 3 + 1) ≤ (-q) / 4 := by
    have hle_t : t ≤ (-q) / (4 * ((ρ / 6) * ‖x‖ ^ 3 + 1)) := min_le_right _ _
    have h6 : ρ * ‖x‖ ^ 3 + 6 ≠ 0 := by positivity
    calc t * ((ρ / 6) * ‖x‖ ^ 3 + 1)
        ≤ ((-q) / (4 * ((ρ / 6) * ‖x‖ ^ 3 + 1))) * ((ρ / 6) * ‖x‖ ^ 3 + 1) :=
          mul_le_mul_of_nonneg_right hle_t hden_pos.le
      _ = (-q) / 4 := by field_simp [h6]
  have hcub_lt : t * ((ρ / 6) * ‖x‖ ^ 3) < (-q) / 4 := by linarith
  have hquad_neg : (1 / 2) * (t * (t * q)) + ρ / 6 * (t * ‖x‖) ^ 3 < 0 := by
    have hfactor : (1 / 2) * (t * (t * q)) + ρ / 6 * (t * ‖x‖) ^ 3 =
        t ^ 2 * ((1 / 2) * q + t * ((ρ / 6) * ‖x‖ ^ 3)) := by ring
    rw [hfactor]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos ht_pos) (by linarith)
  linarith

end LocalMinimumSOSP

/-! ### Sequential Equilibrium Extraction and ODE Stationarity Helpers -/

section TrajectoryHelpers

variable {V : Type*} [Fintype V]

private lemma exists_equilibrium_energy_le_of_stays_in_closedBall {G : SimpleGraph V}
    {θstar θ₀ : EuclideanSpace ℝ V} {R : ℝ} {γ : ℝ → EuclideanSpace ℝ V}
    (hsol : IsKuramotoSolution G θ₀ γ)
    (hstay : ∀ t ≥ 0, γ t ∈ closedBall θstar R) :
    ∃ φ ∈ closedBall θstar R, IsEquilibrium G φ ∧ kuramotoEnergy G φ ≤ kuramotoEnergy G θ₀ := by
  have hcurve : IsIntegralCurve γ (fun _ y ↦ -gradient (kuramotoEnergy G) y) := fun t ↦ by
    simpa [gradient_kuramotoEnergy_eq_neg_kuramotoRHS] using (isKuramotoSolution_iff.mp hsol).2 t
  have hdiff_E : ∀ t : ℝ, DifferentiableAt ℝ (kuramotoEnergy G) (γ t) := fun t ↦
    (hasGradientAt_kuramotoEnergy G (γ t)).differentiableAt
  have hanti : Antitone (kuramotoEnergy G ∘ γ) := hcurve.antitone_comp_neg_gradient hdiff_E
  have hg_cont : Continuous (fun t : ℝ ↦ ‖kuramotoRHS G (γ t)‖ ^ 2) :=
    ((lipschitzWith_kuramotoRHS G).continuous.comp (continuous_iff_continuousAt.mpr fun t ↦
      ((isKuramotoSolution_iff.mp hsol).2 t).continuousAt)).norm.pow 2
  have hmin_ex : ∀ n : ℕ, ∃ t ∈ Icc (n : ℝ) (n + 1 : ℝ),
      IsMinOn (fun t : ℝ ↦ ‖kuramotoRHS G (γ t)‖ ^ 2) (Icc (n : ℝ) (n + 1 : ℝ)) t :=
    fun n ↦ isCompact_Icc.exists_isMinOn ⟨(n : ℝ), by simp⟩ hg_cont.continuousOn
  choose t_seq ht_mem ht_min using hmin_ex
  have hE_conv : Tendsto (fun n : ℕ ↦ kuramotoEnergy G (γ n) - kuramotoEnergy G (γ (n + 1)))
      atTop (𝓝 0) := by
    have htend := tendsto_atTop_ciInf (fun m n hmn ↦ hanti (Nat.cast_le.mpr hmn))
      ⟨0, fun _ ⟨n, hn⟩ ↦ hn ▸ kuramotoEnergy_nonneg G (γ n)⟩
    simpa using htend.sub ((tendsto_add_atTop_iff_nat 1).mpr htend)
  have hnorm_tend : Tendsto (fun n : ℕ ↦ ‖kuramotoRHS G (γ (t_seq n))‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ ?_) hE_conv
    have him := intervalIntegral.integral_mono_on (by linarith : (n : ℝ) ≤ n + 1)
      (intervalIntegrable_const (μ := volume)) (hg_cont.intervalIntegrable _ _)
      fun t ht ↦ ht_min n ht
    have hgrad_int := hcurve.integral_norm_gradient_sq_eq_sub (a := (n : ℝ)) (b := (n + 1 : ℝ))
      hdiff_E
    simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul,
      gradient_kuramotoEnergy_eq_neg_kuramotoRHS, norm_neg] at him hgrad_int
    linarith
  obtain ⟨φ, hφ_mem, sub, hsub_mono, hφ_lim⟩ :=
    (isCompact_closedBall θstar R).tendsto_subseq fun n ↦
      hstay (t_seq n) (le_trans (Nat.cast_nonneg n) (ht_mem n).1)
  have hrhs_zero : kuramotoRHS G φ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (tendsto_nhds_unique ((((lipschitzWith_kuramotoRHS G).continuous.tendsto φ).comp
      hφ_lim).norm.pow 2) (hnorm_tend.comp hsub_mono.tendsto_atTop)))
  have hE_le : kuramotoEnergy G φ ≤ kuramotoEnergy G θ₀ :=
    le_of_tendsto (((contDiff_kuramotoEnergy G).continuous.tendsto φ).comp hφ_lim)
      (Filter.Eventually.of_forall fun k ↦ by
        simpa [Function.comp_apply, (isKuramotoSolution_iff.mp hsol).1] using
          hanti (le_trans (Nat.cast_nonneg _) (ht_mem (sub k)).1))
  exact ⟨φ, hφ_mem, (isEquilibrium_iff_kuramotoRHS_eq_zero G φ).mpr hrhs_zero, hE_le⟩

private lemma eq_initial_of_isKuramotoSolution_of_rhs_eq_zero {G : SimpleGraph V}
    {θ₀ : EuclideanSpace ℝ V} {γ : ℝ → EuclideanSpace ℝ V}
    (hsol : IsKuramotoSolution G θ₀ γ) {s₀ : ℝ} (hrhs : kuramotoRHS G (γ s₀) = 0) (t : ℝ) :
    γ t = θ₀ := by
  let γ_shift : ℝ → EuclideanSpace ℝ V := fun u ↦ γ (u + s₀)
  have hshift_deriv : ∀ u : ℝ, HasDerivAt γ_shift (kuramotoRHS G (γ_shift u)) u := fun u ↦
    (((isKuramotoSolution_iff.mp hsol).2 (u + s₀)).scomp u
      ((hasDerivAt_id u).add_const s₀)).congr_deriv (one_smul ℝ _)
  have hshift_eq :=
    ODE.eq_globalSolution (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) hshift_deriv
  have hconst_deriv :
      ∀ u : ℝ, HasDerivAt (fun _ : ℝ ↦ γ s₀) (kuramotoRHS G (γ s₀)) u := fun u ↦ by
    rw [hrhs]
    exact hasDerivAt_const u (γ s₀)
  have hconst_eq :=
    ODE.eq_globalSolution (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) hconst_deriv
  have hall : ∀ u : ℝ, γ (u + s₀) = γ s₀ := fun u ↦ by
    have h1 := congrFun hshift_eq u
    have h2 := congrFun hconst_eq u
    dsimp only [γ_shift] at h1
    rw [zero_add] at h1
    exact h1.trans h2.symm
  have h0 : γ 0 = γ s₀ := by simpa using hall (-s₀)
  have ht : γ t = γ s₀ := by simpa using hall (t - s₀)
  rw [ht, ← h0, (isKuramotoSolution_iff.mp hsol).1]

end TrajectoryHelpers

/-! ### `C_4` Counterexample to Unrepaired Jacobian Semidefiniteness -/

section CycleFourCounterexample

private lemma cos_sub_swap' (a b : ℝ) : Real.cos (a - b) = Real.cos (b - a) := by
  rw [← Real.cos_neg, neg_sub]

private lemma sin_sub_swap' (a b : ℝ) : Real.sin (a - b) = -Real.sin (b - a) := by
  rw [← Real.sin_neg, neg_sub]

private lemma cycleGraph_four_sum (f : Fin 4 → ℝ) :
    ∀ i : Fin 4, ∑ j : Fin 4, (SimpleGraph.cycleGraph 4).adjMatrix ℝ i j * f j =
      f (i + 1) + f (i - 1)
  | 0 => by
    classical
    simp only [Fin.sum_univ_four, SimpleGraph.adjMatrix_apply]
    have h01 : (SimpleGraph.cycleGraph 4).Adj 0 1 := by decide
    have h02 : ¬(SimpleGraph.cycleGraph 4).Adj 0 2 := by decide
    have h03 : (SimpleGraph.cycleGraph 4).Adj 0 3 := by decide
    simp [h01, h02, h03]; rfl
  | 1 => by
    classical
    simp only [Fin.sum_univ_four, SimpleGraph.adjMatrix_apply]
    have h10 : (SimpleGraph.cycleGraph 4).Adj 1 0 := by decide
    have h12 : (SimpleGraph.cycleGraph 4).Adj 1 2 := by decide
    have h13 : ¬(SimpleGraph.cycleGraph 4).Adj 1 3 := by decide
    simp [h10, h12, h13]; ring
  | 2 => by
    classical
    simp only [Fin.sum_univ_four, SimpleGraph.adjMatrix_apply]
    have h20 : ¬(SimpleGraph.cycleGraph 4).Adj 2 0 := by decide
    have h21 : (SimpleGraph.cycleGraph 4).Adj 2 1 := by decide
    have h23 : (SimpleGraph.cycleGraph 4).Adj 2 3 := by decide
    simp [h20, h21, h23]; ring
  | 3 => by
    classical
    simp only [Fin.sum_univ_four, SimpleGraph.adjMatrix_apply]
    have h30 : (SimpleGraph.cycleGraph 4).Adj 3 0 := by decide
    have h31 : ¬(SimpleGraph.cycleGraph 4).Adj 3 1 := by decide
    have h32 : (SimpleGraph.cycleGraph 4).Adj 3 2 := by decide
    simp [h30, h31, h32]

private lemma cycleGraph_four_energy (φ : EuclideanSpace ℝ (Fin 4)) :
    kuramotoEnergy (SimpleGraph.cycleGraph 4) φ =
      (1 - Real.cos (φ 1 - φ 0)) + (1 - Real.cos (φ 2 - φ 1)) +
        (1 - Real.cos (φ 3 - φ 2)) + (1 - Real.cos (φ 0 - φ 3)) := by
  classical
  rw [kuramotoEnergy_def]
  simp_rw [cycleGraph_four_sum]
  rw [Fin.sum_univ_four]
  simp only [Fin.reduceAdd, Fin.reduceSub]
  rw [cos_sub_swap' (φ 0) (φ 1), cos_sub_swap' (φ 1) (φ 2), cos_sub_swap' (φ 2) (φ 3),
    cos_sub_swap' (φ 3) (φ 0)]
  ring

private lemma sin_eq_sin_of_mem_Ioo_pi {α β : ℝ}
    (hα : α ∈ Ioo 0 Real.pi) (hβ : β ∈ Ioo 0 Real.pi)
    (hsin : Real.sin α = Real.sin β) : α = β ∨ α + β = Real.pi := by
  have hprod : 2 * Real.sin ((α - β) / 2) * Real.cos ((α + β) / 2) = 0 := by
    have ha : α = (α + β) / 2 + (α - β) / 2 := by ring
    have hb : β = (α + β) / 2 - (α - β) / 2 := by ring
    have hs1 : Real.sin α = Real.sin ((α + β) / 2) * Real.cos ((α - β) / 2) +
        Real.cos ((α + β) / 2) * Real.sin ((α - β) / 2) := by
      conv_lhs => rw [ha]
      rw [Real.sin_add]
    have hs2 : Real.sin β = Real.sin ((α + β) / 2) * Real.cos ((α - β) / 2) -
        Real.cos ((α + β) / 2) * Real.sin ((α - β) / 2) := by
      conv_lhs => rw [hb]
      rw [Real.sin_sub]
    linarith
  rcases mul_eq_zero.mp hprod with h1 | hcos
  · left
    have hs : Real.sin ((α - β) / 2) = 0 := by linarith
    have hab : |(α - β) / 2| < Real.pi / 2 := by
      rw [abs_lt]; constructor <;> linarith [hα.1, hα.2, hβ.1, hβ.2]
    by_contra hne
    rcases lt_trichotomy ((α - β) / 2) 0 with hlt | heq | hgt
    · have hs' := Real.sin_pos_of_pos_of_lt_pi (by linarith)
        (by linarith [abs_lt.mp hab] : -((α - β) / 2) < Real.pi)
      rw [Real.sin_neg] at hs'; linarith
    · exact absurd (by linarith : α = β) hne
    · linarith [Real.sin_pos_of_pos_of_lt_pi hgt
        (by linarith [abs_lt.mp hab] : (α - β) / 2 < Real.pi)]
  · right
    have hmem : (α + β) / 2 ∈ Ioo 0 Real.pi := ⟨by linarith [hα.1, hβ.1], by linarith [hα.2, hβ.2]⟩
    have hpi : (α + β) / 2 = Real.pi / 2 := by
      by_contra hne
      rcases lt_trichotomy ((α + β) / 2) (Real.pi / 2) with hlt | heq | hgt
      · linarith [Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1], hlt⟩]
      · exact absurd heq hne
      · have hsub : Real.pi - (α + β) / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hmem.2], by linarith⟩
        have hc := Real.cos_pos_of_mem_Ioo hsub
        rw [Real.cos_pi_sub] at hc; linarith
    linarith

private lemma cycleGraph_four_equilibrium_energy (φ : EuclideanSpace ℝ (Fin 4))
    (hball : φ ∈ closedBall (WithLp.toLp 2 ![0, Real.pi / 2, Real.pi, 3 * Real.pi / 2]) (1 / 4))
    (heq : IsEquilibrium (SimpleGraph.cycleGraph 4) φ) :
    kuramotoEnergy (SimpleGraph.cycleGraph 4) φ = 4 := by
  classical
  let θstar : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 ![0, Real.pi / 2, Real.pi, 3 * Real.pi / 2]
  have hcoord : ∀ i : Fin 4, |φ i - θstar i| ≤ 1 / 4 := fun i ↦
    (PiLp.norm_apply_le (φ - θstar) i).trans (mem_closedBall_iff_norm.mp hball)
  have h0 := abs_le.mp (hcoord 0); rw [show θstar 0 = 0 from rfl] at h0
  have h1 := abs_le.mp (hcoord 1); rw [show θstar 1 = Real.pi / 2 from rfl] at h1
  have h2 := abs_le.mp (hcoord 2); rw [show θstar 2 = Real.pi from rfl] at h2
  have h3 := abs_le.mp (hcoord 3); rw [show θstar 3 = 3 * Real.pi / 2 from rfl] at h3
  let α₀ := φ 1 - φ 0; let α₁ := φ 2 - φ 1; let α₂ := φ 3 - φ 2
  let α₃ := φ 0 + 2 * Real.pi - φ 3
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hα₀ : α₀ ∈ Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  have hα₁ : α₁ ∈ Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  have hα₂ : α₂ ∈ Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  have hα₃ : α₃ ∈ Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  rw [isEquilibrium_iff] at heq
  have heq_i : ∀ i : Fin 4, Real.sin (φ (i + 1) - φ i) + Real.sin (φ (i - 1) - φ i) = 0 :=
    fun i ↦ by rw [← cycleGraph_four_sum (fun j ↦ Real.sin (φ j - φ i)) i]; exact heq i
  have heq0 := heq_i 0; have heq1 := heq_i 1; have heq2 := heq_i 2
  simp only [Fin.reduceAdd, Fin.reduceSub] at heq0 heq1 heq2
  have hs03 : Real.sin α₀ = Real.sin α₃ := by
    have hsin3 : Real.sin (φ 3 - φ 0) = -Real.sin α₃ := by
      rw [show φ 3 - φ 0 = -(α₃ - 2 * Real.pi) by simp [α₃]; ring, Real.sin_neg,
        Real.sin_sub_two_pi]
    linarith
  have hs01 : Real.sin α₀ = Real.sin α₁ := by
    have hsin10 : Real.sin (φ 0 - φ 1) = -Real.sin α₀ := by rw [sin_sub_swap']
    linarith
  have hs12 : Real.sin α₁ = Real.sin α₂ := by
    have hsin21 : Real.sin (φ 1 - φ 2) = -Real.sin α₁ := by rw [sin_sub_swap']
    linarith
  have hc1 := sin_eq_sin_of_mem_Ioo_pi hα₀ hα₁ hs01
  have hc2 := sin_eq_sin_of_mem_Ioo_pi hα₀ hα₂ (hs01.trans hs12)
  have hc3 := sin_eq_sin_of_mem_Ioo_pi hα₀ hα₃ hs03
  have hsumα : α₀ + α₁ + α₂ + α₃ = 2 * Real.pi := by simp [α₀, α₁, α₂, α₃]
  have hcos3 : Real.cos (φ 0 - φ 3) = Real.cos α₃ := by
    rw [show φ 0 - φ 3 = α₃ - 2 * Real.pi by simp [α₃]; ring, Real.cos_sub_two_pi]
  have hz : ∀ x : ℝ, x = Real.pi / 2 → Real.cos x = 0 := fun x hx ↦ hx ▸ Real.cos_pi_div_two
  have hcos_sum : Real.cos α₀ + Real.cos α₁ + Real.cos α₂ + Real.cos α₃ = 0 := by
    rcases hc1 with h1' | h1' <;> rcases hc2 with h2' | h2' <;> rcases hc3 with h3' | h3'
    · rw [hz α₀ (by linarith), hz α₁ (by linarith), hz α₂ (by linarith), hz α₃ (by linarith)]; ring
    · rw [hz α₀ (by linarith), hz α₁ (by linarith), hz α₂ (by linarith), hz α₃ (by linarith)]; ring
    · rw [hz α₀ (by linarith), hz α₁ (by linarith), hz α₂ (by linarith), hz α₃ (by linarith)]; ring
    · rw [← h1', show α₂ = Real.pi - α₀ by linarith, show α₃ = Real.pi - α₀ by linarith,
        Real.cos_pi_sub]; ring
    · rw [hz α₀ (by linarith), hz α₁ (by linarith), hz α₂ (by linarith), hz α₃ (by linarith)]; ring
    · rw [show α₁ = Real.pi - α₀ by linarith, ← h2', show α₃ = Real.pi - α₀ by linarith,
        Real.cos_pi_sub]; ring
    · rw [show α₁ = Real.pi - α₀ by linarith, show α₂ = Real.pi - α₀ by linarith, ← h3',
        Real.cos_pi_sub]; ring
    · rw [hz α₀ (by linarith), hz α₁ (by linarith), hz α₂ (by linarith), hz α₃ (by linarith)]; ring
  rw [cycleGraph_four_energy, hcos3]
  change (1 - Real.cos α₀) + (1 - Real.cos α₁) + (1 - Real.cos α₂) + (1 - Real.cos α₃) = 4
  linarith

private lemma sin_three_pi_div_two_eq : Real.sin (3 * Real.pi / 2) = -1 := by
  rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.sin_add_pi_div_two, Real.cos_pi]

private lemma cos_three_pi_div_two_eq : Real.cos (3 * Real.pi / 2) = 0 := by
  rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.cos_add_pi_div_two, Real.sin_pi,
    neg_zero]

/-- Counterexample on `SimpleGraph.cycleGraph 4` at `θ* = (0, π/2, π, 3π/2)`: `G` is connected and
`θ*` is an equilibrium with `kuramotoJacobian G θ* = 0` (so `-kuramotoJacobian G θ*` is positive
semidefinite), yet `θ*` is not Lyapunov stable. -/
theorem not_prop_second_order1_cycleGraph_four :
    let G : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4
    let θstar : EuclideanSpace ℝ (Fin 4) :=
      WithLp.toLp 2 ![0, Real.pi / 2, Real.pi, 3 * Real.pi / 2]
    G.Connected ∧ IsEquilibrium G θstar ∧ kuramotoJacobian G θstar = 0 ∧
      (-kuramotoJacobian G θstar).PosSemidef ∧ ¬ IsLyapunovStable G θstar := by
  classical
  intro G θstar
  have heq : IsEquilibrium G θstar := by
    rw [isEquilibrium_iff]
    intro i
    rw [cycleGraph_four_sum (fun j ↦ Real.sin (θstar j - θstar i)) i]
    fin_cases i <;>
      simp [θstar, Real.sin_sub, sin_three_pi_div_two_eq, cos_three_pi_div_two_eq]
  have hjac : kuramotoJacobian G θstar = 0 := by
    ext i j
    rw [kuramotoJacobian_apply, Matrix.zero_apply]
    split_ifs with hij
    · subst hij
      rw [neg_eq_zero, cycleGraph_four_sum (fun k ↦ Real.cos (θstar i - θstar k)) i]
      fin_cases i <;>
        simp [θstar, Real.cos_sub, sin_three_pi_div_two_eq, cos_three_pi_div_two_eq]
    · simp only [SimpleGraph.adjMatrix_apply]
      split_ifs with hadj
      · fin_cases i <;> fin_cases j <;> (try exact absurd hadj (by decide)) <;>
          simp [θstar, Real.cos_sub, sin_three_pi_div_two_eq, cos_three_pi_div_two_eq]
      · rw [zero_mul]
  refine ⟨SimpleGraph.connected_cycleGraph_add_one (n := 3), heq, hjac,
    by rw [hjac, neg_zero]; exact Matrix.PosSemidef.zero, fun hstab ↦ ?_⟩
  obtain ⟨_, hlyap⟩ := isLyapunovStable_iff.mp hstab
  obtain ⟨δ, hδ, hstay⟩ := hlyap (1 / 4) (by norm_num)
  let s : ℝ := min (δ / 4) (1 / 8)
  have hs_pos : 0 < s := lt_min (by positivity) (by norm_num)
  have hs_le : s ≤ 1 / 8 := min_le_right _ _
  let θ₀ : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 ![0, Real.pi / 2 - s, Real.pi + s, 3 * Real.pi / 2]
  have hdist_lt : ‖θ₀ - θstar‖ < δ := by
    have hsq : ‖θ₀ - θstar‖ ^ 2 = 2 * s ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]; simp [θ₀, θstar]; ring
    have hs_lt : s ≤ δ / 4 := min_le_left _ _
    have hlt : ‖θ₀ - θstar‖ ^ 2 < δ ^ 2 := by nlinarith
    by_contra hge; push Not at hge; nlinarith [norm_nonneg (θ₀ - θstar)]
  have hE_lt : kuramotoEnergy G θ₀ < 4 := by
    rw [cycleGraph_four_energy]
    rw [show θ₀ 0 = 0 from rfl, show θ₀ 1 = Real.pi / 2 - s from rfl,
      show θ₀ 2 = Real.pi + s from rfl, show θ₀ 3 = 3 * Real.pi / 2 from rfl]
    have hc0 : Real.cos (Real.pi / 2 - s - 0) = Real.sin s := by
      rw [sub_zero, Real.cos_pi_div_two_sub]
    have hc1 : Real.cos (Real.pi + s - (Real.pi / 2 - s)) = -Real.sin (2 * s) := by
      rw [show Real.pi + s - (Real.pi / 2 - s) = 2 * s + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two]
    have hc2 : Real.cos (3 * Real.pi / 2 - (Real.pi + s)) = Real.sin s := by
      rw [show 3 * Real.pi / 2 - (Real.pi + s) = Real.pi / 2 - s by ring,
        Real.cos_pi_div_two_sub]
    have hc3 : Real.cos (0 - 3 * Real.pi / 2) = 0 := by
      rw [zero_sub, Real.cos_neg, cos_three_pi_div_two_eq]
    rw [hc0, hc1, hc2, hc3, Real.sin_two_mul]
    have hsin_pos : 0 < Real.sin s :=
      Real.sin_pos_of_pos_of_lt_pi hs_pos (by linarith [Real.pi_gt_three])
    have hcos_lt : Real.cos s < 1 := lt_of_le_of_ne (Real.cos_le_one s) fun hc ↦ by
      obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff s).mp hc
      have hk0 : k = 0 := by
        by_contra hkz
        rcases Int.lt_or_lt_of_ne hkz with hlt | hgt
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          nlinarith [Real.pi_gt_three]
        · have : (k : ℝ) ≥ 1 := by exact_mod_cast hgt
          nlinarith [Real.pi_gt_three]
      subst hk0; simp only [Int.cast_zero, zero_mul] at hk; linarith
    nlinarith
  let γ := ODE.globalSolution (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) θ₀
  have hsol : IsKuramotoSolution G θ₀ γ := isKuramotoSolution_iff.mpr
    ⟨ODE.globalSolution_zero _ _ _, ODE.hasDerivAt_globalSolution _ _ _⟩
  obtain ⟨φ, hφ_mem, hφ_eq, hE_le⟩ :=
    exists_equilibrium_energy_le_of_stays_in_closedBall hsol fun t ht ↦
      mem_closedBall_iff_norm.mpr (hstay θ₀ hdist_lt γ hsol t ht).le
  linarith [cycleGraph_four_equilibrium_energy φ hφ_mem hφ_eq]

end CycleFourCounterexample

/-! ### Repaired Nondegenerate Second-Order Stability -/

section NondegenerateRepair

variable {V : Type*} [Fintype V]

private lemma meanZero_shift_props {G : SimpleGraph V} (hcard_pos : (0 : ℝ) < Fintype.card V)
    (θstar y : EuclideanSpace ℝ V) :
    let c : ℝ := (∑ i : V, (y i - θstar i)) / (Fintype.card V : ℝ)
    let y' : EuclideanSpace ℝ V := y + WithLp.toLp 2 (fun _ ↦ -c)
    kuramotoEnergy G y' = kuramotoEnergy G y ∧
      (∑ i : V, (y' - θstar) i = 0) ∧
      ‖y - θstar‖ ^ 2 = ‖y' - θstar‖ ^ 2 + (Fintype.card V : ℝ) * c ^ 2 := by
  intro c y'
  have hsum : (∑ i : V, (y' - θstar) i) = 0 := by
    simp only [y', PiLp.sub_apply, PiLp.add_apply]
    have hs : (∑ i : V, (y i + -c - θstar i)) =
        (∑ i : V, (y i - θstar i)) - (Fintype.card V : ℝ) * c := by
      simp_rw [show ∀ i : V, y i + -c - θstar i = (y i - θstar i) - c from fun _ ↦ by ring,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hs]; dsimp only [c]; field_simp [hcard_pos.ne']; ring
  refine ⟨kuramotoEnergy_add_const G y (-c), hsum, ?_⟩
  have heq_vec : y - θstar = (y' - θstar) + WithLp.toLp 2 (fun _ : V ↦ c) := by
    ext i; simp [y']; ring
  have hinner0 : inner ℝ (y' - θstar) (WithLp.toLp 2 (fun _ : V ↦ c)) = 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ← Finset.mul_sum, hsum,
      mul_zero]
  have hc_norm : ‖WithLp.toLp 2 (fun _ : V ↦ c)‖ ^ 2 = (Fintype.card V : ℝ) * c ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [heq_vec, norm_add_sq_real, hinner0, mul_zero, add_zero, hc_norm]

private lemma quad_lower_bound_of_ker_subset {G : SimpleGraph V} {θstar : EuclideanSpace ℝ V}
    (v₀ : EuclideanSpace ℝ V) (hv₀_sum : ∑ i : V, v₀ i = 0) (hv₀_ne : v₀ ≠ 0)
    (hker : ∀ x : EuclideanSpace ℝ V, (∑ i : V, x i = 0) → x ≠ 0 →
      0 < inner ℝ (TauCeti.hessianOperator (kuramotoEnergy G) θstar x) x) :
    ∃ m > 0, ∀ x : EuclideanSpace ℝ V, (∑ i : V, x i = 0) →
      m * ‖x‖ ^ 2 ≤ inner ℝ (TauCeti.hessianOperator (kuramotoEnergy G) θstar x) x := by
  let K : Set (EuclideanSpace ℝ V) :=
    {x : EuclideanSpace ℝ V | ∑ i : V, x i = 0} ∩ sphere (0 : EuclideanSpace ℝ V) 1
  have hK_ne : K.Nonempty := ⟨‖v₀‖⁻¹ • v₀,
    by simp [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hv₀_sum],
    by rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]⟩
  let sumCLM : EuclideanSpace ℝ V →L[ℝ] ℝ := ∑ i : V, EuclideanSpace.proj (𝕜 := ℝ) i
  have hsum_cont : Continuous (fun x : EuclideanSpace ℝ V ↦ ∑ i : V, x i) := by
    have hfun : (fun x : EuclideanSpace ℝ V ↦ ∑ i : V, x i) = sumCLM := funext fun x ↦ by
      simp [sumCLM]
    rw [hfun]
    exact sumCLM.continuous
  have hK_compact : IsCompact K :=
    (isCompact_sphere (0 : EuclideanSpace ℝ V) 1).of_isClosed_subset
      ((isClosed_eq hsum_cont continuous_const).inter isClosed_sphere) Set.inter_subset_right
  let H := TauCeti.hessianOperator (kuramotoEnergy G) θstar
  let q : EuclideanSpace ℝ V → ℝ := fun x ↦ inner ℝ (H x) x
  have hq_cont : Continuous q := H.continuous.inner continuous_id
  obtain ⟨x_min, hx_mem, hx_min⟩ := hK_compact.exists_isMinOn hK_ne hq_cont.continuousOn
  have hxmin_ne : x_min ≠ 0 := by
    intro h0
    have h1 : ‖x_min‖ = 1 := mem_sphere_zero_iff_norm.mp hx_mem.2
    simp [h0] at h1
  refine ⟨q x_min, hker x_min hx_mem.1 hxmin_ne, fun x hx_sum ↦ ?_⟩
  by_cases hx0 : x = 0
  · simp [q, hx0]
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hu_mem : (‖x‖⁻¹ • x) ∈ K :=
      ⟨by simp [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx_sum],
        by rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le),
          inv_mul_cancel₀ hxn.ne']⟩
    have hle : q x_min ≤ q (‖x‖⁻¹ • x) := hx_min hu_mem
    simp only [q, map_smul, real_inner_smul_left, real_inner_smul_right] at hle ⊢
    exact (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖x‖)).trans_eq (by
      have hsq : ‖x‖⁻¹ * (‖x‖⁻¹ * inner ℝ (TauCeti.hessianOperator (kuramotoEnergy G) θstar x) x) *
          ‖x‖ ^ 2 = inner ℝ (TauCeti.hessianOperator (kuramotoEnergy G) θstar x) x := by
        field_simp [hxn.ne']
      exact hsq)

private lemma isLyapunovStable_nondegenerate_aux {G : SimpleGraph V} {θstar : EuclideanSpace ℝ V}
    (heq : IsEquilibrium G θstar) (hgrad0 : gradient (kuramotoEnergy G) θstar = 0)
    (hcard_pos : (0 : ℝ) < Fintype.card V) (m : ℝ) (hm_pos : 0 < m)
    (hquad_ge : ∀ x : EuclideanSpace ℝ V, (∑ i : V, x i = 0) →
      m * ‖x‖ ^ 2 ≤ inner ℝ (TauCeti.hessianOperator (kuramotoEnergy G) θstar x) x) :
    IsLocalMinimum (kuramotoEnergy G) θstar ∧ IsLyapunovStable G θstar := by
  have ρ_eq : (2 * (Fintype.card V : ℝ)) / 6 * (3 * m / (2 * (2 * (Fintype.card V : ℝ) + 1))) ≤
      m / 4 := by
    have hfrac : (2 * (Fintype.card V : ℝ)) / (2 * (Fintype.card V : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    calc (2 * (Fintype.card V : ℝ)) / 6 * (3 * m / (2 * (2 * (Fintype.card V : ℝ) + 1)))
        = ((2 * (Fintype.card V : ℝ)) / (2 * (Fintype.card V : ℝ) + 1)) * (m / 4) := by
          field_simp; ring
      _ ≤ 1 * (m / 4) := mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = m / 4 := one_mul _
  let r₀ : ℝ := min 1 (3 * m / (2 * (2 * (Fintype.card V : ℝ) + 1)))
  have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (by positivity)
  have hlower : ∀ y : EuclideanSpace ℝ V,
      let c : ℝ := (∑ i : V, (y i - θstar i)) / (Fintype.card V : ℝ)
      let y' : EuclideanSpace ℝ V := y + WithLp.toLp 2 (fun _ ↦ -c)
      ‖y' - θstar‖ ≤ r₀ →
      kuramotoEnergy G θstar + (m / 4) * ‖y' - θstar‖ ^ 2 ≤ kuramotoEnergy G y := by
    intro y c y' hy'
    rcases meanZero_shift_props (G := G) hcard_pos θstar y with ⟨hE_eq, hsum0, _⟩
    rw [← hE_eq]
    have htaylor := (hasLipschitzHessian_kuramotoEnergy G).sub_cubic_le_apply θstar y'
    rw [hgrad0, inner_zero_left, add_zero] at htaylor
    have hq := hquad_ge (y' - θstar) hsum0
    have hstep : (2 * (Fintype.card V : ℝ)) / 6 * ‖y' - θstar‖ ≤ m / 4 :=
      (mul_le_mul_of_nonneg_left (hy'.trans (min_le_right _ _)) (by positivity)).trans ρ_eq
    have hcub : (2 * (Fintype.card V : ℝ)) / 6 * ‖y' - θstar‖ ^ 3 ≤ (m / 4) * ‖y' - θstar‖ ^ 2 :=
      calc (2 * (Fintype.card V : ℝ)) / 6 * ‖y' - θstar‖ ^ 3
          = ((2 * (Fintype.card V : ℝ)) / 6 * ‖y' - θstar‖) * ‖y' - θstar‖ ^ 2 := by ring
        _ ≤ (m / 4) * ‖y' - θstar‖ ^ 2 := mul_le_mul_of_nonneg_right hstep (sq_nonneg _)
    linarith
  have hlocmin : IsLocalMinimum (kuramotoEnergy G) θstar := by
    rw [isLocalMinimum_iff_norm]
    refine ⟨r₀, hr₀_pos, fun y hy ↦ ?_⟩
    rcases meanZero_shift_props (G := G) hcard_pos θstar y with ⟨_, _, hnorm_sq⟩
    let c : ℝ := (∑ i : V, (y i - θstar i)) / (Fintype.card V : ℝ)
    let y' : EuclideanSpace ℝ V := y + WithLp.toLp 2 (fun _ ↦ -c)
    have hy'_le : ‖y' - θstar‖ ≤ ‖y - θstar‖ :=
      le_of_sq_le_sq (by linarith [mul_nonneg hcard_pos.le (sq_nonneg c)]) (norm_nonneg _)
    linarith [hlower y (hy'_le.trans hy.le),
      mul_nonneg (by positivity : 0 ≤ m / 4) (sq_nonneg ‖y' - θstar‖)]
  refine ⟨hlocmin, isLyapunovStable_iff.mpr ⟨heq, fun ε hε ↦ ?_⟩⟩
  let L : ℝ := Fintype.card V
  let r₁ : ℝ := min (ε / 2) (r₀ / 2)
  have hr₁_pos : 0 < r₁ := lt_min (by positivity) (by positivity)
  let δ : ℝ := min (r₁ / 2) ((m * r₁ ^ 2) / (4 * (L + 1) * (r₁ + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ_pos, fun θ₀ hθ₀ γ hsol t ht ↦ ?_⟩
  have hmean_const : ∀ s : ℝ, (∑ i : V, (γ s i - θstar i)) = ∑ i : V, (θ₀ i - θstar i) := fun s ↦ by
    let gsum : ℝ → ℝ := fun r ↦ ∑ i : V, (γ r i - θstar i)
    have hd : ∀ r : ℝ, HasDerivAt gsum 0 r := fun r ↦ by
      have h1 : HasDerivAt gsum (∑ i : V, kuramotoRHS G (γ r) i) r :=
        HasDerivAt.fun_sum fun i _ ↦ by
          simpa using ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt r
            ((isKuramotoSolution_iff.mp hsol).2 r)).sub_const (θstar i)
      rwa [sum_kuramotoRHS_eq_zero] at h1
    have hc : gsum s = gsum 0 := is_const_of_deriv_eq_zero
      (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) s 0
    dsimp only [gsum] at hc
    rwa [(isKuramotoSolution_iff.mp hsol).1] at hc
  let c₀ : ℝ := (∑ i : V, (θ₀ i - θstar i)) / (Fintype.card V : ℝ)
  let γ' : ℝ → EuclideanSpace ℝ V := fun s ↦ γ s + WithLp.toLp 2 (fun _ ↦ -c₀)
  have h0_lt : ‖γ' 0 - θstar‖ < r₁ := by
    rcases meanZero_shift_props (G := G) hcard_pos θstar θ₀ with ⟨_, _, hsq0⟩
    have hle : ‖γ' 0 - θstar‖ ≤ ‖θ₀ - θstar‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      dsimp only [γ', c₀]; rw [(isKuramotoSolution_iff.mp hsol).1]
      linarith [mul_nonneg hcard_pos.le (sq_nonneg c₀)]
    exact lt_of_le_of_lt hle (hθ₀.trans_le ((min_le_left _ _).trans (by linarith)))
  have hcurve : IsIntegralCurve γ (fun _ y ↦ -gradient (kuramotoEnergy G) y) := fun s ↦ by
    simpa [gradient_kuramotoEnergy_eq_neg_kuramotoRHS] using (isKuramotoSolution_iff.mp hsol).2 s
  have hanti : Antitone (kuramotoEnergy G ∘ γ) := hcurve.antitone_comp_neg_gradient fun s ↦
    (hasGradientAt_kuramotoEnergy G (γ s)).differentiableAt
  have hγ'_cont : Continuous (fun s ↦ ‖γ' s - θstar‖) :=
    (((continuous_iff_continuousAt.mpr fun s ↦
      ((isKuramotoSolution_iff.mp hsol).2 s).continuousAt).add continuous_const).sub
      continuous_const).norm
  have hr₁_le_r₀ : r₁ ≤ r₀ := (min_le_right (ε / 2) (r₀ / 2)).trans (half_le_self hr₀_pos.le)
  have hstay_r₁ : ‖γ' t - θstar‖ < r₁ := by
    by_contra hge
    push Not at hge
    obtain ⟨T, hT_mem, hT_eq⟩ := intermediate_value_Icc ht hγ'_cont.continuousOn ⟨h0_lt.le, hge⟩
    dsimp only at hT_eq
    have hlowT : kuramotoEnergy G θstar + (m / 4) * r₁ ^ 2 ≤ kuramotoEnergy G (γ T) := by
      have hmeanT : (∑ i : V, (γ T i - θstar i)) / (Fintype.card V : ℝ) = c₀ := by
        rw [hmean_const T]
      have hlow' := hlower (γ T)
      dsimp only at hlow'
      rw [hmeanT] at hlow'
      have hlow'' := hlow' (by change ‖γ' T - θstar‖ ≤ r₀; rw [hT_eq]; exact hr₁_le_r₀)
      change kuramotoEnergy G θstar + (m / 4) * ‖γ' T - θstar‖ ^ 2 ≤ kuramotoEnergy G (γ T)
        at hlow''
      rwa [hT_eq] at hlow''
    have hupp0 : kuramotoEnergy G θ₀ - kuramotoEnergy G θstar ≤ (L / 2) * ‖θ₀ - θstar‖ ^ 2 := by
      have habs := (hasLipschitzGrad_kuramotoEnergy G).abs_sub_sub_inner_le θstar θ₀
      have hgrad_rhs : (-kuramotoRHS G) θstar = 0 := by
        simp [← gradient_kuramotoEnergy_eq_neg_kuramotoRHS, hgrad0]
      rw [hgrad_rhs, inner_zero_left, sub_zero] at habs
      exact (abs_le.mp habs).2
    have hE_gap : (L / 2) * ‖θ₀ - θstar‖ ^ 2 < (m / 4) * r₁ ^ 2 := by
      have hnorm_sq : ‖θ₀ - θstar‖ ^ 2 < δ ^ 2 := by nlinarith [norm_nonneg (θ₀ - θstar)]
      have hδ_le_r₁ : δ ≤ r₁ := (min_le_left _ _).trans (by linarith)
      have hδ_sq : δ ^ 2 ≤ δ * r₁ := by nlinarith
      have h1 : δ * r₁ ≤ ((m * r₁ ^ 2) / (4 * (L + 1) * (r₁ + 1))) * r₁ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hr₁_pos.le
      have h2 : ((m * r₁ ^ 2) / (4 * (L + 1) * (r₁ + 1))) * r₁ < (m * r₁ ^ 2) / (4 * (L + 1)) := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hm_pos (sq_pos_of_pos hr₁_pos)]
      have h3 : (L / 2) * ((m * r₁ ^ 2) / (4 * (L + 1))) < (m / 4) * r₁ ^ 2 := by
        have hfrac : L / (L + 1) < 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
        calc (L / 2) * ((m * r₁ ^ 2) / (4 * (L + 1)))
            = (L / (L + 1)) * (m / 8 * r₁ ^ 2) := by field_simp; ring
          _ < 2 * (m / 8 * r₁ ^ 2) := mul_lt_mul_of_pos_right hfrac (by positivity)
          _ = (m / 4) * r₁ ^ 2 := by ring
      nlinarith [show 0 ≤ L / 2 by positivity]
    have hE_mono : kuramotoEnergy G (γ T) ≤ kuramotoEnergy G θ₀ := by
      simpa [Function.comp_apply, (isKuramotoSolution_iff.mp hsol).1] using hanti hT_mem.1
    linarith
  have hc_norm : ‖WithLp.toLp 2 (fun _ : V ↦ c₀)‖ < ε / 2 := by
    rcases meanZero_shift_props (G := G) hcard_pos θstar θ₀ with ⟨_, _, hsq0⟩
    have hcsq : (Fintype.card V : ℝ) * c₀ ^ 2 ≤ ‖θ₀ - θstar‖ ^ 2 := by
      linarith [sq_nonneg ‖θ₀ + WithLp.toLp 2 (fun _ : V ↦ -c₀) - θstar‖]
    have hc_eq : ‖WithLp.toLp 2 (fun _ : V ↦ c₀)‖ ^ 2 = (Fintype.card V : ℝ) * c₀ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hδ_lt_eps : δ < ε / 2 :=
      (min_le_left _ _).trans_lt (by linarith [show r₁ ≤ ε / 2 from min_le_left _ _])
    have hlt : ‖WithLp.toLp 2 (fun _ : V ↦ c₀)‖ ^ 2 < (ε / 2) ^ 2 := by
      nlinarith [norm_nonneg (θ₀ - θstar)]
    by_contra hge; push Not at hge; nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : V ↦ c₀))]
  have hsplit_t : γ t - θstar = (γ' t - θstar) + WithLp.toLp 2 (fun _ : V ↦ c₀) := by
    ext i; simp [γ']; ring
  have hr₁_le_eps : r₁ ≤ ε / 2 := min_le_left _ _
  calc ‖γ t - θstar‖
      = ‖(γ' t - θstar) + WithLp.toLp 2 (fun _ : V ↦ c₀)‖ := by rw [hsplit_t]
    _ ≤ ‖γ' t - θstar‖ + ‖WithLp.toLp 2 (fun _ : V ↦ c₀)‖ := norm_add_le _ _
    _ < r₁ + ε / 2 := add_lt_add hstay_r₁ hc_norm
    _ ≤ ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- If `θ*` is an equilibrium with positive semidefinite Hessian `kuramotoHessian G θ*` and strict
positivity on the zero-sum subspace `{x | ∑ i, x i = 0}` (`ker H(θ*) ⊆ span 1`), then `θ*` is both
a local minimum of `kuramotoEnergy G` and Lyapunov stable for the Kuramoto ODE. -/
theorem isLyapunovStable_of_nondegenerate_posSemidef {G : SimpleGraph V}
    {θstar : EuclideanSpace ℝ V} (heq : IsEquilibrium G θstar)
    (hpsd : (kuramotoHessian G θstar).PosSemidef)
    (hker : ∀ x : EuclideanSpace ℝ V, (∑ i : V, x i = 0) → x ≠ 0 →
      0 < inner ℝ (TauCeti.hessianOperator (kuramotoEnergy G) θstar x) x) :
    IsLocalMinimum (kuramotoEnergy G) θstar ∧ IsLyapunovStable G θstar := by
  have hsosp : IsSOSP G θstar := (isSOSP_iff_posSemidef G θstar).mpr ⟨heq, hpsd⟩
  have hgrad0 : gradient (kuramotoEnergy G) θstar = 0 := ((isSOSP_iff G).mp hsosp).1
  by_cases htrivial : ∀ x : EuclideanSpace ℝ V, (∑ i : V, x i = 0) → x = 0
  · have hconst : ∀ y : EuclideanSpace ℝ V, kuramotoEnergy G y = kuramotoEnergy G θstar := by
      intro y
      by_cases hne : (Fintype.card V : ℝ) = 0
      · have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by exact_mod_cast hne)
        rw [Subsingleton.elim y θstar]
      · have hpos : (0 : ℝ) < Fintype.card V := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hne)
        rcases meanZero_shift_props (G := G) hpos θstar y with ⟨he1, hsum0, _⟩
        rw [← he1, sub_eq_zero.mp (htrivial _ hsum0)]
    refine ⟨isLocalMinimum_iff_norm.mpr ⟨1, zero_lt_one, fun y _ ↦ (hconst y).ge⟩, ?_⟩
    rw [isLyapunovStable_iff]
    refine ⟨heq, fun ε hε ↦ ⟨ε, hε, fun θ₀ hθ₀ θ hsol t _ ↦ ?_⟩⟩
    have hrhs0 : ∀ y : EuclideanSpace ℝ V, kuramotoRHS G y = 0 := fun y ↦ by
      have hgrad := (hasLipschitzGrad_kuramotoEnergy G).grad_eq_zero_of_isMin
        fun z _ ↦ le_of_eq ((hconst y).trans (hconst z).symm)
      simpa using hgrad
    have hconst_sol : θ t = θ 0 := is_const_of_deriv_eq_zero
      (fun s ↦ ((isKuramotoSolution_iff.mp hsol).2 s).differentiableAt)
      (fun s ↦ by rw [((isKuramotoSolution_iff.mp hsol).2 s).deriv, hrhs0]) t 0
    rwa [hconst_sol, (isKuramotoSolution_iff.mp hsol).1]
  · push Not at htrivial
    obtain ⟨v₀, hv₀_sum, hv₀_ne⟩ := htrivial
    have hcard_pos : (0 : ℝ) < Fintype.card V := by
      by_contra hc
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp
        (by exact_mod_cast le_antisymm (not_lt.mp hc) (Nat.cast_nonneg _))
      exact hv₀_ne (Subsingleton.elim _ _)
    obtain ⟨m, hm_pos, hquad_ge⟩ := quad_lower_bound_of_ker_subset v₀ hv₀_sum hv₀_ne hker
    exact isLyapunovStable_nondegenerate_aux heq hgrad0 hcard_pos m hm_pos hquad_ge

/-- Jacobian-kernel formulation of the repaired second-order stability criterion: if `θ*` is an
equilibrium whose Jacobian `kuramotoJacobian G θ*` is negative semidefinite (`-J(θ*)` is positive
semidefinite) and nondegenerate modulo uniform phase shifts (`ker J(θ*) ⊆ span 1`), then `θ*` is
both a local minimum of `kuramotoEnergy G` and Lyapunov stable. -/
theorem isLyapunovStable_of_nondegenerate_jacobian {G : SimpleGraph V}
    {θstar : EuclideanSpace ℝ V} (heq : IsEquilibrium G θstar)
    (hnsd : (-kuramotoJacobian G θstar).PosSemidef)
    (hker_jac : ∀ v : V → ℝ, kuramotoJacobian G θstar *ᵥ v = 0 → ∃ c : ℝ, v = fun _ ↦ c) :
    IsLocalMinimum (kuramotoEnergy G) θstar ∧ IsLyapunovStable G θstar := by
  classical
  have hpsd : (kuramotoHessian G θstar).PosSemidef := by
    rwa [kuramotoJacobian_eq_neg_kuramotoHessian, neg_neg] at hnsd
  have hsosp : IsSOSP G θstar := (isSOSP_iff_posSemidef G θstar).mpr ⟨heq, hpsd⟩
  refine isLyapunovStable_of_nondegenerate_posSemidef heq hpsd fun x hx_sum hx_ne ↦ ?_
  have hnn : 0 ≤ inner ℝ (TauCeti.hessianOperator (kuramotoEnergy G) θstar x) x :=
    ((isSOSP_iff G).mp hsosp).2 x
  refine lt_of_le_of_ne hnn fun hzero ↦ hx_ne ?_
  let H := TauCeti.hessianOperator (kuramotoEnergy G) θstar
  have hsym : (H : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V).IsSymmetric :=
    (hasLipschitzHessian_kuramotoEnergy G).isSymmetric_hessian θstar
  let a : ℝ := ‖H x‖ ^ 2
  let b : ℝ := inner ℝ (H (H x)) (H x)
  have hb_nn : 0 ≤ b := ((isSOSP_iff G).mp hsosp).2 (H x)
  have hu_nn : 0 ≤ inner ℝ (H ((b + 1) • x - a • H x)) ((b + 1) • x - a • H x) :=
    ((isSOSP_iff G).mp hsosp).2 ((b + 1) • x - a • H x)
  have hHHx_x : inner ℝ (H (H x)) x = a := by
    have h1 : inner ℝ (H (H x)) x = inner ℝ (H x) (H x) := hsym (H x) x
    rw [h1, real_inner_self_eq_norm_sq]
  have hu_eval : inner ℝ (H ((b + 1) • x - a • H x)) ((b + 1) • x - a • H x) =
      -a ^ 2 * (b + 2) := by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [← hzero, real_inner_self_eq_norm_sq, hHHx_x]
    dsimp only [a, b]
    ring
  rw [hu_eval] at hu_nn
  have ha0 : a = 0 := by nlinarith [sq_nonneg a]
  have hHx0 : H x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ha0)
  have hmul0 : kuramotoJacobian G θstar *ᵥ x.ofLp = 0 := by
    rw [kuramotoJacobian_eq_neg_kuramotoHessian, Matrix.neg_mulVec, neg_eq_zero]
    rw [show H = (kuramotoHessian G θstar).toEuclideanLin.toContinuousLinearMap from
      hessianOperator_kuramotoEnergy_eq G θstar] at hHx0
    ext i
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg (fun v ↦ v i) hHx0
  obtain ⟨c, hc⟩ := hker_jac x.ofLp hmul0
  by_cases hcard : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    exact Subsingleton.elim _ _
  · have hsum_c : (Fintype.card V : ℝ) * c = 0 := by
      have hx_i : ∀ i : V, x i = c := congrFun hc
      simpa [hx_i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hx_sum
    have hc0 : c = 0 :=
      (mul_eq_zero.mp hsum_c).resolve_left (Nat.cast_ne_zero.mpr hcard)
    ext i
    simpa [hc0] using congrFun hc i

end NondegenerateRepair

/-! ### Absil–Kurdyka Equivalence of Lyapunov Stability and Local Optimality -/

section AbsilKurdyka

variable {V : Type*} [Fintype V]

private lemma norm_sub_le_lojasiewicz_profile_of_ball {G : SimpleGraph V}
    {θstar θ₀ : EuclideanSpace ℝ V} {r₁ μ β : ℝ} (hμ : 0 < μ) (hβ : β ∈ Ioc (1 : ℝ) 2)
    (hmin_ball : ∀ x ∈ ball θstar r₁, kuramotoEnergy G θstar ≤ kuramotoEnergy G x)
    (hloj_ball : ∀ x ∈ ball θstar r₁,
      μ * |kuramotoEnergy G x - kuramotoEnergy G θstar| ≤ ‖gradient (kuramotoEnergy G) x‖ ^ β)
    {γ : ℝ → EuclideanSpace ℝ V} (hsol : IsKuramotoSolution G θ₀ γ)
    {T : ℝ} (hT : 0 ≤ T) (hstay : ∀ s ∈ Icc 0 T, γ s ∈ ball θstar r₁) :
    let α : ℝ := β⁻¹
    let c : ℝ := μ ^ α
    ‖γ T - θ₀‖ ≤ ((1 - α) * c)⁻¹ *
      (kuramotoEnergy G θ₀ - kuramotoEnergy G θstar) ^ (1 - α) := by
  intro α c
  have hβ_pos : 0 < β := lt_trans zero_lt_one hβ.1
  have hα_pos : 0 < α := inv_pos.mpr hβ_pos
  have hα_lt : α < 1 := inv_lt_one_of_one_lt₀ hβ.1
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hμ α
  have h0_mem : θ₀ ∈ ball θstar r₁ := by
    rw [← (isKuramotoSolution_iff.mp hsol).1]
    exact hstay 0 ⟨le_rfl, hT⟩
  have hdiff0_nn : 0 ≤ kuramotoEnergy G θ₀ - kuramotoEnergy G θstar :=
    sub_nonneg.mpr (hmin_ball θ₀ h0_mem)
  by_cases hex_eq : ∃ s₀ ∈ Icc 0 T, kuramotoEnergy G (γ s₀) = kuramotoEnergy G θstar
  · obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := hex_eq
    have hloc : IsLocalMinimum (kuramotoEnergy G) (γ s₀) := by
      rw [isLocalMinimum_def, IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem]
      refine ⟨ball θstar r₁, isOpen_ball.mem_nhds (hstay s₀ hs₀_mem), fun x hx ↦ ?_⟩
      rw [hs₀_eq]
      exact hmin_ball x hx
    have hrhs0 : kuramotoRHS G (γ s₀) = 0 :=
      (isEquilibrium_iff_kuramotoRHS_eq_zero G (γ s₀)).mp hloc.isEquilibrium
    rw [eq_initial_of_isKuramotoSolution_of_rhs_eq_zero hsol hrhs0 T, sub_self, norm_zero]
    positivity
  · push Not at hex_eq
    let g : ℝ → ℝ := fun s ↦ kuramotoEnergy G (γ s) - kuramotoEnergy G θstar
    have hg_pos : ∀ s ∈ Icc 0 T, 0 < g s := fun s hs ↦
      lt_of_le_of_ne (sub_nonneg.mpr (hmin_ball (γ s) (hstay s hs)))
        (Ne.symm (sub_ne_zero.mpr (hex_eq s hs)))
    have hcurve : IsIntegralCurve γ (fun _ y ↦ -gradient (kuramotoEnergy G) y) := fun s ↦ by
      simpa [gradient_kuramotoEnergy_eq_neg_kuramotoRHS] using (isKuramotoSolution_iff.mp hsol).2 s
    have hγ_cont : Continuous γ :=
      continuous_iff_continuousAt.mpr fun s ↦ ((isKuramotoSolution_iff.mp hsol).2 s).continuousAt
    have hg_cont : Continuous g :=
      ((contDiff_kuramotoEnergy G).continuous.comp hγ_cont).sub continuous_const
    let ψ : ℝ → ℝ := fun s ↦ (g s) ^ (1 - α)
    let ψ' : ℝ → ℝ := fun s ↦ (1 - α) * (g s) ^ (-α) * (-‖kuramotoRHS G (γ s)‖ ^ 2)
    have hψ_deriv : ∀ s ∈ uIcc 0 T, HasDerivAt ψ (ψ' s) s := by
      rw [uIcc_of_le hT]
      intro s hs
      have hgd : HasDerivAt g (-‖kuramotoRHS G (γ s)‖ ^ 2) s := by
        have hd := hcurve.hasDerivAt_comp_neg_gradient
          ((hasGradientAt_kuramotoEnergy G (γ s)).differentiableAt)
        rw [gradient_kuramotoEnergy_eq_neg_kuramotoRHS, norm_neg] at hd
        simpa [g, Function.comp_def] using hd.sub_const (kuramotoEnergy G θstar)
      have hrp := (Real.hasDerivAt_rpow_const (p := 1 - α)
        (Or.inl (hg_pos s hs).ne')).comp s hgd
      have hexp : (1 - α) - 1 = -α := by ring
      rw [hexp] at hrp
      exact hrp
    have hψ'_cont : ContinuousOn ψ' (Icc 0 T) := by
      refine ((continuousOn_const.mul
        (hg_cont.continuousOn.rpow_const fun s hs ↦ Or.inl (hg_pos s hs).ne')).mul ?_)
      exact (((lipschitzWith_kuramotoRHS G).continuous.comp hγ_cont).norm.pow 2).neg.continuousOn
    have hψ_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv
      (hψ'_cont.intervalIntegrable_of_Icc hT)
    have hloj_rpow : ∀ s ∈ Icc 0 T, c * (g s) ^ α ≤ ‖kuramotoRHS G (γ s)‖ := fun s hs ↦ by
      have h1 := hloj_ball (γ s) (hstay s hs)
      rw [abs_of_pos (hg_pos s hs), gradient_kuramotoEnergy_eq_neg_kuramotoRHS, norm_neg] at h1
      have hpow := Real.rpow_le_rpow
        (mul_nonneg hμ.le (hg_pos s hs).le) h1 hα_pos.le
      rwa [Real.mul_rpow hμ.le (hg_pos s hs).le, ← Real.rpow_mul (norm_nonneg _),
        mul_inv_cancel₀ hβ_pos.ne', Real.rpow_one] at hpow
    have hpointwise : ∀ s ∈ Icc 0 T, ψ' s ≤ -((1 - α) * c * ‖kuramotoRHS G (γ s)‖) := by
      intro s hs
      have hgs_pos := hg_pos s hs
      have hinv : (g s) ^ α * (g s) ^ (-α) = 1 := by
        rw [← Real.rpow_add hgs_pos, add_neg_cancel, Real.rpow_zero]
      have hmul1 : c ≤ ‖kuramotoRHS G (γ s)‖ * (g s) ^ (-α) := by
        have h := mul_le_mul_of_nonneg_right (hloj_rpow s hs)
          (Real.rpow_nonneg hgs_pos.le (-α))
        rwa [mul_assoc, hinv, mul_one] at h
      have hmul2 : (1 - α) * c * ‖kuramotoRHS G (γ s)‖ ≤
          (1 - α) * (g s) ^ (-α) * ‖kuramotoRHS G (γ s)‖ ^ 2 := by
        have h := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hmul1 (norm_nonneg (kuramotoRHS G (γ s)))) h1α_pos.le
        linarith [show (1 - α) * (‖kuramotoRHS G (γ s)‖ * (g s) ^ (-α) * ‖kuramotoRHS G (γ s)‖) =
          (1 - α) * (g s) ^ (-α) * ‖kuramotoRHS G (γ s)‖ ^ 2 by ring,
          show (1 - α) * (c * ‖kuramotoRHS G (γ s)‖) =
            (1 - α) * c * ‖kuramotoRHS G (γ s)‖ by ring]
      dsimp only [ψ']
      linarith
    have hrhs_cont : Continuous (fun s ↦ kuramotoRHS G (γ s)) :=
      (lipschitzWith_kuramotoRHS G).continuous.comp hγ_cont
    have hint_mono := intervalIntegral.integral_mono_on hT
      (hψ'_cont.intervalIntegrable_of_Icc hT)
      ((hrhs_cont.norm.const_mul ((1 - α) * c)).neg.intervalIntegrable (μ := volume) 0 T)
      hpointwise
    simp only [Pi.neg_apply] at hint_mono
    rw [hψ_ftc, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul] at hint_mono
    have hγ_ftc : ∫ s in (0 : ℝ)..T, kuramotoRHS G (γ s) = γ T - θ₀ := by
      have hd : ∀ s ∈ uIcc 0 T, HasDerivAt γ (kuramotoRHS G (γ s)) s :=
        fun s _ ↦ (isKuramotoSolution_iff.mp hsol).2 s
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hrhs_cont.intervalIntegrable _ _),
        (isKuramotoSolution_iff.mp hsol).1]
    have hnorm_int : ‖γ T - θ₀‖ ≤ ∫ s in (0 : ℝ)..T, ‖kuramotoRHS G (γ s)‖ := by
      rw [← hγ_ftc]
      exact intervalIntegral.norm_integral_le_integral_norm hT
    have hψT_nn : 0 ≤ ψ T := Real.rpow_nonneg (hg_pos T ⟨hT, le_rfl⟩).le (1 - α)
    have hψ0_eq : ψ 0 = (kuramotoEnergy G θ₀ - kuramotoEnergy G θstar) ^ (1 - α) := by
      dsimp only [ψ, g]
      rw [(isKuramotoSolution_iff.mp hsol).1]
    have hprod_pos : 0 < (1 - α) * c := mul_pos h1α_pos hc_pos
    have hmul_le : (1 - α) * c * ‖γ T - θ₀‖ ≤
        (kuramotoEnergy G θ₀ - kuramotoEnergy G θstar) ^ (1 - α) := by
      have h1 : (1 - α) * c * ‖γ T - θ₀‖ ≤
          (1 - α) * c * ∫ s in (0 : ℝ)..T, ‖kuramotoRHS G (γ s)‖ :=
        mul_le_mul_of_nonneg_left hnorm_int hprod_pos.le
      linarith
    calc ‖γ T - θ₀‖
        = ((1 - α) * c)⁻¹ * ((1 - α) * c * ‖γ T - θ₀‖) := by
          rw [inv_mul_cancel_left₀ hprod_pos.ne']
      _ ≤ ((1 - α) * c)⁻¹ * (kuramotoEnergy G θ₀ - kuramotoEnergy G θstar) ^ (1 - α) :=
          mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hprod_pos.le)

/-- **Absil–Kurdyka Theorem for the Homogeneous Kuramoto Model**: a configuration `θ*` is Lyapunov
stable for the homogeneous Kuramoto ODE on `G` if and only if `θ*` is a local minimum of the
real-analytic energy function `kuramotoEnergy G`. -/
theorem isLyapunovStable_iff_isLocalMinimum (G : SimpleGraph V)
    (θstar : EuclideanSpace ℝ V) :
    IsLyapunovStable G θstar ↔ IsLocalMinimum (kuramotoEnergy G) θstar := by
  obtain ⟨U, hU, μ, hμ, β, hβ, hloj⟩ :=
    VariationalAnalysis.exists_lojasiewicz_gradient_ineq_of_analyticAt
      (analyticOnNhd_kuramotoEnergy G θstar (mem_univ θstar))
  obtain ⟨r_loj, hr_loj, hball_loj⟩ := Metric.mem_nhds_iff.mp hU
  have hβ_pos : 0 < β := lt_trans zero_lt_one hβ.1
  constructor
  · intro hstab
    obtain ⟨_, hlyap⟩ := isLyapunovStable_iff.mp hstab
    obtain ⟨δ, hδ, hstay⟩ := hlyap (r_loj / 2) (half_pos hr_loj)
    rw [isLocalMinimum_iff_norm]
    refine ⟨δ, hδ, fun θ₀ hθ₀ ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    let γ := ODE.globalSolution (kuramotoRHS G) (lipschitzWith_kuramotoRHS G) θ₀
    have hsol : IsKuramotoSolution G θ₀ γ := isKuramotoSolution_iff.mpr
      ⟨ODE.globalSolution_zero _ _ _, ODE.hasDerivAt_globalSolution _ _ _⟩
    obtain ⟨φ, hφ_closed, hφ_eq, hE_le⟩ :=
      exists_equilibrium_energy_le_of_stays_in_closedBall hsol fun t ht ↦
        mem_closedBall_iff_norm.mpr (hstay θ₀ hθ₀ γ hsol t ht).le
    have hφ_ball : φ ∈ ball θstar r_loj :=
      closedBall_subset_ball (half_lt_self hr_loj) hφ_closed
    have hgrad0 : gradient (kuramotoEnergy G) φ = 0 :=
      (isFOSP_iff G).mp ((isEquilibrium_iff_isFOSP G φ).mp hφ_eq)
    have hloj_φ := hloj φ (hball_loj hφ_ball)
    rw [hgrad0, norm_zero, Real.zero_rpow hβ_pos.ne'] at hloj_φ
    have habs0 : |kuramotoEnergy G φ - kuramotoEnergy G θstar| = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hloj_φ hμ) (abs_nonneg _)
    have hE_eq : kuramotoEnergy G φ = kuramotoEnergy G θstar :=
      sub_eq_zero.mp (abs_eq_zero.mp habs0)
    linarith
  · intro hmin
    have heq : IsEquilibrium G θstar := hmin.isEquilibrium
    obtain ⟨r₀, hr₀, hmin_r₀⟩ := isLocalMinimum_iff_norm.mp hmin
    let r₁ : ℝ := min r₀ r_loj
    have hr₁ : 0 < r₁ := lt_min hr₀ hr_loj
    have hmin_ball : ∀ x ∈ ball θstar r₁, kuramotoEnergy G θstar ≤ kuramotoEnergy G x :=
      fun x hx ↦ hmin_r₀ x ((mem_ball_iff_norm.mp hx).trans_le (min_le_left _ _))
    have hloj_ball : ∀ x ∈ ball θstar r₁,
        μ * |kuramotoEnergy G x - kuramotoEnergy G θstar| ≤ ‖gradient (kuramotoEnergy G) x‖ ^ β :=
      fun x hx ↦ hloj x (hball_loj (ball_subset_ball (min_le_right _ _) hx))
    let α : ℝ := β⁻¹
    have hα_lt : α < 1 := inv_lt_one_of_one_lt₀ hβ.1
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
    let c : ℝ := μ ^ α
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hμ α
    let C : ℝ := ((1 - α) * c)⁻¹
    have hC_pos : 0 < C := inv_pos.mpr (mul_pos h1α_pos hc_pos)
    rw [isLyapunovStable_iff]
    refine ⟨heq, fun ε hε ↦ ?_⟩
    let r : ℝ := min ε (r₁ / 2)
    have hr_pos : 0 < r := lt_min hε (half_pos hr₁)
    let η : ℝ := ((r / 3) / C) ^ ((1 - α)⁻¹)
    have hη_pos : 0 < η := Real.rpow_pos_of_pos (div_pos (by positivity) hC_pos) _
    obtain ⟨δ₀, hδ₀_pos, hE_cont⟩ :=
      Metric.continuousAt_iff.mp (contDiff_kuramotoEnergy G).continuous.continuousAt η hη_pos
    let δ : ℝ := min (min (r / 3) r₁) δ₀
    have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) hr₁) hδ₀_pos
    refine ⟨δ, hδ_pos, fun θ₀ hθ₀ γ hsol t ht ↦ ?_⟩
    have hθ₀_r3 : ‖θ₀ - θstar‖ < r / 3 :=
      hθ₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hθ₀_r1 : θ₀ ∈ ball θstar r₁ :=
      mem_ball_iff_norm.mpr (hθ₀.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hθ₀_δ₀ : dist θ₀ θstar < δ₀ := by
      rw [dist_eq_norm]
      exact hθ₀.trans_le (min_le_right _ _)
    have hE_lt_η : kuramotoEnergy G θ₀ - kuramotoEnergy G θstar < η := by
      have hd := hE_cont hθ₀_δ₀
      rw [Real.dist_eq] at hd
      exact (le_abs_self _).trans_lt hd
    have hC_bound : C * (kuramotoEnergy G θ₀ - kuramotoEnergy G θstar) ^ (1 - α) < r / 3 := by
      set d : ℝ := kuramotoEnergy G θ₀ - kuramotoEnergy G θstar
      have hd_nn : 0 ≤ d := sub_nonneg.mpr (hmin_ball θ₀ hθ₀_r1)
      rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
      · rw [← hd0, Real.zero_rpow h1α_pos.ne', mul_zero]
        positivity
      · have hrpow_lt : d ^ (1 - α) < η ^ (1 - α) :=
          Real.rpow_lt_rpow hd_nn hE_lt_η h1α_pos
        have hη_eval : η ^ (1 - α) = (r / 3) / C := by
          dsimp only [η]
          rw [← Real.rpow_mul (div_pos (by positivity) hC_pos).le,
            inv_mul_cancel₀ h1α_pos.ne', Real.rpow_one]
        rw [hη_eval] at hrpow_lt
        calc C * d ^ (1 - α) < C * ((r / 3) / C) := mul_lt_mul_of_pos_left hrpow_lt hC_pos
          _ = r / 3 := mul_div_cancel₀ (r / 3) hC_pos.ne'
    have hr_le_eps : r ≤ ε := min_le_left _ _
    suffices hlt_2r3 : ‖γ t - θstar‖ < 2 * r / 3 by linarith
    by_contra hge
    push Not at hge
    have hγ_norm_cont : Continuous (fun s ↦ ‖γ s - θstar‖) :=
      ((continuous_iff_continuousAt.mpr fun s ↦
        ((isKuramotoSolution_iff.mp hsol).2 s).continuousAt).sub continuous_const).norm
    let S : Set ℝ := Icc 0 t ∩ {s : ℝ | 2 * r / 3 ≤ ‖γ s - θstar‖}
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isClosed_le continuous_const hγ_norm_cont)
    have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hge⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let T : ℝ := sInf S
    have hT_mem : T ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have h0_not_mem : (0 : ℝ) ∉ S := by
      rintro ⟨_, h0_ge⟩
      change 2 * r / 3 ≤ ‖γ 0 - θstar‖ at h0_ge
      rw [(isKuramotoSolution_iff.mp hsol).1] at h0_ge
      linarith
    have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1.1 fun h0 ↦ h0_not_mem (h0 ▸ hT_mem)
    have hbefore : ∀ s ∈ Ico 0 T, ‖γ s - θstar‖ < 2 * r / 3 := by
      intro s hs
      by_contra hs_ge
      push Not at hs_ge
      have hs_mem : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hT_mem.1.2⟩, hs_ge⟩
      exact not_le_of_gt hs.2 (csInf_le hS_bdd hs_mem)
    have hT_le : ‖γ T - θstar‖ ≤ 2 * r / 3 := by
      have htend_seq : Tendsto (fun n : ℕ ↦ T - T / ((n : ℝ) + 2)) atTop (𝓝 T) := by
        have hdiv : Tendsto (fun n : ℕ ↦ T / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub hdiv
      refine le_of_tendsto ((hγ_norm_cont.tendsto T).comp htend_seq)
        (Filter.Eventually.of_forall fun n ↦ (hbefore _ ⟨?_, ?_⟩).le)
      · have h1 : T / ((n : ℝ) + 2) ≤ T :=
          div_le_self hT_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
      · have h2 : 0 < T / ((n : ℝ) + 2) :=
          div_pos hT_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
    have hstay_r1 : ∀ s ∈ Icc 0 T, γ s ∈ ball θstar r₁ := by
      intro s hs
      rw [mem_ball_iff_norm]
      have hs_2r3 : ‖γ s - θstar‖ ≤ 2 * r / 3 := by
        rcases eq_or_lt_of_le hs.2 with rfl | hlt_T
        · exact hT_le
        · exact (hbefore s ⟨hs.1, hlt_T⟩).le
      have hr_le : r ≤ r₁ / 2 := min_le_right _ _
      linarith
    have hdisp := norm_sub_le_lojasiewicz_profile_of_ball hμ hβ hmin_ball hloj_ball
      hsol hT_pos.le hstay_r1
    have htri : ‖γ T - θstar‖ ≤ ‖γ T - θ₀‖ + ‖θ₀ - θstar‖ := by
      simpa using norm_sub_le_norm_sub_add_norm_sub (γ T) θ₀ θstar
    have hT_ge : 2 * r / 3 ≤ ‖γ T - θstar‖ := hT_mem.2
    dsimp only [C, c, α] at hC_bound
    dsimp only at hdisp
    linarith [hT_ge, hθ₀_r3, hC_bound, hdisp, htri]

/-- Every Lyapunov stable equilibrium of the homogeneous Kuramoto ODE is a second-order stationary
point of `kuramotoEnergy G`. -/
theorem IsLyapunovStable.isSOSP {G : SimpleGraph V} {θstar : EuclideanSpace ℝ V}
    (h : IsLyapunovStable G θstar) :
    IsSOSP G θstar :=
  ((isLyapunovStable_iff_isLocalMinimum G θstar).mp h).isSOSP

/-- The inclusion of local minima into second-order stationary points is strict in general: on
`SimpleGraph.cycleGraph 4`, `θ* = (0, π/2, π, 3π/2)` is an SOSP but not a local minimum. -/
theorem isSOSP_and_not_isLocalMinimum_cycleGraph_four :
    let G : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4
    let θstar : EuclideanSpace ℝ (Fin 4) :=
      WithLp.toLp 2 ![0, Real.pi / 2, Real.pi, 3 * Real.pi / 2]
    IsSOSP G θstar ∧ ¬ IsLocalMinimum (kuramotoEnergy G) θstar := by
  intro G θstar
  rcases not_prop_second_order1_cycleGraph_four with ⟨_, heq, _, hnsd, hnot_stab⟩
  have hpsd : (kuramotoHessian G θstar).PosSemidef := by
    rwa [kuramotoJacobian_eq_neg_kuramotoHessian, neg_neg] at hnsd
  exact ⟨(isSOSP_iff_posSemidef G θstar).mpr ⟨heq, hpsd⟩,
    fun hmin ↦ hnot_stab ((isLyapunovStable_iff_isLocalMinimum G θstar).mpr hmin)⟩

end AbsilKurdyka

end Papers.arxiv_2511_12646
