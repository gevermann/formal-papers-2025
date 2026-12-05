module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Khandani, "A Study of Kirk's
   Asymptotic Contractions via Leader Contractions", arXiv:2507.05276,
   https://arxiv.org/abs/2507.05276. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2507_05276.BMetricCounterexample
public import Papers.arxiv_2507_05276.KirkLeader
public import Papers.arxiv_2507_05276.LeaderContractions
public import Papers.arxiv_2507_05276.RightUSCCounterexample

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic

/-!
# Extensions of Kirk's, Chen's, Arav et al.'s, and Reich–Zaslavski's Asymptotic Contractions

This module formalizes under standard Lean axioms the remaining theorems, corollaries, sharpness
counterexamples, and examples from Hassan Khandani, *A Study of Kirk's Asymptotic Contractions via
Leader Contractions* (`arXiv:2507.05276`):

1. **Unnumbered main theorem (`manuscript.tex:488–523`)**: on any nonempty complete metric space,
   every asymptotic Kirk contraction admits a unique common Picard orbit limit $z \in X$, which is
   the unique fixed point (and contractive fixed point) under any of: (i) `HasCompleteGraph`,
   (ii) existence of $n_* \ge 1$ with $\varphi_{n_*}(0) = 0$ and `UpperSemicontinuousWithinAt
   (φSeq nStar) (Set.Ici 0) 0` (in particular, `UpperSemicontinuousOn (φSeq nStar) (Set.Ici 0)`),
   or (iii) continuity of $T^{[m]}$ for some $m \ge 1$. Under `UpperSemicontinuousOn φ (Set.Ioi
   0)`, Picard iterates converge uniformly to $z$ on every bounded subset; right-upper
   semicontinuity alone is insufficient (`not_tendstoUniformlyOn_ball_gadgetShiftMap`), and
   completeness / $s = 1$ are required (`not_exists_tendsto_iterate_halfIocMap`,
   `bMetric_kirkLeader_counterexample`).
2. **Reich–Zaslavski theorem (`\label{thm:reich-zaslavski}`, `manuscript.tex:146–163`) and
   unnumbered corollary (`manuscript.tex:478–484`)**: full proof on a nonempty complete metric space
   assuming `UpperSemicontinuousOn φ (Set.Ioi 0)` (removing the bounded-orbit hypothesis when
   `[Nonempty X]`), together with a nonempty incomplete-space counterexample (`halfIocMap` on
   `Set.Ioc (0 : ℝ) 1`) and a complete right-USC counterexample (`gadgetShiftMap` on
   `GadgetSpace`).
3. **Kirk's, Chen's, and Arav et al.'s theorems (`\label{thm:kirk}`,
`manuscript.tex:127–144`)**: item 1 of `\label{thm:kirk}` specifies
   $\varphi_n(t) < t$ for every $n \in \mathbb{N}$ and $t > 0$ rather than $\varphi(t) < t$ on
   the uniform limit. Literally as written, `\label{thm:kirk}` holds already from $n = 1$ via
   Boyd–Wong's theorem (`kirk_theorem_continuous_phiOne`), and `\label{thm:chen}` and
   `\label{thm:arav}` likewise hold even without $\varphi(t) < t$ (`chen_theorem_of_phiSeq_lt`,
   `arav_theorem_of_phiSeq_lt`) because $T^{[n_*]}$ is already a Boyd–Wong contraction and $T$ is
   non-expansive. We formalize both those literal versions and the asymptotic versions assuming
   $\varphi(t) < t$ (`kirk_theorem_uniform`, `chen_theorem`, `arav_theorem`).
4. **Uniform orbit convergence (`\label{thm:uniformly}`, `manuscript.tex:405–423`) and Branch 2
   / incomplete sharpness counterexamples**:
   `IsAsymptoticKirkContraction.existsUnique_limit_and_tendstoUniformlyOn_bounded` proves
   uniform convergence to the common orbit limit on bounded sets without extra fixed-point or
   graph-completeness binders; `isAsymptoticKirkContraction_halfIocMap` shows failure of
   convergence on incomplete $(0, 1]$; and `main_theorem_branch2_rightUSC_counterexample` shows
   that Branch 2 of the unnumbered main theorem ($\varphi_{n_*}(0) = 0$ and $\varphi_{n_*}$ USC
   for one index $n_* \ge 1$) yields fixed-point existence and pointwise convergence, yet uniform
   convergence on bounded sets still fails when $\varphi$ is only right-upper semicontinuous.
5. **Jachymski–Jóźwik fixed-point-free example (`\label{ex:counter}`, `manuscript.tex:528–534`)**:
   explicit verification on $X = [0, 1]$ for $T(0) = 1$, $T(x) = x / 2$ ($x > 0$), with
   $\varphi_n(t) = t / 2 + 2^{-(n - 1)}$ ($n \ge 1$) and $\varphi(t) = t / 2$.

## Main declarations

- **Uniform orbit convergence**:
  `IsAsymptoticKirkContraction.existsUnique_limit_and_tendstoUniformlyOn_bounded`.
- **Unnumbered main theorem**:
  `IsAsymptoticKirkContraction.isFixedPt_of_upperSemicontinuousWithinAt_zero`,
  `IsAsymptoticKirkContraction.existsUnique_contractiveFixedPt_of_usc_zero`,
  `IsAsymptoticKirkContraction.isFixedPt_of_continuous_iterate`,
  `IsAsymptoticKirkContraction.existsUnique_contractiveFixedPt_of_continuous_iterate`,
  `IsAsymptoticKirkContraction.main_theorem_hasCompleteGraph`,
  `IsAsymptoticKirkContraction.main_theorem_upperSemicontinuous_phi_nStar`,
  `IsAsymptoticKirkContraction.main_theorem_continuous_iterate`,
  `IsAsymptoticKirkContraction.main_theorem_uniform_of_hasCompleteGraph`,
  `IsAsymptoticKirkContraction.main_theorem_uniform_of_upperSemicontinuous`,
  `IsAsymptoticKirkContraction.main_theorem_uniform_of_continuous_iterate`,
  `main_theorem_branch2_rightUSC_counterexample`.
- **Reich–Zaslavski theorem and corollary**:
  `reichZaslavski_complete_of_upperSemicontinuousOn`,
  `reichZaslavski_corollary_complete_of_upperSemicontinuousOn`,
  `reichZaslavski_incomplete_counterexample`, `reichZaslavski_rightUSC_counterexample`,
  `isAsymptoticKirkContraction_halfIocMap`.
- **Kirk's, Chen's, and Arav et al.'s theorems**:
  `kirk_theorem_continuous_phiOne`, `kirk_theorem_uniform`, `chen_theorem`,
  `chen_theorem_of_phiSeq_lt`, `arav_theorem`, `arav_theorem_of_phiSeq_lt`.
- **Jachymski–Jóźwik Example 4.1**: `jachymskiCounterMap`, `jachymskiCounterPhiSeq`,
  `jachymskiCounterPhi`, `isAsymptoticKirkContraction_jachymskiCounterMap`,
  `isLeaderContraction_jachymskiCounterMap`, `tendsto_iterate_jachymskiCounterMap`,
  `not_isFixedPt_jachymskiCounterMap`, `jachymski_example_summary`.

## Source correspondence

- `manuscript.tex` (`arXiv:2507.05276`):
  - `\label{thm:uniformly}` (lines 405–423):
    `IsAsymptoticKirkContraction.existsUnique_limit_and_tendstoUniformlyOn_bounded`.
  - `\label{thm:kirk}` (lines 127–136): `kirk_theorem_continuous_phiOne`, `kirk_theorem_uniform`.
  - `\label{thm:chen}` (lines 138–140): `chen_theorem`, `chen_theorem_of_phiSeq_lt`.
  - `\label{thm:arav}` (lines 142–144): `arav_theorem`, `arav_theorem_of_phiSeq_lt`.
  - `\label{thm:reich-zaslavski}` (lines 146–163) and unnumbered corollary (lines 478–484):
    `reichZaslavski_complete_of_upperSemicontinuousOn`,
    `reichZaslavski_corollary_complete_of_upperSemicontinuousOn`,
    `reichZaslavski_incomplete_counterexample`, `reichZaslavski_rightUSC_counterexample`,
    `isAsymptoticKirkContraction_halfIocMap`.
  - Unnumbered main theorem (lines 488–523):
    `IsAsymptoticKirkContraction.main_theorem_hasCompleteGraph`,
    `IsAsymptoticKirkContraction.main_theorem_upperSemicontinuous_phi_nStar`,
    `IsAsymptoticKirkContraction.main_theorem_continuous_iterate`,
    `IsAsymptoticKirkContraction.main_theorem_uniform_of_hasCompleteGraph`,
    `IsAsymptoticKirkContraction.main_theorem_uniform_of_upperSemicontinuous`,
    `IsAsymptoticKirkContraction.main_theorem_uniform_of_continuous_iterate`,
    `main_theorem_branch2_rightUSC_counterexample`.
  - `\label{ex:counter}` (lines 528–534): `jachymskiCounterMap`,
    `isAsymptoticKirkContraction_jachymskiCounterMap`,
    `isLeaderContraction_jachymskiCounterMap`, `tendsto_iterate_jachymskiCounterMap`,
    `not_isFixedPt_jachymskiCounterMap`, `jachymski_example_summary`.

## Formalization Notes

- In `\label{thm:reich-zaslavski}` (`manuscript.tex:146–163`), line 147 omits completeness of
  $(X, \Delta)$, and both `\label{thm:reich-zaslavski}` and its unnumbered corollary
  (`manuscript.tex:478–484`) omit two-sided upper semicontinuity of $\varphi$ on $(0, \infty)$
  (lines 479–480 explicitly treat right-upper semicontinuity as sufficient). Incompleteness
  invalidates convergence (`reichZaslavski_incomplete_counterexample` and
  `isAsymptoticKirkContraction_halfIocMap` via `halfIocMap` on $(0, 1]$), and right-upper
  semicontinuity alone invalidates uniform convergence on bounded sets
  (`reichZaslavski_rightUSC_counterexample` via `gadgetShiftMap` on `GadgetSpace`). Assuming
  `[CompleteSpace X]` and `UpperSemicontinuousOn φ (Set.Ioi 0)` restores all conclusions while
  dropping the bounded-orbit hypothesis
  (`reichZaslavski_corollary_complete_of_upperSemicontinuousOn`).
- In the unnumbered main theorem (`manuscript.tex:488–523`), $b$-metric spaces with $s > 1$ admit
  complete counterexamples with closed graph (`bMetric_kirkLeader_counterexample`), and uniform
  convergence on bounded subsets (line 522) fails under right-upper semicontinuity of $\varphi$
  alone—even under Branch 2 (`\varphi_{n_*}(0) = 0` and `\varphi_{n_*}` USC)—witnessed by
  `not_tendstoUniformlyOn_ball_gadgetShiftMap` and
  `main_theorem_branch2_rightUSC_counterexample`, requiring `UpperSemicontinuousOn φ (Set.Ioi 0)`
  on a metric space.
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace Papers.arxiv_2507_05276

/-! ### Unnumbered Main Theorem: Fixed-Point Existence and Uniform Convergence -/

section MainTheorem

variable {X : Type*} [MetricSpace X]

private lemma isFixedPt_iterate_of_usc_zero {φSeq : ℕ → ℝ → ℝ} {T : X → X}
    (hbound : ∀ n : ℕ, 1 ≤ n → ∀ x y : X, dist (T^[n] x) (T^[n] y) ≤ φSeq n (dist x y))
    {x₀ z : X} (hz : Tendsto (fun n ↦ T^[n] x₀) atTop (nhds z))
    {nStar : ℕ} (hnStar : 1 ≤ nStar) (hzero : φSeq nStar 0 = 0)
    (husc0 : UpperSemicontinuousWithinAt (φSeq nStar) (Set.Ici 0) 0) :
    IsFixedPt (T^[nStar]) z := by
  have hshift : Tendsto (fun n ↦ T^[n + nStar] x₀) atTop (nhds z) :=
    (tendsto_add_atTop_iff_nat nStar).mpr hz
  have hbound_z : Tendsto (fun n ↦ T^[n + nStar] x₀) atTop (nhds (T^[nStar] z)) := by
    rw [Metric.tendsto_atTop] at hz ⊢
    intro ε hε
    have hε' : φSeq nStar 0 < ε := hzero.symm ▸ hε
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.mem_nhdsWithin_iff.mp (husc0 ε hε')
    obtain ⟨N, hN⟩ := hz δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdxz : dist (T^[n] x₀) z < δ := hN n hn
    have hphi : φSeq nStar (dist (T^[n] x₀) z) < ε := by
      refine hδ_lt ⟨?_, dist_nonneg⟩
      simpa [Real.dist_eq, abs_of_nonneg (dist_nonneg (x := T^[n] x₀) (y := z))] using hdxz
    have hstep : dist (T^[n + nStar] x₀) (T^[nStar] z) ≤ φSeq nStar (dist (T^[n] x₀) z) := by
      rw [Nat.add_comm n nStar, iterate_add_apply]
      exact hbound nStar hnStar (T^[n] x₀) z
    exact hstep.trans_lt hphi
  exact tendsto_nhds_unique hbound_z hshift

private lemma isFixedPt_iterate_of_continuous {T : X → X} {x₀ z : X}
    (hz : Tendsto (fun n ↦ T^[n] x₀) atTop (nhds z)) {m : ℕ}
    (hcont : Continuous (T^[m])) : IsFixedPt (T^[m]) z := by
  have hshift : Tendsto (fun n ↦ T^[n + m] x₀) atTop (nhds z) :=
    (tendsto_add_atTop_iff_nat m).mpr hz
  have hcomp : Tendsto (fun n ↦ T^[n + m] x₀) atTop (nhds (T^[m] z)) := by
    have hfun : (fun n ↦ T^[n + m] x₀) = fun n ↦ T^[m] (T^[n] x₀) := by
      ext n
      rw [Nat.add_comm n m, iterate_add_apply]
    rw [hfun]
    exact (hcont.tendsto z).comp hz
  exact tendsto_nhds_unique hcomp hshift

private lemma tendsto_mul_atTop_right' {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun k : ℕ ↦ k * m) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ le_trans hk (Nat.le_mul_of_pos_right k hm)⟩

private lemma isFixedPt_of_isFixedPt_iterate_of_tendsto_zero {T : X → X} {z : X} {m : ℕ}
    (hm : 1 ≤ m) (hfix_iter : IsFixedPt (T^[m]) z)
    (htend : Tendsto (fun n ↦ dist (T^[n] (T z)) (T^[n] z)) atTop (nhds 0)) :
    IsFixedPt T z := by
  have hcomm : IsFixedPt (T^[m]) (T z) := by
    change T^[m] (T z) = T z
    rw [← iterate_succ_apply T m z, iterate_succ_apply' T m z, hfix_iter.eq]
  have htend_sub : Tendsto (fun k ↦ dist (T^[k * m] (T z)) (T^[k * m] z)) atTop (nhds 0) :=
    htend.comp (tendsto_mul_atTop_right' hm)
  have hconst : (fun k ↦ dist (T^[k * m] (T z)) (T^[k * m] z)) = fun _ ↦ dist (T z) z := by
    ext k
    have h1 : T^[k * m] (T z) = T z := by rw [Nat.mul_comm k m, iterate_mul]; exact hcomm.iterate k
    have h2 : T^[k * m] z = z := by rw [Nat.mul_comm k m, iterate_mul]; exact hfix_iter.iterate k
    rw [h1, h2]
  rw [hconst] at htend_sub
  exact dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds htend_sub)

private lemma exists_eventually_mapsTo_ball_limit
    {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction dist φSeq φ T)
    (husc : UpperSemicontinuousOn φ (Set.Ioi 0)) {z : X}
    (hz : ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (nhds z)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ m ≥ M, ∀ y : X, dist y z < ρ → dist (T^[m] y) z < ρ := by
  have husc_Icc : UpperSemicontinuousOn φ (Set.Icc (ρ / 2) ρ) :=
    husc.mono fun t ht ↦ lt_of_lt_of_le (half_pos hρ) ht.1
  obtain ⟨c, hc_pos, hc_gap⟩ := exists_pos_le_sub_Icc_of_pos_of_upperSemicontinuousOn
    (half_pos hρ) (by linarith) (fun t ht ↦ hT.phi_lt ht) husc_Icc
  let η : ℝ := min (c / 2) (ρ / 4)
  have hη : 0 < η := lt_min (half_pos hc_pos) (by positivity)
  obtain ⟨N₁, hN₁⟩ := hT.tendstoUniformlyOnIcc ρ hρ (η / 2) (half_pos hη)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hz z) (η / 2) (half_pos hη)
  refine ⟨max (max N₁ N₂) 1, le_max_right _ _, fun m hm y hy ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_right _ 1).trans hm
  have hm_z : dist (T^[m] z) z < η / 2 :=
    hN₂ m (((le_max_right N₁ N₂).trans (le_max_left _ 1)).trans hm)
  by_cases hyz : y = z
  · subst hyz
    have hη_le : η ≤ ρ / 4 := min_le_right _ _
    linarith
  · have hpos : 0 < dist y z := dist_pos.mpr hyz
    have htri := dist_triangle (T^[m] y) (T^[m] z) z
    have hiter := hT.dist_iterate_le hm1 y z
    have hunif := (abs_lt.mp (hN₁ m (((le_max_left N₁ N₂).trans (le_max_left _ 1)).trans hm)
      (dist y z) ⟨hpos.le, hy.le⟩)).2
    rcases lt_or_ge (dist y z) (ρ / 2) with hsmall | hlarge
    · have hphi := hT.phi_lt hpos
      have hη_le : η ≤ ρ / 4 := min_le_right _ _
      linarith
    · have hgap := hc_gap (dist y z) ⟨hlarge, hy.le⟩
      have hη_le : η ≤ c / 2 := min_le_left _ _
      linarith

/-- **Uniform Orbit Convergence to the Unique Limit (`\label{thm:uniformly}`,
`manuscript.tex:405–423`)**: on any nonempty complete metric space, every asymptotic Kirk
contraction with `UpperSemicontinuousOn φ (Set.Ioi 0)` has a unique common orbit limit $z \in X$
(even without assuming $Tz = z$), and $T^{[n]} x \to z$ uniformly on every bounded subset
$E \subseteq X$. -/
theorem IsAsymptoticKirkContraction.existsUnique_limit_and_tendstoUniformlyOn_bounded
    [CompleteSpace X] [Nonempty X] {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction dist φSeq φ T)
    (husc : UpperSemicontinuousOn φ (Set.Ioi 0)) :
    ∃! z : X, (∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (nhds z)) ∧
      ∀ E : Set X, Bornology.IsBounded E →
        TendstoUniformlyOn (fun n x ↦ T^[n] x) (fun _ ↦ z) atTop E := by
  obtain ⟨z, hz, huniq⟩ := hT.existsUnique_limit_iterate
  refine ⟨z, ⟨hz, fun E hE ↦ ?_⟩, fun w hw ↦ huniq w hw.1⟩
  obtain ⟨K, hK, hsub⟩ := hE.subset_ball_lt 0 z
  refine ((Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_).mono hsub)
  rw [Filter.eventually_atTop]
  let ε₀ : ℝ := min ε K
  have hε₀ : 0 < ε₀ := lt_min hε hK
  obtain ⟨M_eps, hM_eps1, hM_eps⟩ := exists_eventually_mapsTo_ball_limit hT husc hz (half_pos hε₀)
  have husc_Icc : UpperSemicontinuousOn φ (Set.Icc (ε₀ / 2) K) :=
    husc.mono fun t ht ↦ lt_of_lt_of_le (half_pos hε₀) ht.1
  obtain ⟨c, hc_pos, hc_gap⟩ := exists_pos_le_sub_Icc_of_pos_of_upperSemicontinuousOn
    (half_pos hε₀) (by linarith [min_le_right ε K]) (fun t ht ↦ hT.phi_lt ht) husc_Icc
  let η : ℝ := min (c / 2) (ε₀ / 4)
  have hη : 0 < η := lt_min (half_pos hc_pos) (by positivity)
  obtain ⟨m₁, hm₁⟩ := hT.tendstoUniformlyOnIcc K hK (η / 2) (half_pos hη)
  obtain ⟨m₂, hm₂⟩ := Metric.tendsto_atTop.mp (hz z) (η / 2) (half_pos hη)
  let s : ℕ := max (max m₁ m₂) 1
  have hs1 : 1 ≤ s := le_max_right _ _
  have hs_step : ∀ y : X, dist y z < K →
      dist (T^[s] y) z < K ∧
        (ε₀ / 2 ≤ dist y z → dist (T^[s] y) z ≤ dist y z - η / 2) := fun y hyK ↦ by
    have hsz : dist (T^[s] z) z < η / 2 := hm₂ s ((le_max_right m₁ m₂).trans (le_max_left _ 1))
    by_cases hyz : y = z
    · subst hyz
      refine ⟨hsz.trans_le ?_, fun hge ↦ absurd (dist_self y ▸ hge) (not_le.mpr (half_pos hε₀))⟩
      have hη_le : η ≤ ε₀ / 4 := min_le_right _ _
      have hε₀_le : ε₀ ≤ K := min_le_right ε K
      linarith
    · have hpos : 0 < dist y z := dist_pos.mpr hyz
      have htri := dist_triangle (T^[s] y) (T^[s] z) z
      have hiter := hT.dist_iterate_le hs1 y z
      have hunif := (abs_lt.mp (hm₁ s ((le_max_left m₁ m₂).trans (le_max_left _ 1))
        (dist y z) ⟨hpos.le, hyK.le⟩)).2
      have h_ge : ε₀ / 2 ≤ dist y z → dist (T^[s] y) z ≤ dist y z - η / 2 := fun hy_ge ↦ by
        have hgap := hc_gap (dist y z) ⟨hy_ge, hyK.le⟩
        have hη_le : η ≤ c / 2 := min_le_left _ _
        linarith
      have h_lt_K : dist (T^[s] y) z < K := by
        rcases lt_or_ge (dist y z) (ε₀ / 2) with hlt | hge
        · have hphi := hT.phi_lt hpos
          have hη_le : η ≤ ε₀ / 4 := min_le_right _ _
          have hε₀_le : ε₀ ≤ K := min_le_right ε K
          linarith
        · linarith [h_ge hge]
      exact ⟨h_lt_K, h_ge⟩
  obtain ⟨p, hp⟩ := exists_nat_gt (K / (η / 2))
  refine ⟨M_eps + p * s, fun n hn x hx ↦ ?_⟩
  rw [Metric.mem_ball] at hx
  have hstep_K : ∀ k : ℕ, dist (T^[k * s] x) z < K := fun k ↦ by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (k * s) s, iterate_add_apply]
      exact (hs_step _ ih).1
  have hex_k₀ : ∃ k ≤ p, dist (T^[k * s] x) z < ε₀ / 2 := by
    by_contra hnone
    push Not at hnone
    have hdrop : ∀ k : ℕ, k ≤ p → dist (T^[k * s] x) z ≤ K - (k : ℝ) * (η / 2) := fun k ↦ by
      induction k with
      | zero => intro _; simpa using hx.le
      | succ k ih =>
        intro hk_le
        have hprev := ih (Nat.le_of_succ_le hk_le)
        have hge : ε₀ / 2 ≤ dist (T^[k * s] x) z := hnone k (Nat.le_of_succ_le hk_le)
        have hstep := (hs_step _ (hstep_K k)).2 hge
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (k * s) s, iterate_add_apply]
        push_cast
        linarith
    linarith [hdrop p le_rfl, (div_lt_iff₀ (half_pos hη)).mp hp,
      dist_nonneg (x := T^[p * s] x) (y := z)]
  obtain ⟨k₀, hk₀_le, hk₀_lt⟩ := hex_k₀
  have hks_le : k₀ * s ≤ p * s := Nat.mul_le_mul_right s hk₀_le
  have hks_le_n : k₀ * s ≤ n := hks_le.trans ((Nat.le_add_left (p * s) M_eps).trans hn)
  have hge_M : M_eps ≤ n - k₀ * s :=
    Nat.le_sub_of_add_le ((Nat.add_le_add_left hks_le M_eps).trans hn)
  have heq : n = (n - k₀ * s) + k₀ * s := (Nat.sub_add_cancel hks_le_n).symm
  have hfinal := hM_eps (n - k₀ * s) hge_M (T^[k₀ * s] x) hk₀_lt
  rw [← iterate_add_apply, ← heq] at hfinal
  rw [dist_comm]
  exact hfinal.trans (by linarith [min_le_left ε K])

/-- If $T$ is an asymptotic Kirk contraction on a metric space, a Picard sequence $T^{[n]} x_0$
converges to $z$, and there exists $n_* \ge 1$ with $\varphi_{n_*}(0) = 0$ and
$\varphi_{n_*}$ right-upper semicontinuous at $0$ within $[0, \infty)$, then $z$ is a fixed point
of $T$. -/
theorem IsAsymptoticKirkContraction.isFixedPt_of_upperSemicontinuousWithinAt_zero
    {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction dist φSeq φ T) {x₀ z : X}
    (hz : Tendsto (fun n ↦ T^[n] x₀) atTop (nhds z))
    {nStar : ℕ} (hnStar : 1 ≤ nStar) (hzero : φSeq nStar 0 = 0)
    (husc0 : UpperSemicontinuousWithinAt (φSeq nStar) (Set.Ici 0) 0) :
    IsFixedPt T z :=
  isFixedPt_of_isFixedPt_iterate_of_tendsto_zero hnStar
    (isFixedPt_iterate_of_usc_zero (fun _ hn x y ↦ hT.dist_iterate_le hn x y) hz hnStar hzero
      husc0)
    (hT.tendsto_dist_iterate_zero BMetric.isBMetric_dist (T z) z)

/-- On a nonempty complete metric space, if $T$ is an asymptotic Kirk contraction and there exists
$n_* \ge 1$ with $\varphi_{n_*}(0) = 0$ and $\varphi_{n_*}$ right-upper semicontinuous at $0$
within $[0, \infty)$, then $T$ admits a unique contractive fixed point. -/
theorem IsAsymptoticKirkContraction.existsUnique_contractiveFixedPt_of_usc_zero
    [CompleteSpace X] [Nonempty X] {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction dist φSeq φ T)
    {nStar : ℕ} (hnStar : 1 ≤ nStar) (hzero : φSeq nStar 0 = 0)
    (husc0 : UpperSemicontinuousWithinAt (φSeq nStar) (Set.Ici 0) 0) :
    ∃! z : X, IsContractiveFixedPt dist T z := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨z, hz, _⟩ := hT.existsUnique_limit_iterate
  have hfix : IsFixedPt T z :=
    hT.isFixedPt_of_upperSemicontinuousWithinAt_zero (hz x₀) hnStar hzero husc0
  have hcfp : IsContractiveFixedPt dist T z := isContractiveFixedPt_dist_iff.mpr ⟨hfix, hz⟩
  exact ⟨z, hcfp, fun w hw ↦ hw.unique BMetric.isBMetric_dist hcfp⟩

/-- If $T$ is an asymptotic Kirk contraction on a metric space, a Picard sequence $T^{[n]} x_0$
converges to $z$, and $T^{[m]}$ is continuous for some $m \ge 1$, then $z$ is a fixed point
of $T$. -/
theorem IsAsymptoticKirkContraction.isFixedPt_of_continuous_iterate
    {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction dist φSeq φ T) {x₀ z : X}
    (hz : Tendsto (fun n ↦ T^[n] x₀) atTop (nhds z))
    {m : ℕ} (hm : 1 ≤ m) (hcont : Continuous (T^[m])) :
    IsFixedPt T z :=
  isFixedPt_of_isFixedPt_iterate_of_tendsto_zero hm (isFixedPt_iterate_of_continuous hz hcont)
    (hT.tendsto_dist_iterate_zero BMetric.isBMetric_dist (T z) z)

/-- On a nonempty complete metric space, if $T$ is an asymptotic Kirk contraction and $T^{[m]}$ is
continuous for some $m \ge 1$, then $T$ admits a unique contractive fixed point. -/
theorem IsAsymptoticKirkContraction.existsUnique_contractiveFixedPt_of_continuous_iterate
    [CompleteSpace X] [Nonempty X] {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction dist φSeq φ T) {m : ℕ} (hm : 1 ≤ m)
    (hcont : Continuous (T^[m])) :
    ∃! z : X, IsContractiveFixedPt dist T z := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨z, hz, _⟩ := hT.existsUnique_limit_iterate
  have hfix : IsFixedPt T z := hT.isFixedPt_of_continuous_iterate (hz x₀) hm hcont
  have hcfp : IsContractiveFixedPt dist T z := isContractiveFixedPt_dist_iff.mpr ⟨hfix, hz⟩
  exact ⟨z, hcfp, fun w hw ↦ hw.unique BMetric.isBMetric_dist hcfp⟩

/-- **Unnumbered Main Theorem, Case (1) (`manuscript.tex:488–508`)**: on any nonempty metric space,
every asymptotic Kirk contraction with a complete graph admits a unique contractive fixed point $z$,
which is also the unique fixed point of $T$. -/
theorem IsAsymptoticKirkContraction.main_theorem_hasCompleteGraph [Nonempty X]
    {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction dist φSeq φ T) (hG : HasCompleteGraph dist T) :
    ∃! z : X, IsFixedPt T z ∧ ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (nhds z) := by
  obtain ⟨z, hz, huniq⟩ := hT.existsUnique_contractiveFixedPt_of_hasCompleteGraph hG
  refine ⟨z, isContractiveFixedPt_dist_iff.mp hz, fun w hw ↦ ?_⟩
  exact huniq w (isContractiveFixedPt_dist_iff.mpr hw)

/-- **Unnumbered Main Theorem, Case (2) (`manuscript.tex:488–519`)**: on a nonempty complete metric
space, every asymptotic Kirk contraction for which some $\varphi_{n_*}$ ($n_* \ge 1$) is upper
semicontinuous on $[0, \infty)$ with $\varphi_{n_*}(0) = 0$ admits a unique fixed point $z$ to
which every Picard sequence converges. -/
theorem IsAsymptoticKirkContraction.main_theorem_upperSemicontinuous_phi_nStar
    [CompleteSpace X] [Nonempty X] {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction dist φSeq φ T)
    {nStar : ℕ} (hnStar : 1 ≤ nStar) (hzero : φSeq nStar 0 = 0)
    (husc : UpperSemicontinuousOn (φSeq nStar) (Set.Ici 0)) :
    ∃! z : X, IsFixedPt T z ∧ ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (nhds z) := by
  obtain ⟨z, hz, huniq⟩ :=
    hT.existsUnique_contractiveFixedPt_of_usc_zero hnStar hzero (husc 0 le_rfl)
  refine ⟨z, isContractiveFixedPt_dist_iff.mp hz, fun w hw ↦ ?_⟩
  exact huniq w (isContractiveFixedPt_dist_iff.mpr hw)

/-- **Unnumbered Main Theorem, Case (3) (`manuscript.tex:488–520`)**: on a nonempty complete metric
space, every asymptotic Kirk contraction for which $T^{[m]}$ is continuous for some $m \ge 1$ admits
a unique fixed point $z$ to which every Picard sequence converges. -/
theorem IsAsymptoticKirkContraction.main_theorem_continuous_iterate
    [CompleteSpace X] [Nonempty X] {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction dist φSeq φ T) {m : ℕ} (hm : 1 ≤ m)
    (hcont : Continuous (T^[m])) :
    ∃! z : X, IsFixedPt T z ∧ ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (nhds z) := by
  obtain ⟨z, hz, huniq⟩ := hT.existsUnique_contractiveFixedPt_of_continuous_iterate hm hcont
  refine ⟨z, isContractiveFixedPt_dist_iff.mp hz, fun w hw ↦ ?_⟩
  exact huniq w (isContractiveFixedPt_dist_iff.mpr hw)

/-- **Unnumbered Main Theorem with Uniform Convergence, Case (1)**: on any nonempty metric space,
adding `UpperSemicontinuousOn φ (Set.Ioi 0)` gives uniform convergence on every bounded subset of
$X$. -/
theorem IsAsymptoticKirkContraction.main_theorem_uniform_of_hasCompleteGraph [Nonempty X]
    {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction dist φSeq φ T) (hG : HasCompleteGraph dist T)
    (husc : UpperSemicontinuousOn φ (Set.Ioi 0)) :
    ∃! z : X, IsFixedPt T z ∧ (∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (nhds z)) ∧
      ∀ E : Set X, Bornology.IsBounded E →
        TendstoUniformlyOn (fun n x ↦ T^[n] x) (fun _ ↦ z) atTop E := by
  obtain ⟨z, ⟨hfix, hpt⟩, huniq⟩ := hT.main_theorem_hasCompleteGraph hG
  refine ⟨z, ⟨hfix, hpt, fun _ hE ↦
      hT.tendstoUniformlyOn_bounded_of_upperSemicontinuousOn husc hfix hE⟩,
    fun w hw ↦ huniq w ⟨hw.1, hw.2.1⟩⟩

/-- **Unnumbered Main Theorem with Uniform Convergence, Case (2)**: assuming $\varphi_{n_*}(0) = 0$
with $\varphi_{n_*}$ upper semicontinuous on $[0, \infty)$ ($n_* \ge 1$) and $\varphi$ upper
semicontinuous on $(0, \infty)$. -/
theorem IsAsymptoticKirkContraction.main_theorem_uniform_of_upperSemicontinuous
    [CompleteSpace X] [Nonempty X] {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction dist φSeq φ T)
    {nStar : ℕ} (hnStar : 1 ≤ nStar) (hzero : φSeq nStar 0 = 0)
    (husc_nStar : UpperSemicontinuousOn (φSeq nStar) (Set.Ici 0))
    (husc : UpperSemicontinuousOn φ (Set.Ioi 0)) :
    ∃! z : X, IsFixedPt T z ∧ (∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (nhds z)) ∧
      ∀ E : Set X, Bornology.IsBounded E →
        TendstoUniformlyOn (fun n x ↦ T^[n] x) (fun _ ↦ z) atTop E := by
  obtain ⟨z, ⟨hfix, hpt⟩, huniq⟩ :=
    hT.main_theorem_upperSemicontinuous_phi_nStar hnStar hzero husc_nStar
  refine ⟨z, ⟨hfix, hpt, fun _ hE ↦
      hT.tendstoUniformlyOn_bounded_of_upperSemicontinuousOn husc hfix hE⟩,
    fun w hw ↦ huniq w ⟨hw.1, hw.2.1⟩⟩

/-- **Unnumbered Main Theorem with Uniform Convergence, Case (3)**: assuming $T^{[m]}$ continuous
for some $m \ge 1$ and $\varphi$ upper semicontinuous on $(0, \infty)$. -/
theorem IsAsymptoticKirkContraction.main_theorem_uniform_of_continuous_iterate
    [CompleteSpace X] [Nonempty X] {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction dist φSeq φ T) {m : ℕ} (hm : 1 ≤ m)
    (hcont : Continuous (T^[m])) (husc : UpperSemicontinuousOn φ (Set.Ioi 0)) :
    ∃! z : X, IsFixedPt T z ∧ (∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (nhds z)) ∧
      ∀ E : Set X, Bornology.IsBounded E →
        TendstoUniformlyOn (fun n x ↦ T^[n] x) (fun _ ↦ z) atTop E := by
  obtain ⟨z, ⟨hfix, hpt⟩, huniq⟩ := hT.main_theorem_continuous_iterate hm hcont
  refine ⟨z, ⟨hfix, hpt, fun _ hE ↦
      hT.tendstoUniformlyOn_bounded_of_upperSemicontinuousOn husc hfix hE⟩,
    fun w hw ↦ huniq w ⟨hw.1, hw.2.1⟩⟩

/-- Control sequence for the Branch 2 sharpness counterexample to uniform convergence:
$\varphi_1(t) = 3 \max(t, 0)$ (continuous with $\varphi_1(0) = 0$) and $\varphi_n =
\mathrm{rightUSCPhi}$ for $n \ge 2$. -/
noncomputable def rightUSCPhiSeqBranch2 (n : ℕ) (t : ℝ) : ℝ :=
  if n ≤ 1 then 3 * max t 0 else rightUSCPhi t

/-- Definitional unfolding of `rightUSCPhiSeqBranch2`. -/
lemma rightUSCPhiSeqBranch2_def (n : ℕ) (t : ℝ) :
    rightUSCPhiSeqBranch2 n t = if n ≤ 1 then 3 * max t 0 else rightUSCPhi t := rfl

/-- **Sharpness Counterexample to Uniform Convergence Under Branch 2 and Right-USC $\varphi$
(`manuscript.tex:501, 522`)**: on the complete bounded metric space `GadgetSpace`, `gadgetShiftMap`
satisfies `IsAsymptoticKirkContraction` with respect to `rightUSCPhiSeqBranch2` and
`rightUSCPhi`, together with Branch 2 ($\varphi_1(0) = 0$ and $\varphi_1$ upper semicontinuous on
$[0, \infty)$), admits `GadgetSpace.base` as its unique fixed point and common Picard limit, yet
fails uniform convergence on `Metric.ball GadgetSpace.base 1` because `rightUSCPhi` is only
right-upper semicontinuous. -/
theorem main_theorem_branch2_rightUSC_counterexample :
    IsAsymptoticKirkContraction dist rightUSCPhiSeqBranch2 rightUSCPhi gadgetShiftMap ∧
      rightUSCPhiSeqBranch2 1 0 = 0 ∧
      UpperSemicontinuousOn (rightUSCPhiSeqBranch2 1) (Set.Ici 0) ∧
      IsFixedPt gadgetShiftMap .base ∧
      (∀ p : GadgetSpace, Tendsto (fun n ↦ gadgetShiftMap^[n] p) atTop (nhds GadgetSpace.base)) ∧
      ¬ TendstoUniformlyOn (fun n x ↦ gadgetShiftMap^[n] x)
        (fun _ ↦ GadgetSpace.base) atTop (Metric.ball GadgetSpace.base 1) := by
  have hkirk :
      IsAsymptoticKirkContraction dist rightUSCPhiSeqBranch2 rightUSCPhi gadgetShiftMap := by
    refine ⟨fun t _ ↦ rightUSCPhi_nonneg t, fun n _ t ht ↦ ?_,
      fun _ ht ↦ rightUSCPhi_pos_and_lt ht, isRightUSCOn_rightUSCPhi_Ioi,
      fun b _ ε hε ↦ ⟨2, fun n hn t _ ↦ ?_⟩, fun n hn p q ↦ ?_⟩
    · rw [rightUSCPhiSeqBranch2_def]
      split_ifs
      · positivity
      · exact rightUSCPhi_nonneg t
    · have hgt : ¬ (n ≤ 1) := by omega
      rw [rightUSCPhiSeqBranch2_def, ite_eq_right hgt, sub_self, abs_zero]
      exact hε
    · rw [rightUSCPhiSeqBranch2_def]
      split_ifs with hle1
      · have hn1 : n = 1 := by omega
        subst hn1
        simp only [iterate_one]
        by_cases hpq : p = q
        · subst hpq; simp
        · rw [max_eq_left dist_nonneg]
          have hlow : 3 / 4 ≤ dist p q := three_fourths_le_dist_gadgetSpace_of_ne hpq
          have hupp : dist (gadgetShiftMap p) (gadgetShiftMap q) < 2 := by
            by_cases hTp : gadgetShiftMap p = gadgetShiftMap q
            · simp [hTp]
            · rw [dist_eq_gadgetDist, gadgetDist_def, ite_eq_right hTp]
              linarith [gadgetWeight_lt_one (gadgetShiftMap p),
                gadgetWeight_lt_one (gadgetShiftMap q)]
          linarith
      · exact dist_iterate_gadgetShiftMap_le_rightUSCPhi hn p q
  have husc1 : UpperSemicontinuousOn (rightUSCPhiSeqBranch2 1) (Set.Ici 0) := by
    have hcont : Continuous (rightUSCPhiSeqBranch2 1) := by
      have hfn : rightUSCPhiSeqBranch2 1 = fun t : ℝ ↦ 3 * max t 0 := by
        ext t; simp [rightUSCPhiSeqBranch2_def]
      rw [hfn]; fun_prop
    exact hcont.continuousOn.upperSemicontinuousOn
  refine ⟨hkirk, by simp [rightUSCPhiSeqBranch2_def], husc1, isFixedPt_gadgetShiftMap_base,
    tendsto_iterate_gadgetShiftMap, not_tendstoUniformlyOn_ball_gadgetShiftMap⟩

end MainTheorem

/-! ### Reich–Zaslavski Theorem and Unnumbered Corollary -/

section ReichZaslavski

variable {X : Type*} [MetricSpace X]

private lemma isLeaderContraction_of_subseq_unif_of_upperSemicontinuousOn
    {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hφ_lt : ∀ t > 0, φ t < t) (husc : UpperSemicontinuousOn φ (Set.Ioi 0))
    {ns : ℕ → ℕ} (hns_mono : StrictMono ns)
    (hunif : TendstoUniformlyOnIcc (fun k ↦ φSeq (ns k)) φ)
    (hbound : ∀ n : ℕ, 1 ≤ n → ∀ x y : X, dist (T^[n] x) (T^[n] y) ≤ φSeq n (dist x y)) :
    IsLeaderContraction (dist : X → X → ℝ) T := by
  intro ε hε
  have hlt : φ ε < ε := hφ_lt ε hε
  let η₁ : ℝ := (ε - φ ε) / 2
  have hη₁ : 0 < η₁ := half_pos (sub_pos.mpr hlt)
  obtain ⟨δ₀, hδ₀, hball⟩ :=
    Metric.mem_nhdsWithin_iff.mp (husc ε hε (φ ε + η₁) (by linarith))
  let δ : ℝ := min δ₀ (ε / 2)
  have hδ : 0 < δ := lt_min hδ₀ (half_pos hε)
  let η : ℝ := min η₁ δ
  have hη : 0 < η := lt_min hη₁ hδ
  have hφ_bound : ∀ t : ℝ, 0 < t → t < ε + δ → φ t < ε - η := by
    intro t ht_pos ht_high
    rcases le_or_gt t (ε - δ) with ht_low | ht_mid
    · linarith [hφ_lt t ht_pos, min_le_right η₁ δ]
    · have hdist : dist t ε < δ₀ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [min_le_left δ₀ (ε / 2)], by linarith [min_le_left δ₀ (ε / 2)]⟩
      have hφt : φ t < φ ε + η₁ := hball ⟨hdist, ht_pos⟩
      have hη₁_def : η₁ = (ε - φ ε) / 2 := rfl
      linarith [min_le_left η₁ δ]
  obtain ⟨K, hK⟩ := (hunif.subseq (strictMono_id.add_const 1)) (ε + δ) (add_pos hε hδ) η hη
  let r : ℕ := ns (K + 1)
  have hr1 : 1 ≤ r := (Nat.le_add_left 1 K).trans (hns_mono.id_le (K + 1))
  refine ⟨δ, hδ, r, hr1, fun x y hxy_lt ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    simpa [dist_self] using hε
  · have hd_pos : 0 < dist x y := dist_pos.mpr hxy
    have h1 : dist (T^[r] x) (T^[r] y) ≤ φSeq r (dist x y) := hbound r hr1 x y
    have h2 : φSeq r (dist x y) - φ (dist x y) < η :=
      (abs_lt.mp (hK K le_rfl (dist x y) ⟨hd_pos.le, hxy_lt.le⟩)).2
    linarith [hφ_bound (dist x y) hd_pos hxy_lt]

private lemma tendstoUniformlyOn_ball_of_subseq_unif_bounded_of_usc
    {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hφ_lt : ∀ t > 0, φ t < t) (husc : UpperSemicontinuousOn φ (Set.Ioi 0))
    {ns : ℕ → ℕ} (hns_mono : StrictMono ns)
    (hunif : TendstoUniformlyOnIcc (fun k ↦ φSeq (ns k)) φ)
    (hbound : ∀ n : ℕ, 1 ≤ n → ∀ x y : X, dist (T^[n] x) (T^[n] y) ≤ φSeq n (dist x y))
    (hsup : ∀ a > 0, ∃ m_a : ℕ, ∃ M : ℝ, ∀ n ≥ m_a, ∀ t ∈ Set.Icc 0 a, φSeq n t ≤ M)
    {z : X} (hz : IsFixedPt T z) {K : ℝ} (hK : 0 < K) :
    TendstoUniformlyOn (fun n x ↦ T^[n] x) (fun _ ↦ z) atTop (Metric.ball z K) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rw [Filter.eventually_atTop]
  obtain ⟨m_K, M, hM_bound⟩ := hsup K hK
  let R : ℝ := max (M + 1) (max K (ε + 1))
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith) (le_max_of_le_right (le_max_left K (ε + 1)))
  let ε₀ : ℝ := min ε (K / 2)
  have hε₀_pos : 0 < ε₀ := lt_min hε (half_pos hK)
  have hε₀_le_ε : ε₀ ≤ ε := min_le_left _ _
  have hε₀_lt_R : ε₀ < R := by
    have : K / 2 < K := half_lt_self hK
    have hK_le_R : K ≤ R := le_max_of_le_right (le_max_left K (ε + 1))
    linarith [min_le_right ε (K / 2)]
  have husc_Icc : UpperSemicontinuousOn φ (Set.Icc (ε₀ / 2) R) :=
    husc.mono fun t ht ↦ lt_of_lt_of_le (half_pos hε₀_pos) ht.1
  obtain ⟨c, hc_pos, hc_gap⟩ :=
    exists_pos_le_sub_Icc_of_pos_of_upperSemicontinuousOn (half_pos hε₀_pos) (by linarith) hφ_lt
      husc_Icc
  let δ : ℝ := min (c / 2) (ε₀ / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hc_pos) (by positivity)
  have hδ_le_c2 : δ ≤ c / 2 := min_le_left _ _
  have hδ_le_q : δ ≤ ε₀ / 4 := min_le_right _ _
  obtain ⟨J, hJ⟩ := (hunif.subseq (strictMono_id.add_const 1)) R hR_pos δ hδ_pos
  let r : ℕ := ns (J + 1)
  have hr1 : 1 ≤ r := (Nat.le_add_left 1 J).trans (hns_mono.id_le (J + 1))
  have hr_step : ∀ y : X, dist y z < R →
      dist (T^[r] y) z < R ∧
        (dist y z < ε₀ → dist (T^[r] y) z < ε₀) ∧
        (ε₀ ≤ dist y z → dist (T^[r] y) z ≤ dist y z - δ) := by
    intro y hyR
    by_cases hyz : y = z
    · subst hyz
      rw [hz.iterate r, dist_self]
      refine ⟨hR_pos, fun _ ↦ hε₀_pos, fun hge ↦ absurd hge (not_le.mpr hε₀_pos)⟩
    · have hpos : 0 < dist y z := dist_pos.mpr hyz
      have hiter : dist (T^[r] y) z ≤ φSeq r (dist y z) := by
        have h := hbound r hr1 y z
        rwa [hz.iterate r] at h
      have hunif_r : φSeq r (dist y z) - φ (dist y z) < δ :=
        (abs_lt.mp (hJ J le_rfl (dist y z) ⟨hpos.le, hyR.le⟩)).2
      have hphi_lt : φ (dist y z) < dist y z := hφ_lt (dist y z) hpos
      have h_sub_eps : dist y z < ε₀ → dist (T^[r] y) z < ε₀ := by
        intro hy_eps
        rcases lt_or_ge (dist y z) (ε₀ / 2) with hsmall | hlarge
        · linarith
        · linarith [hc_gap (dist y z) ⟨hlarge, hyR.le⟩]
      have h_ge_eps : ε₀ ≤ dist y z → dist (T^[r] y) z ≤ dist y z - δ := by
        intro hy_ge
        have hin : dist y z ∈ Set.Icc (ε₀ / 2) R := ⟨by linarith, hyR.le⟩
        linarith [hc_gap (dist y z) hin]
      have h_lt_R : dist (T^[r] y) z < R := by
        rcases lt_or_ge (dist y z) ε₀ with hlt | hge
        · exact (h_sub_eps hlt).trans hε₀_lt_R
        · linarith [h_ge_eps hge]
      exact ⟨h_lt_R, h_sub_eps, h_ge_eps⟩
  obtain ⟨p, hp⟩ := exists_nat_gt (R / δ)
  have hpr_decay : ∀ y : X, dist y z < R → dist (T^[p * r] y) z < ε₀ := by
    intro y hyR
    have hstep_R : ∀ k : ℕ, dist (T^[k * r] y) z < R := by
      intro k
      induction k with
      | zero => simpa using hyR
      | succ k ih =>
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (k * r) r, iterate_add_apply]
        exact (hr_step _ ih).1
    by_cases hex : ∃ k ≤ p, dist (T^[k * r] y) z < ε₀
    · obtain ⟨k₀, hk₀_le, hk₀_lt⟩ := hex
      have hstay : ∀ j : ℕ, dist (T^[(k₀ + j) * r] y) z < ε₀ := by
        intro j
        induction j with
        | zero => simpa using hk₀_lt
        | succ j ih =>
          rw [show (k₀ + (j + 1)) * r = r + (k₀ + j) * r by ring, iterate_add_apply]
          exact (hr_step _ (hstep_R (k₀ + j))).2.1 ih
      have hdiff : p = k₀ + (p - k₀) := (Nat.add_sub_of_le hk₀_le).symm
      rw [hdiff]
      exact hstay (p - k₀)
    · push Not at hex
      have hdrop : ∀ k : ℕ, k ≤ p → dist (T^[k * r] y) z ≤ R - (k : ℝ) * δ := by
        intro k
        induction k with
        | zero =>
          intro _
          simpa using hyR.le
        | succ k ih =>
          intro hk_le
          have hprev := ih (Nat.le_of_succ_le hk_le)
          have hge : ε₀ ≤ dist (T^[k * r] y) z := hex k (Nat.le_of_succ_le hk_le)
          have hstep := (hr_step _ (hstep_R k)).2.2 hge
          have heq : T^[(k + 1) * r] y = T^[r] (T^[k * r] y) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (k * r) r, iterate_add_apply]
          rw [heq]
          push_cast
          linarith
      exfalso
      linarith [hdrop p le_rfl, (div_lt_iff₀ hδ_pos).mp hp,
        dist_nonneg (x := T^[p * r] y) (y := z)]
  let m₀ : ℕ := max m_K 1
  refine ⟨p * r + m₀, fun n hn x hx ↦ ?_⟩
  rw [Metric.mem_ball] at hx
  have hm₀_ge : m_K ≤ n - p * r := by omega
  have h1_ge : 1 ≤ n - p * r := by omega
  have hdist_inner : dist (T^[n - p * r] x) z < R := by
    by_cases hxz : x = z
    · subst hxz
      rw [hz.iterate (n - p * r), dist_self]
      exact hR_pos
    · have hx_pos : 0 < dist x z := dist_pos.mpr hxz
      have hle_phi := hbound (n - p * r) h1_ge x z
      rw [hz.iterate (n - p * r)] at hle_phi
      have hle_M := hM_bound (n - p * r) hm₀_ge (dist x z) ⟨hx_pos.le, hx.le⟩
      have hM_lt_R : M < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      linarith
  have hfinal := hpr_decay (T^[n - p * r] x) hdist_inner
  have heq : p * r + (n - p * r) = n := by omega
  rw [← iterate_add_apply, heq] at hfinal
  rw [dist_comm]
  exact hfinal.trans_le hε₀_le_ε

/-- **Repaired Reich–Zaslavski Theorem (`\label{thm:reich-zaslavski}`,
`manuscript.tex:146–163`)**: on a nonempty complete metric space, if $T^{[m]}$ is continuous for
some $m \ge 1$, a subsequence $(\varphi_{n_k})$ converges uniformly to $\varphi$ on every bounded
interval $[0, b]$, $d(T^{[n]} x, T^{[n]} y) \le \varphi_n(d(x, y))$ for all $n \ge 1$,
$\varphi(t) < t$ for all $t > 0$, $\varphi$ is upper semicontinuous on $(0, \infty)$, and
$\sup\{\varphi_n(t) : t \in [0, a], n \ge m_a\} < \infty$ for each $a > 0$, then there exists a
unique point $z \in X$ such that $T^{[n]} x \to z$ uniformly on bounded subsets of $X$, and $z$ is
the unique fixed point of $T$. -/
theorem reichZaslavski_complete_of_upperSemicontinuousOn [CompleteSpace X] [Nonempty X]
    {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    {m : ℕ} (hm : 1 ≤ m) (hcont : Continuous (T^[m]))
    {ns : ℕ → ℕ} (hns_mono : StrictMono ns)
    (hunif : TendstoUniformlyOnIcc (fun k ↦ φSeq (ns k)) φ)
    (hbound : ∀ n : ℕ, 1 ≤ n → ∀ x y : X, dist (T^[n] x) (T^[n] y) ≤ φSeq n (dist x y))
    (hφ_lt : ∀ t > 0, φ t < t) (husc : UpperSemicontinuousOn φ (Set.Ioi 0))
    (hsup : ∀ a > 0, ∃ m_a : ℕ, ∃ M : ℝ, ∀ n ≥ m_a, ∀ t ∈ Set.Icc 0 a, φSeq n t ≤ M) :
    ∃! z : X, IsFixedPt T z ∧
      ∀ E : Set X, Bornology.IsBounded E →
        TendstoUniformlyOn (fun n x ↦ T^[n] x) (fun _ ↦ z) atTop E := by
  have hL : IsLeaderContraction (dist : X → X → ℝ) T :=
    isLeaderContraction_of_subseq_unif_of_upperSemicontinuousOn hφ_lt husc hns_mono hunif hbound
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨z, hz, _⟩ := hL.existsUnique_limit_iterate
  have hfix_iter : IsFixedPt (T^[m]) z := isFixedPt_iterate_of_continuous (hz x₀) hcont
  have hT_fix : IsFixedPt T z :=
    isFixedPt_of_isFixedPt_iterate_of_tendsto_zero hm hfix_iter
      (hL.tendsto_dist_iterate_zero BMetric.isBMetric_dist (T z) z)
  have h_unif_ball : ∀ K > 0,
      TendstoUniformlyOn (fun n x ↦ T^[n] x) (fun _ ↦ z) atTop (Metric.ball z K) :=
    fun K hK ↦ tendstoUniformlyOn_ball_of_subseq_unif_bounded_of_usc hφ_lt husc hns_mono hunif
      hbound hsup hT_fix hK
  refine ⟨z, ⟨hT_fix, fun E hE ↦ ?_⟩,
    fun w hw ↦ hL.eq_of_isFixedPt BMetric.isBMetric_dist hw.1 hT_fix⟩
  obtain ⟨K, hK_pos, hsub⟩ := hE.subset_ball_lt 0 z
  exact (h_unif_ball K hK_pos).mono hsub

/-- **Repaired Unnumbered Corollary (`manuscript.tex:478–484`)**: on a nonempty complete metric
space, the bounded-orbit assumption in Reich–Zaslavski's theorem is superfluous when $\varphi$ is
upper semicontinuous on $(0, \infty)$ (and in fact every orbit is automatically bounded since $T$
is a Leader contraction). -/
theorem reichZaslavski_corollary_complete_of_upperSemicontinuousOn [CompleteSpace X] [Nonempty X]
    {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    {m : ℕ} (hm : 1 ≤ m) (hcont : Continuous (T^[m]))
    {ns : ℕ → ℕ} (hns_mono : StrictMono ns)
    (hunif : TendstoUniformlyOnIcc (fun k ↦ φSeq (ns k)) φ)
    (hbound : ∀ n : ℕ, 1 ≤ n → ∀ x y : X, dist (T^[n] x) (T^[n] y) ≤ φSeq n (dist x y))
    (hφ_lt : ∀ t > 0, φ t < t) (husc : UpperSemicontinuousOn φ (Set.Ioi 0))
    (hsup : ∀ a > 0, ∃ m_a : ℕ, ∃ M : ℝ, ∀ n ≥ m_a, ∀ t ∈ Set.Icc 0 a, φSeq n t ≤ M) :
    (∃! z : X, IsFixedPt T z ∧
      ∀ E : Set X, Bornology.IsBounded E →
        TendstoUniformlyOn (fun n x ↦ T^[n] x) (fun _ ↦ z) atTop E) ∧
      HasBoundedOrbit dist T := by
  have hL : IsLeaderContraction (dist : X → X → ℝ) T :=
    isLeaderContraction_of_subseq_unif_of_upperSemicontinuousOn hφ_lt husc hns_mono hunif hbound
  exact ⟨reichZaslavski_complete_of_upperSemicontinuousOn hm hcont hns_mono hunif hbound hφ_lt husc
    hsup, hL.hasBoundedOrbit⟩

/-- **Incomplete-space counterexample to unamended `\label{thm:reich-zaslavski}`**: on the
nonempty incomplete metric space $(0, 1]$, `halfIocMap` satisfies every stated hypothesis of
`\label{thm:reich-zaslavski}` (with continuous $\varphi_n(t) = \varphi(t) = t / 2$, $m = 1$,
continuous $T$, bounded orbit, and uniform bound $\varphi_n(t) \le a / 2$ on $[0, a]$), yet admits
no fixed point and no convergent Picard orbit. -/
theorem reichZaslavski_incomplete_counterexample :
    ¬ CompleteSpace (Set.Ioc (0 : ℝ) 1) ∧
      Continuous (halfIocMap^[1]) ∧
      TendstoUniformlyOnIcc (fun _ t ↦ t / 2) (fun t ↦ t / 2) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ x y : Set.Ioc (0 : ℝ) 1,
        dist (halfIocMap^[n] x) (halfIocMap^[n] y) ≤ dist x y / 2) ∧
      (∀ t : ℝ, 0 < t → t / 2 < t) ∧
      HasBoundedOrbit dist halfIocMap ∧
      (∀ a : ℝ, 0 < a → ∃ m_a : ℕ, ∃ M : ℝ, ∀ n ≥ m_a, ∀ t ∈ Set.Icc 0 a, t / 2 ≤ M) ∧
      (∀ z : Set.Ioc (0 : ℝ) 1, ¬ IsFixedPt halfIocMap z) ∧
      (∀ x : Set.Ioc (0 : ℝ) 1, ¬ ∃ z, Tendsto (fun n ↦ halfIocMap^[n] x) atTop (nhds z)) := by
  refine ⟨not_completeSpace_Ioc_zero_one, ?_, tendstoUniformlyOnIcc_const _, ?_,
    fun _ ht ↦ by linarith, ?_, fun a _ ↦ ⟨0, a / 2, fun _ _ _ ht ↦ by linarith [ht.2]⟩,
    not_isFixedPt_halfIocMap, not_exists_tendsto_iterate_halfIocMap⟩
  · simpa only [iterate_one] using isMeirKeelerContraction_halfIocMap.continuous
  · intro n hn x y
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    clear hn
    induction k with
    | zero =>
      have h := contractingWith_halfIocMap.2.dist_le_mul x y
      simpa [Nat.zero_add, iterate_one, div_eq_inv_mul] using h
    | succ k ih =>
      have hstep := isMeirKeelerContraction_halfIocMap.dist_le (halfIocMap^[k + 1] x)
        (halfIocMap^[k + 1] y)
      rw [← iterate_succ_apply' halfIocMap (k + 1) x,
        ← iterate_succ_apply' halfIocMap (k + 1) y] at hstep
      exact hstep.trans ih
  · exact isLeaderContraction_halfIocMap.hasBoundedOrbit

/-- Incomplete-space sharpness witness: `halfIocMap` on $(0, 1]$ is an asymptotic Kirk contraction
with constant control $\varphi_n(t) = \varphi(t) = \max(t, 0) / 2$, yet has no fixed point and no
convergent Picard orbit. -/
theorem isAsymptoticKirkContraction_halfIocMap :
    IsAsymptoticKirkContraction dist (fun _ (t : ℝ) ↦ max t 0 / 2) (fun t ↦ max t 0 / 2)
      halfIocMap := by
  refine ⟨fun t _ ↦ by positivity, fun _ _ t _ ↦ by positivity, fun t ht ↦ ?_, ?_,
    tendstoUniformlyOnIcc_const _, fun n hn x y ↦ ?_⟩
  · dsimp only
    rw [max_eq_left ht.le]
    exact ⟨half_pos ht, by linarith⟩
  · exact isRightUSCOn_of_continuous (by fun_prop) _
  · dsimp only
    rw [max_eq_left dist_nonneg]
    exact reichZaslavski_incomplete_counterexample.2.2.2.1 n hn x y

/-- **Right-USC counterexample to the unnumbered Reich–Zaslavski corollary
(`manuscript.tex:478–484`)**: on the complete bounded metric space `GadgetSpace`, `gadgetShiftMap`
satisfies all six hypotheses of `\label{thm:reich-zaslavski}` together with right-upper
semicontinuous control `rightUSCPhi`, yet fails uniform convergence on `Metric.ball .base 1`. -/
theorem reichZaslavski_rightUSC_counterexample :
    Continuous (gadgetShiftMap^[1]) ∧
      TendstoUniformlyOnIcc rightUSCPhiSeq rightUSCPhi ∧
      (∀ n : ℕ, 1 ≤ n → ∀ p q : GadgetSpace,
        dist (gadgetShiftMap^[n] p) (gadgetShiftMap^[n] q) ≤ rightUSCPhiSeq n (dist p q)) ∧
      (∀ t > 0, rightUSCPhi t < t) ∧
      IsRightUSCOn rightUSCPhi (Set.Ioi 0) ∧
      HasBoundedOrbit dist gadgetShiftMap ∧
      (∀ a > 0, ∃ m_a : ℕ, ∃ M : ℝ,
        ∀ n ≥ m_a, ∀ t ∈ Set.Icc 0 a, rightUSCPhiSeq n t ≤ M) ∧
      ¬ TendstoUniformlyOn (fun n x ↦ gadgetShiftMap^[n] x)
        (fun _ ↦ GadgetSpace.base) atTop (Metric.ball GadgetSpace.base 1) := by
  refine ⟨?_, ?_, fun n _ p q ↦ dist_iterate_gadgetShiftMap_le_rightUSCPhiSeq n p q,
    fun _ ht ↦ rightUSCPhi_lt_self ht, isRightUSCOn_rightUSCPhi_Ioi,
    hasBoundedOrbit_gadgetShiftMap, fun a ha ↦ ⟨1, a, fun n hn t ht ↦ ?_⟩,
    not_tendstoUniformlyOn_ball_gadgetShiftMap⟩
  · simpa only [iterate_one] using continuous_gadgetShiftMap
  · exact tendstoUniformlyOnIcc_iff_forall_Icc.mpr tendstoUniformlyOn_rightUSCPhiSeq_Icc
  · have hne : n ≠ 0 := by omega
    rw [rightUSCPhiSeq_def, ite_eq_right hne]
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · simpa using ha.le
    · exact (rightUSCPhi_lt_self hpos).le.trans ht.2

end ReichZaslavski

/-! ### Kirk's, Chen's, and Arav et al.'s Asymptotic Fixed-Point Theorems -/

section KirkChenArav

variable {X : Type*} [MetricSpace X]

private lemma isBoydWong_of_continuous_phi1 {φ₁ : ℝ → ℝ}
    (hcont : ContinuousOn φ₁ (Set.Ici 0)) :
    ∀ t ∈ Set.Ioi (0 : ℝ), UpperSemicontinuousWithinAt φ₁ (Set.Ici t) t := by
  intro t ht
  have ht_pos : 0 < t := ht
  exact ((hcont t ht_pos.le).mono fun _ hs ↦ ht_pos.le.trans hs).upperSemicontinuousWithinAt

private lemma phi_bounded_near_zero {φ : ℝ → ℝ} (hφ_lt : ∀ t > 0, φ t < t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ≤ max (φ 0) 1 := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · exact le_max_left _ _
  · exact (hφ_lt t hpos).le.trans (ht.2.trans (le_max_right _ _))

private lemma tendstoUniformlyOnIcc_sup_bound {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hunif : TendstoUniformlyOnIcc φSeq φ) (hphi_lt : ∀ t > 0, φ t < t) :
    ∀ a > 0, ∃ m_a : ℕ, ∃ M : ℝ, ∀ n ≥ m_a, ∀ t ∈ Set.Icc 0 a, φSeq n t ≤ M := by
  intro a ha
  let Mφ : ℝ := max (max (φ 0) 1) a
  have hφ_bound : ∀ t ∈ Set.Icc 0 a, φ t ≤ Mφ := by
    intro t ht
    rcases le_or_gt t 1 with ht1 | ht1
    · exact (phi_bounded_near_zero hphi_lt t ⟨ht.1, ht1⟩).trans (le_max_left _ _)
    · exact ((hphi_lt t (by linarith)).le.trans ht.2).trans (le_max_right _ _)
  obtain ⟨N, hN⟩ := hunif a ha 1 zero_lt_one
  refine ⟨N, Mφ + 1, fun n hn t ht ↦ ?_⟩
  have h1 : φSeq n t - φ t < 1 := (abs_lt.mp (hN n hn t ht)).2
  linarith [hφ_bound t ht]

private lemma isNonExpansive_of_phi_lt {φ₁ : ℝ → ℝ} {T : X → X}
    (hφ₁_lt : ∀ t > 0, φ₁ t < t) (hbound₁ : ∀ x y : X, dist (T x) (T y) ≤ φ₁ (dist x y)) :
    IsNonExpansive (dist : X → X → ℝ) T := by
  intro x y
  by_cases hxy : x = y
  · subst hxy; simp
  · exact (hbound₁ x y).trans (hφ₁_lt (dist x y) (dist_pos.mpr hxy)).le

private lemma tendstoUniformlyOn_ball_of_boydWong_iterate
    {ψ : ℝ → ℝ} {T : X → X} {nStar : ℕ} (hnStar : 1 ≤ nStar)
    (hBW : IsBoydWongContraction ψ (T^[nStar]))
    (husc : UpperSemicontinuousOn ψ (Set.Ici 0))
    (hne : IsNonExpansive (dist : X → X → ℝ) T)
    {z : X} (hz : IsFixedPt T z) {K : ℝ} (hK : 0 < K) :
    TendstoUniformlyOn (fun n x ↦ T^[n] x) (fun _ ↦ z) atTop (Metric.ball z K) := by
  have husc_Ioi : UpperSemicontinuousOn ψ (Set.Ioi 0) := husc.mono Set.Ioi_subset_Ici_self
  have hfix_iter : IsFixedPt (T^[nStar]) z := hz.iterate nStar
  have hball_step : ∀ ε > 0, ∃ m : ℕ, 1 ≤ m ∧
      ∀ k : ℕ, m ≤ k → ∀ x ∈ Metric.ball z K, dist ((T^[nStar])^[k] x) z < ε := by
    intro ε hε
    let R : ℝ := max K (ε + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le hK (le_max_left K (ε + 1))
    let ε₀ : ℝ := min ε R
    have hε₀_pos : 0 < ε₀ := lt_min hε hR_pos
    have husc_Icc : UpperSemicontinuousOn ψ (Set.Icc (ε₀ / 2) R) :=
      husc_Ioi.mono fun t ht ↦ lt_of_lt_of_le (half_pos hε₀_pos) ht.1
    obtain ⟨c, hc_pos, hc_gap⟩ :=
      exists_pos_le_sub_Icc_of_pos_of_upperSemicontinuousOn (half_pos hε₀_pos)
        (by linarith [min_le_right ε R]) hBW.2.1 husc_Icc
    have hstep_R : ∀ y : X, dist y z < R → dist ((T^[nStar]) y) z < R := by
      intro y hyR
      by_cases hyz : y = z
      · subst hyz; rw [hfix_iter.eq, dist_self]; exact hR_pos
      · have hd_pos : 0 < dist y z := dist_pos.mpr hyz
        have hle : dist ((T^[nStar]) y) z ≤ ψ (dist y z) := by
          simpa only [hfix_iter.eq] using hBW.2.2.2 y z
        exact hle.trans_lt ((hBW.2.1 (dist y z) hd_pos).trans hyR)
    have hstay_eps : ∀ y : X, dist y z < ε₀ → dist ((T^[nStar]) y) z < ε₀ := by
      intro y hy_eps
      by_cases hyz : y = z
      · subst hyz; rw [hfix_iter.eq, dist_self]; exact hε₀_pos
      · have hd_pos : 0 < dist y z := dist_pos.mpr hyz
        have hle : dist ((T^[nStar]) y) z ≤ ψ (dist y z) := by
          simpa only [hfix_iter.eq] using hBW.2.2.2 y z
        exact hle.trans_lt ((hBW.2.1 (dist y z) hd_pos).trans hy_eps)
    obtain ⟨p, hp⟩ := exists_nat_gt (R / c)
    refine ⟨p + 1, Nat.le_add_left 1 p, fun k hk x hx ↦ ?_⟩
    rw [Metric.mem_ball] at hx
    have hxR : dist x z < R := hx.trans_le (le_max_left K (ε + 1))
    have hiter_R : ∀ j : ℕ, dist ((T^[nStar])^[j] x) z < R := by
      intro j
      induction j with
      | zero => simpa using hxR
      | succ j ih => rw [iterate_succ_apply']; exact hstep_R _ ih
    have hex_small : ∃ j ≤ p, dist ((T^[nStar])^[j] x) z < ε₀ := by
      by_contra hnone
      push Not at hnone
      have hdrop : ∀ j : ℕ, j ≤ p → dist ((T^[nStar])^[j] x) z ≤ R - (j : ℝ) * c := by
        intro j
        induction j with
        | zero => intro _; simpa using hxR.le
        | succ j ih =>
          intro hj_le
          have hprev := ih (Nat.le_of_succ_le hj_le)
          have hge : ε₀ ≤ dist ((T^[nStar])^[j] x) z := hnone j (Nat.le_of_succ_le hj_le)
          have hin : dist ((T^[nStar])^[j] x) z ∈ Set.Icc (ε₀ / 2) R :=
            ⟨by linarith [hε₀_pos], (hiter_R j).le⟩
          have hgap := hc_gap _ hin
          have hle : dist ((T^[nStar])^[(j + 1)] x) z ≤ ψ (dist ((T^[nStar])^[j] x) z) := by
            rw [iterate_succ_apply']
            simpa only [hfix_iter.eq] using hBW.2.2.2 ((T^[nStar])^[j] x) z
          push_cast
          linarith
      linarith [hdrop p le_rfl, (div_lt_iff₀ hc_pos).mp hp,
        dist_nonneg (x := (T^[nStar])^[p] x) (y := z)]
    obtain ⟨j₀, hj₀_le, hj₀_lt⟩ := hex_small
    have hstay : ∀ m' : ℕ, dist ((T^[nStar])^[j₀ + m'] x) z < ε₀ := by
      intro m'
      induction m' with
      | zero => simpa using hj₀_lt
      | succ m' ih =>
        rw [show j₀ + (m' + 1) = (j₀ + m') + 1 by ring, iterate_succ_apply']
        exact hstay_eps _ ih
    have hdiff : k = j₀ + (k - j₀) := (Nat.add_sub_of_le (hj₀_le.trans (by omega))).symm
    rw [hdiff]
    exact (hstay (k - j₀)).trans_le (min_le_left ε R)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rw [Filter.eventually_atTop]
  obtain ⟨m, _, hm⟩ := hball_step ε hε
  refine ⟨m * nStar, fun n hn x hx ↦ ?_⟩
  let q : ℕ := n / nStar
  let r : ℕ := n % nStar
  have hqr : n = r + q * nStar := by
    dsimp [q, r]
    rw [Nat.add_comm, Nat.mul_comm]
    exact (Nat.div_add_mod n nStar).symm
  have hmq : m ≤ q := (Nat.le_div_iff_mul_le hnStar).mpr hn
  have hne_r : dist (T^[r] ((T^[nStar])^[q] x)) (T^[r] z) ≤ dist ((T^[nStar])^[q] x) z :=
    (hne.iterate r) _ z
  have hiter_eq : T^[n] x = T^[r] ((T^[nStar])^[q] x) := by
    rw [hqr, iterate_add_apply, ← iterate_mul, Nat.mul_comm q nStar]
  rw [dist_comm, hiter_eq, ← hz.iterate r]
  exact hne_r.trans_lt (hm q hmq x hx)

/-- **Kirk's Asymptotic Fixed-Point Theorem (`\label{thm:kirk}`, `manuscript.tex:127–136`, literal
$\varphi_n(t) < t$ statement)**: with $n = 1$ satisfying `φSeq 1` continuous on $[0, \infty)$ and
$\varphi_1(t) < t$ for $t > 0$, $T$ is already a Boyd–Wong contraction and admits a unique
contractive fixed point. -/
theorem kirk_theorem_continuous_phiOne [CompleteSpace X] [Nonempty X]
    {φSeq : ℕ → ℝ → ℝ} {T : X → X}
    (hnonneg : ∀ n : ℕ, 1 ≤ n → ∀ t ≥ 0, 0 ≤ φSeq n t)
    (hφ_lt : ∀ n : ℕ, 1 ≤ n → ∀ t > 0, φSeq n t < t)
    (hbound : ∀ n : ℕ, 1 ≤ n → ∀ x y : X, dist (T^[n] x) (T^[n] y) ≤ φSeq n (dist x y))
    (hcont : ∀ n : ℕ, 1 ≤ n → ContinuousOn (φSeq n) (Set.Ici 0)) :
    ∃! z : X, IsFixedPt T z ∧ ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (nhds z) := by
  have hBW : IsBoydWongContraction (φSeq 1) T := by
    refine ⟨fun t ht ↦ hnonneg 1 le_rfl t ht, hφ_lt 1 le_rfl,
      isBoydWong_of_continuous_phi1 (hcont 1 le_rfl), fun x y ↦ ?_⟩
    simpa only [iterate_one] using hbound 1 le_rfl x y
  obtain ⟨z, hz, huniq⟩ := hBW.existsUnique_contractiveFixedPt
  refine ⟨z, isContractiveFixedPt_dist_iff.mp hz, fun w hw ↦ ?_⟩
  exact huniq w (isContractiveFixedPt_dist_iff.mpr hw)

/-- **Kirk's Asymptotic Fixed-Point Theorem (Classical $\varphi(t) < t$ Form with Complete Graph)**:
on any nonempty metric space, if $\varphi_n \to \varphi$ uniformly on bounded intervals $[0, b]$
with $\varphi$ continuous on $[0, \infty)$, $\varphi(t) < t$ for $t > 0$,
$d(T^{[n]} x, T^{[n]} y) \le \varphi_n(d(x, y))$, and $T$ has a complete graph, then $T$ admits a
unique fixed point $z$ to which every Picard sequence converges. -/
theorem kirk_theorem_uniform [Nonempty X]
    {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hbound : ∀ n : ℕ, 1 ≤ n → ∀ x y : X, dist (T^[n] x) (T^[n] y) ≤ φSeq n (dist x y))
    (hunif : TendstoUniformlyOnIcc φSeq φ)
    (hcont : ContinuousOn φ (Set.Ici 0))
    (hφ_lt : ∀ t > 0, φ t < t)
    (hG : HasCompleteGraph dist T) :
    ∃! z : X, IsFixedPt T z ∧ ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (nhds z) := by
  have husc : UpperSemicontinuousOn φ (Set.Ioi 0) :=
    fun t ht ↦ ((hcont t ht.le).mono (Set.Ioi_subset_Ici le_rfl)).upperSemicontinuousWithinAt
  have hL : IsLeaderContraction (dist : X → X → ℝ) T :=
    isLeaderContraction_of_subseq_unif_of_upperSemicontinuousOn hφ_lt husc strictMono_id hunif
      hbound
  obtain ⟨z, hz, huniq⟩ := hL.existsUnique_contractiveFixedPt_of_hasCompleteGraph hG
  refine ⟨z, isContractiveFixedPt_dist_iff.mp hz, fun w hw ↦ ?_⟩
  exact huniq w (isContractiveFixedPt_dist_iff.mpr hw)

/-- **Chen's Theorem (`\label{thm:chen}`, `manuscript.tex:138–140`, asymptotic $\varphi(t) < t$
form)**: on a nonempty complete metric space, if $d(T^{[n]} x, T^{[n]} y) \le \varphi_n(d(x, y))$
($n \ge 1$), $\varphi_n \to \varphi$ uniformly on compact intervals $[0, b]$, $\varphi$ is upper
semicontinuous on $(0, \infty)$ with $\varphi(t) < t$ for $t > 0$, and there exists $n_* \ge 1$
with $\varphi_{n_*}$ upper semicontinuous on $[0, \infty)$ and $\varphi_{n_*}(0) = 0$, then $T$
admits a unique fixed point $z$ to which every Picard sequence converges. -/
theorem chen_theorem [CompleteSpace X] [Nonempty X]
    {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hbound : ∀ n : ℕ, 1 ≤ n → ∀ x y : X, dist (T^[n] x) (T^[n] y) ≤ φSeq n (dist x y))
    (hunif : TendstoUniformlyOnIcc φSeq φ)
    (husc : UpperSemicontinuousOn φ (Set.Ioi 0))
    (hφ_lt : ∀ t > 0, φ t < t)
    {nStar : ℕ} (hnStar : 1 ≤ nStar) (hzero : φSeq nStar 0 = 0)
    (husc_nStar : UpperSemicontinuousOn (φSeq nStar) (Set.Ici 0)) :
    ∃! z : X, IsFixedPt T z ∧ ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (nhds z) := by
  have hL : IsLeaderContraction (dist : X → X → ℝ) T :=
    isLeaderContraction_of_subseq_unif_of_upperSemicontinuousOn hφ_lt husc strictMono_id hunif
      hbound
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨z, hz, _⟩ := hL.existsUnique_limit_iterate
  have hfix_iter : IsFixedPt (T^[nStar]) z :=
    isFixedPt_iterate_of_usc_zero hbound (hz x₀) hnStar hzero (husc_nStar 0 le_rfl)
  have hfix : IsFixedPt T z :=
    isFixedPt_of_isFixedPt_iterate_of_tendsto_zero hnStar hfix_iter
      (hL.tendsto_dist_iterate_zero BMetric.isBMetric_dist (T z) z)
  have hcfp : IsContractiveFixedPt dist T z := isContractiveFixedPt_dist_iff.mpr ⟨hfix, hz⟩
  refine ⟨z, isContractiveFixedPt_dist_iff.mp hcfp, fun w hw ↦ ?_⟩
  exact hL.eq_of_isFixedPt BMetric.isBMetric_dist hw.1 hfix

/-- **Chen's Theorem (`\label{thm:chen}`, `manuscript.tex:138–140`, literal $\varphi_n(t) < t$
statement)**: when $\varphi_n(t) < t$ holds for every $n \ge 1$ and $t > 0$ (as inherited from
`\label{thm:kirk}`), $T^{[n_*]}$ is itself a Boyd–Wong contraction and $T$ is non-expansive, so $T$
admits a unique fixed point $z$ and $T^{[n]} x \to z$ for all $x \in X$ even without assuming
$\varphi(t) < t$. -/
theorem chen_theorem_of_phiSeq_lt [CompleteSpace X] [Nonempty X]
    {φSeq : ℕ → ℝ → ℝ} {T : X → X}
    (hnonneg : ∀ n : ℕ, 1 ≤ n → ∀ t ≥ 0, 0 ≤ φSeq n t)
    (hphiSeq_lt : ∀ n : ℕ, 1 ≤ n → ∀ t > 0, φSeq n t < t)
    (hbound : ∀ n : ℕ, 1 ≤ n → ∀ x y : X, dist (T^[n] x) (T^[n] y) ≤ φSeq n (dist x y))
    {nStar : ℕ} (hnStar : 1 ≤ nStar)
    (husc_nStar : UpperSemicontinuousOn (φSeq nStar) (Set.Ici 0)) :
    ∃! z : X, IsFixedPt T z ∧ ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (nhds z) := by
  have husc_right : IsRightUSCOn (φSeq nStar) (Set.Ioi 0) :=
    isRightUSCOn_Ioi_of_upperSemicontinuousOn (husc_nStar.mono Set.Ioi_subset_Ici_self)
  have hBW : IsBoydWongContraction (φSeq nStar) (T^[nStar]) :=
    ⟨fun t ht ↦ hnonneg nStar hnStar t ht, hphiSeq_lt nStar hnStar, husc_right,
      hbound nStar hnStar⟩
  obtain ⟨z, hz_cfp, _⟩ := hBW.existsUnique_contractiveFixedPt
  have hfix_iter : IsFixedPt (T^[nStar]) z := (isContractiveFixedPt_dist_iff.mp hz_cfp).1
  have hconv_iter : ∀ y : X, Tendsto (fun k ↦ (T^[nStar])^[k] y) atTop (nhds z) :=
    (isContractiveFixedPt_dist_iff.mp hz_cfp).2
  have huniq_iter : ∀ w : X, IsFixedPt (T^[nStar]) w → w = z := fun w hw ↦
    tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hw.iterate k).symm) (hconv_iter w)
  have hfix : IsFixedPt T z := by
    apply huniq_iter (T z)
    change T^[nStar] (T z) = T z
    rw [← iterate_succ_apply T nStar z, iterate_succ_apply' T nStar z, hfix_iter.eq]
  have hne : IsNonExpansive (dist : X → X → ℝ) T :=
    isNonExpansive_of_phi_lt (hphiSeq_lt 1 le_rfl) fun x y ↦ by
      simpa only [iterate_one] using hbound 1 le_rfl x y
  have hconv : ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (nhds z) := by
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hconv_iter x) ε hε
    refine ⟨N * nStar, fun n hn ↦ ?_⟩
    let q : ℕ := n / nStar
    let r : ℕ := n % nStar
    have hqr : n = r + q * nStar := by
      dsimp [q, r]
      rw [Nat.add_comm, Nat.mul_comm]
      exact (Nat.div_add_mod n nStar).symm
    have hNq : N ≤ q := (Nat.le_div_iff_mul_le hnStar).mpr hn
    have hne_r : dist (T^[r] ((T^[nStar])^[q] x)) (T^[r] z) ≤ dist ((T^[nStar])^[q] x) z :=
      (hne.iterate r) _ z
    have hiter_eq : T^[n] x = T^[r] ((T^[nStar])^[q] x) := by
      rw [hqr, iterate_add_apply, ← iterate_mul, Nat.mul_comm q nStar]
    rw [hiter_eq, ← hfix.iterate r]
    exact hne_r.trans_lt (hN q hNq)
  refine ⟨z, ⟨hfix, hconv⟩, fun w hw ↦ ?_⟩
  exact tendsto_nhds_unique (hw.2 w) (hconv w)

private lemma tendstoUniformlyOn_ball_of_unif_of_usc {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hφ_lt : ∀ t > 0, φ t < t) (husc : UpperSemicontinuousOn φ (Set.Ioi 0))
    (hunif : TendstoUniformlyOnIcc φSeq φ)
    (hbound : ∀ n : ℕ, 1 ≤ n → ∀ x y : X, dist (T^[n] x) (T^[n] y) ≤ φSeq n (dist x y))
    {z : X} (hz : IsFixedPt T z) {K : ℝ} (hK : 0 < K) :
    TendstoUniformlyOn (fun n x ↦ T^[n] x) (fun _ ↦ z) atTop (Metric.ball z K) := by
  have hsup : ∀ a > 0, ∃ m_a : ℕ, ∃ M : ℝ, ∀ n ≥ m_a, ∀ t ∈ Set.Icc 0 a, φSeq n t ≤ M :=
    tendstoUniformlyOnIcc_sup_bound hunif hφ_lt
  exact tendstoUniformlyOn_ball_of_subseq_unif_bounded_of_usc hφ_lt husc strictMono_id hunif hbound
    hsup hz hK

/-- **Arav et al.'s Theorem (`\label{thm:arav}`, `manuscript.tex:142–144`, asymptotic
$\varphi(t) < t$ form)**: under the hypotheses of Chen's theorem with $\varphi_n \to \varphi$
uniformly on every compact interval $[0, b]$ ($b > 0$) and $\varphi(t) < t$ for $t > 0$, $T$ admits
a unique fixed point $z$ and $T^{[n]} x \to z$ uniformly on every bounded subset of $X$. -/
theorem arav_theorem [CompleteSpace X] [Nonempty X]
    {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hbound : ∀ n : ℕ, 1 ≤ n → ∀ x y : X, dist (T^[n] x) (T^[n] y) ≤ φSeq n (dist x y))
    (hunif : TendstoUniformlyOnIcc φSeq φ)
    (husc : UpperSemicontinuousOn φ (Set.Ioi 0))
    (hφ_lt : ∀ t > 0, φ t < t)
    {nStar : ℕ} (hnStar : 1 ≤ nStar) (hzero : φSeq nStar 0 = 0)
    (husc_nStar : UpperSemicontinuousOn (φSeq nStar) (Set.Ici 0)) :
    ∃! z : X, IsFixedPt T z ∧
      ∀ E : Set X, Bornology.IsBounded E →
        TendstoUniformlyOn (fun n x ↦ T^[n] x) (fun _ ↦ z) atTop E := by
  obtain ⟨z, ⟨hfix, _⟩, huniq⟩ :=
    chen_theorem hbound hunif husc hφ_lt hnStar hzero husc_nStar
  refine ⟨z, ⟨hfix, fun E hE ↦ ?_⟩, fun w hw ↦ huniq w ⟨hw.1, fun x ↦ ?_⟩⟩
  · obtain ⟨K, hK, hsub⟩ := hE.subset_ball_lt 0 z
    exact (tendstoUniformlyOn_ball_of_unif_of_usc hφ_lt husc hunif hbound hfix hK).mono hsub
  · have hsingleton : Bornology.IsBounded ({x} : Set X) := Bornology.isBounded_singleton
    exact (hw.2 {x} hsingleton).tendsto_at (Set.mem_singleton x)

/-- **Arav et al.'s Theorem (`\label{thm:arav}`, `manuscript.tex:142–144`, literal
$\varphi_n(t) < t$ statement)**: when $\varphi_n(t) < t$ holds for every $n \ge 1$ and $t > 0$ (as
inherited from `\label{thm:kirk}` and `\label{thm:chen}`), $T^{[n_*]}$ is itself a Boyd–Wong
contraction with upper semicontinuous control $\varphi_{n_*}$ and $T$ is non-expansive, so $T$
admits a unique fixed point $z$ and $T^{[n]} x \to z$ uniformly on every bounded subset of $X$
without requiring $\varphi(t) < t$. -/
theorem arav_theorem_of_phiSeq_lt [CompleteSpace X] [Nonempty X]
    {φSeq : ℕ → ℝ → ℝ} {T : X → X}
    (hnonneg : ∀ n : ℕ, 1 ≤ n → ∀ t ≥ 0, 0 ≤ φSeq n t)
    (hphiSeq_lt : ∀ n : ℕ, 1 ≤ n → ∀ t > 0, φSeq n t < t)
    (hbound : ∀ n : ℕ, 1 ≤ n → ∀ x y : X, dist (T^[n] x) (T^[n] y) ≤ φSeq n (dist x y))
    {nStar : ℕ} (hnStar : 1 ≤ nStar)
    (husc_nStar : UpperSemicontinuousOn (φSeq nStar) (Set.Ici 0)) :
    ∃! z : X, IsFixedPt T z ∧
      ∀ E : Set X, Bornology.IsBounded E →
        TendstoUniformlyOn (fun n x ↦ T^[n] x) (fun _ ↦ z) atTop E := by
  obtain ⟨z, ⟨hfix, _⟩, huniq⟩ :=
    chen_theorem_of_phiSeq_lt hnonneg hphiSeq_lt hbound hnStar husc_nStar
  have husc_right : IsRightUSCOn (φSeq nStar) (Set.Ioi 0) :=
    isRightUSCOn_Ioi_of_upperSemicontinuousOn (husc_nStar.mono Set.Ioi_subset_Ici_self)
  have hBW : IsBoydWongContraction (φSeq nStar) (T^[nStar]) :=
    ⟨fun t ht ↦ hnonneg nStar hnStar t ht, hphiSeq_lt nStar hnStar, husc_right,
      hbound nStar hnStar⟩
  have hne : IsNonExpansive (dist : X → X → ℝ) T :=
    isNonExpansive_of_phi_lt (hphiSeq_lt 1 le_rfl) fun x y ↦ by
      simpa only [iterate_one] using hbound 1 le_rfl x y
  refine ⟨z, ⟨hfix, fun E hE ↦ ?_⟩, fun w hw ↦ huniq w ⟨hw.1, fun x ↦ ?_⟩⟩
  · obtain ⟨K, hK, hsub⟩ := hE.subset_ball_lt 0 z
    exact (tendstoUniformlyOn_ball_of_boydWong_iterate hnStar hBW husc_nStar hne hfix hK).mono hsub
  · have hsingleton : Bornology.IsBounded ({x} : Set X) := Bornology.isBounded_singleton
    exact (hw.2 {x} hsingleton).tendsto_at (Set.mem_singleton x)

end KirkChenArav

/-! ### Jachymski–Jóźwik Fixed-Point-Free Example -/

section JachymskiExample

/-- The fixed-point-free self-map of $X = [0, 1]$ from `\label{ex:counter}`
(`manuscript.tex:528–534`): $T(0) = 1$ and $T(x) = x / 2$ for $x \ne 0$. -/
noncomputable def jachymskiCounterMap (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  if (x : ℝ) = 0 then ⟨1, by norm_num, by norm_num⟩
  else ⟨(x : ℝ) / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩

/-- Definitional unfolding of `jachymskiCounterMap`. -/
lemma coe_jachymskiCounterMap (x : Set.Icc (0 : ℝ) 1) :
    (jachymskiCounterMap x : ℝ) = if (x : ℝ) = 0 then 1 else (x : ℝ) / 2 := by
  unfold jachymskiCounterMap
  split_ifs <;> rfl

/-- Value of `jachymskiCounterMap` at $0$. -/
@[simp, grind =]
lemma jachymskiCounterMap_zero :
    jachymskiCounterMap ⟨0, by norm_num, by norm_num⟩ = ⟨1, by norm_num, by norm_num⟩ := by
  ext; simp [coe_jachymskiCounterMap]

/-- Value of `jachymskiCounterMap` at any $x \ne 0$. -/
lemma coe_jachymskiCounterMap_of_ne_zero {x : Set.Icc (0 : ℝ) 1} (hx : (x : ℝ) ≠ 0) :
    (jachymskiCounterMap x : ℝ) = (x : ℝ) / 2 := by
  simp [coe_jachymskiCounterMap, hx]

/-- Control sequence $\varphi_n(t) = \frac{t}{2} + 2^{-(n - 1)}$ ($n \ge 1$) for
`jachymskiCounterMap`, with $\varphi_0(t) = \max(t, 0)$. -/
noncomputable def jachymskiCounterPhiSeq (n : ℕ) (t : ℝ) : ℝ :=
  if n = 0 then max t 0 else max t 0 / 2 + (1 / 2 : ℝ) ^ (n - 1)

/-- Limit control function $\varphi(t) = \frac{t}{2}$ on $[0, \infty)$ ($0$ for $t \le 0$). -/
noncomputable def jachymskiCounterPhi (t : ℝ) : ℝ :=
  max t 0 / 2

/-- Closed-form iterate of `jachymskiCounterMap` for $n \ge 1$:
$T^{[n]}(0) = 2^{-(n - 1)}$ and $T^{[n]}(x) = 2^{-n} x$ for $x \ne 0$. -/
theorem coe_iterate_jachymskiCounterMap {n : ℕ} (hn : 1 ≤ n) (x : Set.Icc (0 : ℝ) 1) :
    ((jachymskiCounterMap^[n] x : Set.Icc (0 : ℝ) 1) : ℝ) =
      if (x : ℝ) = 0 then (1 / 2 : ℝ) ^ (n - 1) else (x : ℝ) * (1 / 2 : ℝ) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero =>
    simp only [Nat.zero_add, iterate_one, coe_jachymskiCounterMap, Nat.sub_self, pow_zero, pow_one]
    split_ifs <;> ring
  | succ k ih =>
    rw [iterate_succ_apply']
    have hprev_pos : 0 < ((jachymskiCounterMap^[k + 1] x : Set.Icc (0 : ℝ) 1) : ℝ) := by
      rw [ih]
      split_ifs with hx0
      · positivity
      · have hx_pos : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (Ne.symm hx0)
        positivity
    rw [coe_jachymskiCounterMap_of_ne_zero hprev_pos.ne', ih]
    split_ifs with hx0
    · have hsub1 : k + 1 + 1 - 1 = (k + 1 - 1) + 1 := by omega
      rw [hsub1, pow_succ]
      ring
    · rw [pow_succ]
      ring

/-- Pointwise asymptotic contraction bound for `jachymskiCounterMap`:
$d(T^{[n]} x, T^{[n]} y) \le \frac{d(x, y)}{2} + 2^{-(n - 1)}$ for all $n \ge 1$. -/
theorem dist_iterate_jachymskiCounterMap_le {n : ℕ} (hn : 1 ≤ n) (x y : Set.Icc (0 : ℝ) 1) :
    dist (jachymskiCounterMap^[n] x) (jachymskiCounterMap^[n] y) ≤
      jachymskiCounterPhiSeq n (dist x y) := by
  have hne0 : n ≠ 0 := by omega
  rw [jachymskiCounterPhiSeq, ite_eq_right hne0, max_eq_left dist_nonneg]
  rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
    coe_iterate_jachymskiCounterMap hn x, coe_iterate_jachymskiCounterMap hn y]
  have hpow_le : (1 / 2 : ℝ) ^ n ≤ 1 / 2 := by
    have hexp : n = (n - 1) + 1 := by omega
    rw [hexp, pow_succ]
    have hle : (1 / 2 : ℝ) ^ (n - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hpow_n_eq : (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (n - 1) * (1 / 2) := by
    have hexp : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hexp, pow_succ]
  have hpow_pos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n - 1) := by positivity
  have habs_scale : |(x : ℝ) - (y : ℝ)| * (1 / 2 : ℝ) ^ n ≤ |(x : ℝ) - (y : ℝ)| / 2 := by
    nlinarith [abs_nonneg ((x : ℝ) - (y : ℝ))]
  split_ifs with hx0 hy0 hy0
  · simp only [sub_self, abs_zero]
    positivity
  · have hy_nn : 0 ≤ (y : ℝ) := y.2.1
    have hy_le : (y : ℝ) * (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (n - 1) := by
      rw [hpow_n_eq]
      nlinarith [y.2.2]
    have htri : |(1 / 2 : ℝ) ^ (n - 1) - (y : ℝ) * (1 / 2 : ℝ) ^ n| ≤ (1 / 2 : ℝ) ^ (n - 1) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hy_le)]
      have hmul_nn : 0 ≤ (y : ℝ) * (1 / 2 : ℝ) ^ n := mul_nonneg hy_nn (by positivity)
      linarith
    linarith [abs_nonneg ((x : ℝ) - (y : ℝ))]
  · have hx_nn : 0 ≤ (x : ℝ) := x.2.1
    have hx_le : (x : ℝ) * (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (n - 1) := by
      rw [hpow_n_eq]
      nlinarith [x.2.2]
    have htri : |(x : ℝ) * (1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ (n - 1)| ≤ (1 / 2 : ℝ) ^ (n - 1) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hx_le)]
      have hmul_nn : 0 ≤ (x : ℝ) * (1 / 2 : ℝ) ^ n := mul_nonneg hx_nn (by positivity)
      linarith
    linarith [abs_nonneg ((x : ℝ) - (y : ℝ))]
  · rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ n)]
    linarith

/-- `jachymskiCounterMap` is an asymptotic Kirk contraction on $[0, 1]$. -/
theorem isAsymptoticKirkContraction_jachymskiCounterMap :
    IsAsymptoticKirkContraction dist jachymskiCounterPhiSeq jachymskiCounterPhi
      jachymskiCounterMap := by
  refine ⟨fun t ht ↦ ?_, fun n _ t ht ↦ ?_, fun t ht ↦ ?_, ?_, ?_,
    fun n hn x y ↦ dist_iterate_jachymskiCounterMap_le hn x y⟩
  · unfold jachymskiCounterPhi; rw [max_eq_left ht]; positivity
  · unfold jachymskiCounterPhiSeq
    split_ifs
    · exact le_max_right t 0
    · rw [max_eq_left ht]; positivity
  · unfold jachymskiCounterPhi
    rw [max_eq_left ht.le]
    exact ⟨half_pos ht, by linarith⟩
  · refine isRightUSCOn_of_continuous ?_ (Set.Ioi 0)
    unfold jachymskiCounterPhi
    fun_prop
  · intro b _ ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N + 1, fun n hn t ht ↦ ?_⟩
    have hne0 : n ≠ 0 := by omega
    rw [jachymskiCounterPhiSeq, ite_eq_right hne0, jachymskiCounterPhi,
      add_sub_cancel_left, abs_of_nonneg (by positivity)]
    have hpow_le : (1 / 2 : ℝ) ^ (n - 1) ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : N ≤ n - 1)
    exact hpow_le.trans_lt hN

/-- `jachymskiCounterMap` is a Leader contraction on $[0, 1]$ (for any $\varepsilon > 0$, choosing
$r \ge 2$ with $2^{-(r - 1)} < \varepsilon / 2$ and $\delta = \varepsilon / 2$ gives
$|x - y| < \varepsilon + \delta \implies |T^{[r]} x - T^{[r]} y| < \varepsilon$). -/
theorem isLeaderContraction_jachymskiCounterMap :
    IsLeaderContraction (dist : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ)
      jachymskiCounterMap := by
  intro ε hε
  obtain ⟨N, hN⟩ :=
    exists_pow_lt_of_lt_one (by positivity : 0 < ε / 4) (by norm_num : (1 / 2 : ℝ) < 1)
  let r : ℕ := N + 1
  have hr1 : 1 ≤ r := Nat.le_add_left 1 N
  refine ⟨ε / 2, half_pos hε, r, hr1, fun x y hxy ↦ ?_⟩
  have h1 := dist_iterate_jachymskiCounterMap_le hr1 x y
  rw [jachymskiCounterPhiSeq, ite_eq_right (by omega : r ≠ 0), max_eq_left dist_nonneg] at h1
  have hr_sub : r - 1 = N := by omega
  rw [hr_sub] at h1
  linarith

/-- Every Picard orbit of `jachymskiCounterMap` on $[0, 1]$ converges to $0$. -/
theorem tendsto_iterate_jachymskiCounterMap (x : Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n ↦ jachymskiCounterMap^[n] x) atTop (nhds ⟨0, by norm_num, by norm_num⟩) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  rw [Subtype.dist_eq, Real.dist_eq, coe_iterate_jachymskiCounterMap hn1 x]
  change |(_ : ℝ) - 0| < ε
  rw [sub_zero]
  split_ifs with hx0
  · rw [abs_of_nonneg (by positivity)]
    have hpow_le : (1 / 2 : ℝ) ^ (n - 1) ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact hpow_le.trans_lt hN
  · rw [abs_of_nonneg (mul_nonneg x.2.1 (by positivity))]
    have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hmul : (x : ℝ) * (1 / 2 : ℝ) ^ n ≤ 1 * (1 / 2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right x.2.2 (by positivity)
    linarith

/-- `jachymskiCounterMap` admits no fixed point in $[0, 1]$. -/
theorem not_isFixedPt_jachymskiCounterMap (z : Set.Icc (0 : ℝ) 1) :
    ¬ IsFixedPt jachymskiCounterMap z := by
  intro hz
  have hval : (jachymskiCounterMap z : ℝ) = (z : ℝ) := congrArg Subtype.val hz.eq
  rw [coe_jachymskiCounterMap] at hval
  split_ifs at hval with hz0
  · linarith
  · exact hz0 (by linarith)

/-- Summary of Example 4.1 (`\label{ex:counter}`, `manuscript.tex:528–534`): on the nonempty
compact (hence complete) metric space $[0, 1]$, `jachymskiCounterMap` is both an asymptotic Kirk
contraction and a Leader contraction with every Picard orbit converging to $0$, yet admits no fixed
point. -/
theorem jachymski_example_summary :
    IsAsymptoticKirkContraction dist jachymskiCounterPhiSeq jachymskiCounterPhi
        jachymskiCounterMap ∧
      IsLeaderContraction dist jachymskiCounterMap ∧
      (∀ x : Set.Icc (0 : ℝ) 1,
        Tendsto (fun n ↦ jachymskiCounterMap^[n] x) atTop (nhds ⟨0, by norm_num, by norm_num⟩)) ∧
      (∀ z : Set.Icc (0 : ℝ) 1, ¬ IsFixedPt jachymskiCounterMap z) :=
  ⟨isAsymptoticKirkContraction_jachymskiCounterMap,
   isLeaderContraction_jachymskiCounterMap,
   tendsto_iterate_jachymskiCounterMap,
   not_isFixedPt_jachymskiCounterMap⟩

end JachymskiExample

end Papers.arxiv_2507_05276
