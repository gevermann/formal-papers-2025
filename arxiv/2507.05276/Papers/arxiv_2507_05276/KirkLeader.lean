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
public import Papers.arxiv_2507_05276.LeaderContractions

import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic

/-!
# Asymptotic Kirk Contractions, Leader Contractions, and Uniform Orbit Convergence

This module formalizes under standard Lean axioms the core theory of asymptotic Kirk contractions,
their relationship to Meir–Keeler–Leader and Leader contractions, Picard orbit convergence, ball
invariance, finite-time ball retraction, and uniform convergence on bounded subsets from Hassan
Khandani, *A Study of Kirk's Asymptotic Contractions via Leader Contractions*
(`arXiv:2507.05276`), together with complete-space sharpness counterexamples and $b$-metric
bridges.

## Main declarations

- **Asymptotic Kirk contraction predicates**: `TendstoUniformlyOnIcc`,
  `tendstoUniformlyOnIcc_iff_tendstoUniformlyOn`, `IsAsymptoticKirkContraction`,
  `IsSubseqAsymptoticKirkContraction`,
  `IsAsymptoticKirkContraction.isSubseqAsymptoticKirkContraction`.
- **Meir–Keeler–Leader, Leader, and Picard orbit convergence**:
  `IsSubseqAsymptoticKirkContraction.isMKLeaderContraction`,
  `IsSubseqAsymptoticKirkContraction.isLeaderContraction_of_upperSemicontinuousOn`,
  `IsSubseqAsymptoticKirkContraction.isLeaderContraction_of_isNonExpansive`,
  `IsSubseqAsymptoticKirkContraction.isLeaderContraction_of_phiSeq_le`,
  `IsAsymptoticKirkContraction.tendsto_dist_iterate_zero`,
  `IsAsymptoticKirkContraction.cauchySeq_iterate`, `IsAsymptoticKirkContraction.hasBoundedOrbit`,
  `IsAsymptoticKirkContraction.exists_tendsto_iterate`,
  `IsAsymptoticKirkContraction.existsUnique_limit_iterate`.
- **Right-USC counterexample**: `KirkLeaderCounterSpace`, `kirkLeaderCounterMap`,
  `isAsymptoticKirkContraction_kirkLeaderCounterMap`,
  `not_isLeaderContraction_kirkLeaderCounterMap`, `not_mapsTo_ball_kirkLeaderCounterMap`.
- **Complete $b$-metric bridges ($s = 8/3 > 1$)**:
  `isAsymptoticKirkContraction_harmonicBMetric_shiftNat`,
  `isLeaderContraction_harmonicBMetric_shiftNat`, `hasClosedGraph_harmonicBMetric_shiftNat`,
  `hasCompleteGraph_harmonicBMetric_shiftNat`, `bMetric_kirkLeader_counterexample`.
- **Ball invariance, ball retraction, and uniform orbit convergence**:
  `IsAsymptoticKirkContraction.eventually_mapsTo_ball_of_upperSemicontinuousOn`,
  `IsAsymptoticKirkContraction.exists_iterate_image_ball_subset_of_upperSemicontinuousOn`,
  `IsAsymptoticKirkContraction.unique_fixedPt`,
  `IsAsymptoticKirkContraction.exists_iterate_mem_ball_of_upperSemicontinuousOn`,
  `IsAsymptoticKirkContraction.tendstoUniformlyOn_ball_of_upperSemicontinuousOn`,
  `IsAsymptoticKirkContraction.tendstoUniformlyOn_bounded_of_upperSemicontinuousOn`,
  `IsAsymptoticKirkContraction.existsUnique_fixedPt_and_tendstoUniformlyOn_bounded`.

## Source correspondence

- `manuscript.tex` (`arXiv:2507.05276`):
  - `\label{kirk_leader}` (lines 247–294) and `\label{sub_converge}` (lines 299–305):
    `IsAsymptoticKirkContraction`, `IsSubseqAsymptoticKirkContraction`,
    `IsSubseqAsymptoticKirkContraction.isMKLeaderContraction`,
    `IsSubseqAsymptoticKirkContraction.isLeaderContraction_of_upperSemicontinuousOn`,
    `IsSubseqAsymptoticKirkContraction.isLeaderContraction_of_phiSeq_le`,
    `IsAsymptoticKirkContraction.exists_tendsto_iterate`,
    `not_isLeaderContraction_kirkLeaderCounterMap`, `bMetric_kirkLeader_counterexample`.
  - `\label{invariant}` (lines 308–348), `\label{retract}` (lines 350–403), and
    `\label{thm:uniformly}` (lines 405–423):
    `IsAsymptoticKirkContraction.eventually_mapsTo_ball_of_upperSemicontinuousOn`,
    `not_mapsTo_ball_kirkLeaderCounterMap`, `IsAsymptoticKirkContraction.unique_fixedPt`,
    `IsAsymptoticKirkContraction.exists_iterate_mem_ball_of_upperSemicontinuousOn`,
    `IsAsymptoticKirkContraction.tendstoUniformlyOn_bounded_of_upperSemicontinuousOn`.

## Formalization Notes

- In `\label{kirk_leader}` (`manuscript.tex:247–294`) and `\label{sub_converge}`
  (`manuscript.tex:299–305`): (1) invoking `\label{mk_leader_is_leader}` (`manuscript.tex:293`)
  does not yield `IsLeaderContraction` under right-upper semicontinuity alone
  (`not_isLeaderContraction_kirkLeaderCounterMap`), whereas either
  `UpperSemicontinuousOn φ (Set.Ioi 0)` or $\varphi_n(t) \le t$ / non-expansiveness restores
  `IsLeaderContraction` on every $b$-metric space; (2) Picard orbit convergence fails on complete
  $b$-metric spaces with $s > 1$ (`bMetric_kirkLeader_counterexample`), requires completeness on
  metric spaces (`not_exists_tendsto_iterate_halfIocMap`), and holds unconditionally on complete
  metric spaces for full-sequence `IsAsymptoticKirkContraction`
  (`IsAsymptoticKirkContraction.exists_tendsto_iterate`).
- In `\label{invariant}` (`manuscript.tex:308–348`), line 335 requires upper semicontinuity from
  below on $(0, \varepsilon]$: under right-upper semicontinuity alone, open-ball invariance fails
  for all $n \ge 1$ (`not_mapsTo_ball_kirkLeaderCounterMap`), whereas under
  `UpperSemicontinuousOn φ (Set.Ioc 0 ε)` it holds on every $b$-metric space without needing
  $\varphi(0) = 0$
  (`IsAsymptoticKirkContraction.exists_iterate_mapsTo_bBall_of_upperSemicontinuousOn_Ioc`).
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace Papers.arxiv_2507_05276

/-! ### Uniform Convergence on Compact Intervals `[0, b]` and Asymptotic Kirk Contractions -/

section Definitions

variable {X : Type*}

/-- Uniform convergence of a sequence of real functions $(\varphi_n)_{n \in \mathbb{N}}$ to
$\varphi : \mathbb{R} \to \mathbb{R}$ on every compact interval $[0, b]$ with $b > 0$. -/
def TendstoUniformlyOnIcc (φSeq : ℕ → ℝ → ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ b > 0, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc 0 b, |φSeq n t - φ t| < ε

/-- Definitional unfolding of `TendstoUniformlyOnIcc`. -/
lemma tendstoUniformlyOnIcc_def (φSeq : ℕ → ℝ → ℝ) (φ : ℝ → ℝ) :
    TendstoUniformlyOnIcc φSeq φ =
      (∀ b > 0, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc 0 b, |φSeq n t - φ t| < ε) := rfl

@[grind =]
lemma tendstoUniformlyOnIcc_iff {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} :
    TendstoUniformlyOnIcc φSeq φ ↔
      ∀ b > 0, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc 0 b, |φSeq n t - φ t| < ε := Iff.rfl

/-- `TendstoUniformlyOnIcc φSeq φ` is equivalent to Mathlib's
`TendstoUniformlyOn φSeq φ atTop (Set.Icc 0 b)` for every $b > 0$. -/
theorem tendstoUniformlyOnIcc_iff_tendstoUniformlyOn {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} :
    TendstoUniformlyOnIcc φSeq φ ↔
      ∀ b > 0, TendstoUniformlyOn φSeq φ atTop (Set.Icc 0 b) := by
  refine forall₂_congr fun b _ ↦ ?_
  rw [Metric.tendstoUniformlyOn_iff]
  refine forall₂_congr fun ε _ ↦ ?_
  rw [Filter.eventually_atTop]
  refine exists_congr fun N ↦ forall₂_congr fun n _ ↦ forall₂_congr fun t _ ↦ ?_
  rw [Real.dist_eq, abs_sub_comm]

/-- `TendstoUniformlyOnIcc φSeq φ` is also equivalent to uniform convergence on `Set.Icc 0 b` for
every real number $b \in \mathbb{R}$. -/
theorem tendstoUniformlyOnIcc_iff_forall_Icc {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} :
    TendstoUniformlyOnIcc φSeq φ ↔
      ∀ b : ℝ, TendstoUniformlyOn φSeq φ atTop (Set.Icc 0 b) := by
  rw [tendstoUniformlyOnIcc_iff_tendstoUniformlyOn]
  refine ⟨fun h b ↦ (h (max b 1) (lt_of_lt_of_le zero_lt_one (le_max_right b 1))).mono
    (Set.Icc_subset_Icc_right (le_max_left b 1)), fun h b _ ↦ h b⟩

/-- Uniform threshold extraction on any interval $[0, b]$ (for arbitrary $b \in \mathbb{R}$). -/
theorem TendstoUniformlyOnIcc.exists_index {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ}
    (h : TendstoUniformlyOnIcc φSeq φ) (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc 0 b, |φSeq n t - φ t| < ε := by
  obtain ⟨N, hN⟩ := h (max b 1) (lt_of_lt_of_le zero_lt_one (le_max_right b 1)) ε hε
  exact ⟨N, fun n hn t ht ↦ hN n hn t ⟨ht.1, ht.2.trans (le_max_left b 1)⟩⟩

/-- Pointwise convergence at any $t \ge 0$ from `TendstoUniformlyOnIcc`. -/
theorem TendstoUniformlyOnIcc.tendsto_at {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ}
    (h : TendstoUniformlyOnIcc φSeq φ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n ↦ φSeq n t) atTop (nhds (φ t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := h.exists_index t hε
  exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn t ⟨ht, le_rfl⟩⟩

/-- Subsequence invariance of `TendstoUniformlyOnIcc` under any `StrictMono` index map. -/
theorem TendstoUniformlyOnIcc.subseq {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ}
    (h : TendstoUniformlyOnIcc φSeq φ) {ns : ℕ → ℕ} (hns : StrictMono ns) :
    TendstoUniformlyOnIcc (fun k ↦ φSeq (ns k)) φ := by
  intro b hb ε hε
  obtain ⟨N, hN⟩ := h b hb ε hε
  exact ⟨N, fun k hk t ht ↦ hN (ns k) (hk.trans (hns.id_le k)) t ht⟩

/-- Constant sequences $(\varphi)_{n \in \mathbb{N}}$ satisfy `TendstoUniformlyOnIcc`. -/
theorem tendstoUniformlyOnIcc_const (φ : ℝ → ℝ) : TendstoUniformlyOnIcc (fun _ ↦ φ) φ :=
  fun _ _ ε hε ↦ ⟨0, fun _ _ _ _ ↦ by simpa using hε⟩

/-- A mapping $T : X \to X$ is an *asymptotic Kirk contraction* with respect to
$d : X \to X \to \mathbb{R}$, control sequence $(\varphi_n)_{n \ge 1}$, and limit control function
$\varphi : \mathbb{R} \to \mathbb{R}$ if $\varphi$ and each $\varphi_n$ ($n \ge 1$) are
nonnegative on $[0, \infty)$, $0 < \varphi(t) < t$ for all $t > 0$, $\varphi$ is right-upper
semicontinuous on $(0, \infty)$, $\varphi_n \to \varphi$ uniformly on every compact interval
$[0, b]$ ($b > 0$), and $d(T^{[n]} x, T^{[n]} y) \le \varphi_n(d(x, y))$ for all $n \ge 1$ and
$x, y \in X$. -/
def IsAsymptoticKirkContraction (d : X → X → ℝ) (φSeq : ℕ → ℝ → ℝ) (φ : ℝ → ℝ)
    (T : X → X) : Prop :=
  (∀ t : ℝ, 0 ≤ t → 0 ≤ φ t) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 ≤ t → 0 ≤ φSeq n t) ∧
    (∀ t > 0, 0 < φ t ∧ φ t < t) ∧
    IsRightUSCOn φ (Set.Ioi 0) ∧
    TendstoUniformlyOnIcc φSeq φ ∧
    (∀ n : ℕ, 1 ≤ n → ∀ x y : X, d (T^[n] x) (T^[n] y) ≤ φSeq n (d x y))

/-- Definitional unfolding of `IsAsymptoticKirkContraction`. -/
lemma isAsymptoticKirkContraction_def (d : X → X → ℝ) (φSeq : ℕ → ℝ → ℝ) (φ : ℝ → ℝ) (T : X → X) :
    IsAsymptoticKirkContraction d φSeq φ T =
      ((∀ t : ℝ, 0 ≤ t → 0 ≤ φ t) ∧ (∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 ≤ t → 0 ≤ φSeq n t) ∧
        (∀ t > 0, 0 < φ t ∧ φ t < t) ∧ IsRightUSCOn φ (Set.Ioi 0) ∧
        TendstoUniformlyOnIcc φSeq φ ∧
        (∀ n : ℕ, 1 ≤ n → ∀ x y : X, d (T^[n] x) (T^[n] y) ≤ φSeq n (d x y))) := rfl

@[grind =]
lemma isAsymptoticKirkContraction_iff {d : X → X → ℝ} {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X} :
    IsAsymptoticKirkContraction d φSeq φ T ↔
      (∀ t : ℝ, 0 ≤ t → 0 ≤ φ t) ∧ (∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 ≤ t → 0 ≤ φSeq n t) ∧
        (∀ t > 0, 0 < φ t ∧ φ t < t) ∧ IsRightUSCOn φ (Set.Ioi 0) ∧
        TendstoUniformlyOnIcc φSeq φ ∧
        (∀ n : ℕ, 1 ≤ n → ∀ x y : X, d (T^[n] x) (T^[n] y) ≤ φSeq n (d x y)) := Iff.rfl

/-- Nonnegativity of $\varphi$ on $[0, \infty)$ for an `IsAsymptoticKirkContraction`. -/
lemma IsAsymptoticKirkContraction.phi_nonneg {d : X → X → ℝ} {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ}
    {T : X → X} (hT : IsAsymptoticKirkContraction d φSeq φ T) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ φ t :=
  hT.1 t ht

/-- Strict positivity $0 < \varphi(t)$ for $t > 0$. -/
lemma IsAsymptoticKirkContraction.phi_pos {d : X → X → ℝ} {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ}
    {T : X → X} (hT : IsAsymptoticKirkContraction d φSeq φ T) {t : ℝ} (ht : 0 < t) : 0 < φ t :=
  (hT.2.2.1 t ht).1

/-- Strict contractivity $\varphi(t) < t$ for $t > 0$. -/
lemma IsAsymptoticKirkContraction.phi_lt {d : X → X → ℝ} {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ}
    {T : X → X} (hT : IsAsymptoticKirkContraction d φSeq φ T) {t : ℝ} (ht : 0 < t) : φ t < t :=
  (hT.2.2.1 t ht).2

/-- Right-upper semicontinuity of $\varphi$ on $(0, \infty)$. -/
lemma IsAsymptoticKirkContraction.isRightUSCOn {d : X → X → ℝ} {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ}
    {T : X → X} (hT : IsAsymptoticKirkContraction d φSeq φ T) : IsRightUSCOn φ (Set.Ioi 0) :=
  hT.2.2.2.1

/-- Uniform convergence of $(\varphi_n)$ to $\varphi$ on compact intervals $[0, b]$. -/
lemma IsAsymptoticKirkContraction.tendstoUniformlyOnIcc {d : X → X → ℝ} {φSeq : ℕ → ℝ → ℝ}
    {φ : ℝ → ℝ} {T : X → X} (hT : IsAsymptoticKirkContraction d φSeq φ T) :
    TendstoUniformlyOnIcc φSeq φ := hT.2.2.2.2.1

/-- Asymptotic contraction bound $d(T^{[n]} x, T^{[n]} y) \le \varphi_n(d(x, y))$ for $n \ge 1$. -/
lemma IsAsymptoticKirkContraction.dist_iterate_le {d : X → X → ℝ} {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ}
    {T : X → X} (hT : IsAsymptoticKirkContraction d φSeq φ T) {n : ℕ} (hn : 1 ≤ n) (x y : X) :
    d (T^[n] x) (T^[n] y) ≤ φSeq n (d x y) := hT.2.2.2.2.2 n hn x y

/-- Subsequence variant of `IsAsymptoticKirkContraction`, requiring uniform convergence on compact
intervals $[0, b]$ ($b > 0$) along some strictly increasing index sequence
$(n_k)_{k \in \mathbb{N}}$. -/
def IsSubseqAsymptoticKirkContraction (d : X → X → ℝ) (φSeq : ℕ → ℝ → ℝ) (φ : ℝ → ℝ)
    (T : X → X) : Prop :=
  (∀ t : ℝ, 0 ≤ t → 0 ≤ φ t) ∧ (∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 ≤ t → 0 ≤ φSeq n t) ∧
    (∀ t > 0, 0 < φ t ∧ φ t < t) ∧ IsRightUSCOn φ (Set.Ioi 0) ∧
    (∃ ns : ℕ → ℕ, StrictMono ns ∧ TendstoUniformlyOnIcc (fun k ↦ φSeq (ns k)) φ) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ x y : X, d (T^[n] x) (T^[n] y) ≤ φSeq n (d x y))

/-- Definitional unfolding of `IsSubseqAsymptoticKirkContraction`. -/
lemma isSubseqAsymptoticKirkContraction_def (d : X → X → ℝ) (φSeq : ℕ → ℝ → ℝ) (φ : ℝ → ℝ)
    (T : X → X) :
    IsSubseqAsymptoticKirkContraction d φSeq φ T =
      ((∀ t : ℝ, 0 ≤ t → 0 ≤ φ t) ∧ (∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 ≤ t → 0 ≤ φSeq n t) ∧
        (∀ t > 0, 0 < φ t ∧ φ t < t) ∧ IsRightUSCOn φ (Set.Ioi 0) ∧
        (∃ ns : ℕ → ℕ, StrictMono ns ∧ TendstoUniformlyOnIcc (fun k ↦ φSeq (ns k)) φ) ∧
        (∀ n : ℕ, 1 ≤ n → ∀ x y : X, d (T^[n] x) (T^[n] y) ≤ φSeq n (d x y))) := rfl

@[grind =]
lemma isSubseqAsymptoticKirkContraction_iff {d : X → X → ℝ} {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ}
    {T : X → X} :
    IsSubseqAsymptoticKirkContraction d φSeq φ T ↔
      (∀ t : ℝ, 0 ≤ t → 0 ≤ φ t) ∧ (∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 ≤ t → 0 ≤ φSeq n t) ∧
        (∀ t > 0, 0 < φ t ∧ φ t < t) ∧ IsRightUSCOn φ (Set.Ioi 0) ∧
        (∃ ns : ℕ → ℕ, StrictMono ns ∧ TendstoUniformlyOnIcc (fun k ↦ φSeq (ns k)) φ) ∧
        (∀ n : ℕ, 1 ≤ n → ∀ x y : X, d (T^[n] x) (T^[n] y) ≤ φSeq n (d x y)) := Iff.rfl

/-- Every `IsAsymptoticKirkContraction` is an `IsSubseqAsymptoticKirkContraction` ($n_k = k$). -/
theorem IsAsymptoticKirkContraction.isSubseqAsymptoticKirkContraction {d : X → X → ℝ}
    {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction d φSeq φ T) :
    IsSubseqAsymptoticKirkContraction d φSeq φ T :=
  ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, ⟨id, strictMono_id, hT.2.2.2.2.1⟩, hT.2.2.2.2.2⟩

private lemma IsSubseqAsymptoticKirkContraction.phi_lt {d : X → X → ℝ} {φSeq : ℕ → ℝ → ℝ}
    {φ : ℝ → ℝ} {T : X → X} (hT : IsSubseqAsymptoticKirkContraction d φSeq φ T) {t : ℝ}
    (ht : 0 < t) : φ t < t := (hT.2.2.1 t ht).2

private lemma IsSubseqAsymptoticKirkContraction.isRightUSCOn {d : X → X → ℝ} {φSeq : ℕ → ℝ → ℝ}
    {φ : ℝ → ℝ} {T : X → X} (hT : IsSubseqAsymptoticKirkContraction d φSeq φ T) :
    IsRightUSCOn φ (Set.Ioi 0) := hT.2.2.2.1

private lemma IsSubseqAsymptoticKirkContraction.dist_iterate_le {d : X → X → ℝ} {φSeq : ℕ → ℝ → ℝ}
    {φ : ℝ → ℝ} {T : X → X} (hT : IsSubseqAsymptoticKirkContraction d φSeq φ T) {n : ℕ}
    (hn : 1 ≤ n) (x y : X) : d (T^[n] x) (T^[n] y) ≤ φSeq n (d x y) := hT.2.2.2.2.2 n hn x y

/-- Extracts a strictly increasing positive-valued subsequence $n_k \ge 1$ along which
$\varphi_{n_k} \to \varphi$ uniformly on every compact interval $[0, b]$ ($b > 0$). -/
theorem IsSubseqAsymptoticKirkContraction.mono_strictMono {d : X → X → ℝ} {φSeq : ℕ → ℝ → ℝ}
    {φ : ℝ → ℝ} {T : X → X} (hT : IsSubseqAsymptoticKirkContraction d φSeq φ T) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ (∀ k : ℕ, 1 ≤ ns k) ∧
      TendstoUniformlyOnIcc (fun k ↦ φSeq (ns k)) φ := by
  obtain ⟨ns, hmono, hunif⟩ := hT.2.2.2.2.1
  refine ⟨fun k ↦ ns (k + 1), hmono.comp (strictMono_id.add_const 1),
    fun k ↦ (Nat.le_add_left 1 k).trans (hmono.id_le (k + 1)),
    hunif.subseq (strictMono_id.add_const 1)⟩

end Definitions

/-! ### Meir–Keeler–Leader Contractions, Repaired Leader Implications, and Orbit Convergence -/

section KirkToLeaderAndConvergence

variable {X : Type*}

/-- Uniform-gap Meir–Keeler–Leader witness: for any `IsSubseqAsymptoticKirkContraction` and any
$\varepsilon > 0$, there exist $\eta > 0$, $\delta > 0$, and $r \ge 1$ such that
$\varepsilon \le d(x, y) < \varepsilon + \delta$ implies $d(T^{[r]} x, T^{[r]} y) < \varepsilon -
\eta$. -/
theorem IsSubseqAsymptoticKirkContraction.exists_mkLeader_gap {d : X → X → ℝ}
    {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsSubseqAsymptoticKirkContraction d φSeq φ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∃ δ > 0, ∃ r : ℕ, 1 ≤ r ∧
      ∀ x y : X, ε ≤ d x y → d x y < ε + δ → d (T^[r] x) (T^[r] y) < ε - η := by
  have hlt : φ ε < ε := hT.phi_lt hε
  let η : ℝ := (ε - φ ε) / 3
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨δ, hδ, hδφ⟩ := hT.isRightUSCOn.exists_delta hε (show φ ε < φ ε + η by linarith)
  obtain ⟨ns, _, hns1, hunif⟩ := hT.mono_strictMono
  obtain ⟨K, hK⟩ := hunif (ε + δ) (add_pos hε hδ) η hη
  refine ⟨η, hη, δ, hδ, ns K, hns1 K, fun x y hge hlt_d ↦ ?_⟩
  have h1 := hT.dist_iterate_le (hns1 K) x y
  have h2 := (abs_lt.mp (hK K le_rfl (d x y) ⟨hε.le.trans hge, hlt_d.le⟩)).2
  have h3 := hδφ (d x y) hge hlt_d
  have hη_def : η = (ε - φ ε) / 3 := rfl
  linarith

/-- Every subsequence asymptotic Kirk contraction is unconditionally a Meir–Keeler–Leader
contraction under right-upper semicontinuity of $\varphi$ alone. -/
theorem IsSubseqAsymptoticKirkContraction.isMKLeaderContraction {d : X → X → ℝ}
    {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsSubseqAsymptoticKirkContraction d φSeq φ T) :
    IsMKLeaderContraction d T := by
  intro ε hε
  obtain ⟨η, hη, δ, hδ, r, hr1, hr⟩ := hT.exists_mkLeader_gap hε
  exact ⟨δ, hδ, r, hr1, fun x y hge hlt ↦ (hr x y hge hlt).trans (by linarith)⟩

/-- Every asymptotic Kirk contraction is unconditionally a Meir–Keeler–Leader contraction under
right-upper semicontinuity of $\varphi$ alone. -/
theorem IsAsymptoticKirkContraction.isMKLeaderContraction {d : X → X → ℝ} {φSeq : ℕ → ℝ → ℝ}
    {φ : ℝ → ℝ} {T : X → X} (hT : IsAsymptoticKirkContraction d φSeq φ T) :
    IsMKLeaderContraction d T :=
  hT.isSubseqAsymptoticKirkContraction.isMKLeaderContraction

/-- **Repaired Subsequence Kirk-to-Leader Implication (Two-Sided USC Form)**: on any $b$-metric
space $(X, d)$, every subsequence asymptotic Kirk contraction whose limit control function
$\varphi$ is upper semicontinuous on $(0, \infty)$ is a Leader contraction. -/
theorem IsSubseqAsymptoticKirkContraction.isLeaderContraction_of_upperSemicontinuousOn {s : ℝ}
    {d : X → X → ℝ} (hd : BMetric.IsBMetric s d) {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsSubseqAsymptoticKirkContraction d φSeq φ T)
    (husc : UpperSemicontinuousOn φ (Set.Ioi 0)) :
    IsLeaderContraction d T := by
  intro ε hε
  have hlt : φ ε < ε := hT.phi_lt hε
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
    · linarith [hT.phi_lt ht_pos, min_le_right η₁ δ]
    · have hdist : dist t ε < δ₀ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [min_le_left δ₀ (ε / 2)], by linarith [min_le_left δ₀ (ε / 2)]⟩
      have hφt : φ t < φ ε + η₁ := hball ⟨hdist, ht_pos⟩
      have hη₁_def : η₁ = (ε - φ ε) / 2 := rfl
      linarith [min_le_left η₁ δ]
  obtain ⟨ns, _, hns1, hunif⟩ := hT.mono_strictMono
  obtain ⟨K, hK⟩ := hunif (ε + δ) (add_pos hε hδ) η hη
  refine ⟨δ, hδ, ns K, hns1 K, fun x y hxy_lt ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    rw [hd.self (T^[ns K] x)]
    exact hε
  · have hd_pos : 0 < d x y := hd.pos_of_ne hxy
    have h1 := hT.dist_iterate_le (hns1 K) x y
    have h2 := (abs_lt.mp (hK K le_rfl (d x y) ⟨hd_pos.le, hxy_lt.le⟩)).2
    linarith [hφ_bound (d x y) hd_pos hxy_lt]

/-- **Repaired Kirk-to-Leader Implication (Two-Sided USC Form)**: on any $b$-metric space $(X, d)$,
every asymptotic Kirk contraction with `UpperSemicontinuousOn φ (Set.Ioi 0)` is a Leader
contraction. -/
theorem IsAsymptoticKirkContraction.isLeaderContraction_of_upperSemicontinuousOn {s : ℝ}
    {d : X → X → ℝ} (hd : BMetric.IsBMetric s d) {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction d φSeq φ T)
    (husc : UpperSemicontinuousOn φ (Set.Ioi 0)) :
    IsLeaderContraction d T :=
  hT.isSubseqAsymptoticKirkContraction.isLeaderContraction_of_upperSemicontinuousOn hd husc

/-- **Repaired Subsequence Kirk-to-Leader Implication (Non-Expansive Form)**: every non-expansive
subsequence asymptotic Kirk contraction is a Leader contraction under right-upper semicontinuity
of $\varphi$ alone. -/
theorem IsSubseqAsymptoticKirkContraction.isLeaderContraction_of_isNonExpansive {d : X → X → ℝ}
    {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsSubseqAsymptoticKirkContraction d φSeq φ T) (hne : IsNonExpansive d T) :
    IsLeaderContraction d T :=
  hT.isMKLeaderContraction.isLeaderContraction_of_isNonExpansive hne

/-- **Repaired Kirk-to-Leader Implication (Non-Expansive Form)**: every non-expansive asymptotic
Kirk contraction is a Leader contraction under right-upper semicontinuity of $\varphi$ alone. -/
theorem IsAsymptoticKirkContraction.isLeaderContraction_of_isNonExpansive {d : X → X → ℝ}
    {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction d φSeq φ T) (hne : IsNonExpansive d T) :
    IsLeaderContraction d T :=
  hT.isMKLeaderContraction.isLeaderContraction_of_isNonExpansive hne

/-- **Repaired Subsequence Kirk-to-Leader Implication ($\varphi_n(t) \le t$ Form)**: on any
$b$-metric space $(X, d)$, if $\varphi_n(t) \le t$ for all $n \ge 1$ and $t > 0$ (as in Kirk's
original condition $\varphi_n(t) < t$), then every subsequence asymptotic Kirk contraction is a
Leader contraction under right-upper semicontinuity of $\varphi$ alone. -/
theorem IsSubseqAsymptoticKirkContraction.isLeaderContraction_of_phiSeq_le {s : ℝ}
    {d : X → X → ℝ} (hd : BMetric.IsBMetric s d) {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsSubseqAsymptoticKirkContraction d φSeq φ T)
    (hle : ∀ n : ℕ, 1 ≤ n → ∀ t > 0, φSeq n t ≤ t) :
    IsLeaderContraction d T := by
  refine hT.isMKLeaderContraction.isLeaderContraction_of_iterate_nonExpansive fun r hr1 x y ↦ ?_
  by_cases hxy : x = y
  · subst hxy
    rw [hd.self (T^[r] x), hd.self x]
  · exact (hT.dist_iterate_le hr1 x y).trans (hle r hr1 (d x y) (hd.pos_of_ne hxy))

/-- **Repaired Kirk-to-Leader Implication ($\varphi_n(t) \le t$ Form)**: on any $b$-metric space
$(X, d)$, if $\varphi_n(t) \le t$ for all $n \ge 1$ and $t > 0$, then every asymptotic Kirk
contraction is a Leader contraction under right-upper semicontinuity of $\varphi$ alone. -/
theorem IsAsymptoticKirkContraction.isLeaderContraction_of_phiSeq_le {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction d φSeq φ T)
    (hle : ∀ n : ℕ, 1 ≤ n → ∀ t > 0, φSeq n t ≤ t) :
    IsLeaderContraction d T :=
  hT.isSubseqAsymptoticKirkContraction.isLeaderContraction_of_phiSeq_le hd hle

/-- **Unconditional Asymptotic Equivalence of Picard Orbits**: on *any* $b$-metric space $(X, d)$,
every full-sequence asymptotic Kirk contraction satisfies $\lim_{n \to \infty} d(T^{[n]} x,
T^{[n]} y) = 0$ for all $x, y \in X$, under right-upper semicontinuity of $\varphi$ alone. -/
theorem IsAsymptoticKirkContraction.tendsto_dist_iterate_zero {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction d φSeq φ T) (x y : X) :
    Tendsto (fun n ↦ d (T^[n] x) (T^[n] y)) atTop (nhds 0) := by
  let a : ℕ → ℝ := fun n ↦ d (T^[n] x) (T^[n] y)
  let S : Set ℝ := {c : ℝ | 0 ≤ c ∧ ∃ N : ℕ, ∀ i ≥ N, a i < c}
  have hstep_ev : ∀ j : ℕ, ∀ c : ℝ, 0 < c → φ (a j) < c → c ∈ S := by
    intro j c hc_pos hφlt
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      (hT.tendstoUniformlyOnIcc.tendsto_at (hd.nonneg _ _)) (c - φ (a j)) (sub_pos.mpr hφlt)
    refine ⟨hc_pos.le, j + max N 1, fun i hi ↦ ?_⟩
    have hn1 : 1 ≤ i - j := by omega
    have hnN : N ≤ i - j := by omega
    have hij : i = (i - j) + j := by omega
    have hiter : a i ≤ φSeq (i - j) (a j) := by
      change d (T^[i] x) (T^[i] y) ≤ φSeq (i - j) (d (T^[j] x) (T^[j] y))
      conv_lhs => rw [hij, iterate_add_apply, iterate_add_apply]
      exact hT.dist_iterate_le hn1 (T^[j] x) (T^[j] y)
    have hclose := hN (i - j) hnN
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.mp hclose).2]
  have hS_ne : S.Nonempty := by
    have h0 : 0 ≤ φ (a 0) := hT.phi_nonneg (hd.nonneg x y)
    exact ⟨φ (a 0) + 1, hstep_ev 0 (φ (a 0) + 1) (by linarith) (by linarith)⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hc ↦ hc.1⟩
  have hα_zero : sInf S = 0 := by
    refine le_antisymm ?_ (le_csInf hS_ne fun _ hc ↦ hc.1)
    by_contra hnot
    have hα_pos : 0 < sInf S := lt_of_not_ge hnot
    have hφα_lt : φ (sInf S) < sInf S := hT.phi_lt hα_pos
    let mid : ℝ := (φ (sInf S) + sInf S) / 2
    have hmid_pos : 0 < mid := by dsimp [mid]; linarith [hT.phi_pos hα_pos]
    obtain ⟨δ, hδ, hδφ⟩ := hT.isRightUSCOn.exists_delta hα_pos (show φ (sInf S) < mid by
      dsimp [mid]; linarith)
    obtain ⟨c, ⟨_, N, hN⟩, hc_lt⟩ :=
      exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right (sInf S) hδ)
    have haN_lt : a N < sInf S + δ := (hN N le_rfl).trans hc_lt
    rcases le_or_gt (a N) (sInf S) with haN_le | haN_gt
    · rcases eq_or_lt_of_le (hd.nonneg (T^[N] x) (T^[N] y)) with haN_zero | haN_pos
      · have heq : T^[N] x = T^[N] y := hd.eq_zero_iff.mp haN_zero.symm
        have hhalf_mem : sInf S / 2 ∈ S := by
          refine ⟨(half_pos hα_pos).le, N, fun i hi ↦ ?_⟩
          have hij : i = (i - N) + N := by omega
          change d (T^[i] x) (T^[i] y) < sInf S / 2
          rw [hij, iterate_add_apply, iterate_add_apply, heq, hd.self]
          exact half_pos hα_pos
        linarith [csInf_le hS_bdd hhalf_mem]
      · have hφaN_lt : φ (a N) < sInf S := (hT.phi_lt haN_pos).trans_le haN_le
        let c' : ℝ := (φ (a N) + sInf S) / 2
        have hc'_mem : c' ∈ S := hstep_ev N c' (by dsimp [c']; linarith [hT.phi_pos haN_pos])
          (by dsimp [c']; linarith)
        have hle := csInf_le hS_bdd hc'_mem
        dsimp [c'] at hle
        linarith
    · have hmid_mem : mid ∈ S := hstep_ev N mid hmid_pos (hδφ (a N) haN_gt.le haN_lt)
      have hle := csInf_le hS_bdd hmid_mem
      dsimp [mid] at hle
      linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨c, ⟨_, N, hN⟩, hc_lt⟩ := exists_lt_of_csInf_lt hS_ne (hα_zero.symm ▸ hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)]
  exact (hN n hn).trans hc_lt

/-- Fixed points of an asymptotic Kirk contraction on any $b$-metric space are unique. -/
theorem IsAsymptoticKirkContraction.eq_of_isFixedPt {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction d φSeq φ T) {x y : X} (hx : IsFixedPt T x)
    (hy : IsFixedPt T y) : x = y := by
  have htend := hT.tendsto_dist_iterate_zero hd x y
  have hconst : (fun n ↦ d (T^[n] x) (T^[n] y)) = fun _ ↦ d x y :=
    funext fun n ↦ by rw [hx.iterate n, hy.iterate n]
  rw [hconst] at htend
  exact hd.eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds htend)

/-- Fixed points of an asymptotic Kirk contraction on a metric space are unique. -/
theorem IsAsymptoticKirkContraction.unique_fixedPt [MetricSpace X] {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ}
    {T : X → X} (hT : IsAsymptoticKirkContraction dist φSeq φ T) {x y : X} (hx : IsFixedPt T x)
    (hy : IsFixedPt T y) : x = y :=
  hT.eq_of_isFixedPt BMetric.isBMetric_dist hx hy

/-- On any $b$-metric space, if one Picard orbit $T^{[n]} x_0$ of an asymptotic Kirk contraction
converges to $z$, then every Picard orbit $T^{[n]} x$ converges to $z$. -/
theorem IsAsymptoticKirkContraction.convergesTo_of_convergesTo_orbit {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction d φSeq φ T) {x₀ z : X}
    (hz : BMetric.ConvergesTo d (fun n ↦ T^[n] x₀) z) (x : X) :
    BMetric.ConvergesTo d (fun n ↦ T^[n] x) z := by
  rw [hd.convergesTo_iff_eps]
  intro ε hε
  have hη : 0 < ε / (2 * s) := div_pos hε (mul_pos (by norm_num) hd.pos)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hT.tendsto_dist_iterate_zero hd x x₀) _ hη
  obtain ⟨N₂, hN₂⟩ := (hd.convergesTo_iff_eps.mp hz) _ hη
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 : d (T^[n] x) (T^[n] x₀) < ε / (2 * s) := by
    simpa [Real.dist_eq, abs_of_nonneg (hd.nonneg _ _)] using hN₁ n ((le_max_left _ _).trans hn)
  have h2 : d (T^[n] x₀) z < ε / (2 * s) := hN₂ n ((le_max_right _ _).trans hn)
  have htri : d (T^[n] x) z ≤ s * (d (T^[n] x) (T^[n] x₀) + d (T^[n] x₀) z) :=
    hd.triangle (T^[n] x) z (T^[n] x₀)
  have hmul : s * (d (T^[n] x) (T^[n] x₀) + d (T^[n] x₀) z) < s * (2 * (ε / (2 * s))) :=
    mul_lt_mul_of_pos_left (by linarith) hd.pos
  have heq : s * (2 * (ε / (2 * s))) = ε := by field_simp [hd.pos.ne']
  linarith

/-- **Unconditional Cauchy Orbit Theorem for Asymptotic Kirk Contractions**: on a metric space,
every Picard orbit $(T^{[n]} x)_{n \in \mathbb{N}}$ of a full-sequence asymptotic Kirk contraction
is Cauchy under right-upper semicontinuity of $\varphi$ alone. -/
theorem IsAsymptoticKirkContraction.cauchySeq_iterate [MetricSpace X] {φSeq : ℕ → ℝ → ℝ}
    {φ : ℝ → ℝ} {T : X → X} (hT : IsAsymptoticKirkContraction dist φSeq φ T) (x : X) :
    CauchySeq (fun n ↦ T^[n] x) := by
  classical
  rw [Metric.cauchySeq_iff]
  by_contra hnot
  push Not at hnot
  obtain ⟨ε₀, hε₀, hbad₀⟩ := hnot
  let ε : ℝ := ε₀ / 2
  have hε : 0 < ε := half_pos hε₀
  obtain ⟨η, hη, δ, hδ, r, _, hr⟩ := hT.isSubseqAsymptoticKirkContraction.exists_mkLeader_gap hε
  let stepTol : ℝ := min ε δ
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    (hT.tendsto_dist_iterate_zero BMetric.isBMetric_dist x (T x)) stepTol (lt_min hε hδ)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
    (hT.tendsto_dist_iterate_zero BMetric.isBMetric_dist x (T^[r] x)) (η / 2) (half_pos hη)
  let N : ℕ := max N₁ N₂
  obtain ⟨m₁, hm₁, m₂, hm₂, hdist_ge⟩ := hbad₀ N
  have hex_pair : ∃ m : ℕ, N ≤ m ∧ ∃ p : ℕ, m < p ∧ ε ≤ dist (T^[m] x) (T^[p] x) := by
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact ⟨m₁, hm₁, m₂, hlt, by dsimp [ε]; linarith⟩
    · simp at hdist_ge; linarith
    · rw [dist_comm] at hdist_ge
      exact ⟨m₂, hm₂, m₁, hgt, by dsimp [ε]; linarith⟩
  obtain ⟨m, hmN, hex_p⟩ := hex_pair
  let p : ℕ := Nat.find hex_p
  have hp_spec : m < p ∧ ε ≤ dist (T^[m] x) (T^[p] x) := Nat.find_spec hex_p
  have hstep_at : ∀ k ≥ N₁, dist (T^[k] x) (T^[k + 1] x) < stepTol := fun k hk ↦ by
    have h := hN₁ k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, ← iterate_succ_apply] at h
  have hr_at : ∀ k ≥ N₂, dist (T^[k] x) (T^[r] (T^[k] x)) < η / 2 := fun k hk ↦ by
    have h := hN₂ k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, ← iterate_add_apply,
      Nat.add_comm k r, iterate_add_apply] at h
  have hp_gt_succ : m + 1 < p := by
    by_contra hle
    have heq : p = m + 1 := by omega
    rw [heq] at hp_spec
    linarith [hp_spec.2, hstep_at m ((le_max_left _ _).trans hmN), min_le_left ε δ]
  have hprev_not := Nat.find_min hex_p (by omega : p - 1 < p)
  push Not at hprev_not
  have hprev_dist : dist (T^[m] x) (T^[p - 1] x) < ε := hprev_not (by omega : m < p - 1)
  have hstep_prev : dist (T^[p - 1] x) (T^[p] x) < stepTol := by
    have h := hstep_at (p - 1) ((le_max_left _ _).trans (hmN.trans (by omega : m ≤ p - 1)))
    have hp_eq : p - 1 + 1 = p := by omega
    rwa [hp_eq] at h
  have hlt_εδ : dist (T^[m] x) (T^[p] x) < ε + δ := by
    linarith [dist_triangle (T^[m] x) (T^[p - 1] x) (T^[p] x), min_le_right ε δ]
  have hcontr := hr (T^[m] x) (T^[p] x) hp_spec.2 hlt_εδ
  have hm_r := hr_at m ((le_max_right _ _).trans hmN)
  have hp_r := hr_at p ((le_max_right _ _).trans (hmN.trans hp_spec.1.le))
  have htri1 := dist_triangle (T^[m] x) (T^[r] (T^[m] x)) (T^[p] x)
  have htri2 := dist_triangle (T^[r] (T^[m] x)) (T^[r] (T^[p] x)) (T^[p] x)
  rw [dist_comm (T^[r] (T^[p] x)) (T^[p] x)] at htri2
  linarith [hp_spec.2]

/-- Every Picard orbit of an asymptotic Kirk contraction on a metric space is bounded under
right-upper semicontinuity of $\varphi$ alone. -/
theorem IsAsymptoticKirkContraction.isBounded_picardOrbit [MetricSpace X] {φSeq : ℕ → ℝ → ℝ}
    {φ : ℝ → ℝ} {T : X → X} (hT : IsAsymptoticKirkContraction dist φSeq φ T) (x : X) :
    Bornology.IsBounded (picardOrbit T x) :=
  (hT.cauchySeq_iterate x).isBounded_range

/-- Every asymptotic Kirk contraction on a nonempty metric space automatically has a bounded orbit
under right-upper semicontinuity of $\varphi$ alone. -/
theorem IsAsymptoticKirkContraction.hasBoundedOrbit [MetricSpace X] [Nonempty X]
    {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction dist φSeq φ T) :
    HasBoundedOrbit dist T := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact hasBoundedOrbit_dist_iff.mpr ⟨x₀, hT.isBounded_picardOrbit x₀⟩

/-- **Unconditional Picard Orbit Convergence for Asymptotic Kirk Contractions**: on a complete
metric space, every Picard sequence $(T^{[n]} x)_{n \in \mathbb{N}}$ of an asymptotic Kirk
contraction converges to some point $z \in X$ under right-upper semicontinuity of $\varphi$
alone. -/
theorem IsAsymptoticKirkContraction.exists_tendsto_iterate [MetricSpace X] [CompleteSpace X]
    {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction dist φSeq φ T) (x : X) :
    ∃ z : X, Tendsto (fun n ↦ T^[n] x) atTop (nhds z) :=
  cauchySeq_tendsto_of_complete (hT.cauchySeq_iterate x)

/-- On a nonempty complete metric space, there exists a unique common limit $z \in X$ toward which
every Picard sequence $(T^{[n]} x)_{n \in \mathbb{N}}$ of an asymptotic Kirk contraction converges
under right-upper semicontinuity of $\varphi$ alone. -/
theorem IsAsymptoticKirkContraction.existsUnique_limit_iterate [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction dist φSeq φ T) :
    ∃! z : X, ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (nhds z) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨z, hz₀⟩ := hT.exists_tendsto_iterate x₀
  refine ⟨z, fun x ↦ BMetric.convergesTo_dist_iff.mp
    (hT.convergesTo_of_convergesTo_orbit BMetric.isBMetric_dist
      (BMetric.convergesTo_dist_iff.mpr hz₀) x),
    fun w hw ↦ tendsto_nhds_unique (hw x₀) hz₀⟩

/-- On any nonempty metric space, every asymptotic Kirk contraction with a complete graph admits a
unique contractive fixed point under right-upper semicontinuity of $\varphi$ alone. -/
theorem IsAsymptoticKirkContraction.existsUnique_contractiveFixedPt_of_hasCompleteGraph
    [MetricSpace X] [Nonempty X] {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction dist φSeq φ T) (hG : HasCompleteGraph dist T) :
    ∃! z : X, IsContractiveFixedPt dist T z := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨z, hfix, hz₀⟩ :=
    hG.exists_tendsto_and_isFixedPt_of_cauchySeq_iterate (hT.cauchySeq_iterate x₀)
  have hz : ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (nhds z) := fun x ↦
    BMetric.convergesTo_dist_iff.mp
      (hT.convergesTo_of_convergesTo_orbit BMetric.isBMetric_dist
        (BMetric.convergesTo_dist_iff.mpr hz₀) x)
  have hcfp : IsContractiveFixedPt dist T z := isContractiveFixedPt_dist_iff.mpr ⟨hfix, hz⟩
  exact ⟨z, hcfp, fun w hw ↦ hw.unique BMetric.isBMetric_dist hcfp⟩

/-- On a nonempty complete metric space, every asymptotic Kirk contraction with a sequentially
closed graph admits a unique contractive fixed point under right-upper semicontinuity of $\varphi$
alone. -/
theorem IsAsymptoticKirkContraction.existsUnique_contractiveFixedPt_of_hasClosedGraph
    [MetricSpace X] [CompleteSpace X] [Nonempty X] {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction dist φSeq φ T) (hG : HasClosedGraph dist T) :
    ∃! z : X, IsContractiveFixedPt dist T z :=
  hT.existsUnique_contractiveFixedPt_of_hasCompleteGraph hG.hasCompleteGraph

/-- Every continuous asymptotic Kirk contraction on a nonempty complete metric space admits a
unique contractive fixed point under right-upper semicontinuity of $\varphi$ alone. -/
theorem IsAsymptoticKirkContraction.existsUnique_contractiveFixedPt_of_continuous [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction dist φSeq φ T) (hc : Continuous T) :
    ∃! z : X, IsContractiveFixedPt dist T z :=
  hT.existsUnique_contractiveFixedPt_of_hasCompleteGraph (hasCompleteGraph_of_continuous hc)

/-- Subsequence Picard orbit convergence on a complete metric space when $\varphi$ is upper
semicontinuous on $(0, \infty)$. -/
theorem IsSubseqAsymptoticKirkContraction.exists_tendsto_iterate_of_upperSemicontinuousOn
    [MetricSpace X] [CompleteSpace X] {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsSubseqAsymptoticKirkContraction dist φSeq φ T)
    (husc : UpperSemicontinuousOn φ (Set.Ioi 0)) (x : X) :
    ∃ z : X, Tendsto (fun n ↦ T^[n] x) atTop (nhds z) :=
  (hT.isLeaderContraction_of_upperSemicontinuousOn BMetric.isBMetric_dist husc)
    |>.exists_tendsto_iterate x

/-- Subsequence Picard orbit convergence on a complete metric space when $\varphi_n(t) \le t$ for
all $n \ge 1$ and $t > 0$, under right-upper semicontinuity of $\varphi$ alone. -/
theorem IsSubseqAsymptoticKirkContraction.exists_tendsto_iterate_of_phiSeq_le [MetricSpace X]
    [CompleteSpace X] {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsSubseqAsymptoticKirkContraction dist φSeq φ T)
    (hle : ∀ n : ℕ, 1 ≤ n → ∀ t > 0, φSeq n t ≤ t) (x : X) :
    ∃ z : X, Tendsto (fun n ↦ T^[n] x) atTop (nhds z) :=
  (hT.isLeaderContraction_of_phiSeq_le BMetric.isBMetric_dist hle).exists_tendsto_iterate x

end KirkToLeaderAndConvergence

/-! ### Complete Metric Space Counterexample Under Right-Upper Semicontinuity Alone -/

section RightUSCKirkLeaderCounterexample

/-- Carrier of the complete discrete spider metric space refuting both the unamended implication
`IsAsymptoticKirkContraction → IsLeaderContraction` and eventual open-ball invariance when
$\varphi$ is only right-upper semicontinuous: a base point `base` together with finite chains
`node r j` ($r \ge 1$, $0 \le j \le r$). -/
inductive KirkLeaderCounterSpace : Type
  | base : KirkLeaderCounterSpace
  | node (r j : ℕ) (hr : 1 ≤ r) (hj : j ≤ r) : KirkLeaderCounterSpace
  deriving DecidableEq

private abbrev kBase : KirkLeaderCounterSpace := KirkLeaderCounterSpace.base
private abbrev kNode (r j : ℕ) (hr : 1 ≤ r) (hj : j ≤ r) : KirkLeaderCounterSpace :=
  KirkLeaderCounterSpace.node r j hr hj

/-- Radial weight $w(x)$ from `base` in `KirkLeaderCounterSpace`: $w(\mathrm{base}) = 0$ and
$w(\mathrm{node}\ r\ j) = 1 - \frac{r - j}{16 r^2} \in [\frac{15}{16}, 1]$. -/
noncomputable def kirkLeaderCounterWeight : KirkLeaderCounterSpace → ℝ
  | .base => 0
  | .node r j _ _ => 1 - ((r - j : ℕ) : ℝ) / (16 * (r : ℝ) ^ 2)

/-- Spider metric distance on `KirkLeaderCounterSpace`: $0$ on the diagonal and $w(x) + w(y)$ off
the diagonal. -/
noncomputable def kirkLeaderCounterDist (x y : KirkLeaderCounterSpace) : ℝ :=
  if x = y then 0 else kirkLeaderCounterWeight x + kirkLeaderCounterWeight y

private lemma kirkLeaderCounterWeight_bounds {r j : ℕ} (hr : 1 ≤ r) (hj : j ≤ r) :
    (15 / 16 : ℝ) ≤ kirkLeaderCounterWeight (kNode r j hr hj) ∧
      kirkLeaderCounterWeight (kNode r j hr hj) ≤ 1 := by
  dsimp [kNode, kirkLeaderCounterWeight]
  have hr_one : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < 16 * (r : ℝ) ^ 2 := by positivity
  have hsub_le : ((r - j : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r j
  have hdiv_nn : 0 ≤ ((r - j : ℕ) : ℝ) / (16 * (r : ℝ) ^ 2) :=
    div_nonneg (Nat.cast_nonneg _) hr_pos.le
  have hdiv_le : ((r - j : ℕ) : ℝ) / (16 * (r : ℝ) ^ 2) ≤ 1 / 16 := by
    rw [div_le_iff₀ hr_pos]; nlinarith
  exact ⟨by linarith, by linarith⟩

private lemma kirkLeaderCounterWeight_nonneg (x : KirkLeaderCounterSpace) :
    0 ≤ kirkLeaderCounterWeight x := by
  cases x with
  | base => exact le_rfl
  | node r j hr hj => linarith [(kirkLeaderCounterWeight_bounds hr hj).1]

private lemma kirkLeaderCounterWeight_le_one (x : KirkLeaderCounterSpace) :
    kirkLeaderCounterWeight x ≤ 1 := by
  cases x with
  | base => norm_num [kirkLeaderCounterWeight]
  | node r j hr hj => exact (kirkLeaderCounterWeight_bounds hr hj).2

private lemma kirkLeaderCounterWeight_lt_one_of_lt {r j : ℕ} (hr : 1 ≤ r) (hj : j ≤ r)
    (hlt : j < r) : kirkLeaderCounterWeight (kNode r j hr hj) < 1 := by
  dsimp [kNode, kirkLeaderCounterWeight]
  have hsub_pos : (0 : ℝ) < ((r - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
  have hpos : (0 : ℝ) < ((r - j : ℕ) : ℝ) / (16 * (r : ℝ) ^ 2) := by positivity
  linarith

private lemma kirkLeaderCounterWeight_eq_one_iff {r j : ℕ} (hr : 1 ≤ r) (hj : j ≤ r) :
    kirkLeaderCounterWeight (kNode r j hr hj) = 1 ↔ j = r := by
  dsimp [kNode, kirkLeaderCounterWeight]
  have hr_ne : (16 * (r : ℝ) ^ 2) ≠ 0 := by positivity
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have hdiv : ((r - j : ℕ) : ℝ) / (16 * (r : ℝ) ^ 2) = 0 := by linarith
  have hnat : r - j = 0 := Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_right hr_ne)
  omega

private lemma kirkLeaderCounterDist_ge_of_ne {x y : KirkLeaderCounterSpace} (hxy : x ≠ y) :
    (15 / 16 : ℝ) ≤ kirkLeaderCounterDist x y := by
  rw [kirkLeaderCounterDist, ite_eq_right hxy]
  cases x with
  | base =>
    cases y with
    | base => exact absurd rfl hxy
    | node r j hr hj =>
      have h0 : kirkLeaderCounterWeight kBase = 0 := rfl
      linarith [(kirkLeaderCounterWeight_bounds hr hj).1]
  | node r j hr hj =>
    linarith [(kirkLeaderCounterWeight_bounds hr hj).1, kirkLeaderCounterWeight_nonneg y]

noncomputable instance instMetricSpaceKirkLeaderCounterSpace :
    MetricSpace KirkLeaderCounterSpace where
  dist := kirkLeaderCounterDist
  dist_self x := by simp [kirkLeaderCounterDist]
  dist_comm x y := by
    dsimp [kirkLeaderCounterDist]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy), add_comm]
  dist_triangle x y z := by
    dsimp [kirkLeaderCounterDist]
    by_cases hxz : x = z
    · subst hxz; rw [ite_eq_left rfl]
      split_ifs <;> linarith [kirkLeaderCounterWeight_nonneg x, kirkLeaderCounterWeight_nonneg y]
    · rw [ite_eq_right hxz]
      by_cases hxy : x = y
      · subst hxy; rw [ite_eq_left rfl, ite_eq_right hxz]; linarith
      · by_cases hyz : y = z
        · subst hyz; rw [ite_eq_right hxz, ite_eq_left rfl]; linarith
        · rw [ite_eq_right hxy, ite_eq_right hyz]; linarith [kirkLeaderCounterWeight_nonneg y]
  eq_of_dist_eq_zero {_ _} h0 := by
    by_contra hne; linarith [kirkLeaderCounterDist_ge_of_ne hne]

private lemma dist_kirkLeader_eq (x y : KirkLeaderCounterSpace) :
    dist x y = kirkLeaderCounterDist x y := rfl

private lemma dist_node_base (r j : ℕ) (hr : 1 ≤ r) (hj : j ≤ r) :
    dist (kNode r j hr hj) kBase = kirkLeaderCounterWeight (kNode r j hr hj) := by
  rw [dist_kirkLeader_eq, kirkLeaderCounterDist, ite_eq_right (fun h ↦ by cases h)]
  have h0 : kirkLeaderCounterWeight kBase = 0 := rfl
  linarith

instance instDiscreteTopologyKirkLeaderCounterSpace : DiscreteTopology KirkLeaderCounterSpace :=
  DiscreteTopology.of_forall_le_dist (by norm_num : (0 : ℝ) < 15 / 16) fun {_ _} hxy ↦
    kirkLeaderCounterDist_ge_of_ne hxy

instance instCompleteSpaceKirkLeaderCounterSpace : CompleteSpace KirkLeaderCounterSpace := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (15 / 16) (by norm_num)
  refine ⟨u N, Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨N, fun n hn ↦ ?_⟩⟩
  have hlt := hN n hn N le_rfl
  have heq : u n = u N := by
    by_contra hne
    rw [dist_kirkLeader_eq] at hlt
    linarith [kirkLeaderCounterDist_ge_of_ne hne]
  simpa [heq] using hε

instance instNontrivialKirkLeaderCounterSpace : Nontrivial KirkLeaderCounterSpace :=
  ⟨kBase, kNode 1 0 le_rfl (Nat.zero_le 1), fun h ↦ by cases h⟩

/-- Shift-and-reset self-mapping on `KirkLeaderCounterSpace`: fixes `base`, advances `node r j` to
`node r (j + 1)` for $j < r$, and sends `node r r` to `base`. -/
def kirkLeaderCounterMap : KirkLeaderCounterSpace → KirkLeaderCounterSpace
  | .base => .base
  | .node r j hr _ =>
    if hlt : j < r then .node r (j + 1) hr (Nat.succ_le_of_lt hlt) else .base

/-- `kirkLeaderCounterMap` is continuous on `KirkLeaderCounterSpace`. -/
theorem continuous_kirkLeaderCounterMap : Continuous kirkLeaderCounterMap :=
  continuous_of_discreteTopology

/-- `base` is a fixed point of `kirkLeaderCounterMap`. -/
theorem isFixedPt_kirkLeaderCounterMap_base : IsFixedPt kirkLeaderCounterMap .base := rfl

private lemma iterate_kirkLeaderCounterMap_base (n : ℕ) :
    kirkLeaderCounterMap^[n] kBase = kBase :=
  isFixedPt_kirkLeaderCounterMap_base.iterate n

private lemma iterate_kirkLeaderCounterMap_node (n r j : ℕ) (hr : 1 ≤ r) (hj : j ≤ r) :
    kirkLeaderCounterMap^[n] (kNode r j hr hj) =
      if hle : j + n ≤ r then kNode r (j + n) hr hle else kBase := by
  induction n generalizing j with
  | zero => simp only [Function.iterate_zero, id_eq, Nat.add_zero, hj, ↓reduceDIte]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    dsimp [kNode, kirkLeaderCounterMap]
    split_ifs with hlt hle1 hle2
    · rw [ih (j + 1) (Nat.succ_le_of_lt hlt), dite_eq_left (by omega : j + 1 + n ≤ r)]
      congr 1; omega
    · rw [ih (j + 1) (Nat.succ_le_of_lt hlt), dite_eq_right (by omega : ¬ j + 1 + n ≤ r)]
    · omega
    · exact iterate_kirkLeaderCounterMap_base n

/-- `base` is a contractive fixed point of `kirkLeaderCounterMap` (every Picard orbit reaches
`base` in finitely many steps). -/
theorem isContractiveFixedPt_kirkLeaderCounterMap_base :
    IsContractiveFixedPt dist kirkLeaderCounterMap .base := by
  rw [isContractiveFixedPt_dist_iff]
  refine ⟨isFixedPt_kirkLeaderCounterMap_base, fun x ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  cases x with
  | base => exact ⟨0, fun n _ ↦ by simpa [iterate_kirkLeaderCounterMap_base n] using hε⟩
  | node r j hr hj =>
    refine ⟨r + 1, fun n hn ↦ ?_⟩
    rw [iterate_kirkLeaderCounterMap_node n r j hr hj, dite_eq_right (by omega), dist_self]
    exact hε

/-- Explicit right-continuous control function $\varphi : \mathbb{R} \to \mathbb{R}$ with downward
jumps at $t = 1$ and $t = 2$. -/
noncomputable def kirkLeaderCounterPhi (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t < 1 then t - t * (1 - t) ^ 2
  else if t < 2 then t - (1 / 4 : ℝ) * (2 - t) ^ 2
  else (3 / 4 : ℝ) * t

/-- Uniformly converging control sequence $\varphi_n(t) = \varphi(t) + \frac{2}{n + 1}$ for $t > 0$
and $\varphi_n(t) = 0$ for $t \le 0$. -/
noncomputable def kirkLeaderCounterPhiSeq (n : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else kirkLeaderCounterPhi t + 2 / ((n : ℝ) + 1)

/-- `kirkLeaderCounterPhi 0 = 0`. -/
@[simp]
lemma kirkLeaderCounterPhi_zero : kirkLeaderCounterPhi 0 = 0 := by simp [kirkLeaderCounterPhi]

private lemma kirkLeaderCounterPhi_pos_and_lt {t : ℝ} (ht : 0 < t) :
    0 < kirkLeaderCounterPhi t ∧ kirkLeaderCounterPhi t < t := by
  unfold kirkLeaderCounterPhi
  rw [ite_eq_right (not_le.mpr ht)]
  split_ifs with h1 h2
  · have hsq : 0 < (1 - t) ^ 2 ∧ (1 - t) ^ 2 < 1 := ⟨sq_pos_of_pos (sub_pos.mpr h1), by nlinarith⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · have hge1 : 1 ≤ t := not_lt.mp h1
    have hsq : 0 < (2 - t) ^ 2 ∧ (2 - t) ^ 2 ≤ 1 := ⟨sq_pos_of_pos (sub_pos.mpr h2), by nlinarith⟩
    exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith [not_lt.mp h2], by linarith [not_lt.mp h2]⟩

private lemma kirkLeaderCounterPhi_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ kirkLeaderCounterPhi t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · exact (kirkLeaderCounterPhi_pos_and_lt hpos).1.le

private lemma isRightUSCOn_kirkLeaderCounterPhi :
    IsRightUSCOn kirkLeaderCounterPhi (Set.Ioi 0) := by
  intro t ht a ha
  change 0 < t at ht
  have hcont : ContinuousWithinAt kirkLeaderCounterPhi (Set.Ici t) t := by
    rcases lt_or_ge t 1 with ht1 | ht1
    · refine (by fun_prop : ContinuousWithinAt (fun s : ℝ ↦ s - s * (1 - s) ^ 2)
          (Set.Ici t) t).congr_of_eventuallyEq ?_
        (by unfold kirkLeaderCounterPhi; rw [ite_eq_right (not_le.mpr ht), ite_eq_left ht1])
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds ht1)] with s hs_ge hs_lt
      unfold kirkLeaderCounterPhi
      rw [ite_eq_right (not_le.mpr (lt_of_lt_of_le ht (mem_Ici.mp hs_ge))),
        ite_eq_left (mem_Iio.mp hs_lt)]
    · rcases lt_or_ge t 2 with ht2 | ht2
      · refine (by fun_prop : ContinuousWithinAt (fun s : ℝ ↦ s - (1 / 4 : ℝ) * (2 - s) ^ 2)
            (Set.Ici t) t).congr_of_eventuallyEq ?_
          (by unfold kirkLeaderCounterPhi
              rw [ite_eq_right (not_le.mpr ht), ite_eq_right (not_lt.mpr ht1), ite_eq_left ht2])
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds ht2)] with s hs_ge hs_lt
        unfold kirkLeaderCounterPhi
        rw [ite_eq_right (not_le.mpr (lt_of_lt_of_le ht (mem_Ici.mp hs_ge))),
          ite_eq_right (not_lt.mpr (ht1.trans (mem_Ici.mp hs_ge))),
          ite_eq_left (mem_Iio.mp hs_lt)]
      · refine (by fun_prop : ContinuousWithinAt (fun s : ℝ ↦ (3 / 4 : ℝ) * s)
            (Set.Ici t) t).congr_of_eventuallyEq ?_
          (by unfold kirkLeaderCounterPhi
              rw [ite_eq_right (not_le.mpr ht), ite_eq_right (not_lt.mpr (by linarith)),
                ite_eq_right (not_lt.mpr ht2)])
        filter_upwards [self_mem_nhdsWithin] with s hs_ge
        have hs_ge2 : 2 ≤ s := ht2.trans (mem_Ici.mp hs_ge)
        unfold kirkLeaderCounterPhi
        rw [ite_eq_right (not_le.mpr (by linarith)), ite_eq_right (not_lt.mpr (by linarith)),
          ite_eq_right (not_lt.mpr hs_ge2)]
  exact hcont.tendsto (Iio_mem_nhds ha)

private lemma tendstoUniformlyOnIcc_kirkLeaderCounterPhiSeq :
    TendstoUniformlyOnIcc kirkLeaderCounterPhiSeq kirkLeaderCounterPhi := by
  intro b _ ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine ⟨N, fun n hn t _ ↦ ?_⟩
  unfold kirkLeaderCounterPhiSeq
  split_ifs with ht0
  · rw [kirkLeaderCounterPhi, ite_eq_left ht0, sub_zero, abs_zero]; exact hε
  · have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [add_sub_cancel_left, abs_of_pos (div_pos (by norm_num) hpos), div_lt_iff₀ hpos]
    have hle : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith [(div_lt_iff₀ hε).mp (hN.trans_le (by linarith : (N : ℝ) ≤ (n : ℝ) + 1))]

private lemma one_div_le_two_div_succ {n : ℕ} (hn : 1 ≤ n) :
    1 / (n : ℝ) ≤ 2 / ((n : ℝ) + 1) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_div_iff₀ hn_pos (by positivity)]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

private lemma weight_step_bound {n r j : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hj : j ≤ r)
    (hle : j + n ≤ r) :
    kirkLeaderCounterWeight (kNode r (j + n) hr hle) ≤
      kirkLeaderCounterWeight (kNode r j hr hj) + (1 / 16 : ℝ) * (1 / (n : ℝ)) ∧
    1 - kirkLeaderCounterWeight (kNode r j hr hj) ≤ (1 / 16 : ℝ) * (1 / (n : ℝ)) := by
  dsimp [kNode, kirkLeaderCounterWeight]
  have hnr : (n : ℝ) ≤ r := by exact_mod_cast (Nat.le_trans (Nat.le_add_left n j) hle)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hdiff : ((r - j : ℕ) : ℝ) - ((r - (j + n) : ℕ) : ℝ) = (n : ℝ) := by
    rw [Nat.cast_sub hj, Nat.cast_sub hle, Nat.cast_add]; ring
  have hrew16 : 1 / (16 * (n : ℝ)) = (1 / 16 : ℝ) * (1 / (n : ℝ)) := by ring
  have hstep : (n : ℝ) / (16 * (r : ℝ) ^ 2) ≤ (1 / 16 : ℝ) * (1 / (n : ℝ)) := by
    rw [← hrew16, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hrem : ((r - j : ℕ) : ℝ) / (16 * (r : ℝ) ^ 2) ≤ (1 / 16 : ℝ) * (1 / (n : ℝ)) := by
    have hsub_le : ((r - j : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r j
    rw [← hrew16, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hrew : (1 - ((r - (j + n) : ℕ) : ℝ) / (16 * (r : ℝ) ^ 2)) -
      (1 - ((r - j : ℕ) : ℝ) / (16 * (r : ℝ) ^ 2)) = (n : ℝ) / (16 * (r : ℝ) ^ 2) := by
    have h := congrArg (fun u : ℝ ↦ u / (16 * (r : ℝ) ^ 2)) hdiff
    simp only [sub_div] at h; linarith
  exact ⟨by linarith, by linarith⟩

private lemma dist_iterate_kirkLeaderCounterMap_base {n : ℕ} (hn : 1 ≤ n)
    (x : KirkLeaderCounterSpace) :
    dist (kirkLeaderCounterMap^[n] x) (kirkLeaderCounterMap^[n] kBase) ≤
      kirkLeaderCounterPhiSeq n (dist x kBase) := by
  rw [iterate_kirkLeaderCounterMap_base]
  cases x with
  | base => simp [kBase, iterate_kirkLeaderCounterMap_base, kirkLeaderCounterPhiSeq]
  | node r j hr hj =>
    change dist (kirkLeaderCounterMap^[n] (kNode r j hr hj)) kBase ≤
      kirkLeaderCounterPhiSeq n (dist (kNode r j hr hj) kBase)
    have ht_eq := dist_node_base r j hr hj
    have ht_bounds := kirkLeaderCounterWeight_bounds hr hj
    have ht_pos : 0 < dist (kNode r j hr hj) kBase := by linarith [ht_eq, ht_bounds.1]
    rw [iterate_kirkLeaderCounterMap_node n r j hr hj]
    split_ifs with hle
    · obtain ⟨hw_step, h1_sub⟩ := weight_step_bound hn hr hj hle
      have ht_lt1 : dist (kNode r j hr hj) kBase < 1 := by
        rw [ht_eq]; exact kirkLeaderCounterWeight_lt_one_of_lt hr hj (by omega)
      have hphi : kirkLeaderCounterPhi (dist (kNode r j hr hj) kBase) =
          dist (kNode r j hr hj) kBase -
            dist (kNode r j hr hj) kBase * (1 - dist (kNode r j hr hj) kBase) ^ 2 := by
        unfold kirkLeaderCounterPhi
        rw [ite_eq_right (not_le.mpr ht_pos), ite_eq_left ht_lt1]
      have hphiseq : kirkLeaderCounterPhiSeq n (dist (kNode r j hr hj) kBase) =
          kirkLeaderCounterPhi (dist (kNode r j hr hj) kBase) + 2 / ((n : ℝ) + 1) := by
        unfold kirkLeaderCounterPhiSeq; rw [ite_eq_right (not_le.mpr ht_pos)]
      rw [dist_node_base r (j + n) hr hle, hphiseq, hphi, ht_eq]
      set t : ℝ := kirkLeaderCounterWeight (kNode r j hr hj)
      have ht_lt1' : t < 1 := by rwa [ht_eq] at ht_lt1
      have hsq : t * (1 - t) ^ 2 ≤ 1 - t := by nlinarith [ht_bounds.1]
      have hn_inv := one_div_le_two_div_succ hn
      have hn_pos : (0 : ℝ) < 1 / (n : ℝ) := by
        have : (0 : ℝ) < n := by exact_mod_cast hn
        positivity
      linarith
    · rw [dist_self]
      unfold kirkLeaderCounterPhiSeq; rw [ite_eq_right (not_le.mpr ht_pos)]
      linarith [kirkLeaderCounterPhi_nonneg ht_pos.le,
        (by positivity : (0 : ℝ) < 2 / ((n : ℝ) + 1))]

/-- `kirkLeaderCounterMap` is a full-sequence asymptotic Kirk contraction on the nonempty complete
metric space `KirkLeaderCounterSpace`. -/
theorem isAsymptoticKirkContraction_kirkLeaderCounterMap :
    IsAsymptoticKirkContraction dist kirkLeaderCounterPhiSeq kirkLeaderCounterPhi
      kirkLeaderCounterMap := by
  refine ⟨fun _ ht ↦ kirkLeaderCounterPhi_nonneg ht, ?_, fun _ ht ↦
    kirkLeaderCounterPhi_pos_and_lt ht, isRightUSCOn_kirkLeaderCounterPhi,
    tendstoUniformlyOnIcc_kirkLeaderCounterPhiSeq, fun n hn x y ↦ ?_⟩
  · intro n _ t ht
    unfold kirkLeaderCounterPhiSeq
    split_ifs with ht0
    · exact le_rfl
    · linarith [kirkLeaderCounterPhi_nonneg ht, (by positivity : (0 : ℝ) < 2 / ((n : ℝ) + 1))]
  · by_cases hxy_iter : kirkLeaderCounterMap^[n] x = kirkLeaderCounterMap^[n] y
    · rw [hxy_iter, dist_self]
      unfold kirkLeaderCounterPhiSeq
      split_ifs with ht0
      · exact le_rfl
      · linarith [kirkLeaderCounterPhi_nonneg (dist_nonneg (x := x) (y := y)),
          (by positivity : (0 : ℝ) < 2 / ((n : ℝ) + 1))]
    · have hxy : x ≠ y := fun h ↦ hxy_iter (congrArg _ h)
      cases x with
      | base =>
        rw [dist_comm (kirkLeaderCounterMap^[n] kBase), dist_comm kBase]
        exact dist_iterate_kirkLeaderCounterMap_base hn y
      | node r₁ j₁ hr₁ hj₁ =>
        cases y with
        | base => exact dist_iterate_kirkLeaderCounterMap_base hn (kNode r₁ j₁ hr₁ hj₁)
        | node r₂ j₂ hr₂ hj₂ =>
          let x₀ := kNode r₁ j₁ hr₁ hj₁
          let y₀ := kNode r₂ j₂ hr₂ hj₂
          change dist (kirkLeaderCounterMap^[n] x₀) (kirkLeaderCounterMap^[n] y₀) ≤
            kirkLeaderCounterPhiSeq n (dist x₀ y₀)
          have ht_eq : dist x₀ y₀ =
              kirkLeaderCounterWeight (kNode r₁ j₁ hr₁ hj₁) +
                kirkLeaderCounterWeight (kNode r₂ j₂ hr₂ hj₂) := by
            rw [dist_kirkLeader_eq, kirkLeaderCounterDist, ite_eq_right hxy]
          have hw₁ := kirkLeaderCounterWeight_bounds hr₁ hj₁
          have hw₂ := kirkLeaderCounterWeight_bounds hr₂ hj₂
          have ht_low : (15 / 8 : ℝ) ≤ dist x₀ y₀ := by linarith
          have ht_le2 : dist x₀ y₀ ≤ 2 := by linarith
          have ht_pos : 0 < dist x₀ y₀ := by linarith
          have ht_lt2 : dist x₀ y₀ < 2 := by
            refine lt_of_le_of_ne ht_le2 fun heq2 ↦ hxy_iter ?_
            have hj₁_eq : j₁ = r₁ := (kirkLeaderCounterWeight_eq_one_iff hr₁ hj₁).mp (by linarith)
            have hj₂_eq : j₂ = r₂ := (kirkLeaderCounterWeight_eq_one_iff hr₂ hj₂).mp (by linarith)
            change kirkLeaderCounterMap^[n] (kNode r₁ j₁ hr₁ hj₁) =
              kirkLeaderCounterMap^[n] (kNode r₂ j₂ hr₂ hj₂)
            rw [iterate_kirkLeaderCounterMap_node, iterate_kirkLeaderCounterMap_node,
              dite_eq_right (by omega), dite_eq_right (by omega)]
          have hphi : kirkLeaderCounterPhi (dist x₀ y₀) =
              dist x₀ y₀ - (1 / 4 : ℝ) * (2 - dist x₀ y₀) ^ 2 := by
            unfold kirkLeaderCounterPhi
            rw [ite_eq_right (not_le.mpr ht_pos), ite_eq_right (not_lt.mpr (by linarith)),
              ite_eq_left ht_lt2]
          have hphiseq : kirkLeaderCounterPhiSeq n (dist x₀ y₀) =
              kirkLeaderCounterPhi (dist x₀ y₀) + 2 / ((n : ℝ) + 1) := by
            unfold kirkLeaderCounterPhiSeq; rw [ite_eq_right (not_le.mpr ht_pos)]
          have hone_bound : ∀ u v : KirkLeaderCounterSpace, (u = kBase ∨ v = kBase) →
              dist u v ≤ kirkLeaderCounterPhiSeq n (dist x₀ y₀) := by
            intro u v huv
            have hle1 : dist u v ≤ 1 := by
              rw [dist_kirkLeader_eq, kirkLeaderCounterDist]
              split_ifs
              · norm_num
              · rcases huv with rfl | rfl
                · simpa [kBase, kirkLeaderCounterWeight] using kirkLeaderCounterWeight_le_one v
                · simpa [kBase, kirkLeaderCounterWeight] using kirkLeaderCounterWeight_le_one u
            rw [hphiseq, hphi]
            have hsq : (2 - dist x₀ y₀) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [ht_low, ht_lt2]
            linarith [ht_low, (by positivity : (0 : ℝ) < 2 / ((n : ℝ) + 1))]
          change dist (kirkLeaderCounterMap^[n] (kNode r₁ j₁ hr₁ hj₁))
            (kirkLeaderCounterMap^[n] (kNode r₂ j₂ hr₂ hj₂)) ≤ _
          rw [iterate_kirkLeaderCounterMap_node, iterate_kirkLeaderCounterMap_node] at hxy_iter ⊢
          split_ifs at hxy_iter ⊢ with hle₁ hle₂
          · obtain ⟨hs₁, hr₁_sub⟩ := weight_step_bound hn hr₁ hj₁ hle₁
            obtain ⟨hs₂, hr₂_sub⟩ := weight_step_bound hn hr₂ hj₂ hle₂
            have hlhs : dist (kNode r₁ (j₁ + n) hr₁ hle₁) (kNode r₂ (j₂ + n) hr₂ hle₂) =
                kirkLeaderCounterWeight (kNode r₁ (j₁ + n) hr₁ hle₁) +
                  kirkLeaderCounterWeight (kNode r₂ (j₂ + n) hr₂ hle₂) := by
              rw [dist_kirkLeader_eq, kirkLeaderCounterDist, ite_eq_right hxy_iter]
            rw [hlhs, hphiseq, hphi]
            have hsq : (2 - dist x₀ y₀) ^ 2 ≤ 2 - dist x₀ y₀ := by nlinarith [ht_low, ht_lt2]
            have hn_inv := one_div_le_two_div_succ hn
            have hn_pos : (0 : ℝ) < 1 / (n : ℝ) := by
              have : (0 : ℝ) < n := by exact_mod_cast hn
              positivity
            linarith
          · exact hone_bound _ _ (Or.inr rfl)
          · exact hone_bound _ _ (Or.inl rfl)
          · exact absurd rfl hxy_iter

private lemma node_zero_escape {n : ℕ} (hn : 1 ≤ n) :
    dist (kNode n 0 hn (Nat.zero_le n)) kBase < 1 ∧
      dist (kirkLeaderCounterMap^[n] (kNode n 0 hn (Nat.zero_le n))) kBase = 1 := by
  refine ⟨by rw [dist_node_base]; exact kirkLeaderCounterWeight_lt_one_of_lt hn (Nat.zero_le n) hn,
    ?_⟩
  rw [iterate_kirkLeaderCounterMap_node n n 0 hn (Nat.zero_le n)]
  simp only [Nat.zero_add, le_rfl, ↓reduceDIte]
  rw [dist_node_base]
  exact (kirkLeaderCounterWeight_eq_one_iff hn le_rfl).mpr rfl

/-- Despite satisfying `IsAsymptoticKirkContraction` on a nonempty complete metric space with a
continuous mapping, $\varphi(0) = 0$, right-continuous $\varphi$, and a unique contractive fixed
point, `kirkLeaderCounterMap` is *not* a Leader contraction. -/
theorem not_isLeaderContraction_kirkLeaderCounterMap :
    ¬ IsLeaderContraction dist kirkLeaderCounterMap := by
  intro hL
  obtain ⟨δ, hδ, r, hr1, hr⟩ := hL 1 zero_lt_one
  obtain ⟨hlt1, heq1⟩ := node_zero_escape hr1
  have hcontr := hr (kNode r 0 hr1 (Nat.zero_le r)) kBase (by linarith)
  rw [iterate_kirkLeaderCounterMap_base r, heq1] at hcontr
  linarith

/-- Eventual open-ball invariance also fails under right-upper semicontinuity alone: for every
$n \ge 1$, the open unit ball $B(\mathrm{base}, 1)$ around the unique contractive fixed point
`base` is not mapped into itself by `kirkLeaderCounterMap^[n]`. -/
theorem not_mapsTo_ball_kirkLeaderCounterMap {n : ℕ} (hn : 1 ≤ n) :
    ¬ Set.MapsTo (kirkLeaderCounterMap^[n]) (Metric.ball .base 1) (Metric.ball .base 1) := by
  intro hmaps
  obtain ⟨hlt1, heq1⟩ := node_zero_escape hn
  have himg := hmaps (Metric.mem_ball.mpr hlt1)
  rw [Metric.mem_ball, heq1] at himg
  linarith

end RightUSCKirkLeaderCounterexample

/-! ### Complete $b$-Metric Bridges ($s = 8/3 > 1$) -/

section BMetricBridges

/-- `harmonicControlPhi` is right-upper semicontinuous on all of $\mathbb{R}$. -/
theorem isRightUSCOn_harmonicControlPhi : IsRightUSCOn harmonicControlPhi Set.univ :=
  isRightUSCOn_iff_upperSemicontinuousWithinAt.mpr fun t _ ↦
    upperSemicontinuousWithinAt_harmonicControlPhi_Ici t

/-- On the complete $b$-metric space $(\mathbb{N}, \mathrm{harmonicBMetric})$ ($s = 8/3$), the
successor shift `shiftNat` is an asymptotic Kirk contraction with constant control sequence
$\varphi_n = \mathrm{harmonicControlPhi}$. -/
theorem isAsymptoticKirkContraction_harmonicBMetric_shiftNat :
    IsAsymptoticKirkContraction harmonicBMetric (fun _ ↦ harmonicControlPhi) harmonicControlPhi
      shiftNat :=
  ⟨fun _ ht ↦ mapsTo_harmonicControlPhi_Ici ht,
   fun _ _ _ ht ↦ mapsTo_harmonicControlPhi_Ici ht,
   fun _ ht ↦ harmonicControlPhi_pos_and_lt ht,
   isRightUSCOn_harmonicControlPhi.mono (Set.subset_univ _),
   tendstoUniformlyOnIcc_const harmonicControlPhi,
   fun _ hn m k ↦ harmonicBMetric_iterate_shiftNat_le_controlPhi hn m k⟩

/-- Subsequence asymptotic Kirk contraction witness for `shiftNat` on
$(\mathbb{N}, \mathrm{harmonicBMetric})$. -/
theorem isSubseqAsymptoticKirkContraction_harmonicBMetric_shiftNat :
    IsSubseqAsymptoticKirkContraction harmonicBMetric (fun _ ↦ harmonicControlPhi)
      harmonicControlPhi shiftNat :=
  isAsymptoticKirkContraction_harmonicBMetric_shiftNat.isSubseqAsymptoticKirkContraction

/-- `shiftNat` satisfies `IsLeaderContraction` on $(\mathbb{N}, \mathrm{harmonicBMetric})$. -/
theorem isLeaderContraction_harmonicBMetric_shiftNat :
    IsLeaderContraction harmonicBMetric shiftNat :=
  shiftNat_leader_contraction

/-- `shiftNat` satisfies `HasClosedGraph` on $(\mathbb{N}, \mathrm{harmonicBMetric})$. -/
theorem hasClosedGraph_harmonicBMetric_shiftNat :
    HasClosedGraph harmonicBMetric shiftNat :=
  shiftNat_complete_graph

/-- `shiftNat` satisfies `HasCompleteGraph` on $(\mathbb{N}, \mathrm{harmonicBMetric})$. -/
theorem hasCompleteGraph_harmonicBMetric_shiftNat :
    HasCompleteGraph harmonicBMetric shiftNat :=
  hasClosedGraph_harmonicBMetric_shiftNat.hasCompleteGraph_of_isComplete
    isComplete_harmonicBMetric

/-- `shiftNat` has no bounded Picard orbit on $(\mathbb{N}, \mathrm{harmonicBMetric})$. -/
theorem not_hasBoundedOrbit_harmonicBMetric_shiftNat :
    ¬ HasBoundedOrbit harmonicBMetric shiftNat := by
  rintro ⟨x₀, hx₀⟩; exact not_isBoundedSet_orbit_shiftNat x₀ hx₀

/-- Combined complete $b$-metric sharpness theorem ($s = 8/3 > 1$): $(\mathbb{N},
\mathrm{harmonicBMetric})$ is a complete $b$-metric space failing $s = 1$ on which `shiftNat` is
continuous for `BMetric.inducedTopology harmonicBMetric` and satisfies `HasClosedGraph`,
`HasCompleteGraph`, `IsLeaderContraction`, `IsAsymptoticKirkContraction`, and
`IsSubseqAsymptoticKirkContraction` (with $\varphi(0) = 0$), yet has no bounded orbit, no
convergent Picard orbit, and no fixed point. -/
theorem bMetric_kirkLeader_counterexample :
    BMetric.IsBMetric (8 / 3) harmonicBMetric ∧
      ¬ BMetric.IsBMetric 1 harmonicBMetric ∧
      BMetric.IsComplete harmonicBMetric ∧
      @Continuous ℕ ℕ (BMetric.inducedTopology harmonicBMetric)
        (BMetric.inducedTopology harmonicBMetric) shiftNat ∧
      HasClosedGraph harmonicBMetric shiftNat ∧
      HasCompleteGraph harmonicBMetric shiftNat ∧
      IsLeaderContraction harmonicBMetric shiftNat ∧
      IsAsymptoticKirkContraction harmonicBMetric (fun _ ↦ harmonicControlPhi) harmonicControlPhi
        shiftNat ∧
      IsSubseqAsymptoticKirkContraction harmonicBMetric (fun _ ↦ harmonicControlPhi)
        harmonicControlPhi shiftNat ∧
      harmonicControlPhi 0 = 0 ∧
      ¬ HasBoundedOrbit harmonicBMetric shiftNat ∧
      (∀ x : ℕ, ¬ ∃ z : ℕ, BMetric.ConvergesTo harmonicBMetric (fun k ↦ shiftNat^[k] x) z) ∧
      (∀ z : ℕ, ¬ IsFixedPt shiftNat z) :=
  ⟨isBMetric_harmonicBMetric,
   not_isBMetric_one_harmonicBMetric,
   isComplete_harmonicBMetric,
   continuous_shiftNat,
   hasClosedGraph_harmonicBMetric_shiftNat,
   hasCompleteGraph_harmonicBMetric_shiftNat,
   isLeaderContraction_harmonicBMetric_shiftNat,
   isAsymptoticKirkContraction_harmonicBMetric_shiftNat,
   isSubseqAsymptoticKirkContraction_harmonicBMetric_shiftNat,
   harmonicControlPhi_zero,
   not_hasBoundedOrbit_harmonicBMetric_shiftNat,
   not_exists_convergesTo_orbit_shiftNat,
   not_isFixedPt_shiftNat⟩

end BMetricBridges

/-! ### Eventual Ball Invariance, Finite-Time Retraction, and Uniform Orbit Convergence -/

section UniformConvergence

variable {X : Type*}

private lemma bBall_dist_eq_metric_ball [MetricSpace X] (z : X) (ε : ℝ) :
    BMetric.bBall (dist : X → X → ℝ) z ε = Metric.ball z ε := by
  ext x
  simp [BMetric.mem_bBall_iff, Metric.mem_ball, dist_comm]

/-- **Eventual Open $b$-Ball Invariance**: on any $b$-metric space $(X, d)$, if $T$ is an
asymptotic Kirk contraction, $z$ is a fixed point of $T$, $\varepsilon > 0$, and $\varphi$ is upper
semicontinuous on $(0, \varepsilon]$, then there exists $m \ge 1$ such that
$T^{[n]}(B_d(z, \varepsilon)) \subseteq B_d(z, \varepsilon)$ for all $n \ge m$. -/
theorem IsAsymptoticKirkContraction.exists_iterate_mapsTo_bBall_of_upperSemicontinuousOn_Ioc
    {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d) {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ}
    {T : X → X} (hT : IsAsymptoticKirkContraction d φSeq φ T) {z : X} (hz : IsFixedPt T z)
    {ε : ℝ} (hε : 0 < ε) (husc : UpperSemicontinuousOn φ (Set.Ioc 0 ε)) :
    ∃ m : ℕ, 1 ≤ m ∧
      ∀ n ≥ m, Set.MapsTo (T^[n]) (BMetric.bBall d z ε) (BMetric.bBall d z ε) := by
  have husc_Icc : UpperSemicontinuousOn φ (Set.Icc (ε / 2) ε) :=
    husc.mono fun t ht ↦ ⟨lt_of_lt_of_le (half_pos hε) ht.1, ht.2⟩
  obtain ⟨c, hc_pos, hc_gap⟩ :=
    exists_pos_le_sub_Icc_of_pos_of_upperSemicontinuousOn (half_pos hε) (by linarith)
      (fun t ht ↦ hT.phi_lt ht) husc_Icc
  let η : ℝ := min (c / 2) (ε / 4)
  have hη : 0 < η := lt_min (half_pos hc_pos) (by positivity)
  obtain ⟨N, hN⟩ := hT.tendstoUniformlyOnIcc ε hε η hη
  refine ⟨max N 1, le_max_right N 1, fun n hn x hx ↦ ?_⟩
  rw [BMetric.mem_bBall_iff] at hx ⊢
  rw [hd.symm z x] at hx
  rw [hd.symm z (T^[n] x)]
  by_cases hxz : x = z
  · subst hxz
    rw [hz.iterate n, hd.self x]
    exact hε
  · have hd_pos : 0 < d x z := hd.pos_of_ne hxz
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hnN : N ≤ n := (le_max_left N 1).trans hn
    have h1 : d (T^[n] x) z ≤ φSeq n (d x z) := by
      have h := hT.dist_iterate_le hn1 x z
      rwa [hz.iterate n] at h
    have h2 : φSeq n (d x z) - φ (d x z) < η :=
      (abs_lt.mp (hN n hnN (d x z) ⟨hd_pos.le, hx.le⟩)).2
    rcases lt_or_ge (d x z) (ε / 2) with hsmall | hlarge
    · linarith [hT.phi_lt hd_pos, min_le_right (c / 2) (ε / 4)]
    · linarith [hc_gap (d x z) ⟨hlarge, hx.le⟩, min_le_left (c / 2) (ε / 4)]

/-- Eventual open $b$-ball invariance around a fixed point when $\varphi$ is upper semicontinuous
on $(0, \infty)$. -/
theorem IsAsymptoticKirkContraction.exists_iterate_mapsTo_bBall_of_upperSemicontinuousOn {s : ℝ}
    {d : X → X → ℝ} (hd : BMetric.IsBMetric s d) {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction d φSeq φ T) (husc : UpperSemicontinuousOn φ (Set.Ioi 0))
    {z : X} (hz : IsFixedPt T z) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧
      ∀ n ≥ m, Set.MapsTo (T^[n]) (BMetric.bBall d z ε) (BMetric.bBall d z ε) :=
  hT.exists_iterate_mapsTo_bBall_of_upperSemicontinuousOn_Ioc hd hz hε
    (husc.mono Set.Ioc_subset_Ioi_self)

/-- **Eventual Metric Open-Ball Invariance (`Set.MapsTo` Form)**: on a metric space, if $T$ is an
asymptotic Kirk contraction, $\varphi$ is upper semicontinuous on $(0, \infty)$, $Tz = z$, and
$\varepsilon > 0$, then there exists $m \ge 1$ such that `Set.MapsTo (T^[n]) (Metric.ball z ε)
(Metric.ball z ε)` for all $n \ge m$. -/
theorem IsAsymptoticKirkContraction.eventually_mapsTo_ball_of_upperSemicontinuousOn
    [MetricSpace X] {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction dist φSeq φ T) (husc : UpperSemicontinuousOn φ (Set.Ioi 0))
    {z : X} (hz : IsFixedPt T z) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ n ≥ m, Set.MapsTo (T^[n]) (Metric.ball z ε) (Metric.ball z ε) := by
  simpa only [bBall_dist_eq_metric_ball] using
    hT.exists_iterate_mapsTo_bBall_of_upperSemicontinuousOn BMetric.isBMetric_dist husc hz hε

/-- **Eventual Metric Open-Ball Invariance (Image-Subset Form)**: $T^{[n]}(B(z, \varepsilon))
\subseteq B(z, \varepsilon)$ for all $n \ge m$ when $\varphi$ is upper semicontinuous on
$(0, \infty)$. -/
theorem IsAsymptoticKirkContraction.exists_iterate_image_ball_subset_of_upperSemicontinuousOn
    [MetricSpace X] {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction dist φSeq φ T) (husc : UpperSemicontinuousOn φ (Set.Ioi 0))
    {z : X} (hz : IsFixedPt T z) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ n ≥ m, T^[n] '' Metric.ball z ε ⊆ Metric.ball z ε := by
  obtain ⟨m, hm1, hm⟩ := hT.eventually_mapsTo_ball_of_upperSemicontinuousOn husc hz hε
  exact ⟨m, hm1, fun n hn ↦ (hm n hn).image_subset⟩

/-- **Uniform Finite-Time $b$-Ball Retraction**: on any $b$-metric space $(X, d)$, if $T$ is an
asymptotic Kirk contraction, $\varphi$ is upper semicontinuous on $(0, \infty)$, $Tz = z$, and
$\varepsilon, K > 0$, then there exists $m \ge 1$ such that for every $x \in B_d(z, K)$ there
exists $i$ with $1 \le i \le m$ and $T^{[i]} x \in B_d(z, \varepsilon)$. -/
theorem IsAsymptoticKirkContraction.exists_iterate_mem_bBall_of_upperSemicontinuousOn {s : ℝ}
    {d : X → X → ℝ} (hd : BMetric.IsBMetric s d) {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction d φSeq φ T) (husc : UpperSemicontinuousOn φ (Set.Ioi 0))
    {z : X} (hz : IsFixedPt T z) {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K) :
    ∃ m : ℕ, 1 ≤ m ∧
      ∀ x ∈ BMetric.bBall d z K, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ T^[i] x ∈ BMetric.bBall d z ε := by
  obtain ⟨m₁, hm₁_pos, hm₁_inv⟩ :=
    hT.exists_iterate_mapsTo_bBall_of_upperSemicontinuousOn hd husc hz hK
  rcases le_or_gt K ε with hK_le | hε_lt_K
  · refine ⟨m₁, hm₁_pos, fun x hx ↦ ⟨m₁, hm₁_pos, le_rfl, ?_⟩⟩
    have hmem : T^[m₁] x ∈ BMetric.bBall d z K := hm₁_inv m₁ le_rfl hx
    rw [BMetric.mem_bBall_iff] at hmem ⊢
    exact hmem.trans_le hK_le
  · have husc_Icc : UpperSemicontinuousOn φ (Set.Icc (ε / 2) K) :=
      husc.mono fun t ht ↦ lt_of_lt_of_le (half_pos hε) ht.1
    obtain ⟨c, hc_pos, hc_gap⟩ :=
      exists_pos_le_sub_Icc_of_pos_of_upperSemicontinuousOn (half_pos hε) (by linarith)
        (fun t ht ↦ hT.phi_lt ht) husc_Icc
    let δ : ℝ := c / 2
    have hδ : 0 < δ := half_pos hc_pos
    obtain ⟨m₂, hm₂⟩ := hT.tendstoUniformlyOnIcc K hK δ hδ
    let r : ℕ := max m₁ m₂
    have hr1 : 1 ≤ r := hm₁_pos.trans (le_max_left m₁ m₂)
    obtain ⟨p, hp⟩ := exists_nat_gt (K / δ)
    let m : ℕ := (p + 1) * r
    have hm1 : 1 ≤ m := by simpa using Nat.mul_le_mul (Nat.succ_pos p) hr1
    refine ⟨m, hm1, fun x hx ↦ ?_⟩
    by_contra hnone
    push Not at hnone
    have hstep_decay : ∀ k : ℕ, k ≤ p → d (T^[(k + 1) * r] x) z ≤ K - (k : ℝ) * δ := by
      intro k
      induction k with
      | zero =>
        intro _
        have hmem : T^[r] x ∈ BMetric.bBall d z K := hm₁_inv r (le_max_left m₁ m₂) hx
        rw [BMetric.mem_bBall_iff, hd.symm z (T^[r] x)] at hmem
        simpa using hmem.le
      | succ k ih =>
        intro hk_le
        have hprev : d (T^[(k + 1) * r] x) z ≤ K - (k : ℝ) * δ := ih (Nat.le_of_succ_le hk_le)
        have hi_pos : 1 ≤ (k + 1) * r := by simpa using Nat.mul_le_mul (Nat.succ_pos k) hr1
        have hi_le : (k + 1) * r ≤ m :=
          Nat.mul_le_mul_right r (Nat.le_trans hk_le (Nat.le_succ p))
        have hnot_ball : T^[(k + 1) * r] x ∉ BMetric.bBall d z ε := hnone _ hi_pos hi_le
        rw [BMetric.mem_bBall_iff, hd.symm z, not_lt] at hnot_ball
        have hk_nn : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ.le
        have h_in_Icc : d (T^[(k + 1) * r] x) z ∈ Set.Icc (ε / 2) K := ⟨by linarith, by linarith⟩
        have hgap := hc_gap _ h_in_Icc
        have hunif := (abs_lt.mp (hm₂ r (le_max_right m₁ m₂) _ ⟨by linarith, h_in_Icc.2⟩)).2
        have hiter : d (T^[(k + 2) * r] x) z ≤ φSeq r (d (T^[(k + 1) * r] x) z) := by
          rw [show (k + 2) * r = r + (k + 1) * r by ring, iterate_add_apply]
          have h := hT.dist_iterate_le hr1 (T^[(k + 1) * r] x) z
          rwa [hz.iterate r] at h
        have hδ_def : δ = c / 2 := rfl
        push_cast
        linarith
    linarith [hstep_decay p le_rfl, (div_lt_iff₀ hδ).mp hp, hd.nonneg (T^[(p + 1) * r] x) z]

/-- **Uniform Finite-Time Metric Ball Retraction**: on a metric space, if $T$ is an asymptotic Kirk
contraction, $\varphi$ is upper semicontinuous on $(0, \infty)$, $Tz = z$, and $\varepsilon, K > 0$,
then there exists $m \ge 1$ such that for every $x \in B(z, K)$ there exists $i$ with $1 \le i \le
m$ and $T^{[i]} x \in B(z, \varepsilon)$. -/
theorem IsAsymptoticKirkContraction.exists_iterate_mem_ball_of_upperSemicontinuousOn
    [MetricSpace X] {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction dist φSeq φ T) (husc : UpperSemicontinuousOn φ (Set.Ioi 0))
    {z : X} (hz : IsFixedPt T z) {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K) :
    ∃ m : ℕ, 1 ≤ m ∧
      ∀ x ∈ Metric.ball z K, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ T^[i] x ∈ Metric.ball z ε := by
  simpa only [bBall_dist_eq_metric_ball] using
    hT.exists_iterate_mem_bBall_of_upperSemicontinuousOn BMetric.isBMetric_dist husc hz hε hK

/-- **Uniform Orbit Convergence on Bounded $b$-Metric Subsets**: on any $b$-metric space $(X, d)$,
if $T$ is an asymptotic Kirk contraction, $\varphi$ is upper semicontinuous on $(0, \infty)$,
$Tz = z$, and $E \subseteq X$ satisfies `BMetric.IsBoundedSet d E`, then
$\sup_{x \in E} d(T^{[n]} x, z) \to 0$ uniformly as $n \to \infty$. -/
theorem IsAsymptoticKirkContraction.uniform_convergesTo_on_isBoundedSet_of_upperSemicontinuousOn
    {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d) {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ}
    {T : X → X} (hT : IsAsymptoticKirkContraction d φSeq φ T)
    (husc : UpperSemicontinuousOn φ (Set.Ioi 0)) {z : X} (hz : IsFixedPt T z) {E : Set X}
    (hE : BMetric.IsBoundedSet d E) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ E, d (T^[n] x) z < ε := by
  intro ε hε
  rcases E.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun _ _ _ hx ↦ False.elim hx⟩
  · obtain ⟨M, hM_nn, hM⟩ := hE
    let K : ℝ := s * (M + d z x₀) + 1
    have hK_pos : 0 < K := by
      have : 0 ≤ s * (M + d z x₀) :=
        mul_nonneg hd.s_nonneg (add_nonneg hM_nn (hd.nonneg z x₀))
      dsimp [K]; linarith
    have hsub : E ⊆ BMetric.bBall d z K := fun x hx ↦ by
      rw [BMetric.mem_bBall_iff]
      have htri : d z x ≤ s * (d z x₀ + d x₀ x) := hd.triangle z x x₀
      have hbound : d x₀ x ≤ M := hM x₀ hx₀ x hx
      have hmul : s * (d z x₀ + d x₀ x) ≤ s * (M + d z x₀) :=
        mul_le_mul_of_nonneg_left (by linarith) hd.s_nonneg
      dsimp [K]; linarith
    obtain ⟨q, _, hq_inv⟩ :=
      hT.exists_iterate_mapsTo_bBall_of_upperSemicontinuousOn hd husc hz hε
    obtain ⟨m, _, hm_ret⟩ :=
      hT.exists_iterate_mem_bBall_of_upperSemicontinuousOn hd husc hz hε hK_pos
    refine ⟨q + m, fun n hn x hx ↦ ?_⟩
    obtain ⟨j, _, hjm, hj_mem⟩ := hm_ret x (hsub hx)
    have hmem : T^[n] x ∈ BMetric.bBall d z ε := by
      rw [show n = (n - j) + j by omega, iterate_add_apply]
      exact hq_inv (n - j) (by omega) hj_mem
    rwa [BMetric.mem_bBall_iff, hd.symm z] at hmem

/-- **Uniform Orbit Convergence on Metric Open Balls**: on a metric space, if $T$ is an asymptotic
Kirk contraction, $\varphi$ is upper semicontinuous on $(0, \infty)$, and $Tz = z$, then
$(T^{[n]})_{n \in \mathbb{N}}$ converges uniformly to the constant map $x \mapsto z$ on
`Metric.ball z K` for every $K \in \mathbb{R}$. -/
theorem IsAsymptoticKirkContraction.tendstoUniformlyOn_ball_of_upperSemicontinuousOn
    [MetricSpace X] {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction dist φSeq φ T) (husc : UpperSemicontinuousOn φ (Set.Ioi 0))
    {z : X} (hz : IsFixedPt T z) (K : ℝ) :
    TendstoUniformlyOn (fun n x ↦ T^[n] x) (fun _ ↦ z) atTop (Metric.ball z K) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rw [Filter.eventually_atTop]
  obtain ⟨N, hN⟩ :=
    hT.uniform_convergesTo_on_isBoundedSet_of_upperSemicontinuousOn BMetric.isBMetric_dist husc hz
      (bMetric_isBoundedSet_dist_iff.mpr Metric.isBounded_ball) ε hε
  exact ⟨N, fun n hn x hx ↦ by rw [dist_comm]; exact hN n hn x hx⟩

/-- **Uniform Orbit Convergence on Bounded Subsets**: on a metric space, if $T$ is an asymptotic
Kirk contraction, $\varphi$ is upper semicontinuous on $(0, \infty)$, and $Tz = z$, then
$(T^{[n]})_{n \in \mathbb{N}}$ converges uniformly to $x \mapsto z$ on every bounded subset
$E \subseteq X$. -/
theorem IsAsymptoticKirkContraction.tendstoUniformlyOn_bounded_of_upperSemicontinuousOn
    [MetricSpace X] {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction dist φSeq φ T) (husc : UpperSemicontinuousOn φ (Set.Ioi 0))
    {z : X} (hz : IsFixedPt T z) {E : Set X} (hE : Bornology.IsBounded E) :
    TendstoUniformlyOn (fun n x ↦ T^[n] x) (fun _ ↦ z) atTop E := by
  obtain ⟨K, _, hsub⟩ := hE.subset_ball_lt 0 z
  exact (hT.tendstoUniformlyOn_ball_of_upperSemicontinuousOn husc hz K).mono hsub

/-- Complete-space synthesis: on any nonempty metric space, every asymptotic Kirk contraction
with `HasCompleteGraph dist T` and `UpperSemicontinuousOn φ (Set.Ioi 0)` admits a unique fixed
point $z \in X$, and $(T^{[n]})_{n \in \mathbb{N}}$ converges uniformly to $x \mapsto z$ on every
bounded subset $E \subseteq X$. -/
theorem IsAsymptoticKirkContraction.existsUnique_fixedPt_and_tendstoUniformlyOn_bounded
    [MetricSpace X] [Nonempty X] {φSeq : ℕ → ℝ → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsAsymptoticKirkContraction dist φSeq φ T) (hG : HasCompleteGraph dist T)
    (husc : UpperSemicontinuousOn φ (Set.Ioi 0)) :
    ∃! z : X, IsFixedPt T z ∧
      ∀ E : Set X, Bornology.IsBounded E →
        TendstoUniformlyOn (fun n x ↦ T^[n] x) (fun _ ↦ z) atTop E := by
  obtain ⟨z, hz_cfp, _⟩ := hT.existsUnique_contractiveFixedPt_of_hasCompleteGraph hG
  have hz : IsFixedPt T z := (isContractiveFixedPt_dist_iff.mp hz_cfp).1
  refine ⟨z, ⟨hz, fun _ hE ↦ hT.tendstoUniformlyOn_bounded_of_upperSemicontinuousOn husc hz hE⟩,
    fun w hw ↦ hT.unique_fixedPt hw.1 hz⟩

end UniformConvergence

end Papers.arxiv_2507_05276
