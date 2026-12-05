module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Gomez, Cesar Guayasamin,
   "Heteroclinic Connection in a Nicholson's delayed model with Harvesting term",
   arXiv:2505.11657, https://arxiv.org/abs/2505.11657. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Monotone Iteration Framework for Delayed First-Order Functional Equations

This module formalizes Section 2 ("Theoretical framework") of Adrian Gomez and Cesar Guayasamin,
*Heteroclinic Connection in a Nicholson's delayed model with Harvesting term*
(`arXiv:2505.11657`), adapting the Wu–Zou monotone iteration and exponential quasi-monotonicity
method to scalar delayed first-order functional differential equations
$-u'(t) + f(u_t) = 0$ on $\mathbb{R}$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_11657.constSegment`, `Papers.arxiv_2505_11657.historySegment`:
  constant segment $\widehat{w} \in C([-\tau, 0], \mathbb{R})$ and history segment
  $u_t(s) = u(s + t)$ in $C([-\tau, 0], \mathbb{R})$.
* `Papers.arxiv_2505_11657.IsMonotoneHeteroclinicSolution`: monotone $C^1(\mathbb{R}, \mathbb{R})$
  heteroclinic solution connecting equilibria $0$ and $K$.
* `Papers.arxiv_2505_11657.HasNoIntermediateEquilibrium`,
  `Papers.arxiv_2505_11657.IsExpQuasiMonotone`: equilibrium hypothesis `(H1)` and exponential
  quasi-monotonicity hypothesis `(H2)`, together with derived positivity
  `Papers.arxiv_2505_11657.beta_pos_of_isExpQuasiMonotone`.
* `Papers.arxiv_2505_11657.profileSet`, `Papers.arxiv_2505_11657.monotoneOperator`:
  profile set $\Gamma$ (including automatic global Lipschitz and interval absolute continuity)
  and quasi-monotone operator $\mathbf{H}(\phi)(t) = f(\phi_t) + \beta \phi_t(0)$, with
  `Papers.arxiv_2505_11657.monotoneOperator_properties`.
* `Papers.arxiv_2505_11657.IsUpperSolution`, `Papers.arxiv_2505_11657.IsLowerSolution`:
  a.e.-differentiable essentially bounded upper and lower solutions.
* `Papers.arxiv_2505_11657.integralIterateFun`, `Papers.arxiv_2505_11657.integralIterate`,
  `Papers.arxiv_2505_11657.integralIterate_lemaop`,
  `Papers.arxiv_2505_11657.integralIterate_lemmaSS`: integral iteration operator and its
  profile-preservation, comparison, and upper-solution properties.
* `Papers.arxiv_2505_11657.iterateSeq`, `Papers.arxiv_2505_11657.limitSolution`,
  `Papers.arxiv_2505_11657.limitSolution_lemalim`,
  `Papers.arxiv_2505_11657.exists_monotone_heteroclinic_solution`: inductive monotone iteration
  sequence $\{x_m\}$, pointwise/locally uniform limit $x$, and existence of a monotone
  heteroclinic connection.

## Source correspondence

* Definition 2.1 (lines 186–193): `IsMonotoneHeteroclinicSolution`.
* Hypotheses `(H1)`–`(H2)` (lines 196–209): `HasNoIntermediateEquilibrium`, `IsExpQuasiMonotone`.
* Profile set $\Gamma$ and operator $\mathbf{H}$ (lines 210–219): `profileSet`, `monotoneOperator`.
* Lemma 2.1 (lines 222–277): `monotoneOperator_nonneg`, `monotone_monotoneOperator`,
  `monotoneOperator_le_monotoneOperator`, `monotoneOperator_properties`.
* Definition 2.2 (lines 283–290): `IsUpperSolution`, `IsLowerSolution`.
* Lemma 2.2 (lines 306–427): `integralIterate_lemaop`.
* Lemma 2.3 (lines 429–461): `integralIterate_lemmaSS`.
* Iterative scheme `(P1)`–`(P4)` (lines 475–488): `iterateSeq`, `iterateSeq_mem_profileSet`,
  `iterateSeq_bounds`, `monotone_exp_mul_iterateSeq_sub_succ`,
  `monotone_exp_mul_iterateSeq_sub_lower`.
* Lemma 2.4 (lines 491–547): `limitSolution_lemalim`.
* Theorem 2.1 (lines 549–550): `exists_monotone_heteroclinic_solution`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace Papers.arxiv_2505_11657

/-! ### Constant and History Segments -/

/-- The constant segment $\widehat{w} \in C([-\tau, 0], \mathbb{R})$ taking value $w$ everywhere
on $[-\tau, 0]$. -/
def constSegment (τ w : ℝ) : C(Set.Icc (-τ) 0, ℝ) := ContinuousMap.const (Set.Icc (-τ) 0) w

theorem constSegment_def (τ w : ℝ) :
    constSegment τ w = ContinuousMap.const (Set.Icc (-τ) 0) w := by rfl

@[simp, grind =]
theorem constSegment_apply (τ w : ℝ) (s : Set.Icc (-τ) 0) : constSegment τ w s = w := by rfl

/-- The history segment $u_t \in C([-\tau, 0], \mathbb{R})$ of $u \in C(\mathbb{R}, \mathbb{R})$
at time $t$, defined by $u_t(s) = u(s + t)$ for $s \in [-\tau, 0]$. -/
def historySegment (τ : ℝ) (u : C(ℝ, ℝ)) (t : ℝ) : C(Set.Icc (-τ) 0, ℝ) :=
  ⟨fun s ↦ u ((s : ℝ) + t), u.continuous.comp (continuous_subtype_val.add continuous_const)⟩

theorem historySegment_def (τ : ℝ) (u : C(ℝ, ℝ)) (t : ℝ) :
    historySegment τ u t = ⟨fun s ↦ u ((s : ℝ) + t),
      u.continuous.comp (continuous_subtype_val.add continuous_const)⟩ := by rfl

@[simp, grind =]
theorem historySegment_apply (τ : ℝ) (u : C(ℝ, ℝ)) (t : ℝ) (s : Set.Icc (-τ) 0) :
    historySegment τ u t s = u ((s : ℝ) + t) := by rfl

/-- Continuity of the map $t \mapsto u_t$ into $C([-\tau, 0], \mathbb{R})$. -/
theorem continuous_historySegment (τ : ℝ) (u : C(ℝ, ℝ)) : Continuous (historySegment τ u) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous (fun p : ℝ × Set.Icc (-τ) 0 ↦ u ((p.2 : ℝ) + p.1))
  exact u.continuous.comp (continuous_subtype_val.comp continuous_snd |>.add continuous_fst)

/-- Uniform convergence $u_t \to \widehat{L}$ in $C([-\tau, 0], \mathbb{R})$ as $t \to -\infty$
whenever $u(t) \to L$ as $t \to -\infty$. -/
theorem tendsto_historySegment_atBot {τ L : ℝ} {u : C(ℝ, ℝ)} (hu : Tendsto u atBot (𝓝 L)) :
    Tendsto (historySegment τ u) atBot (𝓝 (constSegment τ L)) := by
  rw [Metric.tendsto_nhds] at hu ⊢
  intro ε hε
  obtain ⟨A, hA⟩ := Filter.eventually_atBot.1 (hu (ε / 2) (half_pos hε))
  refine Filter.eventually_atBot.2 ⟨A, fun t ht ↦ lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  exact (ContinuousMap.dist_le (half_pos hε).le).2 fun s ↦ (hA _ (by linarith [s.2.2])).le

/-- Uniform convergence $u_t \to \widehat{L}$ in $C([-\tau, 0], \mathbb{R})$ as $t \to +\infty$
whenever $u(t) \to L$ as $t \to +\infty$. -/
theorem tendsto_historySegment_atTop {τ L : ℝ} {u : C(ℝ, ℝ)} (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (historySegment τ u) atTop (𝓝 (constSegment τ L)) := by
  rw [Metric.tendsto_nhds] at hu ⊢
  intro ε hε
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.1 (hu (ε / 2) (half_pos hε))
  refine Filter.eventually_atTop.2 ⟨A + τ, fun t ht ↦ lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  exact (ContinuousMap.dist_le (half_pos hε).le).2 fun s ↦ (hA _ (by linarith [s.2.1])).le

/-! ### Monotone Heteroclinic Solutions and Hypotheses (H1)–(H2) -/

/-- A function $\phi : \mathbb{R} \to \mathbb{R}$ is a monotone heteroclinic solution of
$-u'(t) + f(u_t) = 0$ connecting the equilibria $0$ and $K$ if $\widehat{0}$ and $\widehat{K}$ are
equilibria of $f$ and $\phi$ is $C^1$, non-decreasing, satisfies $-\phi'(t) + f(\phi_t) = 0$ for
all $t \in \mathbb{R}$, and tends to $0$ at $-\infty$ and $K$ at $+\infty$. -/
def IsMonotoneHeteroclinicSolution (τ : ℝ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ) (K : ℝ)
    (φ : ℝ → ℝ) : Prop :=
  f (constSegment τ 0) = 0 ∧ f (constSegment τ K) = 0 ∧
  ∃ hφ : ContDiff ℝ 1 φ, Monotone φ ∧
    (∀ t : ℝ, -deriv φ t + f (historySegment τ ⟨φ, hφ.continuous⟩ t) = 0) ∧
    Tendsto φ atBot (𝓝 0) ∧ Tendsto φ atTop (𝓝 K)

@[simp, grind =]
theorem isMonotoneHeteroclinicSolution_iff (τ : ℝ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ) (K : ℝ)
    (φ : ℝ → ℝ) :
    IsMonotoneHeteroclinicSolution τ f K φ ↔
      f (constSegment τ 0) = 0 ∧ f (constSegment τ K) = 0 ∧
      ∃ hφ : ContDiff ℝ 1 φ, Monotone φ ∧
        (∀ t : ℝ, -deriv φ t + f (historySegment τ ⟨φ, hφ.continuous⟩ t) = 0) ∧
        Tendsto φ atBot (𝓝 0) ∧ Tendsto φ atTop (𝓝 K) := by rfl

/-- Equilibrium non-degeneracy hypothesis: $K > 0$, $f(\widehat{0}) = f(\widehat{K}) = 0$, and
$f(\widehat{u}) \neq 0$ for every $u \in (0, K)$. -/
def HasNoIntermediateEquilibrium (τ : ℝ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ) (K : ℝ) : Prop :=
  0 < K ∧ f (constSegment τ 0) = 0 ∧ f (constSegment τ K) = 0 ∧
  ∀ u ∈ Set.Ioo 0 K, f (constSegment τ u) ≠ 0

@[simp, grind =]
theorem hasNoIntermediateEquilibrium_iff (τ : ℝ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ) (K : ℝ) :
    HasNoIntermediateEquilibrium τ f K ↔
      0 < K ∧ f (constSegment τ 0) = 0 ∧ f (constSegment τ K) = 0 ∧
      ∀ u ∈ Set.Ioo 0 K, f (constSegment τ u) ≠ 0 := by rfl

/-- Exponential quasi-monotonicity hypothesis: $\beta \ge 0$ and
$f(\phi) - f(\psi) + \beta (\phi(0) - \psi(0)) \ge 0$ whenever
$0 \le \psi(s) \le \phi(s) \le K$ on $[-\tau, 0]$ and $s \mapsto e^{\beta s}(\phi(s) - \psi(s))$
is non-decreasing on $[-\tau, 0]$. -/
def IsExpQuasiMonotone (τ : ℝ) (hτ : 0 ≤ τ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ) (K β : ℝ) : Prop :=
  0 ≤ β ∧ ∀ φ ψ : C(Set.Icc (-τ) 0, ℝ),
    (∀ s : Set.Icc (-τ) 0, 0 ≤ ψ s ∧ ψ s ≤ φ s ∧ φ s ≤ K) →
    Monotone (fun s : Set.Icc (-τ) 0 ↦ Real.exp (β * (s : ℝ)) * (φ s - ψ s)) →
    0 ≤ f φ - f ψ + β * (φ ⟨0, ⟨neg_nonpos.2 hτ, le_rfl⟩⟩ - ψ ⟨0, ⟨neg_nonpos.2 hτ, le_rfl⟩⟩)

@[simp, grind =]
theorem isExpQuasiMonotone_iff (τ : ℝ) (hτ : 0 ≤ τ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ) (K β : ℝ) :
    IsExpQuasiMonotone τ hτ f K β ↔
      0 ≤ β ∧ ∀ φ ψ : C(Set.Icc (-τ) 0, ℝ),
        (∀ s : Set.Icc (-τ) 0, 0 ≤ ψ s ∧ ψ s ≤ φ s ∧ φ s ≤ K) →
        Monotone (fun s : Set.Icc (-τ) 0 ↦ Real.exp (β * (s : ℝ)) * (φ s - ψ s)) →
        0 ≤ f φ - f ψ +
          β * (φ ⟨0, ⟨neg_nonpos.2 hτ, le_rfl⟩⟩ - ψ ⟨0, ⟨neg_nonpos.2 hτ, le_rfl⟩⟩) := by rfl

/-- Under `HasNoIntermediateEquilibrium` and `IsExpQuasiMonotone`, the quasi-monotonicity exponent
$\beta$ is strictly positive. -/
theorem beta_pos_of_isExpQuasiMonotone {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) : 0 < β := by
  rcases hH2.1.eq_or_lt with rfl | hβ
  · exfalso
    have hK : 0 < K := hH1.1
    have h1 := hH2.2 (constSegment τ (K / 2)) (constSegment τ 0)
      (fun _ ↦ by simp only [constSegment_apply]; exact ⟨le_rfl, by linarith, by linarith⟩)
      (by simpa using monotone_const)
    have h2 := hH2.2 (constSegment τ K) (constSegment τ (K / 2))
      (fun _ ↦ by simp only [constSegment_apply]; exact ⟨by linarith, by linarith, le_rfl⟩)
      (by simpa using monotone_const)
    rw [hH1.2.1] at h1; rw [hH1.2.2.1] at h2
    exact hH1.2.2.2 (K / 2) ⟨by linarith, by linarith⟩ (by linarith)
  · exact hβ

/-! ### Profile Set $\Gamma$, Global Lipschitz Regularity, and Operator $\mathbf{H}$ -/

/-- The profile set $\Gamma$ consisting of continuous non-decreasing functions
$\phi \in C(\mathbb{R}, \mathbb{R})$ with $\phi(-\infty) = 0$, $\phi(+\infty) = K$, and
$t \mapsto e^{\beta t}(\phi(t + s) - \phi(t))$ non-decreasing for every $s > 0$. -/
def profileSet (K β : ℝ) : Set C(ℝ, ℝ) :=
  {φ : C(ℝ, ℝ) | Tendsto φ atBot (𝓝 0) ∧ Tendsto φ atTop (𝓝 K) ∧ Monotone φ ∧
    ∀ s > 0, Monotone (fun t : ℝ ↦ Real.exp (β * t) * (φ (t + s) - φ t))}

@[simp, grind =]
theorem mem_profileSet_iff {K β : ℝ} {φ : C(ℝ, ℝ)} :
    φ ∈ profileSet K β ↔
      Tendsto φ atBot (𝓝 0) ∧ Tendsto φ atTop (𝓝 K) ∧ Monotone φ ∧
      ∀ s > 0, Monotone (fun t : ℝ ↦ Real.exp (β * t) * (φ (t + s) - φ t)) := by rfl

/-- Every function in `profileSet K β` is non-negative on $\mathbb{R}$. -/
theorem nonneg_of_mem_profileSet {K β : ℝ} {φ : C(ℝ, ℝ)} (hφ : φ ∈ profileSet K β) (t : ℝ) :
    0 ≤ φ t :=
  le_of_tendsto hφ.1 ((eventually_le_atBot t).mono fun _ hs ↦ hφ.2.2.1 hs)

/-- Every function in `profileSet K β` is bounded above by $K$ on $\mathbb{R}$. -/
theorem le_K_of_mem_profileSet {K β : ℝ} {φ : C(ℝ, ℝ)} (hφ : φ ∈ profileSet K β) (t : ℝ) :
    φ t ≤ K :=
  ge_of_tendsto hφ.2.1 ((eventually_ge_atTop t).mono fun _ hs ↦ hφ.2.2.1 hs)

private theorem sub_le_of_mem_profileSet {K β : ℝ} (hβ : 0 ≤ β) {φ : C(ℝ, ℝ)}
    (hφ : φ ∈ profileSet K β) (t h : ℝ) (hh : 0 ≤ h) :
    φ (t + h) - φ t ≤ (2 * Real.exp β * K) * h := by
  have hK : 0 ≤ K := (nonneg_of_mem_profileSet hφ 0).trans (le_K_of_mem_profileSet hφ 0)
  rcases hh.eq_or_lt with rfl | hh_pos
  · simp
  by_cases hh_half : h ≤ 1 / 2
  · let m : ℕ := ⌊1 / h⌋₊
    have hm_ge_one : 1 ≤ m := Nat.le_floor (by exact_mod_cast (one_le_div hh_pos).2 (by linarith))
    have hm_mul_le : (m : ℝ) * h ≤ 1 := (le_div_iff₀ hh_pos).1 (Nat.floor_le (by positivity))
    have h1_le_two_mh : 1 ≤ 2 * (m : ℝ) * h := by
      have h1_lt : 1 < ((m : ℝ) + 1) * h := (div_lt_iff₀ hh_pos).1 (Nat.lt_floor_add_one _)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_one
      nlinarith
    have hterm : ∀ j ∈ Finset.range m, Real.exp (β * t) * (φ (t + h) - φ t) ≤
        Real.exp (β * (t + 1)) * (φ (t + ((j + 1 : ℕ) : ℝ) * h) - φ (t + (j : ℝ) * h)) := by
      intro j hj
      have hj_le_m : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_range.1 hj).le
      have hjh_nonneg : 0 ≤ (j : ℝ) * h := by positivity
      have hjh_le_one : (j : ℝ) * h ≤ 1 :=
        (mul_le_mul_of_nonneg_right hj_le_m hh_pos.le).trans hm_mul_le
      have hstep1 := hφ.2.2.2 h hh_pos (show t ≤ t + (j : ℝ) * h by linarith)
      have hdiff_nonneg : 0 ≤ φ (t + (j : ℝ) * h + h) - φ (t + (j : ℝ) * h) :=
        sub_nonneg.2 (hφ.2.2.1 (by linarith))
      have hexp_le : Real.exp (β * (t + (j : ℝ) * h)) ≤ Real.exp (β * (t + 1)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hβ)
      rw [show t + ((j + 1 : ℕ) : ℝ) * h = t + (j : ℝ) * h + h by push_cast; ring]
      exact hstep1.trans (mul_le_mul_of_nonneg_right hexp_le hdiff_nonneg)
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    have htele : ∑ j ∈ Finset.range m,
        (φ (t + ((j + 1 : ℕ) : ℝ) * h) - φ (t + (j : ℝ) * h)) = φ (t + (m : ℝ) * h) - φ t := by
      simpa using Finset.sum_range_sub (fun j : ℕ ↦ φ (t + (j : ℝ) * h)) m
    rw [htele] at hsum
    have hboundK : φ (t + (m : ℝ) * h) - φ t ≤ K := by
      linarith [le_K_of_mem_profileSet hφ (t + (m : ℝ) * h), nonneg_of_mem_profileSet hφ t]
    have hsum' : (m : ℝ) * (Real.exp (β * t) * (φ (t + h) - φ t)) ≤
        Real.exp (β * t) * (Real.exp β * K) :=
      (hsum.trans (mul_le_mul_of_nonneg_left hboundK (Real.exp_pos _).le)).trans_eq
        (by rw [mul_add, mul_one, Real.exp_add, mul_assoc])
    have hm_diff : (m : ℝ) * (φ (t + h) - φ t) ≤ Real.exp β * K := by
      have hexp_pos : 0 < Real.exp (β * t) := Real.exp_pos _; nlinarith
    calc φ (t + h) - φ t
        ≤ (2 * (m : ℝ) * h) * (φ (t + h) - φ t) :=
          le_mul_of_one_le_left (sub_nonneg.2 (hφ.2.2.1 (by linarith))) h1_le_two_mh
      _ = (2 * h) * ((m : ℝ) * (φ (t + h) - φ t)) := by ring
      _ ≤ (2 * h) * (Real.exp β * K) := mul_le_mul_of_nonneg_left hm_diff (by positivity)
      _ = (2 * Real.exp β * K) * h := by ring
  · push Not at hh_half
    have hdiffK : φ (t + h) - φ t ≤ K := by
      linarith [le_K_of_mem_profileSet hφ (t + h), nonneg_of_mem_profileSet hφ t]
    calc φ (t + h) - φ t
        ≤ K * (2 * h) := hdiffK.trans (le_mul_of_one_le_right hK (by linarith))
      _ = 1 * (2 * K * h) := by ring
      _ ≤ Real.exp β * (2 * K * h) :=
          mul_le_mul_of_nonneg_right (Real.one_le_exp hβ) (by positivity)
      _ = (2 * Real.exp β * K) * h := by ring

/-- Every function $\phi \in \Gamma$ (for $\beta \ge 0$) is globally Lipschitz on $\mathbb{R}$
with Lipschitz constant $2 e^\beta K$. -/
theorem lipschitzWith_of_mem_profileSet {K β : ℝ} (hβ : 0 ≤ β) {φ : C(ℝ, ℝ)}
    (hφ : φ ∈ profileSet K β) : LipschitzWith (Real.toNNReal (2 * Real.exp β * K)) φ := by
  have hK : 0 ≤ K := (nonneg_of_mem_profileSet hφ 0).trans (le_K_of_mem_profileSet hφ 0)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  rcases le_total x y with hxy | hyx
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hφ.2.2.1 hxy)),
      dist_comm x y, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy)]
    simpa [← show y = x + (y - x) by ring] using
      sub_le_of_mem_profileSet hβ hφ x (y - x) (sub_nonneg.2 hxy)
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hφ.2.2.1 hyx)),
      Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hyx)]
    simpa [← show x = y + (x - y) by ring] using
      sub_le_of_mem_profileSet hβ hφ y (x - y) (sub_nonneg.2 hyx)

/-- Every function $\phi \in \Gamma$ (for $\beta \ge 0$) is absolutely continuous on every
compact interval $\mathrm{uIcc}\, a\, b \subseteq \mathbb{R}$. -/
theorem absolutelyContinuousOnInterval_of_mem_profileSet {K β : ℝ} (hβ : 0 ≤ β) {φ : C(ℝ, ℝ)}
    (hφ : φ ∈ profileSet K β) (a b : ℝ) : AbsolutelyContinuousOnInterval φ a b :=
  (lipschitzWith_of_mem_profileSet hβ hφ).lipschitzOnWith.absolutelyContinuousOnInterval

/-- The quasi-monotone operator
$\mathbf{H} : C(\mathbb{R}, \mathbb{R}) \to C(\mathbb{R}, \mathbb{R})$ defined by
$\mathbf{H}(\phi)(t) = f(\phi_t) + \beta \phi_t(0)$. -/
def monotoneOperator (τ : ℝ) (hτ : 0 ≤ τ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ) (hf : Continuous f)
    (β : ℝ) (φ : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun t ↦ f (historySegment τ φ t) + β * historySegment τ φ t ⟨0, ⟨neg_nonpos.2 hτ, le_rfl⟩⟩,
    (hf.comp (continuous_historySegment τ φ)).add <|
      continuous_const.mul ((continuous_eval_const _).comp (continuous_historySegment τ φ))⟩

theorem monotoneOperator_def (τ : ℝ) (hτ : 0 ≤ τ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ)
    (hf : Continuous f) (β : ℝ) (φ : C(ℝ, ℝ)) :
    monotoneOperator τ hτ f hf β φ =
      ⟨fun t ↦ f (historySegment τ φ t) +
          β * historySegment τ φ t ⟨0, ⟨neg_nonpos.2 hτ, le_rfl⟩⟩,
        (hf.comp (continuous_historySegment τ φ)).add <|
          continuous_const.mul
            ((continuous_eval_const _).comp (continuous_historySegment τ φ))⟩ := by rfl

theorem monotoneOperator_apply_zeroSeg (τ : ℝ) (hτ : 0 ≤ τ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ)
    (hf : Continuous f) (β : ℝ) (φ : C(ℝ, ℝ)) (t : ℝ) :
    monotoneOperator τ hτ f hf β φ t =
      f (historySegment τ φ t) + β * historySegment τ φ t ⟨0, ⟨neg_nonpos.2 hτ, le_rfl⟩⟩ := by
  rfl

@[simp, grind =]
theorem monotoneOperator_apply (τ : ℝ) (hτ : 0 ≤ τ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ)
    (hf : Continuous f) (β : ℝ) (φ : C(ℝ, ℝ)) (t : ℝ) :
    monotoneOperator τ hτ f hf β φ t = f (historySegment τ φ t) + β * φ t := by
  simp [monotoneOperator_apply_zeroSeg]

/-! ### Monotonicity and Asymptotics of $\mathbf{H}$ -/

/-- Non-negativity $\mathbf{H}(\phi)(t) \ge 0$ for $\phi \in \Gamma$ under
`HasNoIntermediateEquilibrium` and `IsExpQuasiMonotone`. -/
theorem monotoneOperator_nonneg {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ : C(ℝ, ℝ)} (hφ : φ ∈ profileSet K β) (t : ℝ) :
    0 ≤ monotoneOperator τ hτ f hf β φ t := by
  have h := hH2.2 (historySegment τ φ t) (constSegment τ 0)
    (fun _ ↦ ⟨le_rfl, nonneg_of_mem_profileSet hφ _, le_K_of_mem_profileSet hφ _⟩) ?_
  · simp only [constSegment_apply, historySegment_apply, zero_add, sub_zero, hH1.2.1] at h
    simpa [monotoneOperator_apply] using h
  · intro s₁ s₂ hs
    simp only [constSegment_apply, historySegment_apply, sub_zero]
    have hs' : (s₁ : ℝ) ≤ (s₂ : ℝ) := hs
    exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs' hH2.1))
      (hφ.2.2.1 (by linarith)) (nonneg_of_mem_profileSet hφ _) (Real.exp_pos _).le

/-- Monotonicity of $t \mapsto \mathbf{H}(\phi)(t)$ for $\phi \in \Gamma$ under
`IsExpQuasiMonotone`. -/
theorem monotone_monotoneOperator {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH2 : IsExpQuasiMonotone τ hτ f K β)
    {φ : C(ℝ, ℝ)} (hφ : φ ∈ profileSet K β) :
    Monotone (monotoneOperator τ hτ f hf β φ) := by
  intro t₁ t₂ ht
  rcases ht.eq_or_lt with rfl | hlt
  · exact le_rfl
  set d := t₂ - t₁
  have hd : 0 < d := sub_pos.2 hlt
  have h := hH2.2 (historySegment τ φ t₂) (historySegment τ φ t₁)
    (fun _ ↦ ⟨nonneg_of_mem_profileSet hφ _, hφ.2.2.1 (by linarith),
      le_K_of_mem_profileSet hφ _⟩) ?_
  · simp only [historySegment_apply, zero_add] at h; simp only [monotoneOperator_apply]; linarith
  · intro s₁ s₂ hs
    simp only [historySegment_apply]
    have hm := hφ.2.2.2 d hd (show (s₁ : ℝ) + t₁ ≤ s₂ + t₁ by linarith [show (s₁ : ℝ) ≤ s₂ from hs])
    have hrew : ∀ z : ℝ, Real.exp (β * z) * (φ (z + t₂) - φ (z + t₁)) =
        Real.exp (-β * t₁) * (Real.exp (β * (z + t₁)) * (φ ((z + t₁) + d) - φ (z + t₁))) := by
      intro z; rw [show z + t₂ = (z + t₁) + d by simp [d], ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hrew s₁, hrew s₂]
    exact mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le

/-- Order comparison $\mathbf{H}(\psi)(t) \le \mathbf{H}(\phi)(t)$ whenever
$0 \le \psi(t) \le \phi(t) \le K$ and $t \mapsto e^{\beta t}(\phi(t) - \psi(t))$ is
non-decreasing on $\mathbb{R}$. -/
theorem monotoneOperator_le_monotoneOperator {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ ψ : C(ℝ, ℝ)}
    (hbounds : ∀ t : ℝ, 0 ≤ ψ t ∧ ψ t ≤ φ t ∧ φ t ≤ K)
    (hmono : Monotone fun t : ℝ ↦ Real.exp (β * t) * (φ t - ψ t)) (t : ℝ) :
    monotoneOperator τ hτ f hf β ψ t ≤ monotoneOperator τ hτ f hf β φ t := by
  have h := hH2.2 (historySegment τ φ t) (historySegment τ ψ t)
    (fun s ↦ by simpa [historySegment_apply] using hbounds ((s : ℝ) + t)) ?_
  · simp only [historySegment_apply, zero_add] at h; simp only [monotoneOperator_apply]; linarith
  · intro s₁ s₂ hs
    simp only [historySegment_apply]
    have hm := hmono (show (s₁ : ℝ) + t ≤ (s₂ : ℝ) + t by linarith [show (s₁ : ℝ) ≤ s₂ from hs])
    have hrew : ∀ z : ℝ, Real.exp (β * z) * (φ (z + t) - ψ (z + t)) =
        Real.exp (-β * t) * (Real.exp (β * (z + t)) * (φ (z + t) - ψ (z + t))) := by
      intro z; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hrew s₁, hrew s₂]
    exact mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le

/-- Bundled monotonicity properties of $\mathbf{H}$ on the profile set $\Gamma$ under
`HasNoIntermediateEquilibrium` and `IsExpQuasiMonotone`. -/
theorem monotoneOperator_properties {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ : C(ℝ, ℝ)} (hφ : φ ∈ profileSet K β) :
    (∀ t : ℝ, 0 ≤ monotoneOperator τ hτ f hf β φ t) ∧
    Monotone (monotoneOperator τ hτ f hf β φ) ∧
    ∀ ψ : C(ℝ, ℝ), (∀ t : ℝ, 0 ≤ ψ t ∧ ψ t ≤ φ t ∧ φ t ≤ K) →
      Monotone (fun t : ℝ ↦ Real.exp (β * t) * (φ t - ψ t)) →
      ∀ t : ℝ, monotoneOperator τ hτ f hf β ψ t ≤ monotoneOperator τ hτ f hf β φ t :=
  ⟨monotoneOperator_nonneg hτ hf hH1 hH2 hφ, monotone_monotoneOperator hτ hf hH2 hφ,
    fun _ hbounds hmono t ↦ monotoneOperator_le_monotoneOperator hτ hf hH2 hbounds hmono t⟩

/-- Asymptotic limit $\lim_{t \to -\infty} \mathbf{H}(\phi)(t) = 0$ for $\phi \in \Gamma$. -/
theorem tendsto_monotoneOperator_atBot {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    {φ : C(ℝ, ℝ)} (hφ : φ ∈ profileSet K β) :
    Tendsto (monotoneOperator τ hτ f hf β φ) atBot (𝓝 0) := by
  rw [funext (monotoneOperator_apply τ hτ f hf β φ),
    show (0 : ℝ) = f (constSegment τ 0) + β * 0 by simp [hH1.2.1]]
  exact ((hf.tendsto _).comp (tendsto_historySegment_atBot hφ.1)).add (hφ.1.const_mul β)

/-- Asymptotic limit $\lim_{t \to +\infty} \mathbf{H}(\phi)(t) = \beta K$ for $\phi \in \Gamma$. -/
theorem tendsto_monotoneOperator_atTop {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    {φ : C(ℝ, ℝ)} (hφ : φ ∈ profileSet K β) :
    Tendsto (monotoneOperator τ hτ f hf β φ) atTop (𝓝 (β * K)) := by
  rw [funext (monotoneOperator_apply τ hτ f hf β φ),
    show β * K = f (constSegment τ K) + β * K by simp [hH1.2.2.1]]
  exact ((hf.tendsto _).comp (tendsto_historySegment_atTop hφ.2.1)).add (hφ.2.1.const_mul β)

/-- Uniform upper bound $\mathbf{H}(\phi)(t) \le \beta K$ for $\phi \in \Gamma$. -/
theorem monotoneOperator_le_mul {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ : C(ℝ, ℝ)} (hφ : φ ∈ profileSet K β) (t : ℝ) :
    monotoneOperator τ hτ f hf β φ t ≤ β * K :=
  ge_of_tendsto (tendsto_monotoneOperator_atTop hτ hf hH1 hφ)
    ((eventually_ge_atTop t).mono fun _ hs ↦ monotone_monotoneOperator hτ hf hH2 hφ hs)

/-! ### Upper and Lower Solutions -/

/-- A continuous function $\varphi \in C(\mathbb{R}, \mathbb{R})$ is an upper solution of
$-u'(t) + f(u_t) = 0$ if $\varphi$ is differentiable almost everywhere on $\mathbb{R}$,
$\varphi' \in L^\infty(\mathbb{R})$, and $-\varphi'(t) + f(\varphi_t) \le 0$ for almost every
$t \in \mathbb{R}$. -/
def IsUpperSolution (τ : ℝ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ) (φ : C(ℝ, ℝ)) : Prop :=
  (∀ᵐ t ∂volume, DifferentiableAt ℝ φ t) ∧ MemLp (deriv φ) ⊤ volume ∧
  (∀ᵐ t ∂volume, -deriv φ t + f (historySegment τ φ t) ≤ 0)

@[simp, grind =]
theorem isUpperSolution_iff (τ : ℝ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ) (φ : C(ℝ, ℝ)) :
    IsUpperSolution τ f φ ↔
      (∀ᵐ t ∂volume, DifferentiableAt ℝ φ t) ∧ MemLp (deriv φ) ⊤ volume ∧
      (∀ᵐ t ∂volume, -deriv φ t + f (historySegment τ φ t) ≤ 0) := by rfl

/-- A continuous function $\varphi \in C(\mathbb{R}, \mathbb{R})$ is a lower solution of
$-u'(t) + f(u_t) = 0$ if $\varphi$ is differentiable almost everywhere on $\mathbb{R}$,
$\varphi' \in L^\infty(\mathbb{R})$, and $-\varphi'(t) + f(\varphi_t) \ge 0$ for almost every
$t \in \mathbb{R}$. -/
def IsLowerSolution (τ : ℝ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ) (φ : C(ℝ, ℝ)) : Prop :=
  (∀ᵐ t ∂volume, DifferentiableAt ℝ φ t) ∧ MemLp (deriv φ) ⊤ volume ∧
  (∀ᵐ t ∂volume, 0 ≤ -deriv φ t + f (historySegment τ φ t))

@[simp, grind =]
theorem isLowerSolution_iff (τ : ℝ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ) (φ : C(ℝ, ℝ)) :
    IsLowerSolution τ f φ ↔
      (∀ᵐ t ∂volume, DifferentiableAt ℝ φ t) ∧ MemLp (deriv φ) ⊤ volume ∧
      (∀ᵐ t ∂volume, 0 ≤ -deriv φ t + f (historySegment τ φ t)) := by rfl

/-! ### Exponential Convolution Helpers on $(-\infty, t]$ -/

private theorem integrableOn_exp_sub_Iic {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-β * (t - s))) (Set.Iic t) volume := by
  rw [show (fun s : ℝ ↦ Real.exp (-β * (t - s))) =
      fun s ↦ Real.exp (-β * t) * Real.exp (β * s) by ext s; rw [← Real.exp_add]; congr 1; ring]
  exact (integrableOn_exp_mul_Iic hβ t).const_mul (Real.exp (-β * t))

private theorem integral_exp_sub_Iic {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    (∫ s in Set.Iic t, Real.exp (-β * (t - s))) = 1 / β := by
  rw [show (fun s : ℝ ↦ Real.exp (-β * (t - s))) =
      fun s ↦ Real.exp (-β * t) * Real.exp (β * s) by ext s; rw [← Real.exp_add]; congr 1; ring,
    integral_const_mul, integral_exp_mul_Iic hβ t]
  have hexp : Real.exp (-β * t) * Real.exp (β * t) = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp (-β * t) * (Real.exp (β * t) / β)
      = (Real.exp (-β * t) * Real.exp (β * t)) / β := by ring
    _ = 1 / β := by rw [hexp]

private theorem integrableOn_exp_mul_of_bdd {β M : ℝ} (hβ : 0 < β) {h : ℝ → ℝ}
    (hh_cont : Continuous h) (hh_bdd : ∀ s : ℝ, ‖h s‖ ≤ M) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (β * s) * h s) (Set.Iic t) volume := by
  refine ((integrableOn_exp_mul_Iic hβ t).mul_const M).mono'
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      hh_cont).aestronglyMeasurable) (ae_of_all _ fun s ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (hh_bdd s) (Real.exp_pos _).le

private theorem integrableOn_exp_sub_mul_of_bdd {β M : ℝ} (hβ : 0 < β) {h : ℝ → ℝ}
    (hh_cont : Continuous h) (hh_bdd : ∀ s : ℝ, ‖h s‖ ≤ M) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-β * (t - s)) * h s) (Set.Iic t) volume := by
  rw [show (fun s : ℝ ↦ Real.exp (-β * (t - s)) * h s) =
      fun s ↦ Real.exp (-β * t) * (Real.exp (β * s) * h s) by
    ext s; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring]
  exact (integrableOn_exp_mul_of_bdd hβ hh_cont hh_bdd t).const_mul _

private theorem hasDerivAt_exp_sub_integral {β M : ℝ} (hβ : 0 < β) {h : ℝ → ℝ}
    (hh_cont : Continuous h) (hh_bdd : ∀ s : ℝ, ‖h s‖ ≤ M) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∫ s in Set.Iic u, Real.exp (-β * (u - s)) * h s)
      (-β * (∫ s in Set.Iic t, Real.exp (-β * (t - s)) * h s) + h t) t := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (β * s) * h s
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hh_cont
  have hg_int : ∀ u : ℝ, IntegrableOn g (Set.Iic u) volume :=
    integrableOn_exp_mul_of_bdd hβ hh_cont hh_bdd
  let G : ℝ → ℝ := fun u ↦ ∫ s in Set.Iic u, g s
  have hG_eq : G = fun u ↦ G 0 + ∫ s in (0 : ℝ)..u, g s := by
    ext u; have hsub := intervalIntegral.integral_Iic_sub_Iic (hg_int 0) (hg_int u)
    change ∫ s in Set.Iic u, g s = (∫ s in Set.Iic 0, g s) + ∫ s in (0 : ℝ)..u, g s; linarith
  have hG_deriv : HasDerivAt G (g t) t := by
    rw [hG_eq]; simpa using (hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (G 0)
  have hexp_deriv : HasDerivAt (fun u : ℝ ↦ Real.exp (-β * u)) (Real.exp (-β * t) * (-β)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-β)).exp
  have hfun_eq : (fun u : ℝ ↦ ∫ s in Set.Iic u, Real.exp (-β * (u - s)) * h s) =
      fun u : ℝ ↦ Real.exp (-β * u) * G u := by
    ext u; change _ = Real.exp (-β * u) * ∫ s in Set.Iic u, Real.exp (β * s) * h s
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hpt : (∫ s in Set.Iic t, Real.exp (-β * (t - s)) * h s) = Real.exp (-β * t) * G t :=
    congr_fun hfun_eq t
  rw [hfun_eq, hpt]
  convert hexp_deriv.mul hG_deriv using 1
  change -β * (Real.exp (-β * t) * G t) + h t =
    Real.exp (-β * t) * -β * G t + Real.exp (-β * t) * (Real.exp (β * t) * h t)
  have hexp_cancel : Real.exp (-β * t) * Real.exp (β * t) = 1 := by rw [← Real.exp_add]; simp
  calc -β * (Real.exp (-β * t) * G t) + h t
      = -β * (Real.exp (-β * t) * G t) + (Real.exp (-β * t) * Real.exp (β * t)) * h t := by
        rw [hexp_cancel, one_mul]
    _ = Real.exp (-β * t) * -β * G t + Real.exp (-β * t) * (Real.exp (β * t) * h t) := by ring

private theorem tendsto_exp_sub_integral_atBot {β : ℝ} (hβ : 0 < β) {h : ℝ → ℝ}
    (hh_bot : Tendsto h atBot (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ ∫ s in Set.Iic t, Real.exp (-β * (t - s)) * h s) atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hh_bot ⊢
  intro ε hε
  obtain ⟨A, hA⟩ := Filter.eventually_atBot.1 (hh_bot ((ε / 2) * β) (mul_pos (half_pos hε) hβ))
  refine Filter.eventually_atBot.2 ⟨A, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
  have hbound : ‖∫ s in Set.Iic t, Real.exp (-β * (t - s)) * h s‖ ≤
      ∫ s in Set.Iic t, Real.exp (-β * (t - s)) * ((ε / 2) * β) := by
    refine norm_integral_le_of_norm_le ((integrableOn_exp_sub_Iic hβ t).mul_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.dist_eq] using (hA s (hs.trans ht)).le) (Real.exp_pos _).le
  have heval : (∫ s in Set.Iic t, Real.exp (-β * (t - s)) * ((ε / 2) * β)) = ε / 2 := by
    rw [integral_mul_const, integral_exp_sub_Iic hβ t]; field_simp [hβ.ne']
  exact lt_of_le_of_lt (hbound.trans_eq heval) (half_lt_self hε)

private theorem tendsto_exp_sub_integral_atTop {β M L : ℝ} (hβ : 0 < β) {h : ℝ → ℝ}
    (hh_cont : Continuous h) (hh_bdd : ∀ s : ℝ, ‖h s‖ ≤ M) (hh_top : Tendsto h atTop (𝓝 L)) :
    Tendsto (fun t : ℝ ↦ ∫ s in Set.Iic t, Real.exp (-β * (t - s)) * h s) atTop (𝓝 (L / β)) := by
  have hM_nonneg : 0 ≤ M := (norm_nonneg (h 0)).trans (hh_bdd 0)
  have hL_le : ‖L‖ ≤ M :=
    le_of_tendsto (continuous_norm.tendsto L |>.comp hh_top) (Eventually.of_forall hh_bdd)
  have hdiff_bdd : ∀ s : ℝ, ‖h s - L‖ ≤ 2 * M := fun s ↦
    (norm_sub_le (h s) L).trans (by linarith [hh_bdd s])
  rw [Metric.tendsto_nhds] at hh_top ⊢
  intro ε hε
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.1 (hh_top ((ε / 2) * β) (mul_pos (half_pos hε) hβ))
  have htail_tendsto : Tendsto
      (fun t : ℝ ↦ Real.exp (-β * (t - A)) * ((2 * M) / β)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -(β * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hβ tendsto_id)
    rw [show (fun t : ℝ ↦ Real.exp (-β * (t - A)) * ((2 * M) / β)) =
        fun t ↦ Real.exp (β * A) * Real.exp (-(β * t)) * ((2 * M) / β) by
      ext t; congr 1; rw [← Real.exp_add]; congr 1; ring]
    simpa using ((Real.tendsto_exp_atBot.comp h1).const_mul (Real.exp (β * A))).mul_const
      ((2 * M) / β)
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1
    (Metric.tendsto_nhds.1 htail_tendsto (ε / 2) (half_pos hε))
  refine Filter.eventually_atTop.2 ⟨max A B, fun t ht ↦ ?_⟩
  have htA : A ≤ t := (le_max_left A B).trans ht
  have htB : B ≤ t := (le_max_right A B).trans ht
  have hint_t : IntegrableOn (fun s ↦ Real.exp (-β * (t - s)) * (h s - L)) (Set.Iic t) volume :=
    integrableOn_exp_sub_mul_of_bdd hβ (hh_cont.sub continuous_const) hdiff_bdd t
  have hsub_eq : (∫ s in Set.Iic t, Real.exp (-β * (t - s)) * h s) - L / β =
      ∫ s in Set.Iic t, Real.exp (-β * (t - s)) * (h s - L) := by
    rw [show L / β = ∫ s in Set.Iic t, Real.exp (-β * (t - s)) * L by
        rw [integral_mul_const, integral_exp_sub_Iic hβ t]; ring,
      ← integral_sub (integrableOn_exp_sub_mul_of_bdd hβ hh_cont hh_bdd t)
        ((integrableOn_exp_sub_Iic hβ t).mul_const L)]
    exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by ring
  have hsplit : (∫ s in Set.Iic t, Real.exp (-β * (t - s)) * (h s - L)) =
      (∫ s in Set.Iic A, Real.exp (-β * (t - s)) * (h s - L)) +
      ∫ s in Set.Ioc A t, Real.exp (-β * (t - s)) * (h s - L) := by
    rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      (hint_t.mono_set (Iic_subset_Iic.2 htA)) (hint_t.mono_set Ioc_subset_Iic_self),
      Iic_union_Ioc_eq_Iic htA]
  have hpart1 : ‖∫ s in Set.Iic A, Real.exp (-β * (t - s)) * (h s - L)‖ < ε / 2 := by
    have h1 : ‖∫ s in Set.Iic A, Real.exp (-β * (t - s)) * (h s - L)‖ ≤
        ∫ s in Set.Iic A, Real.exp (-β * (t - A)) * (Real.exp (-β * (A - s)) * (2 * M)) := by
      refine norm_integral_le_of_norm_le
        (((integrableOn_exp_sub_Iic hβ A).mul_const (2 * M)).const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with s _
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add,
        show -β * (t - s) = -β * (t - A) + -β * (A - s) by ring]
      exact mul_le_mul_of_nonneg_left (hdiff_bdd s) (Real.exp_pos _).le
    have h2 : (∫ s in Set.Iic A, Real.exp (-β * (t - A)) * (Real.exp (-β * (A - s)) * (2 * M))) =
        Real.exp (-β * (t - A)) * ((2 * M) / β) := by
      rw [integral_const_mul, integral_mul_const, integral_exp_sub_Iic hβ A]; ring
    have hlt := hB t htB
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact (h1.trans_eq h2).trans_lt hlt
  have hpart2 : ‖∫ s in Set.Ioc A t, Real.exp (-β * (t - s)) * (h s - L)‖ ≤ ε / 2 := by
    have h1 : ‖∫ s in Set.Ioc A t, Real.exp (-β * (t - s)) * (h s - L)‖ ≤
        ∫ s in Set.Ioc A t, Real.exp (-β * (t - s)) * ((ε / 2) * β) := by
      refine norm_integral_le_of_norm_le
        (((integrableOn_exp_sub_Iic hβ t).mono_set Ioc_subset_Iic_self).mul_const _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.dist_eq] using (hA s hs.1.le).le) (Real.exp_pos _).le
    have h2 : (∫ s in Set.Ioc A t, Real.exp (-β * (t - s)) * ((ε / 2) * β)) ≤
        ∫ s in Set.Iic t, Real.exp (-β * (t - s)) * ((ε / 2) * β) :=
      setIntegral_mono_set ((integrableOn_exp_sub_Iic hβ t).mul_const _)
        (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le (mul_nonneg (half_pos hε).le hβ.le))
        Ioc_subset_Iic_self.eventuallySubset
    have h3 : (∫ s in Set.Iic t, Real.exp (-β * (t - s)) * ((ε / 2) * β)) = ε / 2 := by
      rw [integral_mul_const, integral_exp_sub_Iic hβ t]; field_simp [hβ.ne']
    exact (h1.trans h2).trans_eq h3
  rw [Real.dist_eq, ← Real.norm_eq_abs, hsub_eq, hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

private theorem integral_Iic_add_right (g : ℝ → ℝ) (t d : ℝ) :
    (∫ θ in Set.Iic (t + d), g θ) = ∫ u in Set.Iic t, g (u + d) := by
  have hme : MeasurableEmbedding (fun u : ℝ ↦ u + d) :=
    (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
  have hmap := hme.setIntegral_map g (Set.Iic (t + d)) (μ := volume)
  rw [map_add_right_eq_self] at hmap
  rw [hmap, show (fun u : ℝ ↦ u + d) ⁻¹' Set.Iic (t + d) = Set.Iic t by ext u; simp]

/-! ### Integral Iteration Operator and Its Properties -/

/-- The integral iteration function
$x_1(t) = \int_{-\infty}^t e^{-\beta(t - s)} \mathbf{H}(\phi)(s)\, ds$. -/
def integralIterateFun (τ : ℝ) (hτ : 0 ≤ τ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ) (hf : Continuous f)
    (β : ℝ) (φ : C(ℝ, ℝ)) (t : ℝ) : ℝ :=
  ∫ s in Set.Iic t, Real.exp (-β * (t - s)) * monotoneOperator τ hτ f hf β φ s

theorem integralIterateFun_def (τ : ℝ) (hτ : 0 ≤ τ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ)
    (hf : Continuous f) (β : ℝ) (φ : C(ℝ, ℝ)) (t : ℝ) :
    integralIterateFun τ hτ f hf β φ t =
      ∫ s in Set.Iic t, Real.exp (-β * (t - s)) * monotoneOperator τ hτ f hf β φ s := by rfl

private theorem norm_monotoneOperator_le {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ : C(ℝ, ℝ)} (hφ : φ ∈ profileSet K β) (s : ℝ) :
    ‖monotoneOperator τ hτ f hf β φ s‖ ≤ β * K := by
  rw [Real.norm_of_nonneg (monotoneOperator_nonneg hτ hf hH1 hH2 hφ s)]
  exact monotoneOperator_le_mul hτ hf hH1 hH2 hφ s

/-- Integrability of $s \mapsto e^{-\beta(t - s)} \mathbf{H}(\phi)(s)$ on $(-\infty, t]$ for
$\phi \in \Gamma$. -/
theorem integrableOn_integralIterateFun {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ : C(ℝ, ℝ)} (hφ : φ ∈ profileSet K β) (t : ℝ) :
    IntegrableOn
      (fun s : ℝ ↦ Real.exp (-β * (t - s)) * monotoneOperator τ hτ f hf β φ s)
      (Set.Iic t) volume :=
  integrableOn_exp_sub_mul_of_bdd (beta_pos_of_isExpQuasiMonotone hτ hH1 hH2)
    (monotoneOperator τ hτ f hf β φ).continuous (norm_monotoneOperator_le hτ hf hH1 hH2 hφ) t

/-- Everywhere differentiability of `integralIterateFun`, solving the linear ODE
$x_1'(t) = -\beta x_1(t) + \mathbf{H}(\phi)(t)$ for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_integralIterateFun {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ : C(ℝ, ℝ)} (hφ : φ ∈ profileSet K β) (t : ℝ) :
    HasDerivAt (integralIterateFun τ hτ f hf β φ)
      (-β * integralIterateFun τ hτ f hf β φ t + monotoneOperator τ hτ f hf β φ t) t :=
  hasDerivAt_exp_sub_integral (beta_pos_of_isExpQuasiMonotone hτ hH1 hH2)
    (monotoneOperator τ hτ f hf β φ).continuous (norm_monotoneOperator_le hτ hf hH1 hH2 hφ) t

/-- The integral iteration operator bundled as a continuous map $C(\mathbb{R}, \mathbb{R})$ for
$\phi \in \Gamma$. -/
def integralIterate (τ : ℝ) (hτ : 0 ≤ τ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ) (hf : Continuous f)
    {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K) (hH2 : IsExpQuasiMonotone τ hτ f K β)
    (φ : C(ℝ, ℝ)) (hφ : φ ∈ profileSet K β) : C(ℝ, ℝ) :=
  ⟨integralIterateFun τ hτ f hf β φ,
    Differentiable.continuous fun t ↦
      (hasDerivAt_integralIterateFun hτ hf hH1 hH2 hφ t).differentiableAt⟩

theorem integralIterate_def (τ : ℝ) (hτ : 0 ≤ τ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ)
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) (φ : C(ℝ, ℝ)) (hφ : φ ∈ profileSet K β) :
    integralIterate τ hτ f hf hH1 hH2 φ hφ =
      ⟨integralIterateFun τ hτ f hf β φ,
        Differentiable.continuous fun t ↦
          (hasDerivAt_integralIterateFun hτ hf hH1 hH2 hφ t).differentiableAt⟩ := by rfl

@[simp, grind =]
theorem integralIterate_apply (τ : ℝ) (hτ : 0 ≤ τ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ)
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) (φ : C(ℝ, ℝ)) (hφ : φ ∈ profileSet K β) (t : ℝ) :
    integralIterate τ hτ f hf hH1 hH2 φ hφ t =
      ∫ s in Set.Iic t, Real.exp (-β * (t - s)) * monotoneOperator τ hτ f hf β φ s := by rfl

/-- `ContDiff ℝ 1` regularity of `integralIterate`. -/
theorem contDiff_integralIterate {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ : C(ℝ, ℝ)} (hφ : φ ∈ profileSet K β) :
    ContDiff ℝ 1 (integralIterate τ hτ f hf hH1 hH2 φ hφ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_integralIterateFun hτ hf hH1 hH2 hφ t).differentiableAt, ?_⟩
  have hderiv : deriv (integralIterate τ hτ f hf hH1 hH2 φ hφ) =
      fun t ↦ -β * integralIterate τ hτ f hf hH1 hH2 φ hφ t +
        monotoneOperator τ hτ f hf β φ t :=
    funext fun t ↦ (hasDerivAt_integralIterateFun hτ hf hH1 hH2 hφ t).deriv
  rw [hderiv]
  exact (continuous_const.mul (integralIterate τ hτ f hf hH1 hH2 φ hφ).continuous).add
    (monotoneOperator τ hτ f hf β φ).continuous

/-- The integral iteration operator maps the profile set $\Gamma$ into itself. -/
theorem integralIterate_mem_profileSet {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ : C(ℝ, ℝ)} (hφ : φ ∈ profileSet K β) :
    integralIterate τ hτ f hf hH1 hH2 φ hφ ∈ profileSet K β := by
  have hβ : 0 < β := beta_pos_of_isExpQuasiMonotone hτ hH1 hH2
  let H := monotoneOperator τ hτ f hf β φ
  let x₁ := integralIterate τ hτ f hf hH1 hH2 φ hφ
  have hH_mono : Monotone H := monotone_monotoneOperator hτ hf hH2 hφ
  have hH_bdd : ∀ s : ℝ, ‖H s‖ ≤ β * K := norm_monotoneOperator_le hτ hf hH1 hH2 hφ
  have hshift_sub : ∀ t d : ℝ,
      x₁ (t + d) - x₁ t = ∫ u in Set.Iic t, Real.exp (-β * (t - u)) * (H (u + d) - H u) := by
    intro t d
    change (∫ θ in Set.Iic (t + d), Real.exp (-β * (t + d - θ)) * H θ) -
        (∫ u in Set.Iic t, Real.exp (-β * (t - u)) * H u) = _
    rw [integral_Iic_add_right, show (fun u : ℝ ↦ Real.exp (-β * (t + d - (u + d))) * H (u + d)) =
        fun u ↦ Real.exp (-β * (t - u)) * H (u + d) by ext u; congr 2; ring,
      ← integral_sub
        (integrableOn_exp_sub_mul_of_bdd hβ (h := fun u ↦ H (u + d))
          (H.continuous.comp (continuous_id.add continuous_const)) (fun u ↦ hH_bdd (u + d)) t)
        (integrableOn_exp_sub_mul_of_bdd hβ H.continuous hH_bdd t)]
    exact setIntegral_congr_fun measurableSet_Iic fun u _ ↦ by ring
  refine ⟨tendsto_exp_sub_integral_atBot hβ (tendsto_monotoneOperator_atBot hτ hf hH1 hφ), ?_,
    ?_, ?_⟩
  · have htop := tendsto_exp_sub_integral_atTop hβ H.continuous hH_bdd
      (tendsto_monotoneOperator_atTop hτ hf hH1 hφ)
    rwa [mul_div_cancel_left₀ K hβ.ne'] at htop
  · intro t₁ t₂ ht
    have h1 := hshift_sub t₁ (t₂ - t₁); rw [add_sub_cancel] at h1
    have hnonneg : 0 ≤ ∫ u in Set.Iic t₁, Real.exp (-β * (t₁ - u)) * (H (u + (t₂ - t₁)) - H u) :=
      integral_nonneg fun u ↦ mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (hH_mono (by linarith)))
    change x₁ t₁ ≤ x₁ t₂; linarith
  · intro s hs t₁ t₂ ht
    have hident : ∀ t : ℝ, Real.exp (β * t) * (x₁ (t + s) - x₁ t) =
        ∫ u in Set.Iic t, Real.exp (β * u) * (H (u + s) - H u) := by
      intro t; rw [hshift_sub t s, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Iic fun u _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    change Real.exp (β * t₁) * (x₁ (t₁ + s) - x₁ t₁) ≤
      Real.exp (β * t₂) * (x₁ (t₂ + s) - x₁ t₂)
    rw [hident t₁, hident t₂]
    refine setIntegral_mono_set
      (integrableOn_exp_mul_of_bdd hβ (h := fun u ↦ H (u + s) - H u)
        ((H.continuous.comp (continuous_id.add continuous_const)).sub H.continuous)
        (M := 2 * (β * K))
        (fun u ↦ (norm_sub_le _ _).trans (by linarith [hH_bdd (u + s), hH_bdd u])) t₂)
      (ae_of_all _ fun u ↦ mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (hH_mono (by linarith))))
      (Iic_subset_Iic.2 ht).eventuallySubset

/-- For an upper solution $\bar{\varphi} \in \Gamma$, the function
$t \mapsto e^{\beta t}(\bar{\varphi}(t) - x_1(t))$ is non-decreasing on $\mathbb{R}$. -/
theorem monotone_exp_mul_sub_integralIterate {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ_sup : C(ℝ, ℝ)}
    (hsup_sol : IsUpperSolution τ f φ_sup) (hsup_mem : φ_sup ∈ profileSet K β) :
    Monotone fun t : ℝ ↦ Real.exp (β * t) *
      (φ_sup t - integralIterate τ hτ f hf hH1 hH2 φ_sup hsup_mem t) := by
  let x₁ := integralIterate τ hτ f hf hH1 hH2 φ_sup hsup_mem
  let W : ℝ → ℝ := fun s ↦ Real.exp (β * s) * (φ_sup s - x₁ s)
  intro a b hab
  have hexp_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ Real.exp (β * s)) a b :=
    ((Real.contDiff_exp.comp
      (contDiff_const.mul contDiff_id)).contDiffOn).absolutelyContinuousOnInterval
  have hW_ac : AbsolutelyContinuousOnInterval W a b := hexp_ac.mul
    ((absolutelyContinuousOnInterval_of_mem_profileSet hH2.1 hsup_mem a b).sub
      (contDiff_integralIterate hτ hf hH1 hH2 hsup_mem).contDiffOn.absolutelyContinuousOnInterval)
  have hftc := hW_ac.integral_deriv_eq_sub
  have hae_nonneg : 0 ≤ᵐ[volume] deriv W := by
    filter_upwards [hsup_sol.1, hsup_sol.2.2] with s hdiff hineq
    have hexp_d : HasDerivAt (fun u : ℝ ↦ Real.exp (β * u)) (Real.exp (β * s) * β) s := by
      simpa using ((hasDerivAt_id s).const_mul β).exp
    have hx₁_d : HasDerivAt x₁ (-β * x₁ s + monotoneOperator τ hτ f hf β φ_sup s) s :=
      hasDerivAt_integralIterateFun hτ hf hH1 hH2 hsup_mem s
    have hW_d : HasDerivAt W
        (Real.exp (β * s) * (deriv φ_sup s - f (historySegment τ φ_sup s))) s := by
      convert hexp_d.mul (hdiff.hasDerivAt.sub hx₁_d) using 1
      simp only [monotoneOperator_apply, Pi.sub_apply]; ring
    rw [Pi.zero_apply, hW_d.deriv]
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hint_nonneg := intervalIntegral.integral_nonneg_of_ae hab hae_nonneg
  linarith

/-- Pointwise upper bound $x_1(t) \le \bar{\varphi}(t)$ for an upper solution
$\bar{\varphi} \in \Gamma$. -/
theorem integralIterate_le_upper {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ_sup : C(ℝ, ℝ)}
    (hsup_sol : IsUpperSolution τ f φ_sup) (hsup_mem : φ_sup ∈ profileSet K β) (t : ℝ) :
    integralIterate τ hτ f hf hH1 hH2 φ_sup hsup_mem t ≤ φ_sup t := by
  have hβ : 0 < β := beta_pos_of_isExpQuasiMonotone hτ hH1 hH2
  let x₁ := integralIterate τ hτ f hf hH1 hH2 φ_sup hsup_mem
  have hx₁_mem : x₁ ∈ profileSet K β := integralIterate_mem_profileSet hτ hf hH1 hH2 hsup_mem
  have hW_mono := monotone_exp_mul_sub_integralIterate hτ hf hH1 hH2 hsup_sol hsup_mem
  have hexp_bot : Tendsto (fun a : ℝ ↦ Real.exp (β * a)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hβ tendsto_id)
  have hW_bot : Tendsto (fun a : ℝ ↦ Real.exp (β * a) * (φ_sup a - x₁ a)) atBot (𝓝 0) := by
    simpa [mul_zero, sub_self] using hexp_bot.mul (hsup_mem.1.sub hx₁_mem.1)
  have hW_nonneg : 0 ≤ Real.exp (β * t) * (φ_sup t - x₁ t) :=
    le_of_tendsto hW_bot ((eventually_le_atBot t).mono fun a ha ↦ hW_mono ha)
  have hexp_pos : 0 < Real.exp (β * t) := Real.exp_pos _; nlinarith

/-- For an upper solution $\bar{\varphi} \in \Gamma$ and a quasi-monotonically ordered lower
solution $\underline{\varphi}$, $t \mapsto e^{\beta t}(x_1(t) - \underline{\varphi}(t))$ is
non-decreasing on $\mathbb{R}$. -/
theorem monotone_exp_mul_integralIterate_sub_lower {τ : ℝ} (hτ : 0 ≤ τ)
    {f : C(Set.Icc (-τ) 0, ℝ) → ℝ} (hf : Continuous f) {K β : ℝ}
    (hH1 : HasNoIntermediateEquilibrium τ f K) (hH2 : IsExpQuasiMonotone τ hτ f K β)
    {φ_sup φ_sub : C(ℝ, ℝ)} (hsup_mem : φ_sup ∈ profileSet K β)
    (hsub_sol : IsLowerSolution τ f φ_sub)
    (hC1 : ∀ t : ℝ, 0 ≤ φ_sub t ∧ φ_sub t ≤ φ_sup t ∧ φ_sup t ≤ K)
    (hC3 : Monotone fun t : ℝ ↦ Real.exp (β * t) * (φ_sup t - φ_sub t)) :
    Monotone fun t : ℝ ↦ Real.exp (β * t) *
      (integralIterate τ hτ f hf hH1 hH2 φ_sup hsup_mem t - φ_sub t) := by
  let x₁ := integralIterate τ hτ f hf hH1 hH2 φ_sup hsup_mem
  let D : ℝ → ℝ := fun s ↦ Real.exp (β * s) * (x₁ s - φ_sup s)
  let H₀ : ℝ → ℝ := fun s ↦ Real.exp (β * s) * (φ_sup s - φ_sub s)
  let V : ℝ → ℝ := fun s ↦ Real.exp (β * s) * (x₁ s - φ_sub s)
  intro a b hab
  have hexp_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ Real.exp (β * s)) a b :=
    ((Real.contDiff_exp.comp
      (contDiff_const.mul contDiff_id)).contDiffOn).absolutelyContinuousOnInterval
  have hsup_ac := absolutelyContinuousOnInterval_of_mem_profileSet hH2.1 hsup_mem a b
  have hx₁_ac : AbsolutelyContinuousOnInterval x₁ a b :=
    (contDiff_integralIterate hτ hf hH1 hH2 hsup_mem).contDiffOn.absolutelyContinuousOnInterval
  have hD_ac : AbsolutelyContinuousOnInterval D a b := hexp_ac.mul (hx₁_ac.sub hsup_ac)
  have hD_ftc : ∫ s in a..b, deriv D s = D b - D a := hD_ac.integral_deriv_eq_sub
  have hH₀_mem := (hC3.monotoneOn (uIcc a b)).intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le (sub_nonneg.2 (hC3 hab))] at hH₀_mem
  have hH₀_le : ∫ s in a..b, deriv H₀ s ≤ H₀ b - H₀ a := hH₀_mem.2
  have hsum_int := intervalIntegral.integral_add hD_ac.intervalIntegrable_deriv
    (hC3.monotoneOn (uIcc a b)).intervalIntegrable_deriv
  have hae_nonneg : 0 ≤ᵐ[volume.restrict (Icc a b)] fun s ↦ deriv D s + deriv H₀ s := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hsup_ac.ae_differentiableAt, hsub_sol.1, hsub_sol.2.2] with s hsup_d
      hsub_d hsub_ineq hs_mem
    have hsup_d' : DifferentiableAt ℝ φ_sup s := hsup_d (by rwa [uIcc_of_le hab])
    have hexp_d : HasDerivAt (fun u : ℝ ↦ Real.exp (β * u)) (Real.exp (β * s) * β) s := by
      simpa using ((hasDerivAt_id s).const_mul β).exp
    have hx₁_d : HasDerivAt x₁ (-β * x₁ s + monotoneOperator τ hτ f hf β φ_sup s) s :=
      hasDerivAt_integralIterateFun hτ hf hH1 hH2 hsup_mem s
    have hD_d : HasDerivAt D ((Real.exp (β * s) * β) * (x₁ s - φ_sup s) +
        Real.exp (β * s) * ((-β * x₁ s + monotoneOperator τ hτ f hf β φ_sup s) -
          deriv φ_sup s)) s := by convert hexp_d.mul (hx₁_d.sub hsup_d'.hasDerivAt) using 1
    have hH₀_d : HasDerivAt H₀ ((Real.exp (β * s) * β) * (φ_sup s - φ_sub s) +
        Real.exp (β * s) * (deriv φ_sup s - deriv φ_sub s)) s := by
      convert hexp_d.mul (hsup_d'.hasDerivAt.sub hsub_d.hasDerivAt) using 1
    rw [Pi.zero_apply, hD_d.deriv, hH₀_d.deriv]
    have hH_cmp := monotoneOperator_le_monotoneOperator hτ hf hH2 hC1 hC3 s
    have halg : (Real.exp (β * s) * β) * (x₁ s - φ_sup s) +
          Real.exp (β * s) * ((-β * x₁ s + monotoneOperator τ hτ f hf β φ_sup s) -
            deriv φ_sup s) +
        ((Real.exp (β * s) * β) * (φ_sup s - φ_sub s) +
          Real.exp (β * s) * (deriv φ_sup s - deriv φ_sub s)) =
        Real.exp (β * s) *
          ((monotoneOperator τ hτ f hf β φ_sup s - monotoneOperator τ hτ f hf β φ_sub s) +
            (-deriv φ_sub s + f (historySegment τ φ_sub s))) := by
      simp only [monotoneOperator_apply]; ring
    rw [halg]; exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hint_nonneg := intervalIntegral.integral_nonneg_of_ae_restrict hab hae_nonneg
  change V a ≤ V b
  have hdiff : V b - V a = (D b - D a) + (H₀ b - H₀ a) := by
    change Real.exp (β * b) * (x₁ b - φ_sub b) - Real.exp (β * a) * (x₁ a - φ_sub a) =
      (Real.exp (β * b) * (x₁ b - φ_sup b) - Real.exp (β * a) * (x₁ a - φ_sup a)) +
      (Real.exp (β * b) * (φ_sup b - φ_sub b) - Real.exp (β * a) * (φ_sup a - φ_sub a)); ring
  linarith

/-- Pointwise lower bound $\underline{\varphi}(t) \le x_1(t)$ for a quasi-monotonically ordered
lower solution $\underline{\varphi}$. -/
theorem lower_le_integralIterate {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ_sup φ_sub : C(ℝ, ℝ)}
    (hsup_mem : φ_sup ∈ profileSet K β) (hsub_sol : IsLowerSolution τ f φ_sub)
    (hC1 : ∀ t : ℝ, 0 ≤ φ_sub t ∧ φ_sub t ≤ φ_sup t ∧ φ_sup t ≤ K)
    (hC3 : Monotone fun t : ℝ ↦ Real.exp (β * t) * (φ_sup t - φ_sub t)) (t : ℝ) :
    φ_sub t ≤ integralIterate τ hτ f hf hH1 hH2 φ_sup hsup_mem t := by
  have hβ : 0 < β := beta_pos_of_isExpQuasiMonotone hτ hH1 hH2
  let x₁ := integralIterate τ hτ f hf hH1 hH2 φ_sup hsup_mem
  have hx₁_mem : x₁ ∈ profileSet K β := integralIterate_mem_profileSet hτ hf hH1 hH2 hsup_mem
  have hV_mono :=
    monotone_exp_mul_integralIterate_sub_lower hτ hf hH1 hH2 hsup_mem hsub_sol hC1 hC3
  have hsub_bot : Tendsto φ_sub atBot (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsup_mem.1
      (fun a ↦ (hC1 a).1) (fun a ↦ (hC1 a).2.1)
  have hexp_bot : Tendsto (fun a : ℝ ↦ Real.exp (β * a)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hβ tendsto_id)
  have hV_bot : Tendsto (fun a : ℝ ↦ Real.exp (β * a) * (x₁ a - φ_sub a)) atBot (𝓝 0) := by
    simpa [mul_zero, sub_self] using hexp_bot.mul (hx₁_mem.1.sub hsub_bot)
  have hV_nonneg : 0 ≤ Real.exp (β * t) * (x₁ t - φ_sub t) :=
    le_of_tendsto hV_bot ((eventually_le_atBot t).mono fun a ha ↦ hV_mono ha)
  have hexp_pos : 0 < Real.exp (β * t) := Real.exp_pos _; nlinarith

/-- For an upper solution $\bar{\varphi} \in \Gamma$, its integral iterate $x_1$ is again an
upper solution of $-u'(t) + f(u_t) = 0$. -/
theorem isUpperSolution_integralIterate {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ_sup : C(ℝ, ℝ)}
    (hsup_sol : IsUpperSolution τ f φ_sup) (hsup_mem : φ_sup ∈ profileSet K β) :
    IsUpperSolution τ f (integralIterate τ hτ f hf hH1 hH2 φ_sup hsup_mem) := by
  let x₁ := integralIterate τ hτ f hf hH1 hH2 φ_sup hsup_mem
  have hx₁_mem := integralIterate_mem_profileSet hτ hf hH1 hH2 hsup_mem
  have hderiv_eq : deriv x₁ = fun t ↦ -β * x₁ t + monotoneOperator τ hτ f hf β φ_sup t :=
    funext fun t ↦ (hasDerivAt_integralIterateFun hτ hf hH1 hH2 hsup_mem t).deriv
  refine ⟨ae_of_all _ fun t ↦
      (hasDerivAt_integralIterateFun hτ hf hH1 hH2 hsup_mem t).differentiableAt, ?_, ?_⟩
  · refine memLp_top_of_bound (C := β * K) ?_ (ae_of_all _ fun t ↦ ?_)
    · rw [hderiv_eq]
      exact ((continuous_const.mul x₁.continuous).add
        (monotoneOperator τ hτ f hf β φ_sup).continuous).aestronglyMeasurable
    · rw [hderiv_eq, Real.norm_eq_abs, abs_le]
      have hx0 := nonneg_of_mem_profileSet hx₁_mem t
      have hxK := le_K_of_mem_profileSet hx₁_mem t
      have hH0 := monotoneOperator_nonneg hτ hf hH1 hH2 hsup_mem t
      have hHK := monotoneOperator_le_mul hτ hf hH1 hH2 hsup_mem t
      have hβ0 := hH2.1
      constructor <;> nlinarith
  · refine ae_of_all _ fun t ↦ ?_
    rw [hderiv_eq]
    have hH_cmp := monotoneOperator_le_monotoneOperator hτ hf hH2
      (fun s ↦ ⟨nonneg_of_mem_profileSet hx₁_mem s,
        integralIterate_le_upper hτ hf hH1 hH2 hsup_sol hsup_mem s,
        le_K_of_mem_profileSet hsup_mem s⟩)
      (monotone_exp_mul_sub_integralIterate hτ hf hH1 hH2 hsup_sol hsup_mem) t
    simp only [monotoneOperator_apply] at hH_cmp ⊢; linarith

/-- Bundled statement for the first integral iterate $x_1$: it solves the linear ODE
$x_1'(t) = -\beta x_1(t) + \mathbf{H}(\bar{\varphi})(t)$, belongs to $\Gamma$, and lies
pointwise between $\underline{\varphi}$ and $\bar{\varphi}$. -/
theorem integralIterate_lemaop {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ_sup φ_sub : C(ℝ, ℝ)}
    (hsup_sol : IsUpperSolution τ f φ_sup) (hsup_mem : φ_sup ∈ profileSet K β)
    (hsub_sol : IsLowerSolution τ f φ_sub)
    (hC1 : ∀ t : ℝ, 0 ≤ φ_sub t ∧ φ_sub t ≤ φ_sup t ∧ φ_sup t ≤ K)
    (hC3 : Monotone fun t : ℝ ↦ Real.exp (β * t) * (φ_sup t - φ_sub t)) :
    let x₁ := integralIterate τ hτ f hf hH1 hH2 φ_sup hsup_mem
    (∀ t : ℝ, HasDerivAt x₁ (-β * x₁ t + monotoneOperator τ hτ f hf β φ_sup t) t) ∧
    x₁ ∈ profileSet K β ∧ ∀ t : ℝ, φ_sub t ≤ x₁ t ∧ x₁ t ≤ φ_sup t :=
  ⟨fun t ↦ hasDerivAt_integralIterateFun hτ hf hH1 hH2 hsup_mem t,
    integralIterate_mem_profileSet hτ hf hH1 hH2 hsup_mem,
    fun t ↦ ⟨lower_le_integralIterate hτ hf hH1 hH2 hsup_mem hsub_sol hC1 hC3 t,
      integralIterate_le_upper hτ hf hH1 hH2 hsup_sol hsup_mem t⟩⟩

/-- Bundled quasi-monotone comparison and upper-solution preservation for the first integral
iterate $x_1$. -/
theorem integralIterate_lemmaSS {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ_sup φ_sub : C(ℝ, ℝ)}
    (hsup_sol : IsUpperSolution τ f φ_sup) (hsup_mem : φ_sup ∈ profileSet K β)
    (hsub_sol : IsLowerSolution τ f φ_sub)
    (hC1 : ∀ t : ℝ, 0 ≤ φ_sub t ∧ φ_sub t ≤ φ_sup t ∧ φ_sup t ≤ K)
    (hC3 : Monotone fun t : ℝ ↦ Real.exp (β * t) * (φ_sup t - φ_sub t)) :
    let x₁ := integralIterate τ hτ f hf hH1 hH2 φ_sup hsup_mem
    Monotone (fun t : ℝ ↦ Real.exp (β * t) * (φ_sup t - x₁ t)) ∧
    Monotone (fun t : ℝ ↦ Real.exp (β * t) * (x₁ t - φ_sub t)) ∧ IsUpperSolution τ f x₁ :=
  ⟨monotone_exp_mul_sub_integralIterate hτ hf hH1 hH2 hsup_sol hsup_mem,
    monotone_exp_mul_integralIterate_sub_lower hτ hf hH1 hH2 hsup_mem hsub_sol hC1 hC3,
    isUpperSolution_integralIterate hτ hf hH1 hH2 hsup_sol hsup_mem⟩

/-! ### Inductive Iteration Sequence $x_m$, Pointwise Limit, and Existence Theorem -/

private def iterateSeqAux (τ : ℝ) (hτ : 0 ≤ τ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ) (hf : Continuous f)
    {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K) (hH2 : IsExpQuasiMonotone τ hτ f K β)
    (φ_sup : C(ℝ, ℝ)) (hsup_mem : φ_sup ∈ profileSet K β) :
    ℕ → { x : C(ℝ, ℝ) // x ∈ profileSet K β }
  | 0 => ⟨φ_sup, hsup_mem⟩
  | m + 1 =>
    let xm := iterateSeqAux τ hτ f hf hH1 hH2 φ_sup hsup_mem m
    ⟨integralIterate τ hτ f hf hH1 hH2 xm.1 xm.2, integralIterate_mem_profileSet hτ hf hH1 hH2 xm.2⟩

/-- The inductive monotone iteration sequence $x_m \in C(\mathbb{R}, \mathbb{R})$ starting at
$x_0 = \bar{\varphi}$ and solving $x_{m+1}'(t) = -\beta x_{m+1}(t) + \mathbf{H}(x_m)(t)$. -/
def iterateSeq (τ : ℝ) (hτ : 0 ≤ τ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ) (hf : Continuous f)
    {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K) (hH2 : IsExpQuasiMonotone τ hτ f K β)
    (φ_sup : C(ℝ, ℝ)) (hsup_mem : φ_sup ∈ profileSet K β) (m : ℕ) : C(ℝ, ℝ) :=
  (iterateSeqAux τ hτ f hf hH1 hH2 φ_sup hsup_mem m).1

/-- Every iterate $x_m$ belongs to the profile set $\Gamma$. -/
theorem iterateSeq_mem_profileSet {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ_sup : C(ℝ, ℝ)}
    (hsup_mem : φ_sup ∈ profileSet K β) (m : ℕ) :
    iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem m ∈ profileSet K β :=
  (iterateSeqAux τ hτ f hf hH1 hH2 φ_sup hsup_mem m).2

@[simp, grind =]
theorem iterateSeq_zero (τ : ℝ) (hτ : 0 ≤ τ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ) (hf : Continuous f)
    {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K) (hH2 : IsExpQuasiMonotone τ hτ f K β)
    (φ_sup : C(ℝ, ℝ)) (hsup_mem : φ_sup ∈ profileSet K β) :
    iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem 0 = φ_sup := by rfl

@[simp, grind =]
theorem iterateSeq_succ (τ : ℝ) (hτ : 0 ≤ τ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ) (hf : Continuous f)
    {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K) (hH2 : IsExpQuasiMonotone τ hτ f K β)
    (φ_sup : C(ℝ, ℝ)) (hsup_mem : φ_sup ∈ profileSet K β) (m : ℕ) :
    iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem (m + 1) =
      integralIterate τ hτ f hf hH1 hH2 (iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem m)
        (iterateSeq_mem_profileSet hτ hf hH1 hH2 hsup_mem m) := by rfl

theorem iterateSeq_succ_apply (τ : ℝ) (hτ : 0 ≤ τ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ)
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) (φ_sup : C(ℝ, ℝ)) (hsup_mem : φ_sup ∈ profileSet K β)
    (m : ℕ) (t : ℝ) :
    iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem (m + 1) t =
      ∫ s in Set.Iic t, Real.exp (-β * (t - s)) *
        monotoneOperator τ hτ f hf β (iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem m) s := by rfl

/-- Every iterate $x_m$ is an upper solution of $-u'(t) + f(u_t) = 0$. -/
theorem isUpperSolution_iterateSeq {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ_sup : C(ℝ, ℝ)}
    (hsup_sol : IsUpperSolution τ f φ_sup) (hsup_mem : φ_sup ∈ profileSet K β) (m : ℕ) :
    IsUpperSolution τ f (iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem m) := by
  induction m with
  | zero => exact hsup_sol
  | succ m ih =>
    rw [iterateSeq_succ]
    exact isUpperSolution_integralIterate hτ hf hH1 hH2 ih
      (iterateSeq_mem_profileSet hτ hf hH1 hH2 hsup_mem m)

/-- For every $m \in \mathbb{N}$, $t \mapsto e^{\beta t}(x_m(t) - x_{m+1}(t))$ is non-decreasing
on $\mathbb{R}$. -/
theorem monotone_exp_mul_iterateSeq_sub_succ {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ_sup : C(ℝ, ℝ)}
    (hsup_sol : IsUpperSolution τ f φ_sup) (hsup_mem : φ_sup ∈ profileSet K β) (m : ℕ) :
    Monotone fun t : ℝ ↦ Real.exp (β * t) *
      (iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem m t -
        iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem (m + 1) t) := by
  simp only [iterateSeq_succ]
  exact monotone_exp_mul_sub_integralIterate hτ hf hH1 hH2
    (isUpperSolution_iterateSeq hτ hf hH1 hH2 hsup_sol hsup_mem m)
    (iterateSeq_mem_profileSet hτ hf hH1 hH2 hsup_mem m)

/-- Pointwise antitonicity $x_n(t) \le x_m(t)$ for $m \le n$. -/
theorem iterateSeq_antitone {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ_sup : C(ℝ, ℝ)}
    (hsup_sol : IsUpperSolution τ f φ_sup) (hsup_mem : φ_sup ∈ profileSet K β) (t : ℝ) :
    Antitone (fun m : ℕ ↦ iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem m t) :=
  antitone_nat_of_succ_le fun m ↦ by
    rw [iterateSeq_succ]
    exact integralIterate_le_upper hτ hf hH1 hH2
      (isUpperSolution_iterateSeq hτ hf hH1 hH2 hsup_sol hsup_mem m)
      (iterateSeq_mem_profileSet hτ hf hH1 hH2 hsup_mem m) t

private theorem iterateSeq_lower_induction {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ_sup φ_sub : C(ℝ, ℝ)}
    (hsup_mem : φ_sup ∈ profileSet K β) (hsub_sol : IsLowerSolution τ f φ_sub)
    (hC1 : ∀ t : ℝ, 0 ≤ φ_sub t ∧ φ_sub t ≤ φ_sup t ∧ φ_sup t ≤ K)
    (hC3 : Monotone fun t : ℝ ↦ Real.exp (β * t) * (φ_sup t - φ_sub t)) (m : ℕ) :
    (∀ t : ℝ, φ_sub t ≤ iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem m t) ∧
    Monotone (fun t : ℝ ↦ Real.exp (β * t) *
      (iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem m t - φ_sub t)) := by
  induction m with
  | zero => exact ⟨fun t ↦ (hC1 t).2.1, hC3⟩
  | succ m ih =>
    have hxm_mem := iterateSeq_mem_profileSet hτ hf hH1 hH2 hsup_mem m
    simp only [iterateSeq_succ]
    exact ⟨fun t ↦ lower_le_integralIterate hτ hf hH1 hH2 hxm_mem hsub_sol
        (fun s ↦ ⟨(hC1 s).1, ih.1 s, le_K_of_mem_profileSet hxm_mem s⟩) ih.2 t,
      monotone_exp_mul_integralIterate_sub_lower hτ hf hH1 hH2 hxm_mem hsub_sol
        (fun s ↦ ⟨(hC1 s).1, ih.1 s, le_K_of_mem_profileSet hxm_mem s⟩) ih.2⟩

/-- For every $m \in \mathbb{N}$, $t \mapsto e^{\beta t}(x_m(t) - \underline{\varphi}(t))$ is
non-decreasing on $\mathbb{R}$. -/
theorem monotone_exp_mul_iterateSeq_sub_lower {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ_sup φ_sub : C(ℝ, ℝ)}
    (hsup_mem : φ_sup ∈ profileSet K β) (hsub_sol : IsLowerSolution τ f φ_sub)
    (hC1 : ∀ t : ℝ, 0 ≤ φ_sub t ∧ φ_sub t ≤ φ_sup t ∧ φ_sup t ≤ K)
    (hC3 : Monotone fun t : ℝ ↦ Real.exp (β * t) * (φ_sup t - φ_sub t)) (m : ℕ) :
    Monotone fun t : ℝ ↦ Real.exp (β * t) *
      (iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem m t - φ_sub t) :=
  (iterateSeq_lower_induction hτ hf hH1 hH2 hsup_mem hsub_sol hC1 hC3 m).2

/-- For all $m \in \mathbb{N}$ and $t \in \mathbb{R}$,
$0 \le \underline{\varphi}(t) \le x_{m+1}(t) \le x_m(t) \le \bar{\varphi}(t) \le K$. -/
theorem iterateSeq_bounds {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ_sup φ_sub : C(ℝ, ℝ)}
    (hsup_sol : IsUpperSolution τ f φ_sup) (hsup_mem : φ_sup ∈ profileSet K β)
    (hsub_sol : IsLowerSolution τ f φ_sub)
    (hC1 : ∀ t : ℝ, 0 ≤ φ_sub t ∧ φ_sub t ≤ φ_sup t ∧ φ_sup t ≤ K)
    (hC3 : Monotone fun t : ℝ ↦ Real.exp (β * t) * (φ_sup t - φ_sub t)) (m : ℕ) (t : ℝ) :
    0 ≤ φ_sub t ∧ φ_sub t ≤ iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem (m + 1) t ∧
    iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem (m + 1) t ≤
      iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem m t ∧
    iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem m t ≤ φ_sup t ∧ φ_sup t ≤ K :=
  ⟨(hC1 t).1, (iterateSeq_lower_induction hτ hf hH1 hH2 hsup_mem hsub_sol hC1 hC3 (m + 1)).1 t,
    iterateSeq_antitone hτ hf hH1 hH2 hsup_sol hsup_mem t (Nat.le_succ m),
    iterateSeq_antitone hτ hf hH1 hH2 hsup_sol hsup_mem t (Nat.zero_le m), (hC1 t).2.2⟩

/-- Pointwise limit $x(t) = \inf_{m \in \mathbb{N}} x_m(t)$ of the monotone iteration sequence. -/
def limitSolution (τ : ℝ) (hτ : 0 ≤ τ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ) (hf : Continuous f)
    {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K) (hH2 : IsExpQuasiMonotone τ hτ f K β)
    (φ_sup : C(ℝ, ℝ)) (hsup_mem : φ_sup ∈ profileSet K β) (t : ℝ) : ℝ :=
  ⨅ m : ℕ, iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem m t

theorem limitSolution_def (τ : ℝ) (hτ : 0 ≤ τ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ)
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) (φ_sup : C(ℝ, ℝ))
    (hsup_mem : φ_sup ∈ profileSet K β) (t : ℝ) :
    limitSolution τ hτ f hf hH1 hH2 φ_sup hsup_mem t =
      ⨅ m : ℕ, iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem m t := by rfl

private theorem bddBelow_iterateSeq_range {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ_sup : C(ℝ, ℝ)}
    (hsup_mem : φ_sup ∈ profileSet K β) (t : ℝ) :
    BddBelow (Set.range fun m : ℕ ↦ iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem m t) :=
  ⟨0, by rintro _ ⟨m, rfl⟩
         exact nonneg_of_mem_profileSet (iterateSeq_mem_profileSet hτ hf hH1 hH2 hsup_mem m) t⟩

/-- Pointwise convergence $x_m(t) \to x(t)$ as $m \to \infty$ for all $t \in \mathbb{R}$. -/
theorem tendsto_iterateSeq {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ_sup : C(ℝ, ℝ)}
    (hsup_sol : IsUpperSolution τ f φ_sup) (hsup_mem : φ_sup ∈ profileSet K β) (t : ℝ) :
    Tendsto (fun m : ℕ ↦ iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem m t)
      atTop (𝓝 (limitSolution τ hτ f hf hH1 hH2 φ_sup hsup_mem t)) :=
  tendsto_atTop_ciInf (iterateSeq_antitone hτ hf hH1 hH2 hsup_sol hsup_mem t)
    (bddBelow_iterateSeq_range hτ hf hH1 hH2 hsup_mem t)

private theorem lipschitzWith_iterateSeq_succ {τ : ℝ} (hτ : 0 ≤ τ)
    {f : C(Set.Icc (-τ) 0, ℝ) → ℝ} (hf : Continuous f) {K β : ℝ}
    (hH1 : HasNoIntermediateEquilibrium τ f K) (hH2 : IsExpQuasiMonotone τ hτ f K β)
    {φ_sup : C(ℝ, ℝ)} (hsup_mem : φ_sup ∈ profileSet K β) (m : ℕ) :
    LipschitzWith (Real.toNNReal (β * K))
      (iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem (m + 1)) := by
  let xm := iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem m
  have hxm_mem := iterateSeq_mem_profileSet hτ hf hH1 hH2 hsup_mem m
  let xm1 := iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem (m + 1)
  have hxm1_mem := iterateSeq_mem_profileSet hτ hf hH1 hH2 hsup_mem (m + 1)
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun t ↦ by rw [iterateSeq_succ]
                exact (hasDerivAt_integralIterateFun hτ hf hH1 hH2 hxm_mem t).differentiableAt)
    fun t ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (mul_nonneg hH2.1 hH1.1.le)]
  have hd : deriv xm1 t = -β * xm1 t + monotoneOperator τ hτ f hf β xm t := by
    change deriv (iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem (m + 1)) t = _
    rw [iterateSeq_succ]; exact (hasDerivAt_integralIterateFun hτ hf hH1 hH2 hxm_mem t).deriv
  change ‖deriv xm1 t‖ ≤ β * K
  rw [hd, Real.norm_eq_abs, abs_le]
  have hx0 := nonneg_of_mem_profileSet hxm1_mem t
  have hxK := le_K_of_mem_profileSet hxm1_mem t
  have hH0 := monotoneOperator_nonneg hτ hf hH1 hH2 hxm_mem t
  have hHK := monotoneOperator_le_mul hτ hf hH1 hH2 hxm_mem t
  have hβ0 := hH2.1
  constructor <;> nlinarith

/-- Global $\beta K$-Lipschitz continuity of the pointwise limit `limitSolution`. -/
theorem lipschitzWith_limitSolution {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ_sup : C(ℝ, ℝ)}
    (hsup_sol : IsUpperSolution τ f φ_sup) (hsup_mem : φ_sup ∈ profileSet K β) :
    LipschitzWith (Real.toNNReal (β * K)) (limitSolution τ hτ f hf hH1 hH2 φ_sup hsup_mem) := by
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  have ht₁ := (tendsto_add_atTop_iff_nat 1).2
    (tendsto_iterateSeq hτ hf hH1 hH2 hsup_sol hsup_mem t₁)
  have ht₂ := (tendsto_add_atTop_iff_nat 1).2
    (tendsto_iterateSeq hτ hf hH1 hH2 hsup_sol hsup_mem t₂)
  exact le_of_tendsto ((continuous_dist.tendsto _).comp (ht₁.prodMk_nhds ht₂))
    (Eventually.of_forall fun m ↦
      (lipschitzWith_iterateSeq_succ hτ hf hH1 hH2 hsup_mem m).dist_le_mul t₁ t₂)

/-- Continuity of `limitSolution`. -/
theorem continuous_limitSolution {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ_sup : C(ℝ, ℝ)}
    (hsup_sol : IsUpperSolution τ f φ_sup) (hsup_mem : φ_sup ∈ profileSet K β) :
    Continuous (limitSolution τ hτ f hf hH1 hH2 φ_sup hsup_mem) :=
  (lipschitzWith_limitSolution hτ hf hH1 hH2 hsup_sol hsup_mem).continuous

/-- `limitSolution` bundled as a continuous map $C(\mathbb{R}, \mathbb{R})$. -/
def limitSolutionMap (τ : ℝ) (hτ : 0 ≤ τ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ) (hf : Continuous f)
    {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K) (hH2 : IsExpQuasiMonotone τ hτ f K β)
    (φ_sup : C(ℝ, ℝ)) (hsup_sol : IsUpperSolution τ f φ_sup)
    (hsup_mem : φ_sup ∈ profileSet K β) : C(ℝ, ℝ) :=
  ⟨limitSolution τ hτ f hf hH1 hH2 φ_sup hsup_mem,
    continuous_limitSolution hτ hf hH1 hH2 hsup_sol hsup_mem⟩

@[simp, grind =]
theorem limitSolutionMap_apply (τ : ℝ) (hτ : 0 ≤ τ) (f : C(Set.Icc (-τ) 0, ℝ) → ℝ)
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) (φ_sup : C(ℝ, ℝ)) (hsup_sol : IsUpperSolution τ f φ_sup)
    (hsup_mem : φ_sup ∈ profileSet K β) (t : ℝ) :
    limitSolutionMap τ hτ f hf hH1 hH2 φ_sup hsup_sol hsup_mem t =
      limitSolution τ hτ f hf hH1 hH2 φ_sup hsup_mem t := by rfl

private theorem tendsto_historySegment_iterateSeq {τ : ℝ} (hτ : 0 ≤ τ)
    {f : C(Set.Icc (-τ) 0, ℝ) → ℝ} (hf : Continuous f) {K β : ℝ}
    (hH1 : HasNoIntermediateEquilibrium τ f K) (hH2 : IsExpQuasiMonotone τ hτ f K β)
    {φ_sup : C(ℝ, ℝ)} (hsup_sol : IsUpperSolution τ f φ_sup)
    (hsup_mem : φ_sup ∈ profileSet K β) (s : ℝ) :
    Tendsto
      (fun m : ℕ ↦ historySegment τ (iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem m) s) atTop
      (𝓝 (historySegment τ (limitSolutionMap τ hτ f hf hH1 hH2 φ_sup hsup_sol hsup_mem) s)) := by
  have hβ : 0 < β := beta_pos_of_isExpQuasiMonotone hτ hH1 hH2
  have hK : 0 < K := hH1.1
  have hL : 0 < β * K := mul_pos hβ hK
  let seq := iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem
  let x := limitSolutionMap τ hτ f hf hH1 hH2 φ_sup hsup_sol hsup_mem
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / (3 * (β * K))
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hL)
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun z : Set.Icc (-τ) 0 ↦ Metric.ball z δ) (fun _ ↦ Metric.isOpen_ball)
    (fun y _ ↦ mem_iUnion.2 ⟨y, Metric.mem_ball_self hδ⟩)
  have hfin : ∀ᶠ k : ℕ in atTop, ∀ z ∈ S,
      dist (seq (k + 1) ((z : ℝ) + s)) (x ((z : ℝ) + s)) < ε / 3 :=
    (Finset.eventually_all S).2 fun z _ ↦ Metric.tendsto_nhds.1 ((tendsto_add_atTop_iff_nat 1).2
      (tendsto_iterateSeq hτ hf hH1 hH2 hsup_sol hsup_mem ((z : ℝ) + s))) (ε / 3) (by linarith)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hfin
  refine Filter.eventually_atTop.2 ⟨N + 1, fun m hm ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel (by lia)).symm⟩
  rw [ContinuousMap.dist_lt_iff hε]
  intro y
  obtain ⟨z, hzS, hyz⟩ := mem_iUnion₂.1 (hS (mem_univ y))
  have hyz_real : dist ((y : ℝ) + s) ((z : ℝ) + s) < δ := by simpa [Subtype.dist_eq] using hyz
  have h1 : dist (seq (k + 1) ((y : ℝ) + s)) (seq (k + 1) ((z : ℝ) + s)) ≤
      (β * K) * dist ((y : ℝ) + s) ((z : ℝ) + s) := by
    have hlip := (lipschitzWith_iterateSeq_succ hτ hf hH1 hH2 hsup_mem k).dist_le_mul
      ((y : ℝ) + s) ((z : ℝ) + s)
    rwa [Real.coe_toNNReal _ hL.le] at hlip
  have h2 : dist (seq (k + 1) ((z : ℝ) + s)) (x ((z : ℝ) + s)) < ε / 3 := hN k (by lia) z hzS
  have h3 : dist (x ((z : ℝ) + s)) (x ((y : ℝ) + s)) ≤
      (β * K) * dist ((y : ℝ) + s) ((z : ℝ) + s) := by
    have hlip := (lipschitzWith_limitSolution hτ hf hH1 hH2 hsup_sol hsup_mem).dist_le_mul
      ((z : ℝ) + s) ((y : ℝ) + s)
    rwa [Real.coe_toNNReal _ hL.le, dist_comm ((z : ℝ) + s)] at hlip
  have hLδ : (β * K) * δ = ε / 3 := by
    change (β * K) * (ε / (3 * (β * K))) = ε / 3; field_simp [hβ.ne', hK.ne']
  have h1' := (h1.trans_lt (mul_lt_mul_of_pos_left hyz_real hL)).trans_eq hLδ
  have h3' := (h3.trans_lt (mul_lt_mul_of_pos_left hyz_real hL)).trans_eq hLδ
  simp only [historySegment_apply]
  exact (dist_triangle4 _ (seq (k + 1) ((z : ℝ) + s)) (x ((z : ℝ) + s)) _).trans_lt (by linarith)

private theorem tendsto_monotoneOperator_iterateSeq {τ : ℝ} (hτ : 0 ≤ τ)
    {f : C(Set.Icc (-τ) 0, ℝ) → ℝ} (hf : Continuous f) {K β : ℝ}
    (hH1 : HasNoIntermediateEquilibrium τ f K) (hH2 : IsExpQuasiMonotone τ hτ f K β)
    {φ_sup : C(ℝ, ℝ)} (hsup_sol : IsUpperSolution τ f φ_sup)
    (hsup_mem : φ_sup ∈ profileSet K β) (s : ℝ) :
    Tendsto
      (fun m : ℕ ↦ monotoneOperator τ hτ f hf β
        (iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem m) s) atTop
      (𝓝 (monotoneOperator τ hτ f hf β
        (limitSolutionMap τ hτ f hf hH1 hH2 φ_sup hsup_sol hsup_mem) s)) := by
  simp only [monotoneOperator_apply]
  exact ((hf.tendsto _).comp
    (tendsto_historySegment_iterateSeq hτ hf hH1 hH2 hsup_sol hsup_mem s)).add
      ((tendsto_iterateSeq hτ hf hH1 hH2 hsup_sol hsup_mem s).const_mul β)

/-- Integral fixed-point equation
$x(t) = \int_{-\infty}^t e^{-\beta(t - s)} \mathbf{H}(x)(s)\, ds$ satisfied by `limitSolution`. -/
theorem limitSolution_eq_integral {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ_sup : C(ℝ, ℝ)}
    (hsup_sol : IsUpperSolution τ f φ_sup) (hsup_mem : φ_sup ∈ profileSet K β) (t : ℝ) :
    limitSolution τ hτ f hf hH1 hH2 φ_sup hsup_mem t =
      ∫ s in Set.Iic t, Real.exp (-β * (t - s)) *
        monotoneOperator τ hτ f hf β
          (limitSolutionMap τ hτ f hf hH1 hH2 φ_sup hsup_sol hsup_mem) s := by
  have hβ : 0 < β := beta_pos_of_isExpQuasiMonotone hτ hH1 hH2
  let seq := iterateSeq τ hτ f hf hH1 hH2 φ_sup hsup_mem
  let x := limitSolutionMap τ hτ f hf hH1 hH2 φ_sup hsup_sol hsup_mem
  have hlhs : Tendsto (fun m : ℕ ↦ seq (m + 1) t) atTop
      (𝓝 (limitSolution τ hτ f hf hH1 hH2 φ_sup hsup_mem t)) :=
    (tendsto_add_atTop_iff_nat 1).2 (tendsto_iterateSeq hτ hf hH1 hH2 hsup_sol hsup_mem t)
  have hrhs : Tendsto
      (fun m : ℕ ↦ ∫ s in Set.Iic t, Real.exp (-β * (t - s)) *
        monotoneOperator τ hτ f hf β (seq m) s) atTop
      (𝓝 (∫ s in Set.Iic t, Real.exp (-β * (t - s)) * monotoneOperator τ hτ f hf β x s)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun s ↦ Real.exp (-β * (t - s)) * (β * K))
      (fun m ↦ ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).mul
          (monotoneOperator τ hτ f hf β (seq m)).continuous).aestronglyMeasurable)
      ((integrableOn_exp_sub_Iic hβ t).mul_const (β * K))
      (fun m ↦ ae_of_all _ fun s ↦ ?_)
      (ae_of_all _ fun s ↦
        (tendsto_monotoneOperator_iterateSeq hτ hf hH1 hH2 hsup_sol hsup_mem s).const_mul _)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left
      (norm_monotoneOperator_le hτ hf hH1 hH2
        (iterateSeq_mem_profileSet hτ hf hH1 hH2 hsup_mem m) s) (Real.exp_pos _).le
  exact tendsto_nhds_unique hlhs hrhs

private theorem norm_monotoneOperator_limitSolution_le {τ : ℝ} (hτ : 0 ≤ τ)
    {f : C(Set.Icc (-τ) 0, ℝ) → ℝ} (hf : Continuous f) {K β : ℝ}
    (hH1 : HasNoIntermediateEquilibrium τ f K) (hH2 : IsExpQuasiMonotone τ hτ f K β)
    {φ_sup : C(ℝ, ℝ)} (hsup_sol : IsUpperSolution τ f φ_sup)
    (hsup_mem : φ_sup ∈ profileSet K β) (s : ℝ) :
    ‖monotoneOperator τ hτ f hf β
      (limitSolutionMap τ hτ f hf hH1 hH2 φ_sup hsup_sol hsup_mem) s‖ ≤ β * K :=
  le_of_tendsto
    (continuous_norm.tendsto _ |>.comp
      (tendsto_monotoneOperator_iterateSeq hτ hf hH1 hH2 hsup_sol hsup_mem s))
    (Eventually.of_forall fun m ↦ norm_monotoneOperator_le hτ hf hH1 hH2
      (iterateSeq_mem_profileSet hτ hf hH1 hH2 hsup_mem m) s)

/-- Everywhere derivative of `limitSolution`: $x'(t) = f(x_t)$ for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_limitSolution {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ_sup : C(ℝ, ℝ)}
    (hsup_sol : IsUpperSolution τ f φ_sup) (hsup_mem : φ_sup ∈ profileSet K β) (t : ℝ) :
    HasDerivAt (limitSolution τ hτ f hf hH1 hH2 φ_sup hsup_mem)
      (f (historySegment τ
        (limitSolutionMap τ hτ f hf hH1 hH2 φ_sup hsup_sol hsup_mem) t)) t := by
  let x := limitSolutionMap τ hτ f hf hH1 hH2 φ_sup hsup_sol hsup_mem
  have hpt := limitSolution_eq_integral hτ hf hH1 hH2 hsup_sol hsup_mem t
  have hfun_eq := funext (limitSolution_eq_integral hτ hf hH1 hH2 hsup_sol hsup_mem)
  have hd := hasDerivAt_exp_sub_integral (beta_pos_of_isExpQuasiMonotone hτ hH1 hH2)
    (monotoneOperator τ hτ f hf β x).continuous
    (norm_monotoneOperator_limitSolution_le hτ hf hH1 hH2 hsup_sol hsup_mem) t
  rw [← hfun_eq, ← hpt] at hd
  convert hd using 1
  simp only [monotoneOperator_apply, x, limitSolutionMap_apply]; ring

/-- `ContDiff ℝ 1` smoothness of `limitSolution`. -/
theorem contDiff_limitSolution {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ_sup : C(ℝ, ℝ)}
    (hsup_sol : IsUpperSolution τ f φ_sup) (hsup_mem : φ_sup ∈ profileSet K β) :
    ContDiff ℝ 1 (limitSolution τ hτ f hf hH1 hH2 φ_sup hsup_mem) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_limitSolution hτ hf hH1 hH2 hsup_sol hsup_mem t).differentiableAt, ?_⟩
  rw [funext fun t ↦ (hasDerivAt_limitSolution hτ hf hH1 hH2 hsup_sol hsup_mem t).deriv]
  exact hf.comp (continuous_historySegment τ _)

/-- `limitSolution` solves $-x'(t) + f(x_t) = 0$ for all $t \in \mathbb{R}$. -/
theorem limitSolution_ode {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ_sup : C(ℝ, ℝ)}
    (hsup_sol : IsUpperSolution τ f φ_sup) (hsup_mem : φ_sup ∈ profileSet K β) (t : ℝ) :
    -deriv (limitSolution τ hτ f hf hH1 hH2 φ_sup hsup_mem) t +
      f (historySegment τ
        (limitSolutionMap τ hτ f hf hH1 hH2 φ_sup hsup_sol hsup_mem) t) = 0 := by
  rw [(hasDerivAt_limitSolution hτ hf hH1 hH2 hsup_sol hsup_mem t).deriv]; ring

/-- `limitSolution` is non-decreasing on $\mathbb{R}$. -/
theorem monotone_limitSolution {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ_sup : C(ℝ, ℝ)}
    (hsup_mem : φ_sup ∈ profileSet K β) :
    Monotone (limitSolution τ hτ f hf hH1 hH2 φ_sup hsup_mem) := fun t₁ _ ht ↦
  ciInf_mono (bddBelow_iterateSeq_range hτ hf hH1 hH2 hsup_mem t₁) fun m ↦
    (iterateSeq_mem_profileSet hτ hf hH1 hH2 hsup_mem m).2.2.1 ht

/-- Pointwise bounds $\underline{\varphi}(t) \le x(t) \le \bar{\varphi}(t)$ for `limitSolution`. -/
theorem limitSolution_bounds {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ_sup φ_sub : C(ℝ, ℝ)}
    (hsup_mem : φ_sup ∈ profileSet K β) (hsub_sol : IsLowerSolution τ f φ_sub)
    (hC1 : ∀ t : ℝ, 0 ≤ φ_sub t ∧ φ_sub t ≤ φ_sup t ∧ φ_sup t ≤ K)
    (hC3 : Monotone fun t : ℝ ↦ Real.exp (β * t) * (φ_sup t - φ_sub t)) (t : ℝ) :
    φ_sub t ≤ limitSolution τ hτ f hf hH1 hH2 φ_sup hsup_mem t ∧
      limitSolution τ hτ f hf hH1 hH2 φ_sup hsup_mem t ≤ φ_sup t :=
  ⟨le_ciInf fun m ↦ (iterateSeq_lower_induction hτ hf hH1 hH2 hsup_mem hsub_sol hC1 hC3 m).1 t,
    ciInf_le (bddBelow_iterateSeq_range hτ hf hH1 hH2 hsup_mem t) 0⟩

/-- Asymptotic limit $\lim_{t \to -\infty} x(t) = 0$ for `limitSolution`. -/
theorem tendsto_limitSolution_atBot {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ_sup : C(ℝ, ℝ)}
    (hsup_mem : φ_sup ∈ profileSet K β) :
    Tendsto (limitSolution τ hτ f hf hH1 hH2 φ_sup hsup_mem) atBot (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsup_mem.1
    (fun t ↦ le_ciInf fun m ↦
      nonneg_of_mem_profileSet (iterateSeq_mem_profileSet hτ hf hH1 hH2 hsup_mem m) t)
    (fun t ↦ ciInf_le (bddBelow_iterateSeq_range hτ hf hH1 hH2 hsup_mem t) 0)

/-- Asymptotic limit $\lim_{t \to +\infty} x(t) = K$ for `limitSolution` for a non-zero lower
solution quasi-monotonically ordered below an upper solution in $\Gamma$. -/
theorem tendsto_limitSolution_atTop {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ_sup φ_sub : C(ℝ, ℝ)}
    (hsup_sol : IsUpperSolution τ f φ_sup) (hsup_mem : φ_sup ∈ profileSet K β)
    (hsub_sol : IsLowerSolution τ f φ_sub)
    (hC1 : ∀ t : ℝ, 0 ≤ φ_sub t ∧ φ_sub t ≤ φ_sup t ∧ φ_sup t ≤ K)
    (hC2 : ∃ t : ℝ, φ_sub t ≠ 0)
    (hC3 : Monotone fun t : ℝ ↦ Real.exp (β * t) * (φ_sup t - φ_sub t)) :
    Tendsto (limitSolution τ hτ f hf hH1 hH2 φ_sup hsup_mem) atTop (𝓝 K) := by
  have hβ : 0 < β := beta_pos_of_isExpQuasiMonotone hτ hH1 hH2
  let x := limitSolutionMap τ hτ f hf hH1 hH2 φ_sup hsup_sol hsup_mem
  have hx_le_K : ∀ t : ℝ, x t ≤ K := fun t ↦
    (limitSolution_bounds hτ hf hH1 hH2 hsup_mem hsub_sol hC1 hC3 t).2.trans (hC1 t).2.2
  have hbdd : BddAbove (Set.range x) := ⟨K, by rintro _ ⟨t, rfl⟩; exact hx_le_K t⟩
  set K₀ : ℝ := ⨆ t : ℝ, x t
  have hx_top : Tendsto x atTop (𝓝 K₀) :=
    tendsto_atTop_ciSup (monotone_limitSolution hτ hf hH1 hH2 hsup_mem) hbdd
  obtain ⟨t₀, ht₀⟩ := hC2
  have hK₀_pos : 0 < K₀ :=
    (lt_of_le_of_ne (hC1 t₀).1 (Ne.symm ht₀)).trans_le <|
      (limitSolution_bounds hτ hf hH1 hH2 hsup_mem hsub_sol hC1 hC3 t₀).1.trans (le_ciSup hbdd t₀)
  have hH_top : Tendsto (monotoneOperator τ hτ f hf β x) atTop
      (𝓝 (f (constSegment τ K₀) + β * K₀)) := by
    rw [funext (monotoneOperator_apply τ hτ f hf β x)]
    exact ((hf.tendsto _).comp (tendsto_historySegment_atTop hx_top)).add (hx_top.const_mul β)
  have hint_top : Tendsto x atTop (𝓝 ((f (constSegment τ K₀) + β * K₀) / β)) := by
    have hconv := tendsto_exp_sub_integral_atTop hβ (monotoneOperator τ hτ f hf β x).continuous
      (norm_monotoneOperator_limitSolution_le hτ hf hH1 hH2 hsup_sol hsup_mem) hH_top
    rwa [← funext (limitSolution_eq_integral hτ hf hH1 hH2 hsup_sol hsup_mem)] at hconv
  have hfK₀ : f (constSegment τ K₀) = 0 := by
    have hmul := (eq_div_iff hβ.ne').1 (tendsto_nhds_unique hx_top hint_top); linarith
  have hK₀_K : K₀ = K :=
    (ciSup_le hx_le_K).eq_or_lt.resolve_right fun hLt ↦ hH1.2.2.2 K₀ ⟨hK₀_pos, hLt⟩ hfK₀
  rwa [hK₀_K] at hx_top

/-- Bundled convergence and heteroclinic solution properties of `limitSolution`:
it is $C^1$, non-decreasing, trapped between $\underline{\varphi}$ and $\bar{\varphi}$,
solves $-x'(t) + f(x_t) = 0$ on $\mathbb{R}$, and satisfies
$\lim_{t \to -\infty} x(t) = 0$ and $\lim_{t \to +\infty} x(t) = K$. -/
theorem limitSolution_lemalim {τ : ℝ} (hτ : 0 ≤ τ) {f : C(Set.Icc (-τ) 0, ℝ) → ℝ}
    (hf : Continuous f) {K β : ℝ} (hH1 : HasNoIntermediateEquilibrium τ f K)
    (hH2 : IsExpQuasiMonotone τ hτ f K β) {φ_sup φ_sub : C(ℝ, ℝ)}
    (hsup_sol : IsUpperSolution τ f φ_sup) (hsup_mem : φ_sup ∈ profileSet K β)
    (hsub_sol : IsLowerSolution τ f φ_sub)
    (hC1 : ∀ t : ℝ, 0 ≤ φ_sub t ∧ φ_sub t ≤ φ_sup t ∧ φ_sup t ≤ K)
    (hC2 : ∃ t : ℝ, φ_sub t ≠ 0)
    (hC3 : Monotone fun t : ℝ ↦ Real.exp (β * t) * (φ_sup t - φ_sub t)) :
    IsMonotoneHeteroclinicSolution τ f K (limitSolution τ hτ f hf hH1 hH2 φ_sup hsup_mem) ∧
    ∀ t : ℝ, φ_sub t ≤ limitSolution τ hτ f hf hH1 hH2 φ_sup hsup_mem t ∧
      limitSolution τ hτ f hf hH1 hH2 φ_sup hsup_mem t ≤ φ_sup t := by
  refine ⟨⟨hH1.2.1, hH1.2.2.1, contDiff_limitSolution hτ hf hH1 hH2 hsup_sol hsup_mem,
    monotone_limitSolution hτ hf hH1 hH2 hsup_mem, ?_,
    tendsto_limitSolution_atBot hτ hf hH1 hH2 hsup_mem,
    tendsto_limitSolution_atTop hτ hf hH1 hH2 hsup_sol hsup_mem hsub_sol hC1 hC2 hC3⟩,
    limitSolution_bounds hτ hf hH1 hH2 hsup_mem hsub_sol hC1 hC3⟩
  intro t
  rw [show (⟨limitSolution τ hτ f hf hH1 hH2 φ_sup hsup_mem,
      (contDiff_limitSolution hτ hf hH1 hH2 hsup_sol hsup_mem).continuous⟩ : C(ℝ, ℝ)) =
      limitSolutionMap τ hτ f hf hH1 hH2 φ_sup hsup_sol hsup_mem by ext s; rfl]
  exact limitSolution_ode hτ hf hH1 hH2 hsup_sol hsup_mem t

/-- Existence of a monotone heteroclinic solution connecting $0$ and $K$ for the delayed
first-order functional differential equation $-u'(t) + f(u_t) = 0$ in the presence of
quasi-monotonically ordered upper and lower solutions. -/
theorem exists_monotone_heteroclinic_solution {τ : ℝ} (hτ : 0 ≤ τ)
    {f : C(Set.Icc (-τ) 0, ℝ) → ℝ} (hf : Continuous f) {K β : ℝ}
    (hH1 : HasNoIntermediateEquilibrium τ f K) (hH2 : IsExpQuasiMonotone τ hτ f K β)
    {φ_sup φ_sub : C(ℝ, ℝ)} (hsup_sol : IsUpperSolution τ f φ_sup)
    (hsup_mem : φ_sup ∈ profileSet K β) (hsub_sol : IsLowerSolution τ f φ_sub)
    (hC1 : ∀ t : ℝ, 0 ≤ φ_sub t ∧ φ_sub t ≤ φ_sup t ∧ φ_sup t ≤ K)
    (hC2 : ∃ t : ℝ, φ_sub t ≠ 0)
    (hC3 : Monotone fun t : ℝ ↦ Real.exp (β * t) * (φ_sup t - φ_sub t)) :
    ∃ u : ℝ → ℝ, IsMonotoneHeteroclinicSolution τ f K u :=
  ⟨limitSolution τ hτ f hf hH1 hH2 φ_sup hsup_mem,
    (limitSolution_lemalim hτ hf hH1 hH2 hsup_sol hsup_mem hsub_sol hC1 hC2 hC3).1⟩

end Papers.arxiv_2505_11657
