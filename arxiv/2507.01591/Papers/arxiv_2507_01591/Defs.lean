module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhentao He, Chao Ji, Yifan Tao,
"Existence of normalized solutions to nonlinear Schrödinger equations on lattice graphs",
arXiv:2507.01591 (v1), https://arxiv.org/abs/2507.01591v1. Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2507_01591/README.md. -/

public import PaperLib.Analysis.LatticeSobolev.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Variational Framework and Nonlinearity Hypotheses for Lattice Normalized NLS

This module formalizes the variational framework, Euler–Lagrange equation, nonlinearity
assumptions, $L^2$-criticality classification, and Weinstein quotient from Section 1 of Zhentao
He, Chao Ji, and Yifan Tao, *Existence of normalized solutions to nonlinear Schrödinger equations
on lattice graphs* (`arXiv:2507.01591v1`).

The $C^1$ Fréchet calculus, Lagrange multiplier rule, and positivity of nonnegative minimizers
are formalized in `Papers.arxiv-2507.01591.EulerLagrange`, and the benchmark nonlinearity
families and monotonicity counterexamples are in `Papers.arxiv-2507.01591.Examples`.

## Main declarations

* `Papers.arxiv_2507_01591.potential`, `Papers.arxiv_2507_01591.energyFunctional`,
  `Papers.arxiv_2507_01591.massSphere`, `Papers.arxiv_2507_01591.minEnergy`,
  `Papers.arxiv_2507_01591.IsNormalizedSolution`: primitive $F(t) = \int_0^t f(\tau)\,d\tau$,
  energy functional
  $I \colon H^1(\mathbb{Z}^N) \to \mathbb{R}$, $\ell^2$ mass constraint sphere $S_m$,
  minimization level $E_m = \inf_{u \in S_m} I(u)$, and normalized stationary equation $(P_m)$.
* `Papers.arxiv_2507_01591.IsZeroTangent`, `Papers.arxiv_2507_01591.IsRayNonDecreasing`,
  `Papers.arxiv_2507_01591.IsRayStrictlyIncreasing`,
  `Papers.arxiv_2507_01591.IsUnionNonDecreasing`,
  `Papers.arxiv_2507_01591.IsUnionStrictlyIncreasing`,
  `Papers.arxiv_2507_01591.IsPotentialAbsMajorized`,
  `Papers.arxiv_2507_01591.HasSupercriticalPoint`,
  `Papers.arxiv_2507_01591.ExistsSupercriticalPoint`,
  `Papers.arxiv_2507_01591.HasBoundedCriticalRatioAtZero`,
  `Papers.arxiv_2507_01591.HasInfiniteCriticalRatioAtZero`: nonlinearity hypotheses `(f₁)`–`(f₇)`.
* `Papers.arxiv_2507_01591.IsL2SubcriticalNonlinearity`,
  `Papers.arxiv_2507_01591.IsL2CriticalNonlinearity`,
  `Papers.arxiv_2507_01591.IsL2SupercriticalNonlinearity`,
  `Papers.arxiv_2507_01591.weinsteinQuotient`: $L^2$-criticality
  regimes at the origin and Weinstein's quotient $J^{p, N}$.

## Source correspondence

Corresponds to Section 1 of `arXiv:2507.01591v1`:
* `\label{eqpm}` (`IsNormalizedSolution`), variational functional $I$ (`energyFunctional`),
  constraint sphere $S_m$ (`massSphere`), and level $E_m$ (`minEnergy`).
* `\label{f1}`–`\label{f7}` (`IsZeroTangent`, `IsRayNonDecreasing` / `IsUnionNonDecreasing`,
  `IsPotentialAbsMajorized`, `HasSupercriticalPoint` / `ExistsSupercriticalPoint`,
  `HasBoundedCriticalRatioAtZero`, `IsRayStrictlyIncreasing` / `IsUnionStrictlyIncreasing`,
  `HasInfiniteCriticalRatioAtZero`).
* $L^2$-criticality classification (`IsL2SubcriticalNonlinearity`, `IsL2CriticalNonlinearity`,
  `IsL2SupercriticalNonlinearity`) and Weinstein quotient $J^{p,N}$ (`weinsteinQuotient`).

## Formalization Notes

* **Statement discrepancy in `(f₂)` and `(f₆)` (`arXiv:2507.01591v1`,
  Section 1, lines 301 & 305; Lemma 3.5(iii), line 719)**: The text states that $F(t)/t^2$ is
  non-decreasing (respectively strictly increasing) on $(-\infty, 0) \cup (0, +\infty)$, which
  fails on $(-\infty, 0)$ for the odd power nonlinearities on lines 312–317. Both the radial
  ray-monotonicity conditions (`Papers.arxiv_2507_01591.IsRayNonDecreasing`,
  `Papers.arxiv_2507_01591.IsRayStrictlyIncreasing`)
  and the literal union conditions (`Papers.arxiv_2507_01591.IsUnionNonDecreasing`,
  `Papers.arxiv_2507_01591.IsUnionStrictlyIncreasing`) are formalized here; explicit
  counterexamples and joint
  witnesses appear in `Papers.arxiv-2507.01591.Examples`.-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace lp

namespace Papers.arxiv_2507_01591

open LatticeSobolev

/-! ### 1. Primitive Potential, Energy Functional, Mass Sphere, and Equation $(P_m)$ -/

section VariationalSetup

/-- Primitive potential $F(t) = \int_0^t f(\tau)\,d\tau$ of a scalar nonlinearity
$f \colon \mathbb{R} \to \mathbb{R}$. -/
def potential (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, f τ

theorem potential_def (f : ℝ → ℝ) (t : ℝ) :
    potential f t = ∫ τ in (0 : ℝ)..t, f τ :=
  rfl

@[simp, grind =]
theorem potential_zero (f : ℝ → ℝ) : potential f 0 = 0 := by
  simp [potential_def]

@[simp, grind =]
theorem potential_zero_fun (t : ℝ) : potential 0 t = 0 := by
  simp [potential_def]

/-- Scalar multiplication commutes with `potential`. -/
theorem potential_smul (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    potential (c • f) t = c * potential f t := by
  simp [potential_def]

/-- Negation commutes with `potential`. -/
@[simp, grind =]
theorem potential_neg (f : ℝ → ℝ) (t : ℝ) :
    potential (-f) t = -potential f t := by
  simpa using potential_smul (-1 : ℝ) f t

/-- Additivity of `potential` for continuous nonlinearities. -/
theorem potential_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    potential (f + g) t = potential f t + potential g t :=
  intervalIntegral.integral_add (hf.intervalIntegrable 0 t) (hg.intervalIntegrable 0 t)

/-- Subtraction of `potential` for continuous nonlinearities. -/
theorem potential_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    potential (f - g) t = potential f t - potential g t :=
  intervalIntegral.integral_sub (hf.intervalIntegrable 0 t) (hg.intervalIntegrable 0 t)

/-- Fundamental theorem of calculus for `potential`: if $f$ is continuous, then $F' = f$
everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_potential {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (potential f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-- If $f$ is continuous, then `potential f` is differentiable on $\mathbb{R}$. -/
theorem differentiable_potential {f : ℝ → ℝ} (hf : Continuous f) :
    Differentiable ℝ (potential f) :=
  fun t ↦ (hasDerivAt_potential hf t).differentiableAt

/-- If $f$ is continuous, then `potential f` is continuous on $\mathbb{R}$. -/
theorem continuous_potential {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (potential f) :=
  (differentiable_potential hf).continuous

/-- Interval-difference identity $F(b) - F(a) = \int_a^b f(\tau)\,d\tau$ for continuous $f$. -/
theorem potential_sub_potential_eq_integral {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    potential f b - potential f a = ∫ τ in a..b, f τ := by
  rw [potential_def, potential_def, sub_eq_iff_eq_add',
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 a)
      (hf.intervalIntegrable a b)]

/-- If $f \colon \mathbb{R} \to \mathbb{R}$ is odd, then its primitive `potential f` is even. -/
theorem potential_neg_arg_of_odd {f : ℝ → ℝ} (hf : Function.Odd f) (t : ℝ) :
    potential f (-t) = potential f t := by
  rw [potential_def, potential_def]
  have hcomp : (∫ τ in (0 : ℝ)..(-t), f (-τ)) = ∫ τ in t..(0 : ℝ), f τ := by
    rw [intervalIntegral.integral_comp_neg, neg_neg, neg_zero]
  have hodd_eq : (fun x ↦ f (-x)) = fun x ↦ -f x := funext fun x ↦ hf x
  have hsym : (∫ τ in t..(0 : ℝ), f τ) = -∫ τ in (0 : ℝ)..t, f τ :=
    intervalIntegral.integral_symm 0 t
  have hleft : (∫ τ in (0 : ℝ)..(-t), -f τ) = -∫ τ in (0 : ℝ)..(-t), f τ :=
    intervalIntegral.integral_neg
  have heq : (∫ τ in (0 : ℝ)..(-t), f (-τ)) = -∫ τ in (0 : ℝ)..(-t), f τ := by
    rw [hodd_eq, hleft]
  linarith

/-- If $f \colon \mathbb{R} \to \mathbb{R}$ is odd, then $F(|t|) = F(t)$ for all
$t \in \mathbb{R}$. -/
theorem potential_abs_eq_of_odd {f : ℝ → ℝ} (hf : Function.Odd f) (t : ℝ) :
    potential f |t| = potential f t := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg ht, potential_neg_arg_of_odd hf]

/-- Nonlinear Schrödinger energy functional
$I(u) = \frac{1}{2}\mathcal{E}(u) - \sum_{x \in \mathbb{Z}^N} F(u(x))$ on $H^1(\mathbb{Z}^N)$. -/
def energyFunctional (N : ℕ) (f : ℝ → ℝ) (u : LatticeH1 N) : ℝ :=
  (1 / 2 : ℝ) * dirichletEnergy u - ∑' x : Fin N → ℤ, potential f (u x)

theorem energyFunctional_def (N : ℕ) (f : ℝ → ℝ) (u : LatticeH1 N) :
    energyFunctional N f u =
      (1 / 2 : ℝ) * dirichletEnergy u - ∑' x : Fin N → ℤ, potential f (u x) :=
  rfl

@[simp, grind =]
theorem energyFunctional_zero (N : ℕ) (f : ℝ → ℝ) :
    energyFunctional N f 0 = 0 := by
  simp [energyFunctional_def]

/-- Exact energy $I(c\,\delta_{x_0}) = N c^2 - F(c)$ of a single-site spike in
$H^1(\mathbb{Z}^N)$. -/
@[simp, grind =]
theorem energyFunctional_single (N : ℕ) (f : ℝ → ℝ) (x₀ : Fin N → ℤ) (c : ℝ) :
    energyFunctional N f (LatticeH1.single N x₀ c) = (N : ℝ) * c ^ 2 - potential f c := by
  rw [energyFunctional_def, LatticeH1.coe_single, dirichletEnergy_single]
  have htsum : (∑' x : Fin N → ℤ, potential f ((Pi.single x₀ c : (Fin N → ℤ) → ℝ) x)) =
      potential f c := by
    rw [tsum_eq_single x₀]
    · simp
    · intro x hx
      simp [Pi.single_eq_of_ne hx]
  rw [htsum]
  ring

/-- Prescribed-mass $\ell^2$ sphere
$S_m = \{u \in H^1(\mathbb{Z}^N) \mid \|u\|_{\ell^2(\mathbb{Z}^N)}^2 = m\}$. -/
def massSphere (N : ℕ) (m : ℝ) : Set (LatticeH1 N) :=
  {u : LatticeH1 N | ‖latticeH1EquivLp2 N u‖ ^ 2 = m}

theorem massSphere_def (N : ℕ) (m : ℝ) :
    massSphere N m = {u : LatticeH1 N | ‖latticeH1EquivLp2 N u‖ ^ 2 = m} :=
  rfl

@[simp, grind =]
theorem mem_massSphere_iff {N : ℕ} {m : ℝ} {u : LatticeH1 N} :
    u ∈ massSphere N m ↔ ‖latticeH1EquivLp2 N u‖ ^ 2 = m :=
  Iff.rfl

/-- Characterization of $u \in S_m$ via the series $\sum_{x \in \mathbb{Z}^N} u(x)^2 = m$. -/
theorem mem_massSphere_iff_tsum_sq {N : ℕ} {m : ℝ} {u : LatticeH1 N} :
    u ∈ massSphere N m ↔ (∑' x : Fin N → ℤ, (u x) ^ 2) = m := by
  rw [mem_massSphere_iff, latticeH1EquivLp2_apply, LatticeH1.tsum_sq_eq_norm_toLp_sq]

/-- Any $m$ for which $S_m$ is inhabited satisfies $0 \le m$. -/
theorem nonneg_of_mem_massSphere {N : ℕ} {m : ℝ} {u : LatticeH1 N} (hu : u ∈ massSphere N m) :
    0 ≤ m := by
  rw [← mem_massSphere_iff.mp hu]
  exact sq_nonneg _

/-- If $u \in S_m$, then $\|u\|_{\ell^2(\mathbb{Z}^N)} = \sqrt{m}$. -/
theorem norm_lp2_eq_sqrt_of_mem_massSphere {N : ℕ} {m : ℝ} {u : LatticeH1 N}
    (hu : u ∈ massSphere N m) :
    ‖latticeH1EquivLp2 N u‖ = Real.sqrt m := by
  rw [← mem_massSphere_iff.mp hu, Real.sqrt_sq (norm_nonneg _)]

/-- Every element of $S_m$ with $m > 0$ is nonzero. -/
theorem ne_zero_of_mem_massSphere {N : ℕ} {m : ℝ} {u : LatticeH1 N}
    (hm : 0 < m) (hu : u ∈ massSphere N m) : u ≠ 0 := by
  intro h0
  subst h0
  simp only [mem_massSphere_iff, map_zero, norm_zero] at hu
  linarith

/-- Every element of $S_m$ with $m > 0$ is nonzero at some lattice site. -/
theorem exists_ne_zero_of_mem_massSphere {N : ℕ} {m : ℝ} {u : LatticeH1 N}
    (hm : 0 < m) (hu : u ∈ massSphere N m) : ∃ x : Fin N → ℤ, u x ≠ 0 := by
  by_contra! h
  exact ne_zero_of_mem_massSphere hm hu (LatticeH1.ext h)

/-- A single-site spike $c\,\delta_{x_0}$ belongs to the mass sphere $S_{c^2}$. -/
theorem single_mem_massSphere {N : ℕ} (x₀ : Fin N → ℤ) (c : ℝ) :
    LatticeH1.single N x₀ c ∈ massSphere N (c ^ 2) := by
  rw [mem_massSphere_iff]
  have heq : latticeH1EquivLp2 N (LatticeH1.single N x₀ c) = lp.single 2 x₀ c := by
    ext x
    simp
  rw [heq, lp.norm_single (by simp : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs, sq_abs]

/-- For $0 \le m$, $\sqrt{m}\,\delta_{x_0}$ belongs to $S_m$. -/
theorem single_sqrt_mem_massSphere {N : ℕ} (x₀ : Fin N → ℤ) {m : ℝ} (hm : 0 ≤ m) :
    LatticeH1.single N x₀ (Real.sqrt m) ∈ massSphere N m := by
  simpa [Real.sq_sqrt hm] using single_mem_massSphere (N := N) x₀ (Real.sqrt m)

/-- For every dimension $N \in \mathbb{N}$ and mass $m \ge 0$, the sphere $S_m$ is nonempty. -/
theorem nonempty_massSphere {N : ℕ} {m : ℝ} (hm : 0 ≤ m) :
    (massSphere N m).Nonempty :=
  ⟨LatticeH1.single N 0 (Real.sqrt m), single_sqrt_mem_massSphere 0 hm⟩

/-- Pointwise $\ell^\infty \hookrightarrow \ell^2$ bound $|u(x)| \le \sqrt{m}$ for every
$u \in S_m$ and $x \in \mathbb{Z}^N$. -/
theorem norm_apply_le_sqrt_of_mem_massSphere {N : ℕ} {u : LatticeH1 N} {m : ℝ}
    (hu : u ∈ massSphere N m) (x : Fin N → ℤ) :
    |u x| ≤ Real.sqrt m := by
  rw [← norm_lp2_eq_sqrt_of_mem_massSphere hu, ← Real.norm_eq_abs]
  exact lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0) (latticeH1EquivLp2 N u) x

/-- Rescaling an element $u \in S_{m_1}$ ($m_1 > 0$) by $\sqrt{m_2 / m_1}$ lands in $S_{m_2}$ for
any $m_2 \ge 0$. -/
theorem smul_mem_massSphere {N : ℕ} {m₁ m₂ : ℝ} {u : LatticeH1 N}
    (hm₁ : 0 < m₁) (hm₂ : 0 ≤ m₂) (hu : u ∈ massSphere N m₁) :
    Real.sqrt (m₂ / m₁) • u ∈ massSphere N m₂ := by
  rw [mem_massSphere_iff, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt (div_nonneg hm₂ hm₁.le), mem_massSphere_iff.mp hu, div_mul_cancel₀ _ hm₁.ne']

/-- Constrained ground-state energy level $E_m = \inf_{u \in S_m} I(u)$. -/
def minEnergy (N : ℕ) (f : ℝ → ℝ) (m : ℝ) : ℝ :=
  sInf (energyFunctional N f '' massSphere N m)

theorem minEnergy_def (N : ℕ) (f : ℝ → ℝ) (m : ℝ) :
    minEnergy N f m = sInf (energyFunctional N f '' massSphere N m) :=
  rfl

/-- Normalized solution predicate for the stationary nonlinear Schrödinger equation on $S_m$:
$u \in S_m$ and $-\Delta u(x) = f(u(x)) + \lambda u(x)$ for every $x \in \mathbb{Z}^N$. -/
def IsNormalizedSolution (N : ℕ) (f : ℝ → ℝ) (m : ℝ) (u : LatticeH1 N) (lam : ℝ) : Prop :=
  u ∈ massSphere N m ∧ ∀ x : Fin N → ℤ, negGridLaplacian u x = f (u x) + lam * u x

theorem isNormalizedSolution_def (N : ℕ) (f : ℝ → ℝ) (m : ℝ) (u : LatticeH1 N) (lam : ℝ) :
    IsNormalizedSolution N f m u lam =
      (u ∈ massSphere N m ∧
        ∀ x : Fin N → ℤ, negGridLaplacian u x = f (u x) + lam * u x) :=
  rfl

@[simp, grind =]
theorem isNormalizedSolution_iff {N : ℕ} {f : ℝ → ℝ} {m : ℝ} {u : LatticeH1 N} {lam : ℝ} :
    IsNormalizedSolution N f m u lam ↔
      u ∈ massSphere N m ∧ ∀ x : Fin N → ℤ, negGridLaplacian u x = f (u x) + lam * u x :=
  Iff.rfl

end VariationalSetup

/-! ### 2. Nonlinearity Hypotheses `(f₁)`–`(f₇)` and Weinstein Quotient -/

section NonlinearityHypotheses

/-- Superlinear vanishing at the origin: $\lim_{t \to 0} f(t)/t = 0$ along punctured
neighborhoods of $0$. -/
def IsZeroTangent (f : ℝ → ℝ) : Prop :=
  Tendsto (fun t : ℝ ↦ f t / t) (𝓝[≠] 0) (𝓝 0)

theorem isZeroTangent_def (f : ℝ → ℝ) :
    IsZeroTangent f = Tendsto (fun t : ℝ ↦ f t / t) (𝓝[≠] 0) (𝓝 0) :=
  rfl

@[simp, grind =]
theorem isZeroTangent_iff {f : ℝ → ℝ} :
    IsZeroTangent f ↔ Tendsto (fun t : ℝ ↦ f t / t) (𝓝[≠] 0) (𝓝 0) :=
  Iff.rfl

/-- `IsZeroTangent` is closed under addition. -/
theorem IsZeroTangent.add {f g : ℝ → ℝ} (hf : IsZeroTangent f) (hg : IsZeroTangent g) :
    IsZeroTangent (f + g) := by
  rw [isZeroTangent_iff] at hf hg ⊢
  simpa [add_div] using hf.add hg

/-- `IsZeroTangent` is closed under subtraction. -/
theorem IsZeroTangent.sub {f g : ℝ → ℝ} (hf : IsZeroTangent f) (hg : IsZeroTangent g) :
    IsZeroTangent (f - g) := by
  rw [isZeroTangent_iff] at hf hg ⊢
  simpa [sub_div] using hf.sub hg

/-- Every continuous nonlinearity satisfying `IsZeroTangent` vanishes at $0$. -/
theorem IsZeroTangent.apply_zero {f : ℝ → ℝ} (hf_cont : Continuous f) (hf1 : IsZeroTangent f) :
    f 0 = 0 := by
  rw [isZeroTangent_iff] at hf1
  have hmul : Tendsto (fun t : ℝ ↦ (f t / t) * t) (𝓝[≠] 0) (𝓝 (0 * 0)) :=
    hf1.mul (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)
  rw [zero_mul] at hmul
  have hf_zero : Tendsto f (𝓝[≠] 0) (𝓝 0) :=
    hmul.congr' (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦ div_mul_cancel₀ (f t) ht)
  exact tendsto_nhds_unique (hf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hf_zero

/-- Under `IsZeroTangent f`, the primitive satisfies $\lim_{t \to 0} F(t)/t^2 = 0$. -/
theorem IsZeroTangent.tendsto_potential_div_sq {f : ℝ → ℝ} (hf1 : IsZeroTangent f) :
    Tendsto (fun t : ℝ ↦ potential f t / t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  rw [isZeroTangent_iff, Metric.tendsto_nhdsWithin_nhds] at hf1
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hf1 (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  have ht_ne : t ≠ 0 := ht
  have ht_abs : |t| < δ := by simpa [Real.dist_eq] using hdist
  let g : ℝ → ℝ := Function.update f 0 0
  have hae : f =ᵐ[volume] g := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {τ : ℝ | ¬ f τ = g τ} ⊆ {0} := fun τ hτ ↦ by
      by_contra hne
      exact hτ (Function.update_of_ne hne 0 f).symm
    exact measure_mono_null hsub (by simp)
  have hae_uIoc : ∀ᵐ τ ∂volume, τ ∈ Set.uIoc 0 t → f τ = g τ :=
    hae.mono fun _ h _ ↦ h
  have hpot_eq : potential f t = ∫ τ in (0 : ℝ)..t, g τ :=
    intervalIntegral.integral_congr_ae hae_uIoc
  have hg_le : ∀ τ ∈ Set.uIoc 0 t, ‖g τ‖ ≤ (ε / 2) * |t| := by
    intro τ hτ
    have hτ_abs : |τ| ≤ |t| := by
      rcases Set.mem_uIoc.mp hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_pos h1, abs_of_pos (h1.trans_le h2)]
        exact h2
      · rw [abs_of_nonpos h2, abs_of_neg (h1.trans_le h2)]
        linarith
    rcases eq_or_ne τ 0 with rfl | hτ0
    · simp only [g, Function.update_self, norm_zero]
      positivity
    · have hτ_lt : dist τ 0 < δ := by
        rw [Real.dist_eq, sub_zero]
        exact hτ_abs.trans_lt ht_abs
      have hq := hbound hτ0 hτ_lt
      rw [Real.dist_eq, sub_zero, abs_div] at hq
      have hfτ : |f τ| ≤ (ε / 2) * |τ| :=
        (div_le_iff₀ (abs_pos.mpr hτ0)).mp hq.le
      rw [Real.norm_eq_abs]
      simpa [g, Function.update_of_ne hτ0] using
        hfτ.trans (mul_le_mul_of_nonneg_left hτ_abs (half_pos hε).le)
  have hint_le : ‖potential f t‖ ≤ (ε / 2) * |t| * |t - 0| := by
    rw [hpot_eq]
    exact intervalIntegral.norm_integral_le_of_norm_le_const hg_le
  rw [Real.dist_eq, sub_zero, abs_div, abs_sq]
  rw [Real.norm_eq_abs, sub_zero, mul_assoc, ← sq, sq_abs] at hint_le
  have hdiv : |potential f t| / t ^ 2 ≤ ε / 2 :=
    (div_le_iff₀ (sq_pos_of_ne_zero ht_ne)).mpr hint_le
  linarith

private lemma integral_mul_id_eq (C r : ℝ) :
    (∫ τ in (0 : ℝ)..r, C * τ) = C / 2 * r ^ 2 := by
  have hderiv : ∀ τ ∈ Set.uIcc 0 r, HasDerivAt (fun x : ℝ ↦ C / 2 * x ^ 2) (C * τ) τ := by
    intro τ _
    convert ((hasDerivAt_pow 2 τ).const_mul (C / 2)) using 1
    ring
  have hint : IntervalIntegrable (fun τ : ℝ ↦ C * τ) volume 0 r :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma abs_potential_le_of_abs_le_mul {f : ℝ → ℝ} (hf_cont : Continuous f)
    {C R : ℝ} (hbound : ∀ t : ℝ, |t| ≤ R → |f t| ≤ C * |t|)
    {t : ℝ} (ht : |t| ≤ R) :
    |potential f t| ≤ C / 2 * t ^ 2 := by
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [potential_def, ← Real.norm_eq_abs]
    calc
      ‖∫ τ in (0 : ℝ)..t, f τ‖ ≤ ∫ τ in (0 : ℝ)..t, ‖f τ‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht0
      _ ≤ ∫ τ in (0 : ℝ)..t, C * τ := by
        refine intervalIntegral.integral_mono_on ht0 (hf_cont.norm.intervalIntegrable 0 t)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 t) fun τ hτ ↦ ?_
        rw [Real.norm_eq_abs]
        have hτ_le : |τ| ≤ R := by
          rw [abs_of_nonneg hτ.1]
          rw [abs_of_nonneg ht0] at ht
          exact hτ.2.trans ht
        simpa [abs_of_nonneg hτ.1] using hbound τ hτ_le
      _ = C / 2 * t ^ 2 := integral_mul_id_eq C t
  · have hneg : 0 ≤ -t := by linarith
    have hcomp : potential f t = -∫ τ in (0 : ℝ)..(-t), f (-τ) := by
      have hc : (∫ τ in (0 : ℝ)..(-t), f (-τ)) = ∫ τ in t..(0 : ℝ), f τ := by
        rw [intervalIntegral.integral_comp_neg, neg_neg, neg_zero]
      rw [potential_def, hc, intervalIntegral.integral_symm]
    rw [hcomp, abs_neg, ← Real.norm_eq_abs]
    calc
      ‖∫ τ in (0 : ℝ)..(-t), f (-τ)‖ ≤ ∫ τ in (0 : ℝ)..(-t), ‖f (-τ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hneg
      _ ≤ ∫ τ in (0 : ℝ)..(-t), C * τ := by
        refine intervalIntegral.integral_mono_on hneg
          ((hf_cont.comp continuous_neg).norm.intervalIntegrable 0 (-t))
          ((continuous_const.mul continuous_id).intervalIntegrable 0 (-t)) fun τ hτ ↦ ?_
        rw [Real.norm_eq_abs]
        have hτ_le : |-τ| ≤ R := by
          rw [abs_neg, abs_of_nonneg hτ.1]
          rw [abs_of_neg ht0] at ht
          exact hτ.2.trans ht
        simpa [abs_neg, abs_of_nonneg hτ.1] using hbound (-τ) hτ_le
      _ = C / 2 * t ^ 2 := by simpa using integral_mul_id_eq C (-t)

/-- On any compact interval $[-R, R]$, a continuous nonlinearity satisfying `IsZeroTangent`
admits a linear bound $|f(t)| \le C|t|$ and quadratic potential bound
$|F(t)| \le (C/2)t^2$. -/
theorem IsZeroTangent.exists_abs_le_mul {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf1 : IsZeroTangent f) (R : ℝ) :
    ∃ C > 0, ∀ t : ℝ, |t| ≤ R → |f t| ≤ C * |t| ∧ |potential f t| ≤ C / 2 * t ^ 2 := by
  rcases lt_or_ge R 0 with hR | hR
  · exact ⟨1, zero_lt_one, fun t ht ↦ absurd ((abs_nonneg t).trans ht) hR.not_ge⟩
  · obtain ⟨δ, hδ, hnear⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (isZeroTangent_iff.mp hf1) 1 zero_lt_one
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := f) (s := Set.Icc (-R) R) hf_cont.continuousOn
    let C : ℝ := max 1 (|M| / δ + 1)
    have hC_pos : 0 < C := lt_max_of_lt_left zero_lt_one
    have hlin : ∀ t : ℝ, |t| ≤ R → |f t| ≤ C * |t| := by
      intro t ht
      rcases eq_or_ne t 0 with rfl | ht0
      · simp [hf1.apply_zero hf_cont]
      · rcases lt_or_ge |t| δ with hlt | hge
        · have hq := hnear ht0 (by simpa [Real.dist_eq] using hlt)
          rw [Real.dist_eq, sub_zero, abs_div] at hq
          have hft : |f t| ≤ 1 * |t| := (div_le_iff₀ (abs_pos.mpr ht0)).mp hq.le
          exact hft.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg t))
        · have ht_mem : t ∈ Set.Icc (-R) R := abs_le.mp ht
          have hft_M : |f t| ≤ |M| := by
            simpa [Real.norm_eq_abs] using (hM t ht_mem).trans (le_abs_self M)
          have hM_le : |M| ≤ (|M| / δ + 1) * |t| := by
            calc
              |M| = (|M| / δ) * δ := (div_mul_cancel₀ |M| hδ.ne').symm
              _ ≤ (|M| / δ + 1) * δ := by gcongr; linarith
              _ ≤ (|M| / δ + 1) * |t| :=
                mul_le_mul_of_nonneg_left hge (by positivity)
          exact (hft_M.trans hM_le).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg t))
    exact ⟨C, hC_pos, fun t ht ↦
      ⟨hlin t ht, abs_potential_le_of_abs_le_mul hf_cont hlin ht⟩⟩

/-- Epsilon-power interpolation bound on $[-R, R]$ under `IsZeroTangent`: for every $p > 2$ and
$\varepsilon > 0$, there exists $C > 0$ such that $|f(t)| \le \varepsilon |t| + C |t|^{p-1}$ and
$|F(t)| \le (\varepsilon / 2) t^2 + (C / p) |t|^p$ for all $|t| \le R$. -/
theorem IsZeroTangent.exists_abs_le_add_rpow {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf1 : IsZeroTangent f) {p : ℝ} (hp : 2 < p) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ t : ℝ, |t| ≤ R →
      |f t| ≤ ε * |t| + C * |t| ^ (p - 1) ∧
        |potential f t| ≤ ε / 2 * t ^ 2 + C / p * |t| ^ p := by
  obtain ⟨C₀, hC₀, hlin0⟩ := hf1.exists_abs_le_mul hf_cont R
  obtain ⟨δ, hδ, hnear⟩ := Metric.tendsto_nhdsWithin_nhds.mp (isZeroTangent_iff.mp hf1) ε hε
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hp2_pos : 0 < p - 2 := by linarith
  have hδp : 0 < δ ^ (p - 2) := Real.rpow_pos_of_pos hδ (p - 2)
  let C : ℝ := C₀ / δ ^ (p - 2) + 1
  have hC_pos : 0 < C := by positivity
  have hlin : ∀ t : ℝ, |t| ≤ R → |f t| ≤ ε * |t| + C * |t| ^ (p - 1) := by
    intro t ht
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [hf1.apply_zero hf_cont, Real.zero_rpow hp1_pos.ne']
    · rcases lt_or_ge |t| δ with hlt | hge
      · have hq := hnear ht0 (by simpa [Real.dist_eq] using hlt)
        rw [Real.dist_eq, sub_zero, abs_div] at hq
        have hft : |f t| ≤ ε * |t| := (div_le_iff₀ (abs_pos.mpr ht0)).mp hq.le
        have hnonneg : 0 ≤ C * |t| ^ (p - 1) :=
          mul_nonneg hC_pos.le (Real.rpow_nonneg (abs_nonneg t) _)
        linarith
      · have hft : |f t| ≤ C₀ * |t| := (hlin0 t ht).1
        have hpow_ge : δ ^ (p - 2) ≤ |t| ^ (p - 2) :=
          Real.rpow_le_rpow hδ.le hge hp2_pos.le
        have hC₀_le : C₀ * |t| ≤ C * |t| ^ (p - 1) := by
          have ht_pos : 0 < |t| := abs_pos.mpr ht0
          have hsplit : |t| ^ (p - 1) = |t| ^ (p - 2) * |t| := by
            rw [← Real.rpow_add_one ht_pos.ne']
            congr 1
            ring
          rw [hsplit, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ ht_pos.le
          calc
            C₀ = (C₀ / δ ^ (p - 2)) * δ ^ (p - 2) := (div_mul_cancel₀ C₀ hδp.ne').symm
            _ ≤ C * δ ^ (p - 2) := by gcongr; dsimp [C]; linarith
            _ ≤ C * |t| ^ (p - 2) := mul_le_mul_of_nonneg_left hpow_ge hC_pos.le
        have hε_nonneg : 0 ≤ ε * |t| := by positivity
        linarith
  refine ⟨C, hC_pos, fun t ht ↦ ⟨hlin t ht, ?_⟩⟩
  have hint_rpow : ∀ r : ℝ, 0 ≤ r →
      (∫ τ in (0 : ℝ)..r, (ε * τ + C * τ ^ (p - 1))) = ε / 2 * r ^ 2 + C / p * r ^ p := by
    intro r hr
    have hderiv : ∀ τ ∈ Set.uIcc 0 r,
        HasDerivAt (fun x : ℝ ↦ ε / 2 * x ^ 2 + C / p * x ^ p)
          (ε * τ + C * τ ^ (p - 1)) τ := by
      intro τ hτ
      rw [Set.uIcc_of_le hr] at hτ
      have h1 : HasDerivAt (fun x : ℝ ↦ ε / 2 * x ^ 2) (ε * τ) τ := by
        convert ((hasDerivAt_pow 2 τ).const_mul (ε / 2)) using 1
        ring
      have h2 : HasDerivAt (fun x : ℝ ↦ C / p * x ^ p) (C * τ ^ (p - 1)) τ := by
        have hp_gt1 : 1 < p := by linarith
        convert ((Real.hasDerivAt_rpow_const (Or.inr hp_gt1.le)).const_mul (C / p)) using 1
        field_simp [hp_pos.ne']
      exact h1.add h2
    have hcont_rhs : ContinuousOn (fun τ : ℝ ↦ ε * τ + C * τ ^ (p - 1)) (Set.uIcc 0 r) := by
      refine (continuous_const.mul continuous_id).continuousOn.add
        (continuousOn_const.mul ?_)
      exact (continuous_id.rpow_const fun _ ↦ Or.inr hp1_pos.le).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_rhs.intervalIntegrable]
    simp [Real.zero_rpow hp_pos.ne']
  have hbound_int : ∀ r : ℝ, 0 ≤ r →
      IntervalIntegrable (fun τ : ℝ ↦ ε * τ + C * τ ^ (p - 1)) volume 0 r := fun r _ ↦
    (continuous_const.mul continuous_id).intervalIntegrable 0 r |>.add
      ((continuous_const.mul
        (continuous_id.rpow_const fun _ ↦ Or.inr hp1_pos.le)).intervalIntegrable 0 r)
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [potential_def, ← Real.norm_eq_abs, abs_of_nonneg ht0]
    calc
      ‖∫ τ in (0 : ℝ)..t, f τ‖ ≤ ∫ τ in (0 : ℝ)..t, ‖f τ‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht0
      _ ≤ ∫ τ in (0 : ℝ)..t, (ε * τ + C * τ ^ (p - 1)) := by
        refine intervalIntegral.integral_mono_on ht0 (hf_cont.norm.intervalIntegrable 0 t)
          (hbound_int t ht0) fun τ hτ ↦ ?_
        rw [Real.norm_eq_abs]
        have hτ_le : |τ| ≤ R := by
          rw [abs_of_nonneg hτ.1]
          rw [abs_of_nonneg ht0] at ht
          exact hτ.2.trans ht
        simpa [abs_of_nonneg hτ.1] using hlin τ hτ_le
      _ = ε / 2 * t ^ 2 + C / p * t ^ p := hint_rpow t ht0
  · have hneg : 0 ≤ -t := by linarith
    have hcomp : potential f t = -∫ τ in (0 : ℝ)..(-t), f (-τ) := by
      have hc : (∫ τ in (0 : ℝ)..(-t), f (-τ)) = ∫ τ in t..(0 : ℝ), f τ := by
        rw [intervalIntegral.integral_comp_neg, neg_neg, neg_zero]
      rw [potential_def, hc, intervalIntegral.integral_symm]
    rw [hcomp, abs_neg, ← Real.norm_eq_abs, abs_of_neg ht0]
    calc
      ‖∫ τ in (0 : ℝ)..(-t), f (-τ)‖ ≤ ∫ τ in (0 : ℝ)..(-t), ‖f (-τ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hneg
      _ ≤ ∫ τ in (0 : ℝ)..(-t), (ε * τ + C * τ ^ (p - 1)) := by
        refine intervalIntegral.integral_mono_on hneg
          ((hf_cont.comp continuous_neg).norm.intervalIntegrable 0 (-t))
          (hbound_int (-t) hneg) fun τ hτ ↦ ?_
        rw [Real.norm_eq_abs]
        have hτ_le : |-τ| ≤ R := by
          rw [abs_neg, abs_of_nonneg hτ.1]
          rw [abs_of_neg ht0] at ht
          exact hτ.2.trans ht
        simpa [abs_neg, abs_of_nonneg hτ.1] using hlin (-τ) hτ_le
      _ = ε / 2 * t ^ 2 + C / p * (-t) ^ p := by simpa using hint_rpow (-t) hneg

/-- Nemytskii $\ell^2$-membership: if $f$ is continuous and satisfies `IsZeroTangent f`, then
$x \mapsto f(u(x))$ belongs to $\ell^2(\mathbb{Z}^N)$ for every $u \in \ell^2(\mathbb{Z}^N)$. -/
theorem IsZeroTangent.memℓp_comp_lp {N : ℕ} {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf1 : IsZeroTangent f) (w : lp (fun _ : Fin N → ℤ ↦ ℝ) 2) :
    Memℓp (fun x : Fin N → ℤ ↦ f (w x)) 2 := by
  obtain ⟨C, hC_pos, hC⟩ := hf1.exists_abs_le_mul hf_cont ‖w‖
  have hsq : Summable fun x : Fin N → ℤ ↦ (w x) ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      w.2.summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine .of_nonneg_of_le (fun x ↦ sq_nonneg _) (fun x ↦ ?_) (hsq.mul_left (C ^ 2))
  have hwx : |w x| ≤ ‖w‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0) w x
  have hfw : |f (w x)| ≤ C * |w x| := (hC (w x) hwx).1
  calc
    (f (w x)) ^ 2 = |f (w x)| ^ 2 := (sq_abs _).symm
    _ ≤ (C * |w x|) ^ 2 := sq_le_sq.mpr (by rwa [abs_abs, abs_mul, abs_abs, abs_of_pos hC_pos])
    _ = C ^ 2 * (w x) ^ 2 := by rw [mul_pow, sq_abs]

/-- Summability of $x \mapsto F(u(x))$ on $\mathbb{Z}^N$ for $u \in H^1(\mathbb{Z}^N)$ under
`Continuous f` and `IsZeroTangent f`. -/
theorem IsZeroTangent.summable_potential_comp {N : ℕ} {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf1 : IsZeroTangent f) (u : LatticeH1 N) :
    Summable fun x : Fin N → ℤ ↦ potential f (u x) := by
  obtain ⟨C, _, hC⟩ := hf1.exists_abs_le_mul hf_cont ‖latticeH1EquivLp2 N u‖
  have hsq : Summable fun x : Fin N → ℤ ↦ (u x) ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      u.memℓp.summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
  refine .of_norm_bounded (hsq.mul_left (C / 2)) fun x ↦ ?_
  rw [Real.norm_eq_abs]
  have hux : |u x| ≤ ‖latticeH1EquivLp2 N u‖ := by
    simpa [Real.norm_eq_abs] using
      lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0) (latticeH1EquivLp2 N u) x
  exact (hC (u x) hux).2

/-- Summability of $x \mapsto f(u(x))\,v(x)$ on $\mathbb{Z}^N$ for $u, v \in H^1(\mathbb{Z}^N)$
under `Continuous f` and `IsZeroTangent f`. -/
theorem IsZeroTangent.summable_mul_apply {N : ℕ} {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf1 : IsZeroTangent f) (u v : LatticeH1 N) :
    Summable fun x : Fin N → ℤ ↦ f (u x) * v x := by
  let fu : lp (fun _ : Fin N → ℤ ↦ ℝ) 2 :=
    ⟨fun x ↦ f (u x), hf1.memℓp_comp_lp hf_cont (latticeH1EquivLp2 N u)⟩
  have h := lp.summable_inner (𝕜 := ℝ) fu (latticeH1EquivLp2 N v)
  simpa only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, mul_comm,
    coe_latticeH1EquivLp2, fu] using h

/-- Radial ray-monotonicity of $F(t)/t^2$: $t \mapsto F(t)/t^2$ is non-increasing on
$(-\infty, 0)$ and non-decreasing on $(0, +\infty)$ (i.e. non-decreasing in $|t|$ along each
ray from $0$). -/
def IsRayNonDecreasing (f : ℝ → ℝ) : Prop :=
  AntitoneOn (fun t : ℝ ↦ potential f t / t ^ 2) (Set.Iio 0) ∧
    MonotoneOn (fun t : ℝ ↦ potential f t / t ^ 2) (Set.Ioi 0)

theorem isRayNonDecreasing_def (f : ℝ → ℝ) :
    IsRayNonDecreasing f =
      (AntitoneOn (fun t : ℝ ↦ potential f t / t ^ 2) (Set.Iio 0) ∧
        MonotoneOn (fun t : ℝ ↦ potential f t / t ^ 2) (Set.Ioi 0)) :=
  rfl

@[simp, grind =]
theorem isRayNonDecreasing_iff {f : ℝ → ℝ} :
    IsRayNonDecreasing f ↔
      AntitoneOn (fun t : ℝ ↦ potential f t / t ^ 2) (Set.Iio 0) ∧
        MonotoneOn (fun t : ℝ ↦ potential f t / t ^ 2) (Set.Ioi 0) :=
  Iff.rfl

/-- `IsRayNonDecreasing f` holds if and only if $s \mapsto F(st)/(st)^2$ is non-decreasing on
$(0, +\infty)$ for every $t \neq 0$. -/
theorem isRayNonDecreasing_iff_ray {f : ℝ → ℝ} :
    IsRayNonDecreasing f ↔
      ∀ t : ℝ, t ≠ 0 →
        MonotoneOn (fun s : ℝ ↦ potential f (s * t) / (s * t) ^ 2) (Set.Ioi 0) := by
  constructor
  · rintro ⟨hanti, hmono⟩ t ht s₁ hs₁ s₂ hs₂ hsle
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · exact hanti (mul_neg_of_pos_of_neg hs₂ ht_neg) (mul_neg_of_pos_of_neg hs₁ ht_neg)
        (mul_le_mul_of_nonpos_right hsle ht_neg.le)
    · exact absurd rfl ht
    · exact hmono (mul_pos hs₁ ht_pos) (mul_pos hs₂ ht_pos)
        (mul_le_mul_of_nonneg_right hsle ht_pos.le)
  · intro hray
    refine ⟨fun t₁ ht₁ t₂ ht₂ hle ↦ ?_, fun t₁ ht₁ t₂ ht₂ hle ↦ ?_⟩
    · have hs₁ : (0 : ℝ) < -t₂ := neg_pos.mpr ht₂
      have hs₂ : (0 : ℝ) < -t₁ := neg_pos.mpr ht₁
      simpa using hray (-1) (by norm_num) hs₁ hs₂ (neg_le_neg hle)
    · simpa using hray 1 one_ne_zero ht₁ ht₂ hle

/-- Restriction of `IsRayNonDecreasing` to $(0, +\infty)$. -/
theorem IsRayNonDecreasing.monotoneOn_Ioi {f : ℝ → ℝ} (hf : IsRayNonDecreasing f) :
    MonotoneOn (fun t : ℝ ↦ potential f t / t ^ 2) (Set.Ioi 0) :=
  hf.2

/-- Superquadratic scaling $\theta^2 F(t) \le F(\theta t)$ for all $\theta \ge 1$ and
$t \in \mathbb{R}$ under `IsRayNonDecreasing`. -/
theorem IsRayNonDecreasing.mul_sq_le_potential_mul {f : ℝ → ℝ} (hf2 : IsRayNonDecreasing f)
    {θ : ℝ} (hθ : 1 ≤ θ) (t : ℝ) :
    θ ^ 2 * potential f t ≤ potential f (θ * t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ
    have hray := isRayNonDecreasing_iff_ray.mp hf2 t ht (Set.mem_Ioi.mpr zero_lt_one)
      (Set.mem_Ioi.mpr hθ_pos) hθ
    simp only [one_mul] at hray
    have hpos : 0 < (θ * t) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hθ_pos.ne' ht)
    have hle := (le_div_iff₀ hpos).mp hray
    calc
      θ ^ 2 * potential f t = potential f t / t ^ 2 * (θ * t) ^ 2 := by
        field_simp [ht]
      _ ≤ potential f (θ * t) := hle

/-- Energy scaling $I(\theta u) \le \theta^2 I(u)$ for $\theta \ge 1$ and $u \in H^1(\mathbb{Z}^N)$
under `Continuous f`, `IsZeroTangent f`, and `IsRayNonDecreasing f`. -/
theorem IsRayNonDecreasing.energyFunctional_smul_le {N : ℕ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) (hf2 : IsRayNonDecreasing f)
    {θ : ℝ} (hθ : 1 ≤ θ) (u : LatticeH1 N) :
    energyFunctional N f (θ • u) ≤ θ ^ 2 * energyFunctional N f u := by
  rw [energyFunctional_def, energyFunctional_def, LatticeH1.coe_smul, dirichletEnergy_smul]
  have hsum1 : Summable fun x : Fin N → ℤ ↦ θ ^ 2 * potential f (u x) :=
    (hf1.summable_potential_comp hf_cont u).mul_left (θ ^ 2)
  have hsum2 : Summable fun x : Fin N → ℤ ↦ potential f ((θ • u) x) :=
    hf1.summable_potential_comp hf_cont (θ • u)
  have htsum_le : θ ^ 2 * (∑' x : Fin N → ℤ, potential f (u x)) ≤
      ∑' x : Fin N → ℤ, potential f ((θ • u) x) := by
    rw [← tsum_mul_left]
    exact hsum1.tsum_le_tsum (fun x ↦ hf2.mul_sq_le_potential_mul hθ (u x)) hsum2
  calc
    (1 / 2 : ℝ) * (θ ^ 2 * dirichletEnergy (⇑u)) - ∑' x : Fin N → ℤ, potential f ((θ • ⇑u) x)
        ≤ (1 / 2 : ℝ) * (θ ^ 2 * dirichletEnergy (⇑u)) -
            θ ^ 2 * (∑' x : Fin N → ℤ, potential f (u x)) := sub_le_sub_left htsum_le _
    _ = θ ^ 2 * ((1 / 2 : ℝ) * dirichletEnergy (⇑u) - ∑' x : Fin N → ℤ, potential f (u x)) := by
        ring

/-- `IsRayNonDecreasing` is closed under addition of continuous nonlinearities. -/
theorem IsRayNonDecreasing.add {f g : ℝ → ℝ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf : IsRayNonDecreasing f) (hg : IsRayNonDecreasing g) :
    IsRayNonDecreasing (f + g) := by
  have heq : (fun t : ℝ ↦ potential (f + g) t / t ^ 2) =
      (fun t : ℝ ↦ potential f t / t ^ 2) + (fun t : ℝ ↦ potential g t / t ^ 2) := by
    ext t
    simp [potential_add hf_cont hg_cont, add_div]
  rw [IsRayNonDecreasing, heq]
  exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩

/-- Strict radial ray-monotonicity of $F(t)/t^2$: $t \mapsto F(t)/t^2$ is strictly decreasing
on $(-\infty, 0)$ and strictly increasing on $(0, +\infty)$. -/
def IsRayStrictlyIncreasing (f : ℝ → ℝ) : Prop :=
  StrictAntiOn (fun t : ℝ ↦ potential f t / t ^ 2) (Set.Iio 0) ∧
    StrictMonoOn (fun t : ℝ ↦ potential f t / t ^ 2) (Set.Ioi 0)

theorem isRayStrictlyIncreasing_def (f : ℝ → ℝ) :
    IsRayStrictlyIncreasing f =
      (StrictAntiOn (fun t : ℝ ↦ potential f t / t ^ 2) (Set.Iio 0) ∧
        StrictMonoOn (fun t : ℝ ↦ potential f t / t ^ 2) (Set.Ioi 0)) :=
  rfl

@[simp, grind =]
theorem isRayStrictlyIncreasing_iff {f : ℝ → ℝ} :
    IsRayStrictlyIncreasing f ↔
      StrictAntiOn (fun t : ℝ ↦ potential f t / t ^ 2) (Set.Iio 0) ∧
        StrictMonoOn (fun t : ℝ ↦ potential f t / t ^ 2) (Set.Ioi 0) :=
  Iff.rfl

/-- `IsRayStrictlyIncreasing f` holds if and only if $s \mapsto F(st)/(st)^2$ is strictly
increasing on $(0, +\infty)$ for every $t \neq 0$. -/
theorem isRayStrictlyIncreasing_iff_ray {f : ℝ → ℝ} :
    IsRayStrictlyIncreasing f ↔
      ∀ t : ℝ, t ≠ 0 →
        StrictMonoOn (fun s : ℝ ↦ potential f (s * t) / (s * t) ^ 2) (Set.Ioi 0) := by
  constructor
  · rintro ⟨hanti, hmono⟩ t ht s₁ hs₁ s₂ hs₂ hslt
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · exact hanti (mul_neg_of_pos_of_neg hs₂ ht_neg) (mul_neg_of_pos_of_neg hs₁ ht_neg)
        (mul_lt_mul_of_neg_right hslt ht_neg)
    · exact absurd rfl ht
    · exact hmono (mul_pos hs₁ ht_pos) (mul_pos hs₂ ht_pos)
        (mul_lt_mul_of_pos_right hslt ht_pos)
  · intro hray
    refine ⟨fun t₁ ht₁ t₂ ht₂ hlt ↦ ?_, fun t₁ ht₁ t₂ ht₂ hlt ↦ ?_⟩
    · have hs₁ : (0 : ℝ) < -t₂ := neg_pos.mpr ht₂
      have hs₂ : (0 : ℝ) < -t₁ := neg_pos.mpr ht₁
      simpa using hray (-1) (by norm_num) hs₁ hs₂ (neg_lt_neg hlt)
    · simpa using hray 1 one_ne_zero ht₁ ht₂ hlt

/-- `IsRayStrictlyIncreasing` implies `IsRayNonDecreasing`. -/
theorem IsRayStrictlyIncreasing.isRayNonDecreasing {f : ℝ → ℝ}
    (hf6 : IsRayStrictlyIncreasing f) : IsRayNonDecreasing f :=
  ⟨hf6.1.antitoneOn, hf6.2.monotoneOn⟩

/-- Strict superquadratic scaling $\theta^2 F(t) < F(\theta t)$ for $\theta > 1$ and $t \neq 0$
under `IsRayStrictlyIncreasing`. -/
theorem IsRayStrictlyIncreasing.mul_sq_lt_potential_mul {f : ℝ → ℝ}
    (hf6 : IsRayStrictlyIncreasing f) {θ : ℝ} (hθ : 1 < θ) {t : ℝ} (ht : t ≠ 0) :
    θ ^ 2 * potential f t < potential f (θ * t) := by
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  have hray := isRayStrictlyIncreasing_iff_ray.mp hf6 t ht (Set.mem_Ioi.mpr zero_lt_one)
    (Set.mem_Ioi.mpr hθ_pos) hθ
  simp only [one_mul] at hray
  have hpos : 0 < (θ * t) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hθ_pos.ne' ht)
  have hlt := (lt_div_iff₀ hpos).mp hray
  calc
    θ ^ 2 * potential f t = potential f t / t ^ 2 * (θ * t) ^ 2 := by
      field_simp [ht]
    _ < potential f (θ * t) := hlt

/-- Strict energy scaling $I(\theta u) < \theta^2 I(u)$ for $\theta > 1$ and $u \neq 0$ under
`Continuous f`, `IsZeroTangent f`, and `IsRayStrictlyIncreasing f`. -/
theorem IsRayStrictlyIncreasing.energyFunctional_smul_lt {N : ℕ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) (hf6 : IsRayStrictlyIncreasing f)
    {θ : ℝ} (hθ : 1 < θ) {u : LatticeH1 N} (hu : u ≠ 0) :
    energyFunctional N f (θ • u) < θ ^ 2 * energyFunctional N f u := by
  have hx₀ : ∃ x₀ : Fin N → ℤ, u x₀ ≠ 0 := by
    by_contra! h
    exact hu (LatticeH1.ext h)
  rcases hx₀ with ⟨x₀, hx₀⟩
  rw [energyFunctional_def, energyFunctional_def, LatticeH1.coe_smul, dirichletEnergy_smul]
  have hsum1 : Summable fun x : Fin N → ℤ ↦ θ ^ 2 * potential f (u x) :=
    (hf1.summable_potential_comp hf_cont u).mul_left (θ ^ 2)
  have hsum2 : Summable fun x : Fin N → ℤ ↦ potential f ((θ • u) x) :=
    hf1.summable_potential_comp hf_cont (θ • u)
  have htsum_lt : θ ^ 2 * (∑' x : Fin N → ℤ, potential f (u x)) <
      ∑' x : Fin N → ℤ, potential f ((θ • u) x) := by
    rw [← tsum_mul_left]
    exact Summable.tsum_lt_tsum (i := x₀)
      (fun x ↦ hf6.isRayNonDecreasing.mul_sq_le_potential_mul hθ.le (u x))
      (hf6.mul_sq_lt_potential_mul hθ hx₀) hsum1 hsum2
  calc
    (1 / 2 : ℝ) * (θ ^ 2 * dirichletEnergy (⇑u)) - ∑' x : Fin N → ℤ, potential f ((θ • ⇑u) x)
        < (1 / 2 : ℝ) * (θ ^ 2 * dirichletEnergy (⇑u)) -
            θ ^ 2 * (∑' x : Fin N → ℤ, potential f (u x)) := sub_lt_sub_left htsum_lt _
    _ = θ ^ 2 * ((1 / 2 : ℝ) * dirichletEnergy (⇑u) - ∑' x : Fin N → ℤ, potential f (u x)) := by
        ring

/-- Adding an `IsRayNonDecreasing` nonlinearity to an `IsRayStrictlyIncreasing` nonlinearity
preserves `IsRayStrictlyIncreasing`. -/
theorem IsRayStrictlyIncreasing.add_isRayNonDecreasing {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf : IsRayStrictlyIncreasing f) (hg : IsRayNonDecreasing g) :
    IsRayStrictlyIncreasing (f + g) := by
  have heq : (fun t : ℝ ↦ potential (f + g) t / t ^ 2) =
      (fun t : ℝ ↦ potential f t / t ^ 2) + (fun t : ℝ ↦ potential g t / t ^ 2) := by
    ext t
    simp [potential_add hf_cont hg_cont, add_div]
  rw [IsRayStrictlyIncreasing, heq]
  exact ⟨hf.1.add_antitone hg.1, hf.2.add_monotone hg.2⟩

/-- `IsRayStrictlyIncreasing` is closed under addition of continuous nonlinearities. -/
theorem IsRayStrictlyIncreasing.add {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf : IsRayStrictlyIncreasing f) (hg : IsRayStrictlyIncreasing g) :
    IsRayStrictlyIncreasing (f + g) :=
  hf.add_isRayNonDecreasing hf_cont hg_cont hg.isRayNonDecreasing

/-- Union monotonicity of $F(t)/t^2$: $t \mapsto F(t)/t^2$ is non-decreasing on the punctured
real line $(-\infty, 0) \cup (0, +\infty)$. -/
def IsUnionNonDecreasing (f : ℝ → ℝ) : Prop :=
  MonotoneOn (fun t : ℝ ↦ potential f t / t ^ 2) (Set.Iio 0 ∪ Set.Ioi 0)

theorem isUnionNonDecreasing_def (f : ℝ → ℝ) :
    IsUnionNonDecreasing f =
      MonotoneOn (fun t : ℝ ↦ potential f t / t ^ 2) (Set.Iio 0 ∪ Set.Ioi 0) :=
  rfl

@[simp, grind =]
theorem isUnionNonDecreasing_iff {f : ℝ → ℝ} :
    IsUnionNonDecreasing f ↔
      MonotoneOn (fun t : ℝ ↦ potential f t / t ^ 2) (Set.Iio 0 ∪ Set.Ioi 0) :=
  Iff.rfl

/-- Restriction of `IsUnionNonDecreasing` to $(0, +\infty)$. -/
theorem IsUnionNonDecreasing.monotoneOn_Ioi {f : ℝ → ℝ} (hf : IsUnionNonDecreasing f) :
    MonotoneOn (fun t : ℝ ↦ potential f t / t ^ 2) (Set.Ioi 0) :=
  hf.mono Set.subset_union_right

/-- For nonnegative arguments $t \ge 0$ and $\theta \ge 1$, `IsUnionNonDecreasing` yields
$\theta^2 F(t) \le F(\theta t)$. -/
theorem IsUnionNonDecreasing.mul_sq_le_potential_mul_of_nonneg {f : ℝ → ℝ}
    (hf : IsUnionNonDecreasing f) {θ : ℝ} (hθ : 1 ≤ θ) {t : ℝ} (ht : 0 ≤ t) :
    θ ^ 2 * potential f t ≤ potential f (θ * t) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ
    have hle := hf.monotoneOn_Ioi ht_pos (mul_pos hθ_pos ht_pos)
      (le_mul_of_one_le_left ht_pos.le hθ)
    have hpos : 0 < (θ * t) ^ 2 := sq_pos_of_pos (mul_pos hθ_pos ht_pos)
    calc
      θ ^ 2 * potential f t = potential f t / t ^ 2 * (θ * t) ^ 2 := by
        field_simp [ht_pos.ne']
      _ ≤ potential f (θ * t) := (le_div_iff₀ hpos).mp hle

/-- Strict union monotonicity of $F(t)/t^2$: $t \mapsto F(t)/t^2$ is strictly increasing on the
punctured real line $(-\infty, 0) \cup (0, +\infty)$. -/
def IsUnionStrictlyIncreasing (f : ℝ → ℝ) : Prop :=
  StrictMonoOn (fun t : ℝ ↦ potential f t / t ^ 2) (Set.Iio 0 ∪ Set.Ioi 0)

theorem isUnionStrictlyIncreasing_def (f : ℝ → ℝ) :
    IsUnionStrictlyIncreasing f =
      StrictMonoOn (fun t : ℝ ↦ potential f t / t ^ 2) (Set.Iio 0 ∪ Set.Ioi 0) :=
  rfl

@[simp, grind =]
theorem isUnionStrictlyIncreasing_iff {f : ℝ → ℝ} :
    IsUnionStrictlyIncreasing f ↔
      StrictMonoOn (fun t : ℝ ↦ potential f t / t ^ 2) (Set.Iio 0 ∪ Set.Ioi 0) :=
  Iff.rfl

/-- `IsUnionStrictlyIncreasing` implies `IsUnionNonDecreasing`. -/
theorem IsUnionStrictlyIncreasing.isUnionNonDecreasing {f : ℝ → ℝ}
    (hf : IsUnionStrictlyIncreasing f) : IsUnionNonDecreasing f :=
  hf.monotoneOn

/-- Under `IsZeroTangent f` and `IsUnionStrictlyIncreasing f`, $F(t) < 0$ for every $t < 0$. -/
theorem IsUnionStrictlyIncreasing.potential_neg_of_lt_zero {f : ℝ → ℝ}
    (hf1 : IsZeroTangent f) (hf6 : IsUnionStrictlyIncreasing f) {t : ℝ} (ht : t < 0) :
    potential f t < 0 := by
  let s : ℝ := t / 2
  have hts : t < s := by dsimp [s]; linarith
  have hs0 : s < 0 := by dsimp [s]; linarith
  have hlt : potential f t / t ^ 2 < potential f s / s ^ 2 :=
    hf6 (Or.inl ht) (Or.inl hs0) hts
  have htend : Tendsto (fun r : ℝ ↦ potential f r / r ^ 2) (𝓝[<] 0) (𝓝 0) :=
    hf1.tendsto_potential_div_sq.mono_left (nhdsWithin_mono 0 fun r (hr : r < 0) ↦ hr.ne)
  have hev : ∀ᶠ r in 𝓝[<] 0, potential f s / s ^ 2 ≤ potential f r / r ^ 2 := by
    have hmem : Set.Ioo s 0 ∈ 𝓝[<] 0 := Ioo_mem_nhdsLT hs0
    filter_upwards [hmem] with r hr
    exact hf6.monotoneOn (Or.inl hs0) (Or.inl hr.2) hr.1.le
  have hs_le : potential f s / s ^ 2 ≤ 0 := ge_of_tendsto htend hev
  have ht_div_neg : potential f t / t ^ 2 < 0 := hlt.trans_le hs_le
  have hsq : 0 < t ^ 2 := sq_pos_of_ne_zero ht.ne
  exact ((div_neg_iff.mp ht_div_neg).resolve_left fun h ↦ absurd hsq h.2.not_gt).1

/-- Under `IsZeroTangent f` and `IsUnionStrictlyIncreasing f`, $0 < F(t)$ for every $t > 0$. -/
theorem IsUnionStrictlyIncreasing.potential_pos_of_pos {f : ℝ → ℝ}
    (hf1 : IsZeroTangent f) (hf6 : IsUnionStrictlyIncreasing f) {t : ℝ} (ht : 0 < t) :
    0 < potential f t := by
  let s : ℝ := t / 2
  have hs0 : 0 < s := half_pos ht
  have hst : s < t := half_lt_self ht
  have hlt : potential f s / s ^ 2 < potential f t / t ^ 2 :=
    hf6 (Or.inr hs0) (Or.inr ht) hst
  have htend : Tendsto (fun r : ℝ ↦ potential f r / r ^ 2) (𝓝[>] 0) (𝓝 0) :=
    hf1.tendsto_potential_div_sq.mono_left (nhdsWithin_mono 0 fun r (hr : 0 < r) ↦ hr.ne')
  have hev : ∀ᶠ r in 𝓝[>] 0, potential f r / r ^ 2 ≤ potential f s / s ^ 2 := by
    have hmem : Set.Ioo 0 s ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT hs0
    filter_upwards [hmem] with r hr
    exact hf6.monotoneOn (Or.inr hr.1) (Or.inr hs0) hr.2.le
  have hs_nonneg : 0 ≤ potential f s / s ^ 2 := le_of_tendsto htend hev
  have ht_div_pos : 0 < potential f t / t ^ 2 := hs_nonneg.trans_lt hlt
  have hsq : 0 < t ^ 2 := sq_pos_of_pos ht
  exact ((div_pos_iff.mp ht_div_pos).resolve_right fun h ↦ absurd hsq h.2.not_gt).1

/-- Under `IsZeroTangent f` and `IsUnionStrictlyIncreasing f`, $0 < F(1)$. -/
theorem IsUnionStrictlyIncreasing.potential_one_pos {f : ℝ → ℝ}
    (hf1 : IsZeroTangent f) (hf6 : IsUnionStrictlyIncreasing f) :
    0 < potential f 1 :=
  hf6.potential_pos_of_pos hf1 zero_lt_one

/-- Modulus majorization of the primitive potential: $F(t) \le F(|t|)$ for all
$t \in \mathbb{R}$. -/
def IsPotentialAbsMajorized (f : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, potential f t ≤ potential f |t|

theorem isPotentialAbsMajorized_def (f : ℝ → ℝ) :
    IsPotentialAbsMajorized f = ∀ t : ℝ, potential f t ≤ potential f |t| :=
  rfl

@[simp, grind =]
theorem isPotentialAbsMajorized_iff {f : ℝ → ℝ} :
    IsPotentialAbsMajorized f ↔ ∀ t : ℝ, potential f t ≤ potential f |t| :=
  Iff.rfl

/-- Every odd nonlinearity satisfies `IsPotentialAbsMajorized` with equality
$F(t) = F(|t|)$. -/
theorem IsPotentialAbsMajorized.of_odd {f : ℝ → ℝ} (hf : Function.Odd f) :
    IsPotentialAbsMajorized f :=
  fun t ↦ (potential_abs_eq_of_odd hf t).ge

/-- `IsPotentialAbsMajorized` is closed under addition of continuous nonlinearities. -/
theorem IsPotentialAbsMajorized.add {f g : ℝ → ℝ} (hf_cont : Continuous f)
    (hg_cont : Continuous g) (hf : IsPotentialAbsMajorized f) (hg : IsPotentialAbsMajorized g) :
    IsPotentialAbsMajorized (f + g) := by
  intro t
  rw [potential_add hf_cont hg_cont, potential_add hf_cont hg_cont]
  exact add_le_add (hf t) (hg t)

/-- Pointwise single-site supercriticality at $\zeta \in \mathbb{R}$: $\zeta > 0$ and
$F(\zeta) - 2N\zeta^2 > 0$. -/
def HasSupercriticalPoint (N : ℕ) (f : ℝ → ℝ) (ζ : ℝ) : Prop :=
  0 < ζ ∧ 0 < potential f ζ - 2 * (N : ℝ) * ζ ^ 2

theorem hasSupercriticalPoint_def (N : ℕ) (f : ℝ → ℝ) (ζ : ℝ) :
    HasSupercriticalPoint N f ζ = (0 < ζ ∧ 0 < potential f ζ - 2 * (N : ℝ) * ζ ^ 2) :=
  rfl

@[simp, grind =]
theorem hasSupercriticalPoint_iff {N : ℕ} {f : ℝ → ℝ} {ζ : ℝ} :
    HasSupercriticalPoint N f ζ ↔ 0 < ζ ∧ 0 < potential f ζ - 2 * (N : ℝ) * ζ ^ 2 :=
  Iff.rfl

/-- If `HasSupercriticalPoint N f ζ` holds, the single-site state
$\zeta\,\delta_{x_0} \in S_{\zeta^2}$ has strictly negative energy
$I(\zeta\,\delta_{x_0}) < 0$. -/
theorem HasSupercriticalPoint.energyFunctional_single_lt_zero {N : ℕ} {f : ℝ → ℝ} {ζ : ℝ}
    (hζ : HasSupercriticalPoint N f ζ) (x₀ : Fin N → ℤ) :
    energyFunctional N f (LatticeH1.single N x₀ ζ) < 0 := by
  rw [energyFunctional_single]
  have hN_nonneg : 0 ≤ (N : ℝ) * ζ ^ 2 := by positivity
  linarith [hζ.2]

/-- Existence of a positive amplitude $\zeta > 0$ satisfying $F(\zeta) - 2N\zeta^2 > 0$. -/
def ExistsSupercriticalPoint (N : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ ζ : ℝ, HasSupercriticalPoint N f ζ

theorem existsSupercriticalPoint_def (N : ℕ) (f : ℝ → ℝ) :
    ExistsSupercriticalPoint N f = ∃ ζ : ℝ, HasSupercriticalPoint N f ζ :=
  rfl

@[simp, grind =]
theorem existsSupercriticalPoint_iff {N : ℕ} {f : ℝ → ℝ} :
    ExistsSupercriticalPoint N f ↔ ∃ ζ : ℝ, HasSupercriticalPoint N f ζ :=
  Iff.rfl

/-- Superquadratic growth $\lim_{t \to +\infty} F(t)/t^2 = +\infty$ implies
`ExistsSupercriticalPoint N f` in every dimension $N$. -/
theorem existsSupercriticalPoint_of_tendsto_atTop (N : ℕ) {f : ℝ → ℝ}
    (h : Tendsto (fun t : ℝ ↦ potential f t / t ^ 2) atTop atTop) :
    ExistsSupercriticalPoint N f := by
  have hev := (h.eventually_ge_atTop (2 * (N : ℝ) + 1)).and (eventually_ge_atTop (1 : ℝ))
  obtain ⟨ζ, hratio, hζ1⟩ := hev.exists
  have hζ_pos : 0 < ζ := zero_lt_one.trans_le hζ1
  have hsq_pos : 0 < ζ ^ 2 := sq_pos_of_pos hζ_pos
  have hpot : (2 * (N : ℝ) + 1) * ζ ^ 2 ≤ potential f ζ :=
    (le_div_iff₀ hsq_pos).mp hratio
  exact ⟨ζ, hζ_pos, by linarith⟩

/-- Upper-bounded mass-critical ratio near the origin
($\limsup_{t \to 0} F(t)/|t|^{2 + 4/N} < +\infty$), formulated via an explicit
punctured-neighborhood upper bound without relying on junk values of unbounded `limsup` on
$\mathbb{R}$. -/
def HasBoundedCriticalRatioAtZero (N : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ C > 0, ∃ δ > 0, ∀ t : ℝ, 0 < |t| → |t| < δ →
    potential f t / |t| ^ (2 + (4 : ℝ) / (N : ℝ)) ≤ C

theorem hasBoundedCriticalRatioAtZero_def (N : ℕ) (f : ℝ → ℝ) :
    HasBoundedCriticalRatioAtZero N f =
      (∃ C > 0, ∃ δ > 0, ∀ t : ℝ, 0 < |t| → |t| < δ →
        potential f t / |t| ^ (2 + (4 : ℝ) / (N : ℝ)) ≤ C) :=
  rfl

@[simp, grind =]
theorem hasBoundedCriticalRatioAtZero_iff {N : ℕ} {f : ℝ → ℝ} :
    HasBoundedCriticalRatioAtZero N f ↔
      ∃ C > 0, ∃ δ > 0, ∀ t : ℝ, 0 < |t| → |t| < δ →
        potential f t / |t| ^ (2 + (4 : ℝ) / (N : ℝ)) ≤ C :=
  Iff.rfl

/-- Equivalence between `HasBoundedCriticalRatioAtZero` and `Filter.IsBoundedUnder` along
`𝓝[≠] 0`. -/
theorem hasBoundedCriticalRatioAtZero_iff_isBoundedUnder {N : ℕ} {f : ℝ → ℝ} :
    HasBoundedCriticalRatioAtZero N f ↔
      Filter.IsBoundedUnder (· ≤ ·) (𝓝[≠] 0)
        (fun t : ℝ ↦ potential f t / |t| ^ (2 + (4 : ℝ) / (N : ℝ))) := by
  constructor
  · rintro ⟨C, _, δ, hδ, h⟩
    refine ⟨C, ?_⟩
    rw [eventually_map, eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with t ht hne
    have htabs : |t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    exact h t (abs_pos.mpr hne) htabs
  · rintro ⟨B, hB⟩
    rw [eventually_map, eventually_nhdsWithin_iff] at hB
    obtain ⟨ε, hε, hmem⟩ := Metric.mem_nhds_iff.mp hB
    refine ⟨max B 1, lt_max_of_lt_right zero_lt_one, ε, hε, fun t ht0 htε ↦ ?_⟩
    have hball : t ∈ Metric.ball (0 : ℝ) ε := by simpa [Metric.mem_ball, Real.dist_eq] using htε
    exact (hmem hball (abs_pos.mp ht0)).trans (le_max_left B 1)

/-- Under `HasBoundedCriticalRatioAtZero N f`, there exist $C > 0$ and $\delta > 0$ such that
$F(t) \le C |t|^{2 + 4/N}$ for all $|t| < \delta$ (including $t = 0$). -/
theorem HasBoundedCriticalRatioAtZero.exists_potential_le {N : ℕ} {f : ℝ → ℝ}
    (hf5 : HasBoundedCriticalRatioAtZero N f) :
    ∃ C > 0, ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      potential f t ≤ C * |t| ^ (2 + (4 : ℝ) / (N : ℝ)) := by
  obtain ⟨C, hC, δ, hδ, h⟩ := hf5
  have hexp_pos : 0 < 2 + (4 : ℝ) / (N : ℝ) := by positivity
  refine ⟨C, hC, δ, hδ, fun t ht ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [Real.zero_rpow hexp_pos.ne']
  · have hpos : 0 < |t| ^ (2 + (4 : ℝ) / (N : ℝ)) :=
      Real.rpow_pos_of_pos (abs_pos.mpr ht0) _
    exact (div_le_iff₀ hpos).mp (h t (abs_pos.mpr ht0) ht)

/-- Divergence of the mass-critical ratio at the origin:
$\lim_{t \to 0} F(t)/|t|^{2 + 4/N} = +\infty$. -/
def HasInfiniteCriticalRatioAtZero (N : ℕ) (f : ℝ → ℝ) : Prop :=
  Tendsto (fun t : ℝ ↦ potential f t / |t| ^ (2 + (4 : ℝ) / (N : ℝ))) (𝓝[≠] 0) atTop

theorem hasInfiniteCriticalRatioAtZero_def (N : ℕ) (f : ℝ → ℝ) :
    HasInfiniteCriticalRatioAtZero N f =
      Tendsto (fun t : ℝ ↦ potential f t / |t| ^ (2 + (4 : ℝ) / (N : ℝ))) (𝓝[≠] 0) atTop :=
  rfl

@[simp, grind =]
theorem hasInfiniteCriticalRatioAtZero_iff {N : ℕ} {f : ℝ → ℝ} :
    HasInfiniteCriticalRatioAtZero N f ↔
      Tendsto (fun t : ℝ ↦ potential f t / |t| ^ (2 + (4 : ℝ) / (N : ℝ))) (𝓝[≠] 0) atTop :=
  Iff.rfl

/-- Under `HasInfiniteCriticalRatioAtZero N f`, for every $G \in \mathbb{R}$ there exists
$\delta > 0$ such that $G |t|^{2 + 4/N} \le F(t)$ whenever $|t| < \delta$. -/
theorem HasInfiniteCriticalRatioAtZero.exists_mul_rpow_le_potential {N : ℕ} {f : ℝ → ℝ}
    (hf7 : HasInfiniteCriticalRatioAtZero N f) (G : ℝ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      G * |t| ^ (2 + (4 : ℝ) / (N : ℝ)) ≤ potential f t := by
  have hev := hf7.eventually_ge_atTop G
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.mp hev
  have hexp_pos : 0 < 2 + (4 : ℝ) / (N : ℝ) := by positivity
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [Real.zero_rpow hexp_pos.ne']
  · have hpos : 0 < |t| ^ (2 + (4 : ℝ) / (N : ℝ)) :=
      Real.rpow_pos_of_pos (abs_pos.mpr ht0) _
    have hball : t ∈ Metric.ball (0 : ℝ) δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    exact (le_div_iff₀ hpos).mp (h hball ht0)

/-- $L^2$-subcritical nonlinearity at the origin:
$\lim_{t \to 0} F(t)/|t|^{2 + 4/N} = +\infty$. -/
def IsL2SubcriticalNonlinearity (N : ℕ) (f : ℝ → ℝ) : Prop :=
  HasInfiniteCriticalRatioAtZero N f

theorem isL2SubcriticalNonlinearity_def (N : ℕ) (f : ℝ → ℝ) :
    IsL2SubcriticalNonlinearity N f = HasInfiniteCriticalRatioAtZero N f :=
  rfl

@[simp, grind =]
theorem isL2SubcriticalNonlinearity_iff {N : ℕ} {f : ℝ → ℝ} :
    IsL2SubcriticalNonlinearity N f ↔ HasInfiniteCriticalRatioAtZero N f :=
  Iff.rfl

/-- $L^2$-critical nonlinearity at the origin: $\limsup_{t \to 0} F(t)/|t|^{2 + 4/N} < +\infty$,
while $F(t)/|t|^{2 + 4/N}$ does not converge to $0$ as $t \to 0$. -/
def IsL2CriticalNonlinearity (N : ℕ) (f : ℝ → ℝ) : Prop :=
  HasBoundedCriticalRatioAtZero N f ∧
    ¬ Tendsto (fun t : ℝ ↦ potential f t / |t| ^ (2 + (4 : ℝ) / (N : ℝ))) (𝓝[≠] 0) (𝓝 0)

theorem isL2CriticalNonlinearity_def (N : ℕ) (f : ℝ → ℝ) :
    IsL2CriticalNonlinearity N f =
      (HasBoundedCriticalRatioAtZero N f ∧
        ¬ Tendsto (fun t : ℝ ↦ potential f t / |t| ^ (2 + (4 : ℝ) / (N : ℝ))) (𝓝[≠] 0) (𝓝 0)) :=
  rfl

@[simp, grind =]
theorem isL2CriticalNonlinearity_iff {N : ℕ} {f : ℝ → ℝ} :
    IsL2CriticalNonlinearity N f ↔
      HasBoundedCriticalRatioAtZero N f ∧
        ¬ Tendsto (fun t : ℝ ↦ potential f t / |t| ^ (2 + (4 : ℝ) / (N : ℝ))) (𝓝[≠] 0) (𝓝 0) :=
  Iff.rfl

/-- $L^2$-supercritical nonlinearity at the origin:
$\lim_{t \to 0} F(t)/|t|^{2 + 4/N} = 0$. -/
def IsL2SupercriticalNonlinearity (N : ℕ) (f : ℝ → ℝ) : Prop :=
  Tendsto (fun t : ℝ ↦ potential f t / |t| ^ (2 + (4 : ℝ) / (N : ℝ))) (𝓝[≠] 0) (𝓝 0)

theorem isL2SupercriticalNonlinearity_def (N : ℕ) (f : ℝ → ℝ) :
    IsL2SupercriticalNonlinearity N f =
      Tendsto (fun t : ℝ ↦ potential f t / |t| ^ (2 + (4 : ℝ) / (N : ℝ))) (𝓝[≠] 0) (𝓝 0) :=
  rfl

@[simp, grind =]
theorem isL2SupercriticalNonlinearity_iff {N : ℕ} {f : ℝ → ℝ} :
    IsL2SupercriticalNonlinearity N f ↔
      Tendsto (fun t : ℝ ↦ potential f t / |t| ^ (2 + (4 : ℝ) / (N : ℝ))) (𝓝[≠] 0) (𝓝 0) :=
  Iff.rfl

/-- Every $L^2$-supercritical nonlinearity satisfies `HasBoundedCriticalRatioAtZero`. -/
theorem IsL2SupercriticalNonlinearity.hasBoundedCriticalRatioAtZero {N : ℕ} {f : ℝ → ℝ}
    (hf : IsL2SupercriticalNonlinearity N f) :
    HasBoundedCriticalRatioAtZero N f :=
  hasBoundedCriticalRatioAtZero_iff_isBoundedUnder.mpr hf.isBoundedUnder_le

/-- `HasBoundedCriticalRatioAtZero` and `HasInfiniteCriticalRatioAtZero` are mutually
exclusive. -/
theorem not_hasBoundedCriticalRatioAtZero_of_infinite {N : ℕ} {f : ℝ → ℝ}
    (hf7 : HasInfiniteCriticalRatioAtZero N f) :
    ¬ HasBoundedCriticalRatioAtZero N f := by
  rw [hasBoundedCriticalRatioAtZero_iff_isBoundedUnder]
  exact not_isBoundedUnder_of_tendsto_atTop hf7

/-- An $L^2$-subcritical nonlinearity is neither $L^2$-critical nor $L^2$-supercritical. -/
theorem IsL2SubcriticalNonlinearity.not_critical_and_not_supercritical {N : ℕ} {f : ℝ → ℝ}
    (hf : IsL2SubcriticalNonlinearity N f) :
    ¬ IsL2CriticalNonlinearity N f ∧ ¬ IsL2SupercriticalNonlinearity N f :=
  ⟨fun hc ↦ not_hasBoundedCriticalRatioAtZero_of_infinite hf hc.1,
    fun hs ↦ not_hasBoundedCriticalRatioAtZero_of_infinite hf hs.hasBoundedCriticalRatioAtZero⟩

/-- Weinstein's discrete Gagliardo–Nirenberg quotient
$J^{p, N} = \inf_{u \in H^1(\mathbb{Z}^N) \setminus \{0\}}
  \frac{\|u\|_{\ell^2}^{p-2}\,\mathcal{E}(u)}{\sum_x |u(x)|^p}$. -/
def weinsteinQuotient (N : ℕ) (p : ℝ) : ℝ :=
  sInf ((fun u : LatticeH1 N ↦
    ‖latticeH1EquivLp2 N u‖ ^ (p - 2) * dirichletEnergy u /
      ∑' x : Fin N → ℤ, |u x| ^ p) '' {u : LatticeH1 N | u ≠ 0})

theorem weinsteinQuotient_def (N : ℕ) (p : ℝ) :
    weinsteinQuotient N p =
      sInf ((fun u : LatticeH1 N ↦
        ‖latticeH1EquivLp2 N u‖ ^ (p - 2) * dirichletEnergy u /
          ∑' x : Fin N → ℤ, |u x| ^ p) '' {u : LatticeH1 N | u ≠ 0}) :=
  rfl

/-- Nonnegativity $0 \le J^{p, N}$ of Weinstein's quotient. -/
theorem weinsteinQuotient_nonneg (N : ℕ) (p : ℝ) : 0 ≤ weinsteinQuotient N p := by
  rw [weinsteinQuotient_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨u, _, rfl⟩
  exact div_nonneg
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (dirichletEnergy_nonneg u))
    (tsum_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)

end NonlinearityHypotheses

end Papers.arxiv_2507_01591
