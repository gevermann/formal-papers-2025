module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Finn Rudolph, "Choosing iteration maps for
   the parallel Pollard rho method", arXiv:2506.12844, https://arxiv.org/abs/2506.12844, DOI:
   https://doi.org/10.1007/s10623-026-01865-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.UniformOn

/-!
# Core Definitions for Parallel Pollard Rho Iteration Maps

This module defines the canonical mathematical objects studied in Finn Rudolph,
*Choosing iteration maps for the parallel Pollard rho method* (`arXiv:2506.12844v1`):

* `Papers.«arxiv-2506.12844».rhoLength`: orbit size
  $\rho(f, x) = \lvert\{f^j(x) : j \in \mathbb{N}\}\rvert$ of a self-map $f$ starting at $x$.
* `Papers.«arxiv-2506.12844».regularIndegreeFns`, `Papers.«arxiv-2506.12844».RegularIndegreeMap`:
  the set and subtype $\mathcal{F}_n^d$ of self-maps on $\mathbb{Z}/n\mathbb{Z}$ whose fiber sizes
  all lie in $\{0, d\}$.
* `Papers.«arxiv-2506.12844».MachineState`, `Papers.«arxiv-2506.12844».SampleSpace`,
  `Papers.«arxiv-2506.12844».probMeasure`, `Papers.«arxiv-2506.12844».stepCount`,
  `Papers.«arxiv-2506.12844».runningTime`, `Papers.«arxiv-2506.12844».minRunningTime`: the
  parallel product space
  $\Omega = \prod_{i=1}^M (\mathbb{Z}/n\mathbb{Z} \times \mathcal{F}_n^{d_i})$ with its uniform
  probability measure $P$ and step/running-time random variables $S_i$ and $X_i = \lambda_i S_i$.
* `Papers.«arxiv-2506.12844».effParam`, `Papers.«arxiv-2506.12844».brentPollardProb`,
  `Papers.«arxiv-2506.12844».rayleighDensity`, `Papers.«arxiv-2506.12844».intervalDomain`,
  `Papers.«arxiv-2506.12844».rayleighSumOn`, `Papers.«arxiv-2506.12844».rayleighIntegralOn`,
  `Papers.«arxiv-2506.12844».IsPiecewiseLinearOn`, `Papers.«arxiv-2506.12844».rayleighApproxTime`,
  `Papers.«arxiv-2506.12844».divisibleAtTop`: the effective parameter $q_i = n / (d_i - 1)$,
  Brent–Pollard collision-probability kernel, Rayleigh density $Q_q(s)$, sum/integral operators on
  $I(a, b)$, piecewise linear predicate, Rayleigh-approximated multi-sum $T_{d, \lambda}(n)$, and
  divisibility-constrained asymptotic filter as $n \to \infty$.
* `Papers.«arxiv-2506.12844».paramLcm`, `Papers.«arxiv-2506.12844».shiftedUnitGcdCount`,
  `Papers.«arxiv-2506.12844».avgRunningTimeFactor`: the parameter least common multiple
  $\ell = \mathrm{lcm}\{2k_i\}$, shifted unit greatest-common-divisor count $\psi(n, g)$, and
  prime-agnostic running-time factor $G(k_1, \dots, k_M)$.

## Main declarations

* `Papers.«arxiv-2506.12844».rhoLength`
* `Papers.«arxiv-2506.12844».regularIndegreeFns`, `Papers.«arxiv-2506.12844».RegularIndegreeMap`
* `Papers.«arxiv-2506.12844».MachineState`, `Papers.«arxiv-2506.12844».SampleSpace`,
  `Papers.«arxiv-2506.12844».probMeasure`
* `Papers.«arxiv-2506.12844».stepCount`, `Papers.«arxiv-2506.12844».runningTime`,
  `Papers.«arxiv-2506.12844».tupleMin`, `Papers.«arxiv-2506.12844».minRunningTime`
* `Papers.«arxiv-2506.12844».effParam`, `Papers.«arxiv-2506.12844».brentPollardProb`,
  `Papers.«arxiv-2506.12844».rayleighDensity`
* `Papers.«arxiv-2506.12844».intervalDomain`, `Papers.«arxiv-2506.12844».rayleighSumOn`,
  `Papers.«arxiv-2506.12844».rayleighIntegralOn`, `Papers.«arxiv-2506.12844».IsPiecewiseLinearOn`
* `Papers.«arxiv-2506.12844».rayleighApproxTime`, `Papers.«arxiv-2506.12844».divisibleAtTop`
* `Papers.«arxiv-2506.12844».paramLcm`, `Papers.«arxiv-2506.12844».shiftedUnitGcdCount`,
  `Papers.«arxiv-2506.12844».avgRunningTimeFactor`

## Source correspondence

* `rho-k-formula.tex` (`arXiv:2506.12844v1`):
  * Section 1.2 (`\rho(f, x)`, `\mathcal{F}_n^d`, `\Omega`): `rhoLength`,
    `regularIndegreeFns`, `RegularIndegreeMap`, `MachineState`, `SampleSpace`, `probMeasure`.
  * `\label{eq:def-grt}`: `paramLcm`, `avgRunningTimeFactor`.
  * `\label{eq:def-rand-var}`: `stepCount`, `runningTime`, `minRunningTime`.
  * `\label{eq:collision-probability}`: `effParam`, `brentPollardProb`.
  * `\label{eq:def-q}`: `rayleighDensity`.
  * `\label{eq:def-ryl-approximated}`: `rayleighApproxTime`.
  * Section 3 (`I(a, b)`, Lemma 1 setup): `intervalDomain`, `rayleighSumOn`,
    `rayleighIntegralOn`, `IsPiecewiseLinearOn`.
  * `\label{eq:def-psi}`: `shiftedUnitGcdCount`.

## Formalization notes

None in definitions; see `RandomMaps` and `RayleighApprox` for statement discrepancies regarding
$d_i = 1$, equation `(2.2)`, and Lemma `3(b)`.
-/

@[expose] public section

namespace Papers.arxiv_2506_12844

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### 1. Rho Length and Regular-Indegree Maps on `ZMod n` -/

/-- The rho length $\rho(f, x) = \lvert\{f^j(x) : j \in \mathbb{N}\}\rvert$ of a self-map $f$ at
an initial point $x$, counting distinct forward iterates including $f^0(x) = x$. -/
noncomputable def rhoLength {α : Type*} (f : α → α) (x : α) : ℕ :=
  Set.ncard (Set.range fun j : ℕ ↦ f^[j] x)

lemma rhoLength_def {α : Type*} (f : α → α) (x : α) :
    rhoLength f x = Set.ncard (Set.range fun j : ℕ ↦ f^[j] x) := rfl

/-- The family $\mathcal{F}_n^d$ of functions
$f : \mathbb{Z}/n\mathbb{Z} \to \mathbb{Z}/n\mathbb{Z}$ whose preimage fibers all have cardinality
$0$ or $d$. -/
def regularIndegreeFns (n d : ℕ) : Set (ZMod n → ZMod n) :=
  {f : ZMod n → ZMod n | ∀ x : ZMod n, Set.ncard (f ⁻¹' {x}) = 0 ∨ Set.ncard (f ⁻¹' {x}) = d}

@[simp]
lemma mem_regularIndegreeFns_iff {n d : ℕ} {f : ZMod n → ZMod n} :
    f ∈ regularIndegreeFns n d ↔
      ∀ x : ZMod n, Set.ncard (f ⁻¹' {x}) = 0 ∨ Set.ncard (f ⁻¹' {x}) = d :=
  Iff.rfl

/-- Type carrier for $\mathcal{F}_n^d$, consisting of self-maps on $\mathbb{Z}/n\mathbb{Z}$ with
all fiber cardinalities in $\{0, d\}$. -/
def RegularIndegreeMap (n d : ℕ) : Type :=
  {f : ZMod n → ZMod n // f ∈ regularIndegreeFns n d}

/-- Coercion of an element of $\mathcal{F}_n^d$ to its underlying self-map on
$\mathbb{Z}/n\mathbb{Z}$. -/
instance instCoeFunRegularIndegreeMap (n d : ℕ) :
    CoeFun (RegularIndegreeMap n d) (fun _ ↦ ZMod n → ZMod n) :=
  ⟨Subtype.val⟩

@[simp]
lemma RegularIndegreeMap.coe_mk {n d : ℕ} (f : ZMod n → ZMod n)
    (hf : f ∈ regularIndegreeFns n d) :
    ((⟨f, hf⟩ : RegularIndegreeMap n d) : ZMod n → ZMod n) = f := rfl

@[ext]
lemma RegularIndegreeMap.ext {n d : ℕ} {f g : RegularIndegreeMap n d}
    (h : ∀ x : ZMod n, f x = g x) : f = g :=
  Subtype.ext (funext h)

/-- Membership of the underlying function of a `RegularIndegreeMap n d` in
`regularIndegreeFns n d`. -/
lemma RegularIndegreeMap.mem_regularIndegreeFns {n d : ℕ} (f : RegularIndegreeMap n d) :
    (f : ZMod n → ZMod n) ∈ regularIndegreeFns n d :=
  f.2

/-- Finiteness of $\mathcal{F}_n^d$ for positive modulus $n$. -/
instance instFiniteRegularIndegreeMap (n d : ℕ) [NeZero n] : Finite (RegularIndegreeMap n d) :=
  Subtype.finite

/-! ### 2. Parallel Sample Space, Uniform Probability Measure, and Running Times -/

/-- State $(x_i, g_i) \in \mathbb{Z}/n\mathbb{Z} \times \mathcal{F}_n^d$ of a single Pollard rho
machine. -/
def MachineState (n d : ℕ) : Type :=
  ZMod n × RegularIndegreeMap n d

/-- Discrete measurable structure on a single machine's state space
$\mathbb{Z}/n\mathbb{Z} \times \mathcal{F}_n^d$. -/
instance instMeasurableSpaceMachineState (n d : ℕ) : MeasurableSpace (MachineState n d) := ⊤

/-- Singleton measurability for the discrete measurable space on `MachineState n d`. -/
instance instMeasurableSingletonClassMachineState (n d : ℕ) :
    MeasurableSingletonClass (MachineState n d) :=
  ⟨fun _ ↦ trivial⟩

/-- Finiteness of `MachineState n d` for positive modulus $n$. -/
instance instFiniteMachineState (n d : ℕ) [NeZero n] : Finite (MachineState n d) :=
  inferInstanceAs (Finite (ZMod n × RegularIndegreeMap n d))

/-- The $M$-machine product sample space
$\Omega = \prod_{i=1}^M (\mathbb{Z}/n\mathbb{Z} \times \mathcal{F}_n^{d_i})$. -/
def SampleSpace (M n : ℕ) (d : Fin M → ℕ) : Type :=
  ∀ i : Fin M, MachineState n (d i)

/-- Product measurable structure on $\Omega = \prod_{i=1}^M (\mathbb{Z}/n\mathbb{Z} \times
\mathcal{F}_n^{d_i})$. -/
instance instMeasurableSpaceSampleSpace (M n : ℕ) (d : Fin M → ℕ) :
    MeasurableSpace (SampleSpace M n d) :=
  MeasurableSpace.pi

/-- Singleton measurability on the product sample space $\Omega$. -/
instance instMeasurableSingletonClassSampleSpace (M n : ℕ) (d : Fin M → ℕ) :
    MeasurableSingletonClass (SampleSpace M n d) :=
  Pi.instMeasurableSingletonClass

/-- Finiteness of the parallel sample space $\Omega$ for positive modulus $n$. -/
instance instFiniteSampleSpace (M n : ℕ) (d : Fin M → ℕ) [NeZero n] :
    Finite (SampleSpace M n d) :=
  inferInstanceAs (Finite (∀ i : Fin M, MachineState n (d i)))

/-- The uniform probability measure $P$ on the parallel sample space $\Omega$. -/
noncomputable def probMeasure (M n : ℕ) (d : Fin M → ℕ) : Measure (SampleSpace M n d) :=
  ProbabilityTheory.uniformOn Set.univ

lemma probMeasure_def (M n : ℕ) (d : Fin M → ℕ) :
    probMeasure M n d = ProbabilityTheory.uniformOn Set.univ := rfl

/-- Step-count random variable $S_i(\omega) = \rho(g_i, x_i)$ of the $i$-th machine on $\Omega$. -/
noncomputable def stepCount {M n : ℕ} {d : Fin M → ℕ} (i : Fin M) (ω : SampleSpace M n d) : ℕ :=
  rhoLength ((ω i).2 : ZMod n → ZMod n) (ω i).1

@[simp]
lemma stepCount_apply {M n : ℕ} {d : Fin M → ℕ} (i : Fin M) (ω : SampleSpace M n d) :
    stepCount i ω = rhoLength ((ω i).2 : ZMod n → ZMod n) (ω i).1 := rfl

/-- Running-time random variable $X_i(\omega) = \lambda_i S_i(\omega)$ of the $i$-th machine. -/
noncomputable def runningTime {M n : ℕ} {d : Fin M → ℕ} (lam : Fin M → ℝ) (i : Fin M)
    (ω : SampleSpace M n d) : ℝ :=
  lam i * (stepCount i ω : ℝ)

@[simp]
lemma runningTime_apply {M n : ℕ} {d : Fin M → ℕ} (lam : Fin M → ℝ) (i : Fin M)
    (ω : SampleSpace M n d) :
    runningTime lam i ω = lam i * (stepCount i ω : ℝ) := rfl

/-- Minimum of an $M$-tuple of real numbers over `Fin M` (equal to `Finset.univ.inf'` whenever
$M \ge 1$). -/
noncomputable def tupleMin {M : ℕ} (x : Fin M → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin M)).Nonempty then Finset.univ.inf' h x else 0

@[simp]
lemma tupleMin_eq_inf' {M : ℕ} (h : (Finset.univ : Finset (Fin M)).Nonempty) (x : Fin M → ℝ) :
    tupleMin x = Finset.univ.inf' h x := by
  simp [tupleMin, h]

/-- Minimum running time $\min_{i=1}^M X_i(\omega)$ across all $M$ parallel machines. -/
noncomputable def minRunningTime {M n : ℕ} {d : Fin M → ℕ} (lam : Fin M → ℝ)
    (ω : SampleSpace M n d) : ℝ :=
  tupleMin (fun i ↦ runningTime lam i ω)

@[simp]
lemma minRunningTime_apply {M n : ℕ} {d : Fin M → ℕ} (lam : Fin M → ℝ)
    (ω : SampleSpace M n d) :
    minRunningTime lam ω = tupleMin (fun i ↦ runningTime lam i ω) := rfl

/-! ### 3. Rayleigh Density, Sum/Integral Operators, and Asymptotic Filter -/

/-- Effective scale parameter $q_i = n / (d_i - 1)$ associated to modulus $n$ and indegree $d_i$. -/
noncomputable def effParam (n d : ℕ) : ℝ :=
  (n : ℝ) / ((d : ℝ) - 1)

@[simp]
lemma effParam_apply (n d : ℕ) : effParam n d = (n : ℝ) / ((d : ℝ) - 1) := rfl

/-- The Brent–Pollard collision-probability kernel
$\frac{s}{q} \prod_{j=0}^{s-1} (1 - j / q)$ for $s \le q$ and $0$ for $s > q$. -/
noncomputable def brentPollardProb (q : ℝ) (s : ℕ) : ℝ :=
  if (s : ℝ) ≤ q then ((s : ℝ) / q) * ∏ j ∈ Finset.range s, (1 - (j : ℝ) / q) else 0

lemma brentPollardProb_def (q : ℝ) (s : ℕ) :
    brentPollardProb q s =
      if (s : ℝ) ≤ q then ((s : ℝ) / q) * ∏ j ∈ Finset.range s, (1 - (j : ℝ) / q) else 0 := rfl

/-- The Rayleigh density function $Q_q(s) = \frac{s}{q} e^{-s^2 / (2q)}$ with parameter
$\sqrt{q}$. -/
noncomputable def rayleighDensity (q s : ℝ) : ℝ :=
  (s / q) * Real.exp (-s ^ 2 / (2 * q))

lemma rayleighDensity_apply (q s : ℝ) :
    rayleighDensity q s = (s / q) * Real.exp (-s ^ 2 / (2 * q)) := rfl

@[simp]
lemma rayleighDensity_zero (q : ℝ) : rayleighDensity q 0 = 0 := by
  simp [rayleighDensity]

/-- Interval $I(a, b)$ equal to $[a, b]$ when $b \in \mathbb{N}$ is finite and $[a, \infty)$ when
$b = \infty$. -/
def intervalDomain (a : ℕ) (b : ℕ∞) : Set ℝ :=
  match b with
  | ⊤ => Set.Ici (a : ℝ)
  | (m : ℕ) => Set.Icc (a : ℝ) (m : ℝ)

@[simp]
lemma intervalDomain_top (a : ℕ) : intervalDomain a ⊤ = Set.Ici (a : ℝ) := rfl

@[simp]
lemma intervalDomain_coe (a m : ℕ) : intervalDomain a (m : ℕ∞) = Set.Icc (a : ℝ) (m : ℝ) := rfl

/-- Weighted discrete Rayleigh sum $\sum_{s=a}^b g(s) Q_q(s)$ over $a \le s \le b$ for
$b \in \mathbb{N} \cup \{\infty\}$. -/
noncomputable def rayleighSumOn (g : ℝ → ℝ) (q : ℝ) (a : ℕ) (b : ℕ∞) : ℝ :=
  match b with
  | ⊤ => ∑' k : ℕ, g ((a + k : ℕ) : ℝ) * rayleighDensity q ((a + k : ℕ) : ℝ)
  | (m : ℕ) => ∑ s ∈ Finset.Icc a m, g (s : ℝ) * rayleighDensity q (s : ℝ)

@[simp]
lemma rayleighSumOn_top (g : ℝ → ℝ) (q : ℝ) (a : ℕ) :
    rayleighSumOn g q a ⊤ =
      ∑' k : ℕ, g ((a + k : ℕ) : ℝ) * rayleighDensity q ((a + k : ℕ) : ℝ) := rfl

@[simp]
lemma rayleighSumOn_coe (g : ℝ → ℝ) (q : ℝ) (a m : ℕ) :
    rayleighSumOn g q a (m : ℕ∞) =
      ∑ s ∈ Finset.Icc a m, g (s : ℝ) * rayleighDensity q (s : ℝ) := rfl

/-- Weighted Rayleigh integral $\int_a^b g(s) Q_q(s)\,ds$ over $I(a, b)$ for
$b \in \mathbb{N} \cup \{\infty\}$. -/
noncomputable def rayleighIntegralOn (g : ℝ → ℝ) (q : ℝ) (a : ℕ) (b : ℕ∞) : ℝ :=
  ∫ s in intervalDomain a b, g s * rayleighDensity q s

lemma rayleighIntegralOn_def (g : ℝ → ℝ) (q : ℝ) (a : ℕ) (b : ℕ∞) :
    rayleighIntegralOn g q a b = ∫ s in intervalDomain a b, g s * rayleighDensity q s := rfl

/-- A real function $g$ is piecewise linear on $S \subseteq \mathbb{R}$ with at most finitely many
non-differentiable points when outside a finite exceptional set $F \subseteq \mathbb{R}$, $g$
locally agrees on $S$ with an affine map $y \mapsto m y + c$. -/
def IsPiecewiseLinearOn (S : Set ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ F : Finset ℝ, ∀ x ∈ S \ (F : Set ℝ), ∃ m c : ℝ, g =ᶠ[𝓝[S] x] fun y ↦ m * y + c

lemma isPiecewiseLinearOn_iff {S : Set ℝ} {g : ℝ → ℝ} :
    IsPiecewiseLinearOn S g ↔
      ∃ F : Finset ℝ, ∀ x ∈ S \ (F : Set ℝ), ∃ m c : ℝ, g =ᶠ[𝓝[S] x] fun y ↦ m * y + c :=
  Iff.rfl

/-- Rayleigh-approximated multi-sum
$T_{d_1, \dots, d_M, \lambda_1, \dots, \lambda_M}(n) = \sum_{s_1=0}^\infty Q_{q_1}(s_1) \cdots
\sum_{s_M=0}^\infty Q_{q_M}(s_M) \min_{i=1}^M (\lambda_i s_i)$. -/
noncomputable def rayleighApproxTime {M : ℕ} (d : Fin M → ℕ) (lam : Fin M → ℝ) (n : ℕ) : ℝ :=
  ∑' s : Fin M → ℕ,
    (∏ i : Fin M, rayleighDensity (effParam n (d i)) (s i : ℝ)) *
      tupleMin (fun i ↦ lam i * (s i : ℝ))

lemma rayleighApproxTime_def {M : ℕ} (d : Fin M → ℕ) (lam : Fin M → ℝ) (n : ℕ) :
    rayleighApproxTime d lam n =
      ∑' s : Fin M → ℕ,
        (∏ i : Fin M, rayleighDensity (effParam n (d i)) (s i : ℝ)) *
          tupleMin (fun i ↦ lam i * (s i : ℝ)) := rfl

/-- Asymptotic filter as $n \to \infty$ along positive natural numbers divisible by $d_1, \dots,
d_M$. -/
def divisibleAtTop {M : ℕ} (d : Fin M → ℕ) : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {n : ℕ | 1 ≤ n ∧ ∀ i : Fin M, d i ∣ n}

lemma divisibleAtTop_def {M : ℕ} (d : Fin M → ℕ) :
    divisibleAtTop d =
      Filter.atTop ⊓ Filter.principal {n : ℕ | 1 ≤ n ∧ ∀ i : Fin M, d i ∣ n} := rfl

/-! ### 4. Shifted Unit GCD Counts and Prime-Agnostic Running-Time Factor $G$ -/

/-- Least common multiple $\ell = \mathrm{lcm}\{2 k_i : 1 \le i \le M\}$ of the exponents
$2 k_1, \dots, 2 k_M$. -/
def paramLcm {M : ℕ} (k : Fin M → ℕ) : ℕ :=
  Finset.univ.lcm (fun i : Fin M ↦ 2 * k i)

lemma paramLcm_def {M : ℕ} (k : Fin M → ℕ) :
    paramLcm k = Finset.univ.lcm (fun i : Fin M ↦ 2 * k i) := rfl

/-- Count
$\psi(n, g) = \lvert\{x \in (\mathbb{Z}/n\mathbb{Z})^\times : \gcd(x - 1, n) = g\}\rvert$ of units
modulo $n$ whose shift by $1$ has greatest common divisor $g$ with $n$. -/
noncomputable def shiftedUnitGcdCount (n g : ℕ) : ℕ :=
  Set.ncard {u : (ZMod n)ˣ | ((u : ZMod n) - 1).val.gcd n = g}

lemma shiftedUnitGcdCount_def (n g : ℕ) :
    shiftedUnitGcdCount n g = Set.ncard {u : (ZMod n)ˣ | ((u : ZMod n) - 1).val.gcd n = g} := rfl

/-- Normalized expected running-time factor
$G(k_1, \dots, k_M) = \frac{1}{\varphi(\ell)} \sum_{d \in (\mathbb{Z}/\ell\mathbb{Z})^\times}
\bigl(\sum_{i=1}^M \frac{\gcd(d - 1, 2 k_i) - 1}{\log_2^2(2 k_i)}\bigr)^{-1/2}$ across residue
classes modulo $\ell = \mathrm{lcm}\{2 k_i\}$. -/
noncomputable def avgRunningTimeFactor {M : ℕ} (k : Fin M → ℕ) : ℝ :=
  (Nat.totient (paramLcm k) : ℝ)⁻¹ *
    ∑' d : (ZMod (paramLcm k))ˣ,
      (∑ i : Fin M,
        (((((d : ZMod (paramLcm k)) - 1).val.gcd (2 * k i) : ℝ) - 1) /
          (Real.logb 2 (2 * (k i : ℝ))) ^ 2)) ^ (-(1 / 2 : ℝ))

lemma avgRunningTimeFactor_def {M : ℕ} (k : Fin M → ℕ) :
    avgRunningTimeFactor k =
      (Nat.totient (paramLcm k) : ℝ)⁻¹ *
        ∑' d : (ZMod (paramLcm k))ˣ,
          (∑ i : Fin M,
            (((((d : ZMod (paramLcm k)) - 1).val.gcd (2 * k i) : ℝ) - 1) /
              (Real.logb 2 (2 * (k i : ℝ))) ^ 2)) ^ (-(1 / 2 : ℝ)) := rfl

end Papers.arxiv_2506_12844
