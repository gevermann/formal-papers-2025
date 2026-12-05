module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosto V. Mitov, Nikolay M. Yanev, "On a
   class of critical Markov branching processes with non-homogeneous Poisson immigration",
   arXiv:2501.02277 (v1), https://arxiv.org/abs/2501.02277v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02277.BranchingCore
public import Papers.arxiv_2501_02277.MarkovBranchingLaw
public import Papers.arxiv_2501_02277.MarkovBranchingPath
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.PointProcess.OccurrenceTime.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.GeneratingFunction

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Markov Branching Processes with Non-Homogeneous Poisson Immigration (MBPNPI)

This module formalizes Definition 2.1, the exact probability generating function representation,
and canonical process existence for Markov branching processes with
non-homogeneous Poisson immigration from Section 2 (and recalled in Section 4) of Kosto V. Mitov
and Nikolay M. Yanev, *On a class of critical Markov branching processes with non-homogeneous
Poisson immigration* (`arXiv:2501.02277v1`):

- The exponent integral $I(t; s) = \int_0^t r(t - u)(1 - g(F(u; s)))\,\mathrm{d}u$
  (`mbpnpiExponentI`) and p.g.f. $\Phi(t; s) = \exp(-I(t; s))$ (`mbpnpiPgf`).
- The non-homogeneous Poisson arrival intensity measure `poissonIntensity r` on
  $\mathbb{R}_{\ge 0}$ with density $r(u)$ with respect to `TauCeti.nnvolume`.
- Definition 2.1 (`MBPNPIProcess`): a stochastic process
  $Y(t) = \sum_{k=1}^{\nu(t)} \sum_{j=1}^{I_k} Z^{(k,j)}(t - S_k)$ driven by a Poisson random
  measure $N$ on $\mathbb{R}_{\ge 0}$ with intensity `poissonIntensity r`, jump counts
  $\nu(t) = N((0, t])$, arrival times $S_k$, i.i.d. immigrant batch sizes $I_k \sim \nu_I$, and
  mutually independent jointly measurable branching particle families $Z^{(k,j)}$ whose
  multi-time finite-dimensional distributions along every nondecreasing nonnegative time tuple
  $\tau : \mathrm{Fin}\,(n + 1) \to \mathbb{R}$ match `markovBranchingFddLaw μ ν_ξ τ` (with
  1-time marginal `markovBranchingLaw μ ν_ξ τ`).
- Theorem (`MBPNPIProcess.pgf_eq`): derives $\mathbf{E}[s^{Y(t)}] = \Phi(t; s)$
  for every $t \ge 0$ and $s \in [0, 1]$ from Poisson random measure independence, Fubini's
  theorem, and `IsPoissonRandomMeasure.laplaceFunctional_eq_expNeg`.
- Theorem (`exists_mbpnpiProcess`): explicit product-space construction of a canonical
  probability space and MBPNPI process under the standing hypotheses of the paper, realizing
  each particle family $Z^{(k,j)}$ via `ProbabilityTheory.continuousBranchingCount` on the
  Ulam–Harris path space `ProbabilityTheory.ContinuousBranchingSample` equipped with
  `ProbabilityTheory.continuousBranchingMeasure`.

## Main declarations

- `Papers.arxiv_2501_02277.mbpnpiExponentI`, `Papers.arxiv_2501_02277.mbpnpiPgf`: exponent
  integral $I(t; s)$ and p.g.f. $\Phi(t; s)$.
- `Papers.arxiv_2501_02277.poissonIntensity`: non-homogeneous arrival intensity on
  $\mathbb{R}_{\ge 0}$.
- `Papers.arxiv_2501_02277.MBPNPIProcess`: Definition 2.1 of an MBPNPI process.
- `Papers.arxiv_2501_02277.MBPNPIProcess.measurable`: measurability of $Y(t)$ for $t \ge 0$.
- `Papers.arxiv_2501_02277.MBPNPIProcess.pgf_eq`: exact p.g.f. formula.
- `Papers.arxiv_2501_02277.exists_mbpnpiProcess`: canonical Ulam–Harris path-space
  realization of an MBPNPI process.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.02277v1`, Sections 2 and 4):
- Section 2, Definition 2.1: `poissonIntensity`, `MBPNPIProcess`, `exists_mbpnpiProcess`.
- `\label{yanev}` and `\label{yanev12}`: `mbpnpiExponentI`, `mbpnpiPgf`, `MBPNPIProcess.pgf_eq`.
  For formalization notes on `\label{yanev}` and `\label{yanev12}`, see
  `## Formalization Notes` in `Papers/arxiv_2501_02277/README.md`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2501_02277

/-! ### 1. Exponent Integral $I(t; s)$ and MBPNPI Generating Function $\Phi(t; s)$ -/

/-- The exponent integral $I(t; s) = \int_0^t r(t - u)(1 - g(F(u; s)))\,\mathrm{d}u$ in the
p.g.f. representation of an MBPNPI process. -/
@[expose] noncomputable def mbpnpiExponentI (μ : ℝ) (ν_ξ ν_I : Measure ℕ) (r : ℝ → ℝ)
    (t s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, r (t - u) * (1 - immigrantPgf ν_I (branchingPgf μ ν_ξ u s))

/-- Definitional unfolding of `mbpnpiExponentI`. -/
lemma mbpnpiExponentI_def (μ : ℝ) (ν_ξ ν_I : Measure ℕ) (r : ℝ → ℝ) (t s : ℝ) :
    mbpnpiExponentI μ ν_ξ ν_I r t s =
      ∫ u in (0 : ℝ)..t, r (t - u) * (1 - immigrantPgf ν_I (branchingPgf μ ν_ξ u s)) := by rfl

/-- Evaluation lemma for `mbpnpiExponentI`. -/
@[simp, grind =]
lemma mbpnpiExponentI_apply (μ : ℝ) (ν_ξ ν_I : Measure ℕ) (r : ℝ → ℝ) (t s : ℝ) :
    mbpnpiExponentI μ ν_ξ ν_I r t s =
      ∫ u in (0 : ℝ)..t, r (t - u) * (1 - immigrantPgf ν_I (branchingPgf μ ν_ξ u s)) := by rfl

/-- Change of variables $u \mapsto t - u$ expressing
$I(t; s) = \int_0^t r(u)(1 - g(F(t - u; s)))\,\mathrm{d}u$. -/
lemma mbpnpiExponentI_eq_integral_sub (μ : ℝ) (ν_ξ ν_I : Measure ℕ) (r : ℝ → ℝ) (t s : ℝ) :
    mbpnpiExponentI μ ν_ξ ν_I r t s =
      ∫ u in (0 : ℝ)..t, r u * (1 - immigrantPgf ν_I (branchingPgf μ ν_ξ (t - u) s)) := by
  rw [mbpnpiExponentI_def]
  have h := intervalIntegral.integral_comp_sub_left
    (fun u ↦ r u * (1 - immigrantPgf ν_I (branchingPgf μ ν_ξ (t - u) s))) t (a := 0) (b := t)
  simpa only [sub_sub_cancel, sub_zero, sub_self] using h

/-- The probability generating function $\Phi(t; s) = \exp(-I(t; s))$ of a
Markov branching process with non-homogeneous Poisson immigration. -/
@[expose] noncomputable def mbpnpiPgf (μ : ℝ) (ν_ξ ν_I : Measure ℕ) (r : ℝ → ℝ)
    (t s : ℝ) : ℝ :=
  Real.exp (-mbpnpiExponentI μ ν_ξ ν_I r t s)

/-- Definitional unfolding of `mbpnpiPgf`. -/
lemma mbpnpiPgf_def (μ : ℝ) (ν_ξ ν_I : Measure ℕ) (r : ℝ → ℝ) (t s : ℝ) :
    mbpnpiPgf μ ν_ξ ν_I r t s = Real.exp (-mbpnpiExponentI μ ν_ξ ν_I r t s) := by rfl

/-- Evaluation lemma for `mbpnpiPgf`. -/
@[simp, grind =]
lemma mbpnpiPgf_apply (μ : ℝ) (ν_ξ ν_I : Measure ℕ) (r : ℝ → ℝ) (t s : ℝ) :
    mbpnpiPgf μ ν_ξ ν_I r t s = Real.exp (-mbpnpiExponentI μ ν_ξ ν_I r t s) := by rfl

/-- Normalization $\Phi(t; 1) = 1$ of the MBPNPI probability generating function. -/
lemma mbpnpiPgf_one_right (μ : ℝ) (ν_ξ ν_I : Measure ℕ) [IsProbabilityMeasure ν_I]
    (r : ℝ → ℝ) (t : ℝ) :
    mbpnpiPgf μ ν_ξ ν_I r t 1 = 1 := by
  simp [branchingPgf_one_right]

/-- Evaluation $\Phi(t; 0) = \exp(-I(t; 0))$ at $s = 0$. -/
lemma mbpnpiPgf_zero_right (μ : ℝ) (ν_ξ ν_I : Measure ℕ) (r : ℝ → ℝ) (t : ℝ) :
    mbpnpiPgf μ ν_ξ ν_I r t 0 = Real.exp (-mbpnpiExponentI μ ν_ξ ν_I r t 0) := by rfl

/-! ### 2. Intensity Measure, Definition 2.1 (`MBPNPIProcess`), and Measurability -/

/-- The non-homogeneous Poisson immigration intensity measure $\Lambda_r(\mathrm{d}u) =
r(u)\,\mathrm{d}u$ on $\mathbb{R}_{\ge 0}$, defined as `TauCeti.nnvolume.withDensity` for
$\mathrm{ENNReal.ofReal}(r(u))$. -/
noncomputable def poissonIntensity (r : ℝ → ℝ) : Measure ℝ≥0 :=
  TauCeti.nnvolume.withDensity fun u ↦ ENNReal.ofReal (r (u : ℝ))

/-- Definitional unfolding of `poissonIntensity`. -/
lemma poissonIntensity_def (r : ℝ → ℝ) :
    poissonIntensity r = TauCeti.nnvolume.withDensity fun u ↦ ENNReal.ofReal (r (u : ℝ)) := by
  rfl

/-- The Poisson immigration intensity assigns zero mass to $\{0\}$. -/
lemma poissonIntensity_singleton_zero (r : ℝ → ℝ) : poissonIntensity r {0} = 0 := by
  rw [poissonIntensity_def, withDensity_apply _ (measurableSet_singleton 0)]
  exact setLIntegral_measure_zero {0} _ (measure_singleton 0)

/-- A natural-number-valued stochastic process $Y(t)$ ($t \ge 0$) on a probability space
$(\Omega, P)$ is a Markov branching process with non-homogeneous Poisson immigration (MBPNPI)
with branching rate $\mu$, offspring law $\nu_\xi$, immigrant batch law $\nu_I$, and Poisson
immigration intensity $r$ if there exist:
- a Poisson random measure $N : \Omega \to \mathrm{Measure}\,\mathbb{R}_{\ge 0}$ with intensity
  `poissonIntensity r`, cumulative counts $\nu(t) = N((0, t])$, and arrival times $S_0 = 0$,
  $S_k = \tau_{k-1}(N)$ ($k \ge 1$),
- i.i.d. immigrant batch sizes $\{I_k\}_{k \ge 1}$ with law $\nu_I$, and
- branching particle processes $\{Z^{(k,j)}(\tau)\}_{\tau \ge 0}$ ($k, j \ge 1$), jointly
  measurable with respect to particle trajectory $\sigma$-algebras `mZ k j ≤ mΩ` and having
  multi-time finite-dimensional transition laws `markovBranchingFddLaw μ ν_ξ τ` along every
  nondecreasing nonnegative time tuple $\tau : \mathrm{Fin}\,(n + 1) \to \mathbb{R}$,

such that $N$, $\{I_k\}_{k \ge 1}$, and $\{Z^{(k,j)}\}_{k, j \ge 1}$ are mutually independent and
$$Y(t) = \sum_{k=1}^{\nu(t)} \sum_{j=1}^{I_k} Z^{(k,j)}(t - S_k), \qquad t \ge 0.$$ -/
def MBPNPIProcess {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (μ : ℝ)
    (ν_ξ ν_I : Measure ℕ) (r : ℝ → ℝ) (Y : ℝ → Ω → ℕ) : Prop :=
  ∃ (N : Ω → Measure ℝ≥0) (ν : ℝ → Ω → ℕ) (S : ℕ → Ω → ℝ)
    (I : ℕ → Ω → ℕ) (Z : ℕ → ℕ → ℝ → Ω → ℕ) (mZ : ℕ → ℕ → MeasurableSpace Ω),
    TauCeti.Probability.IsPoissonRandomMeasure P N (poissonIntensity r) ∧
    (∀ t ≥ (0 : ℝ), ∀ ω : Ω, ν t ω = ⌊(N ω (Ioc 0 t.toNNReal)).toNNReal⌋₊) ∧
    (∀ ω : Ω, S 0 ω = 0) ∧
    (∀ k ≥ 1, ∀ ω : Ω, S k ω = ((N ω).occurrenceTime (k - 1)).toReal) ∧
    (∀ t ≥ (0 : ℝ), ∀ ω : Ω,
      Y t ω = ∑ k ∈ Finset.Icc 1 (ν t ω), ∑ j ∈ Finset.Icc 1 (I k ω), Z k j (t - S k ω) ω) ∧
    (∀ k ≥ 1, Measurable (I k) ∧ ProbabilityTheory.HasLaw (I k) ν_I P) ∧
    (∀ k ≥ 1, ∀ j ≥ 1, mZ k j ≤ mΩ ∧
      @Measurable (ℝ × Ω) ℕ (@Prod.instMeasurableSpace ℝ Ω inferInstance (mZ k j)) inferInstance
        (Function.uncurry (Z k j)) ∧
      ∀ {n : ℕ} (τ : Fin (n + 1) → ℝ), 0 ≤ τ 0 → Monotone τ →
        ProbabilityTheory.HasLaw (fun ω (i : Fin (n + 1)) ↦ Z k j (τ i) ω)
          (markovBranchingFddLaw μ ν_ξ τ) P) ∧
    ProbabilityTheory.iIndep
      (fun o : Unit ⊕ (ℕ+ ⊕ (ℕ+ × ℕ+)) ↦ match o with
        | Sum.inl () => MeasurableSpace.comap N inferInstance
        | Sum.inr (Sum.inl k) => MeasurableSpace.comap (I k) inferInstance
        | Sum.inr (Sum.inr (k, j)) => mZ k j) P

/-- Definitional unfolding of `MBPNPIProcess`. -/
lemma mbpnpiProcess_def {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (μ : ℝ)
    (ν_ξ ν_I : Measure ℕ) (r : ℝ → ℝ) (Y : ℝ → Ω → ℕ) :
    MBPNPIProcess P μ ν_ξ ν_I r Y =
      ∃ (N : Ω → Measure ℝ≥0) (ν : ℝ → Ω → ℕ) (S : ℕ → Ω → ℝ)
        (I : ℕ → Ω → ℕ) (Z : ℕ → ℕ → ℝ → Ω → ℕ) (mZ : ℕ → ℕ → MeasurableSpace Ω),
        TauCeti.Probability.IsPoissonRandomMeasure P N (poissonIntensity r) ∧
        (∀ t ≥ (0 : ℝ), ∀ ω : Ω, ν t ω = ⌊(N ω (Ioc 0 t.toNNReal)).toNNReal⌋₊) ∧
        (∀ ω : Ω, S 0 ω = 0) ∧
        (∀ k ≥ 1, ∀ ω : Ω, S k ω = ((N ω).occurrenceTime (k - 1)).toReal) ∧
        (∀ t ≥ (0 : ℝ), ∀ ω : Ω,
          Y t ω = ∑ k ∈ Finset.Icc 1 (ν t ω), ∑ j ∈ Finset.Icc 1 (I k ω), Z k j (t - S k ω) ω) ∧
        (∀ k ≥ 1, Measurable (I k) ∧ ProbabilityTheory.HasLaw (I k) ν_I P) ∧
        (∀ k ≥ 1, ∀ j ≥ 1, mZ k j ≤ mΩ ∧
          @Measurable (ℝ × Ω) ℕ (@Prod.instMeasurableSpace ℝ Ω inferInstance (mZ k j))
            inferInstance (Function.uncurry (Z k j)) ∧
          ∀ {n : ℕ} (τ : Fin (n + 1) → ℝ), 0 ≤ τ 0 → Monotone τ →
            ProbabilityTheory.HasLaw (fun ω (i : Fin (n + 1)) ↦ Z k j (τ i) ω)
              (markovBranchingFddLaw μ ν_ξ τ) P) ∧
        ProbabilityTheory.iIndep
          (fun o : Unit ⊕ (ℕ+ ⊕ (ℕ+ × ℕ+)) ↦ match o with
            | Sum.inl () => MeasurableSpace.comap N inferInstance
            | Sum.inr (Sum.inl k) => MeasurableSpace.comap (I k) inferInstance
            | Sum.inr (Sum.inr (k, j)) => mZ k j) P := by rfl

/-- Characterization of `MBPNPIProcess`. -/
lemma mbpnpiProcess_iff {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (μ : ℝ)
    (ν_ξ ν_I : Measure ℕ) (r : ℝ → ℝ) (Y : ℝ → Ω → ℕ) :
    MBPNPIProcess P μ ν_ξ ν_I r Y ↔
      ∃ (N : Ω → Measure ℝ≥0) (ν : ℝ → Ω → ℕ) (S : ℕ → Ω → ℝ)
        (I : ℕ → Ω → ℕ) (Z : ℕ → ℕ → ℝ → Ω → ℕ) (mZ : ℕ → ℕ → MeasurableSpace Ω),
        TauCeti.Probability.IsPoissonRandomMeasure P N (poissonIntensity r) ∧
        (∀ t ≥ (0 : ℝ), ∀ ω : Ω, ν t ω = ⌊(N ω (Ioc 0 t.toNNReal)).toNNReal⌋₊) ∧
        (∀ ω : Ω, S 0 ω = 0) ∧
        (∀ k ≥ 1, ∀ ω : Ω, S k ω = ((N ω).occurrenceTime (k - 1)).toReal) ∧
        (∀ t ≥ (0 : ℝ), ∀ ω : Ω,
          Y t ω = ∑ k ∈ Finset.Icc 1 (ν t ω), ∑ j ∈ Finset.Icc 1 (I k ω), Z k j (t - S k ω) ω) ∧
        (∀ k ≥ 1, Measurable (I k) ∧ ProbabilityTheory.HasLaw (I k) ν_I P) ∧
        (∀ k ≥ 1, ∀ j ≥ 1, mZ k j ≤ mΩ ∧
          @Measurable (ℝ × Ω) ℕ (@Prod.instMeasurableSpace ℝ Ω inferInstance (mZ k j))
            inferInstance (Function.uncurry (Z k j)) ∧
          ∀ {n : ℕ} (τ : Fin (n + 1) → ℝ), 0 ≤ τ 0 → Monotone τ →
            ProbabilityTheory.HasLaw (fun ω (i : Fin (n + 1)) ↦ Z k j (τ i) ω)
              (markovBranchingFddLaw μ ν_ξ τ) P) ∧
        ProbabilityTheory.iIndep
          (fun o : Unit ⊕ (ℕ+ ⊕ (ℕ+ × ℕ+)) ↦ match o with
            | Sum.inl () => MeasurableSpace.comap N inferInstance
            | Sum.inr (Sum.inl k) => MeasurableSpace.comap (I k) inferInstance
            | Sum.inr (Sum.inr (k, j)) => mZ k j) P := Iff.rfl

private lemma measurable_nat_sum_Icc {α : Type*} [MeasurableSpace α]
    {n : α → ℕ} (hn : Measurable n) {f : ℕ → α → ℕ}
    (hf : ∀ k ≥ 1, Measurable (f k)) :
    Measurable (fun x ↦ ∑ k ∈ Finset.Icc 1 (n x), f k x) := by
  intro A hA
  rw [show (fun x ↦ ∑ k ∈ Finset.Icc 1 (n x), f k x) ⁻¹' A =
      ⋃ m : ℕ, (n ⁻¹' {m}) ∩ ((fun x ↦ ∑ k ∈ Finset.Icc 1 m, f k x) ⁻¹' A) by
    ext x; simp]
  refine MeasurableSet.iUnion fun m ↦ (hn (measurableSet_singleton m)).inter ?_
  exact (Finset.measurable_sum (Finset.Icc 1 m) fun k hk ↦ hf k (Finset.mem_Icc.mp hk).1) hA

private lemma measurable_prod_id_of_le {α β : Type*} [mα : MeasurableSpace α]
    {mβ mβ' : MeasurableSpace β} (hle : mβ ≤ mβ') :
    @Measurable (α × β) (α × β) (@Prod.instMeasurableSpace α β mα mβ')
      (@Prod.instMeasurableSpace α β mα mβ) id :=
  (@measurable_fst α β mα mβ').prodMk
    ((measurable_id'' hle).comp (@measurable_snd α β mα mβ'))

private lemma measurable_comp_fst_snd {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {g : β → γ} (hg : Measurable g) {f : α × γ → δ} (hf : Measurable f) :
    Measurable (fun p : α × β ↦ f (p.1, g p.2)) :=
  hf.comp (measurable_fst.prodMk (hg.comp measurable_snd))

private lemma measurable_const_pow_nat_sum {α : Type*} [MeasurableSpace α]
    {n : α → ℕ} (hn : Measurable n) {f : ℕ → α → ℕ}
    (hf : ∀ k ≥ 1, Measurable (f k)) (s : ℝ) :
    Measurable (fun x ↦ s ^ (∑ k ∈ Finset.Icc 1 (n x), f k x)) :=
  measurable_const.pow (measurable_nat_sum_Icc hn hf)

/-- Measurability of $Y(t)$ at every time $t \ge 0$ for an MBPNPI process. -/
theorem MBPNPIProcess.measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {μ : ℝ} {ν_ξ ν_I : Measure ℕ} {r : ℝ → ℝ} {Y : ℝ → Ω → ℕ}
    (hY : MBPNPIProcess P μ ν_ξ ν_I r Y) {t : ℝ} (ht : 0 ≤ t) : Measurable (Y t) := by
  obtain ⟨N, ν, S, I, Z, mZ, hN, hν, _, hS, hY_eq, hI, hZ, _⟩ := hY
  have hν_m : Measurable (ν t) := by
    rw [show ν t = fun ω ↦ ⌊(N ω (Ioc 0 t.toNNReal)).toNNReal⌋₊ from funext (hν t ht)]
    exact Nat.measurable_floor.comp
      ((Measure.measurable_coe measurableSet_Ioc).comp hN.measurable).ennreal_toNNReal
  have hS_m (k : ℕ) (hk : 1 ≤ k) : Measurable (S k) := by
    rw [show S k = fun ω ↦ ((N ω).occurrenceTime (k - 1)).toReal from funext (hS k hk)]
    exact ENNReal.measurable_toReal.comp
      ((Measure.measurable_occurrenceTime (k - 1)).comp hN.measurable)
  have hW_m (k : ℕ) (hk : 1 ≤ k) :
      Measurable (fun ω ↦ ∑ j ∈ Finset.Icc 1 (I k ω), Z k j (t - S k ω) ω) := by
    refine measurable_nat_sum_Icc (hI k hk).1 fun j hj ↦ ?_
    obtain ⟨hle, hZm, _⟩ := hZ k hk j hj
    have hZm' : Measurable (Function.uncurry (Z k j)) :=
      hZm.comp (measurable_prod_id_of_le hle)
    exact hZm'.comp ((measurable_const.sub (hS_m k hk)).prodMk measurable_id)
  rw [show Y t = fun ω ↦ ∑ k ∈ Finset.Icc 1 (ν t ω),
      ∑ j ∈ Finset.Icc 1 (I k ω), Z k j (t - S k ω) ω from funext (hY_eq t ht)]
  exact measurable_nat_sum_Icc hν_m hW_m

/-! ### 3. Derivation of Equation `\label{yanev}` (`MBPNPIProcess.pgf_eq`) -/

private lemma continuousOn_immigrantPgf_branchingPgf {μ : ℝ} (hμ : 0 < μ) {ν_ξ ν_I : Measure ℕ}
    {γ α : ℝ} {L l : ℝ → ℝ} (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ContinuousOn (fun τ ↦ immigrantPgf ν_I (branchingPgf μ ν_ξ τ s)) (Ici 0) := by
  have : IsProbabilityMeasure ν_I := himm.1
  rcases eq_or_lt_of_le hs1 with rfl | hlt
  · simp_rw [branchingPgf_one_right, immigrantPgf_one]; exact continuousOn_const
  · exact (continuousOn_immigrantPgf_Ico ν_I).comp
      (continuousOn_branchingPgf hμ hoff ⟨hs0, hs1⟩)
      fun _ hτ ↦ branchingPgf_mem_Ico hμ hoff hτ ⟨hs0, hlt⟩

private lemma intervalIntegrable_rate {r : ℝ → ℝ} (hloc : LocallyIntegrableOn r (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : IntervalIntegrable r volume 0 t :=
  ⟨((hloc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc).mono_set
    Ioc_subset_Icc_self, by simp [Ioc_eq_empty_of_le ht]⟩

private lemma intervalIntegrable_rate_mul_pgf {μ : ℝ} (hμ : 0 < μ) {ν_ξ ν_I : Measure ℕ}
    {γ α ρ : ℝ} {L l r : ℝ → ℝ} (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l) (hrate : IsAsymptoticPoissonRate r ρ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : s ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun u ↦ r u * immigrantPgf ν_I (branchingPgf μ ν_ξ (t - u) s))
      volume 0 t := by
  have : IsProbabilityMeasure ν_I := himm.1
  have hg_cont : ContinuousOn (fun u ↦ immigrantPgf ν_I (branchingPgf μ ν_ξ (t - u) s)) (Icc 0 t) :=
    (continuousOn_immigrantPgf_branchingPgf hμ hoff himm hs.1 hs.2).comp
      (continuousOn_const.sub continuousOn_id) fun _ hu ↦ sub_nonneg.mpr hu.2
  have hb : IntegrableOn (fun u ↦ immigrantPgf ν_I (branchingPgf μ ν_ξ (t - u) s) * r u)
      (Ioc 0 t) volume := by
    refine (intervalIntegrable_rate hrate.2.1 ht).1.bdd_mul (c := 1)
      ((hg_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
    have hF0 := branchingPgf_nonneg hμ hoff (sub_nonneg.mpr hu.2) hs.1 hs.2
    rw [Real.norm_eq_abs, abs_of_nonneg (immigrantPgf_nonneg ν_I hF0)]
    exact immigrantPgf_le_one ν_I hF0 (branchingPgf_le_one hμ hoff (sub_nonneg.mpr hu.2) hs.1 hs.2)
  exact IntervalIntegrable.congr_ae ⟨hb, by simp [Ioc_eq_empty_of_le ht]⟩
    (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

private lemma aestronglyMeasurable_of_rate {r : ℝ → ℝ} {ρ : ℝ}
    (hrate : IsAsymptoticPoissonRate r ρ) :
    AEStronglyMeasurable r (volume.restrict (Ici 0)) :=
  ((locallyIntegrableOn_iff_locallyIntegrable_restrict isClosed_Ici).mp
    hrate.2.1).aestronglyMeasurable

private lemma aemeasurable_rate_nnvolume {r : ℝ → ℝ} {ρ : ℝ}
    (hrate : IsAsymptoticPoissonRate r ρ) :
    AEMeasurable (fun u : ℝ≥0 ↦ ENNReal.ofReal (r (u : ℝ))) TauCeti.nnvolume := by
  have h1 := (aestronglyMeasurable_of_rate hrate).aemeasurable
  rw [← TauCeti.map_coe_nnvolume] at h1
  exact ENNReal.measurable_ofReal.comp_aemeasurable
    (h1.comp_aemeasurable NNReal.continuous_coe.measurable.aemeasurable)

private lemma ae_eq_mk_nnvolume {r : ℝ → ℝ} {ρ : ℝ} (hrate : IsAsymptoticPoissonRate r ρ) :
    (fun u : ℝ≥0 ↦ r (u : ℝ)) =ᵐ[TauCeti.nnvolume]
      fun u : ℝ≥0 ↦ (aestronglyMeasurable_of_rate hrate).mk r (u : ℝ) := by
  have hr_aesm := aestronglyMeasurable_of_rate hrate
  have h_ae : r =ᵐ[TauCeti.nnvolume.map ((↑) : ℝ≥0 → ℝ)] hr_aesm.mk r := by
    rw [TauCeti.map_coe_nnvolume]; exact hr_aesm.ae_eq_mk
  exact ae_of_ae_map NNReal.continuous_coe.aemeasurable h_ae

private lemma isLocallyFiniteMeasure_poissonIntensity {r : ℝ → ℝ} {ρ : ℝ}
    (hrate : IsAsymptoticPoissonRate r ρ) :
    IsLocallyFiniteMeasure (poissonIntensity r) := by
  have hr_aesm := aestronglyMeasurable_of_rate hrate
  let r' := hr_aesm.mk r
  have hr'_meas : Measurable r' := hr_aesm.stronglyMeasurable_mk.measurable
  have h_ae_nn := ae_eq_mk_nnvolume hrate
  refine ⟨fun x ↦ ⟨Iio (x + 1), isOpen_Iio.mem_nhds (lt_add_one x), ?_⟩⟩
  refine (measure_mono Iio_subset_Iic_self).trans_lt ?_
  rw [poissonIntensity_def, withDensity_apply _ measurableSet_Iic]
  have h_congr : ∫⁻ u in Iic (x + 1), ENNReal.ofReal (r (u : ℝ)) ∂TauCeti.nnvolume =
      ∫⁻ u in Iic (x + 1), ENNReal.ofReal (r' (u : ℝ)) ∂TauCeti.nnvolume :=
    lintegral_congr_ae (ae_restrict_of_ae (h_ae_nn.mono fun u hu ↦ congrArg ENNReal.ofReal hu))
  rw [h_congr, show (Iic (x + 1) : Set ℝ≥0) = ((↑) : ℝ≥0 → ℝ) ⁻¹' Iic ((x + 1 : ℝ≥0) : ℝ) by
      ext u; rfl,
    ← setLIntegral_map (μ := TauCeti.nnvolume) (g := ((↑) : ℝ≥0 → ℝ))
      (f := fun y ↦ ENNReal.ofReal (r' y)) measurableSet_Iic
      (ENNReal.measurable_ofReal.comp hr'_meas) NNReal.continuous_coe.measurable,
    TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Iic,
    show Iic ((x + 1 : ℝ≥0) : ℝ) ∩ Ici (0 : ℝ) = Icc (0 : ℝ) (x + 1 : ℝ≥0) by
      ext y; simp [and_comm]]
  have h_congr2 : ∫⁻ y in Icc (0 : ℝ) (x + 1 : ℝ≥0), ENNReal.ofReal (r' y) =
      ∫⁻ y in Ioc (0 : ℝ) (x + 1 : ℝ≥0), ENNReal.ofReal (r y) := by
    rw [← Measure.restrict_congr_set
      (Ioc_ae_eq_Icc (μ := volume) (a := 0) (b := ((x + 1 : ℝ≥0) : ℝ)))]
    exact lintegral_congr_ae
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)
        (hr_aesm.ae_eq_mk.mono fun y hy ↦ congrArg ENNReal.ofReal hy.symm))
  rw [h_congr2, ← ofReal_integral_eq_lintegral_ofReal
    (intervalIntegrable_rate hrate.2.1 (x + 1).coe_nonneg).1
    (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ hrate.2.2.1 y hy.1.le)]
  exact ENNReal.ofReal_lt_top

private lemma occurrenceTime_lt_top_iff_of_isIntegerValued (η : Measure ℝ≥0) [IsFiniteMeasure η]
    (hint : η.IsIntegerValued) (i : ℕ) :
    η.occurrenceTime i < ∞ ↔ i < ⌊(η univ).toNNReal⌋₊ := by
  obtain ⟨k, hk⟩ := hint.exists_eq_natCast MeasurableSet.univ (measure_lt_top η univ)
  have hk_floor : ⌊(η univ).toNNReal⌋₊ = k := by simp [hk]
  rw [hk_floor, lt_top_iff_ne_top, Ne, Measure.occurrenceTime_eq_top_iff, not_forall]
  constructor
  · rintro ⟨t, ht⟩
    have hle : (i + 1 : ℝ≥0∞) ≤ k := by
      rw [← hk]; exact (not_lt.mp ht).trans (measure_mono (subset_univ _))
    exact Nat.succ_le_iff.mp (by exact_mod_cast hle)
  · intro hik
    have hmono : Monotone fun n : ℕ ↦ Iic (n : ℝ≥0) :=
      fun _ _ hmn ↦ Iic_subset_Iic.mpr (by exact_mod_cast hmn)
    have hsup : ⨆ n : ℕ, η (Iic (n : ℝ≥0)) = η univ := by
      rw [← hmono.measure_iUnion]
      congr 1; ext x; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
      exact exists_nat_ge x
    have hlt : (i : ℝ≥0∞) < ⨆ n : ℕ, η (Iic (n : ℝ≥0)) := by rw [hsup, hk]; exact_mod_cast hik
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp hlt
    obtain ⟨m, hm⟩ := hint.exists_eq_natCast measurableSet_Iic (measure_lt_top η _)
    refine ⟨n, not_lt.mpr ?_⟩
    rw [hm] at hn ⊢
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hn : i < m)

private lemma eq_sum_range_dirac_occurrenceTime (η : Measure ℝ≥0) [IsFiniteMeasure η]
    (hint : η.IsIntegerValued) :
    η = ∑ i ∈ Finset.range ⌊(η univ).toNNReal⌋₊,
      Measure.dirac (η.occurrenceTime i).toNNReal := by
  let k := ⌊(η univ).toNNReal⌋₊
  refine Measure.ext_of_Iic η _ fun t ↦ ?_
  obtain ⟨m, hm⟩ := hint.exists_eq_natCast measurableSet_Iic (measure_lt_top η _)
  have hmk : m ≤ k := by
    obtain ⟨k₀, hk₀⟩ := hint.exists_eq_natCast MeasurableSet.univ (measure_lt_top η univ)
    have hk_eq : k = k₀ := by simp [k, hk₀]
    rw [hk_eq]
    have hle : (m : ℝ≥0∞) ≤ k₀ := by rw [← hm, ← hk₀]; exact measure_mono (subset_univ _)
    exact_mod_cast hle
  rw [hm, ← Measure.sum_coe_finset, Measure.sum_apply _ measurableSet_Iic, tsum_fintype,
    Finset.sum_coe_sort (Finset.range k)
      fun i ↦ Measure.dirac (η.occurrenceTime i).toNNReal (Iic t)]
  have hiff (i : ℕ) (hi : i ∈ Finset.range k) :
      Measure.dirac (η.occurrenceTime i).toNNReal (Iic t) = if i < m then 1 else 0 := by
    have hfin : η.occurrenceTime i < ∞ :=
      (occurrenceTime_lt_top_iff_of_isIntegerValued η hint i).mpr (Finset.mem_range.mp hi)
    rw [Measure.dirac_apply' _ measurableSet_Iic]
    have hle_iff : (η.occurrenceTime i).toNNReal ≤ t ↔ i < m := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin.ne, η.occurrenceTime_le_iff, hm]
      exact_mod_cast Nat.succ_le_iff
    by_cases him : i < m
    · simp [Set.indicator_of_mem (mem_Iic.mpr (hle_iff.mpr him)), him]
    · simp [Set.indicator_of_notMem (mt mem_Iic.mp (mt hle_iff.mp him)), him]
  rw [Finset.sum_congr rfl hiff, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_one]
  have hcard : ((Finset.range k).filter (· < m)).card = m := by
    rw [show (Finset.range k).filter (· < m) = Finset.range m by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range]
  rw [hcard]

private lemma measure_Iic_lt_top_of_isLocallyFinite (η : Measure ℝ≥0)
    [IsLocallyFiniteMeasure η] (t : ℝ≥0) : η (Iic t) < ∞ := by
  rw [show (Iic t : Set ℝ≥0) = Icc 0 t by ext x; simp]
  exact IsCompact.measure_lt_top isCompact_Icc

private lemma restrict_Ioc_eq_sum_dirac_occurrenceTime (η : Measure ℝ≥0)
    (hlf : IsLocallyFiniteMeasure η) (hint : η.IsIntegerValued) (h0 : η {0} = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    let n := ⌊(η (Ioc 0 t.toNNReal)).toNNReal⌋₊
    (∀ k ∈ Finset.Icc 1 n, (η.occurrenceTime (k - 1)).toReal ∈ Ioc (0 : ℝ) t) ∧
    η.restrict (Ioc 0 t.toNNReal) =
      ∑ k ∈ Finset.Icc 1 n, Measure.dirac ((η.occurrenceTime (k - 1)).toReal).toNNReal := by
  intro n
  have hIoc_eq : Ioc (0 : ℝ≥0) t.toNNReal = Iic t.toNNReal \ {0} := by
    ext x; simp [pos_iff_ne_zero, and_comm]
  have hmeas_eq : η (Ioc 0 t.toNNReal) = η (Iic t.toNNReal) := by
    rw [hIoc_eq, measure_sdiff_null h0]
  have hrest_eq : η.restrict (Ioc 0 t.toNNReal) = η.restrict (Iic t.toNNReal) := by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA, hIoc_eq,
      show A ∩ (Iic t.toNNReal \ {0}) = (A ∩ Iic t.toNNReal) \ {0} by ext x; simp; tauto,
      measure_sdiff_null h0]
  let μ := η.restrict (Iic t.toNNReal)
  have hfin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact @measure_Iic_lt_top_of_isLocallyFinite η hlf _⟩
  have hμ_int : μ.IsIntegerValued := hint.restrict
  have hμ_univ : ⌊(μ univ).toNNReal⌋₊ = n := by
    dsimp only [μ, n]; rw [Measure.restrict_apply_univ, hmeas_eq]
  have h_sum := eq_sum_range_dirac_occurrenceTime μ hμ_int
  rw [hμ_univ] at h_sum
  have h_mem (k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
      (η.occurrenceTime (k - 1)).toReal ∈ Ioc (0 : ℝ) t ∧
      μ.occurrenceTime (k - 1) = η.occurrenceTime (k - 1) := by
    have hk_range : k - 1 ∈ Finset.range n := Finset.mem_range.mpr (by
      have := Finset.mem_Icc.mp hk; omega)
    have hμ_lt : μ.occurrenceTime (k - 1) < ∞ :=
      (occurrenceTime_lt_top_iff_of_isIntegerValued μ hμ_int (k - 1)).mpr
        (by rw [hμ_univ]; exact Finset.mem_range.mp hk_range)
    rw [@Measure.occurrenceTime_restrict_Iic η hlf] at hμ_lt ⊢
    split_ifs at hμ_lt with hle
    · simp only [hle, ↓reduceIte]
      have hpos : (0 : ℝ≥0∞) < η.occurrenceTime (k - 1) := by
        by_contra hnot
        have hle0 : η.occurrenceTime (k - 1) ≤ (0 : ℝ≥0) := by simpa using not_lt.mp hnot
        rw [η.occurrenceTime_le_iff] at hle0
        have h0_eq : η (Iic 0) = 0 := by
          rwa [show (Iic (0 : ℝ≥0)) = {0} from ext fun _ ↦ by simp]
        rw [h0_eq] at hle0
        exact absurd hle0 (by simp)
      have hlt_top : η.occurrenceTime (k - 1) < ∞ := hle.trans_lt ENNReal.coe_lt_top
      have htoReal_pos : 0 < (η.occurrenceTime (k - 1)).toReal :=
        ENNReal.toReal_pos hpos.ne' hlt_top.ne
      have htoReal_le : (η.occurrenceTime (k - 1)).toReal ≤ t := by
        have h1 : (η.occurrenceTime (k - 1)).toReal ≤ (t.toNNReal : ℝ) := by
          exact_mod_cast ENNReal.toReal_mono ENNReal.coe_ne_top hle
        rwa [Real.coe_toNNReal t ht] at h1
      exact ⟨⟨htoReal_pos, htoReal_le⟩, by simp⟩
    · simp at hμ_lt
  refine ⟨fun k hk ↦ (h_mem k hk).1, ?_⟩
  rw [hrest_eq]; change μ = _; rw [h_sum]
  rw [show Finset.Icc 1 n = Finset.image (· + 1) (Finset.range n) by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
    · intro ⟨h1, hn⟩; exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega]
  rw [Finset.sum_image (fun a _ b _ h ↦ Nat.succ_injective h)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hk_mem : i + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by
    simpa [Nat.succ_le_iff] using Finset.mem_range.mp hi⟩
  obtain ⟨_, hocc⟩ := h_mem (i + 1) hk_mem
  simp only [Nat.succ_sub_one] at hocc ⊢
  rw [hocc]
  congr 1
  ext
  rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
  rfl

private lemma iIndep_disjoint_blocks {Ω ι ι' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ι → MeasurableSpace Ω} (hm : ∀ i, m i ≤ ‹MeasurableSpace Ω›)
    (h_ind : ProbabilityTheory.iIndep m P) {S : ι' → Set ι}
    (hS : Pairwise fun a b ↦ Disjoint (S a) (S b)) :
    ProbabilityTheory.iIndep (fun k : ι' ↦ ⨆ i ∈ S k, m i) P := by
  classical
  rw [ProbabilityTheory.iIndep_iff]
  intro K f hf
  induction K using Finset.induction_on with
  | empty => simp
  | @insert a K' ha ih =>
    have hf' : ∀ k ∈ K', MeasurableSet[⨆ i ∈ S k, m i] (f k) := fun k hk ↦
      hf k (Finset.mem_insert_of_mem hk)
    rw [Finset.set_biInter_insert, Finset.prod_insert ha, ← ih hf']
    have hdisj : Disjoint (S a) (⋃ k ∈ K', S k) := by
      rw [Set.disjoint_iUnion_right]
      intro k; rw [Set.disjoint_iUnion_right]; intro hk
      exact hS (fun heq ↦ ha (heq ▸ hk))
    have hind := ProbabilityTheory.indep_iSup_of_disjoint hm h_ind hdisj
    have hfa : MeasurableSet[⨆ i ∈ S a, m i] (f a) := hf a (Finset.mem_insert_self a K')
    have hfK : MeasurableSet[⨆ i ∈ (⋃ k ∈ K', S k), m i] (⋂ k ∈ K', f k) := by
      refine MeasurableSet.biInter K'.countable_toSet fun k hk ↦ ?_
      have hle : (⨆ i ∈ S k, m i) ≤ ⨆ i ∈ (⋃ k' ∈ K', S k'), m i :=
        iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Set.mem_biUnion hk hi) le_rfl
      exact hle _ (hf' k hk)
    exact ((ProbabilityTheory.indep_iff_forall_indepSet P).mp hind _ _ hfa hfK).measure_inter_eq_mul

private lemma hasLaw_single_of_hasLaw_markovBranchingFddLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : ℝ} {ν_ξ : Measure ℕ} {Z : ℝ → Ω → ℕ}
    (hZ : ∀ {n : ℕ} (τ : Fin (n + 1) → ℝ), 0 ≤ τ 0 → Monotone τ →
      ProbabilityTheory.HasLaw (fun ω (i : Fin (n + 1)) ↦ Z (τ i) ω)
        (markovBranchingFddLaw μ ν_ξ τ) P)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ProbabilityTheory.HasLaw (Z τ) (markovBranchingLaw μ ν_ξ τ) P := by
  let τ' : Fin 1 → ℝ := fun _ ↦ τ
  have h_fdd : ProbabilityTheory.HasLaw (fun ω (i : Fin 1) ↦ Z (τ' i) ω)
      (markovBranchingFddLaw μ ν_ξ τ') P := hZ τ' hτ monotone_const
  have h_proj : ProbabilityTheory.HasLaw (fun x : Fin 1 → ℕ ↦ x 0)
      (markovBranchingLaw μ ν_ξ τ) (markovBranchingFddLaw μ ν_ξ τ') := by
    refine ⟨(measurable_pi_apply 0).aemeasurable, Measure.ext_iff_singleton.mpr fun k ↦ ?_⟩
    rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton k)]
    have hpre : (fun x : Fin 1 → ℕ ↦ x 0) ⁻¹' {k} = {(fun _ : Fin 1 ↦ k)} := by
      ext x; simp [funext_iff, Fin.forall_fin_one]
    rw [hpre, markovBranchingFddLaw_singleton, Fin.prod_univ_zero, mul_one]
  exact h_proj.comp h_fdd

private lemma cluster_pgf_eq {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ γ : ℝ} {ν_ξ ν_I : Measure ℕ} [IsProbabilityMeasure ν_I]
    {L : ℝ → ℝ} (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    {I : ℕ → Ω → ℕ} {Z : ℕ → ℕ → ℝ → Ω → ℕ} {mZ : ℕ → ℕ → MeasurableSpace Ω}
    (hI : ∀ k ≥ 1, Measurable (I k) ∧ ProbabilityTheory.HasLaw (I k) ν_I P)
    (hZ : ∀ k ≥ 1, ∀ j ≥ 1, mZ k j ≤ mΩ ∧
      @Measurable (ℝ × Ω) ℕ (@Prod.instMeasurableSpace ℝ Ω inferInstance (mZ k j)) inferInstance
        (Function.uncurry (Z k j)) ∧
      ∀ {n : ℕ} (τ : Fin (n + 1) → ℝ), 0 ≤ τ 0 → Monotone τ →
        ProbabilityTheory.HasLaw (fun ω (i : Fin (n + 1)) ↦ Z k j (τ i) ω)
          (markovBranchingFddLaw μ ν_ξ τ) P)
    {k : ℕ}
    (h_ind : ProbabilityTheory.iIndep
      (fun o : Option ℕ+ ↦ match o with
        | none => MeasurableSpace.comap (I k) inferInstance
        | some j => mZ k j) P)
    (hk : 1 ≤ k) {τ s : ℝ} (hτ : 0 ≤ τ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, s ^ (∑ j ∈ Finset.Icc 1 (I k ω), Z k j τ ω) ∂P =
      immigrantPgf ν_I (branchingPgf μ ν_ξ τ s) := by
  have hmI : Measurable (I k) := (hI k hk).1
  have hlawI : ProbabilityTheory.HasLaw (I k) ν_I P := (hI k hk).2
  have hmZ (j : ℕ+) : Measurable (Z k j τ) := by
    obtain ⟨hle, hZm, _⟩ := hZ k hk j j.2
    exact (hZm.comp (measurable_const.prodMk measurable_id)).mono hle le_rfl
  have hmZ_sub (j : ℕ+) : Measurable[mZ k j] (Z k j τ) := by
    obtain ⟨_, hZm, _⟩ := hZ k hk j j.2
    exact @Measurable.comp Ω (ℝ × Ω) ℕ (mZ k j) _ inferInstance
      (Function.uncurry (Z k j)) (fun ω ↦ (τ, ω)) hZm (measurable_const.prodMk measurable_id)
  have hW_meas : Measurable (fun ω ↦ ∑ j ∈ Finset.Icc 1 (I k ω), Z k j τ ω) :=
    measurable_nat_sum_Icc hmI fun j hj ↦ hmZ ⟨j, hj⟩
  have hint_s : Integrable (fun ω ↦ s ^ (∑ j ∈ Finset.Icc 1 (I k ω), Z k j τ ω)) P :=
    TauCeti.Probability.integrable_pow_of_abs_le_one hW_meas.aemeasurable
      (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)
  have h_ind_fun : ProbabilityTheory.iIndepFun (β := fun _ : Option ℕ+ ↦ ℕ)
      (fun o ↦ match o with | none => I k | some j => Z k j τ) P := by
    refine ProbabilityTheory.iIndep_of_iIndep_of_le h_ind fun o ↦ ?_
    cases o with
    | none => exact le_rfl
    | some j => exact (hmZ_sub j).comap_le
  have h_fiber (m : ℕ) :
      ∫ ω in I k ⁻¹' {m}, s ^ (∑ j ∈ Finset.Icc 1 (I k ω), Z k j τ ω) ∂P =
        ν_I.real {m} * (branchingPgf μ ν_ξ τ s) ^ m := by
    have h_on : (fun ω ↦ s ^ (∑ j ∈ Finset.Icc 1 (I k ω), Z k j τ ω)) =ᵐ[P.restrict (I k ⁻¹' {m})]
        fun ω ↦ s ^ (∑ j ∈ Finset.Icc 1 m, Z k j τ ω) := by
      filter_upwards [ae_restrict_mem (hmI (measurableSet_singleton m))] with ω hω
      have hm' : I k ω = m := hω; rw [hm']
    let ind : Ω → ℝ := (I k ⁻¹' {m}).indicator (fun _ ↦ (1 : ℝ))
    have h_ind_eq : ∫ ω in I k ⁻¹' {m}, s ^ (∑ j ∈ Finset.Icc 1 m, Z k j τ ω) ∂P =
        ∫ ω, ind ω * s ^ (∑ j ∈ Finset.Icc 1 m, Z k j τ ω) ∂P := by
      rw [← integral_indicator (hmI (measurableSet_singleton m))]
      congr 1; ext ω; by_cases hω : ω ∈ I k ⁻¹' {m} <;> simp [ind, hω]
    let fac : Option (Finset.Icc 1 m) → Ω → ℝ
      | none => ind | some j => fun ω ↦ s ^ (Z k j.1 τ ω)
    have h_fac_indep : ProbabilityTheory.iIndepFun fac P := by
      let g_opt : (o : Option ℕ+) → ℕ → ℝ
        | none => fun n ↦ ({m} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) n
        | some _ => fun n ↦ s ^ n
      let emb : Option (Finset.Icc 1 m) → Option ℕ+ :=
        Option.map fun j ↦ ⟨j.1, (Finset.mem_Icc.mp j.2).1⟩
      have hemb : Function.Injective emb := by
        refine Option.map_injective fun a b hab ↦ Subtype.ext ?_
        exact congrArg PNat.val hab
      convert (h_ind_fun.comp g_opt fun _ ↦ measurable_from_top).precomp hemb using 1
      ext o ω; cases o with
      | none =>
        dsimp only [fac, g_opt, ind, emb, Option.map]
        by_cases h : I k ω = m <;> simp [h]
      | some j => rfl
    have h_fac_meas (o : Option (Finset.Icc 1 m)) : AEStronglyMeasurable (fac o) P := by
      cases o with
      | none =>
        exact (measurable_const.indicator
          (hmI (measurableSet_singleton m))).aestronglyMeasurable
      | some j => exact ((hmZ ⟨j.1, (Finset.mem_Icc.mp j.2).1⟩).const_pow s).aestronglyMeasurable
    have h_prod_eq : (fun ω ↦ ind ω * s ^ (∑ j ∈ Finset.Icc 1 m, Z k j τ ω)) =
        fun ω ↦ ∏ o : Option (Finset.Icc 1 m), fac o ω := by
      ext ω
      rw [Fintype.prod_option, Finset.prod_pow_eq_pow_sum]
      congr 2
      exact (Finset.sum_coe_sort (Finset.Icc 1 m) (fun j ↦ Z k j τ ω)).symm
    rw [integral_congr_ae h_on, h_ind_eq, h_prod_eq,
      ProbabilityTheory.iIndepFun.integral_fun_prod_eq_prod_integral h_fac_indep h_fac_meas,
      Fintype.prod_option]
    have h_none : ∫ ω, fac none ω ∂P = ν_I.real {m} := by
      dsimp only [fac, ind]
      rw [integral_indicator (hmI (measurableSet_singleton m)), setIntegral_const,
        Measure.real_def, ← Measure.map_apply hmI (measurableSet_singleton m), hlawI.map_eq,
        ← Measure.real_def, smul_eq_mul, mul_one]
    have h_some : ∏ j : Finset.Icc 1 m, ∫ ω, fac (some j) ω ∂P = (branchingPgf μ ν_ξ τ s) ^ m := by
      have h_each (j : Finset.Icc 1 m) : ∫ ω, fac (some j) ω ∂P = branchingPgf μ ν_ξ τ s := by
        dsimp only [fac]
        rw [← TauCeti.Probability.pgf_def]
        have hlawZ := hasLaw_single_of_hasLaw_markovBranchingFddLaw
          (hZ k hk j.1 (Finset.mem_Icc.mp j.2).1).2.2 hτ
        rw [TauCeti.Probability.HasLaw.pgf_eq hlawZ s]
        exact pgf_markovBranchingLaw hμ hoff hτ hs
      simp_rw [h_each, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Nat.card_Icc,
        Nat.add_sub_cancel]
    rw [h_none, h_some]
  have huniv : (⋃ m : ℕ, I k ⁻¹' {m}) = Set.univ := by ext ω; simp
  have h_sum := hasSum_integral_iUnion (fun m ↦ hmI (measurableSet_singleton m))
    (fun _ _ hij ↦ Disjoint.preimage (I k) (Set.disjoint_singleton.mpr hij))
    (huniv ▸ integrableOn_univ.mpr hint_s)
  rw [huniv, setIntegral_univ] at h_sum
  simp_rw [h_fiber] at h_sum
  have hF01 : branchingPgf μ ν_ξ τ s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨branchingPgf_nonneg hμ hoff hτ hs.1 hs.2, branchingPgf_le_one hμ hoff hτ hs.1 hs.2⟩
  have h_pgf := TauCeti.Probability.hasSum_pgf ν_I (abs_le.mpr ⟨by linarith [hF01.1], hF01.2⟩)
  rw [← immigrantPgf_def] at h_pgf
  exact h_sum.unique h_pgf

private lemma measurable_cluster_prod {Ω : Type*} [MeasurableSpace Ω]
    {ν_m : Measure ℝ≥0 → ℕ} {S_m : ℕ → Measure ℝ≥0 → ℝ}
    (hν_m : Measurable ν_m) (hS_m : ∀ k, Measurable (S_m k))
    {I : ℕ → Ω → ℕ} {Z : ℕ → ℕ → ℝ → Ω → ℕ}
    (hI : ∀ k ≥ 1, Measurable (I k))
    (hZ : ∀ k ≥ 1, ∀ j ≥ 1, Measurable (Function.uncurry (Z k j)))
    (t s : ℝ) :
    Measurable (fun p : Measure ℝ≥0 × Ω ↦
      ∏ k ∈ Finset.Icc 1 (ν_m p.1),
        s ^ (∑ j ∈ Finset.Icc 1 (I k p.2), Z k j (t - S_m k p.1) p.2)) := by
  have hZ_p (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : 1 ≤ j) :
      Measurable (fun p : Measure ℝ≥0 × Ω ↦ Z k j (t - S_m k p.1) p.2) :=
    (hZ k hk j hj).comp
      ((measurable_const.sub ((hS_m k).comp measurable_fst)).prodMk measurable_snd)
  have hfac (k : ℕ) (hk : 1 ≤ k) :
      Measurable (fun p : Measure ℝ≥0 × Ω ↦
        s ^ (∑ j ∈ Finset.Icc 1 (I k p.2), Z k j (t - S_m k p.1) p.2)) :=
    measurable_const.pow (measurable_nat_sum_Icc ((hI k hk).comp measurable_snd) (hZ_p k hk))
  intro A hA
  rw [show (fun p : Measure ℝ≥0 × Ω ↦
      ∏ k ∈ Finset.Icc 1 (ν_m p.1),
        s ^ (∑ j ∈ Finset.Icc 1 (I k p.2), Z k j (t - S_m k p.1) p.2)) ⁻¹' A =
      ⋃ n : ℕ, ((fun p : Measure ℝ≥0 × Ω ↦ ν_m p.1) ⁻¹' {n}) ∩
        ((fun p : Measure ℝ≥0 × Ω ↦ ∏ k ∈ Finset.Icc 1 n,
          s ^ (∑ j ∈ Finset.Icc 1 (I k p.2), Z k j (t - S_m k p.1) p.2)) ⁻¹' A) by
    ext p; simp]
  refine MeasurableSet.iUnion fun n ↦
    ((hν_m.comp measurable_fst) (measurableSet_singleton n)).inter ?_
  exact (Finset.measurable_prod (Finset.Icc 1 n) fun k hk ↦
    hfac k (Finset.mem_Icc.mp hk).1) hA

private lemma pgf_fubini_of_indep {Ω Ω' : Type*} [MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Measure ℝ≥0) (M : Ω → Ω')
    (hN : Measurable N) (hM : Measurable M)
    (h_ind : ProbabilityTheory.Indep (MeasurableSpace.comap N inferInstance)
      (MeasurableSpace.comap M mΩ') P)
    (ν_m : Measure ℝ≥0 → ℕ) (S_m : ℕ → Measure ℝ≥0 → ℝ)
    (hν_m : Measurable ν_m) (hS_m : ∀ k, Measurable (S_m k))
    (I' : ℕ → Ω' → ℕ) (Z' : ℕ → ℕ → ℝ → Ω' → ℕ)
    (hI' : ∀ k ≥ 1, Measurable (I' k))
    (hZ' : ∀ k ≥ 1, ∀ j ≥ 1, Measurable (Function.uncurry (Z' k j)))
    (t s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (∫ ω, (∏ k ∈ Finset.Icc 1 (ν_m (N ω)),
        s ^ (∑ j ∈ Finset.Icc 1 (I' k (M ω)), Z' k j (t - S_m k (N ω)) (M ω))) ∂P =
      ∫ ω, (∫ ω', (∏ k ∈ Finset.Icc 1 (ν_m (N ω)),
        s ^ (∑ j ∈ Finset.Icc 1 (I' k (M ω')), Z' k j (t - S_m k (N ω)) (M ω'))) ∂P) ∂P) ∧
    AEStronglyMeasurable (fun ω ↦ ∫ ω', (∏ k ∈ Finset.Icc 1 (ν_m (N ω)),
      s ^ (∑ j ∈ Finset.Icc 1 (I' k (M ω')), Z' k j (t - S_m k (N ω)) (M ω'))) ∂P) P := by
  let Φ' : Measure ℝ≥0 × Ω' → ℝ := fun p ↦
    ∏ k ∈ Finset.Icc 1 (ν_m p.1),
      s ^ (∑ j ∈ Finset.Icc 1 (I' k p.2), Z' k j (t - S_m k p.1) p.2)
  have hΦ_meas : Measurable Φ' := measurable_cluster_prod hν_m hS_m hI' hZ' t s
  have hΦ_bnd : ∀ p : Measure ℝ≥0 × Ω', ‖Φ' p‖ ≤ 1 := fun p ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hs.1 _)]
    exact Finset.prod_le_one₀ (fun _ _ ↦ pow_nonneg hs.1 _)
      fun _ _ ↦ pow_le_one₀ hs.1 hs.2
  have h_ind_fun : ProbabilityTheory.IndepFun N M P := h_ind
  let P_N : Measure (Measure ℝ≥0) := P.map N
  let P_M : Measure Ω' := P.map M
  have hP_N : IsProbabilityMeasure P_N :=
    (Measure.isProbabilityMeasure_map_iff hN.aemeasurable).mpr inferInstance
  have hP_M : IsProbabilityMeasure P_M :=
    (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).mpr inferInstance
  have h_prod : P.map (fun ω ↦ (N ω, M ω)) = P_N.prod P_M :=
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hN.aemeasurable
      hM.aemeasurable).mp h_ind_fun
  have h_int_prod : Integrable Φ' (P_N.prod P_M) :=
    Integrable.of_bound hΦ_meas.aestronglyMeasurable 1 (ae_of_all _ hΦ_bnd)
  have h_eq_fn : (fun η : Measure ℝ≥0 ↦ ∫ ω' : Ω, Φ' (η, M ω') ∂P) =
      fun η : Measure ℝ≥0 ↦ ∫ m : Ω', Φ' (η, m) ∂P_M := by
    ext η
    have hΦη : Measurable (fun m : Ω' ↦ Φ' (η, m)) :=
      hΦ_meas.comp (measurable_const.prodMk measurable_id)
    exact (integral_map hM.aemeasurable hΦη.aestronglyMeasurable).symm
  have h_aem_N : AEStronglyMeasurable (fun η : Measure ℝ≥0 ↦ ∫ ω' : Ω, Φ' (η, M ω') ∂P) P_N := by
    rw [h_eq_fn]
    exact h_int_prod.integral_prod_left.aestronglyMeasurable
  have h_lhs_map : ∫ ω, Φ' (N ω, M ω) ∂P = ∫ η, (∫ ω', Φ' (η, M ω') ∂P) ∂P_N := by
    rw [← integral_map (hN.prodMk hM).aemeasurable hΦ_meas.aestronglyMeasurable,
      h_prod, integral_prod Φ' h_int_prod, h_eq_fn]
  have h_rhs_map : ∫ ω, (∫ ω', Φ' (N ω, M ω') ∂P) ∂P =
      ∫ η, (∫ ω', Φ' (η, M ω') ∂P) ∂P_N :=
    (integral_map hN.aemeasurable h_aem_N).symm
  exact ⟨h_lhs_map.trans h_rhs_map.symm, h_aem_N.comp_aemeasurable hN.aemeasurable⟩

/-- Equation of `arXiv:2501.02277v1`: the probability generating function
$\Phi(t; s) = \mathbf{E}[s^{Y(t)}]$ of an MBPNPI process $Y(t)$ equals
$\exp\left(-\int_0^t r(t - u)(1 - g(F(u; s)))\,\mathrm{d}u\right)$ for all $t \ge 0$ and
$s \in [0, 1]$. -/
theorem MBPNPIProcess.pgf_eq {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ γ α ρ : ℝ} {ν_ξ ν_I : Measure ℕ} {L l r : ℝ → ℝ}
    {Y : ℝ → Ω → ℕ} (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l) (hrate : IsAsymptoticPoissonRate r ρ)
    (hY : MBPNPIProcess P μ ν_ξ ν_I r Y) {t s : ℝ} (ht : 0 ≤ t) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.Probability.pgf (Y t) P s = mbpnpiPgf μ ν_ξ ν_I r t s := by
  have : IsProbabilityMeasure ν_I := himm.1
  have : IsLocallyFiniteMeasure (poissonIntensity r) :=
    isLocallyFiniteMeasure_poissonIntensity hrate
  obtain ⟨N, ν, S, I, Z, mZ, hN, hν, hS0, hS, hY_eq, hI, hZ, h_ind⟩ := hY
  let mBase : Unit ⊕ (ℕ+ ⊕ (ℕ+ × ℕ+)) → MeasurableSpace Ω := fun o ↦ match o with
    | Sum.inl () => MeasurableSpace.comap N inferInstance
    | Sum.inr (Sum.inl k) => MeasurableSpace.comap (I k) inferInstance
    | Sum.inr (Sum.inr (k, j)) => mZ k j
  have hmBase_le (o : Unit ⊕ (ℕ+ ⊕ (ℕ+ × ℕ+))) : mBase o ≤ mΩ := by
    cases o with
    | inl _ => exact hN.measurable.comap_le
    | inr x => cases x with
      | inl k => exact (hI k k.2).1.comap_le
      | inr p => exact (hZ p.1 p.1.2 p.2 p.2.2).1
  let mMark : Unit → MeasurableSpace Ω := fun _ ↦ ⨆ x : ℕ+ ⊕ (ℕ+ × ℕ+), mBase (Sum.inr x)
  have hmMark_le : mMark () ≤ mΩ := iSup_le fun x ↦ hmBase_le (Sum.inr x)
  have h_ind_N_mark : ProbabilityTheory.Indep (MeasurableSpace.comap N inferInstance)
      (mMark ()) P := by
    have hdisj : Disjoint ({Sum.inl ()} : Set (Unit ⊕ (ℕ+ ⊕ (ℕ+ × ℕ+)))) (Set.range Sum.inr) := by
      rw [Set.disjoint_left]; rintro _ h1 ⟨_, h2⟩; simp only [Set.mem_singleton_iff] at h1
      rw [h1] at h2; cases h2
    have hsup := ProbabilityTheory.indep_iSup_of_disjoint hmBase_le h_ind hdisj
    refine ProbabilityTheory.indep_of_indep_of_le hsup ?_ ?_
    · exact le_iSup₂_of_le (Sum.inl ()) (Set.mem_singleton _) le_rfl
    · exact iSup_le fun x ↦ le_iSup₂_of_le (Sum.inr x) (Set.mem_range_self x) le_rfl
  let ν_m : Measure ℝ≥0 → ℕ := fun η ↦ ⌊(η (Ioc 0 t.toNNReal)).toNNReal⌋₊
  let S_m : ℕ → Measure ℝ≥0 → ℝ := fun k η ↦
    if k = 0 then 0 else (η.occurrenceTime (k - 1)).toReal
  have hν_m : Measurable ν_m :=
    Nat.measurable_floor.comp (Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal
  have hS_m (k : ℕ) : Measurable (S_m k) := by
    dsimp only [S_m]; split_ifs
    · exact measurable_const
    · exact ENNReal.measurable_toReal.comp (Measure.measurable_occurrenceTime (k - 1))
  let Φ : Measure ℝ≥0 × Ω → ℝ := fun p ↦
    ∏ k ∈ Finset.Icc 1 (ν_m p.1),
      s ^ (∑ j ∈ Finset.Icc 1 (I k p.2), Z k j (t - S_m k p.1) p.2)
  have hI_mark (k : ℕ) (hk : 1 ≤ k) : Measurable[mMark ()] (I k) :=
    Measurable.of_comap_le (le_iSup (fun x ↦ mBase (Sum.inr x)) (Sum.inl ⟨k, hk⟩))
  have hZ_mark (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : 1 ≤ j) :
      @Measurable (ℝ × Ω) ℕ (@Prod.instMeasurableSpace ℝ Ω inferInstance (mMark ())) inferInstance
        (Function.uncurry (Z k j)) :=
    (hZ k hk j hj).2.1.comp
      (measurable_prod_id_of_le (le_iSup (fun x ↦ mBase (Sum.inr x))
        (Sum.inr (⟨k, hk⟩, ⟨j, hj⟩))))
  have hmId : @Measurable Ω Ω mΩ (mMark ()) id := fun _ hs ↦ hmMark_le _ hs
  have h_ind_id : ProbabilityTheory.Indep (MeasurableSpace.comap N inferInstance)
      (MeasurableSpace.comap id (mMark ())) P := by
    simpa [MeasurableSpace.comap_id] using h_ind_N_mark
  have hΦ_eq (ω : Ω) : s ^ (Y t ω) = Φ (N ω, ω) := by
    rw [hY_eq t ht ω]
    simp only [Φ, Finset.prod_pow_eq_pow_sum]
    congr 1; dsimp only [ν_m]
    rw [← hν t ht ω]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    dsimp only [S_m]
    simp only [show k ≠ 0 by omega, ↓reduceIte, hS k hk1 ω]
  have hΦ_bnd : ∀ p : Measure ℝ≥0 × Ω, ‖Φ p‖ ≤ 1 := fun p ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hs.1 _)]
    exact Finset.prod_le_one₀ (fun _ _ ↦ pow_nonneg hs.1 _)
      fun _ _ ↦ pow_le_one₀ hs.1 hs.2
  obtain ⟨h_fub_eq, h_fub_aem⟩ :=
    @pgf_fubini_of_indep Ω Ω mΩ (mMark ()) P inferInstance N id hN.measurable hmId h_ind_id
      ν_m S_m hν_m hS_m I Z hI_mark hZ_mark t s hs
  have h_pgf_eq : TauCeti.Probability.pgf (Y t) P s =
      ∫ ω : Ω, (∫ ω' : Ω, Φ (N ω, ω') ∂P) ∂P := by
    rw [TauCeti.Probability.pgf_def]
    simp_rw [hΦ_eq]
    exact h_fub_eq
  have h_inner_good (η : Measure ℝ≥0) (hlf : IsLocallyFiniteMeasure η)
      (hint : η.IsIntegerValued) (h0 : η {0} = 0) :
      ∫ ω' : Ω, Φ (η, ω') ∂P =
        ∏ k ∈ Finset.Icc 1 (ν_m η),
          immigrantPgf ν_I (branchingPgf μ ν_ξ (t - S_m k η) s) := by
    obtain ⟨h_mem, _⟩ := restrict_Ioc_eq_sum_dirac_occurrenceTime η hlf hint h0 ht
    let n := ν_m η
    let f_cl : ℕ → Ω → ℝ := fun k ω' ↦
      s ^ (∑ j ∈ Finset.Icc 1 (I k ω'), Z k j (t - S_m k η) ω')
    let m_cl : ℕ+ → MeasurableSpace Ω := fun k ↦
      MeasurableSpace.comap (I k) inferInstance ⊔ ⨆ j : ℕ+, mZ k j
    have h_ind_cl : ProbabilityTheory.iIndep m_cl P := by
      let S_bl : ℕ+ → Set (Unit ⊕ (ℕ+ ⊕ (ℕ+ × ℕ+))) := fun k ↦
        {Sum.inr (Sum.inl k)} ∪ Set.range (fun j : ℕ+ ↦ Sum.inr (Sum.inr (k, j)))
      have hS_disj : Pairwise fun a b ↦ Disjoint (S_bl a) (S_bl b) := by
        intro k₁ k₂ hne
        rw [Set.disjoint_left]
        rintro o (h1 | ⟨j₁, rfl⟩) (h2 | ⟨j₂, h2⟩)
        · simp only [Set.mem_singleton_iff] at h1 h2
          exact hne (Sum.inl.inj (Sum.inr.inj (h1.symm.trans h2)))
        · simp only [Set.mem_singleton_iff] at h1; rw [h1] at h2; cases h2
        · simp only [Set.mem_singleton_iff] at h2; cases h2
        · cases h2; exact hne rfl
      have hbl := iIndep_disjoint_blocks hmBase_le h_ind hS_disj
      refine ProbabilityTheory.iIndep_of_iIndep_of_le hbl fun k ↦ sup_le ?_ ?_
      · exact le_iSup₂_of_le (Sum.inr (Sum.inl k)) (Or.inl rfl) le_rfl
      · exact iSup_le fun j ↦
          le_iSup₂_of_le (Sum.inr (Sum.inr (k, j))) (Or.inr ⟨j, rfl⟩) le_rfl
    have hf_meas (k : ℕ) (hk : 1 ≤ k) : Measurable[m_cl ⟨k, hk⟩] (f_cl k) := by
      have hmI : Measurable[m_cl ⟨k, hk⟩] (I k) :=
        Measurable.of_comap_le le_sup_left
      have hmZ (j : ℕ) (hj : 1 ≤ j) : Measurable[m_cl ⟨k, hk⟩] (Z k j (t - S_m k η)) := by
        have hle : mZ k j ≤ m_cl ⟨k, hk⟩ :=
          (le_iSup (fun j' : ℕ+ ↦ mZ k j') ⟨j, hj⟩).trans le_sup_right
        have hZm : Measurable[mZ k j] (Z k j (t - S_m k η)) :=
          @Measurable.comp Ω (ℝ × Ω) ℕ (mZ k j) _ inferInstance
            (Function.uncurry (Z k j)) (fun ω' ↦ (t - S_m k η, ω'))
            (hZ k hk j hj).2.1 (measurable_const.prodMk measurable_id)
        exact hZm.mono hle le_rfl
      exact @measurable_const_pow_nat_sum Ω (m_cl ⟨k, hk⟩) _ hmI _ hmZ s
    let K := Finset.Icc 1 n
    let fac_cl : K → Ω → ℝ := fun k ω' ↦ f_cl k.1 ω'
    have h_fac_indep : ProbabilityTheory.iIndepFun fac_cl P := by
      have h_sub :
          ProbabilityTheory.iIndep (fun k : K ↦ m_cl ⟨k.1, (Finset.mem_Icc.mp k.2).1⟩) P :=
        h_ind_cl.precomp (fun ⟨a, ha⟩ ⟨b, hb⟩ h ↦ Subtype.ext (congrArg PNat.val h))
      refine ProbabilityTheory.iIndep_of_iIndep_of_le h_sub fun k ↦ ?_
      exact (hf_meas k.1 (Finset.mem_Icc.mp k.2).1).comap_le
    have h_fac_aem (k : K) : AEStronglyMeasurable (fac_cl k) P := by
      have hle : m_cl ⟨k.1, (Finset.mem_Icc.mp k.2).1⟩ ≤ mΩ := sup_le
        ((hI k.1 (Finset.mem_Icc.mp k.2).1).1.comap_le)
        (iSup_le fun j ↦ (hZ k.1 (Finset.mem_Icc.mp k.2).1 j j.2).1)
      exact ((hf_meas k.1 (Finset.mem_Icc.mp k.2).1).mono hle le_rfl).aestronglyMeasurable
    have h_prod_cl : (fun ω' ↦ Φ (η, ω')) = fun ω' ↦ ∏ k : K, fac_cl k ω' := by
      ext ω'; dsimp only [Φ, fac_cl, f_cl, n, K]
      exact (Finset.prod_coe_sort (Finset.Icc 1 (ν_m η)) _).symm
    rw [h_prod_cl,
      ProbabilityTheory.iIndepFun.integral_fun_prod_eq_prod_integral h_fac_indep h_fac_aem,
      Finset.prod_coe_sort K (fun k ↦ ∫ ω', f_cl k ω' ∂P)]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hτ : 0 ≤ t - S_m k η := by
      dsimp only [S_m]; simp only [show k ≠ 0 by omega, ↓reduceIte]
      exact sub_nonneg.mpr (h_mem k hk).2
    have h_ind_k : ProbabilityTheory.iIndep
        (fun o : Option ℕ+ ↦ match o with
          | none => MeasurableSpace.comap (I k) inferInstance
          | some j => mZ k j) P := by
      let f_emb : Option ℕ+ → Unit ⊕ (ℕ+ ⊕ (ℕ+ × ℕ+))
        | none => Sum.inr (Sum.inl ⟨k, hk1⟩)
        | some j => Sum.inr (Sum.inr (⟨k, hk1⟩, j))
      have hinj : Function.Injective f_emb := by
        intro a b hab
        cases a <;> cases b <;> dsimp [f_emb] at hab <;> cases hab <;> rfl
      have hm_eq :
          (fun o : Option ℕ+ ↦ match f_emb o with
            | Sum.inl () => MeasurableSpace.comap N inferInstance
            | Sum.inr (Sum.inl k) => MeasurableSpace.comap (I k) inferInstance
            | Sum.inr (Sum.inr (k, j)) => mZ k j) =
          (fun o : Option ℕ+ ↦ match o with
            | none => MeasurableSpace.comap (I k) inferInstance
            | some j => mZ k j) :=
        funext fun o ↦ by cases o <;> rfl
      rw [← hm_eq]
      exact h_ind.precomp hinj
    exact cluster_pgf_eq hμ hoff hI hZ h_ind_k hk1 hτ hs
  have hN_zero : ∀ᵐ ω ∂P, N ω {0} = 0 := by
    have hm0 : Measurable (fun ω : Ω ↦ N ω {0}) :=
      (Measure.measurable_coe (measurableSet_singleton (0 : ℝ≥0))).comp hN.measurable
    have hlaw0 := hN.hasLaw (measurableSet_singleton (0 : ℝ≥0))
      (by rw [poissonIntensity_singleton_zero]; exact ENNReal.zero_lt_top)
    rw [poissonIntensity_singleton_zero, ENNReal.toNNReal_zero,
      TauCeti.Probability.poissonMeasure_zero] at hlaw0
    have h_eq : ((Measure.dirac (0 : ℕ)).map (Nat.cast : ℕ → ℝ≥0∞)) {0} = 1 := by
      rw [Measure.map_dirac' Measurable.of_discrete]; simp
    have hprob : P {ω | N ω {0} = 0} = 1 := by
      change P ((fun ω ↦ N ω {0}) ⁻¹' {0}) = 1
      rw [← Measure.map_apply hm0 (measurableSet_singleton 0), hlaw0.map_eq, h_eq]
    rw [ae_iff]
    change P ((fun ω ↦ N ω {0}) ⁻¹' {0})ᶜ = 0
    rwa [prob_compl_eq_zero_iff (hm0 (measurableSet_singleton 0))]
  let gF : ℝ → ℝ := fun x ↦ immigrantPgf ν_I (branchingPgf μ ν_ξ (max 0 (t - x)) s)
  have hgF_cont : Continuous gF := by
    have hB : Continuous fun x : ℝ ↦ branchingPgf μ ν_ξ (max 0 (t - x)) s :=
      (continuousOn_branchingPgf hμ hoff hs).comp_continuous
        (continuous_const.max (continuous_const.sub continuous_id)) fun x ↦ le_max_left 0 _
    have hsum_eq (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
        immigrantPgf ν_I y = ∑' m : ℕ, ν_I.real {m} * y ^ m :=
      TauCeti.Probability.pgf_eq_tsum ν_I (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)
    have heq : gF = fun x ↦ ∑' m : ℕ, ν_I.real {m} * (branchingPgf μ ν_ξ (max 0 (t - x)) s) ^ m :=
      funext fun x ↦ hsum_eq _ ⟨branchingPgf_nonneg hμ hoff (le_max_left 0 _) hs.1 hs.2,
        branchingPgf_le_one hμ hoff (le_max_left 0 _) hs.1 hs.2⟩
    have h_unif : TendstoUniformly (fun N (x : ℝ) ↦ ∑ m ∈ Finset.range N,
        ν_I.real {m} * (branchingPgf μ ν_ξ (max 0 (t - x)) s) ^ m) gF atTop := by
      rw [Metric.tendstoUniformly_iff]; intro ε hε
      have h1 : HasSum (fun m : ℕ ↦ ν_I.real {m}) 1 := by
        simpa using TauCeti.Probability.hasSum_pgf ν_I (by norm_num : |(1 : ℝ)| ≤ 1)
      have htend := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1.tendsto_sum_nat)
      rw [sub_self] at htend
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend ε hε
      refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN x ↦ ?_⟩
      have hN' := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (h1.summable.sum_le_tsum
        (Finset.range N) (fun _ _ ↦ measureReal_nonneg) |>.trans_eq h1.tsum_eq))] at hN'
      have hF01 : branchingPgf μ ν_ξ (max 0 (t - x)) s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨branchingPgf_nonneg hμ hoff (le_max_left 0 _) hs.1 hs.2,
          branchingPgf_le_one hμ hoff (le_max_left 0 _) hs.1 hs.2⟩
      have hsumm := TauCeti.Probability.hasSum_pgf ν_I
        (abs_le.mpr ⟨by linarith [hF01.1], hF01.2⟩) |>.summable
      rw [Real.dist_eq, heq]
      dsimp only
      rw [← hsumm.sum_add_tsum_nat_add N, add_sub_cancel_left]
      have h_le : ∑' k : ℕ, ν_I.real {k + N} * (branchingPgf μ ν_ξ (max 0 (t - x)) s) ^ (k + N) ≤
          ∑' k : ℕ, ν_I.real {k + N} :=
        (hsumm.comp_injective (add_left_injective N)).tsum_le_tsum
          (fun k ↦ mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ hF01.1 hF01.2))
          (h1.summable.comp_injective (add_left_injective N))
      have h_tail : ∑' k : ℕ, ν_I.real {k + N} = 1 - ∑ m ∈ Finset.range N, ν_I.real {m} := by
        have h2 := h1.summable.sum_add_tsum_nat_add N
        rw [h1.tsum_eq] at h2
        have h3 : ∑' k : ℕ, ν_I.real {k + N} = ∑' k : ℕ, ν_I.real {N + k} :=
          tsum_congr fun k ↦ by rw [add_comm]
        linarith
      rw [abs_of_nonneg (tsum_nonneg fun _ ↦ mul_nonneg measureReal_nonneg
        (pow_nonneg hF01.1 _))]
      exact h_le.trans_lt (h_tail.symm ▸ hN')
    have h_cont_part (N : ℕ) : Continuous fun x : ℝ ↦ ∑ m ∈ Finset.range N,
        ν_I.real {m} * (branchingPgf μ ν_ξ (max 0 (t - x)) s) ^ m := by
      induction N with
      | zero => simp [continuous_const]
      | succ k ih =>
        simp only [Finset.sum_range_succ]
        exact continuous_add.comp (ih.prodMk (continuous_const.mul (hB.pow k)))
    exact h_unif.continuous (Filter.Eventually.of_forall h_cont_part).frequently
  let psi : ℝ≥0 → ℝ≥0∞ := fun x ↦
    if (x : ℝ) ∈ Ioc 0 t then
      if gF x = 0 then ∞ else ENNReal.ofReal (-Real.log (gF x))
    else 0
  have hpsi_meas : Measurable psi := by
    refine Measurable.ite (measurableSet_Ioc.preimage NNReal.continuous_coe.measurable) ?_
      measurable_const
    have hg_nn : Measurable (fun x : ℝ≥0 ↦ gF (x : ℝ)) :=
      hgF_cont.measurable.comp NNReal.continuous_coe.measurable
    exact Measurable.ite (measurableSet_eq_fun hg_nn measurable_const) measurable_const
      (ENNReal.measurable_ofReal.comp ((Real.measurable_log.comp hg_nn).neg))
  have h_expNeg_psi (x : ℝ≥0) (hx : (x : ℝ) ∈ Ioc 0 t) :
      (ENNReal.expNeg (psi x) : ℝ≥0∞) = ENNReal.ofReal (gF x) := by
    have hg0 : 0 ≤ gF x := immigrantPgf_nonneg ν_I
      (branchingPgf_nonneg hμ hoff (le_max_left 0 _) hs.1 hs.2)
    have hg1 : gF x ≤ 1 := immigrantPgf_le_one ν_I
      (branchingPgf_nonneg hμ hoff (le_max_left 0 _) hs.1 hs.2)
      (branchingPgf_le_one hμ hoff (le_max_left 0 _) hs.1 hs.2)
    dsimp only [psi]; simp only [hx, ↓reduceIte]
    by_cases h0 : gF x = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hpos : 0 < gF x := lt_of_le_of_ne hg0 (Ne.symm h0)
      have hlog_nn : 0 ≤ -Real.log (gF x) := neg_nonneg.mpr (Real.log_nonpos hpos.le hg1)
      rw [ENNReal.ofReal, ENNReal.expNeg_coe]
      change ((Real.toNNReal (Real.exp (-((-Real.log (gF x)).toNNReal : ℝ))) : ℝ≥0) : ℝ≥0∞) = _
      rw [Real.coe_toNNReal _ hlog_nn, neg_neg, Real.exp_log hpos, ENNReal.ofReal]
  have h_ae_expNeg :
      (fun ω : Ω ↦ ENNReal.ofReal (∫ ω' : Ω, Φ (N ω, ω') ∂P)) =ᵐ[P]
        fun ω : Ω ↦ (ENNReal.expNeg (∫⁻ x, psi x ∂N ω) : ℝ≥0∞) := by
    have hlf_ae := hN.ae_isLocallyFiniteMeasure
    have hint_ae := hN.ae_isIntegerValued
    filter_upwards [hlf_ae, hint_ae, hN_zero] with ω hlf hint h0
    rw [h_inner_good (N ω) hlf hint h0]
    obtain ⟨h_mem, h_dirac⟩ := restrict_Ioc_eq_sum_dirac_occurrenceTime (N ω) hlf hint h0 ht
    have h_int_psi : ∫⁻ x, psi x ∂N ω =
        ∑ k ∈ Finset.Icc 1 (ν_m (N ω)), psi (((N ω).occurrenceTime (k - 1)).toReal.toNNReal) := by
      have h_ind_psi : psi = (Ioc (0 : ℝ≥0) t.toNNReal).indicator psi := by
        ext x; by_cases hx : x ∈ Ioc (0 : ℝ≥0) t.toNNReal
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]; dsimp only [psi]
          rw [ite_eq_right_iff]; intro hx'; exfalso; apply hx
          refine ⟨by exact_mod_cast hx'.1, ?_⟩
          exact_mod_cast hx'.2.trans_eq (Real.coe_toNNReal t ht).symm
      conv_lhs => rw [h_ind_psi, lintegral_indicator measurableSet_Ioc]
      change ∫⁻ x, psi x ∂((N ω).restrict (Ioc 0 t.toNNReal)) = _
      rw [h_dirac, ← Measure.sum_coe_finset, lintegral_sum_measure, tsum_fintype,
        Finset.sum_coe_sort (Finset.Icc 1 (ν_m (N ω)))
          fun k ↦ ∫⁻ x, psi x ∂Measure.dirac (((N ω).occurrenceTime (k - 1)).toReal).toNNReal]
      exact Finset.sum_congr rfl fun k _ ↦ MeasureTheory.lintegral_dirac' _ hpsi_meas
    rw [h_int_psi, ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
    have h_prod_nn : ∏ k ∈ Finset.Icc 1 (ν_m (N ω)),
        immigrantPgf ν_I (branchingPgf μ ν_ξ (t - S_m k (N ω)) s) =
        ∏ k ∈ Finset.Icc 1 (ν_m (N ω)), gF ((N ω).occurrenceTime (k - 1)).toReal := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      dsimp only [S_m, gF]
      simp only [show k ≠ 0 by omega, ↓reduceIte, max_eq_right (sub_nonneg.mpr (h_mem k hk).2)]
    rw [h_prod_nn, ENNReal.ofReal_prod_of_nonneg (fun k hk ↦ immigrantPgf_nonneg ν_I
      (branchingPgf_nonneg hμ hoff (le_max_left 0 _) hs.1 hs.2))]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hmem_k := h_mem k hk
    have hcoe_k : ((((N ω).occurrenceTime (k - 1)).toReal.toNNReal : ℝ≥0) : ℝ) =
        ((N ω).occurrenceTime (k - 1)).toReal := Real.coe_toNNReal _ hmem_k.1.le
    rw [h_expNeg_psi _ (by rwa [hcoe_k]), hcoe_k]
  have h_pgf_nn : 0 ≤ TauCeti.Probability.pgf (Y t) P s := by
    rw [TauCeti.Probability.pgf_def]
    exact integral_nonneg fun _ ↦ pow_nonneg hs.1 _
  have h_pgf_int : Integrable (fun ω : Ω ↦ ∫ ω' : Ω, Φ (N ω, ω') ∂P) P := by
    refine Integrable.of_bound h_fub_aem 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const 1)
      (ae_of_all _ fun ω' ↦
        by simpa only [Real.norm_eq_abs] using hΦ_bnd (N ω, ω'))).trans_eq ?_
    simp
  have h_inner_nn : ∀ᵐ ω ∂P, 0 ≤ ∫ ω' : Ω, Φ (N ω, ω') ∂P := ae_of_all _ fun ω ↦
    integral_nonneg fun ω' ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hs.1 _
  have h_lhs_ofReal : ENNReal.ofReal (TauCeti.Probability.pgf (Y t) P s) =
      P.laplaceFunctional N psi := by
    rw [h_pgf_eq, ofReal_integral_eq_lintegral_ofReal h_pgf_int h_inner_nn,
      lintegral_congr_ae h_ae_expNeg, Measure.laplaceFunctional_def]
  rw [hN.laplaceFunctional_eq_expNeg hpsi_meas] at h_lhs_ofReal
  have hr_aesm := aestronglyMeasurable_of_rate hrate
  let r' := hr_aesm.mk r
  have hr'_meas : Measurable r' := hr_aesm.stronglyMeasurable_mk.measurable
  have h_ae_nn := ae_eq_mk_nnvolume hrate
  have h_rhs_lint :
      ∫⁻ x : ℝ≥0, 1 - (ENNReal.expNeg (psi x) : ℝ≥0∞) ∂poissonIntensity r =
        ENNReal.ofReal (mbpnpiExponentI μ ν_ξ ν_I r t s) := by
    rw [poissonIntensity_def,
      lintegral_withDensity_eq_lintegral_mul₀' (aemeasurable_rate_nnvolume hrate)
        (g := fun x : ℝ≥0 ↦ 1 - (ENNReal.expNeg (psi x) : ℝ≥0∞))
        (measurable_const.sub (measurable_coe_nnreal_ennreal.comp
          (ENNReal.measurable_expNeg.comp hpsi_meas))).aemeasurable]
    simp only [Pi.mul_apply]
    have h_ae_integrand :
        (fun x : ℝ≥0 ↦ ENNReal.ofReal (r (x : ℝ)) * (1 - (ENNReal.expNeg (psi x) : ℝ≥0∞)))
          =ᵐ[TauCeti.nnvolume]
          fun x : ℝ≥0 ↦ (Ioc (0 : ℝ) t).indicator
            (fun y ↦ ENNReal.ofReal (r' y * (1 - gF y))) (x : ℝ) := by
      filter_upwards [h_ae_nn] with x hx
      by_cases hx_mem : (x : ℝ) ∈ Ioc (0 : ℝ) t
      · rw [Set.indicator_of_mem hx_mem, h_expNeg_psi x hx_mem, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub 1 (immigrantPgf_nonneg ν_I
            (branchingPgf_nonneg hμ hoff (le_max_left 0 _) hs.1 hs.2)),
          ← ENNReal.ofReal_mul (hrate.2.2.1 x x.coe_nonneg)]
        exact congrArg ENNReal.ofReal (congrArg (· * (1 - gF x)) hx)
      · rw [Set.indicator_of_notMem hx_mem]
        dsimp only [psi]
        simp only [hx_mem, ↓reduceIte, ENNReal.expNeg_zero, ENNReal.coe_one, tsub_self,
          mul_zero]
    rw [lintegral_congr_ae h_ae_integrand,
      ← lintegral_map' (hg := NNReal.continuous_coe.aemeasurable),
      TauCeti.map_coe_nnvolume, lintegral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      show Ioc (0 : ℝ) t ∩ Ici 0 = Ioc (0 : ℝ) t by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, and_iff_left_iff_imp]
        exact fun h ↦ h.1.le]
    · have h_ae_vol :
          (fun y : ℝ ↦ ENNReal.ofReal (r' y * (1 - gF y))) =ᵐ[volume.restrict (Ioc 0 t)]
          fun y : ℝ ↦
            ENNReal.ofReal (r y * (1 - immigrantPgf ν_I (branchingPgf μ ν_ξ (t - y) s))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)
            hr_aesm.ae_eq_mk]
          with y hy hry
        dsimp only [gF, r']
        rw [← hry, max_eq_right (sub_nonneg.mpr hy.2)]
      rw [lintegral_congr_ae h_ae_vol, mbpnpiExponentI_eq_integral_sub]
      have h_int_sub :
          Integrable (fun u ↦ r u * (1 - immigrantPgf ν_I (branchingPgf μ ν_ξ (t - u) s)))
            (volume.restrict (Ioc 0 t)) := by
        have h1 := intervalIntegrable_rate hrate.2.1 ht
        have h2 := intervalIntegrable_rate_mul_pgf hμ hoff himm hrate ht hs
        exact (h1.sub h2).1.congr (ae_of_all _ fun u ↦ by ring)
      have h_nn_sub : ∀ᵐ u ∂(volume.restrict (Ioc 0 t)),
          0 ≤ r u * (1 - immigrantPgf ν_I (branchingPgf μ ν_ξ (t - u) s)) :=
        ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
          mul_nonneg (hrate.2.2.1 u hu.1.le) (sub_nonneg.mpr (immigrantPgf_le_one ν_I
            (branchingPgf_nonneg hμ hoff (sub_nonneg.mpr hu.2) hs.1 hs.2)
            (branchingPgf_le_one hμ hoff (sub_nonneg.mpr hu.2) hs.1 hs.2)))
      rw [← ofReal_integral_eq_lintegral_ofReal h_int_sub h_nn_sub,
        intervalIntegral.integral_of_le ht]
    · exact ((ENNReal.measurable_ofReal.comp (hr'_meas.mul
        (measurable_const.sub hgF_cont.measurable))).indicator measurableSet_Ioc).aemeasurable
  rw [h_rhs_lint] at h_lhs_ofReal
  have h_exp_nn : 0 ≤ mbpnpiExponentI μ ν_ξ ν_I r t s := by
    rw [mbpnpiExponentI_eq_integral_sub]
    exact intervalIntegral.integral_nonneg ht fun u hu ↦
      mul_nonneg (hrate.2.2.1 u hu.1) (sub_nonneg.mpr (immigrantPgf_le_one ν_I
        (branchingPgf_nonneg hμ hoff (sub_nonneg.mpr hu.2) hs.1 hs.2)
        (branchingPgf_le_one hμ hoff (sub_nonneg.mpr hu.2) hs.1 hs.2)))
  have h_rhs_ofReal :
      (ENNReal.expNeg (ENNReal.ofReal (mbpnpiExponentI μ ν_ξ ν_I r t s)) : ℝ≥0∞) =
        ENNReal.ofReal (mbpnpiPgf μ ν_ξ ν_I r t s) := by
    rw [ENNReal.ofReal, ENNReal.expNeg_coe, Real.coe_toNNReal _ h_exp_nn, mbpnpiPgf_def,
      ENNReal.ofReal]
  rw [h_rhs_ofReal] at h_lhs_ofReal
  exact (ENNReal.ofReal_eq_ofReal_iff h_pgf_nn (Real.exp_pos _).le).mp h_lhs_ofReal

/-! ### 4. Canonical Realization and Non-Vacuity (`exists_mbpnpiProcess`) -/

/-- Existence and non-vacuity of an MBPNPI process under the standing hypotheses of
`arXiv:2501.02277v1` (Section 2), constructed on a product space whose branching particle
trajectories are continuous-time Ulam–Harris Markov branching paths
`ProbabilityTheory.ContinuousBranchingSample` under
`ProbabilityTheory.continuousBranchingMeasure`. -/
theorem exists_mbpnpiProcess {μ γ α ρ : ℝ} {ν_ξ ν_I : Measure ℕ} {L l r : ℝ → ℝ}
    (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l) (hrate : IsAsymptoticPoissonRate r ρ) :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (_ : IsProbabilityMeasure P₀)
      (Y₀ : ℝ → Ω₀ → ℕ), MBPNPIProcess P₀ μ ν_ξ ν_I r Y₀ := by
  have : IsProbabilityMeasure ν_I := himm.1
  have : IsProbabilityMeasure ν_ξ := (isCriticalInfiniteVarOffspring_iff.mp hoff).1
  have : IsLocallyFiniteMeasure (poissonIntensity r) :=
    isLocallyFiniteMeasure_poissonIntensity hrate
  let ν_pmf : PMF ℕ := @offspringPMF ν_ξ (isCriticalInfiniteVarOffspring_iff.mp hoff).1
  let P_branch : Measure ProbabilityTheory.ContinuousBranchingSample :=
    ProbabilityTheory.continuousBranchingMeasure μ ν_pmf
  have : IsProbabilityMeasure P_branch :=
    ProbabilityTheory.isProbabilityMeasure_continuousBranchingMeasure hμ ν_pmf
  let P_N : Measure (Measure ℝ≥0) := (poissonIntensity r).poissonLaw
  let P_I : Measure (ℕ+ → ℕ) := Measure.infinitePi fun _ : ℕ+ ↦ ν_I
  let P_Z : Measure (ℕ+ × ℕ+ → ProbabilityTheory.ContinuousBranchingSample) :=
    Measure.infinitePi fun _ : ℕ+ × ℕ+ ↦ P_branch
  let Ω₀ := Measure ℝ≥0 × (ℕ+ → ℕ) × (ℕ+ × ℕ+ → ProbabilityTheory.ContinuousBranchingSample)
  let P₀ : Measure Ω₀ := P_N.prod (P_I.prod P_Z)
  have hP₀ : IsProbabilityMeasure P₀ := inferInstance
  let N₀ : Ω₀ → Measure ℝ≥0 := Prod.fst
  let ν₀ : ℝ → Ω₀ → ℕ := fun t ω ↦ ⌊(N₀ ω (Ioc 0 t.toNNReal)).toNNReal⌋₊
  let S₀ : ℕ → Ω₀ → ℝ := fun k ω ↦ if k = 0 then 0 else ((N₀ ω).occurrenceTime (k - 1)).toReal
  let idx : ℕ → ℕ+ := fun k ↦ ⟨max 1 k, by omega⟩
  have idx_pnat (k : ℕ+) : idx k = k := Subtype.ext (max_eq_right k.2)
  let I₀ : ℕ → Ω₀ → ℕ := fun k ω ↦ ω.2.1 (idx k)
  let Z₀ : ℕ → ℕ → ℝ → Ω₀ → ℕ :=
    fun k j τ ω ↦ ProbabilityTheory.continuousBranchingCount τ (ω.2.2 (idx k, idx j))
  let mZ₀ : ℕ → ℕ → MeasurableSpace Ω₀ := fun k j ↦
    MeasurableSpace.comap (fun ω : Ω₀ ↦ ω.2.2 (idx k, idx j)) inferInstance
  let Y₀ : ℝ → Ω₀ → ℕ := fun t ω ↦
    ∑ k ∈ Finset.Icc 1 (ν₀ t ω), ∑ j ∈ Finset.Icc 1 (I₀ k ω), Z₀ k j (t - S₀ k ω) ω
  have h_prm_N : TauCeti.Probability.IsPoissonRandomMeasure P_N id (poissonIntensity r) :=
    TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
      fun f hf ↦ MeasureTheory.Measure.laplaceFunctional_poissonLaw (poissonIntensity r) hf
  have h_id_N : IdentDistrib id N₀ P_N P₀ :=
    ⟨measurable_id.aemeasurable, measurable_fst.aemeasurable, by
      rw [Measure.map_id, Measure.map_fst_prod]; simp⟩
  have hN₀ : TauCeti.Probability.IsPoissonRandomMeasure P₀ N₀ (poissonIntensity r) :=
    h_prm_N.of_identDistrib measurable_fst h_id_N
  have hcoordI_law (k : ℕ+) : ProbabilityTheory.HasLaw (fun ω : Ω₀ ↦ ω.2.1 k) ν_I P₀ :=
    ⟨((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)).aemeasurable, by
      rw [show (fun ω : Ω₀ ↦ ω.2.1 k) = ((fun v : ℕ+ → ℕ ↦ v k) ∘ Prod.fst) ∘ Prod.snd from rfl,
        ← Measure.map_map ((measurable_pi_apply k).comp measurable_fst) measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul,
        ← Measure.map_map (measurable_pi_apply k) measurable_fst,
        Measure.map_fst_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]⟩
  have hcoordZ_law (p : ℕ+ × ℕ+) :
      ProbabilityTheory.HasLaw (fun ω : Ω₀ ↦ ω.2.2 p) P_branch P₀ :=
    ⟨((measurable_pi_apply p).comp (measurable_snd.comp measurable_snd)).aemeasurable, by
      rw [show (fun ω : Ω₀ ↦ ω.2.2 p) =
            ((fun z : ℕ+ × ℕ+ → ProbabilityTheory.ContinuousBranchingSample ↦ z p) ∘
              Prod.snd) ∘ Prod.snd from rfl,
        ← Measure.map_map ((measurable_pi_apply p).comp measurable_snd) measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul,
        ← Measure.map_map (measurable_pi_apply p) measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]⟩
  have hI₀ (k : ℕ) (_ : 1 ≤ k) :
      Measurable (I₀ k) ∧ ProbabilityTheory.HasLaw (I₀ k) ν_I P₀ :=
    ⟨(measurable_pi_apply (idx k)).comp (measurable_fst.comp measurable_snd),
      hcoordI_law (idx k)⟩
  have hZ₀ (k : ℕ) (_ : 1 ≤ k) (j : ℕ) (_ : 1 ≤ j) :
      mZ₀ k j ≤ (inferInstance : MeasurableSpace Ω₀) ∧
      @Measurable (ℝ × Ω₀) ℕ (@Prod.instMeasurableSpace ℝ Ω₀ inferInstance (mZ₀ k j)) inferInstance
        (Function.uncurry (Z₀ k j)) ∧
      ∀ {n : ℕ} (τ : Fin (n + 1) → ℝ), 0 ≤ τ 0 → Monotone τ →
        ProbabilityTheory.HasLaw (fun ω (i : Fin (n + 1)) ↦ Z₀ k j (τ i) ω)
          (markovBranchingFddLaw μ ν_ξ τ) P₀ := by
    have hle : mZ₀ k j ≤ (inferInstance : MeasurableSpace Ω₀) :=
      ((measurable_pi_apply (idx k, idx j)).comp (measurable_snd.comp measurable_snd)).comap_le
    have hZm : @Measurable (ℝ × Ω₀) ℕ
        (@Prod.instMeasurableSpace ℝ Ω₀ inferInstance (mZ₀ k j)) inferInstance
        (Function.uncurry (Z₀ k j)) := by
      have hcoord : @Measurable Ω₀ ProbabilityTheory.ContinuousBranchingSample (mZ₀ k j)
          inferInstance (fun ω ↦ ω.2.2 (idx k, idx j)) := Measurable.of_comap_le le_rfl
      exact @measurable_comp_fst_snd ℝ Ω₀ ProbabilityTheory.ContinuousBranchingSample ℕ
        inferInstance (mZ₀ k j) inferInstance inferInstance _ hcoord _
        ProbabilityTheory.measurable_uncurry_continuousBranchingCount
    refine ⟨hle, hZm, fun {n} τ hτ0 hτ_mono ↦ ?_⟩
    exact (hasLaw_continuousBranchingCount_fdd hμ hoff hτ0 hτ_mono).comp
      (hcoordZ_law (idx k, idx j))
  have h_ind₀ : ProbabilityTheory.iIndep
      (fun o : Unit ⊕ (ℕ+ ⊕ (ℕ+ × ℕ+)) ↦ match o with
        | Sum.inl () => MeasurableSpace.comap N₀ inferInstance
        | Sum.inr (Sum.inl k) => MeasurableSpace.comap (I₀ k) inferInstance
        | Sum.inr (Sum.inr (k, j)) => mZ₀ k j) P₀ := by
    have hm_eq :
        (fun o : Unit ⊕ (ℕ+ ⊕ (ℕ+ × ℕ+)) ↦ match o with
          | Sum.inl () => MeasurableSpace.comap N₀ inferInstance
          | Sum.inr (Sum.inl k) => MeasurableSpace.comap (I₀ k) inferInstance
          | Sum.inr (Sum.inr (k, j)) => mZ₀ k j) =
        fun o : Unit ⊕ (ℕ+ ⊕ (ℕ+ × ℕ+)) ↦ match o with
          | Sum.inl () => MeasurableSpace.comap Prod.fst inferInstance
          | Sum.inr (Sum.inl k) => MeasurableSpace.comap (fun ω : Ω₀ ↦ ω.2.1 k) inferInstance
          | Sum.inr (Sum.inr p) => MeasurableSpace.comap (fun ω : Ω₀ ↦ ω.2.2 p) inferInstance := by
      funext o
      rcases o with ⟨⟩ | (k | ⟨k, j⟩)
      · rfl
      · dsimp only [I₀]; simp only [idx_pnat]
      · dsimp only [mZ₀]; simp only [idx_pnat]
    rw [hm_eq, ProbabilityTheory.iIndep_iff]
    intro S f hf
    let fI : ℕ+ → Unit ⊕ (ℕ+ ⊕ (ℕ+ × ℕ+)) := fun k ↦ Sum.inr (Sum.inl k)
    let fZ : ℕ+ × ℕ+ → Unit ⊕ (ℕ+ ⊕ (ℕ+ × ℕ+)) := fun p ↦ Sum.inr (Sum.inr p)
    have hfI_inj : Function.Injective fI := fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)
    have hfZ_inj : Function.Injective fZ := fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)
    let S_N : Finset Unit := S.preimage Sum.inl (fun a _ b _ _ ↦ Subsingleton.elim a b)
    let S_I : Finset ℕ+ := S.preimage fI hfI_inj.injOn
    let S_Z : Finset (ℕ+ × ℕ+) := S.preimage fZ hfZ_inj.injOn
    have h_N_mem (hL : Sum.inl () ∈ S) :
        ∃ A : Set (Measure ℝ≥0), MeasurableSet A ∧ Prod.fst ⁻¹' A = f (Sum.inl ()) :=
      hf (Sum.inl ()) hL
    have h_I_mem (k : ℕ+) (hk : k ∈ S_I) :
        ∃ B : Set ℕ, MeasurableSet B ∧ (fun ω : Ω₀ ↦ ω.2.1 k) ⁻¹' B = f (fI k) :=
      hf (fI k) ((Finset.mem_preimage (f := fI)).mp hk)
    have h_Z_mem (p : ℕ+ × ℕ+) (hp : p ∈ S_Z) :
        ∃ C : Set ProbabilityTheory.ContinuousBranchingSample, MeasurableSet C ∧
          (fun ω : Ω₀ ↦ ω.2.2 p) ⁻¹' C = f (fZ p) :=
      hf (fZ p) ((Finset.mem_preimage (f := fZ)).mp hp)
    let E_N : Set (Measure ℝ≥0) :=
      if hL : Sum.inl () ∈ S then (h_N_mem hL).choose else Set.univ
    let B_I : ℕ+ → Set ℕ := fun k ↦
      if hk : k ∈ S_I then (h_I_mem k hk).choose else Set.univ
    let B_Z : (ℕ+ × ℕ+) → Set ProbabilityTheory.ContinuousBranchingSample := fun p ↦
      if hp : p ∈ S_Z then (h_Z_mem p hp).choose else Set.univ
    let E_I : Set (ℕ+ → ℕ) := ⋂ k ∈ S_I, (fun v : ℕ+ → ℕ ↦ v k) ⁻¹' B_I k
    let E_Z : Set (ℕ+ × ℕ+ → ProbabilityTheory.ContinuousBranchingSample) :=
      ⋂ p ∈ S_Z, (fun z : ℕ+ × ℕ+ → ProbabilityTheory.ContinuousBranchingSample ↦ z p) ⁻¹' B_Z p
    have hE_N_eq (hL : Sum.inl () ∈ S) : Prod.fst ⁻¹' E_N = f (Sum.inl ()) := by
      dsimp only [E_N]; rw [dite_eq_left hL]; exact (h_N_mem hL).choose_spec.2
    have hB_I_meas (k : ℕ+) : MeasurableSet (B_I k) := by
      dsimp only [B_I]; split_ifs with hk
      · exact (h_I_mem k hk).choose_spec.1
      · exact MeasurableSet.univ
    have hB_I_eq (k : ℕ+) (hk : k ∈ S_I) :
        (fun ω : Ω₀ ↦ ω.2.1 k) ⁻¹' B_I k = f (fI k) := by
      dsimp only [B_I]; rw [dite_eq_left hk]; exact (h_I_mem k hk).choose_spec.2
    have hB_Z_meas (p : ℕ+ × ℕ+) : MeasurableSet (B_Z p) := by
      dsimp only [B_Z]; split_ifs with hp
      · exact (h_Z_mem p hp).choose_spec.1
      · exact MeasurableSet.univ
    have hB_Z_eq (p : ℕ+ × ℕ+) (hp : p ∈ S_Z) :
        (fun ω : Ω₀ ↦ ω.2.2 p) ⁻¹' B_Z p = f (fZ p) := by
      dsimp only [B_Z]; rw [dite_eq_left hp]; exact (h_Z_mem p hp).choose_spec.2
    have h_inter_eq : (⋂ o ∈ S, f o) = E_N ×ˢ (E_I ×ˢ E_Z) := by
      rw [Set.prod_eq, Set.prod_eq]
      ext ⟨η, v, z⟩
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, E_I, E_Z]
      constructor
      · intro h
        refine ⟨?_, fun k hk ↦ ?_, fun p hp ↦ ?_⟩
        · by_cases hL : Sum.inl () ∈ S
          · have h1 := h (Sum.inl ()) hL
            rwa [← hE_N_eq hL] at h1
          · simp [E_N, hL]
        · have h1 := h (fI k) ((Finset.mem_preimage (f := fI)).mp hk)
          rwa [← hB_I_eq k hk] at h1
        · have h1 := h (fZ p) ((Finset.mem_preimage (f := fZ)).mp hp)
          rwa [← hB_Z_eq p hp] at h1
      · rintro ⟨hη, hv, hz⟩ o ho
        rcases o with ⟨⟩ | (k | p)
        · rw [← hE_N_eq ho]; exact hη
        · have hk : k ∈ S_I := (Finset.mem_preimage (f := fI)).mpr ho
          rw [← hB_I_eq k hk]; exact hv k hk
        · have hp : p ∈ S_Z := (Finset.mem_preimage (f := fZ)).mpr ho
          rw [← hB_Z_eq p hp]; exact hz p hp
    have h_ind_I := ProbabilityTheory.iIndepFun_infinitePi (𝓧 := fun _ : ℕ+ ↦ ℕ)
      (P := fun _ ↦ ν_I) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
    have h_ind_Z := ProbabilityTheory.iIndepFun_infinitePi
      (𝓧 := fun _ : ℕ+ × ℕ+ ↦ ProbabilityTheory.ContinuousBranchingSample)
      (P := fun _ ↦ P_branch) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
    have h_prod_I : P_I E_I = ∏ k ∈ S_I, P₀ (f (fI k)) := by
      have h1 : P_I E_I = ∏ k ∈ S_I, P_I ((fun v : ℕ+ → ℕ ↦ v k) ⁻¹' B_I k) :=
        h_ind_I.meas_biInter fun k _ ↦ ⟨B_I k, hB_I_meas k, rfl⟩
      rw [h1]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hpre : f (fI k) =
          (Set.univ : Set (Measure ℝ≥0)) ×ˢ
            (((fun v : ℕ+ → ℕ ↦ v k) ⁻¹' B_I k) ×ˢ
              (Set.univ : Set (ℕ+ × ℕ+ → ProbabilityTheory.ContinuousBranchingSample))) := by
        rw [Set.prod_univ, Set.univ_prod, ← hB_I_eq k hk]; rfl
      rw [hpre, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one]
    have h_prod_Z : P_Z E_Z = ∏ p ∈ S_Z, P₀ (f (fZ p)) := by
      have h1 : P_Z E_Z =
          ∏ p ∈ S_Z, P_Z ((fun z : ℕ+ × ℕ+ → ProbabilityTheory.ContinuousBranchingSample ↦ z p) ⁻¹'
            B_Z p) :=
        h_ind_Z.meas_biInter fun p _ ↦ ⟨B_Z p, hB_Z_meas p, rfl⟩
      rw [h1]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hpre : f (fZ p) =
          (Set.univ : Set (Measure ℝ≥0)) ×ˢ
            ((Set.univ : Set (ℕ+ → ℕ)) ×ˢ
              ((fun z : ℕ+ × ℕ+ → ProbabilityTheory.ContinuousBranchingSample ↦ z p) ⁻¹'
                B_Z p)) := by
        rw [Set.univ_prod, Set.univ_prod, ← hB_Z_eq p hp]; rfl
      rw [hpre, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, one_mul]
    have h_prod_N : P_N E_N = ∏ u ∈ S_N, P₀ (f (Sum.inl u)) := by
      by_cases hL : Sum.inl () ∈ S
      · have hSN : S_N = {()} := by ext ⟨⟩; simp [S_N, hL]
        have hpre : f (Sum.inl ()) =
            E_N ×ˢ (Set.univ : Set ((ℕ+ → ℕ) ×
              (ℕ+ × ℕ+ → ProbabilityTheory.ContinuousBranchingSample))) := by
          rw [Set.prod_univ, ← hE_N_eq hL]
        rw [hSN, Finset.prod_singleton, hpre, Measure.prod_prod, measure_univ, mul_one]
      · have hSN : S_N = ∅ := by ext ⟨⟩; simp [S_N, hL]
        simp [E_N, hL, hSN, measure_univ]
    have hS_decomp :
        S = S_N.image Sum.inl ∪ (S_I.image fI ∪ S_Z.image fZ) := by
      ext o
      rcases o with ⟨⟨⟩⟩ | (k | p)
      · simp only [Finset.preimage_inl, Finset.mem_union, Finset.mem_image, Finset.mem_toLeft,
          and_true, Finset.mem_preimage, reduceCtorEq, and_false, exists_const, or_self, or_false,
          S_N, fI, S_I, fZ, S_Z]
        exact ⟨fun h ↦ ⟨(), h⟩, fun ⟨⟨⟩, h⟩ ↦ h⟩
      · simp [S_N, S_I, S_Z, fI, fZ]
      · simp [S_N, S_I, S_Z, fI, fZ]
    have h_disj_IZ : Disjoint (S_I.image fI) (S_Z.image fZ) := by
      rw [Finset.disjoint_left]; rintro _ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨k, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨p, _, h⟩; cases h
    have h_disj_N : Disjoint (S_N.image Sum.inl) (S_I.image fI ∪ S_Z.image fZ) := by
      rw [Finset.disjoint_left]; rintro _ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨u, _, rfl⟩
      rcases Finset.mem_union.mp h2 with h2 | h2
      · rcases Finset.mem_image.mp h2 with ⟨k, _, h⟩; cases h
      · rcases Finset.mem_image.mp h2 with ⟨p, _, h⟩; cases h
    rw [h_inter_eq, Measure.prod_prod, Measure.prod_prod, h_prod_N, h_prod_I, h_prod_Z,
      hS_decomp, Finset.prod_union h_disj_N, Finset.prod_union h_disj_IZ,
      Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
      Finset.prod_image hfI_inj.injOn, Finset.prod_image hfZ_inj.injOn]
  refine ⟨Ω₀, inferInstance, P₀, hP₀, Y₀, N₀, ν₀, S₀, I₀, Z₀, mZ₀, hN₀,
    (fun _ _ _ ↦ rfl), (fun _ ↦ rfl),
    (fun k hk ω ↦ by dsimp only [S₀]; simp only [Nat.ne_of_gt hk, ↓reduceIte]),
    (fun _ _ _ ↦ rfl), hI₀, hZ₀, h_ind₀⟩

end Papers.arxiv_2501_02277
