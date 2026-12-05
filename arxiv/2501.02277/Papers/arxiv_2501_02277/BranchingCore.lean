module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosto V. Mitov, Nikolay M. Yanev, "On a
   class of critical Markov branching processes with non-homogeneous Poisson immigration",
   arXiv:2501.02277, https://arxiv.org/abs/2501.02277v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.Karamata
public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.GeneratingFunction

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Critical Branching Semigroup, Invariant Measure, and Kolmogorov Backward Equation

This module formalizes the single-type critical Markov branching semigroup and invariant measure
construction from Sections 2 and 3 of Kosto V. Mitov and Nikolay M. Yanev, *On a class of critical
Markov branching processes with non-homogeneous Poisson immigration* (`arXiv:2501.02277`):

- Offspring and immigrant probability generating functions (`offspringPgf`, `immigrantPgf`) built
  on `TauCeti.Probability.pgf`.
- Standing regularity and regular-variation conditions for critical offspring distributions
  (`IsCriticalInfiniteVarOffspring`), infinite-mean immigrant distributions
  (`IsInfiniteMeanImmigrant`), and Poisson immigration intensities (`IsAsymptoticPoissonRate`).
- Invariant measure generating function $U(s) = \int_0^s (f(u) - u)^{-1}\,\mathrm{d}u$
  (`invariantMeasurePgf`), scale function $V(x) = U(1 - 1/x)$ (`scaleV`), its exact inverse
  $W(y)$ (`invScaleW`), and the branching generating function
  $F(t; s) = 1 - 1 / W(\mu t + V(1/(1 - s)))$ (`branchingPgf`).
- Proof that `branchingPgf` solves the Kolmogorov backward differential equation
  $\partial_t F(t; s) = \mu [f(F(t; s)) - F(t; s)]$ with initial condition $F(0; s) = s$, is
  unique among $[0, 1)$-valued differentiable solutions, and satisfies the scale representations
  $(1 - F(t; s))^{-1} = W(\mu t + V((1 - s)^{-1}))$ and $(1 - F(t; 0))^{-1} = W(\mu t)$.

## Main declarations

- `Papers.arxiv_2501_02277.offspringPgf`, `Papers.arxiv_2501_02277.immigrantPgf`: offspring and
  immigrant probability generating functions.
- `Papers.arxiv_2501_02277.IsCriticalInfiniteVarOffspring`,
  `Papers.arxiv_2501_02277.IsInfiniteMeanImmigrant`,
  `Papers.arxiv_2501_02277.IsAsymptoticPoissonRate`: standing model hypotheses.
- `Papers.arxiv_2501_02277.invariantMeasurePgf`, `Papers.arxiv_2501_02277.scaleV`,
  `Papers.arxiv_2501_02277.invScaleW`, `Papers.arxiv_2501_02277.branchingPgf`: invariant measure
  generating function $U$, scale function $V$, inverse $W$, and branching generating function $F$.
- `Papers.arxiv_2501_02277.hasDerivAt_branchingPgf`,
  `Papers.arxiv_2501_02277.branchingPgf_unique`,
  `Papers.arxiv_2501_02277.one_div_one_sub_branchingPgf`,
  `Papers.arxiv_2501_02277.one_div_one_sub_branchingPgf_zero`: Kolmogorov backward equation,
  uniqueness, and explicit scale identities.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.02277`, Sections 2–3):
- `\label{kolmo0}`: `hasDerivAt_branchingPgf`, `branchingPgf_unique`.
- `\label{rt-3-g}`: `IsAsymptoticPoissonRate`.
- `\label{infinite-var}`: `IsCriticalInfiniteVarOffspring`.
- `\label{q-asymp-2-s}`: `one_div_one_sub_branchingPgf`.
- `\label{q-asymp-2-0}`: `one_div_one_sub_branchingPgf_zero`.
- `\label{im-fin}`: `IsInfiniteMeanImmigrant`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Papers.arxiv_2501_02277

/-! ### 1. Generating Functions and Standing Model Assumptions -/

/-- The offspring probability generating function $f(s) = \mathbf{E}[s^\xi]$ of an offspring law
$\nu_\xi$ on $\mathbb{N}$. -/
noncomputable def offspringPgf (ν_ξ : Measure ℕ) (s : ℝ) : ℝ :=
  TauCeti.Probability.pgf id ν_ξ s

/-- Definitional unfolding of `offspringPgf`. -/
lemma offspringPgf_def (ν_ξ : Measure ℕ) (s : ℝ) :
    offspringPgf ν_ξ s = TauCeti.Probability.pgf id ν_ξ s := rfl

/-- Evaluation lemma for `offspringPgf`. -/
@[simp, grind =]
lemma offspringPgf_apply (ν_ξ : Measure ℕ) (s : ℝ) :
    offspringPgf ν_ξ s = TauCeti.Probability.pgf id ν_ξ s := rfl

/-- The immigrant probability generating function $g(s) = \mathbf{E}[s^{I_k}]$ of an immigrant
count law $\nu_I$ on $\mathbb{N}$. -/
noncomputable def immigrantPgf (ν_I : Measure ℕ) (s : ℝ) : ℝ :=
  TauCeti.Probability.pgf id ν_I s

/-- Definitional unfolding of `immigrantPgf`. -/
lemma immigrantPgf_def (ν_I : Measure ℕ) (s : ℝ) :
    immigrantPgf ν_I s = TauCeti.Probability.pgf id ν_I s := rfl

/-- Evaluation lemma for `immigrantPgf`. -/
@[simp, grind =]
lemma immigrantPgf_apply (ν_I : Measure ℕ) (s : ℝ) :
    immigrantPgf ν_I s = TauCeti.Probability.pgf id ν_I s := rfl

/-- Standing assumption on the critical offspring distribution $\nu_\xi$:
its p.g.f. $f$ satisfies $f(s) = s + (1 - s)^{\gamma + 1} L(1 / (1 - s))$ on $[0, 1)$ with
$\gamma \in (0, 1]$ and $L$ slowly varying at $+\infty$, continuous and strictly positive on
$[1, \infty)$. -/
def IsCriticalInfiniteVarOffspring (ν_ξ : Measure ℕ) (γ : ℝ) (L : ℝ → ℝ) : Prop :=
  IsProbabilityMeasure ν_ξ ∧ γ ∈ Ioc (0 : ℝ) 1 ∧ Asymptotics.IsSlowlyVarying L ∧
    ContinuousOn L (Ici 1) ∧ (∀ x ≥ (1 : ℝ), 0 < L x) ∧
    ∀ s ∈ Ico (0 : ℝ) 1, offspringPgf ν_ξ s = s + (1 - s) ^ (γ + 1) * L (1 / (1 - s))

/-- Definitional unfolding of `IsCriticalInfiniteVarOffspring`. -/
lemma isCriticalInfiniteVarOffspring_def (ν_ξ : Measure ℕ) (γ : ℝ) (L : ℝ → ℝ) :
    IsCriticalInfiniteVarOffspring ν_ξ γ L =
      (IsProbabilityMeasure ν_ξ ∧ γ ∈ Ioc (0 : ℝ) 1 ∧ Asymptotics.IsSlowlyVarying L ∧
        ContinuousOn L (Ici 1) ∧ (∀ x ≥ (1 : ℝ), 0 < L x) ∧
        ∀ s ∈ Ico (0 : ℝ) 1, offspringPgf ν_ξ s = s + (1 - s) ^ (γ + 1) * L (1 / (1 - s))) := rfl

/-- Characterization of `IsCriticalInfiniteVarOffspring`. -/
@[simp, grind =]
lemma isCriticalInfiniteVarOffspring_iff {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ} :
    IsCriticalInfiniteVarOffspring ν_ξ γ L ↔
      IsProbabilityMeasure ν_ξ ∧ γ ∈ Ioc (0 : ℝ) 1 ∧ Asymptotics.IsSlowlyVarying L ∧
        ContinuousOn L (Ici 1) ∧ (∀ x ≥ (1 : ℝ), 0 < L x) ∧
        ∀ s ∈ Ico (0 : ℝ) 1, offspringPgf ν_ξ s = s + (1 - s) ^ (γ + 1) * L (1 / (1 - s)) :=
  Iff.rfl

/-- Standing assumption on the immigrant count distribution $\nu_I$:
its p.g.f. $g$ satisfies $g(s) = 1 - (1 - s)^\alpha l(1 / (1 - s))$ on $[0, 1)$ with
$\alpha \in (0, 1]$ and $l$ slowly varying at $+\infty$, continuous and strictly positive on
$[1, \infty)$. -/
def IsInfiniteMeanImmigrant (ν_I : Measure ℕ) (α : ℝ) (l : ℝ → ℝ) : Prop :=
  IsProbabilityMeasure ν_I ∧ α ∈ Ioc (0 : ℝ) 1 ∧ Asymptotics.IsSlowlyVarying l ∧
    ContinuousOn l (Ici 1) ∧ (∀ x ≥ (1 : ℝ), 0 < l x) ∧
    ∀ s ∈ Ico (0 : ℝ) 1, immigrantPgf ν_I s = 1 - (1 - s) ^ α * l (1 / (1 - s))

/-- Definitional unfolding of `IsInfiniteMeanImmigrant`. -/
lemma isInfiniteMeanImmigrant_def (ν_I : Measure ℕ) (α : ℝ) (l : ℝ → ℝ) :
    IsInfiniteMeanImmigrant ν_I α l =
      (IsProbabilityMeasure ν_I ∧ α ∈ Ioc (0 : ℝ) 1 ∧ Asymptotics.IsSlowlyVarying l ∧
        ContinuousOn l (Ici 1) ∧ (∀ x ≥ (1 : ℝ), 0 < l x) ∧
        ∀ s ∈ Ico (0 : ℝ) 1, immigrantPgf ν_I s = 1 - (1 - s) ^ α * l (1 / (1 - s))) := rfl

/-- Characterization of `IsInfiniteMeanImmigrant`. -/
@[simp, grind =]
lemma isInfiniteMeanImmigrant_iff {ν_I : Measure ℕ} {α : ℝ} {l : ℝ → ℝ} :
    IsInfiniteMeanImmigrant ν_I α l ↔
      IsProbabilityMeasure ν_I ∧ α ∈ Ioc (0 : ℝ) 1 ∧ Asymptotics.IsSlowlyVarying l ∧
        ContinuousOn l (Ici 1) ∧ (∀ x ≥ (1 : ℝ), 0 < l x) ∧
        ∀ s ∈ Ico (0 : ℝ) 1, immigrantPgf ν_I s = 1 - (1 - s) ^ α * l (1 / (1 - s)) :=
  Iff.rfl

/-- Standing assumption on the local intensity $r : \mathbb{R} \to \mathbb{R}$
of the non-homogeneous Poisson immigration process: $r \ge 0$ is locally integrable on $[0, \infty)$
and converges to $\rho > 0$ as $t \to \infty$. -/
def IsAsymptoticPoissonRate (r : ℝ → ℝ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ LocallyIntegrableOn r (Ici 0) volume ∧ (∀ t ≥ (0 : ℝ), 0 ≤ r t) ∧
    Tendsto r atTop (𝓝 ρ)

/-- Definitional unfolding of `IsAsymptoticPoissonRate`. -/
lemma isAsymptoticPoissonRate_def (r : ℝ → ℝ) (ρ : ℝ) :
    IsAsymptoticPoissonRate r ρ =
      (0 < ρ ∧ LocallyIntegrableOn r (Ici 0) volume ∧ (∀ t ≥ (0 : ℝ), 0 ≤ r t) ∧
        Tendsto r atTop (𝓝 ρ)) := rfl

/-- Characterization of `IsAsymptoticPoissonRate`. -/
@[simp, grind =]
lemma isAsymptoticPoissonRate_iff {r : ℝ → ℝ} {ρ : ℝ} :
    IsAsymptoticPoissonRate r ρ ↔
      0 < ρ ∧ LocallyIntegrableOn r (Ici 0) volume ∧ (∀ t ≥ (0 : ℝ), 0 ≤ r t) ∧
        Tendsto r atTop (𝓝 ρ) := Iff.rfl

/-! ### 2. Basic Properties of Probability Generating Functions -/

lemma offspringPgf_one (ν_ξ : Measure ℕ) [IsProbabilityMeasure ν_ξ] :
    offspringPgf ν_ξ 1 = 1 := by
  simp

lemma immigrantPgf_one (ν_I : Measure ℕ) [IsProbabilityMeasure ν_I] :
    immigrantPgf ν_I 1 = 1 := by
  simp

lemma offspringPgf_nonneg (ν_ξ : Measure ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ offspringPgf ν_ξ s := by
  rw [offspringPgf_def, TauCeti.Probability.pgf_def]
  exact integral_nonneg fun n ↦ pow_nonneg hs n

lemma immigrantPgf_nonneg (ν_I : Measure ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ immigrantPgf ν_I s := by
  rw [immigrantPgf_def, TauCeti.Probability.pgf_def]
  exact integral_nonneg fun n ↦ pow_nonneg hs n

lemma offspringPgf_le_one (ν_ξ : Measure ℕ) [IsProbabilityMeasure ν_ξ] {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : offspringPgf ν_ξ s ≤ 1 := by
  have hint := TauCeti.Probability.integrable_pow_of_abs_le_one (μ := ν_ξ) aemeasurable_id
    (abs_le.mpr ⟨by linarith, hs1⟩)
  rw [offspringPgf_def, TauCeti.Probability.pgf_def]
  calc ∫ n : ℕ, s ^ n ∂ν_ξ ≤ ∫ _ : ℕ, (1 : ℝ) ∂ν_ξ :=
        integral_mono hint (integrable_const 1) fun n ↦ pow_le_one₀ hs0 hs1
    _ = 1 := by simp

lemma immigrantPgf_le_one (ν_I : Measure ℕ) [IsProbabilityMeasure ν_I] {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : immigrantPgf ν_I s ≤ 1 := by
  have hint := TauCeti.Probability.integrable_pow_of_abs_le_one (μ := ν_I) aemeasurable_id
    (abs_le.mpr ⟨by linarith, hs1⟩)
  rw [immigrantPgf_def, TauCeti.Probability.pgf_def]
  calc ∫ n : ℕ, s ^ n ∂ν_I ≤ ∫ _ : ℕ, (1 : ℝ) ∂ν_I :=
        integral_mono hint (integrable_const 1) fun n ↦ pow_le_one₀ hs0 hs1
    _ = 1 := by simp

lemma monotoneOn_offspringPgf (ν_ξ : Measure ℕ) [IsProbabilityMeasure ν_ξ] :
    MonotoneOn (offspringPgf ν_ξ) (Icc 0 1) := by
  intro s hs t ht hst
  have hints := TauCeti.Probability.integrable_pow_of_abs_le_one (μ := ν_ξ) aemeasurable_id
    (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)
  have hintt := TauCeti.Probability.integrable_pow_of_abs_le_one (μ := ν_ξ) aemeasurable_id
    (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
  rw [offspringPgf_def, offspringPgf_def,
    TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
  exact integral_mono hints hintt fun n ↦ pow_le_pow_left₀ hs.1 hst n

lemma monotoneOn_immigrantPgf (ν_I : Measure ℕ) [IsProbabilityMeasure ν_I] :
    MonotoneOn (immigrantPgf ν_I) (Icc 0 1) := by
  intro s hs t ht hst
  have hints := TauCeti.Probability.integrable_pow_of_abs_le_one (μ := ν_I) aemeasurable_id
    (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)
  have hintt := TauCeti.Probability.integrable_pow_of_abs_le_one (μ := ν_I) aemeasurable_id
    (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
  rw [immigrantPgf_def, immigrantPgf_def,
    TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
  exact integral_mono hints hintt fun n ↦ pow_le_pow_left₀ hs.1 hst n

lemma continuousOn_offspringPgf_Ico (ν_ξ : Measure ℕ) [IsProbabilityMeasure ν_ξ] :
    ContinuousOn (offspringPgf ν_ξ) (Ico 0 1) := by
  intro s hs
  have hmem : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  exact ((TauCeti.Probability.analyticOnNhd_pgf ν_ξ s hmem).continuousAt).continuousWithinAt

lemma continuousOn_immigrantPgf_Ico (ν_I : Measure ℕ) [IsProbabilityMeasure ν_I] :
    ContinuousOn (immigrantPgf ν_I) (Ico 0 1) := by
  intro s hs
  have hmem : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  exact ((TauCeti.Probability.analyticOnNhd_pgf ν_I s hmem).continuousAt).continuousWithinAt

lemma offspringPgf_sub_id_pos {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    0 < offspringPgf ν_ξ s - s := by
  obtain ⟨_, _, _, _, hLpos, hf⟩ := hoff
  rw [hf s hs, add_sub_cancel_left]
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hx : 1 ≤ 1 / (1 - s) := (one_le_div h1s).mpr (by linarith [hs.1])
  exact mul_pos (Real.rpow_pos_of_pos h1s _) (hLpos _ hx)

lemma continuousOn_inv_offspringPgf_sub_id {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) :
    ContinuousOn (fun u ↦ 1 / (offspringPgf ν_ξ u - u)) (Ico 0 1) := by
  have : IsProbabilityMeasure ν_ξ := hoff.1
  refine ContinuousOn.div continuousOn_const
    ((continuousOn_offspringPgf_Ico ν_ξ).sub continuousOn_id) ?_
  intro u hu
  exact (offspringPgf_sub_id_pos hoff hu).ne'

/-! ### 3. Invariant Measure Generating Function $U$, Scale $V$, and Inverse $W$ -/

/-- The invariant measure generating function $U(s) = \int_0^s \frac{\mathrm{d}u}{f(u) - u}$ for
$s \in [0, 1)$. -/
noncomputable def invariantMeasurePgf (ν_ξ : Measure ℕ) (s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, 1 / (offspringPgf ν_ξ u - u)

/-- Definitional unfolding of `invariantMeasurePgf`. -/
lemma invariantMeasurePgf_def (ν_ξ : Measure ℕ) (s : ℝ) :
    invariantMeasurePgf ν_ξ s = ∫ u in (0 : ℝ)..s, 1 / (offspringPgf ν_ξ u - u) := rfl

/-- The scale function $V(x) = U(1 - 1/x)$ for $x \ge 1$. -/
noncomputable def scaleV (ν_ξ : Measure ℕ) (x : ℝ) : ℝ :=
  invariantMeasurePgf ν_ξ (1 - 1 / x)

/-- Definitional unfolding of `scaleV`. -/
lemma scaleV_def (ν_ξ : Measure ℕ) (x : ℝ) :
    scaleV ν_ξ x = invariantMeasurePgf ν_ξ (1 - 1 / x) := rfl

lemma scaleV_one (ν_ξ : Measure ℕ) : scaleV ν_ξ 1 = 0 := by
  simp [scaleV_def, invariantMeasurePgf_def]

lemma hasDerivAt_invariantMeasurePgf {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (invariantMeasurePgf ν_ξ) (1 / (offspringPgf ν_ξ s - s)) s := by
  have hcont := continuousOn_inv_offspringPgf_sub_id hoff
  have hsub : Icc (0 : ℝ) s ⊆ Ico 0 1 := fun _ h ↦ ⟨h.1, h.2.trans_lt hs.2⟩
  have hint : IntervalIntegrable (fun u ↦ 1 / (offspringPgf ν_ξ u - u)) volume 0 s :=
    (hcont.mono hsub).intervalIntegrable_of_Icc hs.1.le
  have hcont_ioo : ContinuousOn (fun u ↦ 1 / (offspringPgf ν_ξ u - u)) (Ioo 0 1) :=
    hcont.mono Ioo_subset_Ico_self
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hcont_ioo.stronglyMeasurableAtFilter isOpen_Ioo (μ := volume) s hs)
    (hcont_ioo.continuousAt (isOpen_Ioo.mem_nhds hs))

private lemma continuousOn_intervalIntegral_of_continuousOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun x ↦ ∫ t in a..x, f t) (Icc a b) := by
  have h1 : ContinuousOn (fun x ↦ ∫ t in Icc a x, f t) (Icc a b) :=
    intervalIntegral.continuousOn_primitive_Icc hf.integrableOn_Icc
  refine h1.congr fun x hx ↦ ?_
  dsimp only
  rw [intervalIntegral.integral_of_le hx.1, ← MeasureTheory.integral_Icc_eq_integral_Ioc]

private lemma eq_of_hasDerivAt_eq_zero_of_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) :
    f b = f a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt hcont hderiv
    have hsub : b - a ≠ 0 := (sub_pos.mpr hlt).ne'
    have h0 : (f b - f a) / (b - a) = 0 := hc.symm
    have h1 := (div_eq_zero_iff.mp h0).resolve_right hsub
    linarith

private lemma continuousOn_invariantMeasurePgf {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) :
    ContinuousOn (invariantMeasurePgf ν_ξ) (Ico 0 1) := by
  intro s hs
  obtain ⟨b, hsb, hb1⟩ := exists_between hs.2
  have hsub : Icc (0 : ℝ) b ⊆ Ico 0 1 := fun _ h ↦ ⟨h.1, h.2.trans_lt hb1⟩
  have h1 := continuousOn_intervalIntegral_of_continuousOn
    ((continuousOn_inv_offspringPgf_sub_id hoff).mono hsub)
  have hmem : Icc (0 : ℝ) b ∈ 𝓝[Ico 0 1] s := by
    rw [mem_nhdsWithin]
    refine ⟨Iio b, isOpen_Iio, hsb, fun u hu ↦ ⟨hu.2.1, hu.1.le⟩⟩
  exact (h1 s ⟨hs.1, hsb.le⟩).mono_of_mem_nhdsWithin hmem

/-- Change of variables $u = 1 - 1/v$ expressing
$V(x) = \int_1^x v^{\gamma - 1} / L(v)\,\mathrm{d}v$ for all $x \ge 1$. -/
theorem scaleV_eq_integral {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {x : ℝ} (hx : 1 ≤ x) :
    scaleV ν_ξ x = ∫ v in (1 : ℝ)..x, v ^ (γ - 1) / L v := by
  have ⟨_, _, _, hLcont, hLpos, hf⟩ := hoff
  let F₁ : ℝ → ℝ := scaleV ν_ξ
  let F₂ : ℝ → ℝ := fun t ↦ ∫ v in (1 : ℝ)..t, v ^ (γ - 1) / L v
  have hcont₂ : ContinuousOn (fun v ↦ v ^ (γ - 1) / L v) (Ici 1) := by
    refine ContinuousOn.div ?_ hLcont (fun v hv ↦ (hLpos v hv).ne')
    intro v hv
    exact (Real.continuousAt_rpow_const v (γ - 1)
      (Or.inl (zero_lt_one.trans_le hv).ne')).continuousWithinAt
  have hφ_cont : ContinuousOn (fun t : ℝ ↦ 1 - 1 / t) (Ici 1) :=
    continuousOn_const.sub (continuousOn_const.div continuousOn_id fun t ht ↦
      (zero_lt_one.trans_le ht).ne')
  have hφ_maps : MapsTo (fun t : ℝ ↦ 1 - 1 / t) (Ici 1) (Ico 0 1) := fun t ht ↦ by
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    refine ⟨sub_nonneg.mpr ((div_le_one ht0).mpr ht), ?_⟩
    linarith [div_pos zero_lt_one ht0]
  have hF₁_cont : ContinuousOn F₁ (Ici 1) :=
    (continuousOn_invariantMeasurePgf hoff).comp hφ_cont hφ_maps
  have hF₂_cont : ContinuousOn F₂ (Ici 1) := by
    intro t ht
    obtain ⟨b, htb⟩ := exists_gt t
    have hsub : Icc (1 : ℝ) b ⊆ Ici 1 := fun _ h ↦ h.1
    have h1 := continuousOn_intervalIntegral_of_continuousOn (hcont₂.mono hsub)
    have hmem : Icc (1 : ℝ) b ∈ 𝓝[Ici 1] t := by
      rw [mem_nhdsWithin]
      refine ⟨Iio b, isOpen_Iio, htb, fun u hu ↦ ⟨hu.2, hu.1.le⟩⟩
    exact (h1 t ⟨ht, htb.le⟩).mono_of_mem_nhdsWithin hmem
  have hderiv_eq : ∀ t ∈ Ioo (1 : ℝ) x, HasDerivAt (fun s ↦ F₁ s - F₂ s) 0 t := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans ht.1
    have hφ_deriv : HasDerivAt (fun s : ℝ ↦ 1 - 1 / s) (1 / t ^ 2) t := by
      have hinv := (hasDerivAt_id t).inv ht0.ne'
      convert (hasDerivAt_const t (1 : ℝ)).sub hinv using 1
      · ext s; simp [one_div]
      · simp [one_div]; ring
    have hφ_mem : 1 - 1 / t ∈ Ioo (0 : ℝ) 1 :=
      ⟨sub_pos.mpr ((div_lt_one ht0).mpr ht.1), by linarith [div_pos zero_lt_one ht0]⟩
    have h1 := (hasDerivAt_invariantMeasurePgf hoff hφ_mem).comp t hφ_deriv
    have hval : 1 / (offspringPgf ν_ξ (1 - 1 / t) - (1 - 1 / t)) * (1 / t ^ 2) =
        t ^ (γ - 1) / L t := by
      have hmem_ico : 1 - 1 / t ∈ Ico (0 : ℝ) 1 := ⟨hφ_mem.1.le, hφ_mem.2⟩
      rw [hf _ hmem_ico]
      have hsub : 1 - (1 - 1 / t) = t⁻¹ := by ring
      have hinv_inv : 1 / t⁻¹ = t := by rw [one_div, inv_inv]
      rw [add_sub_cancel_left, hsub, hinv_inv, Real.inv_rpow ht0.le,
        Real.rpow_add ht0, Real.rpow_one]
      have hLt : L t ≠ 0 := (hLpos t ht.1.le).ne'
      have ht_pow : t ^ γ ≠ 0 := (Real.rpow_pos_of_pos ht0 γ).ne'
      rw [Real.rpow_sub ht0, Real.rpow_one]
      field_simp [ht0.ne', hLt, ht_pow]
    rw [hval] at h1
    have hsub : Icc (1 : ℝ) t ⊆ Ici 1 := fun _ h ↦ h.1
    have hint₂ : IntervalIntegrable (fun v ↦ v ^ (γ - 1) / L v) volume 1 t :=
      (hcont₂.mono hsub).intervalIntegrable_of_Icc ht.1.le
    have hcont_ioi : ContinuousOn (fun v ↦ v ^ (γ - 1) / L v) (Ioi 1) :=
      hcont₂.mono Ioi_subset_Ici_self
    have h2 : HasDerivAt F₂ (t ^ (γ - 1) / L t) t :=
      intervalIntegral.integral_hasDerivAt_right hint₂
        (hcont_ioi.stronglyMeasurableAtFilter isOpen_Ioi (μ := volume) t ht.1)
        (hcont_ioi.continuousAt (isOpen_Ioi.mem_nhds ht.1))
    have hsub12 : HasDerivAt (fun s ↦ F₁ s - F₂ s)
        (t ^ (γ - 1) / L t - t ^ (γ - 1) / L t) t := h1.sub h2
    rw [sub_self] at hsub12
    exact hsub12
  have hconst' : F₁ x - F₂ x = F₁ 1 - F₂ 1 := eq_of_hasDerivAt_eq_zero_of_le hx
    ((hF₁_cont.sub hF₂_cont).mono fun _ h ↦ h.1) hderiv_eq
  have h0 : F₁ 1 - F₂ 1 = 0 := by simp [F₁, F₂, scaleV_one]
  dsimp only [F₁, F₂] at hconst' h0
  linarith

lemma continuousOn_scaleV {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) :
    ContinuousOn (scaleV ν_ξ) (Ici 1) := by
  have ⟨_, _, _, hLcont, hLpos, _⟩ := hoff
  have hcont₂ : ContinuousOn (fun v ↦ v ^ (γ - 1) / L v) (Ici 1) := by
    refine ContinuousOn.div ?_ hLcont (fun v hv ↦ (hLpos v hv).ne')
    intro v hv
    exact (Real.continuousAt_rpow_const v (γ - 1)
      (Or.inl (zero_lt_one.trans_le hv).ne')).continuousWithinAt
  have h_eq : EqOn (scaleV ν_ξ) (fun x ↦ ∫ v in (1 : ℝ)..x, v ^ (γ - 1) / L v) (Ici 1) :=
    fun x hx ↦ scaleV_eq_integral hoff hx
  refine ContinuousOn.congr ?_ h_eq
  intro x hx
  obtain ⟨b, hxb⟩ := exists_gt x
  have hsub : Icc (1 : ℝ) b ⊆ Ici 1 := fun _ h ↦ h.1
  have h1 := continuousOn_intervalIntegral_of_continuousOn (hcont₂.mono hsub)
  have hmem : Icc (1 : ℝ) b ∈ 𝓝[Ici 1] x := by
    rw [mem_nhdsWithin]
    refine ⟨Iio b, isOpen_Iio, hxb, fun u hu ↦ ⟨hu.2, hu.1.le⟩⟩
  exact (h1 x ⟨hx, hxb.le⟩).mono_of_mem_nhdsWithin hmem

lemma hasDerivAt_scaleV {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (scaleV ν_ξ) (x ^ (γ - 1) / L x) x := by
  have ⟨_, _, _, hLcont, hLpos, _⟩ := hoff
  have hcont₂ : ContinuousOn (fun v ↦ v ^ (γ - 1) / L v) (Ici 1) := by
    refine ContinuousOn.div ?_ hLcont (fun v hv ↦ (hLpos v hv).ne')
    intro v hv
    exact (Real.continuousAt_rpow_const v (γ - 1)
      (Or.inl (zero_lt_one.trans_le hv).ne')).continuousWithinAt
  have hsub : Icc (1 : ℝ) x ⊆ Ici 1 := fun _ h ↦ h.1
  have hint₂ : IntervalIntegrable (fun v ↦ v ^ (γ - 1) / L v) volume 1 x :=
    (hcont₂.mono hsub).intervalIntegrable_of_Icc hx.le
  have hcont_ioi : ContinuousOn (fun v ↦ v ^ (γ - 1) / L v) (Ioi 1) :=
    hcont₂.mono Ioi_subset_Ici_self
  have hderiv := intervalIntegral.integral_hasDerivAt_right hint₂
    (hcont_ioi.stronglyMeasurableAtFilter isOpen_Ioi (μ := volume) x hx)
    (hcont_ioi.continuousAt (isOpen_Ioi.mem_nhds hx))
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ici_mem_nhds hx] with t ht
  exact scaleV_eq_integral hoff ht

lemma strictMonoOn_scaleV {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) :
    StrictMonoOn (scaleV ν_ξ) (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) (continuousOn_scaleV hoff) ?_
  rw [interior_Ici]; intro x (hx : 1 < x)
  rw [(hasDerivAt_scaleV hoff hx).deriv]
  exact div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _) (hoff.2.2.2.2.1 x hx.le)

lemma scaleV_nonneg {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ scaleV ν_ξ x := by
  rw [← scaleV_one ν_ξ]
  exact (strictMonoOn_scaleV hoff).monotoneOn Set.self_mem_Ici hx hx

lemma tendsto_scaleV_atTop {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) :
    Tendsto (scaleV ν_ξ) atTop atTop := by
  have ⟨_, hγ, hLsv, hLcont, hLpos, _⟩ := hoff
  let L₁ : ℝ → ℝ := fun u ↦ 1 / L (max 1 u)
  have hL₁_eq : ∀ u ≥ (1 : ℝ), L₁ u = 1 / L u := fun u hu ↦ by
    dsimp only [L₁]; rw [max_eq_right hu]
  have hL₁_sv : Asymptotics.IsSlowlyVarying L₁ :=
    hLsv.inv.congr ((eventually_ge_atTop (1 : ℝ)).mono fun u hu ↦ by
      dsimp only [Pi.inv_apply]; rw [← one_div, hL₁_eq u hu])
  have hL₁_cont : Continuous L₁ := by
    refine Continuous.div continuous_const ?_ fun u ↦ (hLpos _ (le_max_left 1 u)).ne'
    exact hLcont.comp_continuous (continuous_const.max continuous_id) fun u ↦ le_max_left 1 u
  have hL₁_meas : Measurable L₁ := hL₁_cont.measurable
  have hloc : LocallyIntegrableOn (fun u ↦ u ^ (γ - 1) * L₁ u) (Ici 1) volume := by
    refine ContinuousOn.locallyIntegrableOn ?_ isClosed_Ici.measurableSet
    refine ContinuousOn.mul ?_ hL₁_cont.continuousOn
    intro u hu
    exact (Real.continuousAt_rpow_const u (γ - 1)
      (Or.inl (zero_lt_one.trans_le hu).ne')).continuousWithinAt
  have heq := hL₁_sv.isEquivalent_integral_rpow_mul hL₁_meas
    (by linarith [hγ.1] : -1 < γ - 1) zero_lt_one hloc
  rw [sub_add_cancel] at heq
  have heq' : (scaleV ν_ξ) ~[atTop] (fun x ↦ x ^ γ * L₁ x / γ) := by
    refine Asymptotics.IsEquivalent.trans ?_ heq
    refine Filter.EventuallyEq.isEquivalent ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [scaleV_eq_integral hoff hx]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hx] at hu
    rw [hL₁_eq u hu.1, mul_one_div]
  have hlim : Tendsto (fun x ↦ x ^ γ * L₁ x / γ) atTop atTop :=
    (hL₁_sv.tendsto_rpow_mul_atTop hL₁_meas hγ.1).atTop_div_const hγ.1
  exact Asymptotics.IsEquivalent.tendsto_atTop heq'.symm hlim

/-- The inverse function $W(y)$ of the scale function $V(x)$ on $[0, \infty) \to [1, \infty)$. -/
noncomputable def invScaleW (ν_ξ : Measure ℕ) (y : ℝ) : ℝ :=
  sInf {x : ℝ | 1 ≤ x ∧ y ≤ scaleV ν_ξ x}

/-- Definitional unfolding of `invScaleW`. -/
lemma invScaleW_def (ν_ξ : Measure ℕ) (y : ℝ) :
    invScaleW ν_ξ y = sInf {x : ℝ | 1 ≤ x ∧ y ≤ scaleV ν_ξ x} := rfl

lemma exists_scaleV_eq {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {y : ℝ} (hy : 0 ≤ y) :
    ∃ x ≥ (1 : ℝ), scaleV ν_ξ x = y := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_scaleV_atTop hoff).eventually_ge_atTop y)
  let X := max (1 : ℝ) M
  have hX1 : 1 ≤ X := le_max_left _ _
  have hy_mem : y ∈ Icc (scaleV ν_ξ 1) (scaleV ν_ξ X) := by
    rw [scaleV_one]
    exact ⟨hy, hM X (le_max_right _ _)⟩
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hX1
    ((continuousOn_scaleV hoff).mono fun _ h ↦ h.1) hy_mem
  exact ⟨x, hx.1, hxy⟩

lemma one_le_invScaleW {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {y : ℝ} (hy : 0 ≤ y) :
    1 ≤ invScaleW ν_ξ y := by
  obtain ⟨x₀, hx₀, hxy₀⟩ := exists_scaleV_eq hoff hy
  rw [invScaleW_def]
  exact le_csInf ⟨x₀, hx₀, hxy₀.ge⟩ fun _ hx ↦ hx.1

lemma scaleV_invScaleW {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {y : ℝ} (hy : 0 ≤ y) :
    scaleV ν_ξ (invScaleW ν_ξ y) = y := by
  obtain ⟨x₀, hx₀, hxy₀⟩ := exists_scaleV_eq hoff hy
  have huniq : invScaleW ν_ξ y = x₀ := by
    rw [invScaleW_def]
    refine le_antisymm (csInf_le ⟨1, fun _ hx ↦ hx.1⟩ ⟨hx₀, hxy₀.ge⟩) ?_
    refine le_csInf ⟨x₀, hx₀, hxy₀.ge⟩ fun x hx ↦ ?_
    by_contra hlt
    push Not at hlt
    have : scaleV ν_ξ x < scaleV ν_ξ x₀ := strictMonoOn_scaleV hoff hx.1 hx₀ hlt
    linarith [hx.2]
  rw [huniq, hxy₀]

lemma invScaleW_scaleV {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {x : ℝ} (hx : 1 ≤ x) :
    invScaleW ν_ξ (scaleV ν_ξ x) = x := by
  have hy : 0 ≤ scaleV ν_ξ x := scaleV_nonneg hoff hx
  exact (strictMonoOn_scaleV hoff).injOn (one_le_invScaleW hoff hy) hx
    (scaleV_invScaleW hoff hy)

lemma invScaleW_zero {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) :
    invScaleW ν_ξ 0 = 1 := by
  rw [← scaleV_one ν_ξ]
  exact invScaleW_scaleV hoff le_rfl

lemma strictMonoOn_invScaleW {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) :
    StrictMonoOn (invScaleW ν_ξ) (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hle
  push Not at hle
  have : scaleV ν_ξ (invScaleW ν_ξ y₂) ≤ scaleV ν_ξ (invScaleW ν_ξ y₁) :=
    (strictMonoOn_scaleV hoff).monotoneOn (one_le_invScaleW hoff hy₂)
      (one_le_invScaleW hoff hy₁) hle
  rw [scaleV_invScaleW hoff hy₂, scaleV_invScaleW hoff hy₁] at this
  linarith

lemma continuousOn_invScaleW {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) :
    ContinuousOn (invScaleW ν_ξ) (Ici 0) := by
  intro y (hy : 0 ≤ y)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let x := invScaleW ν_ξ y
  have hx1 : 1 ≤ x := one_le_invScaleW hoff hy
  let x₂ := x + ε / 2
  have hxx₂ : x < x₂ := by dsimp only [x₂]; linarith
  have hy₂ : y < scaleV ν_ξ x₂ := by
    rw [← scaleV_invScaleW hoff hy]
    exact strictMonoOn_scaleV hoff hx1 (hx1.trans hxx₂.le) hxx₂
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · refine ⟨scaleV ν_ξ x₂, by linarith [scaleV_one ν_ξ], fun z (hz : 0 ≤ z) hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hz] at hdist
    have hWz_ge : 1 ≤ invScaleW ν_ξ z := one_le_invScaleW hoff hz
    have hWz_lt : invScaleW ν_ξ z < x₂ := by
      have h := strictMonoOn_invScaleW hoff hz (hy.trans hy₂.le) hdist
      rwa [invScaleW_scaleV hoff (hx1.trans hxx₂.le)] at h
    rw [Real.dist_eq, invScaleW_zero hoff, abs_of_nonneg (by linarith)]
    dsimp only [x₂, x] at hWz_lt
    rw [invScaleW_zero hoff] at hWz_lt
    linarith
  · have hx_gt1 : 1 < x := by
      rw [← invScaleW_zero hoff]
      exact strictMonoOn_invScaleW hoff le_rfl hy hy_pos
    let x₁ := max 1 (x - ε / 2)
    have hx₁_ge : 1 ≤ x₁ := le_max_left _ _
    have hx₁_lt : x₁ < x := max_lt hx_gt1 (by linarith)
    have hy₁ : scaleV ν_ξ x₁ < y := by
      rw [← scaleV_invScaleW hoff hy]
      exact strictMonoOn_scaleV hoff hx₁_ge hx1 hx₁_lt
    refine ⟨min (y - scaleV ν_ξ x₁) (scaleV ν_ξ x₂ - y),
      lt_min (sub_pos.mpr hy₁) (sub_pos.mpr hy₂), fun z (hz : 0 ≤ z) hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist
    have hlt1 : scaleV ν_ξ x₁ < z := by
      have h1 := (lt_min_iff.mp (neg_lt.mp hdist.1)).1
      linarith
    have hlt2 : z < scaleV ν_ξ x₂ := by
      have h2 := (lt_min_iff.mp hdist.2).2
      linarith
    have hW_gt : x₁ < invScaleW ν_ξ z := by
      have h := strictMonoOn_invScaleW hoff (scaleV_nonneg hoff hx₁_ge) hz hlt1
      rwa [invScaleW_scaleV hoff hx₁_ge] at h
    have hW_lt : invScaleW ν_ξ z < x₂ := by
      have h := strictMonoOn_invScaleW hoff hz (scaleV_nonneg hoff (hx1.trans hxx₂.le)) hlt2
      rwa [invScaleW_scaleV hoff (hx1.trans hxx₂.le)] at h
    rw [Real.dist_eq, abs_lt]
    have hx₁_ge2 : x - ε / 2 ≤ x₁ := le_max_right _ _
    dsimp only [x₂] at hW_lt
    constructor <;> linarith

lemma tendsto_invScaleW_atTop {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) :
    Tendsto (invScaleW ν_ξ) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M
  let X := max (1 : ℝ) M
  refine ⟨scaleV ν_ξ X, fun y hy ↦ ?_⟩
  have hy0 : 0 ≤ y := (scaleV_nonneg hoff (le_max_left _ _)).trans hy
  have hle := (strictMonoOn_invScaleW hoff).monotoneOn
    (scaleV_nonneg hoff (le_max_left _ _)) hy0 hy
  rw [invScaleW_scaleV hoff (le_max_left _ _)] at hle
  exact (le_max_right _ _).trans hle

lemma hasDerivAt_invScaleW {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (invScaleW ν_ξ)
      (L (invScaleW ν_ξ y) / (invScaleW ν_ξ y) ^ (γ - 1)) y := by
  have hx1 : 1 < invScaleW ν_ξ y := by
    rw [← invScaleW_zero hoff]
    exact strictMonoOn_invScaleW hoff le_rfl hy.le hy
  have hx0 : 0 < invScaleW ν_ξ y := zero_lt_one.trans hx1
  have hV_deriv := hasDerivAt_scaleV hoff hx1
  have hV_ne : (invScaleW ν_ξ y) ^ (γ - 1) / L (invScaleW ν_ξ y) ≠ 0 :=
    (div_pos (Real.rpow_pos_of_pos hx0 _) (hoff.2.2.2.2.1 _ hx1.le)).ne'
  have hinv_eq : ∀ᶠ z in 𝓝 y, scaleV ν_ξ (invScaleW ν_ξ z) = z := by
    filter_upwards [Ioi_mem_nhds hy] with z (hz : 0 < z)
    exact scaleV_invScaleW hoff hz.le
  have hW_cont : ContinuousAt (invScaleW ν_ξ) y :=
    (continuousOn_invScaleW hoff).continuousAt (Ici_mem_nhds hy)
  have h := hV_deriv.of_local_left_inverse hW_cont hV_ne hinv_eq
  convert h using 1
  rw [inv_div]

/-! ### 4. Branching Generating Function $F(t; s)$ and Kolmogorov Backward Equation -/

/-- The critical Markov branching probability generating function $F(t; s) = \mathbf{E}[s^{Z(t)}
\mid Z(0) = 1]$ for $t \ge 0$ and $s \in [0, 1]$, defined explicitly via the scale $V$ and
inverse $W$ by $F(t; s) = 1 - 1 / W(\mu t + V(1 / (1 - s)))$ for $s < 1$ and $F(t; 1) = 1$. -/
noncomputable def branchingPgf (μ : ℝ) (ν_ξ : Measure ℕ) (t s : ℝ) : ℝ :=
  if s < 1 then 1 - 1 / invScaleW ν_ξ (μ * t + scaleV ν_ξ (1 / (1 - s))) else 1

/-- Definitional unfolding of `branchingPgf`. -/
lemma branchingPgf_def (μ : ℝ) (ν_ξ : Measure ℕ) (t s : ℝ) :
    branchingPgf μ ν_ξ t s =
      if s < 1 then 1 - 1 / invScaleW ν_ξ (μ * t + scaleV ν_ξ (1 / (1 - s))) else 1 := rfl

lemma branchingPgf_one_right (μ : ℝ) (ν_ξ : Measure ℕ) (t : ℝ) :
    branchingPgf μ ν_ξ t 1 = 1 := by
  simp [branchingPgf_def]

lemma branchingPgf_of_lt_one (μ : ℝ) (ν_ξ : Measure ℕ) (t : ℝ) {s : ℝ} (hs : s < 1) :
    branchingPgf μ ν_ξ t s =
      1 - 1 / invScaleW ν_ξ (μ * t + scaleV ν_ξ (1 / (1 - s))) := by
  simp [branchingPgf_def, hs]

lemma branchingPgf_zero_left {μ : ℝ} {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    branchingPgf μ ν_ξ 0 s = s := by
  rcases eq_or_lt_of_le hs1 with rfl | hlt
  · exact branchingPgf_one_right μ ν_ξ 0
  · rw [branchingPgf_of_lt_one μ ν_ξ 0 hlt, mul_zero, zero_add]
    have hx : 1 ≤ 1 / (1 - s) := (one_le_div (sub_pos.mpr hlt)).mpr (by linarith)
    rw [invScaleW_scaleV hoff hx, one_div_one_div]
    ring

lemma branchingPgf_mem_Ico {μ : ℝ} (hμ : 0 < μ) {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {t s : ℝ} (ht : 0 ≤ t)
    (hs : s ∈ Ico (0 : ℝ) 1) :
    branchingPgf μ ν_ξ t s ∈ Ico (0 : ℝ) 1 := by
  rw [branchingPgf_of_lt_one μ ν_ξ t hs.2]
  have hx : 1 ≤ 1 / (1 - s) := (one_le_div (sub_pos.mpr hs.2)).mpr (by linarith [hs.1])
  have hy : 0 ≤ μ * t + scaleV ν_ξ (1 / (1 - s)) :=
    add_nonneg (mul_nonneg hμ.le ht) (scaleV_nonneg hoff hx)
  have hW : 1 ≤ invScaleW ν_ξ (μ * t + scaleV ν_ξ (1 / (1 - s))) := one_le_invScaleW hoff hy
  have hW0 : 0 < invScaleW ν_ξ (μ * t + scaleV ν_ξ (1 / (1 - s))) := zero_lt_one.trans_le hW
  exact ⟨sub_nonneg.mpr ((div_le_one hW0).mpr hW), by linarith [div_pos zero_lt_one hW0]⟩

lemma branchingPgf_nonneg {μ : ℝ} (hμ : 0 < μ) {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {t s : ℝ} (ht : 0 ≤ t)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ branchingPgf μ ν_ξ t s := by
  rcases eq_or_lt_of_le hs1 with rfl | hlt
  · rw [branchingPgf_one_right]; exact zero_le_one
  · exact (branchingPgf_mem_Ico hμ hoff ht ⟨hs0, hlt⟩).1

lemma branchingPgf_le_one {μ : ℝ} (hμ : 0 < μ) {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {t s : ℝ} (ht : 0 ≤ t)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    branchingPgf μ ν_ξ t s ≤ 1 := by
  rcases eq_or_lt_of_le hs1 with rfl | hlt
  · rw [branchingPgf_one_right]
  · exact (branchingPgf_mem_Ico hμ hoff ht ⟨hs0, hlt⟩).2.le

/-- Scale identity: for $t \ge 0$ and $s \in [0, 1)$,
$(1 - F(t; s))^{-1} = W(\mu t + V((1 - s)^{-1}))$. -/
theorem one_div_one_sub_branchingPgf {μ : ℝ} (hμ : 0 < μ) {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {t s : ℝ} (ht : 0 ≤ t)
    (hs : s ∈ Ico (0 : ℝ) 1) :
    1 / (1 - branchingPgf μ ν_ξ t s) =
      invScaleW ν_ξ (μ * t + scaleV ν_ξ (1 / (1 - s))) := by
  rw [branchingPgf_of_lt_one μ ν_ξ t hs.2]
  have hx : 1 ≤ 1 / (1 - s) := (one_le_div (sub_pos.mpr hs.2)).mpr (by linarith [hs.1])
  have hy : 0 ≤ μ * t + scaleV ν_ξ (1 / (1 - s)) :=
    add_nonneg (mul_nonneg hμ.le ht) (scaleV_nonneg hoff hx)
  have hW0 : invScaleW ν_ξ (μ * t + scaleV ν_ξ (1 / (1 - s))) ≠ 0 :=
    (zero_lt_one.trans_le (one_le_invScaleW hoff hy)).ne'
  rw [sub_sub_cancel, one_div_one_div]

/-- Extinction-probability scale identity: for $t \ge 0$,
$(1 - F(t; 0))^{-1} = W(\mu t)$. -/
theorem one_div_one_sub_branchingPgf_zero {μ : ℝ} (hμ : 0 < μ) {ν_ξ : Measure ℕ} {γ : ℝ}
    {L : ℝ → ℝ} (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {t : ℝ} (ht : 0 ≤ t) :
    1 / (1 - branchingPgf μ ν_ξ t 0) = invScaleW ν_ξ (μ * t) := by
  have h := one_div_one_sub_branchingPgf hμ hoff ht ⟨le_rfl, zero_lt_one⟩
  simpa only [sub_zero, div_one, scaleV_one, add_zero] using h

lemma monotoneOn_branchingPgf_left {μ : ℝ} (hμ : 0 < μ) {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    MonotoneOn (fun t ↦ branchingPgf μ ν_ξ t s) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ ht12
  dsimp only
  rcases eq_or_lt_of_le hs1 with rfl | hlt
  · simp [branchingPgf_one_right]
  · rw [branchingPgf_of_lt_one μ ν_ξ t₁ hlt, branchingPgf_of_lt_one μ ν_ξ t₂ hlt]
    have hx : 1 ≤ 1 / (1 - s) := (one_le_div (sub_pos.mpr hlt)).mpr (by linarith)
    have hy₁ : 0 ≤ μ * t₁ + scaleV ν_ξ (1 / (1 - s)) :=
      add_nonneg (mul_nonneg hμ.le ht₁) (scaleV_nonneg hoff hx)
    have hy₂ : 0 ≤ μ * t₂ + scaleV ν_ξ (1 / (1 - s)) :=
      add_nonneg (mul_nonneg hμ.le ht₂) (scaleV_nonneg hoff hx)
    have hWle := (strictMonoOn_invScaleW hoff).monotoneOn hy₁ hy₂ (by nlinarith)
    have hW1 : 0 < invScaleW ν_ξ (μ * t₁ + scaleV ν_ξ (1 / (1 - s))) :=
      zero_lt_one.trans_le (one_le_invScaleW hoff hy₁)
    linarith [one_div_le_one_div_of_le hW1 hWle]

lemma monotoneOn_branchingPgf_right {μ : ℝ} (hμ : 0 < μ) {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {t : ℝ} (ht : 0 ≤ t) :
    MonotoneOn (branchingPgf μ ν_ξ t) (Icc 0 1) := by
  intro s₁ hs₁ s₂ hs₂ hs12
  rcases eq_or_lt_of_le hs₂.2 with rfl | hlt₂
  · rw [branchingPgf_one_right]; exact branchingPgf_le_one hμ hoff ht hs₁.1 hs₁.2
  · have hlt₁ : s₁ < 1 := hs12.trans_lt hlt₂
    rw [branchingPgf_of_lt_one μ ν_ξ t hlt₁, branchingPgf_of_lt_one μ ν_ξ t hlt₂]
    have hx₁ : 1 ≤ 1 / (1 - s₁) := (one_le_div (sub_pos.mpr hlt₁)).mpr (by linarith [hs₁.1])
    have hx₂ : 1 ≤ 1 / (1 - s₂) := (one_le_div (sub_pos.mpr hlt₂)).mpr (by linarith [hs₂.1])
    have hxle : 1 / (1 - s₁) ≤ 1 / (1 - s₂) :=
      one_div_le_one_div_of_le (sub_pos.mpr hlt₂) (by linarith)
    have hVle := (strictMonoOn_scaleV hoff).monotoneOn hx₁ hx₂ hxle
    have hy₁ : 0 ≤ μ * t + scaleV ν_ξ (1 / (1 - s₁)) :=
      add_nonneg (mul_nonneg hμ.le ht) (scaleV_nonneg hoff hx₁)
    have hy₂ : 0 ≤ μ * t + scaleV ν_ξ (1 / (1 - s₂)) :=
      add_nonneg (mul_nonneg hμ.le ht) (scaleV_nonneg hoff hx₂)
    have hWle := (strictMonoOn_invScaleW hoff).monotoneOn hy₁ hy₂ (by linarith)
    have hW1 : 0 < invScaleW ν_ξ (μ * t + scaleV ν_ξ (1 / (1 - s₁))) :=
      zero_lt_one.trans_le (one_le_invScaleW hoff hy₁)
    linarith [one_div_le_one_div_of_le hW1 hWle]

/-- Kolmogorov backward differential equation: for $t > 0$ and $s \in [0, 1)$,
$\frac{\partial F(t; s)}{\partial t} = \mu [f(F(t; s)) - F(t; s)]$. -/
theorem hasDerivAt_branchingPgf {μ : ℝ} (hμ : 0 < μ) {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {t s : ℝ} (ht : 0 < t)
    (hs : s ∈ Ico (0 : ℝ) 1) :
    HasDerivAt (fun τ ↦ branchingPgf μ ν_ξ τ s)
      (μ * (offspringPgf ν_ξ (branchingPgf μ ν_ξ t s) - branchingPgf μ ν_ξ t s)) t := by
  have hx : 1 ≤ 1 / (1 - s) := (one_le_div (sub_pos.mpr hs.2)).mpr (by linarith [hs.1])
  let y₀ := scaleV ν_ξ (1 / (1 - s))
  have hy₀ : 0 ≤ y₀ := scaleV_nonneg hoff hx
  let y := μ * t + y₀
  have hy : 0 < y := by dsimp only [y]; nlinarith
  have hW_ge : 1 ≤ invScaleW ν_ξ y := one_le_invScaleW hoff hy.le
  have hW_pos : 0 < invScaleW ν_ξ y := zero_lt_one.trans_le hW_ge
  have hlin : HasDerivAt (fun τ ↦ μ * τ + y₀) μ t := by
    simpa using ((hasDerivAt_id t).const_mul μ).add_const y₀
  have hW_deriv : HasDerivAt (fun τ ↦ invScaleW ν_ξ (μ * τ + y₀))
      (L (invScaleW ν_ξ y) / (invScaleW ν_ξ y) ^ (γ - 1) * μ) t :=
    (hasDerivAt_invScaleW hoff hy).comp (h := fun τ ↦ μ * τ + y₀) t hlin
  have h1W_deriv : HasDerivAt (fun τ ↦ 1 - 1 / invScaleW ν_ξ (μ * τ + y₀))
      (0 - -(L (invScaleW ν_ξ y) / (invScaleW ν_ξ y) ^ (γ - 1) * μ) /
        (invScaleW ν_ξ y) ^ 2) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub (hW_deriv.inv hW_pos.ne') using 1
    ext τ; simp [one_div]
  have hF_mem : branchingPgf μ ν_ξ t s ∈ Ico (0 : ℝ) 1 :=
    branchingPgf_mem_Ico hμ hoff ht.le hs
  have hF_eq : branchingPgf μ ν_ξ t s = 1 - 1 / invScaleW ν_ξ y :=
    branchingPgf_of_lt_one μ ν_ξ t hs.2
  have hval : 0 - -(L (invScaleW ν_ξ y) / (invScaleW ν_ξ y) ^ (γ - 1) * μ) /
      (invScaleW ν_ξ y) ^ 2 =
      μ * (offspringPgf ν_ξ (branchingPgf μ ν_ξ t s) - branchingPgf μ ν_ξ t s) := by
    rw [hoff.2.2.2.2.2 _ hF_mem, add_sub_cancel_left, hF_eq]
    have h1F : 1 - (1 - 1 / invScaleW ν_ξ y) = (invScaleW ν_ξ y)⁻¹ := by ring
    have hinv_inv : 1 / (invScaleW ν_ξ y)⁻¹ = invScaleW ν_ξ y := by rw [one_div, inv_inv]
    rw [h1F, hinv_inv, Real.inv_rpow hW_pos.le, Real.rpow_add hW_pos, Real.rpow_one,
      Real.rpow_sub hW_pos, Real.rpow_one]
    have hWγ : (invScaleW ν_ξ y) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hW_pos γ).ne'
    field_simp [hW_pos.ne', hWγ]
    ring
  rw [hval] at h1W_deriv
  refine h1W_deriv.congr_of_eventuallyEq ?_
  filter_upwards with τ
  exact branchingPgf_of_lt_one μ ν_ξ τ hs.2

/-- Continuity of $t \mapsto F(t; s)$ on $[0, \infty)$ for every $s \in [0, 1]$. -/
lemma continuousOn_branchingPgf {μ : ℝ} (hμ : 0 < μ) {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun τ ↦ branchingPgf μ ν_ξ τ s) (Ici 0) := by
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · simp_rw [branchingPgf_one_right]; exact continuousOn_const
  · simp_rw [branchingPgf_of_lt_one μ ν_ξ _ hlt]
    have hx : 1 ≤ 1 / (1 - s) := (one_le_div (sub_pos.mpr hlt)).mpr (by linarith [hs.1])
    have hV0 : 0 ≤ scaleV ν_ξ (1 / (1 - s)) := scaleV_nonneg hoff hx
    have hW : ContinuousOn (fun τ ↦ invScaleW ν_ξ (μ * τ + scaleV ν_ξ (1 / (1 - s)))) (Ici 0) :=
      (continuousOn_invScaleW hoff).comp
        ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
        fun _ hτ ↦ add_nonneg (mul_nonneg hμ.le hτ) hV0
    refine continuousOn_const.sub (continuousOn_const.div hW fun _ hτ ↦ ?_)
    exact (zero_lt_one.trans_le
      (one_le_invScaleW hoff (add_nonneg (mul_nonneg hμ.le hτ) hV0))).ne'

/-- Uniqueness for the Kolmogorov backward differential equation: any
function $G : \mathbb{R} \to \mathbb{R}$ continuous on $[0, \infty)$ mapping $[0, \infty)$ into
$[0, 1)$ with $G(0) = s$ and $G'(t) = \mu [f(G(t)) - G(t)]$ for all $t > 0$ agrees with
`branchingPgf μ ν_ξ t s` for all $t \ge 0$. -/
theorem branchingPgf_unique {μ : ℝ} (hμ : 0 < μ) {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    {G : ℝ → ℝ} (hG0 : G 0 = s) (hG_mem : ∀ t ≥ (0 : ℝ), G t ∈ Ico (0 : ℝ) 1)
    (hG_cont : ContinuousOn G (Ici 0))
    (hG_deriv : ∀ t > (0 : ℝ),
      HasDerivAt G (μ * (offspringPgf ν_ξ (G t) - G t)) t) {t : ℝ} (ht : 0 ≤ t) :
    G t = branchingPgf μ ν_ξ t s := by
  let H : ℝ → ℝ := fun τ ↦ invariantMeasurePgf ν_ξ (G τ) - (invariantMeasurePgf ν_ξ s + μ * τ)
  have hH_cont : ContinuousOn H (Ici 0) :=
    ((continuousOn_invariantMeasurePgf hoff).comp hG_cont (fun τ hτ ↦ hG_mem τ hτ)).sub
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
  have hH_deriv : ∀ τ ∈ Ioo (0 : ℝ) t, HasDerivAt H 0 τ := by
    intro τ hτ
    have hGτ := hG_mem τ hτ.1.le
    rcases eq_or_lt_of_le hGτ.1 with hzero | hpos
    · exfalso
      have hmin : IsLocalMin G τ := by
        filter_upwards [Ici_mem_nhds hτ.1] with u hu
        rw [← hzero]; exact (hG_mem u hu).1
      have h0 := hmin.hasDerivAt_eq_zero (hG_deriv τ hτ.1)
      have hpos' : 0 < μ * (offspringPgf ν_ξ (G τ) - G τ) :=
        mul_pos hμ (offspringPgf_sub_id_pos hoff hGτ)
      linarith
    · have h1 := (hasDerivAt_invariantMeasurePgf hoff ⟨hpos, hGτ.2⟩).comp τ (hG_deriv τ hτ.1)
      have hsub_ne : offspringPgf ν_ξ (G τ) - G τ ≠ 0 :=
        (offspringPgf_sub_id_pos hoff hGτ).ne'
      have hval : 1 / (offspringPgf ν_ξ (G τ) - G τ) *
          (μ * (offspringPgf ν_ξ (G τ) - G τ)) = μ := by
        field_simp [hsub_ne]
      rw [hval] at h1
      have h2 : HasDerivAt (fun r ↦ invariantMeasurePgf ν_ξ s + μ * r) μ τ := by
        simpa using ((hasDerivAt_id τ).const_mul μ).const_add (invariantMeasurePgf ν_ξ s)
      have hsub : HasDerivAt
          (fun r ↦ invariantMeasurePgf ν_ξ (G r) - (invariantMeasurePgf ν_ξ s + μ * r))
          (μ - μ) τ := h1.sub h2
      simpa only [sub_self] using hsub
  have hH_const := eq_of_hasDerivAt_eq_zero_of_le ht
    (hH_cont.mono fun _ h ↦ h.1) hH_deriv
  have hH0 : H 0 = 0 := by dsimp only [H]; rw [hG0]; ring
  have hHt : invariantMeasurePgf ν_ξ (G t) = invariantMeasurePgf ν_ξ s + μ * t := by
    dsimp only [H] at hH_const; linarith
  have hxG : 1 ≤ 1 / (1 - G t) :=
    (one_le_div (sub_pos.mpr (hG_mem t ht).2)).mpr (by linarith [(hG_mem t ht).1])
  have hVG : scaleV ν_ξ (1 / (1 - G t)) = μ * t + scaleV ν_ξ (1 / (1 - s)) := by
    rw [scaleV_def, scaleV_def,
      show 1 - 1 / (1 / (1 - G t)) = G t by rw [one_div_one_div]; ring,
      show 1 - 1 / (1 / (1 - s)) = s by rw [one_div_one_div]; ring, hHt]
    ring
  have hWG := congrArg (invScaleW ν_ξ) hVG
  rw [invScaleW_scaleV hoff hxG] at hWG
  rw [branchingPgf_of_lt_one μ ν_ξ t hs.2, ← hWG, one_div_one_div]
  ring

/-- Existence and uniqueness for the Kolmogorov backward equation: for every
$s \in [0, 1)$, $t \mapsto F(t; s)$ satisfies $F(0; s) = s$, maps $[0, \infty)$ into $[0, 1)$,
is continuous on $[0, \infty)$, solves $F'(t; s) = \mu [f(F(t; s)) - F(t; s)]$ for all $t > 0$,
and is the unique function on $[0, \infty)$ with these properties. -/
theorem branchingPgf_backward_solution {μ : ℝ} (hμ : 0 < μ) {ν_ξ : Measure ℕ} {γ : ℝ}
    {L : ℝ → ℝ} (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    branchingPgf μ ν_ξ 0 s = s ∧
      (∀ t ≥ (0 : ℝ), branchingPgf μ ν_ξ t s ∈ Ico (0 : ℝ) 1) ∧
      ContinuousOn (fun τ ↦ branchingPgf μ ν_ξ τ s) (Ici 0) ∧
      (∀ t > (0 : ℝ), HasDerivAt (fun τ ↦ branchingPgf μ ν_ξ τ s)
        (μ * (offspringPgf ν_ξ (branchingPgf μ ν_ξ t s) - branchingPgf μ ν_ξ t s)) t) ∧
      ∀ G : ℝ → ℝ, G 0 = s → (∀ t ≥ (0 : ℝ), G t ∈ Ico (0 : ℝ) 1) →
        ContinuousOn G (Ici 0) →
        (∀ t > (0 : ℝ), HasDerivAt G (μ * (offspringPgf ν_ξ (G t) - G t)) t) →
        ∀ t ≥ (0 : ℝ), G t = branchingPgf μ ν_ξ t s :=
  ⟨branchingPgf_zero_left hoff hs.1 hs.2.le,
   fun _ hτ ↦ branchingPgf_mem_Ico hμ hoff hτ hs,
   continuousOn_branchingPgf hμ hoff ⟨hs.1, hs.2.le⟩,
   fun _ hτ ↦ hasDerivAt_branchingPgf hμ hoff hτ hs,
   fun _ hG0 hG_mem hG_cont hG_deriv _ ht ↦
     branchingPgf_unique hμ hoff hs hG0 hG_mem hG_cont hG_deriv ht⟩

end Papers.arxiv_2501_02277
