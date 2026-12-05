module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nolbert Morales and Edward A. Turner, "Generalized Quasispecies Model with Time Delays and Periodic
Fluctuations in Replication", arXiv:2508.12424 (arXiv:2508.12424v1),
https://arxiv.org/abs/2508.12424. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2508_12424/README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Papers.arxiv_2508_12424.Model
public import Papers.arxiv_2508_12424.PeriodicOperators

import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Two-Species Mutation Matrix and Nemytskii Operators

Formalization of the two-species single-peak Nemytskii operators and homotopies in Section 3
(`\label{sec:results}`) and `\eqref{App2}` of Nolbert Morales and Edward A. Turner,
*Generalized Quasispecies Model with Time Delays and Periodic Fluctuations in Replication*
(`arXiv:2508.12424v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`): `twoSpeciesMatrix`, `twoSpeciesRhsPair`, `periodicNemytskii`,
`twoSpeciesNemytskii`, and `[0, 1]`-clamped `quasispeciesNemytskii` (under
`ContinuousOn ψ (Icc 0 1)`).
-/

public section

namespace Papers.arxiv_2508_12424

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Two-species mutation matrix and generalized Nemytskii operators -/

/-- Two-species mutation matrix `Q(t) = !![q t, 1 - q t; p t, 1 - p t]`. -/
@[expose] def twoSpeciesMatrix (q p : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![q t, 1 - q t; p t, 1 - p t]

theorem twoSpeciesMatrix_def (q p : ℝ → ℝ) (t : ℝ) :
    twoSpeciesMatrix q p t = !![q t, 1 - q t; p t, 1 - p t] := rfl
@[simp] theorem twoSpeciesMatrix_apply_zero_zero (q p : ℝ → ℝ) (t : ℝ) :
    twoSpeciesMatrix q p t 0 0 = q t := rfl
@[simp] theorem twoSpeciesMatrix_apply_zero_one (q p : ℝ → ℝ) (t : ℝ) :
    twoSpeciesMatrix q p t 0 1 = 1 - q t := rfl
@[simp] theorem twoSpeciesMatrix_apply_one_zero (q p : ℝ → ℝ) (t : ℝ) :
    twoSpeciesMatrix q p t 1 0 = p t := rfl
@[simp] theorem twoSpeciesMatrix_apply_one_one (q p : ℝ → ℝ) (t : ℝ) :
    twoSpeciesMatrix q p t 1 1 = 1 - p t := rfl

/-- `twoSpeciesMatrix q p t` is row-stochastic whenever `q t, p t ∈ [0, 1]`. -/
theorem twoSpeciesMatrix_mem_rowStochastic {q p : ℝ → ℝ}
    (hq : ∀ t, q t ∈ Icc 0 1) (hp : ∀ t, p t ∈ Icc 0 1) (t : ℝ) :
    twoSpeciesMatrix q p t ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun i j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j
    · exact (hq t).1
    · exact sub_nonneg.mpr (hq t).2
    · exact (hp t).1
    · exact sub_nonneg.mpr (hp t).2
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Pointwise right-hand side pair of the two-species delayed quasispecies system. -/
@[expose] def twoSpeciesRhsPair (f₀ f₁ q p g₀ g₁ x₀ x₁ : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun t ↦ f₀ t * q t * g₀ t + f₁ t * p t * g₁ t - x₀ t * (f₀ t * g₀ t + f₁ t * g₁ t),
   fun t ↦ f₀ t * (1 - q t) * g₀ t + f₁ t * (1 - p t) * g₁ t -
     x₁ t * (f₀ t * g₀ t + f₁ t * g₁ t))

theorem twoSpeciesRhsPair_def (f₀ f₁ q p g₀ g₁ x₀ x₁ : ℝ → ℝ) :
    twoSpeciesRhsPair f₀ f₁ q p g₀ g₁ x₀ x₁ =
      (fun t ↦ f₀ t * q t * g₀ t + f₁ t * p t * g₁ t - x₀ t * (f₀ t * g₀ t + f₁ t * g₁ t),
       fun t ↦ f₀ t * (1 - q t) * g₀ t + f₁ t * (1 - p t) * g₁ t -
         x₁ t * (f₀ t * g₀ t + f₁ t * g₁ t)) := rfl
@[simp] theorem twoSpeciesRhsPair_fst (f₀ f₁ q p g₀ g₁ x₀ x₁ : ℝ → ℝ) (t : ℝ) :
    (twoSpeciesRhsPair f₀ f₁ q p g₀ g₁ x₀ x₁).1 t =
      f₀ t * q t * g₀ t + f₁ t * p t * g₁ t - x₀ t * (f₀ t * g₀ t + f₁ t * g₁ t) := rfl
@[simp] theorem twoSpeciesRhsPair_snd (f₀ f₁ q p g₀ g₁ x₀ x₁ : ℝ → ℝ) (t : ℝ) :
    (twoSpeciesRhsPair f₀ f₁ q p g₀ g₁ x₀ x₁).2 t =
      f₀ t * (1 - q t) * g₀ t + f₁ t * (1 - p t) * g₁ t -
        x₁ t * (f₀ t * g₀ t + f₁ t * g₁ t) := rfl

theorem continuous_twoSpeciesRhsPair_fst {f₀ f₁ q p g₀ g₁ x₀ x₁ : ℝ → ℝ}
    (hf₀ : Continuous f₀) (hf₁ : Continuous f₁) (hq : Continuous q) (hp : Continuous p)
    (hg₀ : Continuous g₀) (hg₁ : Continuous g₁) (hx₀ : Continuous x₀) :
    Continuous (twoSpeciesRhsPair f₀ f₁ q p g₀ g₁ x₀ x₁).1 :=
  ((hf₀.mul hq).mul hg₀ |>.add ((hf₁.mul hp).mul hg₁)).sub
    (hx₀.mul (hf₀.mul hg₀ |>.add (hf₁.mul hg₁)))

theorem continuous_twoSpeciesRhsPair_snd {f₀ f₁ q p g₀ g₁ x₀ x₁ : ℝ → ℝ}
    (hf₀ : Continuous f₀) (hf₁ : Continuous f₁) (hq : Continuous q) (hp : Continuous p)
    (hg₀ : Continuous g₀) (hg₁ : Continuous g₁) (hx₁ : Continuous x₁) :
    Continuous (twoSpeciesRhsPair f₀ f₁ q p g₀ g₁ x₀ x₁).2 :=
  ((hf₀.mul (continuous_const.sub hq)).mul hg₀ |>.add
    ((hf₁.mul (continuous_const.sub hp)).mul hg₁)).sub
    (hx₁.mul (hf₀.mul hg₀ |>.add (hf₁.mul hg₁)))

theorem periodic_twoSpeciesRhsPair_fst {T : ℝ} {f₀ f₁ q p g₀ g₁ x₀ x₁ : ℝ → ℝ}
    (hf₀ : Function.Periodic f₀ T) (hf₁ : Function.Periodic f₁ T) (hq : Function.Periodic q T)
    (hp : Function.Periodic p T) (hg₀ : Function.Periodic g₀ T) (hg₁ : Function.Periodic g₁ T)
    (hx₀ : Function.Periodic x₀ T) :
    Function.Periodic (twoSpeciesRhsPair f₀ f₁ q p g₀ g₁ x₀ x₁).1 T := fun t ↦ by
  simp only [twoSpeciesRhsPair_fst, hf₀ t, hf₁ t, hq t, hp t, hg₀ t, hg₁ t, hx₀ t]

theorem periodic_twoSpeciesRhsPair_snd {T : ℝ} {f₀ f₁ q p g₀ g₁ x₀ x₁ : ℝ → ℝ}
    (hf₀ : Function.Periodic f₀ T) (hf₁ : Function.Periodic f₁ T) (hq : Function.Periodic q T)
    (hp : Function.Periodic p T) (hg₀ : Function.Periodic g₀ T) (hg₁ : Function.Periodic g₁ T)
    (hx₁ : Function.Periodic x₁ T) :
    Function.Periodic (twoSpeciesRhsPair f₀ f₁ q p g₀ g₁ x₀ x₁).2 T := fun t ↦ by
  simp only [twoSpeciesRhsPair_snd, hf₀ t, hf₁ t, hq t, hp t, hg₀ t, hg₁ t, hx₁ t]

/-- Lift a pair of continuous `T`-periodic pointwise operators `G₀, G₁` to `C(AddCircle T, ℝ)²`. -/
noncomputable def periodicNemytskii (T : ℝ) [Fact (0 < T)]
    (G₀ G₁ : (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) → ℝ → ℝ) (hG₀c : ∀ x, Continuous (G₀ x))
    (hG₀p : ∀ x, Function.Periodic (G₀ x) T) (hG₁c : ∀ x, Continuous (G₁ x))
    (hG₁p : ∀ x, Function.Periodic (G₁ x) T) (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :
    C(AddCircle T, ℝ) × C(AddCircle T, ℝ) :=
  (ofPeriodic T (G₀ x) (hG₀c x) (hG₀p x), ofPeriodic T (G₁ x) (hG₁c x) (hG₁p x))

theorem periodicNemytskii_def (T : ℝ) [Fact (0 < T)]
    (G₀ G₁ : (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) → ℝ → ℝ) (hG₀c : ∀ x, Continuous (G₀ x))
    (hG₀p : ∀ x, Function.Periodic (G₀ x) T) (hG₁c : ∀ x, Continuous (G₁ x))
    (hG₁p : ∀ x, Function.Periodic (G₁ x) T) :
    periodicNemytskii T G₀ G₁ hG₀c hG₀p hG₁c hG₁p = fun x ↦
      (ofPeriodic T (G₀ x) (hG₀c x) (hG₀p x), ofPeriodic T (G₁ x) (hG₁c x) (hG₁p x)) := by rfl
@[simp] theorem periodicNemytskii_apply (T : ℝ) [Fact (0 < T)]
    (G₀ G₁ : (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) → ℝ → ℝ) (hG₀c : ∀ x, Continuous (G₀ x))
    (hG₀p : ∀ x, Function.Periodic (G₀ x) T) (hG₁c : ∀ x, Continuous (G₁ x))
    (hG₁p : ∀ x, Function.Periodic (G₁ x) T) (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :
    periodicNemytskii T G₀ G₁ hG₀c hG₀p hG₁c hG₁p x =
      (ofPeriodic T (G₀ x) (hG₀c x) (hG₀p x), ofPeriodic T (G₁ x) (hG₁c x) (hG₁p x)) := by rfl

theorem periodicEval_periodicNemytskii_fst {T : ℝ} [Fact (0 < T)]
    (G₀ G₁ : (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) → ℝ → ℝ) (hG₀c : ∀ x, Continuous (G₀ x))
    (hG₀p : ∀ x, Function.Periodic (G₀ x) T) (hG₁c : ∀ x, Continuous (G₁ x))
    (hG₁p : ∀ x, Function.Periodic (G₁ x) T) (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ))
    (t : ℝ) :
    periodicEval (periodicNemytskii T G₀ G₁ hG₀c hG₀p hG₁c hG₁p x).1 t = G₀ x t := by
  simp only [periodicNemytskii_apply, periodicEval_apply, ofPeriodic_coe]

theorem periodicEval_periodicNemytskii_snd {T : ℝ} [Fact (0 < T)]
    (G₀ G₁ : (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) → ℝ → ℝ) (hG₀c : ∀ x, Continuous (G₀ x))
    (hG₀p : ∀ x, Function.Periodic (G₀ x) T) (hG₁c : ∀ x, Continuous (G₁ x))
    (hG₁p : ∀ x, Function.Periodic (G₁ x) T) (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ))
    (t : ℝ) :
    periodicEval (periodicNemytskii T G₀ G₁ hG₀c hG₀p hG₁c hG₁p x).2 t = G₁ x t := by
  simp only [periodicNemytskii_apply, periodicEval_apply, ofPeriodic_coe]

/-- Generalized two-species Nemytskii operator on `C(AddCircle T, ℝ) × C(AddCircle T, ℝ)`. -/
noncomputable def twoSpeciesNemytskii (T : ℝ) [Fact (0 < T)] (f₀ f₁ q p : ℝ → ℝ)
    (hf₀c : Continuous f₀) (hf₀p : Function.Periodic f₀ T) (hf₁c : Continuous f₁)
    (hf₁p : Function.Periodic f₁ T) (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (g₀ g₁ : (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) → ℝ → ℝ) (hg₀c : ∀ x, Continuous (g₀ x))
    (hg₀p : ∀ x, Function.Periodic (g₀ x) T) (hg₁c : ∀ x, Continuous (g₁ x))
    (hg₁p : ∀ x, Function.Periodic (g₁ x) T) (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :
    C(AddCircle T, ℝ) × C(AddCircle T, ℝ) :=
  periodicNemytskii T
    (fun y ↦ (twoSpeciesRhsPair f₀ f₁ q p (g₀ y) (g₁ y) (periodicEval y.1) (periodicEval y.2)).1)
    (fun y ↦ (twoSpeciesRhsPair f₀ f₁ q p (g₀ y) (g₁ y) (periodicEval y.1) (periodicEval y.2)).2)
    (fun y ↦ continuous_twoSpeciesRhsPair_fst hf₀c hf₁c hqc hpc (hg₀c y) (hg₁c y)
      (continuous_periodicEval y.1))
    (fun y ↦ periodic_twoSpeciesRhsPair_fst hf₀p hf₁p hqp hpp (hg₀p y) (hg₁p y)
      (periodic_periodicEval y.1))
    (fun y ↦ continuous_twoSpeciesRhsPair_snd hf₀c hf₁c hqc hpc (hg₀c y) (hg₁c y)
      (continuous_periodicEval y.2))
    (fun y ↦ periodic_twoSpeciesRhsPair_snd hf₀p hf₁p hqp hpp (hg₀p y) (hg₁p y)
      (periodic_periodicEval y.2)) x

theorem twoSpeciesNemytskii_def (T : ℝ) [Fact (0 < T)] (f₀ f₁ q p : ℝ → ℝ)
    (hf₀c : Continuous f₀) (hf₀p : Function.Periodic f₀ T) (hf₁c : Continuous f₁)
    (hf₁p : Function.Periodic f₁ T) (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (g₀ g₁ : (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) → ℝ → ℝ) (hg₀c : ∀ x, Continuous (g₀ x))
    (hg₀p : ∀ x, Function.Periodic (g₀ x) T) (hg₁c : ∀ x, Continuous (g₁ x))
    (hg₁p : ∀ x, Function.Periodic (g₁ x) T) :
    twoSpeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
        g₀ g₁ hg₀c hg₀p hg₁c hg₁p = fun x ↦
      periodicNemytskii T
        (fun y ↦ (twoSpeciesRhsPair f₀ f₁ q p (g₀ y) (g₁ y)
          (periodicEval y.1) (periodicEval y.2)).1)
        (fun y ↦ (twoSpeciesRhsPair f₀ f₁ q p (g₀ y) (g₁ y)
          (periodicEval y.1) (periodicEval y.2)).2)
        (fun y ↦ continuous_twoSpeciesRhsPair_fst hf₀c hf₁c hqc hpc (hg₀c y) (hg₁c y)
          (continuous_periodicEval y.1))
        (fun y ↦ periodic_twoSpeciesRhsPair_fst hf₀p hf₁p hqp hpp (hg₀p y) (hg₁p y)
          (periodic_periodicEval y.1))
        (fun y ↦ continuous_twoSpeciesRhsPair_snd hf₀c hf₁c hqc hpc (hg₀c y) (hg₁c y)
          (continuous_periodicEval y.2))
        (fun y ↦ periodic_twoSpeciesRhsPair_snd hf₀p hf₁p hqp hpp (hg₀p y) (hg₁p y)
          (periodic_periodicEval y.2)) x := by rfl
@[simp] theorem twoSpeciesNemytskii_apply (T : ℝ) [Fact (0 < T)] (f₀ f₁ q p : ℝ → ℝ)
    (hf₀c : Continuous f₀) (hf₀p : Function.Periodic f₀ T) (hf₁c : Continuous f₁)
    (hf₁p : Function.Periodic f₁ T) (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (g₀ g₁ : (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) → ℝ → ℝ) (hg₀c : ∀ x, Continuous (g₀ x))
    (hg₀p : ∀ x, Function.Periodic (g₀ x) T) (hg₁c : ∀ x, Continuous (g₁ x))
    (hg₁p : ∀ x, Function.Periodic (g₁ x) T) (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :
    twoSpeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
        g₀ g₁ hg₀c hg₀p hg₁c hg₁p x =
      periodicNemytskii T
        (fun y ↦ (twoSpeciesRhsPair f₀ f₁ q p (g₀ y) (g₁ y)
          (periodicEval y.1) (periodicEval y.2)).1)
        (fun y ↦ (twoSpeciesRhsPair f₀ f₁ q p (g₀ y) (g₁ y)
          (periodicEval y.1) (periodicEval y.2)).2)
        (fun y ↦ continuous_twoSpeciesRhsPair_fst hf₀c hf₁c hqc hpc (hg₀c y) (hg₁c y)
          (continuous_periodicEval y.1))
        (fun y ↦ periodic_twoSpeciesRhsPair_fst hf₀p hf₁p hqp hpp (hg₀p y) (hg₁p y)
          (periodic_periodicEval y.1))
        (fun y ↦ continuous_twoSpeciesRhsPair_snd hf₀c hf₁c hqc hpc (hg₀c y) (hg₁c y)
          (continuous_periodicEval y.2))
        (fun y ↦ periodic_twoSpeciesRhsPair_snd hf₀p hf₁p hqp hpp (hg₀p y) (hg₁p y)
          (periodic_periodicEval y.2)) x := by rfl

theorem periodicEval_twoSpeciesNemytskii_fst {T : ℝ} [Fact (0 < T)] (f₀ f₁ q p : ℝ → ℝ)
    (hf₀c : Continuous f₀) (hf₀p : Function.Periodic f₀ T) (hf₁c : Continuous f₁)
    (hf₁p : Function.Periodic f₁ T) (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (g₀ g₁ : (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) → ℝ → ℝ) (hg₀c : ∀ x, Continuous (g₀ x))
    (hg₀p : ∀ x, Function.Periodic (g₀ x) T) (hg₁c : ∀ x, Continuous (g₁ x))
    (hg₁p : ∀ x, Function.Periodic (g₁ x) T) (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ))
    (t : ℝ) :
    periodicEval (twoSpeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
        g₀ g₁ hg₀c hg₀p hg₁c hg₁p x).1 t =
      (twoSpeciesRhsPair f₀ f₁ q p (g₀ x) (g₁ x) (periodicEval x.1) (periodicEval x.2)).1 t :=
  periodicEval_periodicNemytskii_fst _ _ _ _ _ _ x t

theorem periodicEval_twoSpeciesNemytskii_snd {T : ℝ} [Fact (0 < T)] (f₀ f₁ q p : ℝ → ℝ)
    (hf₀c : Continuous f₀) (hf₀p : Function.Periodic f₀ T) (hf₁c : Continuous f₁)
    (hf₁p : Function.Periodic f₁ T) (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (g₀ g₁ : (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) → ℝ → ℝ) (hg₀c : ∀ x, Continuous (g₀ x))
    (hg₀p : ∀ x, Function.Periodic (g₀ x) T) (hg₁c : ∀ x, Continuous (g₁ x))
    (hg₁p : ∀ x, Function.Periodic (g₁ x) T) (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ))
    (t : ℝ) :
    periodicEval (twoSpeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
        g₀ g₁ hg₀c hg₀p hg₁c hg₁p x).2 t =
      (twoSpeciesRhsPair f₀ f₁ q p (g₀ x) (g₁ x) (periodicEval x.1) (periodicEval x.2)).2 t :=
  periodicEval_periodicNemytskii_snd _ _ _ _ _ _ x t

private lemma exists_nonneg_norm_bound_op {E : Type*} [SeminormedAddCommGroup E] {S : Set E}
    (hS : Bornology.IsBounded S) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ S, ‖x‖ ≤ M := by
  obtain ⟨C, hC⟩ := hS.subset_closedBall 0
  exact ⟨max C 0, le_max_right _ _, fun x hx ↦
    (mem_closedBall_zero_iff.mp (hC hx)).trans (le_max_left _ _)⟩

private lemma exists_abs_le_of_continuous_periodic {T : ℝ} (hT : 0 < T) {h : ℝ → ℝ}
    (hc : Continuous h) (hp : Function.Periodic h T) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |h t| ≤ M := by
  obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT.le⟩
    hc.abs.continuousOn
  refine ⟨|h t₀|, abs_nonneg _, fun t ↦ ?_⟩
  rw [← Int.fract_div_mul_self_add_zsmul_eq T t hT.ne', hp.zsmul ⌊t / T⌋ (Int.fract (t / T) * T)]
  exact hmax (mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico T t hT))

private lemma twoSpeciesCoeffBounds {T : ℝ} (hT : 0 < T) {f₀ f₁ q p : ℝ → ℝ}
    (hf₀c : Continuous f₀) (hf₀p : Function.Periodic f₀ T) (hf₁c : Continuous f₁)
    (hf₁p : Function.Periodic f₁ T) (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T) :
    ∃ Mf Mq : ℝ, 0 ≤ Mf ∧ 0 ≤ Mq ∧ ∀ t : ℝ,
      |f₀ t| ≤ Mf ∧ |f₁ t| ≤ Mf ∧ |q t| ≤ Mq ∧ |p t| ≤ Mq ∧ |1 - q t| ≤ Mq ∧ |1 - p t| ≤ Mq := by
  obtain ⟨Mf₀, hMf₀, hf₀⟩ := exists_abs_le_of_continuous_periodic hT hf₀c hf₀p
  obtain ⟨Mf₁, _, hf₁⟩ := exists_abs_le_of_continuous_periodic hT hf₁c hf₁p
  obtain ⟨Mq₀, _, hq⟩ := exists_abs_le_of_continuous_periodic hT hqc hqp
  obtain ⟨Mp₀, _, hp⟩ := exists_abs_le_of_continuous_periodic hT hpc hpp
  refine ⟨max Mf₀ Mf₁, 1 + max Mq₀ Mp₀, le_trans hMf₀ (le_max_left _ _), by positivity, fun t ↦ ?_⟩
  have h1 : |(1 : ℝ)| = 1 := abs_one
  exact ⟨(hf₀ t).trans (le_max_left _ _), (hf₁ t).trans (le_max_right _ _),
    (hq t).trans (by linarith [le_max_left Mq₀ Mp₀]),
    (hp t).trans (by linarith [le_max_right Mq₀ Mp₀]),
    (abs_sub (1 : ℝ) (q t)).trans (by linarith [hq t, le_max_left Mq₀ Mp₀]),
    (abs_sub (1 : ℝ) (p t)).trans (by linarith [hp t, le_max_right Mq₀ Mp₀])⟩

private lemma continuous_periodicNemytskii {T : ℝ} [Fact (0 < T)]
    (G₀ G₁ : (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) → ℝ → ℝ) (hG₀c : ∀ x, Continuous (G₀ x))
    (hG₀p : ∀ x, Function.Periodic (G₀ x) T) (hG₁c : ∀ x, Continuous (G₁ x))
    (hG₁p : ∀ x, Function.Periodic (G₁ x) T)
    (hunif : ∀ x₀, ∀ ε > 0, ∃ δ > 0, ∀ x, dist x x₀ < δ →
      ∀ t : ℝ, |G₀ x t - G₀ x₀ t| < ε ∧ |G₁ x t - G₁ x₀ t| < ε) :
    Continuous (periodicNemytskii T G₀ G₁ hG₀c hG₀p hG₁c hG₁p) := by
  rw [Metric.continuous_iff]; intro x₀ ε hε
  obtain ⟨δ, hδ, hG⟩ := hunif x₀ ε hε
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩; rw [Prod.dist_eq]
  refine max_lt ((ContinuousMap.dist_lt_iff hε).mpr fun z ↦ ?_)
    ((ContinuousMap.dist_lt_iff hε).mpr fun z ↦ ?_)
  · obtain ⟨t, -, rfl⟩ := AddCircle.eq_coe_Ico (p := T) z
    simpa only [Real.dist_eq, periodicNemytskii_apply, ofPeriodic_coe] using (hG x hx t).1
  · obtain ⟨t, -, rfl⟩ := AddCircle.eq_coe_Ico (p := T) z
    simpa only [Real.dist_eq, periodicNemytskii_apply, ofPeriodic_coe] using (hG x hx t).2

private lemma isBounded_periodicNemytskii_image {T : ℝ} [Fact (0 < T)]
    (G₀ G₁ : (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) → ℝ → ℝ) (hG₀c : ∀ x, Continuous (G₀ x))
    (hG₀p : ∀ x, Function.Periodic (G₀ x) T) (hG₁c : ∀ x, Continuous (G₁ x))
    (hG₁p : ∀ x, Function.Periodic (G₁ x) T) {B : Set (C(AddCircle T, ℝ) × C(AddCircle T, ℝ))}
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ x ∈ B, ∀ t : ℝ, |G₀ x t| ≤ C ∧ |G₁ x t| ≤ C) :
    Bornology.IsBounded (periodicNemytskii T G₀ G₁ hG₀c hG₀p hG₁c hG₁p '' B) := by
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨C, ?_⟩
  rintro _ ⟨x, hx, rfl⟩; rw [mem_closedBall_zero_iff, Prod.norm_def]
  refine max_le ((ContinuousMap.norm_le _ hC).mpr fun z ↦ ?_)
    ((ContinuousMap.norm_le _ hC).mpr fun z ↦ ?_)
  · obtain ⟨t, -, rfl⟩ := AddCircle.eq_coe_Ico (p := T) z
    simpa only [Real.norm_eq_abs, periodicNemytskii_apply, ofPeriodic_coe] using (hbd x hx t).1
  · obtain ⟨t, -, rfl⟩ := AddCircle.eq_coe_Ico (p := T) z
    simpa only [Real.norm_eq_abs, periodicNemytskii_apply, ofPeriodic_coe] using (hbd x hx t).2

private lemma twoSpeciesRhsPair_abs_le {a₀ a₁ b₀ b₁ g₀ g₁ x₀ Mf Mq Mg Mx : ℝ}
    (ha₀ : |a₀| ≤ Mf) (ha₁ : |a₁| ≤ Mf) (hb₀ : |b₀| ≤ Mq) (hb₁ : |b₁| ≤ Mq)
    (hg₀ : |g₀| ≤ Mg) (hg₁ : |g₁| ≤ Mg) (hx : |x₀| ≤ Mx) (hMf : 0 ≤ Mf) :
    |a₀ * b₀ * g₀ + a₁ * b₁ * g₁ - x₀ * (a₀ * g₀ + a₁ * g₁)| ≤ 2 * Mf * (Mq + Mx) * Mg := by
  have hMg : 0 ≤ Mg := (abs_nonneg g₀).trans hg₀
  have hMq : 0 ≤ Mq := (abs_nonneg b₀).trans hb₀
  have hMx : 0 ≤ Mx := (abs_nonneg x₀).trans hx
  have h1 : |a₀ * b₀ * g₀| ≤ Mf * Mq * Mg := by
    simpa only [abs_mul] using mul_le_mul (mul_le_mul ha₀ hb₀ (abs_nonneg _) hMf)
      hg₀ (abs_nonneg _) (by positivity)
  have h2 : |a₁ * b₁ * g₁| ≤ Mf * Mq * Mg := by
    simpa only [abs_mul] using mul_le_mul (mul_le_mul ha₁ hb₁ (abs_nonneg _) hMf)
      hg₁ (abs_nonneg _) (by positivity)
  have h3 : |x₀ * (a₀ * g₀ + a₁ * g₁)| ≤ Mx * (2 * Mf * Mg) := by
    rw [abs_mul]; refine mul_le_mul hx ((abs_add_le _ _).trans ?_) (abs_nonneg _) hMx
    simpa only [abs_mul, two_mul, add_mul] using
      add_le_add (mul_le_mul ha₀ hg₀ (abs_nonneg _) hMf) (mul_le_mul ha₁ hg₁ (abs_nonneg _) hMf)
  linarith [(abs_sub _ _).trans (add_le_add (abs_add_le (a₀ * b₀ * g₀) (a₁ * b₁ * g₁))
    (le_refl |x₀ * (a₀ * g₀ + a₁ * g₁)|))]

private lemma twoSpeciesRhsPair_abs_sub_le {a₀ a₁ b₀ b₁ g₀ g₁ g₀' g₁' x₀ x₀' Mf Mq Mg Mx : ℝ}
    (ha₀ : |a₀| ≤ Mf) (ha₁ : |a₁| ≤ Mf) (hb₀ : |b₀| ≤ Mq) (hb₁ : |b₁| ≤ Mq)
    (hg₀' : |g₀'| ≤ Mg) (hg₁' : |g₁'| ≤ Mg) (hx : |x₀| ≤ Mx) (hMf : 0 ≤ Mf) :
    |(a₀ * b₀ * g₀ + a₁ * b₁ * g₁ - x₀ * (a₀ * g₀ + a₁ * g₁)) -
        (a₀ * b₀ * g₀' + a₁ * b₁ * g₁' - x₀' * (a₀ * g₀' + a₁ * g₁'))| ≤
      Mf * (Mq + Mx) * |g₀ - g₀'| + Mf * (Mq + Mx) * |g₁ - g₁'| +
        2 * Mf * Mg * |x₀ - x₀'| := by
  have hMg : 0 ≤ Mg := (abs_nonneg g₀').trans hg₀'
  have hMx : 0 ≤ Mx := (abs_nonneg x₀).trans hx
  have hc : ∀ a b : ℝ, |a| ≤ Mf → |b| ≤ Mq → |a * b - x₀ * a| ≤ Mf * (Mq + Mx) := fun a b ha hb ↦ by
    rw [show Mf * (Mq + Mx) = Mf * Mq + Mx * Mf by ring]
    refine (abs_sub (a * b) (x₀ * a)).trans ?_; rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul ha hb (abs_nonneg _) hMf) (mul_le_mul hx ha (abs_nonneg _) hMx)
  have hc2 : |a₀ * g₀' + a₁ * g₁'| ≤ 2 * Mf * Mg := by
    rw [show 2 * Mf * Mg = Mf * Mg + Mf * Mg by ring]
    refine (abs_add_le (a₀ * g₀') (a₁ * g₁')).trans ?_; rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul ha₀ hg₀' (abs_nonneg _) hMf)
      (mul_le_mul ha₁ hg₁' (abs_nonneg _) hMf)
  rw [show (a₀ * b₀ * g₀ + a₁ * b₁ * g₁ - x₀ * (a₀ * g₀ + a₁ * g₁)) -
      (a₀ * b₀ * g₀' + a₁ * b₁ * g₁' - x₀' * (a₀ * g₀' + a₁ * g₁')) =
    (a₀ * b₀ - x₀ * a₀) * (g₀ - g₀') + (a₁ * b₁ - x₀ * a₁) * (g₁ - g₁') -
      (x₀ - x₀') * (a₀ * g₀' + a₁ * g₁') by ring]
  have htri : |(a₀ * b₀ - x₀ * a₀) * (g₀ - g₀') + (a₁ * b₁ - x₀ * a₁) * (g₁ - g₁') -
        (x₀ - x₀') * (a₀ * g₀' + a₁ * g₁')| ≤
      |a₀ * b₀ - x₀ * a₀| * |g₀ - g₀'| + |a₁ * b₁ - x₀ * a₁| * |g₁ - g₁'| +
        |x₀ - x₀'| * |a₀ * g₀' + a₁ * g₁'| := by
    simpa only [abs_mul] using (abs_sub _ _).trans
      (add_le_add (abs_add_le ((a₀ * b₀ - x₀ * a₀) * (g₀ - g₀'))
        ((a₁ * b₁ - x₀ * a₁) * (g₁ - g₁'))) (le_refl |(x₀ - x₀') * (a₀ * g₀' + a₁ * g₁')|))
  linarith [mul_le_mul_of_nonneg_right (hc a₀ b₀ ha₀ hb₀) (abs_nonneg (g₀ - g₀')),
    mul_le_mul_of_nonneg_right (hc a₁ b₁ ha₁ hb₁) (abs_nonneg (g₁ - g₁')),
    mul_le_mul_of_nonneg_left hc2 (abs_nonneg (x₀ - x₀'))]

/-- Continuity of `twoSpeciesNemytskii` given uniform pointwise continuity of `(g₀, g₁)`. -/
theorem continuous_twoSpeciesNemytskii {T : ℝ} [Fact (0 < T)] {f₀ f₁ q p : ℝ → ℝ}
    (hf₀c : Continuous f₀) (hf₀p : Function.Periodic f₀ T) (hf₁c : Continuous f₁)
    (hf₁p : Function.Periodic f₁ T) (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    {g₀ g₁ : (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) → ℝ → ℝ} (hg₀c : ∀ x, Continuous (g₀ x))
    (hg₀p : ∀ x, Function.Periodic (g₀ x) T) (hg₁c : ∀ x, Continuous (g₁ x))
    (hg₁p : ∀ x, Function.Periodic (g₁ x) T)
    (hg_unif : ∀ x₀, ∀ ε > 0, ∃ δ > 0, ∀ x, dist x x₀ < δ →
      ∀ t : ℝ, |g₀ x t - g₀ x₀ t| < ε ∧ |g₁ x t - g₁ x₀ t| < ε) :
    Continuous (twoSpeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
      g₀ g₁ hg₀c hg₀p hg₁c hg₁p) := by
  have hT : 0 < T := Fact.out
  obtain ⟨Mf, Mq, hMf, hMq, hcoeff⟩ := twoSpeciesCoeffBounds hT hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
  refine continuous_periodicNemytskii _ _ _ _ _ _ fun x₀ ε hε ↦ ?_
  obtain ⟨Mg₀, hMg₀, hg₀_bd⟩ := exists_abs_le_of_continuous_periodic hT (hg₀c x₀) (hg₀p x₀)
  obtain ⟨Mg₁, _, hg₁_bd⟩ := exists_abs_le_of_continuous_periodic hT (hg₁c x₀) (hg₁p x₀)
  let Mg := max Mg₀ Mg₁; have hMg : 0 ≤ Mg := le_trans hMg₀ (le_max_left _ _)
  let Mx := ‖x₀‖ + 1; let K := 2 * Mf * (Mq + Mx) + 2 * Mf * Mg + 1
  have hK : 0 < K := by positivity
  let η := min 1 (ε / K); have hη : 0 < η := lt_min zero_lt_one (div_pos hε hK)
  obtain ⟨δg, hδg, hg_close⟩ := hg_unif x₀ η hη
  refine ⟨min 1 (min η δg), lt_min zero_lt_one (lt_min hη hδg), fun x hx t ↦ ?_⟩
  have hnorm_x : ‖x‖ ≤ Mx :=
    (norm_add_le (x - x₀) x₀).trans_eq' (congrArg norm (sub_add_cancel x x₀))
    |>.trans (by rw [← dist_eq_norm]; linarith [hx.trans_le (min_le_left _ _)])
  have hxη : dist x x₀ < η := hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdx0 : |periodicEval x.1 t - periodicEval x₀.1 t| < η :=
    (ContinuousMap.dist_apply_le_dist _).trans_lt
      ((by rw [Prod.dist_eq]; exact le_max_left _ _ : dist x.1 x₀.1 ≤ dist x x₀).trans_lt hxη)
  have hdx1 : |periodicEval x.2 t - periodicEval x₀.2 t| < η :=
    (ContinuousMap.dist_apply_le_dist _).trans_lt
      ((by rw [Prod.dist_eq]; exact le_max_right _ _ : dist x.2 x₀.2 ≤ dist x x₀).trans_lt hxη)
  have hgcl := hg_close x (hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))) t
  have hc := hcoeff t
  have hbd1 := twoSpeciesRhsPair_abs_sub_le (g₀ := g₀ x t) (g₁ := g₁ x t)
    (x₀ := periodicEval x.1 t) (x₀' := periodicEval x₀.1 t) (Mg := Mg) hc.1 hc.2.1 hc.2.2.1
    hc.2.2.2.1 ((hg₀_bd t).trans (le_max_left _ _)) ((hg₁_bd t).trans (le_max_right _ _))
    ((abs_periodicEval_le_norm x.1 t).trans ((le_max_left _ _).trans hnorm_x)) hMf
  have hbd2 := twoSpeciesRhsPair_abs_sub_le (g₀ := g₀ x t) (g₁ := g₁ x t)
    (x₀ := periodicEval x.2 t) (x₀' := periodicEval x₀.2 t) (Mg := Mg) hc.1 hc.2.1 hc.2.2.2.2.1
    hc.2.2.2.2.2 ((hg₀_bd t).trans (le_max_left _ _)) ((hg₁_bd t).trans (le_max_right _ _))
    ((abs_periodicEval_le_norm x.2 t).trans ((le_max_right _ _).trans hnorm_x)) hMf
  have hKε : (2 * Mf * (Mq + Mx) + 2 * Mf * Mg) * η < ε :=
    (mul_lt_mul_of_pos_right (by dsimp only [K]; linarith) hη).trans_le
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le).trans_eq (mul_div_cancel₀ ε hK.ne'))
  have hMqx : 0 ≤ Mf * (Mq + Mx) := mul_nonneg hMf (by positivity)
  dsimp only [twoSpeciesRhsPair]
  exact ⟨lt_of_le_of_lt (by linarith [hbd1, mul_le_mul_of_nonneg_left hgcl.1.le hMqx,
      mul_le_mul_of_nonneg_left hgcl.2.le hMqx,
      mul_le_mul_of_nonneg_left hdx0.le (by positivity : 0 ≤ 2 * Mf * Mg)]) hKε,
    lt_of_le_of_lt (by linarith [hbd2, mul_le_mul_of_nonneg_left hgcl.1.le hMqx,
      mul_le_mul_of_nonneg_left hgcl.2.le hMqx,
      mul_le_mul_of_nonneg_left hdx1.le (by positivity : 0 ≤ 2 * Mf * Mg)]) hKε⟩

/-- Boundedness of the image of a bounded set under `twoSpeciesNemytskii`. -/
theorem isBounded_twoSpeciesNemytskii_image {T : ℝ} [Fact (0 < T)] {f₀ f₁ q p : ℝ → ℝ}
    (hf₀c : Continuous f₀) (hf₀p : Function.Periodic f₀ T) (hf₁c : Continuous f₁)
    (hf₁p : Function.Periodic f₁ T) (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    {g₀ g₁ : (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) → ℝ → ℝ} (hg₀c : ∀ x, Continuous (g₀ x))
    (hg₀p : ∀ x, Function.Periodic (g₀ x) T) (hg₁c : ∀ x, Continuous (g₁ x))
    (hg₁p : ∀ x, Function.Periodic (g₁ x) T) {B : Set (C(AddCircle T, ℝ) × C(AddCircle T, ℝ))}
    (hB : Bornology.IsBounded B) {Mg : ℝ} (hMg : 0 ≤ Mg)
    (hg_bd : ∀ x ∈ B, ∀ t : ℝ, |g₀ x t| ≤ Mg ∧ |g₁ x t| ≤ Mg) :
    Bornology.IsBounded (twoSpeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
      g₀ g₁ hg₀c hg₀p hg₁c hg₁p '' B) := by
  have hT : 0 < T := Fact.out
  obtain ⟨Mf, Mq, hMf, hMq, hcoeff⟩ := twoSpeciesCoeffBounds hT hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
  obtain ⟨Mx, _, hx_bd⟩ := exists_nonneg_norm_bound_op hB
  refine isBounded_periodicNemytskii_image _ _ _ _ _ _ (C := 2 * Mf * (Mq + Mx) * Mg)
    (by positivity) fun x hx t ↦ ?_
  have hc := hcoeff t
  exact ⟨twoSpeciesRhsPair_abs_le hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 (hg_bd x hx t).1
      (hg_bd x hx t).2
      ((abs_periodicEval_le_norm x.1 t).trans ((le_max_left _ _).trans (hx_bd x hx))) hMf,
    twoSpeciesRhsPair_abs_le hc.1 hc.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 (hg_bd x hx t).1
      (hg_bd x hx t).2
      ((abs_periodicEval_le_norm x.2 t).trans ((le_max_right _ _).trans (hx_bd x hx))) hMf⟩

/-- Continuity of `t ↦ ψ (periodicEval θ (t - τ t))`. -/
theorem continuous_delayedEval {T : ℝ} {τ ψ : ℝ → ℝ} (hτ : Continuous τ)
    (hψ : Continuous ψ) (θ : C(AddCircle T, ℝ)) :
    Continuous (fun t ↦ ψ (periodicEval θ (t - τ t))) :=
  hψ.comp ((continuous_periodicEval θ).comp (continuous_id.sub hτ))

/-- `T`-periodicity of `t ↦ ψ (periodicEval θ (t - τ t))`. -/
theorem periodic_delayedEval {T : ℝ} {τ ψ : ℝ → ℝ} (hτp : Function.Periodic τ T)
    (θ : C(AddCircle T, ℝ)) : Function.Periodic (fun t ↦ ψ (periodicEval θ (t - τ t))) T :=
  fun t ↦ by
    change ψ (periodicEval θ (t + T - τ (t + T))) = ψ (periodicEval θ (t - τ t))
    rw [show t + T - τ (t + T) = (t - τ t) + T by rw [hτp t]; ring, periodic_periodicEval θ]

/-- Continuity of `t ↦ periodicEval θ (t - τ₁ t) * (1 - periodicEval θ (t - τ₂ t))`. -/
theorem continuous_splitDelayEval {T : ℝ} {τ₁ τ₂ : ℝ → ℝ} (hτ₁ : Continuous τ₁)
    (hτ₂ : Continuous τ₂) (θ : C(AddCircle T, ℝ)) :
    Continuous (fun t ↦ periodicEval θ (t - τ₁ t) * (1 - periodicEval θ (t - τ₂ t))) :=
  (continuous_delayedEval hτ₁ continuous_id θ).mul
    (continuous_const.sub (continuous_delayedEval hτ₂ continuous_id θ))

/-- `T`-periodicity of `t ↦ periodicEval θ (t - τ₁ t) * (1 - periodicEval θ (t - τ₂ t))`. -/
theorem periodic_splitDelayEval {T : ℝ} {τ₁ τ₂ : ℝ → ℝ}
    (hτ₁p : Function.Periodic τ₁ T) (hτ₂p : Function.Periodic τ₂ T) (θ : C(AddCircle T, ℝ)) :
    Function.Periodic (fun t ↦ periodicEval θ (t - τ₁ t) * (1 - periodicEval θ (t - τ₂ t))) T :=
  fun t ↦ by
    change periodicEval θ (t + T - τ₁ (t + T)) * (1 - periodicEval θ (t + T - τ₂ (t + T))) =
      periodicEval θ (t - τ₁ t) * (1 - periodicEval θ (t - τ₂ t))
    have h1 := periodic_delayedEval (ψ := id) hτ₁p θ t
    have h2 := periodic_delayedEval (ψ := id) hτ₂p θ t
    simp only [id_eq] at h1 h2; rw [h1, h2]

/-! ### 2. Specialized two-species Nemytskii operators and homotopies -/

section TwoSpeciesSpecializations

variable (T : ℝ) [Fact (0 < T)] (f₀ f₁ q p : ℝ → ℝ) (hf₀c : Continuous f₀)
  (hf₀p : Function.Periodic f₀ T) (hf₁c : Continuous f₁) (hf₁p : Function.Periodic f₁ T)
  (hqc : Continuous q) (hqp : Function.Periodic q T) (hpc : Continuous p)
  (hpp : Function.Periodic p T)

section Quasispecies

variable (τ₀ τ₁ ψ : ℝ → ℝ) (hτ₀c : Continuous τ₀) (hτ₀p : Function.Periodic τ₀ T)
  (hτ₁c : Continuous τ₁) (hτ₁p : Function.Periodic τ₁ T) (hψc : ContinuousOn ψ (Icc 0 1))

/-- Specialized two-species Nemytskii operator for `\eqref{eq:SistPrincipal}`, clamping delayed
arguments to `[0, 1]` via `Set.projIcc`. -/
noncomputable def quasispeciesNemytskii :
    (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) → (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :=
  twoSpeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
    (fun x t ↦ ψ (projIcc 0 1 zero_le_one (periodicEval x.1 (t - τ₀ t))))
    (fun x t ↦ ψ (projIcc 0 1 zero_le_one (periodicEval x.2 (t - τ₁ t))))
    (fun x ↦ hψc.comp_continuous (continuous_subtype_val.comp (continuous_projIcc.comp
      ((continuous_periodicEval x.1).comp (continuous_id.sub hτ₀c)))) fun _ ↦ Subtype.mem _)
    (fun x ↦ periodic_delayedEval (ψ := fun u : ℝ ↦ ψ (projIcc 0 1 zero_le_one u)) hτ₀p x.1)
    (fun x ↦ hψc.comp_continuous (continuous_subtype_val.comp (continuous_projIcc.comp
      ((continuous_periodicEval x.2).comp (continuous_id.sub hτ₁c)))) fun _ ↦ Subtype.mem _)
    (fun x ↦ periodic_delayedEval (ψ := fun u : ℝ ↦ ψ (projIcc 0 1 zero_le_one u)) hτ₁p x.2)

theorem quasispeciesNemytskii_def :
    quasispeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
        τ₀ τ₁ ψ hτ₀c hτ₀p hτ₁c hτ₁p hψc =
      twoSpeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
        (fun x t ↦ ψ (projIcc 0 1 zero_le_one (periodicEval x.1 (t - τ₀ t))))
        (fun x t ↦ ψ (projIcc 0 1 zero_le_one (periodicEval x.2 (t - τ₁ t))))
        (fun x ↦ hψc.comp_continuous (continuous_subtype_val.comp (continuous_projIcc.comp
          ((continuous_periodicEval x.1).comp (continuous_id.sub hτ₀c)))) fun _ ↦ Subtype.mem _)
        (fun x ↦ periodic_delayedEval (ψ := fun u : ℝ ↦ ψ (projIcc 0 1 zero_le_one u)) hτ₀p x.1)
        (fun x ↦ hψc.comp_continuous (continuous_subtype_val.comp (continuous_projIcc.comp
          ((continuous_periodicEval x.2).comp (continuous_id.sub hτ₁c)))) fun _ ↦ Subtype.mem _)
        (fun x ↦ periodic_delayedEval (ψ := fun u : ℝ ↦ ψ (projIcc 0 1 zero_le_one u))
          hτ₁p x.2) := by rfl
@[simp] theorem quasispeciesNemytskii_apply (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :
    quasispeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
        τ₀ τ₁ ψ hτ₀c hτ₀p hτ₁c hτ₁p hψc x =
      twoSpeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
        (fun y t ↦ ψ (projIcc 0 1 zero_le_one (periodicEval y.1 (t - τ₀ t))))
        (fun y t ↦ ψ (projIcc 0 1 zero_le_one (periodicEval y.2 (t - τ₁ t))))
        (fun y ↦ hψc.comp_continuous (continuous_subtype_val.comp (continuous_projIcc.comp
          ((continuous_periodicEval y.1).comp (continuous_id.sub hτ₀c)))) fun _ ↦ Subtype.mem _)
        (fun y ↦ periodic_delayedEval (ψ := fun u : ℝ ↦ ψ (projIcc 0 1 zero_le_one u)) hτ₀p y.1)
        (fun y ↦ hψc.comp_continuous (continuous_subtype_val.comp (continuous_projIcc.comp
          ((continuous_periodicEval y.2).comp (continuous_id.sub hτ₁c)))) fun _ ↦ Subtype.mem _)
        (fun y ↦ periodic_delayedEval (ψ := fun u : ℝ ↦ ψ (projIcc 0 1 zero_le_one u))
          hτ₁p y.2) x := by rfl

theorem periodicEval_quasispeciesNemytskii_fst
    (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) (t : ℝ) :
    periodicEval (quasispeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
        τ₀ τ₁ ψ hτ₀c hτ₀p hτ₁c hτ₁p hψc x).1 t =
      f₀ t * q t * ψ (projIcc 0 1 zero_le_one (periodicEval x.1 (t - τ₀ t))) +
        f₁ t * p t * ψ (projIcc 0 1 zero_le_one (periodicEval x.2 (t - τ₁ t))) -
        periodicEval x.1 t * (f₀ t * ψ (projIcc 0 1 zero_le_one (periodicEval x.1 (t - τ₀ t))) +
          f₁ t * ψ (projIcc 0 1 zero_le_one (periodicEval x.2 (t - τ₁ t)))) := by
  simp only [quasispeciesNemytskii_apply, twoSpeciesNemytskii_apply,
    periodicEval_periodicNemytskii_fst, twoSpeciesRhsPair_fst]

theorem periodicEval_quasispeciesNemytskii_snd
    (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) (t : ℝ) :
    periodicEval (quasispeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
        τ₀ τ₁ ψ hτ₀c hτ₀p hτ₁c hτ₁p hψc x).2 t =
      f₀ t * (1 - q t) * ψ (projIcc 0 1 zero_le_one (periodicEval x.1 (t - τ₀ t))) +
        f₁ t * (1 - p t) * ψ (projIcc 0 1 zero_le_one (periodicEval x.2 (t - τ₁ t))) -
        periodicEval x.2 t * (f₀ t * ψ (projIcc 0 1 zero_le_one (periodicEval x.1 (t - τ₀ t))) +
          f₁ t * ψ (projIcc 0 1 zero_le_one (periodicEval x.2 (t - τ₁ t)))) := by
  simp only [quasispeciesNemytskii_apply, twoSpeciesNemytskii_apply,
    periodicEval_periodicNemytskii_snd, twoSpeciesRhsPair_snd]

theorem periodicEval_quasispeciesNemytskii_fst_of_mem_Icc
    {x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)}
    (hx₁ : ∀ s, periodicEval x.1 s ∈ Icc 0 1)
    (hx₂ : ∀ s, periodicEval x.2 s ∈ Icc 0 1) (t : ℝ) :
    periodicEval (quasispeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
        τ₀ τ₁ ψ hτ₀c hτ₀p hτ₁c hτ₁p hψc x).1 t =
      f₀ t * q t * ψ (periodicEval x.1 (t - τ₀ t)) +
        f₁ t * p t * ψ (periodicEval x.2 (t - τ₁ t)) -
        periodicEval x.1 t * (f₀ t * ψ (periodicEval x.1 (t - τ₀ t)) +
          f₁ t * ψ (periodicEval x.2 (t - τ₁ t))) := by
  rw [periodicEval_quasispeciesNemytskii_fst,
    projIcc_of_mem zero_le_one (hx₁ _), projIcc_of_mem zero_le_one (hx₂ _)]

theorem periodicEval_quasispeciesNemytskii_snd_of_mem_Icc
    {x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)}
    (hx₁ : ∀ s, periodicEval x.1 s ∈ Icc 0 1)
    (hx₂ : ∀ s, periodicEval x.2 s ∈ Icc 0 1) (t : ℝ) :
    periodicEval (quasispeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
        τ₀ τ₁ ψ hτ₀c hτ₀p hτ₁c hτ₁p hψc x).2 t =
      f₀ t * (1 - q t) * ψ (periodicEval x.1 (t - τ₀ t)) +
        f₁ t * (1 - p t) * ψ (periodicEval x.2 (t - τ₁ t)) -
        periodicEval x.2 t * (f₀ t * ψ (periodicEval x.1 (t - τ₀ t)) +
          f₁ t * ψ (periodicEval x.2 (t - τ₁ t))) := by
  rw [periodicEval_quasispeciesNemytskii_snd,
    projIcc_of_mem zero_le_one (hx₁ _), projIcc_of_mem zero_le_one (hx₂ _)]

/-- Continuity of `Papers.arxiv_2508_12424.quasispeciesNemytskii` under
`ContinuousOn ψ (Icc 0 1)`. -/
theorem continuous_quasispeciesNemytskii :
    Continuous (quasispeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
      τ₀ τ₁ ψ hτ₀c hτ₀p hτ₁c hτ₁p hψc) := by
  refine continuous_twoSpeciesNemytskii hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp _ _ _ _
    fun x₀ ε hε ↦ ?_
  obtain ⟨δ, hδ, hψ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).uniformContinuousOn_of_continuous hψc) ε hε
  refine ⟨δ, hδ, fun x hx t ↦ ?_⟩
  have hp1 : dist (projIcc 0 1 zero_le_one (periodicEval x.1 (t - τ₀ t)))
      (projIcc 0 1 zero_le_one (periodicEval x₀.1 (t - τ₀ t))) < δ :=
    ((LipschitzWith.projIcc zero_le_one).dist_le_mul _ _).trans_lt <| by
      simpa using (ContinuousMap.dist_apply_le_dist _).trans_lt
        ((by rw [Prod.dist_eq]; exact le_max_left _ _ : dist x.1 x₀.1 ≤ dist x x₀).trans_lt hx)
  have hp2 : dist (projIcc 0 1 zero_le_one (periodicEval x.2 (t - τ₁ t)))
      (projIcc 0 1 zero_le_one (periodicEval x₀.2 (t - τ₁ t))) < δ :=
    ((LipschitzWith.projIcc zero_le_one).dist_le_mul _ _).trans_lt <| by
      simpa using (ContinuousMap.dist_apply_le_dist _).trans_lt
        ((by rw [Prod.dist_eq]; exact le_max_right _ _ : dist x.2 x₀.2 ≤ dist x x₀).trans_lt hx)
  exact ⟨hψ_uc _ (projIcc 0 1 zero_le_one _).2 _ (projIcc 0 1 zero_le_one _).2 hp1,
    hψ_uc _ (projIcc 0 1 zero_le_one _).2 _ (projIcc 0 1 zero_le_one _).2 hp2⟩

/-- Boundedness of the image of `closure Ω` under `quasispeciesNemytskii`. -/
theorem bounded_quasispeciesNemytskii_image_closure
    {Ω : Set (C(AddCircle T, ℝ) × C(AddCircle T, ℝ))} (hΩ : Bornology.IsBounded Ω) :
    Bornology.IsBounded (quasispeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
      τ₀ τ₁ ψ hτ₀c hτ₀p hτ₁c hτ₁p hψc '' closure Ω) := by
  obtain ⟨u₀, _, hmax⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_isMaxOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hψc.abs
  exact isBounded_twoSpeciesNemytskii_image hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp _ _ _ _
    hΩ.closure (Mg := |ψ u₀|) (abs_nonneg _) fun x _ t ↦
      ⟨hmax (projIcc 0 1 zero_le_one _).2, hmax (projIcc 0 1 zero_le_one _).2⟩

/-- Fixed points of `mawhinOp (quasispeciesNemytskii ...)` taking values in `[0, 1] × [0, 1]`
coincide with global `T`-periodic solutions of `IsQuasispeciesSol` from `Model.lean`. -/
theorem fixedPt_quasispeciesNemytskii_iff_of_mem_Icc
    {x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)}
    (hx : ∀ t, periodicEval x.1 t ∈ Icc 0 1 ∧ periodicEval x.2 t ∈ Icc 0 1) :
    x = mawhinOp (quasispeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
        τ₀ τ₁ ψ hτ₀c hτ₀p hτ₁c hτ₁p hψc) x ↔
      IsQuasispeciesSol 1 ![f₀, f₁] ![τ₀, τ₁] (twoSpeciesMatrix q p) ψ
        ![periodicEval x.1, periodicEval x.2] := by
  rw [← mawhinHomotopyMap_one, fixedPt_mawhinHomotopyMap_pos_iff _ zero_lt_one,
    isQuasispeciesSol_iff]
  simp only [one_mul,
    periodicEval_quasispeciesNemytskii_fst_of_mem_Icc T f₀ f₁ q p _ _ _ _ _ _ _ _
      τ₀ τ₁ ψ _ _ _ _ _ (fun t ↦ (hx t).1) (fun t ↦ (hx t).2),
    periodicEval_quasispeciesNemytskii_snd_of_mem_Icc T f₀ f₁ q p _ _ _ _ _ _ _ _
      τ₀ τ₁ ψ _ _ _ _ _ (fun t ↦ (hx t).1) (fun t ↦ (hx t).2),
    quasispeciesRhs_apply, outflowPhi_apply]
  have hsum : ∀ (g : Fin (1 + 1) → ℝ), (∑ j : Fin (1 + 1), g j) = g 0 + g 1 := fun g ↦
    Fin.sum_univ_two g
  constructor
  · intro h t i; fin_cases i
    · rw [show (⟨0, by omega⟩ : Fin (1 + 1)) = 0 from rfl, hsum, hsum]
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, twoSpeciesMatrix_apply_zero_zero,
        twoSpeciesMatrix_apply_one_zero] using (h t).1
    · rw [show (⟨1, by omega⟩ : Fin (1 + 1)) = 1 from rfl, hsum, hsum]
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, twoSpeciesMatrix_apply_zero_one,
        twoSpeciesMatrix_apply_one_one] using (h t).2
  · intro h t; refine ⟨?_, ?_⟩
    · have h0 := h t 0; rw [hsum, hsum] at h0
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, twoSpeciesMatrix_apply_zero_zero,
        twoSpeciesMatrix_apply_one_zero] using h0
    · have h1 := h t 1; rw [hsum, hsum] at h1
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, twoSpeciesMatrix_apply_zero_one,
        twoSpeciesMatrix_apply_one_one] using h1

end Quasispecies
end TwoSpeciesSpecializations

end Papers.arxiv_2508_12424
