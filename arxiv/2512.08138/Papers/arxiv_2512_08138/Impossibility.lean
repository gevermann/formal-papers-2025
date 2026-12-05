module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Panayotis Mertikopoulos,
   Nicholas Bambos, Jose Blanchet, "Robust equilibria in continuous games: From strategic to
   dynamic robustness", arXiv:2512.08138 (v1), https://arxiv.org/abs/2512.08138. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2512_08138.MirrorExamples
public import Papers.arxiv_2512_08138.StrategicRobustness

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Convex.Differentiability

/-!
# FTRL Stationarity and Relative-Interior Impossibility (`arXiv:2512.08138v1`)

Formalization under standard Lean axioms of Follow-the-Regularized-Leader (`FTRL`) dynamics,
limit-point stationarity under deterministic payoff-gradient feedback, relative-interior polar cone
and parallel subgradient uniqueness, nonsmooth counterexample for parallel uniqueness, and
almost-sure non-convergence to relative-interior equilibria under i.i.d. stochastic first-order
feedback (with singleton-action-set counterexample) from Sections 2.2 and 4 and Appendix C.2 of
Kyriakos Lotidis, Panayotis Mertikopoulos, Nicholas Bambos, and Jose Blanchet, *Robust equilibria
in continuous games: From strategic to dynamic robustness* (`arXiv:2512.08138v1`).

## Main declarations

- **FTRL recursion & closed-loop trajectories** (§2.2): `ftrlDual`, `ftrlPrimal`,
  `ContinuousGame.ftrlDualDet`, `ContinuousGame.ftrlPrimalDet`, `ContinuousGame.ftrlDualSFO`,
  `ContinuousGame.ftrlPrimalSFO`.
- **Deterministic limit stationarity & non-concave counterexample** (§4, `prop:noneq`):
  `ContinuousGame.isStampacchiaVI_of_tendsto_ftrlPrimalDet`,
  `ContinuousGame.isNashEquilibrium_of_tendsto_ftrlPrimalDet`,
  `ContinuousGame.isLocalNashEquilibrium_of_tendsto_ftrlPrimalDet_of_concave`,
  `nonConcaveQuadraticGame`, `exists_tendsto_ftrlPrimalDet_not_isLocalNashEquilibrium`.
- **Perpendicular subspace, polar cone & parallel subgradient uniqueness** (Appendix C.2,
  `lem:polar`, `PIUNIQ`): `perpSpace`, `perpSpace_eq_vectorSpan_orthogonal`,
  `perpSpace_coe_eq_polarCone_of_mem_intrinsicInterior`, `parProj`,
  `parProj_mem_regSubdiff`, `parProj_eq_of_mem_regSubdiff`, `tendsto_parProj_of_mem_regSubdiff`,
  `exists_mem_intrinsicInterior_parProj_ne_of_nonsmooth`.
- **Relative-interior stochastic FTRL impossibility** (§4, `prop:lim-interior` and Remark):
  `ContinuousGame.measure_tendsto_ftrlPrimalSFO_eq_zero_of_dir_var_pos`,
  `ContinuousGame.measureReal_tendsto_ftrlPrimalSFO_eq_zero_of_dir_var_pos`,
  `ContinuousGame.measure_tendsto_ftrlPrimalSFO_eq_zero`,
  `ContinuousGame.measureReal_tendsto_ftrlPrimalSFO_eq_zero`,
  `exists_singleton_tendsto_ftrlPrimalSFO_eq_one`.

## Source correspondence

- `\eqref{eq:FTRL}` (`Body/Prelims.tex:84-90`): `ftrlDual`, `ftrlPrimal`,
  `ContinuousGame.ftrlDualDet`, `ContinuousGame.ftrlPrimalDet`, `ContinuousGame.ftrlDualSFO`,
  `ContinuousGame.ftrlPrimalSFO`.
- `prop:noneq` (`Body/Dynamic.tex:13-17`, `Appendix/App-Dynamic.tex:152-182`):
  `ContinuousGame.isStampacchiaVI_of_tendsto_ftrlPrimalDet`,
  `ContinuousGame.isNashEquilibrium_of_tendsto_ftrlPrimalDet`,
  `ContinuousGame.isLocalNashEquilibrium_of_tendsto_ftrlPrimalDet_of_concave`,
  `exists_tendsto_ftrlPrimalDet_not_isLocalNashEquilibrium`.
- `lem:polar` and `PIUNIQ` (`Appendix/App-Dynamic.tex:199-218, 258-299`): `perpSpace`,
  `perpSpace_coe_eq_polarCone_of_mem_intrinsicInterior`, `parProj`, `parProj_mem_regSubdiff`,
  `parProj_eq_of_mem_regSubdiff`, `tendsto_parProj_of_mem_regSubdiff`,
  `exists_mem_intrinsicInterior_parProj_ne_of_nonsmooth`.
- `prop:lim-interior` and directional Remark (`Body/Dynamic.tex:24-37`,
  `Appendix/App-Dynamic.tex:189-255`):
  `ContinuousGame.measure_tendsto_ftrlPrimalSFO_eq_zero_of_dir_var_pos`,
  `ContinuousGame.measure_tendsto_ftrlPrimalSFO_eq_zero`, and the non-degeneracy witness
  `exists_singleton_tendsto_ftrlPrimalSFO_eq_one` (noting that `prop:lim-interior` implicitly
  excludes singleton feasible sets via `∃ p ∈ G.feasibleSet, p ≠ xStar`).
-/

public section

namespace Papers.arxiv_2512_08138

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

/-! ### Section 1: FTRL Dual and Primal Recursions -/

section FtrlRecursion

/-- Dual FTRL state sequence `y_0 = y₀`, `y_{n+1} = y_n + γ • vhat n`. -/
def ftrlDual {F : Type*} [AddCommMonoid F] [SMul ℝ F] (γ : ℝ) (y₀ : F) (vhat : ℕ → F) : ℕ → F
  | 0 => y₀
  | n + 1 => ftrlDual γ y₀ vhat n + γ • vhat n

/-- Unfolding characterization of `ftrlDual` at `0` and `n + 1`. -/
theorem ftrlDual_def {F : Type*} [AddCommMonoid F] [SMul ℝ F] (γ : ℝ) (y₀ : F) (vhat : ℕ → F) :
    ftrlDual γ y₀ vhat 0 = y₀ ∧
      ∀ n, ftrlDual γ y₀ vhat (n + 1) = ftrlDual γ y₀ vhat n + γ • vhat n := by
  exact ⟨rfl, fun _ ↦ rfl⟩

@[simp]
theorem ftrlDual_zero {F : Type*} [AddCommMonoid F] [SMul ℝ F] (γ : ℝ) (y₀ : F) (vhat : ℕ → F) :
    ftrlDual γ y₀ vhat 0 = y₀ := by
  rfl

@[simp]
theorem ftrlDual_succ {F : Type*} [AddCommMonoid F] [SMul ℝ F] (γ : ℝ) (y₀ : F) (vhat : ℕ → F)
    (n : ℕ) : ftrlDual γ y₀ vhat (n + 1) = ftrlDual γ y₀ vhat n + γ • vhat n := by
  rfl

/-- Explicit prefix-sum formula `ftrlDual γ y₀ vhat n = y₀ + γ • ∑ k ∈ Finset.range n, vhat k`. -/
theorem ftrlDual_eq_add_sum {F : Type*} [AddCommMonoid F] [Module ℝ F] (γ : ℝ) (y₀ : F)
    (vhat : ℕ → F) (n : ℕ) :
    ftrlDual γ y₀ vhat n = y₀ + γ • ∑ k ∈ Finset.range n, vhat k := by
  induction n with
  | zero => simp
  | succ n ih => rw [ftrlDual_succ, ih, Finset.sum_range_succ, smul_add, add_assoc]

/-- Interval-sum increment formula for `ftrlDual` between `n₀` and `n ≥ n₀`. -/
theorem ftrlDual_eq_of_le {F : Type*} [AddCommGroup F] [Module ℝ F] (γ : ℝ) (y₀ : F)
    (vhat : ℕ → F) {n₀ n : ℕ} (hle : n₀ ≤ n) :
    ftrlDual γ y₀ vhat n = ftrlDual γ y₀ vhat n₀ + γ • ∑ k ∈ Finset.Ico n₀ n, vhat k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, ftrlDual_succ, ih (Nat.le_add_right n₀ m),
      Finset.sum_Ico_succ_top (Nat.le_add_right n₀ m), smul_add, add_assoc]

/-- Primal FTRL iterate `x_n = R.mirrorMap (ftrlDual γ y₀ vhat n)`. -/
noncomputable def ftrlPrimal {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X : Set F} (R : Regularizer F X) (γ : ℝ) (y₀ : F) (vhat : ℕ → F) (n : ℕ) : F :=
  R.mirrorMap (ftrlDual γ y₀ vhat n)

/-- Definitional unfolding of `ftrlPrimal`. -/
theorem ftrlPrimal_def {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X : Set F}
    (R : Regularizer F X) (γ : ℝ) (y₀ : F) (vhat : ℕ → F) :
    ftrlPrimal R γ y₀ vhat = fun n ↦ R.mirrorMap (ftrlDual γ y₀ vhat n) := by
  rfl

@[simp]
theorem ftrlPrimal_apply {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X : Set F}
    (R : Regularizer F X) (γ : ℝ) (y₀ : F) (vhat : ℕ → F) (n : ℕ) :
    ftrlPrimal R γ y₀ vhat n = R.mirrorMap (ftrlDual γ y₀ vhat n) := by
  rfl

/-- Every primal FTRL iterate belongs to the feasible strategy set `X`. -/
theorem ftrlPrimal_mem {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X : Set F}
    (R : Regularizer F X) (γ : ℝ) (y₀ : F) (vhat : ℕ → F) (n : ℕ) :
    ftrlPrimal R γ y₀ vhat n ∈ X :=
  R.mirrorMap_mem _

/-- Every primal FTRL iterate belongs to `proxDom X R`. -/
theorem ftrlPrimal_mem_proxDom {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X : Set F} (R : Regularizer F X) (γ : ℝ) (y₀ : F) (vhat : ℕ → F) (n : ℕ) :
    ftrlPrimal R γ y₀ vhat n ∈ proxDom X R := by
  rw [← R.range_mirrorMap_eq_proxDom]
  exact ⟨ftrlDual γ y₀ vhat n, rfl⟩

/-- At every step `n`, the dual FTRL state belongs to
`regSubdiff X R (ftrlPrimal R γ y₀ vhat n)`. -/
theorem ftrlDual_mem_regSubdiff_ftrlPrimal {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {X : Set F} (R : Regularizer F X) (γ : ℝ) (y₀ : F) (vhat : ℕ → F)
    (n : ℕ) : ftrlDual γ y₀ vhat n ∈ regSubdiff X R (ftrlPrimal R γ y₀ vhat n) :=
  R.mirrorMap_mem_regSubdiff _

section ClosedLoopGameFtrl

variable {N : ℕ} {E : Fin N → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

/-- Closed-loop deterministic FTRL dual trajectory with perfect gradient feedback
`vhat_n = G.payField (x_n)`. -/
noncomputable def ContinuousGame.ftrlDualDet (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ) (y₀ : PiLp 2 E) : ℕ → PiLp 2 E
  | 0 => y₀
  | n + 1 =>
    G.ftrlDualDet R γ y₀ n + γ • G.payField (R.mirrorMap (G.ftrlDualDet R γ y₀ n))

/-- Unfolding characterization of `ContinuousGame.ftrlDualDet`. -/
theorem ContinuousGame.ftrlDualDet_def (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ) (y₀ : PiLp 2 E) :
    G.ftrlDualDet R γ y₀ 0 = y₀ ∧
      ∀ n, G.ftrlDualDet R γ y₀ (n + 1) =
        G.ftrlDualDet R γ y₀ n + γ • G.payField (R.mirrorMap (G.ftrlDualDet R γ y₀ n)) := by
  exact ⟨rfl, fun _ ↦ rfl⟩

@[simp]
theorem ContinuousGame.ftrlDualDet_zero (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ) (y₀ : PiLp 2 E) :
    G.ftrlDualDet R γ y₀ 0 = y₀ := by
  rfl

@[simp]
theorem ContinuousGame.ftrlDualDet_succ (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ) (y₀ : PiLp 2 E) (n : ℕ) :
    G.ftrlDualDet R γ y₀ (n + 1) =
      G.ftrlDualDet R γ y₀ n + γ • G.payField (R.mirrorMap (G.ftrlDualDet R γ y₀ n)) := by
  rfl

/-- Closed-loop deterministic FTRL primal trajectory
`x_n = R.mirrorMap (G.ftrlDualDet R γ y₀ n)`. -/
noncomputable def ContinuousGame.ftrlPrimalDet (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ) (y₀ : PiLp 2 E) (n : ℕ) : PiLp 2 E :=
  R.mirrorMap (G.ftrlDualDet R γ y₀ n)

/-- Definitional unfolding of `ContinuousGame.ftrlPrimalDet`. -/
theorem ContinuousGame.ftrlPrimalDet_def (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ) (y₀ : PiLp 2 E) :
    G.ftrlPrimalDet R γ y₀ = fun n ↦ R.mirrorMap (G.ftrlDualDet R γ y₀ n) := by
  rfl

@[simp]
theorem ContinuousGame.ftrlPrimalDet_apply (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ) (y₀ : PiLp 2 E) (n : ℕ) :
    G.ftrlPrimalDet R γ y₀ n = R.mirrorMap (G.ftrlDualDet R γ y₀ n) := by
  rfl

/-- Bridge identifying `G.ftrlDualDet` with `ftrlDual` driven by `n ↦ G.payField (x_n)`. -/
theorem ContinuousGame.ftrlDualDet_eq_ftrlDual (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ) (y₀ : PiLp 2 E) :
    G.ftrlDualDet R γ y₀ = ftrlDual γ y₀ (fun n ↦ G.payField (G.ftrlPrimalDet R γ y₀ n)) := by
  ext n : 1
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- Bridge identifying `G.ftrlPrimalDet` with `ftrlPrimal` driven by `n ↦ G.payField (x_n)`. -/
theorem ContinuousGame.ftrlPrimalDet_eq_ftrlPrimal (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ) (y₀ : PiLp 2 E) :
    G.ftrlPrimalDet R γ y₀ =
      ftrlPrimal R γ y₀ (fun n ↦ G.payField (G.ftrlPrimalDet R γ y₀ n)) := by
  ext n : 1
  rw [ContinuousGame.ftrlPrimalDet_apply, G.ftrlDualDet_eq_ftrlDual]
  rfl

/-- Closed-loop stochastic first-order (SFO) FTRL dual trajectory driven by additive noise `u`:
`y_{n+1} = y_n + γ • (G.payField (R.mirrorMap y_n) + u n)`. -/
noncomputable def ContinuousGame.ftrlDualSFO (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ) (y₀ : PiLp 2 E) (u : ℕ → PiLp 2 E) :
    ℕ → PiLp 2 E
  | 0 => y₀
  | n + 1 =>
    G.ftrlDualSFO R γ y₀ u n +
      γ • (G.payField (R.mirrorMap (G.ftrlDualSFO R γ y₀ u n)) + u n)

/-- Unfolding characterization of `ContinuousGame.ftrlDualSFO`. -/
theorem ContinuousGame.ftrlDualSFO_def (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ) (y₀ : PiLp 2 E) (u : ℕ → PiLp 2 E) :
    G.ftrlDualSFO R γ y₀ u 0 = y₀ ∧
      ∀ n, G.ftrlDualSFO R γ y₀ u (n + 1) =
        G.ftrlDualSFO R γ y₀ u n +
          γ • (G.payField (R.mirrorMap (G.ftrlDualSFO R γ y₀ u n)) + u n) := by
  exact ⟨rfl, fun _ ↦ rfl⟩

@[simp]
theorem ContinuousGame.ftrlDualSFO_zero (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ) (y₀ : PiLp 2 E) (u : ℕ → PiLp 2 E) :
    G.ftrlDualSFO R γ y₀ u 0 = y₀ := by
  rfl

@[simp]
theorem ContinuousGame.ftrlDualSFO_succ (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ) (y₀ : PiLp 2 E) (u : ℕ → PiLp 2 E)
    (n : ℕ) :
    G.ftrlDualSFO R γ y₀ u (n + 1) =
      G.ftrlDualSFO R γ y₀ u n +
        γ • (G.payField (R.mirrorMap (G.ftrlDualSFO R γ y₀ u n)) + u n) := by
  rfl

/-- Closed-loop SFO FTRL primal trajectory `x_n = R.mirrorMap (G.ftrlDualSFO R γ y₀ u n)`. -/
noncomputable def ContinuousGame.ftrlPrimalSFO (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ) (y₀ : PiLp 2 E) (u : ℕ → PiLp 2 E)
    (n : ℕ) : PiLp 2 E :=
  R.mirrorMap (G.ftrlDualSFO R γ y₀ u n)

/-- Definitional unfolding of `ContinuousGame.ftrlPrimalSFO`. -/
theorem ContinuousGame.ftrlPrimalSFO_def (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ) (y₀ : PiLp 2 E) (u : ℕ → PiLp 2 E) :
    G.ftrlPrimalSFO R γ y₀ u = fun n ↦ R.mirrorMap (G.ftrlDualSFO R γ y₀ u n) := by
  rfl

@[simp]
theorem ContinuousGame.ftrlPrimalSFO_apply (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ) (y₀ : PiLp 2 E) (u : ℕ → PiLp 2 E)
    (n : ℕ) : G.ftrlPrimalSFO R γ y₀ u n = R.mirrorMap (G.ftrlDualSFO R γ y₀ u n) := by
  rfl

/-- Bridge identifying `G.ftrlDualSFO` with `ftrlDual` driven by `n ↦ G.payField (x_n) + u n`. -/
theorem ContinuousGame.ftrlDualSFO_eq_ftrlDual (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ) (y₀ : PiLp 2 E) (u : ℕ → PiLp 2 E) :
    G.ftrlDualSFO R γ y₀ u =
      ftrlDual γ y₀ (fun n ↦ G.payField (G.ftrlPrimalSFO R γ y₀ u n) + u n) := by
  ext n : 1
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- With zero noise, `G.ftrlDualSFO` reduces to `G.ftrlDualDet`. -/
@[simp]
theorem ContinuousGame.ftrlDualSFO_zero_noise (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ) (y₀ : PiLp 2 E) :
    G.ftrlDualSFO R γ y₀ 0 = G.ftrlDualDet R γ y₀ := by
  ext n : 1
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- With zero noise, `G.ftrlPrimalSFO` reduces to `G.ftrlPrimalDet`. -/
@[simp]
theorem ContinuousGame.ftrlPrimalSFO_zero_noise (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) (γ : ℝ) (y₀ : PiLp 2 E) :
    G.ftrlPrimalSFO R γ y₀ 0 = G.ftrlPrimalDet R γ y₀ := by
  ext n : 1
  simp

end ClosedLoopGameFtrl

end FtrlRecursion

/-! ### Section 2: Deterministic FTRL Limit Stationarity and Non-Concave Counterexample -/

section DeterministicStationarity

variable {N : ℕ} {E : Fin N → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

/-- Any limit `xBar` of deterministic FTRL iterates `G.ftrlPrimalDet R γ y₀` with positive
step-size `γ > 0` satisfies the Stampacchia variational inequality `G.IsStampacchiaVI xBar`. -/
theorem ContinuousGame.isStampacchiaVI_of_tendsto_ftrlPrimalDet (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) {γ : ℝ} (hγ : 0 < γ) (y₀ : PiLp 2 E)
    {xBar : PiLp 2 E} (htend : Tendsto (G.ftrlPrimalDet R γ y₀) atTop (𝓝 xBar)) :
    G.IsStampacchiaVI xBar := by
  set x := G.ftrlPrimalDet R γ y₀
  set y := G.ftrlDualDet R γ y₀
  have hx_mem : ∀ n, x n ∈ G.feasibleSet := fun n ↦ R.mirrorMap_mem (y n)
  have hxBar : xBar ∈ G.feasibleSet :=
    G.isClosed_feasibleSet.mem_of_tendsto htend (Eventually.of_forall hx_mem)
  rw [G.isStampacchiaVI_iff]
  refine ⟨hxBar, fun p hp ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  set c : ℝ := ⟪G.payField xBar, p - xBar⟫_ℝ / 2
  have hc_pos : 0 < c := half_pos hlt
  obtain ⟨M, hM⟩ := (G.isCompact_feasibleSet.image G.continuous_payField.norm).bddAbove
  set B : ℝ := max 1 M
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
  have hnorm_le : ∀ z ∈ G.feasibleSet, ‖G.payField z‖ ≤ B := fun z hz ↦
    (hM ⟨z, hz, rfl⟩).trans (le_max_right 1 M)
  have hcont_inner : Continuous (fun z ↦ ⟪G.payField z, p - z⟫_ℝ) :=
    G.continuous_payField.inner (continuous_const.sub continuous_id)
  have hev_inner : ∀ᶠ n in atTop, c ≤ ⟪G.payField (x n), p - x n⟫_ℝ := by
    have hlim : Tendsto (fun n ↦ ⟪G.payField (x n), p - x n⟫_ℝ) atTop (𝓝 (2 * c)) := by
      have heq : 2 * c = ⟪G.payField xBar, p - xBar⟫_ℝ := by ring
      rw [heq]
      exact (hcont_inner.tendsto xBar).comp htend
    exact ((tendsto_order.mp hlim).1 c (by linarith)).mono fun _ h ↦ h.le
  have hev_dist : ∀ᶠ n in atTop, ‖x n - xBar‖ < c / (4 * B) := by
    have hball : Metric.ball xBar (c / (4 * B)) ∈ 𝓝 xBar :=
      Metric.ball_mem_nhds xBar (by positivity)
    filter_upwards [htend hball] with n hn
    simpa [Metric.mem_ball, dist_eq_norm] using hn
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hev_inner.and hev_dist)
  have hbound : ∀ m : ℕ,
      R.minVal - ‖y n₀‖ * Metric.diam G.feasibleSet + γ * (c / 2) * (m : ℝ) ≤ R p := by
    intro m
    set n := n₀ + m
    have hle_n : n₀ ≤ n := Nat.le_add_right n₀ m
    have hy_sub : y n ∈ regSubdiff G.feasibleSet R (x n) := R.mirrorMap_mem_regSubdiff (y n)
    have hsupp : R (x n) + ⟪y n, p - x n⟫_ℝ ≤ R p := add_inner_le_of_mem_regSubdiff hy_sub hp
    have hy_decomp : y n = y n₀ + γ • ∑ k ∈ Finset.Ico n₀ n, G.payField (x k) := by
      have hfd : y n = ftrlDual γ y₀ (fun k ↦ G.payField (x k)) n :=
        congrArg (fun f ↦ f n) (G.ftrlDualDet_eq_ftrlDual R γ y₀)
      have hfd₀ : y n₀ = ftrlDual γ y₀ (fun k ↦ G.payField (x k)) n₀ :=
        congrArg (fun f ↦ f n₀) (G.ftrlDualDet_eq_ftrlDual R γ y₀)
      rw [ftrlDual_eq_of_le _ _ _ hle_n, ← hfd₀] at hfd
      exact hfd
    have hsum_ge : (m : ℝ) * (c / 2) ≤
        ∑ k ∈ Finset.Ico n₀ n, ⟪G.payField (x k), p - x n⟫_ℝ := by
      have hcard : (Finset.Ico n₀ n).card = m := by simp [n]
      rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_ge : n₀ ≤ k := (Finset.mem_Ico.mp hk).1
      have h_in_k : c ≤ ⟪G.payField (x k), p - x k⟫_ℝ := (hn₀ k hk_ge).1
      have h_dist_k : ‖x k - xBar‖ < c / (4 * B) := (hn₀ k hk_ge).2
      have h_dist_n : ‖x n - xBar‖ < c / (4 * B) := (hn₀ n hle_n).2
      have h_diff_kn : ‖x k - x n‖ ≤ c / (2 * B) := by
        calc ‖x k - x n‖ = ‖(x k - xBar) - (x n - xBar)‖ := by congr 1; abel
          _ ≤ ‖x k - xBar‖ + ‖x n - xBar‖ := norm_sub_le _ _
          _ ≤ c / (4 * B) + c / (4 * B) := add_le_add h_dist_k.le h_dist_n.le
          _ = c / (2 * B) := by ring
      have h_err : -⟪G.payField (x k), x k - x n⟫_ℝ ≤ c / 2 := by
        calc -⟪G.payField (x k), x k - x n⟫_ℝ
            = ⟪G.payField (x k), x n - x k⟫_ℝ := by rw [← inner_neg_right, neg_sub]
          _ ≤ ‖G.payField (x k)‖ * ‖x n - x k‖ := real_inner_le_norm _ _
          _ = ‖G.payField (x k)‖ * ‖x k - x n‖ := by rw [norm_sub_rev]
          _ ≤ B * (c / (2 * B)) :=
              mul_le_mul (hnorm_le (x k) (hx_mem k)) h_diff_kn (norm_nonneg _) hB_pos.le
          _ = c / 2 := by field_simp [hB_pos.ne']
      have hsplit : ⟪G.payField (x k), p - x n⟫_ℝ =
          ⟪G.payField (x k), p - x k⟫_ℝ + ⟪G.payField (x k), x k - x n⟫_ℝ := by
        rw [← inner_add_right, sub_add_sub_cancel]
      linarith
    have hinner_y₀ : -‖y n₀‖ * Metric.diam G.feasibleSet ≤ ⟪y n₀, p - x n⟫_ℝ := by
      have hcs : -⟪y n₀, p - x n⟫_ℝ ≤ ‖y n₀‖ * ‖p - x n‖ := by
        calc -⟪y n₀, p - x n⟫_ℝ = ⟪y n₀, x n - p⟫_ℝ := by rw [← inner_neg_right, neg_sub]
          _ ≤ ‖y n₀‖ * ‖x n - p‖ := real_inner_le_norm _ _
          _ = ‖y n₀‖ * ‖p - x n‖ := by rw [norm_sub_rev]
      have hdiam : ‖p - x n‖ ≤ Metric.diam G.feasibleSet := by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem G.isCompact_feasibleSet.isBounded hp (hx_mem n)
      linarith [mul_le_mul_of_nonneg_left hdiam (norm_nonneg (y n₀))]
    have hinner_yn : ⟪y n, p - x n⟫_ℝ =
        ⟪y n₀, p - x n⟫_ℝ + γ * ∑ k ∈ Finset.Ico n₀ n, ⟪G.payField (x k), p - x n⟫_ℝ := by
      rw [hy_decomp, inner_add_left, real_inner_smul_left, sum_inner]
    have hmin : R.minVal ≤ R (x n) := R.minVal_le (hx_mem n)
    have hγ_sum : γ * (c / 2) * (m : ℝ) ≤
        γ * ∑ k ∈ Finset.Ico n₀ n, ⟪G.payField (x k), p - x n⟫_ℝ := by
      nlinarith [mul_le_mul_of_nonneg_left hsum_ge hγ.le]
    linarith
  obtain ⟨m, hm⟩ := exists_nat_gt
    ((R p - (R.minVal - ‖y n₀‖ * Metric.diam G.feasibleSet)) / (γ * (c / 2)))
  have hγc : 0 < γ * (c / 2) := mul_pos hγ (half_pos hc_pos)
  have hgt : R p < R.minVal - ‖y n₀‖ * Metric.diam G.feasibleSet + γ * (c / 2) * (m : ℝ) := by
    have hm' := (div_lt_iff₀ hγc).mp hm
    linarith
  linarith [hbound m]

/-- Under unilateral payoff concavity at `xBar`, any deterministic FTRL limit `xBar` (`γ > 0`) is a
global Nash equilibrium of `G`. -/
theorem ContinuousGame.isNashEquilibrium_of_tendsto_ftrlPrimalDet (G : ContinuousGame N E)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) {γ : ℝ} (hγ : 0 < γ) (y₀ : PiLp 2 E)
    {xBar : PiLp 2 E}
    (hconc : ∀ i, ConcaveOn ℝ (G.X i) (fun z ↦ G.u i (updateProfile xBar i z)))
    (htend : Tendsto (G.ftrlPrimalDet R γ y₀) atTop (𝓝 xBar)) :
    G.IsNashEquilibrium xBar :=
  (G.isNashEquilibrium_iff_isStampacchiaVI_of_concave hconc).mpr
    (G.isStampacchiaVI_of_tendsto_ftrlPrimalDet R hγ y₀ htend)

/-- On an individually concave game `G`, any deterministic FTRL limit `xBar` (`γ > 0`) is a local
Nash equilibrium (and in fact a global Nash equilibrium). -/
theorem ContinuousGame.isLocalNashEquilibrium_of_tendsto_ftrlPrimalDet_of_concave
    {G : ContinuousGame N E} (hconc : G.IsIndividuallyConcave)
    (R : Regularizer (PiLp 2 E) G.feasibleSet) {γ : ℝ} (hγ : 0 < γ) (y₀ : PiLp 2 E)
    {xBar : PiLp 2 E} (htend : Tendsto (G.ftrlPrimalDet R γ y₀) atTop (𝓝 xBar)) :
    G.IsLocalNashEquilibrium xBar :=
  (G.isNashEquilibrium_of_tendsto_ftrlPrimalDet R hγ y₀
    (G.isIndividuallyConcave_iff.mp hconc xBar) htend).isLocalNashEquilibrium

/-- Non-concave 1-player continuous game on `[-1, 1]` with convex payoff `u(x) = x^2`. -/
noncomputable def nonConcaveQuadraticGame : ContinuousGame 1 (fun _ ↦ ℝ) where
  X _ := Set.Icc (-1 : ℝ) 1
  nonempty_X _ := ⟨0, by norm_num⟩
  isCompact_X _ := isCompact_Icc
  convex_X _ := convex_Icc (-1) 1
  u _ x := (x 0) ^ 2
  contDiff_u _ := (contDiff_coord_proj (0 : Fin 1)).pow 2

/-- Without individual concavity, deterministic FTRL can converge (indeed remain stationary) at a
Stampacchia VI point (`0` for `u(x) = x^2` on `[-1, 1]`) that is a strict payoff minimizer rather
than a local Nash equilibrium. -/
theorem exists_tendsto_ftrlPrimalDet_not_isLocalNashEquilibrium :
    ∃ (G : ContinuousGame 1 (fun _ ↦ ℝ)) (R : Regularizer (PiLp 2 (fun _ : Fin 1 ↦ ℝ))
        G.feasibleSet) (y₀ xBar : PiLp 2 (fun _ : Fin 1 ↦ ℝ)),
      (∀ γ > 0, Tendsto (G.ftrlPrimalDet R γ y₀) atTop (𝓝 xBar)) ∧
        G.IsStampacchiaVI xBar ∧ ¬ G.IsLocalNashEquilibrium xBar := by
  let G := nonConcaveQuadraticGame
  let R := euclideanRegularizer G.nonempty_feasibleSet G.isCompact_feasibleSet G.convex_feasibleSet
  have h0_mem : (0 : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) ∈ G.feasibleSet := by
    rw [ContinuousGame.mem_feasibleSet_iff]
    intro i
    change (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1
    norm_num
  have hR_eq : (R : PiLp 2 (fun _ : Fin 1 ↦ ℝ) → ℝ) = euclideanReg := by
    ext z
    simp [R, euclideanReg_apply]
  have hQ0 : R.mirrorMap 0 = 0 := by
    refine R.mirrorMap_eq_of_mem_regSubdiff ?_
    rw [hR_eq]
    exact self_mem_regSubdiff_euclideanReg h0_mem
  have hpf0 : G.payField 0 = 0 := by
    ext i
    fin_cases i
    dsimp only
    rw [PiLp.zero_apply, G.payField_apply, G.payFieldCoord_def]
    have hfun : (fun z : ℝ ↦ G.u 0 (updateProfile 0 0 z)) = fun z : ℝ ↦ z ^ 2 := by
      ext z
      simp [G, nonConcaveQuadraticGame]
    change gradient (fun z : ℝ ↦ G.u 0 (updateProfile 0 0 z)) (0 : ℝ) = 0
    rw [hfun]
    have hgrad : HasGradientAt (fun z : ℝ ↦ z ^ 2) (2 * (0 : ℝ)) 0 := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert (hasDerivAt_pow 2 (0 : ℝ)).hasFDerivAt using 1
      ext
      simp
    simpa using hgrad.gradient
  refine ⟨G, R, 0, 0, fun γ _ ↦ ?_, ?_, ?_⟩
  · have hconst : ∀ n, G.ftrlDualDet R γ 0 n = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp [ih, hQ0, hpf0]
    have hpconst : G.ftrlPrimalDet R γ 0 = fun _ ↦ 0 := by
      ext n : 1
      simp [hconst n, hQ0]
    rw [hpconst]
    exact tendsto_const_nhds
  · rw [G.isStampacchiaVI_iff]
    exact ⟨h0_mem, fun x _ ↦ by simp [hpf0]⟩
  · intro hlne
    obtain ⟨_, δ, hδ, hle⟩ := (G.isLocalNashEquilibrium_iff_coord 0).mp hlne
    set z : ℝ := min (1 / 2) (δ / 2)
    have hz_pos : 0 < z := lt_min (by norm_num) (half_pos hδ)
    have hz_mem : z ∈ G.X 0 := ⟨by linarith, (min_le_left _ _).trans (by norm_num)⟩
    have hz_dist : ‖z - (0 : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) 0‖ < δ := by
      rw [PiLp.zero_apply, sub_zero, Real.norm_of_nonneg hz_pos.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    have hbad := hle 0 z hz_mem hz_dist
    have hval1 : G.u 0 (updateProfile 0 0 z) = z ^ 2 := by simp [G, nonConcaveQuadraticGame]
    have hval0 : G.u 0 0 = 0 := by simp [G, nonConcaveQuadraticGame]
    rw [hval1, hval0] at hbad
    linarith [sq_pos_of_pos hz_pos]

end DeterministicStationarity

/-! ### Section 3: Perpendicular Subspace, Polar Cone, and Parallel Subgradient Uniqueness -/

section PolarAndParallelSubgradient

section InnerProduct

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Subspace `perpSpace X = {y : F | ∀ x ∈ X, ∀ p ∈ X, ⟪y, p - x⟫_ℝ = 0}` orthogonal to all
chords of `X`. -/
def perpSpace (X : Set F) : Submodule ℝ F where
  carrier := {y : F | ∀ x ∈ X, ∀ p ∈ X, ⟪y, p - x⟫_ℝ = 0}
  zero_mem' := by simp
  add_mem' {y₁ y₂} hy₁ hy₂ x hx p hp := by
    rw [inner_add_left, hy₁ x hx p hp, hy₂ x hx p hp, add_zero]
  smul_mem' c {y} hy x hx p hp := by
    rw [inner_smul_left, hy x hx p hp, mul_zero]

/-- Definitional unfolding of `perpSpace`. -/
theorem perpSpace_def (X : Set F) :
    (perpSpace X : Set F) = {y : F | ∀ x ∈ X, ∀ p ∈ X, ⟪y, p - x⟫_ℝ = 0} := by
  rfl

@[simp, grind =]
theorem mem_perpSpace_iff {X : Set F} {y : F} :
    y ∈ perpSpace X ↔ ∀ x ∈ X, ∀ p ∈ X, ⟪y, p - x⟫_ℝ = 0 := by
  rfl

/-- Canonical identification `perpSpace X = (vectorSpan ℝ X)ᗮ`. -/
theorem perpSpace_eq_vectorSpan_orthogonal (X : Set F) :
    perpSpace X = (vectorSpan ℝ X)ᗮ := by
  ext y
  rw [mem_perpSpace_iff, Submodule.mem_orthogonal]
  refine ⟨fun hy ↦ ?_, fun hy x hx p hp ↦ ?_⟩
  · have hle : vectorSpan ℝ X ≤ (Submodule.span ℝ {y})ᗮ := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨p, hp, x, hx, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
      change ⟪p -ᵥ x, y⟫_ℝ = 0
      rw [vsub_eq_sub, real_inner_comm]
      exact hy x hx p hp
    intro v hv
    have hvy := hle hv
    rwa [Submodule.mem_orthogonal_singleton_iff_inner_left] at hvy
  · rw [real_inner_comm]
    exact hy (p - x) (vsub_mem_vectorSpan ℝ hp hx)

/-- At any `x₀ ∈ intrinsicInterior ℝ X`, `polarCone X x₀` consists precisely of vectors orthogonal
to `p - x₀` for all `p ∈ X`. -/
theorem polarCone_eq_setOf_inner_eq_zero_of_mem_intrinsicInterior {X : Set F} {x₀ : F}
    (hx₀ : x₀ ∈ intrinsicInterior ℝ X) :
    polarCone X x₀ = {y : F | ∀ p ∈ X, ⟪y, p - x₀⟫_ℝ = 0} := by
  ext y
  rw [mem_polarCone_iff, Set.mem_ofPred_eq]
  refine ⟨fun hy p hp ↦ ?_, fun hy d hd ↦ ?_⟩
  · have hle : ⟪y, p - x₀⟫_ℝ ≤ 0 := hy (p - x₀) (sub_mem_tangentCone hp)
    have hdir : p - x₀ ∈ (affineSpan ℝ X).direction := by
      rw [direction_affineSpan]
      exact vsub_mem_vectorSpan ℝ hp (intrinsicInterior_subset hx₀)
    obtain ⟨t, ht_mem, ht_neg⟩ :=
      (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx₀ hdir).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio (0 : ℝ)))).exists
    have ht_lt : t < 0 := ht_neg
    have hle' := hy ((x₀ + t • (p - x₀)) - x₀) (sub_mem_tangentCone ht_mem)
    rw [add_sub_cancel_left, inner_smul_right] at hle'
    have hge : 0 ≤ ⟪y, p - x₀⟫_ℝ := nonneg_of_mul_nonpos_right hle' ht_lt
    exact le_antisymm hle hge
  · rw [mem_tangentCone_iff] at hd
    have hsub : {w : F | ∃ t : ℝ, 0 < t ∧ x₀ + t • w ∈ X} ⊆ {w : F | ⟪y, w⟫_ℝ ≤ 0} := by
      rintro w ⟨t, ht, hw⟩
      have hzero := hy (x₀ + t • w) hw
      rw [add_sub_cancel_left, inner_smul_right] at hzero
      have hw0 : ⟪y, w⟫_ℝ = 0 := (mul_eq_zero.mp hzero).resolve_left ht.ne'
      exact hw0.le
    exact (closure_minimal hsub
      (isClosed_le (continuous_const.inner continuous_id) continuous_const)) hd

/-- `lem:polar`: at every relative-interior point `x₀ ∈ intrinsicInterior ℝ X`, the perpendicular
subspace `perpSpace X` equals `polarCone X x₀`. -/
theorem perpSpace_coe_eq_polarCone_of_mem_intrinsicInterior {X : Set F} {x₀ : F}
    (hx₀ : x₀ ∈ intrinsicInterior ℝ X) :
    (perpSpace X : Set F) = polarCone X x₀ := by
  rw [polarCone_eq_setOf_inner_eq_zero_of_mem_intrinsicInterior hx₀]
  ext y
  rw [SetLike.mem_coe, mem_perpSpace_iff, Set.mem_ofPred_eq]
  refine ⟨fun hy p hp ↦ hy x₀ (intrinsicInterior_subset hx₀) p hp, fun hy x hx p hp ↦ ?_⟩
  have hsplit : p - x = (p - x₀) - (x - x₀) := by abel
  rw [hsplit, inner_sub_right, hy p hp, hy x hx, sub_zero]

/-- At `x₀ ∈ intrinsicInterior ℝ X`, differentiability within `affineSpan ℝ X` coincides with
differentiability within `X`. -/
theorem differentiableWithinAt_affineSpan_iff {X : Set F} {h : F → ℝ} {x₀ : F}
    (hx₀ : x₀ ∈ intrinsicInterior ℝ X) :
    DifferentiableWithinAt ℝ h (affineSpan ℝ X) x₀ ↔ DifferentiableWithinAt ℝ h X x₀ := by
  have hev : (affineSpan ℝ X : Set F) =ᶠ[𝓝 x₀] X := by
    filter_upwards [(TauCeti.mem_intrinsicInterior_iff_eventually.mp hx₀).2] with y hy
    exact ⟨hy, fun hyX ↦ subset_affineSpan ℝ X hyX⟩
  exact differentiableWithinAt_congr_set hev

end InnerProduct

section FiniteDimensionalProjection

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Orthogonal projection `Π : F →L[ℝ] F` onto `(perpSpace X)ᗮ` (`= vectorSpan ℝ X`). -/
noncomputable def parProj (X : Set F) : F →L[ℝ] F :=
  (perpSpace X)ᗮ.starProjection

/-- Definitional unfolding of `parProj`. -/
theorem parProj_def (X : Set F) : parProj X = (perpSpace X)ᗮ.starProjection := by
  rfl

/-- Every projected vector `parProj X y` lies in `(perpSpace X)ᗮ`. -/
theorem parProj_mem_orthogonal (X : Set F) (y : F) : parProj X y ∈ (perpSpace X)ᗮ :=
  Submodule.starProjection_apply_mem _ y

/-- Residual `y - parProj X y` belongs to `perpSpace X`. -/
theorem sub_parProj_mem_perpSpace (X : Set F) (y : F) : y - parProj X y ∈ perpSpace X := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hmem : y - (perpSpace X)ᗮ.starProjection y ∈ (perpSpace X)ᗮᗮ :=
    Submodule.sub_starProjection_mem_orthogonal y
  rw [Submodule.orthogonal_orthogonal] at hmem
  exact hmem

/-- Identification of `parProj X` with `(vectorSpan ℝ X).starProjection`. -/
theorem parProj_eq_starProjection_vectorSpan (X : Set F) :
    parProj X = (vectorSpan ℝ X).starProjection := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  ext y
  symm
  refine (vectorSpan ℝ X).eq_starProjection_of_mem_orthogonal ?_ ?_
  · have hmem : parProj X y ∈ (perpSpace X)ᗮ := parProj_mem_orthogonal X y
    rwa [perpSpace_eq_vectorSpan_orthogonal, Submodule.orthogonal_orthogonal] at hmem
  · rw [← perpSpace_eq_vectorSpan_orthogonal]
    exact sub_parProj_mem_perpSpace X y

/-- Every projected vector `parProj X y` lies in `vectorSpan ℝ X`. -/
theorem parProj_mem_vectorSpan (X : Set F) (y : F) : parProj X y ∈ vectorSpan ℝ X := by
  rw [parProj_eq_starProjection_vectorSpan]
  exact Submodule.starProjection_apply_mem _ y

/-- Along any chord `p - x` of `X`, `parProj X y` has the same inner product as `y`. -/
theorem inner_parProj_sub_eq (X : Set F) (y : F) {x p : F} (hx : x ∈ X) (hp : p ∈ X) :
    ⟪parProj X y, p - x⟫_ℝ = ⟪y, p - x⟫_ℝ := by
  have horth := mem_perpSpace_iff.mp (sub_parProj_mem_perpSpace X y) x hx p hp
  rw [inner_sub_left, sub_eq_zero] at horth
  exact horth.symm

/-- Kernel characterization `parProj X y = 0 ↔ y ∈ perpSpace X`. -/
@[simp]
theorem parProj_eq_zero_iff (X : Set F) (y : F) : parProj X y = 0 ↔ y ∈ perpSpace X := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  rw [parProj_def, Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]

/-- First conclusion of `PIUNIQ`: projecting any constrained subgradient `y ∈ regSubdiff X h x₀`
onto `(perpSpace X)ᗮ` preserves membership in `regSubdiff X h x₀`. -/
theorem parProj_mem_regSubdiff {X : Set F} {h : F → ℝ} {x₀ y : F} (hy : y ∈ regSubdiff X h x₀) :
    parProj X y ∈ regSubdiff X h x₀ := by
  rw [mem_regSubdiff_iff] at hy ⊢
  refine ⟨hy.1, fun p hp ↦ ?_⟩
  rw [inner_parProj_sub_eq X y hy.1 hp]
  exact hy.2 p hp

private lemma parProj_mem_direction (X : Set F) (y : F) :
    parProj X y ∈ (affineSpan ℝ X).direction := by
  rw [direction_affineSpan]
  exact parProj_mem_vectorSpan X y

private lemma mem_subdifferential_shifted_of_mem_regSubdiff {X : Set F} {h : F → ℝ} {x₀ : F}
    {v : (affineSpan ℝ X).direction} {y : F}
    (hy : y ∈ regSubdiff X h (x₀ + (v : F))) :
    (⟨parProj X y, parProj_mem_direction X y⟩ : (affineSpan ℝ X).direction) ∈
      TauCeti.subdifferential (innerₗ (affineSpan ℝ X).direction)
        (fun w : (affineSpan ℝ X).direction ↦
          (h (x₀ + (w : F)) : EReal) +
            Optimization.erealIndicator {u : (affineSpan ℝ X).direction | x₀ + (u : F) ∈ X} w)
        v := by
  rw [mem_regSubdiff_iff] at hy
  rw [← Optimization.erealSubdifferential_def, Optimization.mem_erealSubdifferential_iff]
  have hvX : x₀ + (v : F) ∈ X := hy.1
  have hvS : v ∈ {u : (affineSpan ℝ X).direction | x₀ + (u : F) ∈ X} := hvX
  simp only [hvS, Optimization.erealIndicator_of_mem, add_zero, ne_eq, EReal.coe_ne_bot,
    EReal.coe_ne_top, not_false_eq_true, true_and]
  intro w
  by_cases hwS : w ∈ {u : (affineSpan ℝ X).direction | x₀ + (u : F) ∈ X}
  · rw [Optimization.erealIndicator_of_mem hwS, add_zero, ← EReal.coe_add]
    refine EReal.coe_le_coe_iff.mpr ?_
    have hinner :
        ⟪(⟨parProj X y, parProj_mem_direction X y⟩ : (affineSpan ℝ X).direction), w - v⟫_ℝ =
          ⟪y, (x₀ + (w : F)) - (x₀ + (v : F))⟫_ℝ := by
      rw [Submodule.coe_inner, Submodule.coe_sub]
      have hdiff : (w : F) - (v : F) = (x₀ + (w : F)) - (x₀ + (v : F)) := by abel
      rw [hdiff]
      exact inner_parProj_sub_eq X y hvX hwS
    rw [hinner]
    exact hy.2 (x₀ + (w : F)) hwS
  · rw [Optimization.erealIndicator_of_notMem hwS,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top

omit [FiniteDimensional ℝ F] in
private lemma differentiableAt_shifted_zero {X : Set F} {h : F → ℝ} {x₀ : F}
    (hx₀ : x₀ ∈ intrinsicInterior ℝ X)
    (hd : DifferentiableWithinAt ℝ h (affineSpan ℝ X) x₀) :
    DifferentiableAt ℝ
      (fun w : (affineSpan ℝ X).direction ↦
        ((h (x₀ + (w : F)) : EReal) +
          Optimization.erealIndicator {u : (affineSpan ℝ X).direction | x₀ + (u : F) ∈ X}
            w).toReal)
      0 := by
  let W := (affineSpan ℝ X).direction
  let S : Set W := {u : W | x₀ + (u : F) ∈ X}
  have h0_nhds : S ∈ 𝓝 (0 : W) := TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hx₀
  have hx₀_aff : x₀ ∈ affineSpan ℝ X := subset_affineSpan ℝ X (intrinsicInterior_subset hx₀)
  have haff_map : Set.MapsTo (fun w : W ↦ x₀ + (w : F)) Set.univ (affineSpan ℝ X) := by
    intro w _
    have hvadd := AffineSubspace.vadd_mem_of_mem_direction w.2 hx₀_aff
    rwa [vadd_eq_add, add_comm] at hvadd
  have hd_emb : DifferentiableWithinAt ℝ (fun w : W ↦ x₀ + (w : F)) Set.univ 0 :=
    ((differentiableAt_const x₀).add W.subtypeL.differentiableAt).differentiableWithinAt
  have hd_comp : DifferentiableAt ℝ (fun w : W ↦ h (x₀ + (w : F))) 0 := by
    have hd0 : DifferentiableWithinAt ℝ h (affineSpan ℝ X) (x₀ + ((0 : W) : F)) := by simpa using hd
    exact differentiableWithinAt_univ.mp (hd0.comp (0 : W) hd_emb haff_map)
  refine hd_comp.congr_of_eventuallyEq ?_
  filter_upwards [h0_nhds] with w hw
  have hw' : w ∈ S := hw
  rw [Optimization.erealIndicator_of_mem hw', add_zero, EReal.toReal_coe]

/-- Continuity of parallel-projected subgradients at `x₀ ∈ intrinsicInterior ℝ X`: if `h` is
differentiable within `affineSpan ℝ X` at `x₀`, `x_n → x₀`, `y_n ∈ regSubdiff X h (x_n)`, and
`yStar ∈ regSubdiff X h x₀`, then `parProj X (y_n) → parProj X yStar`. -/
theorem tendsto_parProj_of_mem_regSubdiff {X : Set F} {h : F → ℝ} {x₀ yStar : F}
    (hx₀ : x₀ ∈ intrinsicInterior ℝ X) (hd : DifferentiableWithinAt ℝ h (affineSpan ℝ X) x₀)
    (hyStar : yStar ∈ regSubdiff X h x₀) {x y : ℕ → F} (hx_tend : Tendsto x atTop (𝓝 x₀))
    (hy_mem : ∀ n, y n ∈ regSubdiff X h (x n)) :
    Tendsto (fun n ↦ parProj X (y n)) atTop (𝓝 (parProj X yStar)) := by
  let W := (affineSpan ℝ X).direction
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  let S : Set W := {u : W | x₀ + (u : F) ∈ X}
  let f : W → EReal := fun w ↦ (h (x₀ + (w : F)) : EReal) + Optimization.erealIndicator S w
  have hx₀X : x₀ ∈ X := intrinsicInterior_subset hx₀
  have hdom : ∀ᶠ w in 𝓝 (0 : W), f w ≠ ⊤ := by
    filter_upwards [TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hx₀] with w hw
    have hw' : w ∈ S := hw
    simp [f, Optimization.erealIndicator_of_mem hw']
  have hf_diff : DifferentiableAt ℝ (fun w ↦ (f w).toReal) 0 :=
    differentiableAt_shifted_zero hx₀ hd
  have hyStar0 : yStar ∈ regSubdiff X h (x₀ + ((0 : W) : F)) := by simpa using hyStar
  let wStar : W := ⟨parProj X yStar, parProj_mem_direction X yStar⟩
  have hwStar_sub : wStar ∈ TauCeti.subdifferential (innerₗ W) f 0 :=
    mem_subdifferential_shifted_of_mem_regSubdiff hyStar0
  have hgrad : HasGradientAt (fun w ↦ (f w).toReal) wStar 0 :=
    TauCeti.hasGradientAt_toReal_of_mem_subdifferential hwStar_sub hdom hf_diff
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hevW := TauCeti.eventually_forall_mem_subdifferential_norm_sub_le hdom
    hgrad (half_pos hε)
  obtain ⟨δ, hδ, hballW⟩ := Metric.mem_nhds_iff.mp hevW
  have hevX : ∀ᶠ n in atTop, ‖x n - x₀‖ < δ := by
    filter_upwards [hx_tend (Metric.ball_mem_nhds x₀ hδ)] with n hn
    simpa [Metric.mem_ball, dist_eq_norm] using hn
  filter_upwards [hevX] with n hn
  have hxn_X : x n ∈ X := mem_of_mem_regSubdiff (hy_mem n)
  have hdir : x n - x₀ ∈ (affineSpan ℝ X).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ hxn_X hx₀X
  let vn : W := ⟨x n - x₀, hdir⟩
  have hvn_ball : vn ∈ Metric.ball (0 : W) δ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hn
  have hyn_shift : y n ∈ regSubdiff X h (x₀ + (vn : F)) := by
    have heq : x₀ + (vn : F) = x n := add_sub_cancel x₀ (x n)
    rw [heq]
    exact hy_mem n
  let wn : W := ⟨parProj X (y n), parProj_mem_direction X (y n)⟩
  have hwn_sub : wn ∈ TauCeti.subdifferential (innerₗ W) f vn :=
    mem_subdifferential_shifted_of_mem_regSubdiff hyn_shift
  have hle_half : ‖wn - wStar‖ ≤ ε / 2 := hballW hvn_ball wn hwn_sub
  rw [dist_eq_norm]
  have hnorm_eq : ‖parProj X (y n) - parProj X yStar‖ = ‖wn - wStar‖ := rfl
  rw [hnorm_eq]
  linarith

/-- Second conclusion of `PIUNIQ`: at `x₀ ∈ intrinsicInterior ℝ X` where `h` is differentiable
within `affineSpan ℝ X`, all constrained subgradients `y, y' ∈ regSubdiff X h x₀` have identical
parallel projection `parProj X y = parProj X y'`. -/
theorem parProj_eq_of_mem_regSubdiff {X : Set F} {h : F → ℝ} {x₀ y y' : F}
    (hx₀ : x₀ ∈ intrinsicInterior ℝ X) (hd : DifferentiableWithinAt ℝ h (affineSpan ℝ X) x₀)
    (hy : y ∈ regSubdiff X h x₀) (hy' : y' ∈ regSubdiff X h x₀) :
    parProj X y = parProj X y' := by
  have ht := tendsto_parProj_of_mem_regSubdiff hx₀ hd hy' (x := fun _ ↦ x₀) (y := fun _ ↦ y)
    tendsto_const_nhds (fun _ ↦ hy)
  exact tendsto_nhds_unique tendsto_const_nhds ht

end FiniteDimensionalProjection

/-- Nonsmooth counterexample demonstrating that differentiability along `affineSpan ℝ X` at `x₀`
cannot be omitted from `PIUNIQ`: for the `1`-strongly convex nonsmooth regularizer
`h(x) = |x - 1 / 2| + x ^ 2 / 2` on `X = [0, 1]`, `1 / 2 ∈ intrinsicInterior ℝ X` admits distinct
parallel-projected subgradients `parProj X 0 = 0 ≠ 1 = parProj X 1` (and consequently `h` is not
differentiable within `affineSpan ℝ X` at `1 / 2`). -/
theorem exists_mem_intrinsicInterior_parProj_ne_of_nonsmooth :
    ∃ (X : Set ℝ) (R : Regularizer ℝ X) (x₀ y y' : ℝ),
      x₀ ∈ intrinsicInterior ℝ X ∧
      y ∈ regSubdiff X R x₀ ∧
      y' ∈ regSubdiff X R x₀ ∧
      parProj X y ≠ parProj X y' ∧
      ¬ DifferentiableWithinAt ℝ R (affineSpan ℝ X) x₀ := by
  let X : Set ℝ := Set.Icc (0 : ℝ) 1
  let R : Regularizer ℝ X :=
    { toFun := fun x ↦ |x - 1 / 2| + x ^ 2 / 2
      modulus := 1
      modulus_pos := zero_lt_one
      nonempty := ⟨0, by norm_num [X]⟩
      isCompact := isCompact_Icc
      continuousOn :=
        ((continuous_id.sub continuous_const).abs.add ((continuous_pow 2).div_const 2)).continuousOn
      strongConvexOn := by
        rw [strongConvexOn_iff_convex]
        have heq : (fun x : ℝ ↦ |x - 1 / 2| + x ^ 2 / 2 - 1 / (2 : ℝ) * ‖x‖ ^ 2) =
            fun x : ℝ ↦ |x - 1 / 2| := by
          ext x
          simp [Real.norm_eq_abs, sq_abs]
          ring
        rw [heq]
        refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
        calc |(a • x + b • y) - 1 / 2|
            = |a * (x - 1 / 2) + b * (y - 1 / 2)| := by
                congr 1
                calc (a • x + b • y) - 1 / 2
                    = (a * x + b * y) - (a + b) * (1 / 2) := by
                        rw [hab, one_mul]; simp [smul_eq_mul]
                  _ = a * (x - 1 / 2) + b * (y - 1 / 2) := by ring
          _ ≤ |a * (x - 1 / 2)| + |b * (y - 1 / 2)| := abs_add_le _ _
          _ = a • |x - 1 / 2| + b • |y - 1 / 2| := by
                simp [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul] }
  have hx₀ : (1 / 2 : ℝ) ∈ intrinsicInterior ℝ X :=
    interior_subset_intrinsicInterior (by rw [interior_Icc]; norm_num)
  have h0 : (0 : ℝ) ∈ regSubdiff X R (1 / 2) := by
    rw [mem_regSubdiff_iff]
    refine ⟨by norm_num [X], fun x _ ↦ ?_⟩
    simp only [R, inner_zero_left, add_zero]
    nlinarith [neg_le_abs (x - 1 / 2), abs_nonneg (x - 1 / 2), sq_nonneg (x - 1 / 2)]
  have h1 : (1 : ℝ) ∈ regSubdiff X R (1 / 2) := by
    rw [mem_regSubdiff_iff]
    refine ⟨by norm_num [X], fun x _ ↦ ?_⟩
    simp only [R, RCLike.inner_apply, conj_trivial]
    nlinarith [le_abs_self (x - 1 / 2), abs_nonneg (x - 1 / 2), sq_nonneg (x - 1 / 2)]
  have hproj : ∀ y : ℝ, parProj X y = y := fun y ↦ by
    have hmem := mem_perpSpace_iff.mp (sub_parProj_mem_perpSpace X y) 0 (by norm_num [X]) 1
      (by norm_num [X])
    simp only [sub_zero, RCLike.inner_apply, conj_trivial] at hmem
    linarith
  have hne : parProj X 0 ≠ parProj X 1 := by
    rw [hproj, hproj]
    norm_num
  have hndiff : ¬ DifferentiableWithinAt ℝ R (affineSpan ℝ X) (1 / 2) := fun hd ↦
    hne (parProj_eq_of_mem_regSubdiff hx₀ hd h0 h1)
  exact ⟨X, R, 1 / 2, 0, 1, hx₀, h0, h1, hne, hndiff⟩

end PolarAndParallelSubgradient

/-! ### Section 4: Relative-Interior Stochastic FTRL Impossibility -/

section InteriorImpossibility

private lemma ae_frequently_mem_of_iIndepFun_identDistrib {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → α}
    (h_indep : iIndepFun Z μ) (h_ident : ∀ n, IdentDistrib (Z n) (Z 0) μ μ)
    {B : Set α} (hB : MeasurableSet B) (hpos : 0 < μ (Z 0 ⁻¹' B)) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, Z n ω ∈ B := by
  let Z' : ℕ → Ω → α := fun n ↦ (h_ident n).aemeasurable_fst.mk (Z n)
  have hZ'_meas : ∀ n, Measurable (Z' n) := fun n ↦ (h_ident n).aemeasurable_fst.measurable_mk
  have hZ'_ae : ∀ n, Z n =ᵐ[μ] Z' n := fun n ↦ (h_ident n).aemeasurable_fst.ae_eq_mk
  have h_all_eq : ∀ᵐ ω ∂μ, ∀ n, Z n ω = Z' n ω := ae_all_iff.mpr hZ'_ae
  have h_indep' : iIndepFun Z' μ := (iIndepFun_congr hZ'_ae).mp h_indep
  let E : ℕ → Set Ω := fun n ↦ Z' n ⁻¹' B
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦ hB.preimage (hZ'_meas n)
  have hE_indep : iIndepSet E μ :=
    (iIndepSet_iff_meas_biInter hE_meas).mpr fun s ↦
      h_indep'.measure_inter_preimage_eq_mul s fun _ _ ↦ hB
  have hE_prob : ∀ n, μ (E n) = μ (Z 0 ⁻¹' B) := fun n ↦ by
    have hid' : IdentDistrib (Z' n) (Z 0) μ μ :=
      ((h_ident n).aemeasurable_fst.identDistrib_mk.symm).trans (h_ident n)
    exact hid'.measure_mem_eq hB
  have h_div : (∑' n, μ (E n)) = ∞ := by
    simp_rw [hE_prob]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hpos.ne'
  have h_ls : μ (limsup E atTop) = 1 := measure_limsup_eq_one hE_meas hE_indep h_div
  have h_ae_ls : ∀ᵐ ω ∂μ, ω ∈ limsup E atTop := by
    have hls_eq : limsup E atTop = ⋂ n : ℕ, ⋃ m ≥ n, E m := by
      ext ω
      simp [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
    have hls_m : MeasurableSet (limsup E atTop) := by
      rw [hls_eq]
      exact MeasurableSet.iInter fun n ↦
        MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦ hE_meas m
    rw [ae_iff]
    change μ (limsup E atTop)ᶜ = 0
    rw [measure_compl hls_m (measure_ne_top μ _), measure_univ, h_ls, tsub_self]
  filter_upwards [h_all_eq, h_ae_ls] with ω hω_eq hω_ls
  have hfreq' : ∃ᶠ n in atTop, Z' n ω ∈ B := Filter.mem_limsup_iff_frequently_mem.mp hω_ls
  exact hfreq'.mono fun n hn ↦ by rwa [hω_eq n]

private lemma exists_pos_measure_gt_of_integral_eq_zero_of_sq_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Ω → ℝ} (hint : Integrable ξ μ)
    (hmean : ∫ ω, ξ ω ∂μ = 0) (hsq_pos : 0 < ∫ ω, (ξ ω) ^ 2 ∂μ) :
    ∃ ε > 0, 0 < μ {ω | ε < ξ ω} := by
  have hpos_zero : 0 < μ {ω | 0 < ξ ω} := by
    by_contra hle
    have hnull : μ {ω | 0 < ξ ω} = 0 := le_antisymm (not_lt.mp hle) bot_le
    have hae_nonpos : ∀ᵐ ω ∂μ, 0 ≤ -ξ ω := by
      have hae_le : ∀ᵐ ω ∂μ, ξ ω ≤ 0 := by
        rw [ae_iff]
        simpa [not_le] using hnull
      filter_upwards [hae_le] with ω hω
      linarith
    have hint_neg : ∫ ω, -ξ ω ∂μ = 0 := by rw [integral_neg, hmean, neg_zero]
    have hae_neg_zero : (fun ω ↦ -ξ ω) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hae_nonpos hint.neg).mp hint_neg
    have hae_sq_zero : (fun ω ↦ (ξ ω) ^ 2) =ᵐ[μ] 0 := by
      filter_upwards [hae_neg_zero] with ω hω
      have hξ0 : ξ ω = 0 := neg_eq_zero.mp hω
      simp [hξ0]
    have hsq_zero : ∫ ω, (ξ ω) ^ 2 ∂μ = 0 := by
      rw [integral_congr_ae hae_sq_zero]
      simp
    linarith
  have hiUnion : {ω | 0 < ξ ω} = ⋃ k : ℕ, {ω | (1 : ℝ) / ((k : ℝ) + 1) < ξ ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun hω ↦ ?_, fun ⟨k, hk⟩ ↦ lt_trans (by positivity) hk⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ξ ω)
    refine ⟨k, ?_⟩
    have hk' : 1 / ξ ω < (k : ℝ) + 1 := by linarith
    have hmul : 1 < ξ ω * ((k : ℝ) + 1) := by
      have h1 := (div_lt_iff₀ hω).mp hk'
      linarith
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr hmul
  by_contra hno
  push Not at hno
  have hall0 : ∀ k : ℕ, μ {ω | (1 : ℝ) / ((k : ℝ) + 1) < ξ ω} = 0 := fun k ↦
    le_antisymm (hno ((1 : ℝ) / ((k : ℝ) + 1)) (by positivity)) bot_le
  have hzero_union : μ {ω | 0 < ξ ω} = 0 := by
    rw [hiUnion]
    exact measure_iUnion_null hall0
  exact hpos_zero.ne' hzero_union

variable {N : ℕ} {E : Fin N → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

/-- At any Stampacchia VI point `xStar ∈ intrinsicInterior ℝ G.feasibleSet`, `G.payField xStar` is
orthogonal to all feasible chords `p - xStar` (`p ∈ G.feasibleSet`). -/
theorem ContinuousGame.IsStampacchiaVI.inner_payField_eq_zero_of_mem_intrinsicInterior
    {G : ContinuousGame N E} {xStar : PiLp 2 E} (hvi : G.IsStampacchiaVI xStar)
    (hx_int : xStar ∈ intrinsicInterior ℝ G.feasibleSet) {p : PiLp 2 E} (hp : p ∈ G.feasibleSet) :
    ⟪G.payField xStar, p - xStar⟫_ℝ = 0 := by
  have hmem : G.payField xStar ∈ polarCone G.feasibleSet xStar := by
    rw [polarCone_eq_normalCone hvi.mem_feasibleSet, ← G.isStampacchiaVI_iff_mem_normalCone]
    exact hvi
  rw [polarCone_eq_setOf_inner_eq_zero_of_mem_intrinsicInterior hx_int] at hmem
  exact hmem p hp

/-- Directional relative-interior FTRL impossibility (`prop:lim-interior` and Remark): if
`xStar ∈ intrinsicInterior ℝ G.feasibleSet` satisfies `G.IsStampacchiaVI xStar`, `R` is
differentiable within `affineSpan ℝ G.feasibleSet` at `xStar`, `γ > 0`, and the i.i.d. zero-mean
noise `U` has strictly positive second moment along some feasible chord `p - xStar`, then SFO FTRL
converges to `xStar` with probability `0` from every dual initialization `y₀`. -/
theorem ContinuousGame.measure_tendsto_ftrlPrimalSFO_eq_zero_of_dir_var_pos
    [MeasurableSpace (PiLp 2 E)] [OpensMeasurableSpace (PiLp 2 E)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet) {xStar : PiLp 2 E}
    (hvi : G.IsStampacchiaVI xStar) (hx_int : xStar ∈ intrinsicInterior ℝ G.feasibleSet)
    (hd : DifferentiableWithinAt ℝ R (affineSpan ℝ G.feasibleSet) xStar)
    {γ : ℝ} (hγ : 0 < γ) (y₀ : PiLp 2 E) {U : ℕ → Ω → PiLp 2 E}
    (h_indep : iIndepFun U μ) (h_ident : ∀ n, IdentDistrib (U n) (U 0) μ μ)
    (h_int : Integrable (U 0) μ) (h_mean : ∫ ω, U 0 ω ∂μ = 0)
    (h_var : ∃ p ∈ G.feasibleSet, 0 < ∫ ω, ⟪U 0 ω, p - xStar⟫_ℝ ^ 2 ∂μ) :
    μ {ω | Tendsto (fun n ↦ G.ftrlPrimalSFO R γ y₀ (fun k ↦ U k ω) n) atTop (𝓝 xStar)} = 0 := by
  obtain ⟨p, hp, hvar_pos⟩ := h_var
  obtain ⟨_, yStar, hyStar⟩ := mem_proxDom_iff.mp (R.intrinsicInterior_subset_proxDom hx_int)
  let L : PiLp 2 E →L[ℝ] ℝ := innerSL ℝ (p - xStar)
  have hL_apply : ∀ z : PiLp 2 E, L z = ⟪z, p - xStar⟫_ℝ := fun z ↦ by
    dsimp only [L]
    rw [innerSL_apply_apply, real_inner_comm]
  have hint_ξ : Integrable (fun ω ↦ ⟪U 0 ω, p - xStar⟫_ℝ) μ := by
    simpa [hL_apply] using L.integrable_comp h_int
  have hmean_ξ : ∫ ω, ⟪U 0 ω, p - xStar⟫_ℝ ∂μ = 0 := by
    have hcomp := L.integral_comp_comm h_int
    simpa [hL_apply, h_mean] using hcomp
  obtain ⟨ε, hε, hpos_ε⟩ :=
    exists_pos_measure_gt_of_integral_eq_zero_of_sq_pos hint_ξ hmean_ξ hvar_pos
  have hB_meas : MeasurableSet {u : PiLp 2 E | ε < ⟪u, p - xStar⟫_ℝ} :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const) |>.measurableSet
  have hae_freq : ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, ε < ⟪U n ω, p - xStar⟫_ℝ :=
    ae_frequently_mem_of_iIndepFun_identDistrib h_indep h_ident hB_meas hpos_ε
  rw [← nonpos_iff_eq_zero]
  have hnull : μ {ω | ¬ ∃ᶠ n in atTop, ε < ⟪U n ω, p - xStar⟫_ℝ} = 0 := ae_iff.mp hae_freq
  rw [← hnull]
  refine measure_mono fun ω hω hfreq ↦ ?_
  set x := G.ftrlPrimalSFO R γ y₀ (fun k ↦ U k ω)
  set y := G.ftrlDualSFO R γ y₀ (fun k ↦ U k ω)
  have hy_sub : ∀ n, y n ∈ regSubdiff G.feasibleSet R (x n) := fun n ↦
    R.mirrorMap_mem_regSubdiff (y n)
  have ht_proj : Tendsto (fun n ↦ parProj G.feasibleSet (y n)) atTop
      (𝓝 (parProj G.feasibleSet yStar)) :=
    tendsto_parProj_of_mem_regSubdiff hx_int hd hyStar hω hy_sub
  let α : ℕ → ℝ := fun n ↦ ⟪parProj G.feasibleSet (y n) - parProj G.feasibleSet yStar, p - xStar⟫_ℝ
  have ht_α : Tendsto α atTop (𝓝 0) := by
    have hcont : Continuous (fun z : PiLp 2 E ↦ ⟪z - parProj G.feasibleSet yStar, p - xStar⟫_ℝ) :=
      (continuous_id.sub continuous_const).inner continuous_const
    simpa [α, Function.comp_def] using (hcont.tendsto (parProj G.feasibleSet yStar)).comp ht_proj
  have ht_diff : Tendsto (fun n ↦ α (n + 1) - α n) atTop (𝓝 0) := by
    simpa using (ht_α.comp (tendsto_add_atTop_nat 1)).sub ht_α
  have hdiff_eq : ∀ n, α (n + 1) - α n =
      γ * (⟪G.payField (x n), p - xStar⟫_ℝ + ⟪U n ω, p - xStar⟫_ℝ) := fun n ↦ by
    have hstep : y (n + 1) - y n = γ • (G.payField (x n) + U n ω) := by
      simp [y, x]
    calc α (n + 1) - α n
        = ⟪parProj G.feasibleSet (y (n + 1) - y n), p - xStar⟫_ℝ := by
            simp only [α]
            rw [← inner_sub_left]
            congr 1
            rw [map_sub]
            abel
      _ = ⟪y (n + 1) - y n, p - xStar⟫_ℝ :=
            inner_parProj_sub_eq G.feasibleSet _ (intrinsicInterior_subset hx_int) hp
      _ = γ * (⟪G.payField (x n), p - xStar⟫_ℝ + ⟪U n ω, p - xStar⟫_ℝ) := by
            rw [hstep, real_inner_smul_left, inner_add_left]
  have ht_sum : Tendsto (fun n ↦ ⟪G.payField (x n), p - xStar⟫_ℝ + ⟪U n ω, p - xStar⟫_ℝ)
      atTop (𝓝 0) := by
    have ht_div : Tendsto (fun n ↦ (α (n + 1) - α n) / γ) atTop (𝓝 (0 / γ)) :=
      ht_diff.div_const γ
    simpa [hdiff_eq, hγ.ne'] using ht_div
  have ht_pf : Tendsto (fun n ↦ ⟪G.payField (x n), p - xStar⟫_ℝ) atTop (𝓝 0) := by
    have h0 : ⟪G.payField xStar, p - xStar⟫_ℝ = 0 :=
      hvi.inner_payField_eq_zero_of_mem_intrinsicInterior hx_int hp
    rw [← h0]
    exact ((G.continuous_payField.inner continuous_const).tendsto xStar).comp hω
  have ht_noise : Tendsto (fun n ↦ ⟪U n ω, p - xStar⟫_ℝ) atTop (𝓝 0) := by
    simpa using ht_sum.sub ht_pf
  have hev_le : ∀ᶠ n in atTop, ⟪U n ω, p - xStar⟫_ℝ < ε := (tendsto_order.mp ht_noise).2 ε hε
  exact (hfreq.and_eventually hev_le).exists.elim fun _ ⟨hgt, hlt'⟩ ↦ lt_irrefl _ (hgt.trans hlt')

/-- Real-valued probability version of `measure_tendsto_ftrlPrimalSFO_eq_zero_of_dir_var_pos`. -/
theorem ContinuousGame.measureReal_tendsto_ftrlPrimalSFO_eq_zero_of_dir_var_pos
    [MeasurableSpace (PiLp 2 E)] [OpensMeasurableSpace (PiLp 2 E)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet) {xStar : PiLp 2 E}
    (hvi : G.IsStampacchiaVI xStar) (hx_int : xStar ∈ intrinsicInterior ℝ G.feasibleSet)
    (hd : DifferentiableWithinAt ℝ R (affineSpan ℝ G.feasibleSet) xStar)
    {γ : ℝ} (hγ : 0 < γ) (y₀ : PiLp 2 E) {U : ℕ → Ω → PiLp 2 E}
    (h_indep : iIndepFun U μ) (h_ident : ∀ n, IdentDistrib (U n) (U 0) μ μ)
    (h_int : Integrable (U 0) μ) (h_mean : ∫ ω, U 0 ω ∂μ = 0)
    (h_var : ∃ p ∈ G.feasibleSet, 0 < ∫ ω, ⟪U 0 ω, p - xStar⟫_ℝ ^ 2 ∂μ) :
    μ.real {ω | Tendsto (fun n ↦ G.ftrlPrimalSFO R γ y₀ (fun k ↦ U k ω) n) atTop (𝓝 xStar)} = 0 :=
  (measureReal_eq_zero_iff (measure_ne_top μ _)).mpr
    (G.measure_tendsto_ftrlPrimalSFO_eq_zero_of_dir_var_pos R hvi hx_int hd hγ y₀
      h_indep h_ident h_int h_mean h_var)

/-- `prop:lim-interior`: if `xStar ∈ intrinsicInterior ℝ G.feasibleSet` is a Nash equilibrium of a
nontrivial strategy space (`∃ p ∈ G.feasibleSet, p ≠ xStar`), `R` is differentiable within
`affineSpan ℝ G.feasibleSet` at `xStar`, `γ > 0`, and `U` is i.i.d. zero-mean noise with
positive-definite covariance, then `μ {ω | lim_{n→∞} x_n(ω) = xStar} = 0` for every initialization
`y₀`. -/
theorem ContinuousGame.measure_tendsto_ftrlPrimalSFO_eq_zero
    [MeasurableSpace (PiLp 2 E)] [OpensMeasurableSpace (PiLp 2 E)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet) {xStar : PiLp 2 E}
    (hne : G.IsNashEquilibrium xStar) (hx_int : xStar ∈ intrinsicInterior ℝ G.feasibleSet)
    (h_nontriv : ∃ p ∈ G.feasibleSet, p ≠ xStar)
    (hd : DifferentiableWithinAt ℝ R (affineSpan ℝ G.feasibleSet) xStar)
    {γ : ℝ} (hγ : 0 < γ) (y₀ : PiLp 2 E) {U : ℕ → Ω → PiLp 2 E}
    (h_indep : iIndepFun U μ) (h_ident : ∀ n, IdentDistrib (U n) (U 0) μ μ)
    (h_int : Integrable (U 0) μ) (h_mean : ∫ ω, U 0 ω ∂μ = 0)
    (h_cov : ∀ v : PiLp 2 E, v ≠ 0 → 0 < ∫ ω, ⟪U 0 ω, v⟫_ℝ ^ 2 ∂μ) :
    μ {ω | Tendsto (fun n ↦ G.ftrlPrimalSFO R γ y₀ (fun k ↦ U k ω) n) atTop (𝓝 xStar)} = 0 := by
  obtain ⟨p, hp, hp_ne⟩ := h_nontriv
  exact G.measure_tendsto_ftrlPrimalSFO_eq_zero_of_dir_var_pos R
    hne.isLocalNashEquilibrium.isStampacchiaVI hx_int hd hγ y₀ h_indep h_ident h_int h_mean
    ⟨p, hp, h_cov (p - xStar) (sub_ne_zero.mpr hp_ne)⟩

/-- Real-valued probability version of `ContinuousGame.measure_tendsto_ftrlPrimalSFO_eq_zero`. -/
theorem ContinuousGame.measureReal_tendsto_ftrlPrimalSFO_eq_zero
    [MeasurableSpace (PiLp 2 E)] [OpensMeasurableSpace (PiLp 2 E)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (G : ContinuousGame N E) (R : Regularizer (PiLp 2 E) G.feasibleSet) {xStar : PiLp 2 E}
    (hne : G.IsNashEquilibrium xStar) (hx_int : xStar ∈ intrinsicInterior ℝ G.feasibleSet)
    (h_nontriv : ∃ p ∈ G.feasibleSet, p ≠ xStar)
    (hd : DifferentiableWithinAt ℝ R (affineSpan ℝ G.feasibleSet) xStar)
    {γ : ℝ} (hγ : 0 < γ) (y₀ : PiLp 2 E) {U : ℕ → Ω → PiLp 2 E}
    (h_indep : iIndepFun U μ) (h_ident : ∀ n, IdentDistrib (U n) (U 0) μ μ)
    (h_int : Integrable (U 0) μ) (h_mean : ∫ ω, U 0 ω ∂μ = 0)
    (h_cov : ∀ v : PiLp 2 E, v ≠ 0 → 0 < ∫ ω, ⟪U 0 ω, v⟫_ℝ ^ 2 ∂μ) :
    μ.real {ω | Tendsto (fun n ↦ G.ftrlPrimalSFO R γ y₀ (fun k ↦ U k ω) n) atTop (𝓝 xStar)} = 0 :=
  (measureReal_eq_zero_iff (measure_ne_top μ _)).mpr
    (G.measure_tendsto_ftrlPrimalSFO_eq_zero R hne hx_int h_nontriv hd hγ y₀
      h_indep h_ident h_int h_mean h_cov)

/-- Singleton-action-set counterexample justifying the non-degeneracy hypothesis
`∃ p ∈ G.feasibleSet, p ≠ xStar` in `prop:lim-interior`: on `G.X _ = {0}`, `0` lies in
`intrinsicInterior ℝ G.feasibleSet`, `R` is smooth, and the noise is i.i.d. zero-mean with
positive-definite covariance, yet `ftrlPrimalSFO` converges to `0` with probability `1`. -/
theorem exists_singleton_tendsto_ftrlPrimalSFO_eq_one :
    ∃ (G : ContinuousGame 1 (fun _ ↦ ℝ))
      (R : Regularizer (PiLp 2 (fun _ : Fin 1 ↦ ℝ)) G.feasibleSet)
      (xStar : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (U : ℕ → Ω → PiLp 2 (fun _ : Fin 1 ↦ ℝ)),
      G.IsNashEquilibrium xStar ∧
      xStar ∈ intrinsicInterior ℝ G.feasibleSet ∧
      G.feasibleSet = {xStar} ∧
      DifferentiableWithinAt ℝ R (affineSpan ℝ G.feasibleSet) xStar ∧
      iIndepFun U μ ∧
      (∀ n, IdentDistrib (U n) (U 0) μ μ) ∧
      Integrable (U 0) μ ∧
      ∫ ω, U 0 ω ∂μ = 0 ∧
      (∀ v : PiLp 2 (fun _ : Fin 1 ↦ ℝ), v ≠ 0 → 0 < ∫ ω, ⟪U 0 ω, v⟫_ℝ ^ 2 ∂μ) ∧
      ∀ {γ : ℝ}, 0 < γ → ∀ y₀ : PiLp 2 (fun _ : Fin 1 ↦ ℝ),
        μ {ω | Tendsto (fun n ↦ G.ftrlPrimalSFO R γ y₀ (fun k ↦ U k ω) n)
          atTop (𝓝 xStar)} = 1 := by
  let G : ContinuousGame 1 (fun _ ↦ ℝ) :=
    { X := fun _ ↦ {(0 : ℝ)}
      nonempty_X := fun _ ↦ ⟨0, rfl⟩
      isCompact_X := fun _ ↦ isCompact_singleton
      convex_X := fun _ ↦ convex_singleton 0
      u := fun _ _ ↦ 0
      contDiff_u := fun _ ↦ contDiff_const }
  let R := euclideanRegularizer G.nonempty_feasibleSet G.isCompact_feasibleSet G.convex_feasibleSet
  let xStar : PiLp 2 (fun _ : Fin 1 ↦ ℝ) := 0
  have hfeas : G.feasibleSet = {xStar} := by
    ext x
    simp [ContinuousGame.mem_feasibleSet_iff, G, xStar, PiLp.ext_iff, Fin.forall_fin_one]
  have hxStar : xStar ∈ G.feasibleSet := by rw [hfeas]; rfl
  have hne : G.IsNashEquilibrium xStar := by
    rw [G.isNashEquilibrium_iff]
    exact ⟨hxStar, fun _ _ _ ↦ le_rfl⟩
  have hx_int : xStar ∈ intrinsicInterior ℝ G.feasibleSet := by
    rw [hfeas, intrinsicInterior_singleton]
    rfl
  have hd : DifferentiableWithinAt ℝ R (affineSpan ℝ G.feasibleSet) xStar := by
    have hR_eq : (R : PiLp 2 (fun _ : Fin 1 ↦ ℝ) → ℝ) = fun x ↦ ⟪x, x⟫_ℝ * (2 : ℝ)⁻¹ := by
      ext x
      rw [euclideanRegularizer_apply, real_inner_self_eq_norm_sq, div_eq_mul_inv]
    rw [hR_eq]
    exact ((DifferentiableAt.inner ℝ (differentiableAt_id : DifferentiableAt ℝ id xStar)
      differentiableAt_id).mul_const (2 : ℝ)⁻¹).differentiableWithinAt
  let ν : Measure ℝ := bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let e : ℝ →L[ℝ] PiLp 2 (fun _ : Fin 1 ↦ ℝ) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)))
  let U : ℕ → (ℕ → ℝ) → PiLp 2 (fun _ : Fin 1 ↦ ℝ) := fun n ω ↦ e (ω n)
  have he_apply : ∀ r : ℝ, e r 0 = r := fun r ↦ by simp [e]
  have h_indep : iIndepFun U μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ ↦ ⇑e) fun _ ↦ e.continuous.measurable
  have h_law : ∀ n : ℕ, HasLaw (U n) (ν.map e) μ := fun n ↦
    ⟨(e.continuous.measurable.comp (measurable_pi_apply n)).aemeasurable, by
      rw [show U n = ⇑e ∘ (fun ω : ℕ → ℝ ↦ ω n) from rfl,
        ← Measure.map_map e.continuous.measurable (measurable_pi_apply n),
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) n]⟩
  have h_ident : ∀ n, IdentDistrib (U n) (U 0) μ μ := fun n ↦ (h_law n).identDistrib (h_law 0)
  have hmp0 : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω 0) μ ν :=
    ⟨measurable_pi_apply 0, Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) 0⟩
  have h_int : Integrable (U 0) μ :=
    hmp0.integrable_comp_of_integrable
      (integrable_bernoulliMeasure 1 (-1) ⟨1 / 2, by norm_num⟩ ⇑e)
  have h_mean : ∫ ω, U 0 ω ∂μ = 0 := by
    change ∫ ω, e (ω 0) ∂μ = 0
    rw [← integral_map_of_stronglyMeasurable (measurable_pi_apply 0)
        e.continuous.stronglyMeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) 0,
      integral_bernoulliMeasure 1 (-1) ⟨1 / 2, by norm_num⟩ ⇑e]
    simp only [one_div, map_neg, smul_neg]
    norm_num
  have h_cov : ∀ v : PiLp 2 (fun _ : Fin 1 ↦ ℝ), v ≠ 0 → 0 < ∫ ω, ⟪U 0 ω, v⟫_ℝ ^ 2 ∂μ := by
    intro v hv
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (PiLp.ext fun i ↦ by fin_cases i; exact h0)
    change 0 < ∫ ω, ⟪e (ω 0), v⟫_ℝ ^ 2 ∂μ
    have hsm2 : StronglyMeasurable (fun r : ℝ ↦ ⟪e r, v⟫_ℝ ^ 2) :=
      ((e.continuous.inner continuous_const).pow 2).stronglyMeasurable
    have h_int_eq : ∫ ω : ℕ → ℝ, ⟪e (ω 0), v⟫_ℝ ^ 2 ∂μ = ∫ r : ℝ, ⟪e r, v⟫_ℝ ^ 2 ∂ν := by
      rw [← Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) 0,
        integral_map_of_stronglyMeasurable (measurable_pi_apply 0) hsm2]
    rw [h_int_eq,
      integral_bernoulliMeasure 1 (-1) ⟨1 / 2, by norm_num⟩ (fun r ↦ ⟪e r, v⟫_ℝ ^ 2)]
    have he1 : ⟪e 1, v⟫_ℝ = v 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]
      simp [he_apply]
    have heneg : ⟪e (-1), v⟫_ℝ = -v 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]
      simp [he_apply]
    rw [he1, heneg]
    refine lt_of_lt_of_eq (sq_pos_of_ne_zero hv0) ?_
    simp only [smul_eq_mul]
    norm_num
    ring
  refine ⟨G, R, xStar, ℕ → ℝ, inferInstance, μ, inferInstance, U, hne, hx_int, hfeas, hd,
    h_indep, h_ident, h_int, h_mean, h_cov, fun {γ} _ y₀ ↦ ?_⟩
  have heq_univ :
      {ω : ℕ → ℝ | Tendsto (fun n ↦ G.ftrlPrimalSFO R γ y₀ (fun k ↦ U k ω) n) atTop (𝓝 xStar)} =
        Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hconst : (fun n ↦ G.ftrlPrimalSFO R γ y₀ (fun k ↦ U k ω) n) = fun _ ↦ xStar := by
      ext n : 1
      have hmem : G.ftrlPrimalSFO R γ y₀ (fun k ↦ U k ω) n ∈ G.feasibleSet :=
        R.mirrorMap_mem _
      rwa [hfeas, Set.mem_singleton_iff] at hmem
    rw [hconst]
    exact tendsto_const_nhds
  rw [heq_univ, measure_univ]

end InteriorImpossibility

end Papers.arxiv_2512_08138
