module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nolbert Morales and Edward A. Turner, "Generalized Quasispecies Model with Time Delays and Periodic
Fluctuations in Replication", arXiv:2508.12424 (arXiv:2508.12424v1),
https://arxiv.org/abs/2508.12424. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2508_12424/README.md. -/

public import Papers.arxiv_2508_12424.ExponentialApplication

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Split-Delay Logistic Quasispecies Growth and Non-Autonomous Witnesses

Formalization of the split-delay logistic application (`\eqref{App2}` and Corollary
`\label{Teoapp2}`) in Section 4 (`\label{sec:applications}`) of Nolbert Morales and Edward A.
Turner, *Generalized Quasispecies Model with Time Delays and Periodic Fluctuations in Replication*
(`arXiv:2508.12424v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- `Papers.arxiv_2508_12424.IsSplitDelayLogisticSol`,
  `Papers.arxiv_2508_12424.fixedPt_splitDelayLogisticNemytskii_iff`,
  `Papers.arxiv_2508_12424.algRootSet_logistic_eq_singleton`,
  `Papers.arxiv_2508_12424.conditionS_logistic`, `Papers.arxiv_2508_12424.conditionC_logistic`,
  `Papers.arxiv_2508_12424.exists_periodic_splitDelayLogisticSol`,
  `Papers.arxiv_2508_12424.exists_periodic_quasispeciesSol_logistic`,
  `Papers.arxiv_2508_12424.existsUnique_periodic_splitDelayLogisticSol_of_eta_eq_nu`.
- Non-autonomous witnesses: `Papers.arxiv_2508_12424.exists_nonautonomous_quasispecies_witness`
  and `Papers.arxiv_2508_12424.exists_nonautonomous_splitDelay_witness` (with
  $\tau_{1j} \neq \tau_{2j}$).
- Equal-mutation witness and counterexample:
  `Papers.arxiv_2508_12424.exists_eta_eq_nu_splitDelay_witness` (with $\tau_{1j} \neq \tau_{2j}$)
  and `Papers.arxiv_2508_12424.exists_not_splitDelayLogisticSol_const_eta`.

## Formalization notes

- As in Theorem `\label{TeoS}`, the equal-mutation clause (`0 < \eta = \nu < 1`) of Corollary
  `\label{Teoapp2}` (`arXiv:2508.12424v1`, line 493) writes $x_0 = x_1 = \eta$ instead of
  $(x_0, x_1) = (\eta, 1 - \eta)$; the repaired uniqueness statement is proved in
  `Papers.arxiv_2508_12424.existsUnique_periodic_splitDelayLogisticSol_of_eta_eq_nu`, and the
  literal formula $x_0 = x_1 = \eta$ is refuted at $\eta = 1/3$ by
  `Papers.arxiv_2508_12424.exists_not_splitDelayLogisticSol_const_eta`.
-/

public section

namespace Papers.arxiv_2508_12424

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Split-delay logistic growth (`\eqref{App2}` and Corollary `\label{Teoapp2}`) -/

/-- Global solution predicate for the split-delay logistic two-species system `\eqref{App2}`:
`x_i'(t) = ∑_j f_j(t) Q_{ji}(t) x_j(t - τ_{1j}(t))(1 - x_j(t - τ_{2j}(t))) - x_i(t) Φ_2(x)`. -/
@[expose] def IsSplitDelayLogisticSol (f₀ f₁ q p τ₁₀ τ₂₀ τ₁₁ τ₂₁ x₀ x₁ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt x₀ ((twoSpeciesRhsPair f₀ f₁ q p
      (fun s ↦ x₀ (s - τ₁₀ s) * (1 - x₀ (s - τ₂₀ s)))
      (fun s ↦ x₁ (s - τ₁₁ s) * (1 - x₁ (s - τ₂₁ s))) x₀ x₁).1 t) t ∧
    HasDerivAt x₁ ((twoSpeciesRhsPair f₀ f₁ q p
      (fun s ↦ x₀ (s - τ₁₀ s) * (1 - x₀ (s - τ₂₀ s)))
      (fun s ↦ x₁ (s - τ₁₁ s) * (1 - x₁ (s - τ₂₁ s))) x₀ x₁).2 t) t

theorem isSplitDelayLogisticSol_def (f₀ f₁ q p τ₁₀ τ₂₀ τ₁₁ τ₂₁ x₀ x₁ : ℝ → ℝ) :
    IsSplitDelayLogisticSol f₀ f₁ q p τ₁₀ τ₂₀ τ₁₁ τ₂₁ x₀ x₁ =
      ∀ t : ℝ,
        HasDerivAt x₀ ((twoSpeciesRhsPair f₀ f₁ q p
          (fun s ↦ x₀ (s - τ₁₀ s) * (1 - x₀ (s - τ₂₀ s)))
          (fun s ↦ x₁ (s - τ₁₁ s) * (1 - x₁ (s - τ₂₁ s))) x₀ x₁).1 t) t ∧
        HasDerivAt x₁ ((twoSpeciesRhsPair f₀ f₁ q p
          (fun s ↦ x₀ (s - τ₁₀ s) * (1 - x₀ (s - τ₂₀ s)))
          (fun s ↦ x₁ (s - τ₁₁ s) * (1 - x₁ (s - τ₂₁ s))) x₀ x₁).2 t) t := by rfl

theorem isSplitDelayLogisticSol_iff (f₀ f₁ q p τ₁₀ τ₂₀ τ₁₁ τ₂₁ x₀ x₁ : ℝ → ℝ) :
    IsSplitDelayLogisticSol f₀ f₁ q p τ₁₀ τ₂₀ τ₁₁ τ₂₁ x₀ x₁ ↔
      ∀ t : ℝ,
        HasDerivAt x₀ ((twoSpeciesRhsPair f₀ f₁ q p
          (fun s ↦ x₀ (s - τ₁₀ s) * (1 - x₀ (s - τ₂₀ s)))
          (fun s ↦ x₁ (s - τ₁₁ s) * (1 - x₁ (s - τ₂₁ s))) x₀ x₁).1 t) t ∧
        HasDerivAt x₁ ((twoSpeciesRhsPair f₀ f₁ q p
          (fun s ↦ x₀ (s - τ₁₀ s) * (1 - x₀ (s - τ₂₀ s)))
          (fun s ↦ x₁ (s - τ₁₁ s) * (1 - x₁ (s - τ₂₁ s))) x₀ x₁).2 t) t := by rfl

/-- Fixed points of `mawhinOp (splitDelayLogisticNemytskii ...)` coincide with global `T`-periodic
solutions of `IsSplitDelayLogisticSol`. -/
theorem fixedPt_splitDelayLogisticNemytskii_iff {T : ℝ} [Fact (0 < T)]
    {f₀ f₁ q p : ℝ → ℝ} (hf₀c : Continuous f₀) (hf₀p : Function.Periodic f₀ T)
    (hf₁c : Continuous f₁) (hf₁p : Function.Periodic f₁ T)
    (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    {τ₁₀ τ₂₀ τ₁₁ τ₂₁ : ℝ → ℝ} (hτ₁₀c : Continuous τ₁₀) (hτ₁₀p : Function.Periodic τ₁₀ T)
    (hτ₂₀c : Continuous τ₂₀) (hτ₂₀p : Function.Periodic τ₂₀ T)
    (hτ₁₁c : Continuous τ₁₁) (hτ₁₁p : Function.Periodic τ₁₁ T)
    (hτ₂₁c : Continuous τ₂₁) (hτ₂₁p : Function.Periodic τ₂₁ T)
    (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :
    x = mawhinOp (splitDelayLogisticNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
        τ₁₀ τ₂₀ τ₁₁ τ₂₁ hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p) x ↔
      IsSplitDelayLogisticSol f₀ f₁ q p τ₁₀ τ₂₀ τ₁₁ τ₂₁
        (periodicEval x.1) (periodicEval x.2) := by
  rw [← mawhinHomotopyMap_one, fixedPt_mawhinHomotopyMap_pos_iff _ zero_lt_one,
    isSplitDelayLogisticSol_iff]
  refine forall_congr' fun t ↦ ?_
  rw [one_mul, one_mul, periodicEval_splitDelayLogisticNemytskii_fst,
    periodicEval_splitDelayLogisticNemytskii_snd]

/-- Exact singleton characterization of `algRootSet` for logistic growth `ψ(u) = u * (1 - u)`
when `0 < η` and `ν < 1`. -/
theorem algRootSet_logistic_eq_singleton {T : ℝ} (hT : 0 < T) {f₀ f₁ q p : ℝ → ℝ}
    (hf₀_pos : ∀ t, 0 < f₀ t) (hf₀c : Continuous f₀)
    (hf₁_pos : ∀ t, 0 < f₁ t) (hf₁c : Continuous f₁)
    (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (hη_pos : 0 < etaBound T q p) (hν_lt_one : nuBound T q p < 1) :
    let a₀ := ODE.periodicAverage T f₀; let a₁ := ODE.periodicAverage T f₁
    let b₀ := ODE.periodicAverage T (fun t ↦ q t * f₀ t)
    let b₁ := ODE.periodicAverage T (fun t ↦ p t * f₁ t)
    algRootSet T f₀ f₁ q p (fun u ↦ u * (1 - u)) =
      {((b₀ + b₁) / (a₀ + a₁), ((a₀ - b₀) + (a₁ - b₁)) / (a₀ + a₁))} := by
  obtain ⟨ha₀, ha₁, hb₀_pos, hb₀_lt, hb₁_pos, hb₁_lt⟩ :=
    twoSpecies_avg_bounds hT hf₀_pos hf₀c hf₁_pos hf₁c hqc hqp hpc hpp hη_pos hν_lt_one
  intro a₀ a₁ b₀ b₁
  let x₀ := (b₀ + b₁) / (a₀ + a₁); let y₀ := ((a₀ - b₀) + (a₁ - b₁)) / (a₀ + a₁)
  have hden_pos : 0 < a₀ + a₁ := add_pos ha₀ ha₁
  have hsum_xy : x₀ + y₀ = 1 := by
    dsimp only [x₀, y₀]; rw [← add_div, sub_add_sub_comm, add_sub_cancel, div_self hden_pos.ne']
  have hx0_Ioo : x₀ ∈ Ioo 0 1 :=
    ⟨div_pos (add_pos hb₀_pos hb₁_pos) hden_pos, (div_lt_one hden_pos).mpr (by linarith)⟩
  have hy0_Ioo : y₀ ∈ Ioo 0 1 :=
    ⟨div_pos (by linarith) hden_pos, (div_lt_one hden_pos).mpr (by linarith)⟩
  ext ⟨x, y⟩; rw [mem_algRootSet_iff, mem_singleton_iff]
  refine ⟨fun ⟨⟨hx, hy⟩, hmap⟩ ↦ ?_, fun hxy ↦ ?_⟩
  · obtain ⟨hsum, _, _⟩ := mem_Icc_of_algMap_eq_zero hT hf₀_pos hf₀c hf₁_pos hf₁c
      hqc hqp hpc hpp (fun _ hu ↦ mul_pos hu.1 (sub_pos.mpr hu.2)) hx hy hmap
    have h0 : algEq0 T f₀ f₁ q p (fun u ↦ u * (1 - u)) x y = 0 := by
      have := congrArg Prod.fst hmap; rwa [algMap_def] at this
    have hpsi : x * (1 - x) = y * (1 - y) := by rw [show y = 1 - x by linarith]; ring
    have hfac : (b₀ + b₁ - x * (a₀ + a₁)) * (x * (1 - x)) = 0 := by
      rw [algEq0_def] at h0; dsimp only [a₀, a₁, b₀, b₁]; rw [← hpsi] at h0; linarith
    have hlin : b₀ + b₁ - x * (a₀ + a₁) = 0 :=
      (mul_eq_zero.mp hfac).resolve_right (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
    have hx_eq : x = x₀ := by dsimp only [x₀]; rw [eq_div_iff hden_pos.ne']; linarith
    exact Prod.ext hx_eq (by linarith)
  · rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
    refine ⟨⟨hx0_Ioo, hy0_Ioo⟩, ?_⟩
    have hpsi : x₀ * (1 - x₀) = y₀ * (1 - y₀) := by rw [show y₀ = 1 - x₀ by linarith]; ring
    rw [algMap_def]; ext
    · change algEq0 T f₀ f₁ q p (fun u ↦ u * (1 - u)) x₀ y₀ = 0
      rw [algEq0_def]
      change b₀ * (x₀ * (1 - x₀)) + b₁ * (y₀ * (1 - y₀)) -
        x₀ * (a₀ * (x₀ * (1 - x₀)) + a₁ * (y₀ * (1 - y₀))) = 0
      rw [← hpsi]; dsimp only [x₀]; field_simp [hden_pos.ne']; ring
    · change algEq1 T f₀ f₁ q p (fun u ↦ u * (1 - u)) x₀ y₀ = 0
      rw [algEq1_def]
      change (a₀ - b₀) * (x₀ * (1 - x₀)) + (a₁ - b₁) * (y₀ * (1 - y₀)) -
        y₀ * (a₀ * (x₀ * (1 - x₀)) + a₁ * (y₀ * (1 - y₀))) = 0
      rw [← hpsi]; dsimp only [y₀]; field_simp [hden_pos.ne']; ring

/-- Condition `[S]` holds for logistic growth `ψ(u) = u * (1 - u)` whenever `0 < η` and `ν < 1`. -/
theorem conditionS_logistic {T : ℝ} (hT : 0 < T) {f₀ f₁ q p : ℝ → ℝ}
    (hf₀_pos : ∀ t, 0 < f₀ t) (hf₀c : Continuous f₀)
    (hf₁_pos : ∀ t, 0 < f₁ t) (hf₁c : Continuous f₁)
    (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (hη_pos : 0 < etaBound T q p) (hν_lt_one : nuBound T q p < 1) :
    ConditionS T f₀ f₁ q p (fun u ↦ u * (1 - u)) := by
  rw [conditionS_iff, algRootSet_logistic_eq_singleton hT hf₀_pos hf₀c hf₁_pos hf₁c
    hqc hqp hpc hpp hη_pos hν_lt_one]
  exact singleton_nonempty _

/-- Condition `[C]` holds for logistic growth `ψ(u) = u * (1 - u)` whenever `0 < η` and `ν < 1`. -/
theorem conditionC_logistic {T : ℝ} (hT : 0 < T) {f₀ f₁ q p : ℝ → ℝ}
    (hf₀_pos : ∀ t, 0 < f₀ t) (hf₀c : Continuous f₀)
    (hf₁_pos : ∀ t, 0 < f₁ t) (hf₁c : Continuous f₁)
    (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (hη_pos : 0 < etaBound T q p) (hν_lt_one : nuBound T q p < 1) :
    ConditionC T f₀ f₁ q p (fun u ↦ u * (1 - u)) (fun u ↦ 1 - 2 * u) := by
  obtain ⟨ha₀, ha₁, hb₀_pos, hb₀_lt, hb₁_pos, hb₁_lt⟩ :=
    twoSpecies_avg_bounds hT hf₀_pos hf₀c hf₁_pos hf₁c hqc hqp hpc hpp hη_pos hν_lt_one
  let a₀ := ODE.periodicAverage T f₀; let a₁ := ODE.periodicAverage T f₁
  let b₀ := ODE.periodicAverage T (fun t ↦ q t * f₀ t)
  let b₁ := ODE.periodicAverage T (fun t ↦ p t * f₁ t)
  let x₀ := (b₀ + b₁) / (a₀ + a₁); let y₀ := ((a₀ - b₀) + (a₁ - b₁)) / (a₀ + a₁)
  have hden_pos : 0 < a₀ + a₁ := add_pos ha₀ ha₁
  have hx₀_pos : 0 < x₀ := div_pos (add_pos hb₀_pos hb₁_pos) hden_pos
  have hx₀_lt : x₀ < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have hdet_id : algDet T f₀ f₁ q p (fun u ↦ u * (1 - u)) (fun u ↦ 1 - 2 * u) x₀ y₀ =
      ((a₀ + a₁) * x₀ * (1 - x₀)) ^ 2 := by
    rw [algDet_def]; dsimp only [x₀, y₀, a₀, a₁, b₀, b₁]; field_simp [hden_pos.ne']; ring
  have hdet_pos : 0 < algDet T f₀ f₁ q p (fun u ↦ u * (1 - u)) (fun u ↦ 1 - 2 * u) x₀ y₀ := by
    rw [hdet_id]; exact sq_pos_of_pos (mul_pos (mul_pos hden_pos hx₀_pos) (sub_pos.mpr hx₀_lt))
  exact conditionC_of_unique_root (algRootSet_logistic_eq_singleton hT hf₀_pos hf₀c hf₁_pos hf₁c
    hqc hqp hpc hpp hη_pos hν_lt_one) hdet_pos.ne'

section SplitDelayHelpers

variable {T : ℝ} [Fact (0 < T)] {f₀ f₁ q p τ₁₀ τ₂₀ τ₁₁ τ₂₁ : ℝ → ℝ}

private lemma no_fixedPt_splitDelayLogistic_mawhinHomotopyMap_frontier
    (hf₀_pos : ∀ t, 0 < f₀ t) (hf₀c : Continuous f₀) (hf₀p : Function.Periodic f₀ T)
    (hf₁_pos : ∀ t, 0 < f₁ t) (hf₁c : Continuous f₁) (hf₁p : Function.Periodic f₁ T)
    (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (hτ₁₀c : Continuous τ₁₀) (hτ₁₀p : Function.Periodic τ₁₀ T)
    (hτ₂₀c : Continuous τ₂₀) (hτ₂₀p : Function.Periodic τ₂₀ T)
    (hτ₁₁c : Continuous τ₁₁) (hτ₁₁p : Function.Periodic τ₁₁ T)
    (hτ₂₁c : Continuous τ₂₁) (hτ₂₁p : Function.Periodic τ₂₁ T)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < min (etaBound T q p) (1 - nuBound T q p))
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    {x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)}
    (hx : x ∈ frontier (omegaBox T (etaBound T q p) (nuBound T q p) ε)) :
    mawhinHomotopyMap (splitDelayLogisticNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p
      hqc hqp hpc hpp τ₁₀ τ₂₀ τ₁₁ τ₂₁ hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p)
      lam x ≠ x := by
  have hε_η : ε < etaBound T q p := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_ν : ε < 1 - nuBound T q p := lt_of_lt_of_le hε_lt (min_le_right _ _)
  rw [splitDelayLogisticNemytskii_def]
  refine no_fixedPt_twoSpecies_mawhinHomotopyMap_frontier (ψ := fun u ↦ u * (1 - u))
    hf₀_pos hf₀c hf₀p hf₁_pos hf₁c hf₁p hqc hqp hpc hpp
    (fun _ hu ↦ mul_pos hu.1 (sub_pos.mpr hu.2))
    (fun y ↦ continuous_splitDelayEval hτ₁₀c hτ₂₀c y.1)
    (fun y ↦ periodic_splitDelayEval hτ₁₀p hτ₂₀p y.1)
    (fun y ↦ continuous_splitDelayEval hτ₁₁c hτ₂₁c y.2)
    (fun y ↦ periodic_splitDelayEval hτ₁₁p hτ₂₁p y.2)
    hε_pos hε_lt (fun y hy t ↦ ?_)
    (fun a b _ _ ↦ by
      rw [← splitDelayLogisticNemytskii_apply]
      exact projQ_splitDelayLogisticNemytskii_constPair T f₀ f₁ q p
        hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp τ₁₀ τ₂₀ τ₁₁ τ₂₁
        hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p a b)
    hlam hx
  obtain ⟨⟨hb1, hb2⟩, _⟩ := mem_frontier_omegaBox_periodicEval_imp hy
  have h0 : ∀ s, periodicEval y.1 s ∈ Ioo 0 1 := fun s ↦
    ⟨by linarith [(hb1 s).1], by linarith [(hb1 s).2]⟩
  have h1 : ∀ s, periodicEval y.2 s ∈ Ioo 0 1 := fun s ↦
    ⟨by linarith [(hb2 s).1], by linarith [(hb2 s).2]⟩
  exact ⟨mul_pos (h0 _).1 (sub_pos.mpr (h0 _).2), mul_pos (h1 _).1 (sub_pos.mpr (h1 _).2)⟩

private lemma reduced_splitDelay_eq_neg_algMap
    (N_op : (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) → (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)))
    (hQ : ∀ x y : ℝ, projQ (N_op (constPair x y)) =
      constPair (algEq0 T f₀ f₁ q p (fun u ↦ u * (1 - u)) x y)
        (algEq1 T f₀ f₁ q p (fun u ↦ u * (1 - u)) x y))
    (xy : ℝ × ℝ) :
    xy - projPRangeEquiv.symm (FixedPoint.MawhinContinuation.rangeProj (projP (T := T)) projP_idem
      (mawhinHomotopyMap N_op 0 (projPRangeEquiv (T := T) xy).1)) =
      -algMap T f₀ f₁ q p (fun u ↦ u * (1 - u)) xy := by
  ext
  · change xy.1 - (mawhinHomotopyMap N_op 0 (constPair xy.1 xy.2)).1 0 =
      -(algMap T f₀ f₁ q p (fun u ↦ u * (1 - u)) xy).1
    rw [mawhinHomotopyMap_zero, projP_apply, hQ xy.1 xy.2, algMap_def]
    simp only [constPair_fst, Prod.fst_add, ContinuousMap.add_apply, ContinuousMap.const_apply]
    ring
  · change xy.2 - (mawhinHomotopyMap N_op 0 (constPair xy.1 xy.2)).2 0 =
      -(algMap T f₀ f₁ q p (fun u ↦ u * (1 - u)) xy).2
    rw [mawhinHomotopyMap_zero, projP_apply, hQ xy.1 xy.2, algMap_def]
    simp only [constPair_snd, Prod.snd_add, ContinuousMap.add_apply, ContinuousMap.const_apply]
    ring

private lemma exists_fixedPt_splitDelayOp_in_omegaBox
    (hf₀_pos : ∀ t, 0 < f₀ t) (hf₀c : Continuous f₀) (hf₀p : Function.Periodic f₀ T)
    (hf₁_pos : ∀ t, 0 < f₁ t) (hf₁c : Continuous f₁) (hf₁p : Function.Periodic f₁ T)
    (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (hτ₁₀c : Continuous τ₁₀) (hτ₁₀p : Function.Periodic τ₁₀ T)
    (hτ₂₀c : Continuous τ₂₀) (hτ₂₀p : Function.Periodic τ₂₀ T)
    (hτ₁₁c : Continuous τ₁₁) (hτ₁₁p : Function.Periodic τ₁₁ T)
    (hτ₂₁c : Continuous τ₂₁) (hτ₂₁p : Function.Periodic τ₂₁ T)
    (hη_pos : 0 < etaBound T q p) (hν_lt_one : nuBound T q p < 1)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < min (etaBound T q p) (1 - nuBound T q p)) :
    ∃ x ∈ omegaBox T (etaBound T q p) (nuBound T q p) ε,
      mawhinOp (splitDelayLogisticNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p
        hqc hqp hpc hpp τ₁₀ τ₂₀ τ₁₁ τ₂₁ hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p) x = x := by
  have hT : 0 < T := Fact.out
  let η : ℝ := etaBound T q p; let ν : ℝ := nuBound T q p
  let ψ : ℝ → ℝ := fun u ↦ u * (1 - u); let ψ' : ℝ → ℝ := fun u ↦ 1 - 2 * u
  let N_op := splitDelayLogisticNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p
    hqc hqp hpc hpp τ₁₀ τ₂₀ τ₁₁ τ₂₁ hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p
  let Ω := omegaBox T η ν ε
  let H : ℝ × (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) →
      (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) := fun tx ↦ mawhinHomotopyMap N_op tx.1 tx.2
  have hC := (conditionC_iff T f₀ f₁ q p ψ ψ').mp
    (conditionC_logistic hT hf₀_pos hf₀c hf₁_pos hf₁c hqc hqp hpc hpp hη_pos hν_lt_one)
  obtain ⟨hfin, hsum⟩ := hC.2
  have hred : ∀ xy : ℝ × ℝ,
      xy - projPRangeEquiv.symm (FixedPoint.MawhinContinuation.rangeProj (projP (T := T)) projP_idem
        (H (0, (projPRangeEquiv (T := T) xy).1))) = -algMap T f₀ f₁ q p ψ xy :=
    reduced_splitDelay_eq_neg_algMap N_op
      (projQ_splitDelayLogisticNemytskii_constPair T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p
        hqc hqp hpc hpp τ₁₀ τ₂₀ τ₁₁ τ₂₁ hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p)
  have hzeros : ∀ xy : ℝ × ℝ, xy ∈ hfin.toFinset ↔
      (projPRangeEquiv (T := T) xy).1 ∈ Ω ∧
        xy - projPRangeEquiv.symm
          (FixedPoint.MawhinContinuation.rangeProj (projP (T := T)) projP_idem
            (H (0, (projPRangeEquiv xy).1))) = 0 := fun xy ↦ by
    have hmem_Ω : (projPRangeEquiv (T := T) xy).1 ∈ Ω ↔
        xy ∈ Ioo (η - ε) (ν + ε) ×ˢ Ioo (1 - ν - ε) (1 - η + ε) := by
      simp only [Ω, projPRangeEquiv_apply_val, mem_omegaBox_iff, constPair_fst, constPair_snd,
        ContinuousMap.const_apply, forall_const, mem_prod]
    have hε_η : ε < η := lt_of_lt_of_le hε_lt (min_le_left _ _)
    have hε_ν : ε < 1 - ν := lt_of_lt_of_le hε_lt (min_le_right _ _)
    rw [Set.Finite.mem_toFinset, mem_algRootSet_iff, hmem_Ω, hred xy, neg_eq_zero]
    refine ⟨fun ⟨hIoo01, hmap⟩ ↦ ⟨?_, hmap⟩, fun ⟨hIooε, hmap⟩ ↦ ⟨?_, hmap⟩⟩
    · obtain ⟨_, hx_Icc, hy_Icc⟩ := mem_Icc_of_algMap_eq_zero hT hf₀_pos hf₀c hf₁_pos hf₁c
        hqc hqp hpc hpp (fun _ hu ↦ mul_pos hu.1 (sub_pos.mpr hu.2)) hIoo01.1 hIoo01.2 hmap
      exact ⟨⟨by linarith [hx_Icc.1], by linarith [hx_Icc.2]⟩,
        ⟨by linarith [hy_Icc.1], by linarith [hy_Icc.2]⟩⟩
    · exact ⟨⟨by linarith [hIooε.1.1], by linarith [hIooε.1.2]⟩,
        ⟨by linarith [hIooε.2.1], by linarith [hIooε.2.2]⟩⟩
  have hN_cont : Continuous N_op := continuous_splitDelayLogisticNemytskii T f₀ f₁ q p
    hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp τ₁₀ τ₂₀ τ₁₁ τ₂₁
    hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p
  have hN_bd := bounded_splitDelayLogisticNemytskii_image_closure T f₀ f₁ q p
    hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp τ₁₀ τ₂₀ τ₁₁ τ₂₁
    hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p (isBounded_omegaBox η ν ε)
  exact FixedPoint.MawhinContinuation.exists_fixedPt_of_mawhinHomotopy_regular
    (projP (T := T)) projP_idem (projPRangeEquiv (T := T))
    (isOpen_omegaBox η ν ε) (isBounded_omegaBox η ν ε)
    (continuousOn_mawhinHomotopyMap hN_cont.continuousOn)
    (isCompact_closure_mawhinHomotopyMap_image (isBounded_omegaBox η ν ε) hN_bd)
    (fun lam hlam y hy ↦ no_fixedPt_splitDelayLogistic_mawhinHomotopyMap_frontier
      hf₀_pos hf₀c hf₀p hf₁_pos hf₁c hf₁p hqc hqp hpc hpp
      hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p hε_pos hε_lt hlam hy)
    (fun y _ ↦ mawhinHomotopyMap_zero_mem_range_projP N_op y) hzeros
    (fun xy _ ↦ by
      rw [funext hred]
      exact hasFDerivAt_neg_algMap T f₀ f₁ q p ψ ψ'
        (((hasDerivAt_id xy.1).fun_mul ((hasDerivAt_const xy.1 1).fun_sub (hasDerivAt_id xy.1)))
          |>.congr_deriv (by dsimp only [ψ', id_eq]; ring))
        (((hasDerivAt_id xy.2).fun_mul ((hasDerivAt_const xy.2 1).fun_sub (hasDerivAt_id xy.2)))
          |>.congr_deriv (by dsimp only [ψ', id_eq]; ring)))
    (fun xy hxy ↦ by
      rw [ContinuousLinearMap.det, det_negAlgMapFDeriv]
      exact hC.1 xy ((Set.Finite.mem_toFinset hfin).mp hxy))
    (by
      have hdet_eq : ∀ xy : ℝ × ℝ,
          (-algMapFDeriv T f₀ f₁ q p ψ ψ' xy.1 xy.2).det = algDet T f₀ f₁ q p ψ ψ' xy.1 xy.2 :=
        fun xy ↦ det_negAlgMapFDeriv T f₀ f₁ q p ψ ψ' xy.1 xy.2
      simpa only [hdet_eq] using hsum)

end SplitDelayHelpers

/-- **Corollary 2 (`\label{Teoapp2}`, split-delay existence)**: For the split-delay logistic
quasispecies system `\eqref{App2}` with arbitrary continuous $T$-periodic delays
`τ₁₀, τ₂₀, τ₁₁, τ₂₁` (whether `τ₁ⱼ = τ₂ⱼ` or `τ₁ⱼ ≠ τ₂ⱼ`) and `0 < η < ν < 1`, there exists at
least one $T$-periodic positive solution $(x_0, x_1)$ satisfying $\eta \le x_0(t) \le \nu$,
$1 - \nu \le x_1(t) \le 1 - \eta$, and $x_0(t) + x_1(t) = 1$ for all $t \in \mathbb{R}$. -/
theorem exists_periodic_splitDelayLogisticSol {T : ℝ} (hT : 0 < T)
    {f₀ f₁ q p τ₁₀ τ₂₀ τ₁₁ τ₂₁ : ℝ → ℝ}
    (hf₀_pos : ∀ t, 0 < f₀ t) (hf₀c : Continuous f₀) (hf₀p : Function.Periodic f₀ T)
    (hf₁_pos : ∀ t, 0 < f₁ t) (hf₁c : Continuous f₁) (hf₁p : Function.Periodic f₁ T)
    (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (hτ₁₀c : Continuous τ₁₀) (hτ₁₀p : Function.Periodic τ₁₀ T)
    (hτ₂₀c : Continuous τ₂₀) (hτ₂₀p : Function.Periodic τ₂₀ T)
    (hτ₁₁c : Continuous τ₁₁) (hτ₁₁p : Function.Periodic τ₁₁ T)
    (hτ₂₁c : Continuous τ₂₁) (hτ₂₁p : Function.Periodic τ₂₁ T)
    (hη_pos : 0 < etaBound T q p) (hν_lt_one : nuBound T q p < 1) :
    ∃ x₀ x₁ : ℝ → ℝ,
      IsSplitDelayLogisticSol f₀ f₁ q p τ₁₀ τ₂₀ τ₁₁ τ₂₁ x₀ x₁ ∧
      Function.Periodic x₀ T ∧ Function.Periodic x₁ T ∧
      ∀ t : ℝ, x₀ t ∈ Icc (etaBound T q p) (nuBound T q p) ∧
        x₁ t ∈ Icc (1 - nuBound T q p) (1 - etaBound T q p) ∧ x₀ t + x₁ t = 1 := by
  have : Fact (0 < T) := ⟨hT⟩
  let η : ℝ := etaBound T q p; let ν : ℝ := nuBound T q p
  let N_op := splitDelayLogisticNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p
    hqc hqp hpc hpp τ₁₀ τ₂₀ τ₁₁ τ₂₁ hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p
  let ε₀ : ℝ := min η (1 - ν) / 2
  have hε₀_pos : 0 < ε₀ := half_pos (lt_min hη_pos (sub_pos.mpr hν_lt_one))
  have hε₀_lt : ε₀ < min η (1 - ν) := half_lt_self (lt_min hη_pos (sub_pos.mpr hν_lt_one))
  let ε : ℕ → ℝ := fun k ↦ ε₀ / ((k : ℝ) + 1)
  have hε_le_ε₀ : ∀ k : ℕ, ε k ≤ ε₀ := fun k ↦
    div_le_self hε₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hex_k : ∀ k : ℕ, ∃ x ∈ omegaBox T η ν (ε k), mawhinOp N_op x = x := fun k ↦
    exists_fixedPt_splitDelayOp_in_omegaBox hf₀_pos hf₀c hf₀p hf₁_pos hf₁c hf₁p
      hqc hqp hpc hpp hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p
      hη_pos hν_lt_one (div_pos hε₀_pos (by positivity)) ((hε_le_ε₀ k).trans_lt hε₀_lt)
  choose xseq hxseq_mem hxseq_fix using hex_k
  let Ω₀ := omegaBox T η ν ε₀
  let K := closure ((fun tx : ℝ × (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) ↦
    mawhinHomotopyMap N_op tx.1 tx.2) '' (Icc 0 1 ×ˢ closure Ω₀))
  have hN_cont : Continuous N_op := continuous_splitDelayLogisticNemytskii T f₀ f₁ q p
    hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp τ₁₀ τ₂₀ τ₁₁ τ₂₁
    hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p
  have hK_comp : IsCompact K := isCompact_closure_mawhinHomotopyMap_image
    (isBounded_omegaBox η ν ε₀)
    (bounded_splitDelayLogisticNemytskii_image_closure T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p
      hqc hqp hpc hpp τ₁₀ τ₂₀ τ₁₁ τ₂₁ hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p
      (isBounded_omegaBox η ν ε₀))
  have hxseq_K : ∀ k : ℕ, xseq k ∈ K := fun k ↦ by
    have hx_Ω₀ : xseq k ∈ Ω₀ := by
      have hk := (mem_omegaBox_iff _).mp (hxseq_mem k); rw [mem_omegaBox_iff]
      exact ⟨fun z ↦ ⟨by linarith [(hk.1 z).1, hε_le_ε₀ k], by linarith [(hk.1 z).2, hε_le_ε₀ k]⟩,
        fun z ↦ ⟨by linarith [(hk.2 z).1, hε_le_ε₀ k], by linarith [(hk.2 z).2, hε_le_ε₀ k]⟩⟩
    rw [← hxseq_fix k, ← mawhinHomotopyMap_one]
    exact subset_closure ⟨(1, xseq k), ⟨⟨zero_le_one, le_rfl⟩, subset_closure hx_Ω₀⟩, rfl⟩
  obtain ⟨xstar, -, φ, hφ_mono, hxstar_lim⟩ := hK_comp.tendsto_subseq hxseq_K
  have hA_cont : Continuous (mawhinOp N_op) := by
    rw [show mawhinOp N_op = fun y ↦ projP y + projQ (N_op y) + compIntZeroMean (N_op y) from
      funext fun y ↦ by rw [← mawhinHomotopyMap_one, mawhinHomotopyMap_eq, one_smul]]
    exact (projP.continuous.add (projQ.continuous.comp hN_cont)).add
      (compIntZeroMean.continuous.comp hN_cont)
  have hxstar_fix : mawhinOp N_op xstar = xstar :=
    tendsto_nhds_unique ((hA_cont.continuousAt.tendsto.comp hxstar_lim).congr fun m ↦
      hxseq_fix (φ m)) hxstar_lim
  have hε_lim : Tendsto (fun m ↦ ε (φ m)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m ↦ ε₀ * (1 / ((φ m : ℝ) + 1))) atTop (𝓝 (ε₀ * 0)) :=
      tendsto_const_nhds.mul
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
    simpa only [ε, mul_one_div, mul_zero] using h1
  have hxstar_box : ∀ t : ℝ,
      periodicEval xstar.1 t ∈ Icc η ν ∧ periodicEval xstar.2 t ∈ Icc (1 - ν) (1 - η) := fun t ↦ by
    have hlim1 := ((continuous_eval_const (t : AddCircle T)).comp
      continuous_fst).continuousAt.tendsto.comp hxstar_lim
    have hlim2 := ((continuous_eval_const (t : AddCircle T)).comp
      continuous_snd).continuousAt.tendsto.comp hxstar_lim
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact le_of_tendsto_of_tendsto' (by simpa only [sub_zero] using tendsto_const_nhds.sub hε_lim)
        hlim1 fun m ↦ (((mem_omegaBox_iff _).mp (hxseq_mem (φ m))).1 _).1.le
    · exact le_of_tendsto_of_tendsto' hlim1
        (by simpa only [add_zero] using tendsto_const_nhds.add hε_lim)
        fun m ↦ (((mem_omegaBox_iff _).mp (hxseq_mem (φ m))).1 _).2.le
    · exact le_of_tendsto_of_tendsto' (by simpa only [sub_zero] using tendsto_const_nhds.sub hε_lim)
        hlim2 fun m ↦ (((mem_omegaBox_iff _).mp (hxseq_mem (φ m))).2 _).1.le
    · exact le_of_tendsto_of_tendsto' hlim2
        (by simpa only [add_zero] using tendsto_const_nhds.add hε_lim)
        fun m ↦ (((mem_omegaBox_iff _).mp (hxseq_mem (φ m))).2 _).2.le
  have hsol : IsSplitDelayLogisticSol f₀ f₁ q p τ₁₀ τ₂₀ τ₁₁ τ₂₁
      (periodicEval xstar.1) (periodicEval xstar.2) :=
    (fixedPt_splitDelayLogisticNemytskii_iff hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
      hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p xstar).mp hxstar_fix.symm
  have hsum_all : ∀ t : ℝ, periodicEval xstar.1 t + periodicEval xstar.2 t = 1 := by
    let x₀ := periodicEval xstar.1; let x₁ := periodicEval xstar.2
    let g₀ : ℝ → ℝ := fun t ↦ x₀ (t - τ₁₀ t) * (1 - x₀ (t - τ₂₀ t))
    let g₁ : ℝ → ℝ := fun t ↦ x₁ (t - τ₁₁ t) * (1 - x₁ (t - τ₂₁ t))
    let Φ : ℝ → ℝ := fun t ↦ f₀ t * g₀ t + f₁ t * g₁ t
    have hΦ_cont : Continuous Φ := (hf₀c.mul (continuous_splitDelayEval hτ₁₀c hτ₂₀c xstar.1)).add
      (hf₁c.mul (continuous_splitDelayEval hτ₁₁c hτ₂₁c xstar.2))
    have hΦ_pos : ∀ t : ℝ, 0 < Φ t := fun t ↦ by
      have h0 : ∀ s, x₀ s ∈ Ioo 0 1 := fun s ↦
        ⟨hη_pos.trans_le (hxstar_box s).1.1, (hxstar_box s).1.2.trans_lt hν_lt_one⟩
      have h1 : ∀ s, x₁ s ∈ Ioo 0 1 := fun s ↦
        ⟨(sub_pos.mpr hν_lt_one).trans_le (hxstar_box s).2.1,
          (hxstar_box s).2.2.trans_lt (by linarith)⟩
      exact add_pos (mul_pos (hf₀_pos t) (mul_pos (h0 _).1 (sub_pos.mpr (h0 _).2)))
        (mul_pos (hf₁_pos t) (mul_pos (h1 _).1 (sub_pos.mpr (h1 _).2)))
    let z : ℝ → ℝ := fun t ↦ x₀ t + x₁ t
    have hz_d : ∀ t : ℝ, HasDerivAt z ((1 - z t) * Φ t) t := fun t ↦ by
      refine (((isSplitDelayLogisticSol_iff ..).mp hsol t).1.fun_add
        ((isSplitDelayLogisticSol_iff ..).mp hsol t).2).congr_deriv ?_
      rw [twoSpeciesRhsPair_def]; dsimp only [z, Φ, g₀, g₁, x₀, x₁]; ring
    have hz_per : z 0 = z T := by
      have h1 := periodic_periodicEval xstar.1 0; have h2 := periodic_periodicEval xstar.2 0
      rw [zero_add] at h1 h2; dsimp only [z, x₀, x₁]; rw [h1, h2]
    obtain ⟨t₀, _, ht₀⟩ := exists_hasDerivAt_eq_zero hT
      ((continuous_periodicEval xstar.1).add (continuous_periodicEval xstar.2)).continuousOn
      hz_per (fun t _ ↦ hz_d t)
    have hz_t₀ : z t₀ = 1 := by
      rcases mul_eq_zero.mp ht₀ with h1 | h2
      · linarith
      · exact ((hΦ_pos t₀).ne' h2).elim
    intro t
    let P : ℝ → ℝ := fun s ↦ 1 - z s
    have hP_d : ∀ u ∈ univ, HasDerivWithinAt P ((-Φ u) • P u) univ u := fun u _ ↦ by
      refine ((hasDerivWithinAt_const u univ (1 : ℝ)).fun_sub (hz_d u).hasDerivWithinAt).congr_deriv
        ?_
      rw [zero_sub, smul_eq_mul]; dsimp only [P]; ring
    have hP_eq := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_univ
      hΦ_cont.neg.continuousOn hP_d (mem_univ t₀) (mem_univ t)
    have hP0 : P t₀ = 0 := by simp [P, hz_t₀]
    rw [hP0, smul_zero] at hP_eq; linarith [show 1 - z t = 0 from hP_eq]
  exact ⟨periodicEval xstar.1, periodicEval xstar.2, hsol,
    periodic_periodicEval xstar.1, periodic_periodicEval xstar.2,
    fun t ↦ ⟨(hxstar_box t).1, (hxstar_box t).2, hsum_all t⟩⟩

/-- **Corollary 2 (`\label{Teoapp2}`, single-delay logistic specialization)**: When
`τ₁ⱼ = τ₂ⱼ = τⱼ` and `0 < η < ν < 1`, Theorem `\label{TeoP}` directly yields a $T$-periodic
positive solution of `\eqref{eq:SistPrincipal}` with `ψ(u) = u * (1 - u)`. -/
theorem exists_periodic_quasispeciesSol_logistic {T : ℝ} (hT : 0 < T)
    {f₀ f₁ q p τ₀ τ₁ : ℝ → ℝ}
    (hf₀_pos : ∀ t, 0 < f₀ t) (hf₀c : Continuous f₀) (hf₀p : Function.Periodic f₀ T)
    (hf₁_pos : ∀ t, 0 < f₁ t) (hf₁c : Continuous f₁) (hf₁p : Function.Periodic f₁ T)
    (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (hτ₀c : Continuous τ₀) (hτ₀p : Function.Periodic τ₀ T)
    (hτ₁c : Continuous τ₁) (hτ₁p : Function.Periodic τ₁ T)
    (hη_pos : 0 < etaBound T q p) (hν_lt_one : nuBound T q p < 1) :
    ∃ x₀ x₁ : ℝ → ℝ,
      IsQuasispeciesSol 1 ![f₀, f₁] ![τ₀, τ₁] (twoSpeciesMatrix q p)
        (fun u ↦ u * (1 - u)) ![x₀, x₁] ∧
      Function.Periodic x₀ T ∧ Function.Periodic x₁ T ∧
      ∀ t : ℝ, x₀ t ∈ Icc (etaBound T q p) (nuBound T q p) ∧
        x₁ t ∈ Icc (1 - nuBound T q p) (1 - etaBound T q p) ∧ x₀ t + x₁ t = 1 :=
  exists_periodic_quasispeciesSol_of_conditionS_conditionC hT
    hf₀_pos hf₀c hf₀p hf₁_pos hf₁c hf₁p hqc hqp hpc hpp hτ₀c hτ₀p hτ₁c hτ₁p
    (by fun_prop : ContinuousOn (fun u : ℝ ↦ u * (1 - u)) (Icc 0 1))
    (fun _ hu ↦ mul_pos hu.1 (sub_pos.mpr hu.2))
    (fun u _ ↦
      (((hasDerivAt_id u).fun_mul ((hasDerivAt_const u 1).fun_sub (hasDerivAt_id u)))).congr_deriv
        (by dsimp only [id_eq]; ring))
    hη_pos hν_lt_one
    (conditionS_logistic hT hf₀_pos hf₀c hf₁_pos hf₁c hqc hqp hpc hpp hη_pos hν_lt_one)
    (conditionC_logistic hT hf₀_pos hf₀c hf₁_pos hf₁c hqc hqp hpc hpp hη_pos hν_lt_one)

/-- **Corollary 2 (`\label{Teoapp2}`, uniqueness)**: When `0 < η = ν < 1` and for arbitrary
delays `τ₁₀, τ₂₀, τ₁₁, τ₂₁`, `(η, 1 - η)` is the unique positive $T$-periodic solution of
`\eqref{App2}`. -/
theorem existsUnique_periodic_splitDelayLogisticSol_of_eta_eq_nu {T : ℝ} (hT : 0 < T)
    {f₀ f₁ q p τ₁₀ τ₂₀ τ₁₁ τ₂₁ : ℝ → ℝ}
    (hf₀_pos : ∀ t, 0 < f₀ t) (hf₁_pos : ∀ t, 0 < f₁ t)
    (hqc : Continuous q) (hqp : Function.Periodic q T)
    (hpc : Continuous p) (hpp : Function.Periodic p T)
    (hη_pos : 0 < etaBound T q p) (hη_eq_ν : etaBound T q p = nuBound T q p)
    (hν_lt_one : nuBound T q p < 1) :
    let η : ℝ := etaBound T q p
    (∀ t : ℝ, (fun _ : ℝ ↦ η) t ∈ Ioo 0 1 ∧ (fun _ : ℝ ↦ 1 - η) t ∈ Ioo 0 1) ∧
    IsSplitDelayLogisticSol f₀ f₁ q p τ₁₀ τ₂₀ τ₁₁ τ₂₁ (fun _ ↦ η) (fun _ ↦ 1 - η) ∧
    (∀ x₀ x₁ : ℝ → ℝ,
      IsSplitDelayLogisticSol f₀ f₁ q p τ₁₀ τ₂₀ τ₁₁ τ₂₁ x₀ x₁ →
      Function.Periodic x₀ T → Function.Periodic x₁ T →
      (∀ t ∈ Icc 0 T, x₀ t ∈ Ioo 0 1 ∧ x₁ t ∈ Ioo 0 1) →
      x₀ = (fun _ ↦ η) ∧ x₁ = (fun _ ↦ 1 - η)) := by
  intro η
  have hη_lt_one : η < 1 := by dsimp only [η]; linarith
  have hq_eq : ∀ t : ℝ, q t = η := fun t ↦
    le_antisymm ((q_le_nuBound hT hqc hqp t).trans_eq hη_eq_ν.symm) (etaBound_le_q hT hqc hqp t)
  have hp_eq : ∀ t : ℝ, p t = η := fun t ↦
    le_antisymm ((p_le_nuBound hT hpc hpp t).trans_eq hη_eq_ν.symm) (etaBound_le_p hT hpc hpp t)
  let Φ : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ := fun y₀ y₁ t ↦
    f₀ t * (y₀ (t - τ₁₀ t) * (1 - y₀ (t - τ₂₀ t))) +
      f₁ t * (y₁ (t - τ₁₁ t) * (1 - y₁ (t - τ₂₁ t)))
  have hrhs0 : ∀ (y₀ y₁ : ℝ → ℝ) (t : ℝ),
      (twoSpeciesRhsPair f₀ f₁ q p
        (fun s ↦ y₀ (s - τ₁₀ s) * (1 - y₀ (s - τ₂₀ s)))
        (fun s ↦ y₁ (s - τ₁₁ s) * (1 - y₁ (s - τ₂₁ s))) y₀ y₁).1 t =
        (η - y₀ t) * Φ y₀ y₁ t := fun y₀ y₁ t ↦ by
    rw [twoSpeciesRhsPair_def]; dsimp only [Φ]; rw [hq_eq t, hp_eq t]; ring
  have hrhs1 : ∀ (y₀ y₁ : ℝ → ℝ) (t : ℝ),
      (twoSpeciesRhsPair f₀ f₁ q p
        (fun s ↦ y₀ (s - τ₁₀ s) * (1 - y₀ (s - τ₂₀ s)))
        (fun s ↦ y₁ (s - τ₁₁ s) * (1 - y₁ (s - τ₂₁ s))) y₀ y₁).2 t =
        (1 - η - y₁ t) * Φ y₀ y₁ t := fun y₀ y₁ t ↦ by
    rw [twoSpeciesRhsPair_def]; dsimp only [Φ]; rw [hq_eq t, hp_eq t]; ring
  refine ⟨fun _ ↦ ⟨⟨hη_pos, hη_lt_one⟩,
    ⟨sub_pos.mpr hη_lt_one, by linarith [show 0 < η from hη_pos]⟩⟩,
    (isSplitDelayLogisticSol_iff ..).mpr fun t ↦ ?_, fun x₀ x₁ hsol hx₀p hx₁p hx_Ioo ↦ ?_⟩
  · have h0 := hrhs0 (fun _ ↦ η) (fun _ ↦ 1 - η) t
    have h1 := hrhs1 (fun _ ↦ η) (fun _ ↦ 1 - η) t
    simp only [sub_self, zero_mul] at h0 h1; rw [h0, h1]
    exact ⟨hasDerivAt_const t η, hasDerivAt_const t (1 - η)⟩
  · have hshift : ∀ (y : ℝ → ℝ), Function.Periodic y T → ∀ s : ℝ, ∃ r ∈ Icc 0 T, y r = y s := by
      intro y hy s
      refine ⟨Int.fract (s / T) * T, mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico T s hT), ?_⟩
      conv_rhs => rw [← Int.fract_div_mul_self_add_zsmul_eq T s hT.ne', hy.zsmul ⌊s / T⌋ _]
    have hx_Ioo_all : ∀ s : ℝ, x₀ s ∈ Ioo 0 1 ∧ x₁ s ∈ Ioo 0 1 := fun s ↦ by
      let r : ℝ := Int.fract (s / T) * T
      have hr : r ∈ Icc 0 T := mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico T s hT)
      have hs_eq : r + ⌊s / T⌋ • T = s := Int.fract_div_mul_self_add_zsmul_eq T s hT.ne'
      rw [← hs_eq, hx₀p.zsmul ⌊s / T⌋ r, hx₁p.zsmul ⌊s / T⌋ r]; exact hx_Ioo r hr
    have hΦ_pos : ∀ t : ℝ, 0 < Φ x₀ x₁ t := fun t ↦
      add_pos (mul_pos (hf₀_pos t) (mul_pos (hx_Ioo_all _).1.1 (sub_pos.mpr (hx_Ioo_all _).1.2)))
        (mul_pos (hf₁_pos t) (mul_pos (hx_Ioo_all _).2.1 (sub_pos.mpr (hx_Ioo_all _).2.2)))
    have hsol' := (isSplitDelayLogisticSol_iff ..).mp hsol
    have hconst : ∀ (y : ℝ → ℝ) (c : ℝ), Continuous y → Function.Periodic y T →
        (∀ t : ℝ, HasDerivAt y ((c - y t) * Φ x₀ x₁ t) t) → y = fun _ ↦ c := by
      intro y c hy_cont hy_per hy_d
      obtain ⟨tmin, _, hy_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hT.le⟩
        hy_cont.continuousOn
      obtain ⟨tmax, _, hy_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT.le⟩
        hy_cont.continuousOn
      have hmin_all : ∀ s : ℝ, y tmin ≤ y s := fun s ↦ by
        obtain ⟨r, hr, hrs⟩ := hshift y hy_per s; exact hrs ▸ hy_min hr
      have hmax_all : ∀ s : ℝ, y s ≤ y tmax := fun s ↦ by
        obtain ⟨r, hr, hrs⟩ := hshift y hy_per s; exact hrs ▸ hy_max hr
      have hytmin : y tmin = c := sub_eq_zero.mp ((mul_eq_zero.mp
        ((IsMinOn.isLocalMin (fun s _ ↦ hmin_all s) univ_mem).hasDerivAt_eq_zero
          (hy_d tmin))).resolve_right (hΦ_pos tmin).ne') |>.symm
      have hytmax : y tmax = c := sub_eq_zero.mp ((mul_eq_zero.mp
        ((IsMaxOn.isLocalMax (fun s _ ↦ hmax_all s) univ_mem).hasDerivAt_eq_zero
          (hy_d tmax))).resolve_right (hΦ_pos tmax).ne') |>.symm
      ext s; exact le_antisymm ((hmax_all s).trans_eq hytmax) (hytmin ▸ hmin_all s)
    refine ⟨hconst x₀ η (continuous_iff_continuousAt.mpr fun t ↦ (hsol' t).1.continuousAt) hx₀p
        fun t ↦ by have h0 := (hsol' t).1; rwa [hrhs0] at h0,
      hconst x₁ (1 - η) (continuous_iff_continuousAt.mpr fun t ↦ (hsol' t).2.continuousAt) hx₁p
        fun t ↦ by have h1 := (hsol' t).2; rwa [hrhs1] at h1⟩

/-! ### 2. Concrete non-autonomous intended-domain witnesses with `0 < η < ν < 1` -/

/-- Joint intended-domain non-vacuity witness for Theorem `\label{TeoP}` and single-delay logistic
Corollary `\label{Teoapp2}` on a genuinely non-autonomous $2\pi$-periodic system with
`η = 1/4 < ν = 3/4`. -/
theorem exists_nonautonomous_quasispecies_witness :
    let T : ℝ := 2 * Real.pi
    let f₀ : ℝ → ℝ := fun t ↦ 2 + Real.cos t
    let f₁ : ℝ → ℝ := fun t ↦ 2 + Real.sin t
    let q : ℝ → ℝ := fun t ↦ 1 / 2 + 1 / 4 * Real.sin t
    let p : ℝ → ℝ := fun _ ↦ 1 / 4
    let τ₀ : ℝ → ℝ := fun t ↦ 1 + Real.sin t
    let τ₁ : ℝ → ℝ := fun t ↦ 1 + Real.cos t
    let ψ : ℝ → ℝ := fun u ↦ u * (1 - u)
    0 < T ∧ (∀ t, twoSpeciesMatrix q p t ∈ Matrix.rowStochastic ℝ (Fin 2)) ∧
      etaBound T q p = 1 / 4 ∧ nuBound T q p = 3 / 4 ∧
      ConditionS T f₀ f₁ q p ψ ∧ ConditionC T f₀ f₁ q p ψ (fun u ↦ 1 - 2 * u) ∧
      ∃ x₀ x₁ : ℝ → ℝ,
        IsQuasispeciesSol 1 ![f₀, f₁] ![τ₀, τ₁] (twoSpeciesMatrix q p) ψ ![x₀, x₁] ∧
        Function.Periodic x₀ T ∧ Function.Periodic x₁ T ∧
        ∀ t : ℝ, x₀ t ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧
          x₁ t ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ x₀ t + x₁ t = 1 := by
  intro T f₀ f₁ q p τ₀ τ₁ ψ
  obtain ⟨hT, hf₀_pos, hf₀c, hf₀p, hf₁_pos, hf₁c, hf₁p, hqc, hqp, hpc, hpp, hQ, hη, hν⟩ :=
    twoSpecies_nonautonomous_witness_base
  have hS := conditionS_logistic hT hf₀_pos hf₀c hf₁_pos hf₁c hqc hqp hpc hpp
    (by linarith) (by linarith)
  have hC := conditionC_logistic hT hf₀_pos hf₀c hf₁_pos hf₁c hqc hqp hpc hpp
    (by linarith) (by linarith)
  obtain ⟨x₀, x₁, hsol, hx₀p, hx₁p, hbox⟩ := exists_periodic_quasispeciesSol_logistic
    (τ₀ := τ₀) (τ₁ := τ₁) hT
    hf₀_pos hf₀c hf₀p hf₁_pos hf₁c hf₁p hqc hqp hpc hpp
    (by dsimp only [τ₀]; fun_prop) (fun t ↦ by simp [τ₀])
    (by dsimp only [τ₁]; fun_prop) (fun t ↦ by simp [τ₁])
    (by linarith) (by linarith)
  refine ⟨hT, hQ, hη, hν, hS, hC, x₀, x₁, hsol, hx₀p, hx₁p, fun t ↦ ?_⟩
  have hbt := hbox t; rw [hη, hν] at hbt; norm_num at hbt; exact hbt

/-- Non-autonomous intended-domain witness for the genuinely split-delay case `\tau_{1j} \neq
\tau_{2j}` of `\eqref{App2}` and Corollary `\label{Teoapp2}` with distinct $2\pi$-periodic delays
`τ₁₀(t) = 1 + sin t`, `τ₂₀(t) = 1 + cos t`, `τ₁₁(t) = 2 + cos t`, and `τ₂₁(t) = 2 - sin t`. -/
theorem exists_nonautonomous_splitDelay_witness :
    let T : ℝ := 2 * Real.pi
    let f₀ : ℝ → ℝ := fun t ↦ 2 + Real.cos t
    let f₁ : ℝ → ℝ := fun t ↦ 2 + Real.sin t
    let q : ℝ → ℝ := fun t ↦ 1 / 2 + 1 / 4 * Real.sin t
    let p : ℝ → ℝ := fun _ ↦ 1 / 4
    let τ₁₀ : ℝ → ℝ := fun t ↦ 1 + Real.sin t
    let τ₂₀ : ℝ → ℝ := fun t ↦ 1 + Real.cos t
    let τ₁₁ : ℝ → ℝ := fun t ↦ 2 + Real.cos t
    let τ₂₁ : ℝ → ℝ := fun t ↦ 2 - Real.sin t
    let ψ : ℝ → ℝ := fun u ↦ u * (1 - u)
    0 < T ∧ τ₁₀ ≠ τ₂₀ ∧ τ₁₁ ≠ τ₂₁ ∧
      (∀ t, twoSpeciesMatrix q p t ∈ Matrix.rowStochastic ℝ (Fin 2)) ∧
      etaBound T q p = 1 / 4 ∧ nuBound T q p = 3 / 4 ∧
      ConditionS T f₀ f₁ q p ψ ∧ ConditionC T f₀ f₁ q p ψ (fun u ↦ 1 - 2 * u) ∧
      ∃ x₀ x₁ : ℝ → ℝ,
        IsSplitDelayLogisticSol f₀ f₁ q p τ₁₀ τ₂₀ τ₁₁ τ₂₁ x₀ x₁ ∧
        Function.Periodic x₀ T ∧ Function.Periodic x₁ T ∧
        ∀ t : ℝ, x₀ t ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧
          x₁ t ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ x₀ t + x₁ t = 1 := by
  intro T f₀ f₁ q p τ₁₀ τ₂₀ τ₁₁ τ₂₁ ψ
  obtain ⟨hT, hf₀_pos, hf₀c, hf₀p, hf₁_pos, hf₁c, hf₁p, hqc, hqp, hpc, hpp, hQ, hη, hν⟩ :=
    twoSpecies_nonautonomous_witness_base
  have hne0 : τ₁₀ ≠ τ₂₀ := fun h ↦ by have h0 := congrFun h 0; simp [τ₁₀, τ₂₀] at h0
  have hne1 : τ₁₁ ≠ τ₂₁ := fun h ↦ by have h0 := congrFun h 0; simp [τ₁₁, τ₂₁] at h0
  have hS := conditionS_logistic hT hf₀_pos hf₀c hf₁_pos hf₁c hqc hqp hpc hpp
    (by linarith) (by linarith)
  have hC := conditionC_logistic hT hf₀_pos hf₀c hf₁_pos hf₁c hqc hqp hpc hpp
    (by linarith) (by linarith)
  obtain ⟨x₀, x₁, hsol, hx₀p, hx₁p, hbox⟩ := exists_periodic_splitDelayLogisticSol
    (τ₁₀ := τ₁₀) (τ₂₀ := τ₂₀) (τ₁₁ := τ₁₁) (τ₂₁ := τ₂₁) hT
    hf₀_pos hf₀c hf₀p hf₁_pos hf₁c hf₁p hqc hqp hpc hpp
    (by dsimp only [τ₁₀]; fun_prop) (fun t ↦ by simp [τ₁₀])
    (by dsimp only [τ₂₀]; fun_prop) (fun t ↦ by simp [τ₂₀])
    (by dsimp only [τ₁₁]; fun_prop) (fun t ↦ by simp [τ₁₁])
    (by dsimp only [τ₂₁]; fun_prop) (fun t ↦ by simp [τ₂₁])
    (by linarith) (by linarith)
  refine ⟨hT, hne0, hne1, hQ, hη, hν, hS, hC, x₀, x₁, hsol, hx₀p, hx₁p, fun t ↦ ?_⟩
  have hbt := hbox t; rw [hη, hν] at hbt; norm_num at hbt; exact hbt

/-! ### 3. Equal-mutation witness and counterexample for Corollary `\label{Teoapp2}` -/

private lemma etaBound_nuBound_const {T c : ℝ} (hT : 0 < T) :
    etaBound T (fun _ ↦ c) (fun _ ↦ c) = c ∧ nuBound T (fun _ ↦ c) (fun _ ↦ c) = c := by
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, left_mem_Icc.mpr hT.le⟩
  rw [etaBound_def, nuBound_def, hne.image_const, csInf_singleton, csSup_singleton,
    min_self, max_self]
  exact ⟨rfl, rfl⟩

/-- Non-vacuity witness for Corollary `\label{Teoapp2}` in the equal-mutation case `0 < η = ν < 1`
(`Papers.arxiv_2508_12424.existsUnique_periodic_splitDelayLogisticSol_of_eta_eq_nu`) with
genuinely split delays `τ₁₀ ≠ τ₂₀` and `τ₁₁ ≠ τ₂₁`: for `T = 2π`, `f₀(t) = 2 + cos t`,
`f₁(t) = 2 + sin t`, constant equal mutation probabilities `q = p = 1/3`, `τ₁₀(t) = 1 + sin t`,
`τ₂₀(t) = 1 + cos t`, `τ₁₁(t) = 2 + cos t`, and `τ₂₁(t) = 2 - sin t`, all standing hypotheses
hold simultaneously with `η = ν = 1/3`, and `(1/3, 2/3)` is the unique positive `2π`-periodic
solution of `\eqref{App2}` in the standard simplex `Σ₂`. -/
theorem exists_eta_eq_nu_splitDelay_witness :
    let T : ℝ := 2 * Real.pi
    let f₀ : ℝ → ℝ := fun t ↦ 2 + Real.cos t
    let f₁ : ℝ → ℝ := fun t ↦ 2 + Real.sin t
    let q : ℝ → ℝ := fun _ ↦ 1 / 3
    let p : ℝ → ℝ := fun _ ↦ 1 / 3
    let τ₁₀ : ℝ → ℝ := fun t ↦ 1 + Real.sin t
    let τ₂₀ : ℝ → ℝ := fun t ↦ 1 + Real.cos t
    let τ₁₁ : ℝ → ℝ := fun t ↦ 2 + Real.cos t
    let τ₂₁ : ℝ → ℝ := fun t ↦ 2 - Real.sin t
    let η : ℝ := etaBound T q p
    0 < T ∧ τ₁₀ ≠ τ₂₀ ∧ τ₁₁ ≠ τ₂₁ ∧
      (∀ t, 0 < f₀ t) ∧ Continuous f₀ ∧ Function.Periodic f₀ T ∧
      (∀ t, 0 < f₁ t) ∧ Continuous f₁ ∧ Function.Periodic f₁ T ∧
      Continuous q ∧ Function.Periodic q T ∧ Continuous p ∧ Function.Periodic p T ∧
      (∀ t, 0 ≤ τ₁₀ t) ∧ Continuous τ₁₀ ∧ Function.Periodic τ₁₀ T ∧
      (∀ t, 0 ≤ τ₂₀ t) ∧ Continuous τ₂₀ ∧ Function.Periodic τ₂₀ T ∧
      (∀ t, 0 ≤ τ₁₁ t) ∧ Continuous τ₁₁ ∧ Function.Periodic τ₁₁ T ∧
      (∀ t, 0 ≤ τ₂₁ t) ∧ Continuous τ₂₁ ∧ Function.Periodic τ₂₁ T ∧
      (∀ t, twoSpeciesMatrix q p t ∈ Matrix.rowStochastic ℝ (Fin 2)) ∧
      0 < η ∧ η = nuBound T q p ∧ nuBound T q p < 1 ∧
      IsSplitDelayLogisticSol f₀ f₁ q p τ₁₀ τ₂₀ τ₁₁ τ₂₁ (fun _ ↦ η) (fun _ ↦ 1 - η) ∧
      (∀ t : ℝ, (fun i : Fin 2 ↦ (![fun _ : ℝ ↦ η, fun _ ↦ 1 - η] i) t) ∈
        Set.range fun s : Convexity.StdSimplex ℝ (Fin 2) ↦ ⇑s.weights) ∧
      (∀ x₀ x₁ : ℝ → ℝ,
        IsSplitDelayLogisticSol f₀ f₁ q p τ₁₀ τ₂₀ τ₁₁ τ₂₁ x₀ x₁ →
        Function.Periodic x₀ T → Function.Periodic x₁ T →
        (∀ t ∈ Icc 0 T, x₀ t ∈ Ioo 0 1 ∧ x₁ t ∈ Ioo 0 1) →
        x₀ = (fun _ ↦ η) ∧ x₁ = (fun _ ↦ 1 - η)) := by
  intro T f₀ f₁ q p τ₁₀ τ₂₀ τ₁₁ τ₂₁ η
  have hT : 0 < T := by dsimp only [T]; positivity
  have hne0 : τ₁₀ ≠ τ₂₀ := fun h ↦ by have h0 := congrFun h 0; simp [τ₁₀, τ₂₀] at h0
  have hne1 : τ₁₁ ≠ τ₂₁ := fun h ↦ by have h0 := congrFun h 0; simp [τ₁₁, τ₂₁] at h0
  have hη : η = 1 / 3 := (etaBound_nuBound_const (c := (1 / 3 : ℝ)) hT).1
  have hν : nuBound T q p = 1 / 3 := (etaBound_nuBound_const (c := (1 / 3 : ℝ)) hT).2
  have hf₀_pos : ∀ t, 0 < f₀ t := fun t ↦ by dsimp only [f₀]; linarith [Real.neg_one_le_cos t]
  have hf₁_pos : ∀ t, 0 < f₁ t := fun t ↦ by dsimp only [f₁]; linarith [Real.neg_one_le_sin t]
  have hη_pos : 0 < η := by linarith
  have hη_eq_ν : η = nuBound T q p := hη.trans hν.symm
  have hν_lt : nuBound T q p < 1 := by linarith
  obtain ⟨_, hsol, huniq⟩ := existsUnique_periodic_splitDelayLogisticSol_of_eta_eq_nu hT
    hf₀_pos hf₁_pos continuous_const (fun _ ↦ rfl) continuous_const (fun _ ↦ rfl)
    hη_pos hη_eq_ν hν_lt
  refine ⟨hT, hne0, hne1,
    hf₀_pos, continuous_const.add Real.continuous_cos, fun t ↦ by simp [f₀, T],
    hf₁_pos, continuous_const.add Real.continuous_sin, fun t ↦ by simp [f₁, T],
    continuous_const, fun _ ↦ rfl, continuous_const, fun _ ↦ rfl,
    fun t ↦ by dsimp only [τ₁₀]; linarith [Real.neg_one_le_sin t],
    continuous_const.add Real.continuous_sin, fun t ↦ by simp [τ₁₀, T],
    fun t ↦ by dsimp only [τ₂₀]; linarith [Real.neg_one_le_cos t],
    continuous_const.add Real.continuous_cos, fun t ↦ by simp [τ₂₀, T],
    fun t ↦ by dsimp only [τ₁₁]; linarith [Real.neg_one_le_cos t],
    continuous_const.add Real.continuous_cos, fun t ↦ by simp [τ₁₁, T],
    fun t ↦ by dsimp only [τ₂₁]; linarith [Real.sin_le_one t],
    continuous_const.sub Real.continuous_sin, fun t ↦ by simp [τ₂₁, T],
    twoSpeciesMatrix_mem_rowStochastic (fun _ ↦ by norm_num) (fun _ ↦ by norm_num),
    hη_pos, hη_eq_ν, hν_lt, hsol, fun _ ↦
      Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
        ⟨fun i ↦ by fin_cases i <;> (simp only [hη]; norm_num),
          by simp [Fin.sum_univ_two]⟩, huniq⟩

/-- Counterexample refuting the literal equal-mutation formula `x₀ = x₁ = η` stated in Corollary
`\label{Teoapp2}` (`main.tex:493`, `arXiv:2508.12424v1`): for
`T = 2π`, `f₀ = f₁ = 1`, `τ₁₀ = τ₂₀ = τ₁₁ = τ₂₁ = 0`, and `q = p = 1/3`, every standing hypothesis
of `\label{Teoapp2}` holds with `0 < η = ν = 1/3 < 1`, yet the constant pair `(1/3, 1/3)` is
neither a solution of `\eqref{App2}` nor in the standard simplex `Σ₂`. -/
theorem exists_not_splitDelayLogisticSol_const_eta :
    let T : ℝ := 2 * Real.pi
    let f₀ : ℝ → ℝ := fun _ ↦ 1
    let f₁ : ℝ → ℝ := fun _ ↦ 1
    let q : ℝ → ℝ := fun _ ↦ 1 / 3
    let p : ℝ → ℝ := fun _ ↦ 1 / 3
    let τ₁₀ : ℝ → ℝ := fun _ ↦ 0
    let τ₂₀ : ℝ → ℝ := fun _ ↦ 0
    let τ₁₁ : ℝ → ℝ := fun _ ↦ 0
    let τ₂₁ : ℝ → ℝ := fun _ ↦ 0
    let η : ℝ := etaBound T q p
    0 < T ∧
      (∀ t, 0 < f₀ t) ∧ Continuous f₀ ∧ Function.Periodic f₀ T ∧
      (∀ t, 0 < f₁ t) ∧ Continuous f₁ ∧ Function.Periodic f₁ T ∧
      Continuous q ∧ Function.Periodic q T ∧ Continuous p ∧ Function.Periodic p T ∧
      (∀ t, 0 ≤ τ₁₀ t) ∧ Continuous τ₁₀ ∧ Function.Periodic τ₁₀ T ∧
      (∀ t, 0 ≤ τ₂₀ t) ∧ Continuous τ₂₀ ∧ Function.Periodic τ₂₀ T ∧
      (∀ t, 0 ≤ τ₁₁ t) ∧ Continuous τ₁₁ ∧ Function.Periodic τ₁₁ T ∧
      (∀ t, 0 ≤ τ₂₁ t) ∧ Continuous τ₂₁ ∧ Function.Periodic τ₂₁ T ∧
      (∀ t, twoSpeciesMatrix q p t ∈ Matrix.rowStochastic ℝ (Fin 2)) ∧
      0 < η ∧ η = nuBound T q p ∧ nuBound T q p < 1 ∧
      ¬ IsSplitDelayLogisticSol f₀ f₁ q p τ₁₀ τ₂₀ τ₁₁ τ₂₁ (fun _ ↦ η) (fun _ ↦ η) ∧
      (fun i : Fin 2 ↦ (![fun _ : ℝ ↦ η, fun _ ↦ η] i) 0) ∉
        Set.range fun s : Convexity.StdSimplex ℝ (Fin 2) ↦ ⇑s.weights := by
  intro T f₀ f₁ q p τ₁₀ τ₂₀ τ₁₁ τ₂₁ η
  have hT : 0 < T := by dsimp only [T]; positivity
  have hη : η = 1 / 3 := (etaBound_nuBound_const (c := (1 / 3 : ℝ)) hT).1
  have hν : nuBound T q p = 1 / 3 := (etaBound_nuBound_const (c := (1 / 3 : ℝ)) hT).2
  refine ⟨hT, fun _ ↦ zero_lt_one, continuous_const, fun _ ↦ rfl,
    fun _ ↦ zero_lt_one, continuous_const, fun _ ↦ rfl,
    continuous_const, fun _ ↦ rfl, continuous_const, fun _ ↦ rfl,
    fun _ ↦ le_rfl, continuous_const, fun _ ↦ rfl,
    fun _ ↦ le_rfl, continuous_const, fun _ ↦ rfl,
    fun _ ↦ le_rfl, continuous_const, fun _ ↦ rfl,
    fun _ ↦ le_rfl, continuous_const, fun _ ↦ rfl,
    twoSpeciesMatrix_mem_rowStochastic (fun _ ↦ by norm_num) (fun _ ↦ by norm_num),
    by linarith, hη.trans hν.symm, by linarith,
    fun hsol ↦ ?_, fun hmem ↦ ?_⟩
  · have h1 := ((isSplitDelayLogisticSol_iff ..).mp hsol 0).2.unique (hasDerivAt_const (0 : ℝ) η)
    rw [twoSpeciesRhsPair_snd] at h1
    simp only [f₀, f₁, q, p, hη] at h1
    norm_num at h1
  · have hsum := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hmem).2
    rw [Fin.sum_univ_two] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hη] at hsum
    norm_num at hsum

end Papers.arxiv_2508_12424
