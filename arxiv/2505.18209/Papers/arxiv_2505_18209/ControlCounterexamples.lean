module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Kemajou-Brown, Romario Gildas Foko
   Tiomela, Olawale Nasiru Lawal, Samson Adekola Alagbe, Serges Love Teutu Talla, "Optimal
   Control of Covid-19 Interventions in Public Health Management", arXiv:2505.18209,
   https://arxiv.org/abs/2505.18209v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Preliminaries Counterexamples: Boundary Controls and Non-Affine Non-Attainment

Standalone counterexamples on genuine mathematical carriers establishing the boundary and
control-affinity hypotheses required in the preliminaries of Kemajou-Brown et al.
(`arXiv:2505.18209v1`), proved under standard Lean axioms:

1. **Pontryagin Maximum Principle on closed control sets**: on `[0, 1]` with compact convex control
   set `U = [0, 1]`, `f(t, x, u) = 0`, `g(t, x, u) = u`, and `φ(x) = 0`, the optimal boundary
   controls `u* ≡ 0` (minimization) and `u* ≡ 1` (maximization) satisfy `∂H/∂u = 1 ≠ 0` for every
   costate `α`.
2. **Control existence without control-affinity**: on `[0, 1]` with `U = [-1, 1]`, smooth globally
   linearly bounded dynamics `f(x, u) = (u, u² / (1 + u²))`, and smooth control-independent
   (hence concave) bounded-above Lagrangian `L(t, x, u) = arctan x₂ - x₁²`, every hypothesis
   `(i)`–`(iv)` holds globally yet the supremum `∫₀¹ arctan(t / 2) dt` is never attained.

## Main declarations

- `pmpCounterControlSet`, `pmpCounterDynamics`, `pmpCounterCost`, `pmpCounterTerminal`,
  `pmpCounterHamiltonian`, `pmpCounterObj`, `prelim_pmp_boundary_counterexample`.
- `existControlSet`, `existDynamics`, `existLagrangian`, `existTerminal`, `existObj`,
  `existOscControl`, `existOscTraj`, `prelim_existContr_counterexample`.

## Source correspondence

- `Optimal_Control_Max.tex` (`\label{prelim}`, lines 166–201):
  unguarded `∂H/∂u = 0` stationarity on closed control sets (`prelim_pmp_boundary_counterexample`).
- `Optimal_Control_Max.tex` (Proposition `\label{ExistContr}`,
  lines 230–256): non-attainment without control-affinity (`prelim_existContr_counterexample`).

## Formalization Notes

Documents the two statement discrepancies in the preliminaries of `arXiv:2505.18209v1` repaired in
`PontryaginPrinciple.lean` and `ControlExistence.lean`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2505_18209

section OscWaveHelpers

private noncomputable def oscWave (M t : ℝ) : ℝ :=
  if Nat.floor (M * t) % 2 = 0 then 1 else -1

private lemma measurable_oscWave (M : ℝ) : Measurable (oscWave M) := by
  have hm : Measurable (fun t : ℝ ↦ Nat.floor (M * t) % 2) :=
    (measurable_from_top (f := fun k : ℕ ↦ k % 2)).comp
      (Measurable.nat_floor (measurable_const.mul measurable_id))
  exact Measurable.ite (hm (measurableSet_singleton 0)) measurable_const measurable_const

private lemma abs_oscWave (M t : ℝ) : |oscWave M t| = 1 := by
  dsimp [oscWave]; split_ifs <;> norm_num

private lemma intervalIntegrable_oscWave (M a b : ℝ) :
    IntervalIntegrable (oscWave M) volume a b := by
  rw [intervalIntegrable_iff]
  refine (integrableOn_const (C := (1 : ℝ)) (hs := ((measure_mono uIoc_subset_uIcc).trans_lt
    isCompact_uIcc.measure_lt_top).ne)).mono' (measurable_oscWave M).aestronglyMeasurable ?_
  filter_upwards with s; rw [Real.norm_eq_abs, abs_oscWave]

private lemma integral_oscWave_cell {M : ℝ} (hM : 0 < M) (k : ℕ) :
    ∫ s in ((k : ℝ) / M)..(((k + 1 : ℕ) : ℝ) / M), oscWave M s =
      if k % 2 = 0 then 1 / M else -(1 / M) := by
  set a : ℝ := (k : ℝ) / M; set b : ℝ := ((k + 1 : ℕ) : ℝ) / M
  have hab : a ≤ b := div_le_div_of_nonneg_right (by push_cast; linarith) hM.le
  have heq : EqOn (oscWave M) (fun _ ↦ if k % 2 = 0 then (1 : ℝ) else -1) (Ioo a b) :=
    fun s hs ↦ by
      have hk_le : 0 ≤ M * s :=
        mul_nonneg hM.le ((div_nonneg (Nat.cast_nonneg k) hM.le).trans hs.1.le)
      have hfl : Nat.floor (M * s) = k := by
        rw [Nat.floor_eq_iff hk_le]
        have h1 : (k : ℝ) < M * s := by have := (div_lt_iff₀ hM).mp hs.1; linarith
        have h2 : M * s < (k : ℝ) + 1 := by
          have := (lt_div_iff₀ hM).mp hs.2; push_cast at this; linarith
        exact ⟨h1.le, h2⟩
      simp only [oscWave, hfl]
  rw [intervalIntegral.integral_congr_Ioo_of_le hab heq, intervalIntegral.integral_const,
    show b - a = 1 / M by simp only [a, b]; push_cast; field_simp; ring, smul_eq_mul]
  split_ifs <;> ring

private lemma integral_oscWave_even {M : ℝ} (hM : 0 < M) (q : ℕ) :
    ∫ s in (0 : ℝ)..(((2 * q : ℕ) : ℝ) / M), oscWave M s = 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_oscWave M 0 (((2 * q : ℕ) : ℝ) / M))
      (intervalIntegrable_oscWave M (((2 * q : ℕ) : ℝ) / M) (((2 * q + 1 : ℕ) : ℝ) / M))
    have hb := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_oscWave M 0 (((2 * q + 1 : ℕ) : ℝ) / M))
      (intervalIntegrable_oscWave M (((2 * q + 1 : ℕ) : ℝ) / M) (((2 * (q + 1) : ℕ) : ℝ) / M))
    have h1 : ∫ s in (0 : ℝ)..(((2 * (q + 1) : ℕ) : ℝ) / M), oscWave M s =
        (∫ s in (0 : ℝ)..(((2 * q : ℕ) : ℝ) / M), oscWave M s) +
        (∫ s in (((2 * q : ℕ) : ℝ) / M)..(((2 * q + 1 : ℕ) : ℝ) / M), oscWave M s) +
        (∫ s in (((2 * q + 1 : ℕ) : ℝ) / M)..(((2 * (q + 1) : ℕ) : ℝ) / M), oscWave M s) := by
      linarith
    rw [h1, ih, zero_add, show 2 * (q + 1) = (2 * q + 1) + 1 by omega,
      integral_oscWave_cell hM (2 * q), integral_oscWave_cell hM (2 * q + 1)]
    have heven : (2 * q) % 2 = 0 := by omega
    have hodd : (2 * q + 1) % 2 ≠ 0 := by omega
    simp only [heven, ↓reduceIte, hodd]; ring

private lemma abs_integral_oscWave_le {M : ℝ} (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    |∫ s in (0 : ℝ)..t, oscWave M s| ≤ 2 / M := by
  set q : ℕ := Nat.floor (M * t / 2); set t₀ : ℝ := ((2 * q : ℕ) : ℝ) / M
  have ht₀_le : t₀ ≤ t := by
    have hq : (q : ℝ) ≤ M * t / 2 := Nat.floor_le (by positivity)
    simp only [t₀]; push_cast; rw [div_le_iff₀ hM]; linarith
  have ht_sub : t - t₀ ≤ 2 / M := by
    have hq : M * t / 2 < (q : ℝ) + 1 := Nat.lt_floor_add_one (M * t / 2)
    simp only [t₀]; push_cast
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hM]; linarith
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_oscWave M 0 t₀) (intervalIntegrable_oscWave M t₀ t)).symm
  rw [hsplit, integral_oscWave_even hM q, zero_add]
  have hnorm : ‖∫ s in t₀..t, oscWave M s‖ ≤ ∫ _ in t₀..t, (1 : ℝ) :=
    intervalIntegral.norm_integral_le_of_norm_le ht₀_le
      (Eventually.of_forall fun s _ ↦ by rw [Real.norm_eq_abs, abs_oscWave])
      intervalIntegrable_const
  rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hnorm
  exact hnorm.trans ht_sub

end OscWaveHelpers

/-! ### Boundary controls in the Pontryagin Maximum Principle -/

section PmpBoundary

/-- Closed, bounded, convex, non-open control set `[0, 1] ⊆ ℝ` for the boundary counterexample. -/
def pmpCounterControlSet : Set ℝ := Set.Icc (0 : ℝ) 1
theorem pmpCounterControlSet_def : pmpCounterControlSet = Set.Icc (0 : ℝ) 1 := by rfl
@[simp, grind =] theorem mem_pmpCounterControlSet_iff {u : ℝ} :
    u ∈ pmpCounterControlSet ↔ 0 ≤ u ∧ u ≤ 1 := by rfl

/-- Trivial zero state dynamics `f(t, x, u) = 0` on `ℝ`. -/
def pmpCounterDynamics (_t _x _u : ℝ) : ℝ := 0
theorem pmpCounterDynamics_def : pmpCounterDynamics = fun (_t _x _u : ℝ) ↦ (0 : ℝ) := by rfl
@[simp, grind =] theorem pmpCounterDynamics_apply (t x u : ℝ) :
    pmpCounterDynamics t x u = 0 := by rfl

/-- Linear running cost `g(t, x, u) = u`. -/
def pmpCounterCost (_t _x u : ℝ) : ℝ := u
theorem pmpCounterCost_def : pmpCounterCost = fun (_t _x u : ℝ) ↦ u := by rfl
@[simp, grind =] theorem pmpCounterCost_apply (t x u : ℝ) : pmpCounterCost t x u = u := by rfl

/-- Zero terminal payoff `φ(x) = 0`. -/
def pmpCounterTerminal (_x : ℝ) : ℝ := 0
theorem pmpCounterTerminal_def : pmpCounterTerminal = fun (_x : ℝ) ↦ (0 : ℝ) := by rfl
@[simp, grind =] theorem pmpCounterTerminal_apply (x : ℝ) : pmpCounterTerminal x = 0 := by rfl

/-- Pontryagin Hamiltonian `H(t, x, u, α) = g(t, x, u) + α * f(t, x, u)`. -/
def pmpCounterHamiltonian (t x u α : ℝ) : ℝ :=
  pmpCounterCost t x u + α * pmpCounterDynamics t x u
theorem pmpCounterHamiltonian_def (t x u α : ℝ) :
    pmpCounterHamiltonian t x u α = pmpCounterCost t x u + α * pmpCounterDynamics t x u := by rfl
@[simp, grind =] theorem pmpCounterHamiltonian_apply (t x u α : ℝ) :
    pmpCounterHamiltonian t x u α = u := by simp [pmpCounterHamiltonian]

/-- Compatibility of `pmpCounterHamiltonian` with `Dynamics.pontryaginHamiltonian`. -/
theorem pmpCounterHamiltonian_eq_pontryaginHamiltonian (t x u α : ℝ) :
    pmpCounterHamiltonian t x u α =
      Dynamics.pontryaginHamiltonian pmpCounterDynamics pmpCounterCost t x α u := by
  rw [Dynamics.pontryaginHamiltonian_apply]; simp

/-- Objective functional `J(u) = ∫ t in 0..1, u(t)` on `[0, 1]`. -/
noncomputable def pmpCounterObj (u : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..1, pmpCounterCost t 0 (u t)
theorem pmpCounterObj_def (u : ℝ → ℝ) :
    pmpCounterObj u = ∫ t in (0 : ℝ)..1, pmpCounterCost t 0 (u t) := by rfl
@[simp, grind =] theorem pmpCounterObj_apply (u : ℝ → ℝ) :
    pmpCounterObj u = ∫ t in (0 : ℝ)..1, u t := by rfl

/-- Counterexample showing that interior stationarity `∂H/∂u = 0` fails at boundary optimal
controls on compact convex control sets `[0, 1]`: both the minimizing control `uMin ≡ 0` and the
maximizing control `uMax ≡ 1` are smooth global optima over all measurable admissible controls in
`[0, 1]`, yet `∂H/∂u = 1 ≠ 0` everywhere for every costate curve `α`. -/
theorem prelim_pmp_boundary_counterexample :
    IsCompact pmpCounterControlSet ∧
      Convex ℝ pmpCounterControlSet ∧
      pmpCounterControlSet.Nonempty ∧
      ¬ IsOpen pmpCounterControlSet ∧
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ pmpCounterDynamics p.1 p.2.1 p.2.2) ∧
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ pmpCounterCost p.1 p.2.1 p.2.2) ∧
      ContDiff ℝ ⊤ pmpCounterTerminal ∧
      let xStar : ℝ → ℝ := fun _ ↦ 0
      let uMin : ℝ → ℝ := fun _ ↦ 0
      let uMax : ℝ → ℝ := fun _ ↦ 1
      TauCeti.IsPiecewiseC1On xStar 0 1 ∧
      xStar 0 = 0 ∧
      (∀ t, HasDerivAt xStar (pmpCounterDynamics t (xStar t) (uMin t)) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, uMin t ∈ pmpCounterControlSet) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, uMax t ∈ pmpCounterControlSet) ∧
      (∀ u : ℝ → ℝ, IntervalIntegrable u volume 0 1 →
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), u t ∈ pmpCounterControlSet) →
        pmpCounterObj uMin ≤ pmpCounterObj u ∧ pmpCounterObj u ≤ pmpCounterObj uMax) ∧
      (∀ (α : ℝ → ℝ) (t : ℝ),
        deriv (fun v ↦ pmpCounterHamiltonian t (xStar t) v (α t)) (uMin t) = 1 ∧
        deriv (fun v ↦ pmpCounterHamiltonian t (xStar t) v (α t)) (uMax t) = 1) := by
  refine ⟨isCompact_Icc, convex_Icc 0 1, ⟨0, by simp⟩, fun hopen ↦ ?_,
    contDiff_const, contDiff_snd.comp contDiff_snd, contDiff_const, ?_⟩
  · obtain ⟨ε, hε, hsub⟩ :=
      Metric.mem_nhds_iff.mp (hopen.mem_nhds (by norm_num : (0 : ℝ) ∈ Icc 0 1))
    have hmem : -(ε / 2) ∈ Icc (0 : ℝ) 1 := hsub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]; linarith)
    linarith [hmem.1]
  · dsimp only
    refine ⟨TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const, rfl,
      fun t ↦ hasDerivAt_const t (0 : ℝ), fun _ _ ↦ ⟨le_rfl, zero_le_one⟩,
      fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun u hu_int hu_mem ↦ ?_, fun α t ↦ ?_⟩
    · have h0 : pmpCounterObj (fun _ ↦ 0) = 0 := by simp
      have h1 : pmpCounterObj (fun _ ↦ 1) = 1 := by simp
      rw [h0, h1, pmpCounterObj_apply]
      have hlo : (0 : ℝ) ≤ ∫ s in (0 : ℝ)..1, u s := by
        have h0eq : (0 : ℝ) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by simp
        nth_rw 1 [h0eq]
        exact intervalIntegral.integral_mono_ae_restrict zero_le_one intervalIntegrable_const hu_int
          (hu_mem.mono fun _ h ↦ h.1)
      have hhi : (∫ s in (0 : ℝ)..1, u s) ≤ 1 := by
        calc (∫ s in (0 : ℝ)..1, u s) ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
              intervalIntegral.integral_mono_ae_restrict zero_le_one hu_int intervalIntegrable_const
                (hu_mem.mono fun _ h ↦ h.2)
          _ = 1 := by simp
      exact ⟨hlo, hhi⟩
    · have hd : ∀ v : ℝ, HasDerivAt (fun w ↦ pmpCounterHamiltonian t 0 w (α t)) 1 v := fun v ↦ by
        simpa only [pmpCounterHamiltonian_apply] using hasDerivAt_id' v
      exact ⟨(hd 0).deriv, (hd 1).deriv⟩

end PmpBoundary

/-! ### Non-attainment of optimal controls without control-affinity -/

section ExistContrCounterexample

/-- Compact convex control set `[-1, 1]` in `Fin 1 → ℝ`. -/
def existControlSet : Set (Fin 1 → ℝ) := {u | u 0 ∈ Set.Icc (-1 : ℝ) 1}
theorem existControlSet_def : existControlSet = {u : Fin 1 → ℝ | u 0 ∈ Set.Icc (-1 : ℝ) 1} := by
  rfl
@[simp, grind =] theorem mem_existControlSet_iff {u : Fin 1 → ℝ} :
    u ∈ existControlSet ↔ -1 ≤ u 0 ∧ u 0 ≤ 1 := by rfl

/-- Smooth, globally linearly bounded dynamics `f(x, u) = (u, u² / (1 + u²))` on `ℝ²`. -/
noncomputable def existDynamics (_x : EuclideanSpace ℝ (Fin 2)) (u : Fin 1 → ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u 0, (u 0) ^ 2 / (1 + (u 0) ^ 2)]
theorem existDynamics_def (x : EuclideanSpace ℝ (Fin 2)) (u : Fin 1 → ℝ) :
    existDynamics x u = WithLp.toLp 2 ![u 0, (u 0) ^ 2 / (1 + (u 0) ^ 2)] := by rfl
@[simp, grind =] theorem existDynamics_apply_zero (x : EuclideanSpace ℝ (Fin 2)) (u : Fin 1 → ℝ) :
    existDynamics x u 0 = u 0 := by rfl
@[simp, grind =] theorem existDynamics_apply_one (x : EuclideanSpace ℝ (Fin 2)) (u : Fin 1 → ℝ) :
    existDynamics x u 1 = (u 0) ^ 2 / (1 + (u 0) ^ 2) := by rfl

/-- Smooth, control-independent, globally upper-bounded Lagrangian `arctan x₂ - x₁²`. -/
noncomputable def existLagrangian (_t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (_u : Fin 1 → ℝ) : ℝ :=
  Real.arctan (x 1) - (x 0) ^ 2
theorem existLagrangian_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (u : Fin 1 → ℝ) :
    existLagrangian t x u = Real.arctan (x 1) - (x 0) ^ 2 := by rfl
@[simp, grind =] theorem existLagrangian_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : Fin 1 → ℝ) : existLagrangian t x u = Real.arctan (x 1) - (x 0) ^ 2 := by rfl

/-- Zero terminal cost `φ(x) = 0` for the non-affine non-attainment counterexample. -/
def existTerminal (_x : EuclideanSpace ℝ (Fin 2)) : ℝ := 0
theorem existTerminal_def : existTerminal = fun (_x : EuclideanSpace ℝ (Fin 2)) ↦ (0 : ℝ) := by rfl
@[simp, grind =] theorem existTerminal_apply (x : EuclideanSpace ℝ (Fin 2)) :
    existTerminal x = 0 := by rfl

/-- Objective functional `J(x, u) = ∫ t in 0..1, L(t, x(t), u(t))` on `[0, 1]`. -/
noncomputable def existObj (x : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ → (Fin 1 → ℝ)) : ℝ :=
  ∫ t in (0 : ℝ)..1, existLagrangian t (x t) (u t)
theorem existObj_def (x : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ → (Fin 1 → ℝ)) :
    existObj x u = ∫ t in (0 : ℝ)..1, existLagrangian t (x t) (u t) := by rfl
@[simp, grind =] theorem existObj_apply (x : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ → (Fin 1 → ℝ)) :
    existObj x u = ∫ t in (0 : ℝ)..1, (Real.arctan (x t 1) - (x t 0) ^ 2) := by rfl

/-- Piecewise-constant `±1` square-wave control of frequency `n + 1` on `[0, 1]`. -/
noncomputable def existOscControl (n : ℕ) (t : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ if Nat.floor (2 * ((n : ℝ) + 1) * t) % 2 = 0 then 1 else -1
theorem existOscControl_def (n : ℕ) (t : ℝ) :
    existOscControl n t = fun _ ↦ if Nat.floor (2 * ((n : ℝ) + 1) * t) % 2 = 0 then 1 else -1 := by
  rfl
@[simp, grind =] theorem existOscControl_apply (n : ℕ) (t : ℝ) (i : Fin 1) :
    existOscControl n t i =
      if Nat.floor (2 * ((n : ℝ) + 1) * t) % 2 = 0 then 1 else -1 := by rfl

/-- Exact trajectory starting from `0` driven by `existOscControl n`. -/
noncomputable def existOscTraj (n : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![∫ s in (0 : ℝ)..t, existOscControl n s 0, t / 2]
theorem existOscTraj_def (n : ℕ) (t : ℝ) :
    existOscTraj n t = WithLp.toLp 2 ![∫ s in (0 : ℝ)..t, existOscControl n s 0, t / 2] := by rfl
@[simp, grind =] theorem existOscTraj_apply_zero (n : ℕ) (t : ℝ) :
    existOscTraj n t 0 = ∫ s in (0 : ℝ)..t, existOscControl n s 0 := by rfl
@[simp, grind =] theorem existOscTraj_apply_one (n : ℕ) (t : ℝ) :
    existOscTraj n t 1 = t / 2 := by rfl

private lemma measurable_existOscControl (n : ℕ) : Measurable (fun t ↦ existOscControl n t 0) :=
  measurable_oscWave (2 * ((n : ℝ) + 1))

private lemma existOscControl_mem (n : ℕ) (t : ℝ) : existOscControl n t ∈ existControlSet := by
  dsimp [existOscControl, existControlSet]; split_ifs <;> norm_num

private lemma existOscControl_sq_div (n : ℕ) (t : ℝ) :
    (existOscControl n t 0) ^ 2 / (1 + (existOscControl n t 0) ^ 2) = (1 / 2 : ℝ) := by
  dsimp [existOscControl]; split_ifs <;> norm_num

private lemma intervalIntegrable_existOscControl (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ existOscControl n s 0) volume a b :=
  intervalIntegrable_oscWave (2 * ((n : ℝ) + 1)) a b

private lemma abs_integral_existOscControl_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |∫ s in (0 : ℝ)..t, existOscControl n s 0| ≤ 1 / ((n : ℝ) + 1) := by
  have h := abs_integral_oscWave_le (M := 2 * ((n : ℝ) + 1)) (by positivity) ht
  exact h.trans_eq (by field_simp)

private lemma continuous_existOscTraj (n : ℕ) : Continuous (existOscTraj n) := by
  have h0 : Continuous (fun t ↦ ∫ s in (0 : ℝ)..t, existOscControl n s 0) :=
    intervalIntegral.continuous_primitive (fun a b ↦ intervalIntegrable_existOscControl n a b) 0
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
    (continuous_pi_iff.mpr fun i ↦ by fin_cases i <;> [exact h0; exact continuous_id.div_const 2])

private lemma existOscTraj_eq_integral (n : ℕ) (t : ℝ) :
    existOscTraj n t =
      0 + ∫ s in (0 : ℝ)..t, existDynamics (existOscTraj n s) (existOscControl n s) := by
  rw [zero_add]
  have hint : IntervalIntegrable
      (fun s ↦ existDynamics (existOscTraj n s) (existOscControl n s)) volume 0 t := by
    rw [intervalIntegrable_iff]
    have hcd : Continuous (fun v : ℝ ↦ WithLp.toLp 2 ![v, (1 / 2 : ℝ)]) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
        (continuous_pi_iff.mpr fun i ↦ by
          fin_cases i <;> [exact continuous_id; exact continuous_const])
    have heq : (fun s ↦ existDynamics (existOscTraj n s) (existOscControl n s)) =
        fun s ↦ WithLp.toLp 2 ![existOscControl n s 0, (1 / 2 : ℝ)] := by
      ext s i; fin_cases i <;> [rfl; exact existOscControl_sq_div n s]
    have hm : AEStronglyMeasurable (fun s ↦ existDynamics (existOscTraj n s) (existOscControl n s))
        (volume.restrict (Set.uIoc 0 t)) :=
      heq ▸ hcd.comp_aestronglyMeasurable (measurable_existOscControl n).aestronglyMeasurable
    refine (integrableOn_const (C := (2 : ℝ)) (hs := ((measure_mono uIoc_subset_uIcc).trans_lt
      isCompact_uIcc.measure_lt_top).ne)).mono' hm (Eventually.of_forall fun s ↦ ?_)
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      existDynamics_apply_zero, existDynamics_apply_one, existOscControl_sq_div,
      show (existOscControl n s 0) ^ 2 = 1 by dsimp [existOscControl]; split_ifs <;> norm_num]
    norm_num
  ext i
  change (existOscTraj n t).ofLp i = (EuclideanSpace.proj i)
    (∫ s in (0 : ℝ)..t, existDynamics (existOscTraj n s) (existOscControl n s))
  rw [← (EuclideanSpace.proj i).intervalIntegral_comp_comm hint]
  fin_cases i
  · simp [EuclideanSpace.proj]
  · change t / 2 = ∫ s in (0 : ℝ)..t, existDynamics (existOscTraj n s) (existOscControl n s) 1
    rw [show (fun s ↦ existDynamics (existOscTraj n s) (existOscControl n s) 1) =
        fun _ ↦ (1 / 2 : ℝ) from funext fun s ↦ existOscControl_sq_div n s,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

private lemma existDynamics_linear_bound (x : EuclideanSpace ℝ (Fin 2)) (u : Fin 1 → ℝ) :
    ‖existDynamics x u‖ ≤ ‖u‖ + 1 := by
  have h0 : (u 0) ^ 2 ≤ ‖u‖ ^ 2 :=
    sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 0)
  have h1 : ((u 0) ^ 2 / (1 + (u 0) ^ 2)) ^ 2 ≤ 1 := by
    have hle : (u 0) ^ 2 / (1 + (u 0) ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    nlinarith [show (0 : ℝ) ≤ (u 0) ^ 2 / (1 + (u 0) ^ 2) by positivity]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    existDynamics_apply_zero, existDynamics_apply_one]
  nlinarith [norm_nonneg u]

/-- Counterexample refuting unguarded optimal-control existence when the dynamics `f` is not
control-affine (and lacks orientor convexity): every boundedness, smoothness, and concavity
hypothesis holds globally on `[0, 1] × ℝ² × ℝ`, the supremum `∫₀¹ arctan(t / 2) dt` is approached
by trajectories driven by oscillating square-wave controls in `[-1, 1]`, yet no measurable control
valued in `[-1, 1]` a.e. attains the supremum. -/
theorem prelim_existContr_counterexample :
    IsCompact existControlSet ∧
      Convex ℝ existControlSet ∧
      existControlSet.Nonempty ∧
      ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℝ) ↦ existDynamics p.1 p.2) ∧
      (∀ x u, ‖existDynamics x u‖ ≤ 1 * (1 + ‖x‖ + ‖u‖)) ∧
      ContDiff ℝ ⊤ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℝ) ↦
        existLagrangian p.1 p.2.1 p.2.2) ∧
      ContDiff ℝ ⊤ existTerminal ∧
      (∀ t x, ConcaveOn ℝ Set.univ (fun u ↦ existLagrangian t x u)) ∧
      (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (u : Fin 1 → ℝ),
        existLagrangian t x u ≤ 1 * (∑ i : Fin 1, (u i) ^ 2) ^ ((2 : ℝ) / 2) + 2) ∧
      (∀ n, (∀ t, existOscControl n t ∈ existControlSet) ∧
        Continuous (existOscTraj n) ∧ existOscTraj n 0 = 0 ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          existOscTraj n t =
            0 + ∫ s in (0 : ℝ)..t, existDynamics (existOscTraj n s) (existOscControl n s)) ∧
      Tendsto (fun n ↦ existObj (existOscTraj n) (existOscControl n)) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, Real.arctan (t / 2))) ∧
      ∀ (u : ℝ → (Fin 1 → ℝ)) (x : ℝ → EuclideanSpace ℝ (Fin 2)),
        AEStronglyMeasurable u (volume.restrict (Icc (0 : ℝ) 1)) →
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), u t ∈ existControlSet) →
        ContinuousOn x (Icc (0 : ℝ) 1) →
        x 0 = 0 →
        (∀ t ∈ Icc (0 : ℝ) 1, x t = 0 + ∫ s in (0 : ℝ)..t, existDynamics (x s) (u s)) →
        existObj x u < ∫ t in (0 : ℝ)..1, Real.arctan (t / 2) := by
  have hcomp : IsCompact existControlSet := by
    have hpi : existControlSet = Set.pi Set.univ fun _ : Fin 1 ↦ Icc (-1 : ℝ) 1 := by
      ext u; simp only [existControlSet, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
        forall_true_left, Fin.forall_fin_one]
    exact hpi ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hconv : Convex ℝ existControlSet := fun _ hu _ hv _ _ ha hb hab ↦
    convex_Icc (-1 : ℝ) 1 hu hv ha hb hab
  have hf_cd : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℝ) ↦ existDynamics p.1 p.2) := by
    have h0 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℝ) ↦ p.2 0) :=
      (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp contDiff_snd
    have h1 := (h0.pow 2).div (contDiff_const.add (h0.pow 2))
      fun p ↦ ne_of_gt (by positivity : (0 : ℝ) < 1 + (p.2 0) ^ 2)
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun i ↦ by fin_cases i <;> [exact h0; exact h1])
  have hL_cd : ContDiff ℝ ⊤
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℝ) ↦ existLagrangian p.1 p.2.1 p.2.2) := by
    have hxf : ContDiff ℝ ⊤ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℝ) ↦ p.2.1) :=
      (contDiff_fst (𝕜 := ℝ)).comp (contDiff_snd (𝕜 := ℝ))
    exact (Real.contDiff_arctan.comp ((EuclideanSpace.proj (1 : Fin 2)).contDiff.comp hxf)).sub
      (((EuclideanSpace.proj (0 : Fin 2)).contDiff.comp hxf).pow 2)
  have hL_bdd : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (u : Fin 1 → ℝ),
      existLagrangian t x u ≤ 1 * (∑ i : Fin 1, (u i) ^ 2) ^ ((2 : ℝ) / 2) + 2 := fun t x u ↦ by
    have harc : Real.arctan (x 1) < 2 :=
      (Real.arctan_lt_pi_div_two (x 1)).trans (by linarith [Real.pi_lt_four])
    have hsum : 0 ≤ (∑ i : Fin 1, (u i) ^ 2) ^ ((2 : ℝ) / 2) :=
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
    simp only [existLagrangian_apply]; linarith [sq_nonneg (x 0)]
  refine ⟨hcomp, hconv, ⟨0, by simp⟩, hf_cd,
    fun x u ↦ (existDynamics_linear_bound x u).trans (by linarith [norm_nonneg x]),
    hL_cd, contDiff_const, fun t x ↦ concaveOn_const _ convex_univ, hL_bdd,
    fun n ↦ ⟨existOscControl_mem n, continuous_existOscTraj n, by simp [existOscTraj],
      fun t _ ↦ existOscTraj_eq_integral n t⟩, ?_, fun u x hu_meas hu_mem hx_cont hx0 hx_eq ↦ ?_⟩
  · have htend : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)).pow 2
    have hsup_tend := (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..1, Real.arctan (t / 2))).sub htend
    simp only [sub_zero] at hsup_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hsup_tend tendsto_const_nhds (fun n ↦ ?_)
      (fun n ↦ ?_)
    · have h0c : Continuous (fun t ↦ existOscTraj n t 0) :=
        (EuclideanSpace.proj (0 : Fin 2)).continuous.comp (continuous_existOscTraj n)
      have hcont : Continuous (fun t ↦ Real.arctan (existOscTraj n t 1) - existOscTraj n t 0 ^ 2) :=
        (Real.continuous_arctan.comp (continuous_id.div_const 2)).sub (h0c.pow 2)
      rw [existObj_apply, ← show
          ∫ t in (0 : ℝ)..1, (Real.arctan (t / 2) - (1 / ((n : ℝ) + 1)) ^ 2) =
            (∫ t in (0 : ℝ)..1, Real.arctan (t / 2)) - (1 / ((n : ℝ) + 1)) ^ 2 by
        rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
          intervalIntegrable_const]; simp]
      refine intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) 0 1) (hcont.intervalIntegrable 0 1)
        fun t ht ↦ ?_
      simp only [existOscTraj_apply_one, existOscTraj_apply_zero, sub_le_sub_iff_left]
      exact sq_le_sq' (by linarith [abs_le.mp (abs_integral_existOscControl_le n ht.1)])
        (le_trans (le_abs_self _) (abs_integral_existOscControl_le n ht.1))
    · rw [existObj_apply]
      have h0c : Continuous (fun t ↦ existOscTraj n t 0) :=
        (EuclideanSpace.proj (0 : Fin 2)).continuous.comp (continuous_existOscTraj n)
      have hcont : Continuous (fun t ↦ Real.arctan (existOscTraj n t 1) - existOscTraj n t 0 ^ 2) :=
        (Real.continuous_arctan.comp (continuous_id.div_const 2)).sub (h0c.pow 2)
      refine intervalIntegral.integral_mono zero_le_one (hcont.intervalIntegrable 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1) fun t ↦ ?_
      simp only [existOscTraj_apply_one]; linarith [sq_nonneg (existOscTraj n t 0)]
  · have hu0_meas : AEStronglyMeasurable (fun s ↦ u s 0) (volume.restrict (Icc (0 : ℝ) 1)) :=
      (continuous_apply (0 : Fin 1)).comp_aestronglyMeasurable hu_meas
    have hu0_int : IntegrableOn (fun s ↦ u s 0) (Icc (0 : ℝ) 1) :=
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono' hu0_meas
        (hu_mem.mono fun _ hs ↦ by rw [Real.norm_eq_abs, abs_le]; exact hs)
    have hu1_meas : AEStronglyMeasurable
        (fun s ↦ (u s 0) ^ 2 / (1 + (u s 0) ^ 2)) (volume.restrict (Icc (0 : ℝ) 1)) :=
      ((continuous_pow 2).div (continuous_const.add (continuous_pow 2))
        fun y : ℝ ↦ ne_of_gt (by positivity : (0 : ℝ) < 1 + y ^ 2)).comp_aestronglyMeasurable
          hu0_meas
    have hu1_int : IntegrableOn (fun s ↦ (u s 0) ^ 2 / (1 + (u s 0) ^ 2)) (Icc (0 : ℝ) 1) :=
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono' hu1_meas
        (Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact (div_le_one (by positivity : 0 < 1 + (u s 0) ^ 2)).mpr (by linarith))
    have hdyn_cont : Continuous (existDynamics (0 : EuclideanSpace ℝ (Fin 2))) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
        (continuous_pi_iff.mpr fun i ↦ by
          fin_cases i; · exact continuous_apply 0
          · exact ((continuous_apply 0).pow 2).div
              (continuous_const.add ((continuous_apply 0).pow 2)) fun v ↦ ne_of_gt (by positivity))
    have hdyn_int : ∀ t ∈ Icc (0 : ℝ) 1,
        IntervalIntegrable (fun s ↦ existDynamics (x s) (u s)) volume 0 t := fun t ht ↦ by
      rw [intervalIntegrable_iff, uIoc_of_le ht.1]
      have hsub : Ioc 0 t ⊆ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
      refine (integrableOn_const (C := (2 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
        (hdyn_cont.comp_aestronglyMeasurable (hu_meas.mono_set hsub)) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hu_mem] with s hs
      have hbd : ‖u s‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
        fin_cases i; exact abs_le.mpr hs
      exact (existDynamics_linear_bound (x s) (u s)).trans (by linarith)
    have hcomp (i : Fin 2) : ∀ t ∈ Icc (0 : ℝ) 1,
        x t i = ∫ s in (0 : ℝ)..t, existDynamics (x s) (u s) i := fun t ht ↦ by
      have h := congrArg (EuclideanSpace.proj i) (hx_eq t ht)
      change x t i = (EuclideanSpace.proj i) (0 + ∫ s in (0 : ℝ)..t, existDynamics (x s) (u s)) at h
      rw [← hx0, map_add, show (EuclideanSpace.proj i) (x 0) = 0 by rw [hx0, map_zero], zero_add,
        ← (EuclideanSpace.proj i).intervalIntegral_comp_comm (hdyn_int t ht)] at h
      simpa [EuclideanSpace.proj] using h
    have hx1_le : ∀ t ∈ Icc (0 : ℝ) 1, x t 1 ≤ t / 2 := fun t ht ↦ by
      rw [hcomp 1 t ht, show t / 2 = ∫ _ in (0 : ℝ)..t, (1 / 2 : ℝ) by simp; ring]
      refine intervalIntegral.integral_mono_ae_restrict ht.1
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mpr hu1_int
          |>.mono_set (uIcc_subset_uIcc_left (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)))
        intervalIntegrable_const ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hu_mem]
        with s hs
      have hsq : (u s 0) ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      simp only [existDynamics_apply_one]; rw [div_le_iff₀ (by positivity)]; linarith
    have hL_le : ∀ t ∈ Icc (0 : ℝ) 1, Real.arctan (x t 1) - (x t 0) ^ 2 ≤ Real.arctan (t / 2) :=
      fun t ht ↦ by have harc := Real.arctan_mono (hx1_le t ht); linarith [sq_nonneg (x t 0)]
    have hL_cont : ContinuousOn (fun t ↦ Real.arctan (x t 1) - (x t 0) ^ 2) (Icc (0 : ℝ) 1) :=
      (Real.continuous_arctan.comp_continuousOn
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn hx_cont)).sub
        (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp_continuousOn hx_cont).pow 2)
    by_cases hex : ∃ c ∈ Icc (0 : ℝ) 1,
        Real.arctan (x c 1) - (x c 0) ^ 2 < Real.arctan (c / 2)
    · rw [existObj_apply]
      exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
        hL_cont (Continuous.continuousOn (by fun_prop))
        (fun t ht ↦ hL_le t (Ioc_subset_Icc_self ht)) hex
    · exfalso
      have heq_all : ∀ t ∈ Icc (0 : ℝ) 1,
          Real.arctan (x t 1) - (x t 0) ^ 2 = Real.arctan (t / 2) := fun t ht ↦
        le_antisymm (hL_le t ht) (not_lt.mp fun hlt ↦ hex ⟨t, ht, hlt⟩)
      have hx0_zero : ∀ t ∈ Icc (0 : ℝ) 1, x t 0 = 0 := fun t ht ↦ by
        have harc := Real.arctan_mono (hx1_le t ht)
        exact sq_eq_zero_iff.mp (by linarith [heq_all t ht, sq_nonneg (x t 0)])
      have hx1_half : x 1 1 = 1 / 2 := by
        have h := heq_all 1 ⟨zero_le_one, le_rfl⟩
        rw [hx0_zero 1 ⟨zero_le_one, le_rfl⟩, zero_pow two_ne_zero, sub_zero] at h
        exact Real.arctan_strictMono.injective h
      have hu0_ae_deriv :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le
          (zero_le_one : (0 : ℝ) ≤ 1)).mpr hu0_int).ae_hasDerivAt_integral
      have hu0_ae_zero : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), u s 0 = 0 := by
        rw [ae_restrict_iff' measurableSet_Icc]
        have hne0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
        have hne1 : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff, measure_singleton]
        filter_upwards [hu0_ae_deriv, hne0, hne1] with s hs_int hs0 hs1 hs_mem
        have hs_oo : s ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hs_mem.1 (Ne.symm hs0), lt_of_le_of_ne hs_mem.2 hs1⟩
        have hderiv_u := hs_int (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs_mem) 0
          (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ⟨le_rfl, zero_le_one⟩)
        have hev : (fun t ↦ ∫ r in (0 : ℝ)..t, u r 0) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioo_mem_nhds hs_oo.1 hs_oo.2] with t ht
          have h0 := hcomp 0 t (Ioo_subset_Icc_self ht)
          simp only [existDynamics_apply_zero] at h0
          rw [← h0, hx0_zero t (Ioo_subset_Icc_self ht)]
        exact hderiv_u.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev)
      have hx1_zero : x 1 1 = 0 := by
        have h1 := hcomp 1 1 ⟨zero_le_one, le_rfl⟩
        simp only [existDynamics_apply_one] at h1
        rw [h1]
        have hae : (fun s ↦ (u s 0) ^ 2 / (1 + (u s 0) ^ 2)) =ᵐ[volume.restrict (Set.uIoc 0 1)]
            fun _ ↦ (0 : ℝ) := by
          rw [uIoc_of_le zero_le_one]
          filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hu0_ae_zero]
            with s hs; simp [hs]
        rw [intervalIntegral.integral_congr_ae_restrict hae, intervalIntegral.integral_zero]
      linarith [hx1_half, hx1_zero]

end ExistContrCounterexample

end Papers.arxiv_2505_18209
