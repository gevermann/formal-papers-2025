module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Hewitt, Giovanni Pantuso, "Production
   Planning Under Demand and Endogenous Supply Uncertainty", arXiv:2506.23780 (v1),
   https://arxiv.org/abs/2506.23780v1, DOI: https://doi.org/10.1287/ijoc.2023.0067. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2506_23780.Model

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Master Problem Reformulation and Relaxed Master Problem

Formalizes the product-separable Master Problem (MP) reformulation of PP-DESUP, the closed-form
inspection solution of the second-stage scenario revenue subproblem, the exact optimal-value
equivalence `v^*_{MP} = v^*_{PP-DESUP}`, the Relaxed Master Problem (RMP), its unboundedness in the
absence of upper bounds on revenue approximations, and the valid product revenue upper bound `M_p`
ensuring a finite bounded-RMP optimum under standard Lean axioms.

## Main declarations

- **Scenario subproblem & inspection solution**: `PPDesup.IsScenarioSubproblemFeasible`,
  `PPDesup.scenarioSubproblemObj`, `PPDesup.optW`, `PPDesup.optO`,
  `PPDesup.scenarioSubproblemFeasible`, `PPDesup.scenarioRev`, `PPDesup.scenarioRev_eq_min_max`,
  `PPDesup.scenarioSubproblemObj_le_scenarioRev`,
  `PPDesup.sSup_scenarioSubproblemObj_eq_scenarioRev`.
- **Master Problem & exact reformulation**: `PPDesup.distExpectedRev`, `PPDesup.expectedRev`,
  `PPDesup.expectedRev_nonneg`, `PPDesup.mpObj`, `PPDesup.mpFeasibleObjSet`, `PPDesup.mpOptVal`,
  `PPDesup.obj_le_mpObj_of_isFeasible`, `PPDesup.isFeasible_liftOfFirstStage`,
  `PPDesup.obj_liftOfFirstStage_eq_mpObj`, `PPDesup.mpOptVal_eq_optVal`.
- **Relaxed Master Problem & bound `M_p`**: `PPDesup.IsRMPFeasible`, `PPDesup.rmpObj`,
  `PPDesup.rmpFeasibleObjSet`, `PPDesup.not_bddAbove_rmpFeasibleObjSet`, `PPDesup.maxInventory`,
  `PPDesup.inventory_le_maxInventory_of_activeDist`, `PPDesup.distRevBound`, `PPDesup.revBound`,
  `PPDesup.expectedRev_le_revBound`, `PPDesup.IsBoundedRMPFeasible`,
  `PPDesup.boundedRMPFeasibleObjSet`, `PPDesup.boundedRMPOptVal`,
  `PPDesup.mpOptVal_le_boundedRMPOptVal`.

## Source correspondence

Corresponds to `preprint.tex` (`arXiv:2506.23780v1`), Section 4.1
(`\label{subsec:mp}`, Equations `\eqref{eq:mpv1}`, `\eqref{eq:spv1}`, and `(3)`) and Section 4.2
(`\label{subsec:rmp}`, Equations `\eqref{eq:rmpv1}` and `\eqref{eq:bnd}`).

## Formalization Notes

None for Sections 4.1–4.2.
-/

public section

namespace Papers.arxiv_2506_23780

open Optimization

namespace PPDesup

section ScenarioSubproblem

variable {P F : Type*} {L : P → F → Type*} {D : P → Type*} {S : ∀ p : P, D p → Type*}
variable (I : PPDesup P F L D S)

/-- Feasibility of second-stage sales `(w_s, o_s)` in the scenario subproblem at `zbar`. -/
def IsScenarioSubproblemFeasible (p : P) (d : D p) (s : S p d) (zbar w_s o_s : ℝ) : Prop :=
  w_s + o_s = zbar ∧ w_s ≤ I.demand p d s ∧ 0 ≤ w_s ∧ 0 ≤ o_s
lemma isScenarioSubproblemFeasible_def (p : P) (d : D p) (s : S p d) (zbar w_s o_s : ℝ) :
    I.IsScenarioSubproblemFeasible p d s zbar w_s o_s =
      (w_s + o_s = zbar ∧ w_s ≤ I.demand p d s ∧ 0 ≤ w_s ∧ 0 ≤ o_s) := by rfl
@[simp, grind =]
lemma isScenarioSubproblemFeasible_iff {p : P} {d : D p} {s : S p d} {zbar w_s o_s : ℝ} :
    I.IsScenarioSubproblemFeasible p d s zbar w_s o_s ↔
      w_s + o_s = zbar ∧ w_s ≤ I.demand p d s ∧ 0 ≤ w_s ∧ 0 ≤ o_s := by rfl

/-- Objective value `P_p w_s + O_p o_s` of the second-stage scenario revenue subproblem. -/
def scenarioSubproblemObj (p : P) (w_s o_s : ℝ) : ℝ :=
  I.price p * w_s + I.discountPrice p * o_s
lemma scenarioSubproblemObj_def (p : P) (w_s o_s : ℝ) :
    I.scenarioSubproblemObj p w_s o_s = I.price p * w_s + I.discountPrice p * o_s := by rfl
@[simp, grind =]
lemma scenarioSubproblemObj_apply (p : P) (w_s o_s : ℝ) :
    I.scenarioSubproblemObj p w_s o_s = I.price p * w_s + I.discountPrice p * o_s := by rfl

/-- Canonical optimal full-price sales `w^*_{pds}(\bar{z}) = \min\{D_{pds}, \bar{z}\}`. -/
noncomputable def optW (p : P) (d : D p) (s : S p d) (zbar : ℝ) : ℝ := min (I.demand p d s) zbar
lemma optW_def (p : P) (d : D p) (s : S p d) (zbar : ℝ) :
    I.optW p d s zbar = min (I.demand p d s) zbar := by rfl
@[simp, grind =]
lemma optW_apply (p : P) (d : D p) (s : S p d) (zbar : ℝ) :
    I.optW p d s zbar = min (I.demand p d s) zbar := by rfl

/-- Canonical optimal discounted excess sales `\bar{z} - \min\{D_{pds}, \bar{z}\}`. -/
noncomputable def optO (p : P) (d : D p) (s : S p d) (zbar : ℝ) : ℝ :=
  zbar - min (I.demand p d s) zbar
lemma optO_def (p : P) (d : D p) (s : S p d) (zbar : ℝ) :
    I.optO p d s zbar = zbar - min (I.demand p d s) zbar := by rfl
@[simp, grind =]
lemma optO_apply (p : P) (d : D p) (s : S p d) (zbar : ℝ) :
    I.optO p d s zbar = zbar - min (I.demand p d s) zbar := by rfl

/-- Excess sales `optO` equal `\max\{\bar{z} - D_{pds}, 0\}`. -/
theorem optO_eq_max (p : P) (d : D p) (s : S p d) (zbar : ℝ) :
    I.optO p d s zbar = max (zbar - I.demand p d s) 0 := by
  rw [optO_apply]; rcases le_total (I.demand p d s) zbar with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
  · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), sub_self]

/-- When `0 ≤ D_{pds}` and `0 ≤ zbar`, `(optW, optO)` is feasible for the scenario subproblem. -/
theorem isScenarioSubproblemFeasible_optW_optO {p : P} {d : D p} {s : S p d} {zbar : ℝ}
    (hDem : 0 ≤ I.demand p d s) (hz : 0 ≤ zbar) :
    I.IsScenarioSubproblemFeasible p d s zbar (I.optW p d s zbar) (I.optO p d s zbar) := by
  rw [isScenarioSubproblemFeasible_iff, optW_apply, optO_apply]
  exact ⟨by ring, min_le_left _ _, le_min hDem hz, sub_nonneg.mpr (min_le_right _ _)⟩

/-- Under `0 ≤ D_{pds}`, the scenario subproblem is feasible at `zbar` iff `0 ≤ zbar`. -/
theorem scenarioSubproblemFeasible {p : P} {d : D p} {s : S p d} {zbar : ℝ}
    (hDem : 0 ≤ I.demand p d s) :
    (∃ w_s o_s : ℝ, I.IsScenarioSubproblemFeasible p d s zbar w_s o_s) ↔ 0 ≤ zbar := by
  refine ⟨fun ⟨w_s, o_s, hFeas⟩ ↦ ?_, fun hz ↦
    ⟨I.optW p d s zbar, I.optO p d s zbar, I.isScenarioSubproblemFeasible_optW_optO hDem hz⟩⟩
  rw [isScenarioSubproblemFeasible_iff] at hFeas
  linarith [hFeas.1, hFeas.2.2.1, hFeas.2.2.2]

/-- Closed-form optimal scenario revenue `Q_{pds}(\bar{z})`. -/
noncomputable def scenarioRev (p : P) (d : D p) (s : S p d) (zbar : ℝ) : ℝ :=
  if I.demand p d s ≤ zbar then
    I.price p * I.demand p d s + I.discountPrice p * (zbar - I.demand p d s)
  else I.price p * zbar
lemma scenarioRev_def (p : P) (d : D p) (s : S p d) (zbar : ℝ) :
    I.scenarioRev p d s zbar =
      if I.demand p d s ≤ zbar then
        I.price p * I.demand p d s + I.discountPrice p * (zbar - I.demand p d s)
      else I.price p * zbar := by rfl
@[simp, grind =]
lemma scenarioRev_apply (p : P) (d : D p) (s : S p d) (zbar : ℝ) :
    I.scenarioRev p d s zbar =
      if I.demand p d s ≤ zbar then
        I.price p * I.demand p d s + I.discountPrice p * (zbar - I.demand p d s)
      else I.price p * zbar := by rfl

/-- Min-max form `P_p \min\{D_{pds}, \bar{z}\} + O_p \max\{\bar{z} - D_{pds}, 0\}` of
`scenarioRev`. -/
theorem scenarioRev_eq_min_max (p : P) (d : D p) (s : S p d) (zbar : ℝ) :
    I.scenarioRev p d s zbar =
      I.price p * min (I.demand p d s) zbar +
        I.discountPrice p * max (zbar - I.demand p d s) 0 := by
  rw [scenarioRev_apply]; split_ifs with h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
  · have hz := le_of_not_ge h
    rw [min_eq_right hz, max_eq_right (sub_nonpos.mpr hz), mul_zero, add_zero]

/-- Evaluating the scenario subproblem objective at `(optW, optO)` yields `scenarioRev`. -/
theorem scenarioSubproblemObj_optW_optO_eq_scenarioRev (p : P) (d : D p) (s : S p d) (zbar : ℝ) :
    I.scenarioSubproblemObj p (I.optW p d s zbar) (I.optO p d s zbar) =
      I.scenarioRev p d s zbar := by
  rw [scenarioSubproblemObj_apply, optW_apply, optO_eq_max, scenarioRev_eq_min_max]

/-- When `O_p ≤ P_p`, every feasible `(w_s, o_s)` has objective at most `scenarioRev p d s zbar`. -/
theorem scenarioSubproblemObj_le_scenarioRev {p : P} {d : D p} {s : S p d}
    {zbar w_s o_s : ℝ} (hFeas : I.IsScenarioSubproblemFeasible p d s zbar w_s o_s)
    (hPrice : I.discountPrice p ≤ I.price p) :
    I.scenarioSubproblemObj p w_s o_s ≤ I.scenarioRev p d s zbar := by
  rw [isScenarioSubproblemFeasible_iff] at hFeas
  have hwMin : w_s ≤ min (I.demand p d s) zbar :=
    le_min hFeas.2.1 (by linarith [hFeas.1, hFeas.2.2.2])
  have hDiff := mul_le_mul_of_nonneg_left hwMin (sub_nonneg.mpr hPrice)
  have hId1 : I.price p * w_s + I.discountPrice p * o_s =
      I.discountPrice p * zbar + (I.price p - I.discountPrice p) * w_s := by rw [← hFeas.1]; ring
  have hId2 : I.price p * min (I.demand p d s) zbar +
      I.discountPrice p * (zbar - min (I.demand p d s) zbar) =
      I.discountPrice p * zbar +
        (I.price p - I.discountPrice p) * min (I.demand p d s) zbar := by ring
  rw [← I.scenarioSubproblemObj_optW_optO_eq_scenarioRev p d s zbar,
    scenarioSubproblemObj_apply, scenarioSubproblemObj_apply, optW_apply, optO_apply]
  linarith [hDiff, hId1, hId2]

/-- Exact LP optimality of `scenarioRev` when `0 ≤ zbar`, `0 ≤ D_{pds}`, and `O_p ≤ P_p`. -/
theorem sSup_scenarioSubproblemObj_eq_scenarioRev {p : P} {d : D p} {s : S p d} {zbar : ℝ}
    (hz : 0 ≤ zbar) (hDem : 0 ≤ I.demand p d s) (hPrice : I.discountPrice p ≤ I.price p) :
    sSup {v : ℝ | ∃ w_s o_s, I.IsScenarioSubproblemFeasible p d s zbar w_s o_s ∧
      v = I.scenarioSubproblemObj p w_s o_s} = I.scenarioRev p d s zbar := by
  have hMem : I.scenarioRev p d s zbar ∈
      {v : ℝ | ∃ w_s o_s, I.IsScenarioSubproblemFeasible p d s zbar w_s o_s ∧
        v = I.scenarioSubproblemObj p w_s o_s} :=
    ⟨I.optW p d s zbar, I.optO p d s zbar, I.isScenarioSubproblemFeasible_optW_optO hDem hz,
      (I.scenarioSubproblemObj_optW_optO_eq_scenarioRev p d s zbar).symm⟩
  have hUb : ∀ v ∈ {v : ℝ | ∃ w_s o_s, I.IsScenarioSubproblemFeasible p d s zbar w_s o_s ∧
      v = I.scenarioSubproblemObj p w_s o_s}, v ≤ I.scenarioRev p d s zbar := by
    rintro _ ⟨w_s, o_s, hFeas, rfl⟩; exact I.scenarioSubproblemObj_le_scenarioRev hFeas hPrice
  exact le_antisymm (csSup_le ⟨_, hMem⟩ hUb) (le_csSup ⟨_, hUb⟩ hMem)

/-- Nonnegativity of `scenarioRev` when prices, demand, and inventory are nonnegative. -/
theorem scenarioRev_nonneg {p : P} {d : D p} {s : S p d} {zbar : ℝ}
    (hP : 0 ≤ I.price p) (hO : 0 ≤ I.discountPrice p)
    (hDem : 0 ≤ I.demand p d s) (hz : 0 ≤ zbar) :
    0 ≤ I.scenarioRev p d s zbar := by
  rw [scenarioRev_eq_min_max]
  exact add_nonneg (mul_nonneg hP (le_min hDem hz)) (mul_nonneg hO (le_max_right _ _))

/-- Zero inventory yields zero scenario revenue whenever demand is nonnegative. -/
theorem scenarioRev_zero {p : P} {d : D p} {s : S p d} (hDem : 0 ≤ I.demand p d s) :
    I.scenarioRev p d s 0 = 0 := by
  rw [scenarioRev_eq_min_max, min_eq_right hDem, zero_sub, max_eq_right (neg_nonpos.mpr hDem)]; ring

/-- Monotonicity of `scenarioRev` with respect to inventory `z` under `0 ≤ P_p` and `0 ≤ O_p`. -/
theorem scenarioRev_mono {p : P} {d : D p} {s : S p d} {z₁ z₂ : ℝ}
    (hP : 0 ≤ I.price p) (hO : 0 ≤ I.discountPrice p) (hz : z₁ ≤ z₂) :
    I.scenarioRev p d s z₁ ≤ I.scenarioRev p d s z₂ := by
  rw [scenarioRev_eq_min_max, scenarioRev_eq_min_max]
  exact add_le_add (mul_le_mul_of_nonneg_left (min_le_min_left _ hz) hP)
    (mul_le_mul_of_nonneg_left (max_le_max_right _ (sub_le_sub_right hz _)) hO)

end ScenarioSubproblem

section MasterProblem

variable {P F : Type*} {L : P → F → Type*} {D : P → Type*} {S : ∀ p : P, D p → Type*}
variable (I : PPDesup P F L D S)

/-- Expected second-stage revenue `Q_{pd}(x)` for product `p` under distribution `d`. -/
noncomputable def distExpectedRev [Fintype F] [∀ p d, Fintype (S p d)]
    (x : P → F → ℝ) (p : P) (d : D p) : ℝ :=
  ∑ s : S p d, I.prob p d s * I.scenarioRev p d s (I.inventory x p d s)
lemma distExpectedRev_def [Fintype F] [∀ p d, Fintype (S p d)]
    (x : P → F → ℝ) (p : P) (d : D p) :
    I.distExpectedRev x p d =
      ∑ s : S p d, I.prob p d s * I.scenarioRev p d s (I.inventory x p d s) := by rfl
@[simp, grind =]
lemma distExpectedRev_apply [Fintype F] [∀ p d, Fintype (S p d)]
    (x : P → F → ℝ) (p : P) (d : D p) :
    I.distExpectedRev x p d =
      ∑ s : S p d, I.prob p d s * I.scenarioRev p d s (I.inventory x p d s) := by rfl

/-- Product expected revenue `Q_p(x, y) = Q_{p, d(y)}(x)` at `d(y) = I.activeDist y p`. -/
noncomputable def expectedRev [Fintype F] [∀ p d, Fintype (S p d)]
    (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (p : P) [Nonempty (D p)] : ℝ :=
  I.distExpectedRev x p (I.activeDist y p)
lemma expectedRev_def [Fintype F] [∀ p d, Fintype (S p d)]
    (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (p : P) [Nonempty (D p)] :
    I.expectedRev x y p = I.distExpectedRev x p (I.activeDist y p) := by rfl
@[simp, grind =]
lemma expectedRev_apply [Fintype F] [∀ p d, Fintype (S p d)]
    (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (p : P) [Nonempty (D p)] :
    I.expectedRev x y p = I.distExpectedRev x p (I.activeDist y p) := by rfl

/-- Under `Regular` and `0 ≤ x p f`, expected product revenue `Q_p(x, y)` is nonnegative. -/
theorem expectedRev_nonneg [Fintype F] [∀ p d, Fintype (S p d)]
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {p : P} [Nonempty (D p)]
    (hReg : I.Regular) (hx : ∀ f : F, 0 ≤ x p f) :
    0 ≤ I.expectedRev x y p := by
  rw [expectedRev_apply, distExpectedRev_apply]
  refine Finset.sum_nonneg fun s _ ↦ mul_nonneg (hReg.prob_nonneg p _ s) ?_
  exact I.scenarioRev_nonneg (le_of_lt (hReg.price_pos p)) (hReg.discountPrice_nonneg p)
    (hReg.demand_nonneg p _ s) (I.inventory_nonneg (fun f ↦ hReg.yield_nonneg p f _ s) hx)

/-- Objective function of the Master Problem (MP): `- ∑_{p, f} C_{pf} x_{pf} + ∑_p Q_p(x, y)`. -/
noncomputable def mpObj [Fintype P] [Fintype F] [∀ p, Nonempty (D p)] [∀ p d, Fintype (S p d)]
    (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) : ℝ :=
  -(∑ p : P, ∑ f : F, I.cost p f * x p f) + ∑ p : P, I.expectedRev x y p
lemma mpObj_def [Fintype P] [Fintype F] [∀ p, Nonempty (D p)] [∀ p d, Fintype (S p d)]
    (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) :
    I.mpObj x y = -(∑ p : P, ∑ f : F, I.cost p f * x p f) + ∑ p : P, I.expectedRev x y p := by rfl
@[simp, grind =]
lemma mpObj_apply [Fintype P] [Fintype F] [∀ p, Nonempty (D p)] [∀ p d, Fintype (S p d)]
    (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) :
    I.mpObj x y = -(∑ p : P, ∑ f : F, I.cost p f * x p f) + ∑ p : P, I.expectedRev x y p := by rfl

private theorem exists_zero_isFirstStageFeasible [Fintype P] [∀ p f, Fintype (L p f)]
    (hCap : ∀ f : F, 0 ≤ I.cap f)
    (hZeroL : ∀ (p : P) (f : F), ∃ l : L p f, I.lower p f l = 0 ∧ I.upper p f l = 0) :
    ∃ y : ∀ p f, L p f → ℝ, I.IsFirstStageFeasible 0 y := by
  classical
  choose l₀ hl₀ using hZeroL
  let y : ∀ p f, L p f → ℝ := fun p f l ↦ if l = l₀ p f then 1 else 0
  exact ⟨y, I.isFirstStageFeasible_iff.mpr ⟨fun f ↦ by simp [hCap f], fun p f ↦ by simp [y],
    fun p f ↦ by simp [y, (hl₀ p f).1, (hl₀ p f).2], fun _ _ ↦ le_rfl, fun _ _ _ ↦ isBinary_ite _⟩⟩

private theorem neg_cost_sum_le [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} (hFeas : I.IsFirstStageFeasible x y) :
    -(∑ p : P, ∑ f : F, I.cost p f * x p f) ≤
      ∑ p : P, ∑ f : F, |I.cost p f| * max (I.cap f) 0 := by
  refine le_trans (neg_le_abs _) (le_trans (Finset.abs_sum_le_sum_abs _ _) ?_)
  refine Finset.sum_le_sum fun p _ ↦ le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun f _ ↦ ?_
  rw [abs_mul, abs_of_nonneg (hFeas.x_nonneg p f)]
  exact mul_le_mul_of_nonneg_left (le_trans (hFeas.x_le_cap p f) (le_max_left _ _)) (abs_nonneg _)

private theorem sum_deltaOfY_mul (y : ∀ p f, L p f → ℝ) (p : P) [Fintype (D p)] [Nonempty (D p)]
    (g : D p → ℝ) :
    ∑ d : D p, I.deltaOfY y p d * g d = g (I.activeDist y p) := by
  rw [Finset.sum_eq_single (I.activeDist y p)]
  · rw [deltaOfY_apply]; split_ifs with hEq
    · exact one_mul _
    · exact False.elim (hEq rfl)
  · intro d _ hne; rw [deltaOfY_apply]; split_ifs with hEq
    · exact False.elim (hne hEq)
    · exact zero_mul _
  · intro hNotMem; exact False.elim (hNotMem (Finset.mem_univ _))

section MPFeasibleSet

variable [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
  [∀ p, Nonempty (D p)] [∀ p d, Fintype (S p d)]

/-- Set of achievable objective values of the Master Problem over first-stage feasible `(x, y)`. -/
def mpFeasibleObjSet : Set ℝ := {v : ℝ | ∃ x y, I.IsFirstStageFeasible x y ∧ v = I.mpObj x y}
lemma mpFeasibleObjSet_def :
    I.mpFeasibleObjSet = {v : ℝ | ∃ x y, I.IsFirstStageFeasible x y ∧ v = I.mpObj x y} := by rfl
@[simp, grind =]
lemma mem_mpFeasibleObjSet_iff {v : ℝ} :
    v ∈ I.mpFeasibleObjSet ↔ ∃ x y, I.IsFirstStageFeasible x y ∧ v = I.mpObj x y := by rfl

/-- Optimal objective value `v^*_{MP} = \sup I.mpFeasibleObjSet` of the Master Problem. -/
noncomputable def mpOptVal : ℝ := sSup I.mpFeasibleObjSet
lemma mpOptVal_def : I.mpOptVal = sSup I.mpFeasibleObjSet := by rfl

/-- Boundedness above of the Master Problem objective set holds unconditionally. -/
theorem bddAbove_mpFeasibleObjSet : BddAbove I.mpFeasibleObjSet := by
  classical
  let Bnd (p : P) (d : D p) (s : S p d) : ℝ := ∑ f : F, |I.yield p f d s| * max (I.cap f) 0
  have hBnd0 (p : P) (d : D p) (s : S p d) : 0 ≤ Bnd p d s :=
    Finset.sum_nonneg fun f _ ↦ mul_nonneg (abs_nonneg _) (le_max_right _ _)
  let RevBnd (p : P) (d : D p) : ℝ :=
    ∑ s : S p d, |I.prob p d s| *
      ((|I.price p| + |I.discountPrice p|) * (|I.demand p d s| + Bnd p d s))
  let yB (p : P) (b : ∀ f : F, L p f → Bool) : ∀ p' f, L p' f → ℝ :=
    fun p' f l ↦ if h : p' = p then (if b f (h ▸ l) then 1 else 0) else 0
  refine ⟨(∑ p : P, ∑ f : F, |I.cost p f| * max (I.cap f) 0) +
      ∑ p : P, ∑ b : (∀ f : F, L p f → Bool), RevBnd p (I.activeDist (yB p b) p), ?_⟩
  rintro _ ⟨x, y, hFeas, rfl⟩
  have hzBound (p : P) (d : D p) (s : S p d) : |I.inventory x p d s| ≤ Bnd p d s := by
    rw [inventory_apply]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun f _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hFeas.x_nonneg p f)]
    exact mul_le_mul_of_nonneg_left (le_trans (hFeas.x_le_cap p f) (le_max_left _ _)) (abs_nonneg _)
  have hDistRev (p : P) (d : D p) : I.distExpectedRev x p d ≤ RevBnd p d := by
    rw [distExpectedRev_apply]
    refine le_trans (le_abs_self _) (le_trans (Finset.abs_sum_le_sum_abs _ _) ?_)
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hz := hzBound p d s
    rw [scenarioRev_apply]; split_ifs with h
    · have hTri : |I.inventory x p d s - I.demand p d s| ≤ |I.demand p d s| + Bnd p d s := by
        have h1 := abs_add_le (I.inventory x p d s) (-I.demand p d s)
        rw [← sub_eq_add_neg, abs_neg] at h1; linarith
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_mul, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hBnd0 p d s))
        (abs_nonneg _)) (mul_le_mul_of_nonneg_left hTri (abs_nonneg _))
    · rw [abs_mul]
      exact mul_le_mul (le_add_of_nonneg_right (abs_nonneg _))
        (le_trans hz (le_add_of_nonneg_left (abs_nonneg _)))
        (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hRev : ∑ p : P, I.expectedRev x y p ≤
      ∑ p : P, ∑ b : (∀ f : F, L p f → Bool), RevBnd p (I.activeDist (yB p b) p) := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    let b0 : ∀ f : F, L p f → Bool := fun f l ↦ decide (y p f l = 1)
    have hActEq : I.activeDist y p = I.activeDist (yB p b0) p := by
      refine I.activeDist_congr fun f l ↦ ?_; dsimp [yB, b0]
      rcases (isBinary_iff _).mp (hFeas.y_binary p f l) with hy | hy <;> simp [hy]
    rw [expectedRev_apply, hActEq]
    exact le_trans (hDistRev p _) (Finset.single_le_sum
      (f := fun b : (∀ f : F, L p f → Bool) ↦ RevBnd p (I.activeDist (yB p b) p))
      (fun b _ ↦ Finset.sum_nonneg fun s _ ↦ mul_nonneg (abs_nonneg _)
        (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
          (add_nonneg (abs_nonneg _) (hBnd0 p _ s)))) (Finset.mem_univ b0))
  rw [mpObj_apply]; exact add_le_add (I.neg_cost_sum_le hFeas) hRev

/-- Under `Regular`, `0` belongs to `I.mpFeasibleObjSet` via the zero-production solution. -/
theorem zero_mem_mpFeasibleObjSet (hReg : I.Regular) : (0 : ℝ) ∈ I.mpFeasibleObjSet := by
  obtain ⟨y₀, hy₀⟩ := I.exists_zero_isFirstStageFeasible hReg.cap_nonneg hReg.zero_level
  refine ⟨0, y₀, hy₀, ?_⟩
  have hZeroRev (p : P) : I.expectedRev 0 y₀ p = 0 := by
    rw [expectedRev_apply, distExpectedRev_apply]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hInv : I.inventory 0 p (I.activeDist y₀ p) s = 0 := by simp [inventory_apply]
    rw [hInv, I.scenarioRev_zero (hReg.demand_nonneg p _ s), mul_zero]
  rw [mpObj_apply]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero, zero_add, hZeroRev]

/-- Under `Regular`, the Master Problem feasible objective set is nonempty. -/
theorem nonempty_mpFeasibleObjSet (hReg : I.Regular) : I.mpFeasibleObjSet.Nonempty :=
  ⟨0, I.zero_mem_mpFeasibleObjSet hReg⟩

end MPFeasibleSet

/-- Under `Regular`, every PP-DESUP feasible solution satisfies `I.obj x δ w o ≤ I.mpObj x y`. -/
theorem obj_le_mpObj_of_isFeasible [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p, Fintype (D p)] [∀ p, Nonempty (D p)] [∀ p d, Fintype (S p d)]
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {δ : ∀ p, D p → ℝ}
    {z w o : ∀ p (d : D p), S p d → ℝ}
    (hReg : I.Regular) (hFeas : I.IsFeasible x y δ z w o) :
    I.obj x δ w o ≤ I.mpObj x y := by
  rw [obj_apply, mpObj_apply]
  refine add_le_add le_rfl (Finset.sum_le_sum fun p _ ↦ ?_)
  have hDelta (d : D p) : δ p d = I.deltaOfY y p d :=
    I.delta_eq_deltaOfY (hReg.level_bijective p)
      (hFeas.isFirstStageFeasible.level_sum_eq_one p) (hFeas.isFirstStageFeasible.y_binary p)
      (hFeas.delta_sum_eq_one p) (hFeas.delta_binary p) (hFeas.level_card_delta_le p) d
  simp_rw [hDelta]
  rw [I.sum_deltaOfY_mul y p, expectedRev_apply, distExpectedRev_apply]
  refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hReg.prob_nonneg p _ s)
  have hSubFeas : I.IsScenarioSubproblemFeasible p (I.activeDist y p) s
      (I.inventory x p (I.activeDist y p) s)
      (w p (I.activeDist y p) s) (o p (I.activeDist y p) s) := by
    rw [isScenarioSubproblemFeasible_iff, ← hFeas.z_eq_inventory p (I.activeDist y p) s]
    exact ⟨hFeas.w_add_o_eq_z p _ s, hFeas.w_le_demand p _ s,
      hFeas.w_nonneg p _ s, hFeas.o_nonneg p _ s⟩
  rw [← scenarioSubproblemObj_apply]
  exact I.scenarioSubproblemObj_le_scenarioRev hSubFeas (le_of_lt (hReg.discountPrice_lt_price p))

/-- Under `Regular`, any first-stage feasible `(x, y)` lifts via `deltaOfY`, `inventory`, and
`(optW, optO)` to a full PP-DESUP feasible solution. -/
theorem isFeasible_liftOfFirstStage [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p, Fintype (D p)] [∀ p, Nonempty (D p)] [∀ p d, Fintype (S p d)]
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ}
    (hReg : I.Regular) (hFeas : I.IsFirstStageFeasible x y) :
    I.IsFeasible x y (I.deltaOfY y) (I.inventory x)
      (fun p d s ↦ I.optW p d s (I.inventory x p d s))
      (fun p d s ↦ I.optO p d s (I.inventory x p d s)) := by
  rw [I.isFeasible_iff_firstStage]
  have hz (p : P) (d : D p) (s : S p d) : 0 ≤ I.inventory x p d s :=
    I.inventory_nonneg (fun f ↦ hReg.yield_nonneg p f d s) (hFeas.x_nonneg p)
  have hSub (p : P) (d : D p) (s : S p d) := I.isScenarioSubproblemFeasible_iff.mp
    (I.isScenarioSubproblemFeasible_optW_optO (hReg.demand_nonneg p d s) (hz p d s))
  exact ⟨hFeas, fun p ↦ I.sum_deltaOfY_eq_one y,
    fun p d ↦ I.card_mul_deltaOfY_le_sum_y (hReg.level_bijective p)
      (hFeas.level_sum_eq_one p) (hFeas.y_binary p) d,
    fun _ _ _ ↦ rfl, fun p d s ↦ (hSub p d s).2.1, fun p d s ↦ (hSub p d s).1,
    fun p d ↦ I.isBinary_deltaOfY y p d,
    fun p d s ↦ ⟨hz p d s, (hSub p d s).2.2.1, (hSub p d s).2.2.2⟩⟩

/-- Objective equality `I.obj = I.mpObj` on the canonical lift of `(x, y)`. -/
theorem obj_liftOfFirstStage_eq_mpObj [Fintype P] [Fintype F]
    [∀ p, Fintype (D p)] [∀ p, Nonempty (D p)] [∀ p d, Fintype (S p d)]
    (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) :
    I.obj x (I.deltaOfY y)
      (fun p d s ↦ I.optW p d s (I.inventory x p d s))
      (fun p d s ↦ I.optO p d s (I.inventory x p d s)) = I.mpObj x y := by
  rw [obj_apply, mpObj_apply]; congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [I.sum_deltaOfY_mul y p, expectedRev_apply, distExpectedRev_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← scenarioSubproblemObj_apply, I.scenarioSubproblemObj_optW_optO_eq_scenarioRev]

/-- Exact reformulation theorem (`v^*_{MP} = v^*_{PP-DESUP}`) under `Regular`. -/
theorem mpOptVal_eq_optVal [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p, Fintype (D p)] [∀ p, Nonempty (D p)] [∀ p d, Fintype (S p d)]
    (hReg : I.Regular) : I.mpOptVal = I.optVal := by
  rw [mpOptVal_def]; refine le_antisymm ?_ ?_
  · refine csSup_le (I.nonempty_mpFeasibleObjSet hReg) ?_
    rintro _ ⟨x, y, hFeas, rfl⟩; rw [← I.obj_liftOfFirstStage_eq_mpObj x y]
    exact I.obj_le_optVal (I.isFeasible_liftOfFirstStage hReg hFeas)
  · refine I.optVal_le_of_forall ⟨0, zero_mem_feasibleObjSet hReg.cap_nonneg
      hReg.demand_nonneg hReg.zero_level hReg.level_bijective⟩ fun x y δ z w o hFeas ↦ ?_
    exact le_trans (I.obj_le_mpObj_of_isFeasible hReg hFeas)
      (le_csSup I.bddAbove_mpFeasibleObjSet ⟨x, y, hFeas.isFirstStageFeasible, rfl⟩)

end MasterProblem

section RelaxedMasterProblem

variable {P F : Type*} {L : P → F → Type*} {D : P → Type*} {S : ∀ p : P, D p → Type*}
variable (I : PPDesup P F L D S)

/-- Feasibility of `(x, y, μ)` in the Relaxed Master Problem: first-stage feasibility and
`0 ≤ μ p`. -/
def IsRMPFeasible [Fintype P] [∀ p f, Fintype (L p f)]
    (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (μ : P → ℝ) : Prop :=
  I.IsFirstStageFeasible x y ∧ ∀ p : P, 0 ≤ μ p
lemma isRMPFeasible_def [Fintype P] [∀ p f, Fintype (L p f)]
    (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (μ : P → ℝ) :
    I.IsRMPFeasible x y μ = (I.IsFirstStageFeasible x y ∧ ∀ p : P, 0 ≤ μ p) := by rfl
@[simp, grind =]
lemma isRMPFeasible_iff [Fintype P] [∀ p f, Fintype (L p f)]
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ} :
    I.IsRMPFeasible x y μ ↔ I.IsFirstStageFeasible x y ∧ ∀ p : P, 0 ≤ μ p := by rfl

/-- Complete recourse of RMP: under `Regular`, every RMP-feasible solution lifts to PP-DESUP. -/
theorem IsRMPFeasible.exists_isFeasible [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p, Fintype (D p)] [∀ p, Nonempty (D p)] [∀ p d, Fintype (S p d)]
    {I : PPDesup P F L D S} {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ}
    (hRMP : I.IsRMPFeasible x y μ) (hReg : I.Regular) :
    ∃ δ z w o, I.IsFeasible x y δ z w o :=
  ⟨_, _, _, _, I.isFeasible_liftOfFirstStage hReg hRMP.1⟩

/-- Objective function of the Relaxed Master Problem (RMP): `- ∑_{p, f} C_{pf} x_{pf} + ∑_p μ_p`. -/
def rmpObj [Fintype P] [Fintype F] (x : P → F → ℝ) (μ : P → ℝ) : ℝ :=
  -(∑ p : P, ∑ f : F, I.cost p f * x p f) + ∑ p : P, μ p
lemma rmpObj_def [Fintype P] [Fintype F] (x : P → F → ℝ) (μ : P → ℝ) :
    I.rmpObj x μ = -(∑ p : P, ∑ f : F, I.cost p f * x p f) + ∑ p : P, μ p := by rfl
@[simp, grind =]
lemma rmpObj_apply [Fintype P] [Fintype F] (x : P → F → ℝ) (μ : P → ℝ) :
    I.rmpObj x μ = -(∑ p : P, ∑ f : F, I.cost p f * x p f) + ∑ p : P, μ p := by rfl

/-- Set of achievable objective values of the (unbounded) Relaxed Master Problem. -/
def rmpFeasibleObjSet [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)] : Set ℝ :=
  {v : ℝ | ∃ x y μ, I.IsRMPFeasible x y μ ∧ v = I.rmpObj x μ}
lemma rmpFeasibleObjSet_def [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)] :
    I.rmpFeasibleObjSet = {v : ℝ | ∃ x y μ, I.IsRMPFeasible x y μ ∧ v = I.rmpObj x μ} := by rfl
@[simp, grind =]
lemma mem_rmpFeasibleObjSet_iff [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)] {v : ℝ} :
    v ∈ I.rmpFeasibleObjSet ↔ ∃ x y μ, I.IsRMPFeasible x y μ ∧ v = I.rmpObj x μ := by rfl

/-- Under `Regular`, `μ_p := Q_p(x, y)` lifts any first-stage feasible `(x, y)` to RMP. -/
theorem isRMPFeasible_expectedRev [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p, Nonempty (D p)] [∀ p d, Fintype (S p d)]
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ}
    (hReg : I.Regular) (hFeas : I.IsFirstStageFeasible x y) :
    I.IsRMPFeasible x y (fun p ↦ I.expectedRev x y p) :=
  ⟨hFeas, fun p ↦ I.expectedRev_nonneg hReg (hFeas.x_nonneg p)⟩

/-- Evaluating `rmpObj` at `μ_p := Q_p(x, y)` recovers `mpObj x y`. -/
theorem rmpObj_expectedRev_eq_mpObj [Fintype P] [Fintype F] [∀ p, Nonempty (D p)]
    [∀ p d, Fintype (S p d)] (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) :
    I.rmpObj x (fun p ↦ I.expectedRev x y p) = I.mpObj x y := by rw [rmpObj_apply, mpObj_apply]

/-- Relaxation dominance: under `Regular`, `I.mpFeasibleObjSet ⊆ I.rmpFeasibleObjSet`. -/
theorem mpFeasibleObjSet_subset_rmpFeasibleObjSet [Fintype P] [Fintype F]
    [∀ p f, Fintype (L p f)] [∀ p, Nonempty (D p)] [∀ p d, Fintype (S p d)] (hReg : I.Regular) :
    I.mpFeasibleObjSet ⊆ I.rmpFeasibleObjSet := by
  rintro _ ⟨x, y, hFeas, rfl⟩
  exact ⟨x, y, fun p ↦ I.expectedRev x y p, I.isRMPFeasible_expectedRev hReg hFeas,
    (I.rmpObj_expectedRev_eq_mpObj x y).symm⟩

/-- Without upper bounds on `μ_p`, `I.rmpFeasibleObjSet` is not bounded above when `Nonempty P`. -/
theorem not_bddAbove_rmpFeasibleObjSet [Fintype P] [Nonempty P] [Fintype F]
    [∀ p f, Fintype (L p f)] [∀ p d, Fintype (S p d)] (hReg : I.Regular) :
    ¬ BddAbove I.rmpFeasibleObjSet := by
  classical
  rintro ⟨B, hB⟩
  obtain ⟨p₀⟩ := ‹Nonempty P›
  obtain ⟨y₀, hy₀⟩ := I.exists_zero_isFirstStageFeasible hReg.cap_nonneg hReg.zero_level
  let μ : P → ℝ := fun p ↦ if p = p₀ then max B 0 + 1 else 0
  have hμ (p : P) : 0 ≤ μ p := by
    dsimp [μ]; split_ifs
    · linarith [le_max_right B 0]
    · exact le_rfl
  have hMem : I.rmpObj 0 μ ∈ I.rmpFeasibleObjSet := ⟨0, y₀, μ, ⟨hy₀, hμ⟩, rfl⟩
  have hVal : I.rmpObj 0 μ = max B 0 + 1 := by simp [rmpObj_apply, μ]
  linarith [hVal ▸ hB hMem, le_max_left B 0]

/-- Scenario inventory upper bound `\bar{Z}_{pds} = ∑ f, Y_{pfds} \min\{B_f, U_{p,f,l(p,f,d)}\}`. -/
noncomputable def maxInventory [Fintype F] (p : P) (d : D p) (s : S p d) : ℝ :=
  ∑ f : F, I.yield p f d s * min (I.cap f) (I.upper p f (I.levelOf p f d))
lemma maxInventory_def [Fintype F] (p : P) (d : D p) (s : S p d) :
    I.maxInventory p d s =
      ∑ f : F, I.yield p f d s * min (I.cap f) (I.upper p f (I.levelOf p f d)) := by rfl
@[simp, grind =]
lemma maxInventory_apply [Fintype F] (p : P) (d : D p) (s : S p d) :
    I.maxInventory p d s =
      ∑ f : F, I.yield p f d s * min (I.cap f) (I.upper p f (I.levelOf p f d)) := by rfl

/-- At `d = I.activeDist y p`, first-stage feasibility implies
`x_{pf} ≤ \min\{B_f, U_{p,f,l(p,f,d)}\}`. -/
theorem x_le_min_cap_upper_of_activeDist [Fintype P] [∀ p f, Fintype (L p f)]
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {p : P} [Nonempty (D p)]
    (hBij : Function.Bijective (fun (d : D p) (f : F) ↦ I.levelOf p f d))
    (hFeas : I.IsFirstStageFeasible x y) (f : F) :
    x p f ≤ min (I.cap f) (I.upper p f (I.levelOf p f (I.activeDist y p))) := by
  have hlOne := I.levelOf_activeDist_eq_one hBij (hFeas.level_sum_eq_one p) (hFeas.y_binary p) f
  have hUp := sum_mul_eq_of_eq_one_of_sum_eq_one_of_isBinary (I.upper p f)
    (hFeas.level_sum_eq_one p f) (hFeas.y_binary p f) hlOne
  exact le_min (hFeas.x_le_cap p f) (hUp ▸ hFeas.x_le_upper p f)

/-- At `d = I.activeDist y p` with `0 ≤ yield`, `I.inventory x p d s ≤ I.maxInventory p d s`. -/
theorem inventory_le_maxInventory_of_activeDist [Fintype P] [Fintype F]
    [∀ p f, Fintype (L p f)] {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ}
    {p : P} [Nonempty (D p)] {d : D p} {s : S p d}
    (hBij : Function.Bijective (fun (d' : D p) (f : F) ↦ I.levelOf p f d'))
    (hFeas : I.IsFirstStageFeasible x y) (hd : d = I.activeDist y p)
    (hYield : ∀ f : F, 0 ≤ I.yield p f d s) :
    I.inventory x p d s ≤ I.maxInventory p d s := by
  subst hd; rw [inventory_apply, maxInventory_apply]
  exact Finset.sum_le_sum fun f _ ↦
    mul_le_mul_of_nonneg_left (I.x_le_min_cap_upper_of_activeDist hBij hFeas f) (hYield f)

/-- Distribution-specific expected revenue upper bound evaluated at `\bar{Z}_{pds}`. -/
noncomputable def distRevBound [Fintype F] [∀ p d, Fintype (S p d)] (p : P) (d : D p) : ℝ :=
  ∑ s : S p d, I.prob p d s *
    (I.price p * min (I.demand p d s) (I.maxInventory p d s) +
      I.discountPrice p * max (I.maxInventory p d s - I.demand p d s) 0)
lemma distRevBound_def [Fintype F] [∀ p d, Fintype (S p d)] (p : P) (d : D p) :
    I.distRevBound p d =
      ∑ s : S p d, I.prob p d s *
        (I.price p * min (I.demand p d s) (I.maxInventory p d s) +
          I.discountPrice p * max (I.maxInventory p d s - I.demand p d s) 0) := by rfl
@[simp, grind =]
lemma distRevBound_apply [Fintype F] [∀ p d, Fintype (S p d)] (p : P) (d : D p) :
    I.distRevBound p d =
      ∑ s : S p d, I.prob p d s *
        (I.price p * min (I.demand p d s) (I.maxInventory p d s) +
          I.discountPrice p * max (I.maxInventory p d s - I.demand p d s) 0) := by rfl

/-- `distRevBound p d` equals `∑ s, \pi_{sd} Q_{pds}(\bar{Z}_{pds})`. -/
theorem distRevBound_eq_sum_scenarioRev [Fintype F] [∀ p d, Fintype (S p d)]
    (p : P) (d : D p) :
    I.distRevBound p d =
      ∑ s : S p d, I.prob p d s * I.scenarioRev p d s (I.maxInventory p d s) := by
  rw [distRevBound_apply]; exact Finset.sum_congr rfl fun s _ ↦ by rw [I.scenarioRev_eq_min_max]

/-- Valid product expected revenue upper bound `M_p = \max_{d ∈ D_p} distRevBound p d`. -/
noncomputable def revBound [Fintype F] [∀ p d, Fintype (S p d)]
    (p : P) [Fintype (D p)] [Nonempty (D p)] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun d : D p ↦ I.distRevBound p d)
lemma revBound_def [Fintype F] [∀ p d, Fintype (S p d)]
    (p : P) [Fintype (D p)] [Nonempty (D p)] :
    I.revBound p = Finset.univ.sup' Finset.univ_nonempty (fun d : D p ↦ I.distRevBound p d) := by
  rfl
@[simp, grind =]
lemma revBound_apply [Fintype F] [∀ p d, Fintype (S p d)]
    (p : P) [Fintype (D p)] [Nonempty (D p)] :
    I.revBound p = Finset.univ.sup' Finset.univ_nonempty (fun d : D p ↦ I.distRevBound p d) := by
  rfl

/-- Every distribution `d ∈ D_p` satisfies `distRevBound p d ≤ revBound p`. -/
theorem distRevBound_le_revBound [Fintype F] [∀ p d, Fintype (S p d)]
    (p : P) [Fintype (D p)] [Nonempty (D p)] (d : D p) :
    I.distRevBound p d ≤ I.revBound p := by
  rw [revBound_apply]; exact Finset.le_sup' (fun d' : D p ↦ I.distRevBound p d') (Finset.mem_univ d)

/-- Under `Regular`, `0 ≤ I.revBound p` for every product `p`. -/
theorem revBound_nonneg [Fintype F] [∀ p d, Fintype (S p d)]
    (p : P) [Fintype (D p)] [Nonempty (D p)] (hReg : I.Regular) : 0 ≤ I.revBound p := by
  choose l₀ hl₀ using hReg.zero_level p
  obtain ⟨d₀, hd₀⟩ := (hReg.level_bijective p).surjective l₀
  have hMaxZero (s : S p d₀) : I.maxInventory p d₀ s = 0 := by
    rw [maxInventory_apply]; refine Finset.sum_eq_zero fun f _ ↦ ?_
    have hEq : I.levelOf p f d₀ = l₀ f := congrFun hd₀ f
    rw [hEq, (hl₀ f).2, min_eq_right (hReg.cap_nonneg f), mul_zero]
  have hDistZero : I.distRevBound p d₀ = 0 := by
    rw [distRevBound_eq_sum_scenarioRev]; refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [hMaxZero s, I.scenarioRev_zero (hReg.demand_nonneg p d₀ s), mul_zero]
  exact hDistZero ▸ I.distRevBound_le_revBound p d₀

/-- Validity of `M_p`: under `Regular`, first-stage feasibility implies `Q_p(x, y) ≤ M_p`. -/
theorem expectedRev_le_revBound [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p d, Fintype (S p d)] {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ}
    {p : P} [Fintype (D p)] [Nonempty (D p)]
    (hReg : I.Regular) (hFeas : I.IsFirstStageFeasible x y) :
    I.expectedRev x y p ≤ I.revBound p := by
  let d := I.activeDist y p
  refine le_trans ?_ (I.distRevBound_le_revBound p d)
  rw [expectedRev_apply, distExpectedRev_apply, distRevBound_eq_sum_scenarioRev]
  refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hReg.prob_nonneg p d s)
  exact I.scenarioRev_mono (le_of_lt (hReg.price_pos p)) (hReg.discountPrice_nonneg p)
    (I.inventory_le_maxInventory_of_activeDist (hReg.level_bijective p) hFeas rfl
      (fun f ↦ hReg.yield_nonneg p f d s))

section BoundedRMP

variable [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
  [∀ p, Fintype (D p)] [∀ p, Nonempty (D p)] [∀ p d, Fintype (S p d)]

/-- Feasibility of `(x, y, μ)` in the bounded Relaxed Master Problem (`0 ≤ μ_p ≤ M_p`). -/
def IsBoundedRMPFeasible (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (μ : P → ℝ) : Prop :=
  I.IsRMPFeasible x y μ ∧ ∀ p : P, μ p ≤ I.revBound p
lemma isBoundedRMPFeasible_def (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (μ : P → ℝ) :
    I.IsBoundedRMPFeasible x y μ = (I.IsRMPFeasible x y μ ∧ ∀ p : P, μ p ≤ I.revBound p) := by rfl
@[simp, grind =]
lemma isBoundedRMPFeasible_iff {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {μ : P → ℝ} :
    I.IsBoundedRMPFeasible x y μ ↔ I.IsRMPFeasible x y μ ∧ ∀ p : P, μ p ≤ I.revBound p := by rfl

/-- Set of achievable objective values of the bounded Relaxed Master Problem. -/
def boundedRMPFeasibleObjSet : Set ℝ :=
  {v : ℝ | ∃ x y μ, I.IsBoundedRMPFeasible x y μ ∧ v = I.rmpObj x μ}
lemma boundedRMPFeasibleObjSet_def :
    I.boundedRMPFeasibleObjSet =
      {v : ℝ | ∃ x y μ, I.IsBoundedRMPFeasible x y μ ∧ v = I.rmpObj x μ} := by rfl
@[simp, grind =]
lemma mem_boundedRMPFeasibleObjSet_iff {v : ℝ} :
    v ∈ I.boundedRMPFeasibleObjSet ↔ ∃ x y μ, I.IsBoundedRMPFeasible x y μ ∧ v = I.rmpObj x μ := by
  rfl

/-- Optimal objective value `v^*_{RMP,bnd} = \sup I.boundedRMPFeasibleObjSet`. -/
noncomputable def boundedRMPOptVal : ℝ := sSup I.boundedRMPFeasibleObjSet
lemma boundedRMPOptVal_def : I.boundedRMPOptVal = sSup I.boundedRMPFeasibleObjSet := by rfl

/-- Under `Regular`, `(x, y, fun p ↦ Q_p(x, y))` is feasible for the bounded RMP. -/
theorem isBoundedRMPFeasible_expectedRev {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ}
    (hReg : I.Regular) (hFeas : I.IsFirstStageFeasible x y) :
    I.IsBoundedRMPFeasible x y (fun p ↦ I.expectedRev x y p) :=
  ⟨I.isRMPFeasible_expectedRev hReg hFeas, fun _ ↦ I.expectedRev_le_revBound hReg hFeas⟩

/-- Under `Regular`, `I.mpFeasibleObjSet ⊆ I.boundedRMPFeasibleObjSet`. -/
theorem mpFeasibleObjSet_subset_boundedRMPFeasibleObjSet (hReg : I.Regular) :
    I.mpFeasibleObjSet ⊆ I.boundedRMPFeasibleObjSet := by
  rintro _ ⟨x, y, hFeas, rfl⟩
  exact ⟨x, y, fun p ↦ I.expectedRev x y p,
    I.isBoundedRMPFeasible_expectedRev hReg hFeas, (I.rmpObj_expectedRev_eq_mpObj x y).symm⟩

/-- Adding `μ_p ≤ M_p` guarantees boundedness above of the bounded RMP objective set. -/
theorem bddAbove_boundedRMPFeasibleObjSet : BddAbove I.boundedRMPFeasibleObjSet := by
  refine ⟨(∑ p : P, ∑ f : F, |I.cost p f| * max (I.cap f) 0) + ∑ p : P, I.revBound p, ?_⟩
  rintro _ ⟨x, y, μ, ⟨⟨hFeas, _⟩, hUb⟩, rfl⟩
  rw [rmpObj_apply]
  exact add_le_add (I.neg_cost_sum_le hFeas) (Finset.sum_le_sum fun p _ ↦ hUb p)

/-- Under `Regular`, the bounded Relaxed Master Problem objective set is nonempty. -/
theorem nonempty_boundedRMPFeasibleObjSet (hReg : I.Regular) :
    I.boundedRMPFeasibleObjSet.Nonempty :=
  (I.nonempty_mpFeasibleObjSet hReg).mono (I.mpFeasibleObjSet_subset_boundedRMPFeasibleObjSet hReg)

/-- Relaxation inequality `v^*_{MP} ≤ v^*_{RMP,bnd}` under `Regular`. -/
theorem mpOptVal_le_boundedRMPOptVal (hReg : I.Regular) : I.mpOptVal ≤ I.boundedRMPOptVal := by
  rw [mpOptVal_def, boundedRMPOptVal_def]
  exact csSup_le_csSup I.bddAbove_boundedRMPFeasibleObjSet (I.nonempty_mpFeasibleObjSet hReg)
    (I.mpFeasibleObjSet_subset_boundedRMPFeasibleObjSet hReg)

/-- Under `Regular`, `v^*_{PP-DESUP} ≤ v^*_{RMP,bnd} ≤ ∑_{p ∈ P} M_p`. -/
theorem optVal_le_boundedRMPOptVal_le_sum_revBound (hReg : I.Regular) :
    I.optVal ≤ I.boundedRMPOptVal ∧ I.boundedRMPOptVal ≤ ∑ p : P, I.revBound p := by
  refine ⟨by rw [← I.mpOptVal_eq_optVal hReg]; exact I.mpOptVal_le_boundedRMPOptVal hReg, ?_⟩
  rw [boundedRMPOptVal_def]
  refine csSup_le (I.nonempty_boundedRMPFeasibleObjSet hReg) ?_
  rintro _ ⟨x, y, μ, ⟨⟨hFeas, _⟩, hUb⟩, rfl⟩; rw [rmpObj_apply]
  have hCost0 : 0 ≤ ∑ p : P, ∑ f : F, I.cost p f * x p f :=
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun f _ ↦
      mul_nonneg (le_of_lt (hReg.cost_pos p f)) (hFeas.x_nonneg p f)
  linarith [Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ hUb p]

end BoundedRMP

end RelaxedMasterProblem

end PPDesup

section Fig1MasterCheck

/-- On `fig1Example`, the Master Problem optimal value equals `fig1Example.optVal`. -/
theorem mpOptVal_fig1Example_eq_optVal : fig1Example.mpOptVal = fig1Example.optVal :=
  fig1Example.mpOptVal_eq_optVal regular_fig1Example

/-- On `fig1Example`, the product revenue upper bound `M_0` is strictly positive. -/
theorem revBound_fig1Example_pos : 0 < fig1Example.revBound 0 := by
  have hPos : 0 < fig1Example.distRevBound 0 (1, 1) := by
    rw [fig1Example.distRevBound_apply, Fin.sum_univ_two]
    simp only [PPDesup.maxInventory_apply, Fin.sum_univ_two,
      fig1Example_prob, fig1Example_price, fig1Example_discountPrice,
      fig1Example_demand, fig1Example_yield, fig1Example_cap, fig1Example_upper,
      fig1Example_levelOf]
    norm_num
  exact lt_of_lt_of_le hPos (fig1Example.distRevBound_le_revBound 0 (1, 1))

end Fig1MasterCheck

end Papers.arxiv_2506_23780
