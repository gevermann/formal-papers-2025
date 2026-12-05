module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mordechay Buzaglo, Nicolò Pollini,
   "First-order equivalent static loads for dynamic response structural optimization",
   arXiv:2508.07222v1, https://arxiv.org/abs/2508.07222v1, DOI:
   https://doi.org/10.1016/j.compstruc.2025.108071. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.MFCQ

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Active-Set Lagrangian Calculus and KKT Necessity for Nonlinear Programs

Active-set Lagrangian differentiation rules and Karush–Kuhn–Tucker (KKT) multiplier existence and
uniqueness theorems for `Optimization.NonlinearProgram` instances whose inequality constraints are
continuous everywhere and smooth only on the active index set `P.activeSet x`, supporting Section 4
of Mordechay Buzaglo and Nicolò Pollini, *First-order equivalent static loads for dynamic response
structural optimization* (`arXiv:2508.07222v1`, `manuscript.tex`).

## Main declarations

- **Active-set Lagrangian calculus (`Papers.arxiv_2508_07222.NonlinearProgram`)**:
  `fderiv_lagrangian_of_or_zero`, `hasFDerivAt_lagrangian_of_active`,
  `fderiv_lagrangian_of_active`, `isKKTPoint_iff_fderiv_lagrangian_of_active`,
  `hasGradientAt_lagrangian_of_active`, `gradient_lagrangian_of_active`,
  `isKKTPoint_iff_gradient_lagrangian_of_active`.
- **Active-set KKT necessity under LICQ and MFCQ (`Papers.arxiv_2508_07222.NonlinearProgram`)**:
  `exists_isKKTPoint_of_isLocalMinOn_active_hasLICQ`,
  `existsUnique_isKKTPoint_of_isLocalMinOn_active_hasLICQ`,
  `exists_isKKTPoint_of_isLocalMinOn_active_contDiffAt_hasLICQ`,
  `existsUnique_isKKTPoint_of_isLocalMinOn_active_contDiffAt_hasLICQ`,
  `exists_isKKTPoint_of_isLocalMinOn_active_hasMFCQ`,
  `exists_isKKTPoint_of_isLocalMinOn_active_contDiffAt_hasMFCQ`.

## Source correspondence

Anchored to Section 4 of
`manuscript.tex` (`arXiv:2508.07222v1`):

- `\label{eq:KKT_stat_cond_def}`,
  `\label{eq:KKT_comp_cond_def}`:
  `NonlinearProgram.gradient_lagrangian_of_active`,
  `NonlinearProgram.isKKTPoint_iff_gradient_lagrangian_of_active`,
  `NonlinearProgram.existsUnique_isKKTPoint_of_isLocalMinOn_active_contDiffAt_hasLICQ`.
-/

public section

namespace Papers.arxiv_2508_07222

open Optimization Filter Matrix Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace NonlinearProgram

section ActiveLagrangianFDeriv
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

private lemma hasFDerivAt_lagrangian_of_or_zero (P : NonlinearProgram E ιEq ιIneq)
    {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ} {f' : StrongDual ℝ E}
    {h' : ιEq → StrongDual ℝ E} {g' : ιIneq → StrongDual ℝ E}
    (hf : HasFDerivAt P.obj f' x) (hEq : ∀ i, HasFDerivAt (P.eqCon i) (h' i) x)
    (hIneq : ∀ j, HasFDerivAt (P.ineqCon j) (g' j) x ∨ lam j = 0) :
    HasFDerivAt (fun y ↦ P.lagrangian y μ lam)
      (f' - (∑ i, μ i • h' i) - (∑ j, lam j • g' j)) x := by
  rw [P.lagrangian_def]
  refine (hf.fun_sub (HasFDerivAt.fun_sum fun i _ ↦ (hEq i).const_mul (μ i))).fun_sub
    (HasFDerivAt.fun_sum fun j _ ↦ ?_)
  rcases hIneq j with hj | hj0
  · exact hj.const_mul (lam j)
  · rw [hj0, zero_smul]; simpa only [zero_mul] using hasFDerivAt_const (0 : ℝ) x

/-- Fréchet derivative of the Lagrangian when each inequality constraint is either differentiable
at `x` or carries a zero multiplier `lam j = 0`. -/
theorem fderiv_lagrangian_of_or_zero (P : NonlinearProgram E ιEq ιIneq)
    {x : E} (μ : ιEq → ℝ) (lam : ιIneq → ℝ) (hf : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x ∨ lam j = 0) :
    fderiv ℝ (fun y ↦ P.lagrangian y μ lam) x =
      fderiv ℝ P.obj x - (∑ i, μ i • fderiv ℝ (P.eqCon i) x) -
        (∑ j, lam j • fderiv ℝ (P.ineqCon j) x) :=
  (NonlinearProgram.hasFDerivAt_lagrangian_of_or_zero P hf.hasFDerivAt
    (fun i ↦ (hEq i).hasFDerivAt) fun j ↦ (hIneq j).imp_left DifferentiableAt.hasFDerivAt).fderiv

/-- Active-set Fréchet derivative rule for the Lagrangian when `lam` vanishes off `P.activeSet x`.
-/
theorem hasFDerivAt_lagrangian_of_active (P : NonlinearProgram E ιEq ιIneq)
    {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ} {f' : StrongDual ℝ E}
    {h' : ιEq → StrongDual ℝ E} {g' : ιIneq → StrongDual ℝ E}
    (hf : HasFDerivAt P.obj f' x) (hEq : ∀ i, HasFDerivAt (P.eqCon i) (h' i) x)
    (hIneq : ∀ j ∈ P.activeSet x, HasFDerivAt (P.ineqCon j) (g' j) x)
    (hlam : ∀ j, j ∉ P.activeSet x → lam j = 0) :
    HasFDerivAt (fun y ↦ P.lagrangian y μ lam)
      (f' - (∑ i, μ i • h' i) - (∑ j, lam j • g' j)) x := by
  classical
  exact NonlinearProgram.hasFDerivAt_lagrangian_of_or_zero P hf hEq fun j ↦
    if hj : j ∈ P.activeSet x then Or.inl (hIneq j hj) else Or.inr (hlam j hj)

/-- Active-set formula for `fderiv ℝ (fun y ↦ P.lagrangian y μ lam) x`. -/
theorem fderiv_lagrangian_of_active (P : NonlinearProgram E ιEq ιIneq)
    {x : E} (μ : ιEq → ℝ) (lam : ιIneq → ℝ) (hf : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j ∈ P.activeSet x, DifferentiableAt ℝ (P.ineqCon j) x)
    (hlam : ∀ j, j ∉ P.activeSet x → lam j = 0) :
    fderiv ℝ (fun y ↦ P.lagrangian y μ lam) x =
      fderiv ℝ P.obj x - (∑ i, μ i • fderiv ℝ (P.eqCon i) x) -
        (∑ j, lam j • fderiv ℝ (P.ineqCon j) x) :=
  (NonlinearProgram.hasFDerivAt_lagrangian_of_active P hf.hasFDerivAt
    (fun i ↦ (hEq i).hasFDerivAt) (fun j hj ↦ (hIneq j hj).hasFDerivAt) hlam).fderiv

/-- Characterization of `IsKKTPoint` via `fderiv` of the Lagrangian requiring differentiability of
`P.ineqCon j` only on active constraints `j ∈ P.activeSet x`. -/
theorem isKKTPoint_iff_fderiv_lagrangian_of_active (P : NonlinearProgram E ιEq ιIneq)
    {x : E} (μ : ιEq → ℝ) (lam : ιIneq → ℝ) (hf : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j ∈ P.activeSet x, DifferentiableAt ℝ (P.ineqCon j) x) :
    P.IsKKTPoint x μ lam ↔ P.IsFeasible x ∧ (∀ j, 0 ≤ lam j) ∧
      (∀ j, lam j * P.ineqCon j x = 0) ∧ fderiv ℝ (fun y ↦ P.lagrangian y μ lam) x = 0 := by
  rw [P.isKKTPoint_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hcomp ↦ ?_
  rw [NonlinearProgram.fderiv_lagrangian_of_active P μ lam hf hEq hIneq fun j hj ↦
    (mul_eq_zero.1 (hcomp j)).resolve_right (by rwa [P.mem_activeSet_iff] at hj)]

end ActiveLagrangianFDeriv

section ActiveLagrangianGradient
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Active-set `HasGradientAt` rule for the Lagrangian when `lam` vanishes off `P.activeSet x`. -/
theorem hasGradientAt_lagrangian_of_active (P : NonlinearProgram E ιEq ιIneq)
    {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ} {f' : E} {h' : ιEq → E} {g' : ιIneq → E}
    (hf : HasGradientAt P.obj f' x) (hEq : ∀ i, HasGradientAt (P.eqCon i) (h' i) x)
    (hIneq : ∀ j ∈ P.activeSet x, HasGradientAt (P.ineqCon j) (g' j) x)
    (hlam : ∀ j, j ∉ P.activeSet x → lam j = 0) :
    HasGradientAt (fun y ↦ P.lagrangian y μ lam)
      (f' - (∑ i, μ i • h' i) - (∑ j, lam j • g' j)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub, map_sub, map_sum, map_sum]
  simpa only [map_smul] using NonlinearProgram.hasFDerivAt_lagrangian_of_active P
    (hasGradientAt_iff_hasFDerivAt.1 hf) (fun i ↦ hasGradientAt_iff_hasFDerivAt.1 (hEq i))
    (fun j hj ↦ hasGradientAt_iff_hasFDerivAt.1 (hIneq j hj)) hlam

/-- Active-set formula for `∇ (fun y ↦ P.lagrangian y μ lam) x`. -/
theorem gradient_lagrangian_of_active (P : NonlinearProgram E ιEq ιIneq)
    {x : E} (μ : ιEq → ℝ) (lam : ιIneq → ℝ) (hf : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j ∈ P.activeSet x, DifferentiableAt ℝ (P.ineqCon j) x)
    (hlam : ∀ j, j ∉ P.activeSet x → lam j = 0) :
    ∇ (fun y ↦ P.lagrangian y μ lam) x =
      ∇ P.obj x - (∑ i, μ i • ∇ (P.eqCon i) x) - (∑ j, lam j • ∇ (P.ineqCon j) x) :=
  (NonlinearProgram.hasGradientAt_lagrangian_of_active P hf.hasGradientAt
    (fun i ↦ (hEq i).hasGradientAt) (fun j hj ↦ (hIneq j hj).hasGradientAt) hlam).gradient

/-- Characterization of `IsKKTPoint` via `gradient` of the Lagrangian requiring differentiability
of `P.ineqCon j` only on active constraints `j ∈ P.activeSet x`. -/
theorem isKKTPoint_iff_gradient_lagrangian_of_active (P : NonlinearProgram E ιEq ιIneq)
    {x : E} (μ : ιEq → ℝ) (lam : ιIneq → ℝ) (hf : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j ∈ P.activeSet x, DifferentiableAt ℝ (P.ineqCon j) x) :
    P.IsKKTPoint x μ lam ↔ P.IsFeasible x ∧ (∀ j, 0 ≤ lam j) ∧
      (∀ j, lam j * P.ineqCon j x = 0) ∧ ∇ (fun y ↦ P.lagrangian y μ lam) x = 0 := by
  rw [P.isKKTPoint_iff_gradient]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hcomp ↦ ?_
  rw [NonlinearProgram.gradient_lagrangian_of_active P μ lam hf hEq hIneq fun j hj ↦
    (mul_eq_zero.1 (hcomp j)).resolve_right (by rwa [P.mem_activeSet_iff] at hj)]

end ActiveLagrangianGradient

section ActiveKKTNecessity

private def restrictActiveProgram {E ιEq ιIneq : Type*} (P : NonlinearProgram E ιEq ιIneq)
    (x : E) : NonlinearProgram E ιEq {j : ιIneq // P.ineqCon j x = 0} :=
  ⟨P.obj, P.eqCon, fun j ↦ P.ineqCon j.1⟩

private lemma isLocalMinOn_restrictActiveProgram {E ιEq ιIneq : Type*} [TopologicalSpace E]
    [Finite ιIneq] {P : NonlinearProgram E ιEq ιIneq} {x : E} (hx : P.IsFeasible x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x) (hIneqCont : ∀ j, ContinuousAt (P.ineqCon j) x) :
    IsLocalMinOn (restrictActiveProgram P x).obj (restrictActiveProgram P x).feasibleSet x := by
  have hinact : ∀ᶠ y in 𝓝 x, ∀ j : ιIneq, P.ineqCon j x ≠ 0 → 0 ≤ P.ineqCon j y :=
    Filter.eventually_all.2 fun j ↦
      if hj : P.ineqCon j x = 0 then Eventually.of_forall fun _ hne ↦ absurd hj hne
      else ((hIneqCont j).eventually (Ioi_mem_nhds
        (hx.ineqCon_pos_of_not_mem_activeSet (by rwa [P.mem_activeSet_iff])))).mono
        fun _ hy _ ↦ hy.le
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
  filter_upwards [hmin, hinact] with y hy hpos hfeas_act
  exact hy ⟨hfeas_act.1, fun j ↦ if hj : P.ineqCon j x = 0 then hfeas_act.2 ⟨j, hj⟩ else hpos j hj⟩

private lemma extend_isKKTPoint_of_restrictActiveProgram {E ιEq ιIneq : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    {P : NonlinearProgram E ιEq ιIneq} {x : E} (hx : P.IsFeasible x)
    [DecidablePred fun j : ιIneq ↦ P.ineqCon j x = 0] {μ : ιEq → ℝ}
    {lamA : {j : ιIneq // P.ineqCon j x = 0} → ℝ}
    (hkktA : (restrictActiveProgram P x).IsKKTPoint x μ lamA) :
    P.IsKKTPoint x μ (fun j ↦ if h : P.ineqCon j x = 0 then lamA ⟨j, h⟩ else 0) := by
  let lam : ιIneq → ℝ := fun j ↦ if h : P.ineqCon j x = 0 then lamA ⟨j, h⟩ else 0
  have hsum : ∑ j : ιIneq, lam j • fderiv ℝ (P.ineqCon j) x =
      ∑ j : {j : ιIneq // P.ineqCon j x = 0}, lamA j • fderiv ℝ (P.ineqCon j.1) x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ιIneq ↦ P.ineqCon j x = 0)]
    have hinact : ∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ ¬ P.ineqCon j x = 0),
        lam j • fderiv ℝ (P.ineqCon j) x = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [lam, (Finset.mem_filter.1 hj).2]
    rw [hinact, add_zero]
    exact Finset.sum_bij (fun j hj ↦ (⟨j, (Finset.mem_filter.1 hj).2⟩ :
        {j : ιIneq // P.ineqCon j x = 0}))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
      (fun j _ ↦ ⟨j.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun j hj ↦ by simp [lam, (Finset.mem_filter.1 hj).2])
  refine ⟨hx, fun j ↦ ?_, fun j ↦ by dsimp only [lam]; split_ifs with h <;> simp [h], ?_⟩
  · dsimp only [lam]; split_ifs with h; exacts [hkktA.2.1 ⟨j, h⟩, le_rfl]
  · change fderiv ℝ P.obj x - (∑ i, μ i • fderiv ℝ (P.eqCon i) x) -
        (∑ j, lam j • fderiv ℝ (P.ineqCon j) x) = 0
    rw [hsum]; exact hkktA.stationarity

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

/-- **Active-set KKT necessity under LICQ**: inequality constraints need only be continuous at `x`
and strictly differentiable on `P.activeSet x`. -/
theorem exists_isKKTPoint_of_isLocalMinOn_active_hasLICQ (P : NonlinearProgram E ιEq ιIneq)
    {x : E} (hx : P.IsFeasible x) (hmin : IsLocalMinOn P.obj P.feasibleSet x)
    (hObj : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) x)
    (hIneqCont : ∀ j, ContinuousAt (P.ineqCon j) x)
    (hIneq : ∀ j ∈ P.activeSet x, HasStrictFDerivAt (P.ineqCon j) (fderiv ℝ (P.ineqCon j) x) x)
    (hlicq : P.HasLICQ x) : ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), P.IsKKTPoint x μ lam := by
  classical
  let Pact := restrictActiveProgram P x
  have hlicqA : Pact.HasLICQ x := by
    let e : ιEq ⊕ {j : {j : ιIneq // P.ineqCon j x = 0} // Pact.ineqCon j x = 0} →
        ιEq ⊕ {j : ιIneq // P.ineqCon j x = 0} := Sum.map id Subtype.val
    have hcomp : Sum.elim (fun i : ιEq ↦ fderiv ℝ (Pact.eqCon i) x)
        (fun j : {j : {j : ιIneq // P.ineqCon j x = 0} // Pact.ineqCon j x = 0} ↦
          fderiv ℝ (Pact.ineqCon j.1) x) =
        Sum.elim (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x)
          (fun j : {j : ιIneq // P.ineqCon j x = 0} ↦ fderiv ℝ (P.ineqCon j.1) x) ∘ e := by
      funext k; cases k <;> rfl
    rw [Pact.hasLICQ_iff, hcomp]
    exact hlicq.comp e (Function.injective_id.sumMap Subtype.val_injective)
  obtain ⟨μ, lamA, hkktA⟩ := Pact.exists_isKKTPoint_of_isLocalMinOn_hasLICQ
    ⟨hx.1, fun j ↦ hx.2 j.1⟩ (isLocalMinOn_restrictActiveProgram hx hmin hIneqCont) hObj hEq
    (fun j ↦ hIneq j.1 (by simpa [P.mem_activeSet_iff] using j.2)) hlicqA
  exact ⟨μ, _, extend_isKKTPoint_of_restrictActiveProgram hx hkktA⟩

/-- **Unique KKT multipliers under active-set strict differentiability and LICQ**. -/
theorem existsUnique_isKKTPoint_of_isLocalMinOn_active_hasLICQ (P : NonlinearProgram E ιEq ιIneq)
    {x : E} (hx : P.IsFeasible x) (hmin : IsLocalMinOn P.obj P.feasibleSet x)
    (hObj : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) x)
    (hIneqCont : ∀ j, ContinuousAt (P.ineqCon j) x)
    (hIneq : ∀ j ∈ P.activeSet x, HasStrictFDerivAt (P.ineqCon j) (fderiv ℝ (P.ineqCon j) x) x)
    (hlicq : P.HasLICQ x) : ∃! p : (ιEq → ℝ) × (ιIneq → ℝ), P.IsKKTPoint x p.1 p.2 := by
  obtain ⟨μ, lam, hkkt⟩ :=
    NonlinearProgram.exists_isKKTPoint_of_isLocalMinOn_active_hasLICQ P hx hmin hObj hEq hIneqCont
      hIneq hlicq
  exact ⟨(μ, lam), hkkt, fun q hq ↦
    let hu := hq.unique_multipliers_of_hasLICQ hlicq hkkt; Prod.ext hu.1 hu.2⟩

/-- **Active-set $C^1$ KKT necessity under LICQ**: inequality constraints need only be continuous
at `x` and $C^1$ on `P.activeSet x`. -/
theorem exists_isKKTPoint_of_isLocalMinOn_active_contDiffAt_hasLICQ
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x) (hObj : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) x) (hIneqCont : ∀ j, ContinuousAt (P.ineqCon j) x)
    (hIneq : ∀ j ∈ P.activeSet x, ContDiffAt ℝ 1 (P.ineqCon j) x) (hlicq : P.HasLICQ x) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), P.IsKKTPoint x μ lam :=
  NonlinearProgram.exists_isKKTPoint_of_isLocalMinOn_active_hasLICQ P hx hmin hObj
    (fun i ↦ (hEq i).hasStrictFDerivAt_fderiv one_ne_zero) hIneqCont
    (fun j hj ↦ (hIneq j hj).hasStrictFDerivAt_fderiv one_ne_zero) hlicq

/-- **Unique KKT multipliers under active-set $C^1$ regularity and LICQ**. -/
theorem existsUnique_isKKTPoint_of_isLocalMinOn_active_contDiffAt_hasLICQ
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x) (hObj : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) x) (hIneqCont : ∀ j, ContinuousAt (P.ineqCon j) x)
    (hIneq : ∀ j ∈ P.activeSet x, ContDiffAt ℝ 1 (P.ineqCon j) x) (hlicq : P.HasLICQ x) :
    ∃! p : (ιEq → ℝ) × (ιIneq → ℝ), P.IsKKTPoint x p.1 p.2 :=
  NonlinearProgram.existsUnique_isKKTPoint_of_isLocalMinOn_active_hasLICQ P hx hmin hObj
    (fun i ↦ (hEq i).hasStrictFDerivAt_fderiv one_ne_zero) hIneqCont
    (fun j hj ↦ (hIneq j hj).hasStrictFDerivAt_fderiv one_ne_zero) hlicq

/-- **Active-set KKT necessity under MFCQ**: inequality constraints need only be continuous at `x`
and Fréchet differentiable on `P.activeSet x`. -/
theorem exists_isKKTPoint_of_isLocalMinOn_active_hasMFCQ (P : NonlinearProgram E ιEq ιIneq)
    {x : E} (hx : P.IsFeasible x) (hmin : IsLocalMinOn P.obj P.feasibleSet x)
    (hObj : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) x)
    (hIneqCont : ∀ j, ContinuousAt (P.ineqCon j) x)
    (hIneq : ∀ j ∈ P.activeSet x, DifferentiableAt ℝ (P.ineqCon j) x)
    (hmfcq : P.HasMFCQ x) : ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), P.IsKKTPoint x μ lam := by
  classical
  let Pact := restrictActiveProgram P x
  obtain ⟨hEqIndep, d, hdEq, hdIneq⟩ := hmfcq
  obtain ⟨μ, lamA, hkktA⟩ := Pact.exists_isKKTPoint_of_isLocalMinOn_hasMFCQ
    ⟨hx.1, fun j ↦ hx.2 j.1⟩ (isLocalMinOn_restrictActiveProgram hx hmin hIneqCont) hObj hEq
    (fun j ↦ hIneq j.1 (by simpa [P.mem_activeSet_iff] using j.2))
    ⟨hEqIndep, d, hdEq, fun j _ ↦ hdIneq j.1 (by simpa [P.mem_activeSet_iff] using j.2)⟩
  exact ⟨μ, _, extend_isKKTPoint_of_restrictActiveProgram hx hkktA⟩

/-- Active-set $C^1$ specialization of `exists_isKKTPoint_of_isLocalMinOn_active_hasMFCQ`. -/
theorem exists_isKKTPoint_of_isLocalMinOn_active_contDiffAt_hasMFCQ
    (P : NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x) (hObj : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) x) (hIneqCont : ∀ j, ContinuousAt (P.ineqCon j) x)
    (hIneq : ∀ j ∈ P.activeSet x, ContDiffAt ℝ 1 (P.ineqCon j) x) (hmfcq : P.HasMFCQ x) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), P.IsKKTPoint x μ lam :=
  NonlinearProgram.exists_isKKTPoint_of_isLocalMinOn_active_hasMFCQ P hx hmin hObj
    (fun i ↦ (hEq i).hasStrictFDerivAt_fderiv one_ne_zero) hIneqCont
    (fun j hj ↦ (hIneq j hj).differentiableAt one_ne_zero) hmfcq

end ActiveKKTNecessity

end NonlinearProgram

end Papers.arxiv_2508_07222
