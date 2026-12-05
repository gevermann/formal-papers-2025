module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Choudhary, Sven Leyffer, Dominic
   Yang, "An Alternating Direction Method of Multipliers for Topology Optimization",
   arXiv:2509.19888 (v2), https://arxiv.org/abs/2509.19888v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.ADMM.Basic
public import Papers.arxiv_2509_19888.FiniteElementProblem

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Copy-Split Reformulation, Augmented Lagrangian, and ADMM Subproblems

Continuous-relaxation copy-split reformulation, equivalence with the discretized binary topology
optimization problem (including the bridge from linear two-material conductivity `p = 1` to SIMP
conductivity `p ≠ 0`), both the Section 2 scaled-quadratic and Appendix unscaled full/reduced
augmented Lagrangians, and the ADMM continuous (`Cont`) and discrete (`Disc`) subproblems from
Harsh Choudhary, Sven Leyffer, and Dominic Yang, *"An Alternating Direction Method of Multipliers
for Topology Optimization"* (`arXiv:2509.19888v2`).

## Main declarations

- **Copy-split equivalence**: `Papers.arxiv_2509_19888.inner_prod_eq_sum_dotProduct`,
  `Papers.arxiv_2509_19888.finiteDimObj`, `Papers.arxiv_2509_19888.IsFiniteDimFeasible`,
  `Papers.arxiv_2509_19888.IsCopySplitFeasible`, `Papers.arxiv_2509_19888.IsFiniteDimOpt`,
  `Papers.arxiv_2509_19888.IsCopySplitOpt`,
  `Papers.arxiv_2509_19888.isCopySplitFeasible_iff_eq_and_isFiniteDimFeasible`,
  `Papers.arxiv_2509_19888.exists_isCopySplitFeasible_iff`,
  `Papers.arxiv_2509_19888.isCopySplitOpt_iff_eq_and_isFiniteDimOpt`,
  `Papers.arxiv_2509_19888.isCopySplitOpt_simpEllipticOperator_iff_isFiniteDimOpt_linear`,
  `Papers.arxiv_2509_19888.finiteDimObj_image_eq_copySplit`,
  `Papers.arxiv_2509_19888.isLeast_copySplit_iff_isLeast_finiteDim`,
  `Papers.arxiv_2509_19888.exists_isFiniteDimOpt`,
  `Papers.arxiv_2509_19888.exists_isCopySplitOpt`.
- **Section 2 scaled-quadratic augmented Lagrangian and subproblems**:
  `Papers.arxiv_2509_19888.augLagrangianSec2Full`,
  `Papers.arxiv_2509_19888.augLagrangianSec2Red`,
  `Papers.arxiv_2509_19888.augLagrangianSec2Full_self`,
  `Papers.arxiv_2509_19888.augLagrangianSec2Red_self`,
  `Papers.arxiv_2509_19888.augLagrangianSec2Full_reducedState`,
  `Papers.arxiv_2509_19888.augLagrangianSec2Full_eq_augLagrangianFull_smul`,
  `Papers.arxiv_2509_19888.augLagrangianSec2Red_eq_augLagrangianRed_smul`,
  `Papers.arxiv_2509_19888.augLagrangianSec2Full_inv_smul`,
  `Papers.arxiv_2509_19888.contSubprobSec2Obj`,
  `Papers.arxiv_2509_19888.contSubprobSec2RedObj`,
  `Papers.arxiv_2509_19888.IsContSubprobSec2Opt`,
  `Papers.arxiv_2509_19888.IsContRedSubprobSec2Opt`,
  `Papers.arxiv_2509_19888.contSubprobSec2Obj_eq_add`,
  `Papers.arxiv_2509_19888.contSubprobSec2RedObj_eq_add`,
  `Papers.arxiv_2509_19888.isContSubprobSec2Opt_iff_isContSubprobOpt_neg_smul`,
  `Papers.arxiv_2509_19888.isContRedSubprobSec2Opt_iff_isContRedSubprobOpt_neg_smul`,
  `Papers.arxiv_2509_19888.isContSubprobSec2Opt_iff_augLagrangianSec2Full_neg_le`,
  `Papers.arxiv_2509_19888.isContSubprobSec2Opt_iff_isContRedSubprobSec2Opt`,
  `Papers.arxiv_2509_19888.exists_isContRedSubprobSec2Opt`,
  `Papers.arxiv_2509_19888.exists_isContSubprobSec2Opt`,
  `Papers.arxiv_2509_19888.discSubprobSec2Obj`,
  `Papers.arxiv_2509_19888.IsDiscSubprobSec2Opt`,
  `Papers.arxiv_2509_19888.discSubprobSec2Obj_eq_add`,
  `Papers.arxiv_2509_19888.isDiscSubprobSec2Opt_iff_isDiscSubprobOpt_neg_smul`,
  `Papers.arxiv_2509_19888.isDiscSubprobSec2Opt_iff_augLagrangianSec2Full_neg_le`,
  `Papers.arxiv_2509_19888.exists_isDiscSubprobSec2Opt`.
- **Appendix unscaled augmented Lagrangian, `ADMM` bridge, and subproblems**:
  `Papers.arxiv_2509_19888.augLagrangianFull`, `Papers.arxiv_2509_19888.augLagrangianRed`,
  `Papers.arxiv_2509_19888.augLagrangianFull_reducedState`,
  `Papers.arxiv_2509_19888.augLagrangianFull_eq_augLagrangianRed_of_isStateSol`,
  `Papers.arxiv_2509_19888.augLagrangianFull_eq_admmAugLagrangian`,
  `Papers.arxiv_2509_19888.augLagrangianRed_eq_admmAugLagrangian`,
  `Papers.arxiv_2509_19888.admmDualUpdate_eq_add_smul`,
  `Papers.arxiv_2509_19888.contSubprobObj`, `Papers.arxiv_2509_19888.contSubprobRedObj`,
  `Papers.arxiv_2509_19888.IsContSubprobOpt`, `Papers.arxiv_2509_19888.IsContRedSubprobOpt`,
  `Papers.arxiv_2509_19888.isContSubprobOpt_iff_augLagrangianFull_le`,
  `Papers.arxiv_2509_19888.isContSubprobOpt_iff_isContRedSubprobOpt`,
  `Papers.arxiv_2509_19888.exists_isContRedSubprobOpt`,
  `Papers.arxiv_2509_19888.exists_isContSubprobOpt`,
  `Papers.arxiv_2509_19888.discSubprobObj`, `Papers.arxiv_2509_19888.IsDiscSubprobOpt`,
  `Papers.arxiv_2509_19888.isDiscSubprobOpt_iff_augLagrangianFull_le`,
  `Papers.arxiv_2509_19888.exists_isDiscSubprobOpt`.

## Source correspondence

Anchored to `sn-article.tex` (v2):
- Section 1 (`\label{eq:finite_dim}`, Eq. `(2)`, lines 216–224): `inner_prod_eq_sum_dotProduct`,
  `finiteDimObj`, `IsFiniteDimFeasible`, `IsFiniteDimOpt`, `exists_isFiniteDimOpt`.
- Section 2 (`\label{eq:aug_prob}`, Eq. `(3)`, lines 236–245): `IsCopySplitFeasible`,
  `IsCopySplitOpt`, `isCopySplitOpt_iff_eq_and_isFiniteDimOpt`,
  `isCopySplitOpt_simpEllipticOperator_iff_isFiniteDimOpt_linear`,
  `isLeast_copySplit_iff_isLeast_finiteDim`, `exists_isCopySplitOpt`.
- Section 2 (`\label{eq:aug_lagr}`, Eq. `(4)`, lines 250–256; `\label{eq:subprob1}`, Eq. `(5)`,
  lines 260–269; `\label{eq:subproblem2}`, Eq. `(6)`, lines 274–285; `\label{alg:admm_TO}`,
  Algorithm 1 line 320): `augLagrangianSec2Full`, `augLagrangianSec2Red`,
  `augLagrangianSec2Full_self`, `augLagrangianSec2Red_self`,
  `augLagrangianSec2Full_reducedState`, `augLagrangianSec2Full_eq_augLagrangianFull_smul`,
  `augLagrangianSec2Red_eq_augLagrangianRed_smul`, `augLagrangianSec2Full_inv_smul`,
  `contSubprobSec2Obj`, `contSubprobSec2RedObj`, `IsContSubprobSec2Opt`,
  `IsContRedSubprobSec2Opt`, `contSubprobSec2Obj_eq_add`, `contSubprobSec2RedObj_eq_add`,
  `isContSubprobSec2Opt_iff_isContSubprobOpt_neg_smul`,
  `isContRedSubprobSec2Opt_iff_isContRedSubprobOpt_neg_smul`,
  `isContSubprobSec2Opt_iff_augLagrangianSec2Full_neg_le`,
  `isContSubprobSec2Opt_iff_isContRedSubprobSec2Opt`, `exists_isContRedSubprobSec2Opt`,
  `exists_isContSubprobSec2Opt`, `discSubprobSec2Obj`, `IsDiscSubprobSec2Opt`,
  `discSubprobSec2Obj_eq_add`, `isDiscSubprobSec2Opt_iff_isDiscSubprobOpt_neg_smul`,
  `isDiscSubprobSec2Opt_iff_augLagrangianSec2Full_neg_le`, `exists_isDiscSubprobSec2Opt`,
  `admmDualUpdate_eq_add_smul`.
- Appendix (`\label{s:app}`, lines 389–540, unscaled augmented Lagrangian and convergence
  setup): `augLagrangianFull`, `augLagrangianRed`, `augLagrangianFull_reducedState`,
  `augLagrangianFull_eq_augLagrangianRed_of_isStateSol`, `augLagrangianFull_eq_admmAugLagrangian`,
  `augLagrangianRed_eq_admmAugLagrangian`, `augLagrangianRed_zero_penalty_eq_admmLagrangian`,
  `augLagrangianRed_dual_update`, `augLagrangianRed_admmDualUpdate`, `contSubprobObj`,
  `contSubprobRedObj`, `IsContSubprobOpt`, `IsContRedSubprobOpt`,
  `isContSubprobOpt_iff_augLagrangianFull_le`, `isContSubprobOpt_iff_isContRedSubprobOpt`,
  `exists_isContRedSubprobOpt`, `exists_isContSubprobOpt`, `discSubprobObj`, `IsDiscSubprobOpt`,
  `isDiscSubprobOpt_iff_augLagrangianFull_le`, `exists_isDiscSubprobOpt`.

## Formalization notes

- **Section 2 scaled-quadratic vs. Appendix unscaled augmented Lagrangian and subproblem sign
  convention (`sn-article.tex` (v2), lines 250–285, 320, 389–540)**:
  - Section 2 Eq. `(4)` (`\label{eq:aug_lagr}`, lines 250–256) writes the scaled-quadratic
    augmented Lagrangian `(ρ / 2) * ‖w - v + λ‖² - (ρ / 2) * ‖λ‖²` (`augLagrangianSec2Full`,
    `augLagrangianSec2Red`), whereas Algorithm 1 (line 320) uses the unscaled multiplier update
    `λ^{(j+1)} ← λ^{(j)} + ρ^{(j)} (w^{(j+1)} - v^{(j+1)})` (`admmDualUpdate_eq_add_smul`) and
    the Appendix (`\label{s:app}`, lines 389–540) uses the unscaled augmented Lagrangian
    `⟪f, u⟫ + discreteTV + ⟪λ, w - v⟫ + (ρ / 2) * ‖w - v‖²` (`augLagrangianFull`,
    `augLagrangianRed`, `contSubprobObj`, `discSubprobObj`). Evaluating `augLagrangianSec2Full`
    at `λ` equals `augLagrangianFull` at `ρ • λ` (`augLagrangianSec2Full_eq_augLagrangianFull_smul`,
    and inversely `augLagrangianSec2Full_inv_smul` for `ρ ≠ 0`).
  - Moreover, Section 2 Eqs. `(5)` and `(6)` (`\label{eq:subprob1}` lines 260–269 and
    `\label{eq:subproblem2}` lines 274–285) write `-λ̄` inside the quadratic penalty
    (`(ρ / 2) * ‖w̄ - v - λ̄‖²` and `(ρ / 2) * ‖w - v̄ - λ̄‖²`, formalized as
    `contSubprobSec2Obj` / `discSubprobSec2Obj`). Consequently, `IsContSubprobSec2Opt` and
    `IsDiscSubprobSec2Opt` minimize `augLagrangianSec2Full` at `-λ̄` rather than `+λ̄`
    (`isContSubprobSec2Opt_iff_augLagrangianSec2Full_neg_le`,
    `isDiscSubprobSec2Opt_iff_augLagrangianSec2Full_neg_le`), and agree with the unscaled
    subproblems at the negated rescaled multiplier `-(ρ • λ̄)`
    (`isContSubprobSec2Opt_iff_isContSubprobOpt_neg_smul`,
    `isContRedSubprobSec2Opt_iff_isContRedSubprobOpt_neg_smul`,
    `isDiscSubprobSec2Opt_iff_isDiscSubprobOpt_neg_smul`).
- **Dual pairing typography (`sn-article.tex` (v2), lines 391, 401, 438, 450, 534, 539)**: the
  Appendix writes `λ(w - v)` for the Euclidean inner product `⟪λ, w - v⟫_ℝ`.
-/

@[expose] public section

namespace Papers.arxiv_2509_19888

open Optimization Set
open scoped InnerProductSpace Matrix Topology

/-! ### 1. Equivalence of Discretized TO and Copy-Split Continuous-Relaxation Problem -/

section CopySplitEquivalence
variable {E N : Type*} [Fintype E] [Fintype N]

/-- Elementwise-to-global compliance inner product identity: on a product node index `E × Fin d`,
`⟪f, u⟫_ℝ = ∑ e : E, (fun k ↦ f (e, k)) ⬝ᵥ (fun k ↦ u (e, k))`, matching `∑_{e ∈ E} f_eᵀ u_e`
in Eqs. `(2)` and `(3)` (`sn-article.tex`, lines 216–224 and 236–245; sums at lines 219, 238). -/
theorem inner_prod_eq_sum_dotProduct {d : ℕ} (f u : EuclideanSpace ℝ (E × Fin d)) :
    ⟪f, u⟫_ℝ = ∑ e : E, (fun k ↦ f (e, k)) ⬝ᵥ (fun k ↦ u (e, k)) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

section Defs
variable (A : EuclideanSpace ℝ E → Matrix N N ℝ) (f : EuclideanSpace ℝ N)
  (α : ℝ) (adj : E → Finset E) (s : E → E → ℝ) (vMax : ℝ)

/-- Objective functional `J(u, w) = fᵀ u + discreteTV α adj s w`. -/
noncomputable def finiteDimObj (u : EuclideanSpace ℝ N) (w : EuclideanSpace ℝ E) : ℝ :=
  ⟪f, u⟫_ℝ + discreteTV α adj s w
lemma finiteDimObj_def (u : EuclideanSpace ℝ N) (w : EuclideanSpace ℝ E) :
    finiteDimObj f α adj s u w = ⟪f, u⟫_ℝ + discreteTV α adj s w := rfl
@[simp, grind =] lemma finiteDimObj_apply (u : EuclideanSpace ℝ N) (w : EuclideanSpace ℝ E) :
    finiteDimObj f α adj s u w = ⟪f, u⟫_ℝ + discreteTV α adj s w := rfl

/-- Feasibility for the discretized topology optimization problem. -/
def IsFiniteDimFeasible (u : EuclideanSpace ℝ N) (w : EuclideanSpace ℝ E) : Prop :=
  IsStateSol A f w u ∧ w ∈ discreteFeasibleSet vMax
lemma isFiniteDimFeasible_def (u : EuclideanSpace ℝ N) (w : EuclideanSpace ℝ E) :
    IsFiniteDimFeasible A f vMax u w = (IsStateSol A f w u ∧ w ∈ discreteFeasibleSet vMax) := rfl

/-- Feasibility for the copy-split continuous-relaxation problem. -/
def IsCopySplitFeasible (u : EuclideanSpace ℝ N) (v w : EuclideanSpace ℝ E) : Prop :=
  IsStateSol A f v u ∧ v - w = 0 ∧ w ∈ discreteFeasibleSet vMax ∧ v ∈ relaxedFeasibleSet vMax
lemma isCopySplitFeasible_def (u : EuclideanSpace ℝ N) (v w : EuclideanSpace ℝ E) :
    IsCopySplitFeasible A f vMax u v w = (IsStateSol A f v u ∧ v - w = 0 ∧
      w ∈ discreteFeasibleSet vMax ∧ v ∈ relaxedFeasibleSet vMax) := rfl

/-- Global optimality for the discretized topology optimization problem. -/
def IsFiniteDimOpt (uStar : EuclideanSpace ℝ N) (wStar : EuclideanSpace ℝ E) : Prop :=
  IsFiniteDimFeasible A f vMax uStar wStar ∧
    ∀ (u : EuclideanSpace ℝ N) (w : EuclideanSpace ℝ E), IsFiniteDimFeasible A f vMax u w →
      finiteDimObj f α adj s uStar wStar ≤ finiteDimObj f α adj s u w
lemma isFiniteDimOpt_def (uStar : EuclideanSpace ℝ N) (wStar : EuclideanSpace ℝ E) :
    IsFiniteDimOpt A f α adj s vMax uStar wStar =
      (IsFiniteDimFeasible A f vMax uStar wStar ∧ ∀ u w, IsFiniteDimFeasible A f vMax u w →
        finiteDimObj f α adj s uStar wStar ≤ finiteDimObj f α adj s u w) := rfl

/-- Global optimality for the copy-split continuous-relaxation problem. -/
def IsCopySplitOpt (uStar : EuclideanSpace ℝ N) (vStar wStar : EuclideanSpace ℝ E) : Prop :=
  IsCopySplitFeasible A f vMax uStar vStar wStar ∧
    ∀ (u : EuclideanSpace ℝ N) (v w : EuclideanSpace ℝ E), IsCopySplitFeasible A f vMax u v w →
      finiteDimObj f α adj s uStar wStar ≤ finiteDimObj f α adj s u w
lemma isCopySplitOpt_def (uStar : EuclideanSpace ℝ N) (vStar wStar : EuclideanSpace ℝ E) :
    IsCopySplitOpt A f α adj s vMax uStar vStar wStar =
      (IsCopySplitFeasible A f vMax uStar vStar wStar ∧ ∀ u v w,
        IsCopySplitFeasible A f vMax u v w →
          finiteDimObj f α adj s uStar wStar ≤ finiteDimObj f α adj s u w) := rfl

end Defs

@[simp, grind =] lemma isFiniteDimFeasible_iff {A : EuclideanSpace ℝ E → Matrix N N ℝ}
    {f : EuclideanSpace ℝ N} {vMax : ℝ} {u : EuclideanSpace ℝ N} {w : EuclideanSpace ℝ E} :
    IsFiniteDimFeasible A f vMax u w ↔ IsStateSol A f w u ∧ w ∈ discreteFeasibleSet vMax := Iff.rfl

@[simp, grind =] lemma isCopySplitFeasible_iff {A : EuclideanSpace ℝ E → Matrix N N ℝ}
    {f : EuclideanSpace ℝ N} {vMax : ℝ} {u : EuclideanSpace ℝ N} {v w : EuclideanSpace ℝ E} :
    IsCopySplitFeasible A f vMax u v w ↔ IsStateSol A f v u ∧ v - w = 0 ∧
      w ∈ discreteFeasibleSet vMax ∧ v ∈ relaxedFeasibleSet vMax := Iff.rfl

@[simp, grind =] lemma isFiniteDimOpt_iff {A : EuclideanSpace ℝ E → Matrix N N ℝ}
    {f : EuclideanSpace ℝ N} {α : ℝ} {adj : E → Finset E} {s : E → E → ℝ} {vMax : ℝ}
    {uStar : EuclideanSpace ℝ N} {wStar : EuclideanSpace ℝ E} :
    IsFiniteDimOpt A f α adj s vMax uStar wStar ↔ IsFiniteDimFeasible A f vMax uStar wStar ∧
      ∀ u w, IsFiniteDimFeasible A f vMax u w →
        finiteDimObj f α adj s uStar wStar ≤ finiteDimObj f α adj s u w := Iff.rfl

@[simp, grind =] lemma isCopySplitOpt_iff {A : EuclideanSpace ℝ E → Matrix N N ℝ}
    {f : EuclideanSpace ℝ N} {α : ℝ} {adj : E → Finset E} {s : E → E → ℝ} {vMax : ℝ}
    {uStar : EuclideanSpace ℝ N} {vStar wStar : EuclideanSpace ℝ E} :
    IsCopySplitOpt A f α adj s vMax uStar vStar wStar ↔
      IsCopySplitFeasible A f vMax uStar vStar wStar ∧ ∀ u v w,
        IsCopySplitFeasible A f vMax u v w →
          finiteDimObj f α adj s uStar wStar ≤ finiteDimObj f α adj s u w := Iff.rfl

/-- Any copy-split feasible triple satisfies the consensus identity `v = w`. -/
theorem IsCopySplitFeasible.eq {A : EuclideanSpace ℝ E → Matrix N N ℝ} {f : EuclideanSpace ℝ N}
    {vMax : ℝ} {u : EuclideanSpace ℝ N} {v w : EuclideanSpace ℝ E}
    (h : IsCopySplitFeasible A f vMax u v w) : v = w := sub_eq_zero.mp h.2.1

/-- Exact feasibility equivalence between the copy-split problem and the discretized problem. -/
theorem isCopySplitFeasible_iff_eq_and_isFiniteDimFeasible
    {A : EuclideanSpace ℝ E → Matrix N N ℝ} {f : EuclideanSpace ℝ N} {vMax : ℝ}
    {u : EuclideanSpace ℝ N} {v w : EuclideanSpace ℝ E} :
    IsCopySplitFeasible A f vMax u v w ↔ v = w ∧ IsFiniteDimFeasible A f vMax u w := by
  constructor
  · intro h; have hvw := h.eq; subst hvw; exact ⟨rfl, h.1, h.2.2.1⟩
  · rintro ⟨rfl, hu, hw⟩
    exact ⟨hu, sub_self v, hw, discreteFeasibleSet_subset_relaxedFeasibleSet vMax hw⟩

/-- Projection of `IsCopySplitFeasible` onto `(u, w)` characterizes `IsFiniteDimFeasible`. -/
theorem exists_isCopySplitFeasible_iff {A : EuclideanSpace ℝ E → Matrix N N ℝ}
    {f : EuclideanSpace ℝ N} {vMax : ℝ} {u : EuclideanSpace ℝ N} {w : EuclideanSpace ℝ E} :
    (∃ v : EuclideanSpace ℝ E, IsCopySplitFeasible A f vMax u v w) ↔
      IsFiniteDimFeasible A f vMax u w := by
  simp_rw [isCopySplitFeasible_iff_eq_and_isFiniteDimFeasible]; simp

/-- Exact minimizer equivalence between the copy-split problem and the discretized problem. -/
theorem isCopySplitOpt_iff_eq_and_isFiniteDimOpt {A : EuclideanSpace ℝ E → Matrix N N ℝ}
    {f : EuclideanSpace ℝ N} {α : ℝ} {adj : E → Finset E} {s : E → E → ℝ} {vMax : ℝ}
    {uStar : EuclideanSpace ℝ N} {vStar wStar : EuclideanSpace ℝ E} :
    IsCopySplitOpt A f α adj s vMax uStar vStar wStar ↔
      vStar = wStar ∧ IsFiniteDimOpt A f α adj s vMax uStar wStar := by
  rw [isCopySplitOpt_iff, isCopySplitFeasible_iff_eq_and_isFiniteDimFeasible, isFiniteDimOpt_iff]
  exact ⟨fun ⟨⟨hEq, hFeas⟩, hOpt⟩ ↦ ⟨hEq, hFeas, fun u w hF ↦ hEq ▸
      hOpt u w w (isCopySplitFeasible_iff_eq_and_isFiniteDimFeasible.mpr ⟨rfl, hF⟩)⟩,
    fun ⟨hEq, hFeas, hOpt⟩ ↦ ⟨⟨hEq, hFeas⟩, fun u v w hCS ↦
      hOpt u w (isCopySplitFeasible_iff_eq_and_isFiniteDimFeasible.mp hCS).2⟩⟩

/-- Exact global-minimizer equivalence between the copy-split SIMP problem (`p ≠ 0`) and the
discretized binary problem with linear two-material conductivity (`p = 1`). -/
theorem isCopySplitOpt_simpEllipticOperator_iff_isFiniteDimOpt_linear {V : Type*} [DecidableEq V]
    {ι : E → Fin 3 → V} {W : E → Fin 3 → ℝ × ℝ} {freeNode : N → V} {δ : ℝ} {p : ℕ}
    (hp : p ≠ 0) {f : EuclideanSpace ℝ N} {α : ℝ} {adj : E → Finset E} {s : E → E → ℝ}
    {vMax : ℝ} {uStar : EuclideanSpace ℝ N} {vStar wStar : EuclideanSpace ℝ E} :
    IsCopySplitOpt (simpEllipticOperator ι W freeNode δ p) f α adj s vMax uStar vStar wStar ↔
      vStar = wStar ∧
        IsFiniteDimOpt (simpEllipticOperator ι W freeNode δ 1) f α adj s vMax uStar wStar := by
  rw [isCopySplitOpt_iff_eq_and_isFiniteDimOpt]
  have hFeas : ∀ u w,
      IsFiniteDimFeasible (simpEllipticOperator ι W freeNode δ p) f vMax u w ↔
        IsFiniteDimFeasible (simpEllipticOperator ι W freeNode δ 1) f vMax u w := fun u w ↦ by
    rw [isFiniteDimFeasible_iff, isFiniteDimFeasible_iff]
    exact and_congr_left fun hw ↦ by
      rw [isStateSol_iff, isStateSol_iff,
        simpEllipticOperator_eq_linear_of_isBinaryControl ι W freeNode δ hp hw.1]
  refine and_congr_right fun _ ↦ ?_
  simp only [isFiniteDimOpt_iff, hFeas]

/-- The attained objective-value sets of the discretized and copy-split problems coincide. -/
theorem finiteDimObj_image_eq_copySplit (A : EuclideanSpace ℝ E → Matrix N N ℝ)
    (f : EuclideanSpace ℝ N) (α : ℝ) (adj : E → Finset E) (s : E → E → ℝ) (vMax : ℝ) :
    (fun q : EuclideanSpace ℝ N × EuclideanSpace ℝ E × EuclideanSpace ℝ E ↦
        finiteDimObj f α adj s q.1 q.2.2) '' {q | IsCopySplitFeasible A f vMax q.1 q.2.1 q.2.2} =
      (fun p : EuclideanSpace ℝ N × EuclideanSpace ℝ E ↦
        finiteDimObj f α adj s p.1 p.2) '' {p | IsFiniteDimFeasible A f vMax p.1 p.2} := by
  ext val; constructor
  · rintro ⟨⟨u, v, w⟩, hCS, rfl⟩
    exact ⟨(u, w), (isCopySplitFeasible_iff_eq_and_isFiniteDimFeasible.mp hCS).2, rfl⟩
  · rintro ⟨⟨u, w⟩, hF, rfl⟩
    exact ⟨(u, w, w), isCopySplitFeasible_iff_eq_and_isFiniteDimFeasible.mpr ⟨rfl, hF⟩, rfl⟩

/-- Exact `IsLeast` global-optimal-value equivalence between the copy-split problem and the
discretized topology optimization problem. -/
theorem isLeast_copySplit_iff_isLeast_finiteDim (A : EuclideanSpace ℝ E → Matrix N N ℝ)
    (f : EuclideanSpace ℝ N) (α : ℝ) (adj : E → Finset E) (s : E → E → ℝ) (vMax val : ℝ) :
    IsLeast ((fun q : EuclideanSpace ℝ N × EuclideanSpace ℝ E × EuclideanSpace ℝ E ↦
        finiteDimObj f α adj s q.1 q.2.2) ''
          {q | IsCopySplitFeasible A f vMax q.1 q.2.1 q.2.2}) val ↔
      IsLeast ((fun p : EuclideanSpace ℝ N × EuclideanSpace ℝ E ↦
        finiteDimObj f α adj s p.1 p.2) ''
          {p | IsFiniteDimFeasible A f vMax p.1 p.2}) val := by
  rw [finiteDimObj_image_eq_copySplit]

/-- Existence of a global optimum for the discretized problem whenever `0 ≤ vMax` and `A w` is
nonsingular on `discreteFeasibleSet vMax`. -/
theorem exists_isFiniteDimOpt [DecidableEq N] {A : EuclideanSpace ℝ E → Matrix N N ℝ}
    (f : EuclideanSpace ℝ N) (α : ℝ) (adj : E → Finset E) (s : E → E → ℝ) {vMax : ℝ}
    (hv : 0 ≤ vMax) (hUnit : ∀ w ∈ discreteFeasibleSet vMax, IsUnit (A w)) :
    ∃ (uStar : EuclideanSpace ℝ N) (wStar : EuclideanSpace ℝ E),
      IsFiniteDimOpt A f α adj s vMax uStar wStar := by
  let S := (finite_discreteFeasibleSet (E := E) vMax).toFinset
  have hne : S.Nonempty := let ⟨w₀, hw₀⟩ := discreteFeasibleSet_nonempty (E := E) hv
    ⟨w₀, (Set.Finite.mem_toFinset _).mpr hw₀⟩
  obtain ⟨wStar, hwStarMem, hwStarMin⟩ :=
    S.exists_min_image (fun w ↦ finiteDimObj f α adj s (reducedState A f w) w) hne
  have hwStar : wStar ∈ discreteFeasibleSet vMax := (Set.Finite.mem_toFinset _).mp hwStarMem
  refine ⟨reducedState A f wStar, wStar, ⟨isStateSol_reducedState (hUnit wStar hwStar), hwStar⟩,
    fun u w ⟨hu, hw⟩ ↦ ?_⟩
  rw [(isStateSol_iff_eq_reducedState (hUnit w hw)).mp hu]
  exact hwStarMin w ((Set.Finite.mem_toFinset _).mpr hw)

/-- Existence of a global optimum for the copy-split continuous-relaxation problem whenever
`0 ≤ vMax` and `A w` is nonsingular on `discreteFeasibleSet vMax`. -/
theorem exists_isCopySplitOpt [DecidableEq N] {A : EuclideanSpace ℝ E → Matrix N N ℝ}
    (f : EuclideanSpace ℝ N) (α : ℝ) (adj : E → Finset E) (s : E → E → ℝ) {vMax : ℝ}
    (hv : 0 ≤ vMax) (hUnit : ∀ w ∈ discreteFeasibleSet vMax, IsUnit (A w)) :
    ∃ (uStar : EuclideanSpace ℝ N) (vStar wStar : EuclideanSpace ℝ E),
      IsCopySplitOpt A f α adj s vMax uStar vStar wStar := by
  obtain ⟨uStar, wStar, hOpt⟩ := exists_isFiniteDimOpt f α adj s hv hUnit
  exact ⟨uStar, wStar, wStar, isCopySplitOpt_iff_eq_and_isFiniteDimOpt.mpr ⟨rfl, hOpt⟩⟩

end CopySplitEquivalence

/-! ### 2. Augmented Lagrangian and ADMM Continuous and Discrete Subproblems -/

section AugmentedLagrangianAndADMM

section FullAndReducedAugLag
variable {E N : Type*} [Fintype E] [Fintype N]

section ExplicitAugLag
variable (f : EuclideanSpace ℝ N) (φ : EuclideanSpace ℝ E → ℝ)
  (α : ℝ) (adj : E → Finset E) (s : E → E → ℝ) (ρ : ℝ)

/-- Appendix unscaled full state-explicit augmented Lagrangian (`sn-article.tex`, lines 389–392,
437–438): `ℒ_ρ(u, v, w, λ) = fᵀ u + discreteTV α adj s w + λᵀ(w - v) + (ρ / 2) * ‖w - v‖²`. -/
noncomputable def augLagrangianFull (u : EuclideanSpace ℝ N) (v w lam : EuclideanSpace ℝ E) : ℝ :=
  ⟪f, u⟫_ℝ + discreteTV α adj s w + ⟪lam, w - v⟫_ℝ + (ρ / 2) * ‖w - v‖ ^ 2
lemma augLagrangianFull_def (u : EuclideanSpace ℝ N) (v w lam : EuclideanSpace ℝ E) :
    augLagrangianFull f α adj s ρ u v w lam =
      ⟪f, u⟫_ℝ + discreteTV α adj s w + ⟪lam, w - v⟫_ℝ + (ρ / 2) * ‖w - v‖ ^ 2 := rfl
@[simp, grind =] lemma augLagrangianFull_apply (u : EuclideanSpace ℝ N)
    (v w lam : EuclideanSpace ℝ E) : augLagrangianFull f α adj s ρ u v w lam =
      ⟪f, u⟫_ℝ + discreteTV α adj s w + ⟪lam, w - v⟫_ℝ + (ρ / 2) * ‖w - v‖ ^ 2 := rfl
/-- At consensus `v = w`, `augLagrangianFull` equals the primal objective `finiteDimObj`. -/
theorem augLagrangianFull_self (u : EuclideanSpace ℝ N) (w lam : EuclideanSpace ℝ E) :
    augLagrangianFull f α adj s ρ u w w lam = finiteDimObj f α adj s u w := by simp

/-- Section 2 scaled-quadratic full state-explicit augmented Lagrangian (`sn-article.tex`,
Eq. `(4)` `\label{eq:aug_lagr}`, lines 250–256):
`ℒ_ρ(u, v, w, λ) = fᵀ u + discreteTV α adj s w + (ρ / 2) * ‖w - v + λ‖² - (ρ / 2) * ‖λ‖²`. -/
noncomputable def augLagrangianSec2Full (u : EuclideanSpace ℝ N)
    (v w lam : EuclideanSpace ℝ E) : ℝ :=
  ⟪f, u⟫_ℝ + discreteTV α adj s w + (ρ / 2) * ‖w - v + lam‖ ^ 2 - (ρ / 2) * ‖lam‖ ^ 2
lemma augLagrangianSec2Full_def (u : EuclideanSpace ℝ N) (v w lam : EuclideanSpace ℝ E) :
    augLagrangianSec2Full f α adj s ρ u v w lam =
      ⟪f, u⟫_ℝ + discreteTV α adj s w + (ρ / 2) * ‖w - v + lam‖ ^ 2 -
        (ρ / 2) * ‖lam‖ ^ 2 := rfl
@[simp, grind =] lemma augLagrangianSec2Full_apply (u : EuclideanSpace ℝ N)
    (v w lam : EuclideanSpace ℝ E) : augLagrangianSec2Full f α adj s ρ u v w lam =
      ⟪f, u⟫_ℝ + discreteTV α adj s w + (ρ / 2) * ‖w - v + lam‖ ^ 2 -
        (ρ / 2) * ‖lam‖ ^ 2 := rfl
/-- At consensus `v = w`, `augLagrangianSec2Full` equals the primal objective `finiteDimObj`. -/
theorem augLagrangianSec2Full_self (u : EuclideanSpace ℝ N) (w lam : EuclideanSpace ℝ E) :
    augLagrangianSec2Full f α adj s ρ u w w lam = finiteDimObj f α adj s u w := by simp

/-- Appendix unscaled reduced-space augmented Lagrangian (`sn-article.tex`, lines 401, 444–451):
`ℒ(v, w, λ) = φ(v) + discreteTV α adj s w + λᵀ(w - v) + (ρ / 2) * ‖w - v‖²`. -/
noncomputable def augLagrangianRed (v w lam : EuclideanSpace ℝ E) : ℝ :=
  φ v + discreteTV α adj s w + ⟪lam, w - v⟫_ℝ + (ρ / 2) * ‖w - v‖ ^ 2
lemma augLagrangianRed_def (v w lam : EuclideanSpace ℝ E) :
    augLagrangianRed φ α adj s ρ v w lam =
      φ v + discreteTV α adj s w + ⟪lam, w - v⟫_ℝ + (ρ / 2) * ‖w - v‖ ^ 2 := rfl
@[simp, grind =] lemma augLagrangianRed_apply (v w lam : EuclideanSpace ℝ E) :
    augLagrangianRed φ α adj s ρ v w lam =
      φ v + discreteTV α adj s w + ⟪lam, w - v⟫_ℝ + (ρ / 2) * ‖w - v‖ ^ 2 := rfl
/-- At consensus `v = w`, `augLagrangianRed` reduces to `φ w + discreteTV α adj s w`. -/
theorem augLagrangianRed_self (w lam : EuclideanSpace ℝ E) :
    augLagrangianRed φ α adj s ρ w w lam = φ w + discreteTV α adj s w := by simp

/-- Section 2 scaled-quadratic reduced-space augmented Lagrangian
`ℒ_ρ(v, w, λ) = φ(v) + discreteTV α adj s w + (ρ / 2) * ‖w - v + λ‖² - (ρ / 2) * ‖λ‖²`. -/
noncomputable def augLagrangianSec2Red (v w lam : EuclideanSpace ℝ E) : ℝ :=
  φ v + discreteTV α adj s w + (ρ / 2) * ‖w - v + lam‖ ^ 2 - (ρ / 2) * ‖lam‖ ^ 2
lemma augLagrangianSec2Red_def (v w lam : EuclideanSpace ℝ E) :
    augLagrangianSec2Red φ α adj s ρ v w lam =
      φ v + discreteTV α adj s w + (ρ / 2) * ‖w - v + lam‖ ^ 2 -
        (ρ / 2) * ‖lam‖ ^ 2 := rfl
@[simp, grind =] lemma augLagrangianSec2Red_apply (v w lam : EuclideanSpace ℝ E) :
    augLagrangianSec2Red φ α adj s ρ v w lam =
      φ v + discreteTV α adj s w + (ρ / 2) * ‖w - v + lam‖ ^ 2 -
        (ρ / 2) * ‖lam‖ ^ 2 := rfl
/-- At consensus `v = w`, `augLagrangianSec2Red` reduces to `φ w + discreteTV α adj s w`. -/
theorem augLagrangianSec2Red_self (w lam : EuclideanSpace ℝ E) :
    augLagrangianSec2Red φ α adj s ρ w w lam = φ w + discreteTV α adj s w := by simp

/-- Dual multiplier update identity: updating `lam` to `lam + ρ • (w - v)` changes
`augLagrangianRed` by `ρ * ‖w - v‖ ^ 2`. -/
theorem augLagrangianRed_dual_update (v w lam : EuclideanSpace ℝ E) :
    augLagrangianRed φ α adj s ρ v w (lam + ρ • (w - v)) - augLagrangianRed φ α adj s ρ v w lam =
      ρ * ‖w - v‖ ^ 2 := by
  simp only [augLagrangianRed_def, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]; ring

end ExplicitAugLag

/-- Evaluating `augLagrangianFull` at `reducedState A f v` yields `augLagrangianRed` with
`φ = reducedCompliance A f`. -/
theorem augLagrangianFull_reducedState [DecidableEq N]
    (A : EuclideanSpace ℝ E → Matrix N N ℝ) (f : EuclideanSpace ℝ N) (α : ℝ)
    (adj : E → Finset E) (s : E → E → ℝ) (ρ : ℝ) (v w lam : EuclideanSpace ℝ E) :
    augLagrangianFull f α adj s ρ (reducedState A f v) v w lam =
      augLagrangianRed (reducedCompliance A f) α adj s ρ v w lam := rfl

/-- Evaluating `augLagrangianSec2Full` at `reducedState A f v` yields `augLagrangianSec2Red` with
`φ = reducedCompliance A f`. -/
theorem augLagrangianSec2Full_reducedState [DecidableEq N]
    (A : EuclideanSpace ℝ E → Matrix N N ℝ) (f : EuclideanSpace ℝ N) (α : ℝ)
    (adj : E → Finset E) (s : E → E → ℝ) (ρ : ℝ) (v w lam : EuclideanSpace ℝ E) :
    augLagrangianSec2Full f α adj s ρ (reducedState A f v) v w lam =
      augLagrangianSec2Red (reducedCompliance A f) α adj s ρ v w lam := rfl

/-- Exact algebraic bridge between the Section 2 scaled-quadratic augmented Lagrangian
`augLagrangianSec2Full` and the Appendix unscaled augmented Lagrangian `augLagrangianFull` at the
rescaled multiplier `ρ • lam`. -/
theorem augLagrangianSec2Full_eq_augLagrangianFull_smul (f : EuclideanSpace ℝ N) (α : ℝ)
    (adj : E → Finset E) (s : E → E → ℝ) (ρ : ℝ) (u : EuclideanSpace ℝ N)
    (v w lam : EuclideanSpace ℝ E) :
    augLagrangianSec2Full f α adj s ρ u v w lam =
      augLagrangianFull f α adj s ρ u v w (ρ • lam) := by
  rw [augLagrangianSec2Full_def, augLagrangianFull_def, norm_add_sq_real (w - v) lam,
    real_inner_smul_left, real_inner_comm (w - v) lam]
  ring

/-- Exact algebraic bridge between the Section 2 scaled-quadratic reduced augmented Lagrangian
`augLagrangianSec2Red` and `augLagrangianRed` at the rescaled multiplier `ρ • lam`. -/
theorem augLagrangianSec2Red_eq_augLagrangianRed_smul (φ : EuclideanSpace ℝ E → ℝ) (α : ℝ)
    (adj : E → Finset E) (s : E → E → ℝ) (ρ : ℝ) (v w lam : EuclideanSpace ℝ E) :
    augLagrangianSec2Red φ α adj s ρ v w lam =
      augLagrangianRed φ α adj s ρ v w (ρ • lam) := by
  rw [augLagrangianSec2Red_def, augLagrangianRed_def, norm_add_sq_real (w - v) lam,
    real_inner_smul_left, real_inner_comm (w - v) lam]
  ring

/-- For nonzero penalty `ρ ≠ 0`, `augLagrangianSec2Full` at `ρ⁻¹ • lam` recovers the unscaled
augmented Lagrangian `augLagrangianFull` at `lam`. -/
theorem augLagrangianSec2Full_inv_smul (f : EuclideanSpace ℝ N) (α : ℝ) (adj : E → Finset E)
    (s : E → E → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (u : EuclideanSpace ℝ N)
    (v w lam : EuclideanSpace ℝ E) :
    augLagrangianSec2Full f α adj s ρ u v w (ρ⁻¹ • lam) =
      augLagrangianFull f α adj s ρ u v w lam := by
  rw [augLagrangianSec2Full_eq_augLagrangianFull_smul, smul_smul, mul_inv_cancel₀ hρ, one_smul]

/-- Whenever `IsUnit (A v)` and `IsStateSol A f v u`, `augLagrangianFull` agrees with
`augLagrangianRed (reducedCompliance A f)`. -/
theorem augLagrangianFull_eq_augLagrangianRed_of_isStateSol [DecidableEq N]
    {A : EuclideanSpace ℝ E → Matrix N N ℝ} {f : EuclideanSpace ℝ N} (α : ℝ)
    (adj : E → Finset E) (s : E → E → ℝ) (ρ : ℝ) {u : EuclideanSpace ℝ N}
    {v : EuclideanSpace ℝ E} (w lam : EuclideanSpace ℝ E)
    (hA : IsUnit (A v)) (hu : IsStateSol A f v u) :
    augLagrangianFull f α adj s ρ u v w lam =
      augLagrangianRed (reducedCompliance A f) α adj s ρ v w lam := by
  rw [(isStateSol_iff_eq_reducedState hA).mp hu, augLagrangianFull_reducedState]

/-- Bridge connecting `augLagrangianFull` to `ADMM.admmAugLagrangian` on
`(H₁, H₂, H₃) = (EuclideanSpace ℝ N × EuclideanSpace ℝ E, EuclideanSpace ℝ E, EuclideanSpace ℝ E)`
with coupling maps `A = -ContinuousLinearMap.snd`, `B = ContinuousLinearMap.id`, and `c = 0`
(or directly via the `(v, w)` projection on `EuclideanSpace ℝ E` with `A = -id`, `B = id`). -/
theorem augLagrangianFull_eq_admmAugLagrangian (f : EuclideanSpace ℝ N) (α : ℝ)
    (adj : E → Finset E) (s : E → E → ℝ) (ρ : ℝ) (u : EuclideanSpace ℝ N)
    (v w lam : EuclideanSpace ℝ E) :
    (augLagrangianFull f α adj s ρ u v w lam : EReal) =
      ADMM.admmAugLagrangian (fun _ : EuclideanSpace ℝ E ↦ ((⟪f, u⟫_ℝ : ℝ) : EReal))
        (fun w' : EuclideanSpace ℝ E ↦ (discreteTV α adj s w' : EReal))
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ E))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ E))
        0 ρ v w lam := by
  rw [augLagrangianFull_def, ADMM.admmAugLagrangian_eq]
  simp only [neg_apply, ContinuousLinearMap.id_apply, sub_zero,
    neg_add_eq_sub, ← EReal.coe_add, add_assoc]

/-- Bridge connecting `augLagrangianRed` to `ADMM.admmAugLagrangian` on `EuclideanSpace ℝ E`
with `A = -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ E)`,
`B = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ E)`, and `c = 0`. -/
theorem augLagrangianRed_eq_admmAugLagrangian (φ : EuclideanSpace ℝ E → ℝ) (α : ℝ)
    (adj : E → Finset E) (s : E → E → ℝ) (ρ : ℝ) (v w lam : EuclideanSpace ℝ E) :
    (augLagrangianRed φ α adj s ρ v w lam : EReal) =
      ADMM.admmAugLagrangian (fun v' : EuclideanSpace ℝ E ↦ (φ v' : EReal))
        (fun w' : EuclideanSpace ℝ E ↦ (discreteTV α adj s w' : EReal))
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ E))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ E))
        0 ρ v w lam := by
  rw [augLagrangianRed_def, ADMM.admmAugLagrangian_eq]
  simp only [neg_apply, ContinuousLinearMap.id_apply, sub_zero,
    neg_add_eq_sub, ← EReal.coe_add, add_assoc]

/-- At zero penalty `ρ = 0`, `augLagrangianRed` coincides with `ADMM.admmLagrangian` under
`A = -ContinuousLinearMap.id`, `B = ContinuousLinearMap.id`, `c = 0`. -/
theorem augLagrangianRed_zero_penalty_eq_admmLagrangian (φ : EuclideanSpace ℝ E → ℝ) (α : ℝ)
    (adj : E → Finset E) (s : E → E → ℝ) (v w lam : EuclideanSpace ℝ E) :
    (augLagrangianRed φ α adj s 0 v w lam : EReal) =
      ADMM.admmLagrangian (fun v' : EuclideanSpace ℝ E ↦ (φ v' : EReal))
        (fun w' : EuclideanSpace ℝ E ↦ (discreteTV α adj s w' : EReal))
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ E))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ E))
        0 v w lam := by
  rw [augLagrangianRed_eq_admmAugLagrangian, ADMM.admmAugLagrangian_zero_penalty]

/-- Exact bridge between `ADMM.admmDualUpdate` (with `A = -id`, `B = id`, `c = 0`) and the
Algorithm 1 multiplier update `lam + ρ • (w - v)` (`sn-article.tex`, line 320). -/
theorem admmDualUpdate_eq_add_smul (ρ : ℝ) (v w lam : EuclideanSpace ℝ E) :
    ADMM.admmDualUpdate (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ E))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ E)) 0 ρ v w lam =
      lam + ρ • (w - v) := by
  simp only [ADMM.admmDualUpdate_def, neg_apply,
    ContinuousLinearMap.id_apply, sub_zero, neg_add_eq_sub]

/-- Dual ascent identity expressed directly via `ADMM.admmDualUpdate`. -/
theorem augLagrangianRed_admmDualUpdate (φ : EuclideanSpace ℝ E → ℝ) (α : ℝ)
    (adj : E → Finset E) (s : E → E → ℝ) (ρ : ℝ) (v w lam : EuclideanSpace ℝ E) :
    augLagrangianRed φ α adj s ρ v w
          (ADMM.admmDualUpdate (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ E))
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ E)) 0 ρ v w lam) -
        augLagrangianRed φ α adj s ρ v w lam =
      ρ * ‖w - v‖ ^ 2 := by
  rw [admmDualUpdate_eq_add_smul, augLagrangianRed_dual_update]

end FullAndReducedAugLag

/-! #### Subproblem 1 (`Cont`): Continuous Relaxed PDE-Constrained Subproblem -/

section ContSubproblem
variable {E N : Type*} [Fintype E] [Fintype N]

section ExplicitCont
variable (A : EuclideanSpace ℝ E → Matrix N N ℝ) (f : EuclideanSpace ℝ N)
  (φ : EuclideanSpace ℝ E → ℝ) (vMax ρ : ℝ) (wBar lamBar : EuclideanSpace ℝ E)

/-- Appendix unscaled state-explicit objective of the continuous ADMM subproblem `Cont(v; w̄, λ̄)`
(counterpart to `sn-article.tex`, lines 389–392, 437–438). -/
noncomputable def contSubprobObj (u : EuclideanSpace ℝ N) (v : EuclideanSpace ℝ E) : ℝ :=
  ⟪f, u⟫_ℝ + ⟪lamBar, wBar - v⟫_ℝ + (ρ / 2) * ‖wBar - v‖ ^ 2
lemma contSubprobObj_def (u : EuclideanSpace ℝ N) (v : EuclideanSpace ℝ E) :
    contSubprobObj f ρ wBar lamBar u v =
      ⟪f, u⟫_ℝ + ⟪lamBar, wBar - v⟫_ℝ + (ρ / 2) * ‖wBar - v‖ ^ 2 := rfl
@[simp, grind =] lemma contSubprobObj_apply (u : EuclideanSpace ℝ N) (v : EuclideanSpace ℝ E) :
    contSubprobObj f ρ wBar lamBar u v =
      ⟪f, u⟫_ℝ + ⟪lamBar, wBar - v⟫_ℝ + (ρ / 2) * ‖wBar - v‖ ^ 2 := rfl

/-- Section 2 state-explicit objective of the continuous ADMM subproblem `Cont(v; w̄, λ̄)`
(`sn-article.tex`, Eq. `(5)` `\label{eq:subprob1}`, lines 260–269). -/
noncomputable def contSubprobSec2Obj (u : EuclideanSpace ℝ N) (v : EuclideanSpace ℝ E) : ℝ :=
  ⟪f, u⟫_ℝ + (ρ / 2) * ‖wBar - v - lamBar‖ ^ 2
lemma contSubprobSec2Obj_def (u : EuclideanSpace ℝ N) (v : EuclideanSpace ℝ E) :
    contSubprobSec2Obj f ρ wBar lamBar u v =
      ⟪f, u⟫_ℝ + (ρ / 2) * ‖wBar - v - lamBar‖ ^ 2 := rfl
@[simp, grind =] lemma contSubprobSec2Obj_apply (u : EuclideanSpace ℝ N) (v : EuclideanSpace ℝ E) :
    contSubprobSec2Obj f ρ wBar lamBar u v =
      ⟪f, u⟫_ℝ + (ρ / 2) * ‖wBar - v - lamBar‖ ^ 2 := rfl

/-- Appendix unscaled reduced-space objective of the continuous ADMM subproblem `Cont(v; w̄, λ̄)`.
-/
noncomputable def contSubprobRedObj (v : EuclideanSpace ℝ E) : ℝ :=
  φ v + ⟪lamBar, wBar - v⟫_ℝ + (ρ / 2) * ‖wBar - v‖ ^ 2
lemma contSubprobRedObj_def (v : EuclideanSpace ℝ E) :
    contSubprobRedObj φ ρ wBar lamBar v =
      φ v + ⟪lamBar, wBar - v⟫_ℝ + (ρ / 2) * ‖wBar - v‖ ^ 2 := rfl
@[simp, grind =] lemma contSubprobRedObj_apply (v : EuclideanSpace ℝ E) :
    contSubprobRedObj φ ρ wBar lamBar v =
      φ v + ⟪lamBar, wBar - v⟫_ℝ + (ρ / 2) * ‖wBar - v‖ ^ 2 := rfl

/-- Section 2 reduced-space objective of the continuous ADMM subproblem `Cont(v; w̄, λ̄)`
(`sn-article.tex`, Eq. `(5)` `\label{eq:subprob1}`, lines 260–269). -/
noncomputable def contSubprobSec2RedObj (v : EuclideanSpace ℝ E) : ℝ :=
  φ v + (ρ / 2) * ‖wBar - v - lamBar‖ ^ 2
lemma contSubprobSec2RedObj_def (v : EuclideanSpace ℝ E) :
    contSubprobSec2RedObj φ ρ wBar lamBar v =
      φ v + (ρ / 2) * ‖wBar - v - lamBar‖ ^ 2 := rfl
@[simp, grind =] lemma contSubprobSec2RedObj_apply (v : EuclideanSpace ℝ E) :
    contSubprobSec2RedObj φ ρ wBar lamBar v =
      φ v + (ρ / 2) * ‖wBar - v - lamBar‖ ^ 2 := rfl

/-- Global optimality for the Appendix unscaled state-explicit continuous ADMM subproblem
`Cont(v; w̄, λ̄)`. -/
def IsContSubprobOpt (uStar : EuclideanSpace ℝ N) (vStar : EuclideanSpace ℝ E) : Prop :=
  IsStateSol A f vStar uStar ∧ vStar ∈ relaxedFeasibleSet vMax ∧
    ∀ (u : EuclideanSpace ℝ N) (v : EuclideanSpace ℝ E),
      IsStateSol A f v u → v ∈ relaxedFeasibleSet vMax →
        contSubprobObj f ρ wBar lamBar uStar vStar ≤ contSubprobObj f ρ wBar lamBar u v
lemma isContSubprobOpt_def (uStar : EuclideanSpace ℝ N) (vStar : EuclideanSpace ℝ E) :
    IsContSubprobOpt A f vMax ρ wBar lamBar uStar vStar =
      (IsStateSol A f vStar uStar ∧ vStar ∈ relaxedFeasibleSet vMax ∧
        ∀ u v, IsStateSol A f v u → v ∈ relaxedFeasibleSet vMax →
          contSubprobObj f ρ wBar lamBar uStar vStar ≤ contSubprobObj f ρ wBar lamBar u v) := rfl

/-- Global optimality for the Section 2 state-explicit continuous ADMM subproblem `Cont(v; w̄, λ̄)`
(`sn-article.tex`, Eq. `(5)` `\label{eq:subprob1}`, lines 260–269). -/
def IsContSubprobSec2Opt (uStar : EuclideanSpace ℝ N) (vStar : EuclideanSpace ℝ E) : Prop :=
  IsStateSol A f vStar uStar ∧ vStar ∈ relaxedFeasibleSet vMax ∧
    ∀ (u : EuclideanSpace ℝ N) (v : EuclideanSpace ℝ E),
      IsStateSol A f v u → v ∈ relaxedFeasibleSet vMax →
        contSubprobSec2Obj f ρ wBar lamBar uStar vStar ≤
          contSubprobSec2Obj f ρ wBar lamBar u v
lemma isContSubprobSec2Opt_def (uStar : EuclideanSpace ℝ N) (vStar : EuclideanSpace ℝ E) :
    IsContSubprobSec2Opt A f vMax ρ wBar lamBar uStar vStar =
      (IsStateSol A f vStar uStar ∧ vStar ∈ relaxedFeasibleSet vMax ∧
        ∀ u v, IsStateSol A f v u → v ∈ relaxedFeasibleSet vMax →
          contSubprobSec2Obj f ρ wBar lamBar uStar vStar ≤
            contSubprobSec2Obj f ρ wBar lamBar u v) := rfl

/-- Global optimality for the Appendix unscaled reduced-space continuous ADMM subproblem
`Cont(v; w̄, λ̄)`. -/
def IsContRedSubprobOpt (vStar : EuclideanSpace ℝ E) : Prop :=
  vStar ∈ relaxedFeasibleSet vMax ∧ ∀ v ∈ relaxedFeasibleSet vMax,
    contSubprobRedObj φ ρ wBar lamBar vStar ≤ contSubprobRedObj φ ρ wBar lamBar v
lemma isContRedSubprobOpt_def (vStar : EuclideanSpace ℝ E) :
    IsContRedSubprobOpt φ vMax ρ wBar lamBar vStar =
      (vStar ∈ relaxedFeasibleSet vMax ∧ ∀ v ∈ relaxedFeasibleSet vMax,
        contSubprobRedObj φ ρ wBar lamBar vStar ≤ contSubprobRedObj φ ρ wBar lamBar v) := rfl

/-- Global optimality for the Section 2 reduced-space continuous ADMM subproblem `Cont(v; w̄, λ̄)`
(`sn-article.tex`, Eq. `(5)` `\label{eq:subprob1}`, lines 260–269). -/
def IsContRedSubprobSec2Opt (vStar : EuclideanSpace ℝ E) : Prop :=
  vStar ∈ relaxedFeasibleSet vMax ∧ ∀ v ∈ relaxedFeasibleSet vMax,
    contSubprobSec2RedObj φ ρ wBar lamBar vStar ≤ contSubprobSec2RedObj φ ρ wBar lamBar v
lemma isContRedSubprobSec2Opt_def (vStar : EuclideanSpace ℝ E) :
    IsContRedSubprobSec2Opt φ vMax ρ wBar lamBar vStar =
      (vStar ∈ relaxedFeasibleSet vMax ∧ ∀ v ∈ relaxedFeasibleSet vMax,
        contSubprobSec2RedObj φ ρ wBar lamBar vStar ≤
          contSubprobSec2RedObj φ ρ wBar lamBar v) := rfl

end ExplicitCont

@[simp, grind =] lemma isContSubprobOpt_iff {A : EuclideanSpace ℝ E → Matrix N N ℝ}
    {f : EuclideanSpace ℝ N} {vMax ρ : ℝ} {wBar lamBar : EuclideanSpace ℝ E}
    {uStar : EuclideanSpace ℝ N} {vStar : EuclideanSpace ℝ E} :
    IsContSubprobOpt A f vMax ρ wBar lamBar uStar vStar ↔
      IsStateSol A f vStar uStar ∧ vStar ∈ relaxedFeasibleSet vMax ∧
        ∀ u v, IsStateSol A f v u → v ∈ relaxedFeasibleSet vMax →
          contSubprobObj f ρ wBar lamBar uStar vStar ≤ contSubprobObj f ρ wBar lamBar u v :=
  Iff.rfl

@[simp, grind =] lemma isContSubprobSec2Opt_iff {A : EuclideanSpace ℝ E → Matrix N N ℝ}
    {f : EuclideanSpace ℝ N} {vMax ρ : ℝ} {wBar lamBar : EuclideanSpace ℝ E}
    {uStar : EuclideanSpace ℝ N} {vStar : EuclideanSpace ℝ E} :
    IsContSubprobSec2Opt A f vMax ρ wBar lamBar uStar vStar ↔
      IsStateSol A f vStar uStar ∧ vStar ∈ relaxedFeasibleSet vMax ∧
        ∀ u v, IsStateSol A f v u → v ∈ relaxedFeasibleSet vMax →
          contSubprobSec2Obj f ρ wBar lamBar uStar vStar ≤
            contSubprobSec2Obj f ρ wBar lamBar u v :=
  Iff.rfl

@[simp, grind =] lemma isContRedSubprobOpt_iff {φ : EuclideanSpace ℝ E → ℝ} {vMax ρ : ℝ}
    {wBar lamBar vStar : EuclideanSpace ℝ E} :
    IsContRedSubprobOpt φ vMax ρ wBar lamBar vStar ↔ vStar ∈ relaxedFeasibleSet vMax ∧
      ∀ v ∈ relaxedFeasibleSet vMax,
        contSubprobRedObj φ ρ wBar lamBar vStar ≤ contSubprobRedObj φ ρ wBar lamBar v := Iff.rfl

@[simp, grind =] lemma isContRedSubprobSec2Opt_iff {φ : EuclideanSpace ℝ E → ℝ} {vMax ρ : ℝ}
    {wBar lamBar vStar : EuclideanSpace ℝ E} :
    IsContRedSubprobSec2Opt φ vMax ρ wBar lamBar vStar ↔ vStar ∈ relaxedFeasibleSet vMax ∧
      ∀ v ∈ relaxedFeasibleSet vMax,
        contSubprobSec2RedObj φ ρ wBar lamBar vStar ≤
          contSubprobSec2RedObj φ ρ wBar lamBar v :=
  Iff.rfl

/-- Decomposition of `augLagrangianFull` into `contSubprobObj` plus `discreteTV α adj s wBar`. -/
theorem augLagrangianFull_eq_contSubprobObj_add_discreteTV (f : EuclideanSpace ℝ N) (α : ℝ)
    (adj : E → Finset E) (s : E → E → ℝ) (ρ : ℝ) (u : EuclideanSpace ℝ N)
    (v wBar lamBar : EuclideanSpace ℝ E) :
    augLagrangianFull f α adj s ρ u v wBar lamBar =
      contSubprobObj f ρ wBar lamBar u v + discreteTV α adj s wBar := by
  rw [augLagrangianFull_def, contSubprobObj_def]; ring

/-- Decomposition of `augLagrangianRed` into `contSubprobRedObj` plus `discreteTV α adj s wBar`. -/
theorem augLagrangianRed_eq_contSubprobRedObj_add_discreteTV (φ : EuclideanSpace ℝ E → ℝ) (α : ℝ)
    (adj : E → Finset E) (s : E → E → ℝ) (ρ : ℝ) (v wBar lamBar : EuclideanSpace ℝ E) :
    augLagrangianRed φ α adj s ρ v wBar lamBar =
      contSubprobRedObj φ ρ wBar lamBar v + discreteTV α adj s wBar := by
  rw [augLagrangianRed_def, contSubprobRedObj_def]; ring

/-- Evaluating `contSubprobObj` at `reducedState A f v` yields `contSubprobRedObj`. -/
theorem contSubprobObj_reducedState [DecidableEq N] (A : EuclideanSpace ℝ E → Matrix N N ℝ)
    (f : EuclideanSpace ℝ N) (ρ : ℝ) (wBar lamBar v : EuclideanSpace ℝ E) :
    contSubprobObj f ρ wBar lamBar (reducedState A f v) v =
      contSubprobRedObj (reducedCompliance A f) ρ wBar lamBar v := rfl

/-- `IsContSubprobOpt` is equivalent to minimizing `augLagrangianFull f α adj s ρ · · wBar lamBar`
over pairs `(u, v)` satisfying `IsStateSol A f v u` and `v ∈ relaxedFeasibleSet vMax`
(Appendix unscaled counterpart to Eq. `(5)` `\label{eq:subprob1}`, `sn-article.tex`,
lines 389–392, 437–438, and 260–269). -/
theorem isContSubprobOpt_iff_augLagrangianFull_le (A : EuclideanSpace ℝ E → Matrix N N ℝ)
    (f : EuclideanSpace ℝ N) (α : ℝ) (adj : E → Finset E) (s : E → E → ℝ) (vMax ρ : ℝ)
    (wBar lamBar : EuclideanSpace ℝ E) (uStar : EuclideanSpace ℝ N)
    (vStar : EuclideanSpace ℝ E) :
    IsContSubprobOpt A f vMax ρ wBar lamBar uStar vStar ↔
      IsStateSol A f vStar uStar ∧ vStar ∈ relaxedFeasibleSet vMax ∧
        ∀ (u : EuclideanSpace ℝ N) (v : EuclideanSpace ℝ E),
          IsStateSol A f v u → v ∈ relaxedFeasibleSet vMax →
            augLagrangianFull f α adj s ρ uStar vStar wBar lamBar ≤
              augLagrangianFull f α adj s ρ u v wBar lamBar := by
  simp only [isContSubprobOpt_iff, augLagrangianFull_eq_contSubprobObj_add_discreteTV,
    add_le_add_iff_right]

/-- `IsContRedSubprobOpt` is equivalent to minimizing `augLagrangianRed φ α adj s ρ · wBar lamBar`
over `relaxedFeasibleSet vMax`. -/
theorem isContRedSubprobOpt_iff_augLagrangianRed_le (φ : EuclideanSpace ℝ E → ℝ) (α : ℝ)
    (adj : E → Finset E) (s : E → E → ℝ) (vMax ρ : ℝ) (wBar lamBar vStar : EuclideanSpace ℝ E) :
    IsContRedSubprobOpt φ vMax ρ wBar lamBar vStar ↔ vStar ∈ relaxedFeasibleSet vMax ∧
      ∀ v ∈ relaxedFeasibleSet vMax, augLagrangianRed φ α adj s ρ vStar wBar lamBar ≤
        augLagrangianRed φ α adj s ρ v wBar lamBar := by
  simp only [isContRedSubprobOpt_iff, augLagrangianRed_eq_contSubprobRedObj_add_discreteTV,
    add_le_add_iff_right]

/-- Exact equivalence between the state-explicit and reduced-space continuous ADMM subproblems
whenever `A v` is nonsingular on `relaxedFeasibleSet vMax`. -/
theorem isContSubprobOpt_iff_isContRedSubprobOpt [DecidableEq N]
    {A : EuclideanSpace ℝ E → Matrix N N ℝ} {f : EuclideanSpace ℝ N} {vMax ρ : ℝ}
    (hUnit : ∀ v ∈ relaxedFeasibleSet vMax, IsUnit (A v))
    {wBar lamBar : EuclideanSpace ℝ E} {uStar : EuclideanSpace ℝ N}
    {vStar : EuclideanSpace ℝ E} :
    IsContSubprobOpt A f vMax ρ wBar lamBar uStar vStar ↔
      uStar = reducedState A f vStar ∧
        IsContRedSubprobOpt (reducedCompliance A f) vMax ρ wBar lamBar vStar := by
  rw [isContSubprobOpt_iff, isContRedSubprobOpt_iff]
  refine ⟨fun ⟨huStar, hvStar, hOpt⟩ ↦ ?_, fun ⟨hEq, hvStar, hOpt⟩ ↦ ?_⟩
  · have hEq := (isStateSol_iff_eq_reducedState (hUnit vStar hvStar)).mp huStar
    subst hEq; exact ⟨rfl, hvStar, fun v hv ↦
      hOpt (reducedState A f v) v (isStateSol_reducedState (hUnit v hv)) hv⟩
  · subst hEq; refine ⟨isStateSol_reducedState (hUnit vStar hvStar), hvStar, fun u v hu hv ↦ ?_⟩
    rw [(isStateSol_iff_eq_reducedState (hUnit v hv)).mp hu]; exact hOpt v hv

/-- Existence of an optimal solution to the reduced continuous ADMM subproblem whenever `0 ≤ vMax`
and `φ` is continuous on `relaxedFeasibleSet vMax`. -/
theorem exists_isContRedSubprobOpt {φ : EuclideanSpace ℝ E → ℝ} {vMax : ℝ} (hv : 0 ≤ vMax)
    (hφ : ContinuousOn φ (relaxedFeasibleSet vMax)) (ρ : ℝ) (wBar lamBar : EuclideanSpace ℝ E) :
    ∃ vStar : EuclideanSpace ℝ E, IsContRedSubprobOpt φ vMax ρ wBar lamBar vStar := by
  have hContObj : ContinuousOn (contSubprobRedObj φ ρ wBar lamBar) (relaxedFeasibleSet vMax) :=
    (hφ.add (continuousOn_const.inner (continuousOn_const.sub continuousOn_id))).add
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).norm.pow 2))
  obtain ⟨vStar, hvStar, hMin⟩ :=
    (isCompact_relaxedFeasibleSet vMax).exists_isMinOn (relaxedFeasibleSet_nonempty hv) hContObj
  exact ⟨vStar, hvStar, fun v hvMem ↦ isMinOn_iff.mp hMin v hvMem⟩

/-- Existence of an optimal state-control pair for the state-explicit continuous ADMM subproblem
whenever `0 ≤ vMax` and `A` is continuous and nonsingular on `relaxedFeasibleSet vMax`. -/
theorem exists_isContSubprobOpt [DecidableEq N] {A : EuclideanSpace ℝ E → Matrix N N ℝ}
    (f : EuclideanSpace ℝ N) {vMax : ℝ} (hv : 0 ≤ vMax)
    (hCont : ContinuousOn A (relaxedFeasibleSet vMax))
    (hUnit : ∀ v ∈ relaxedFeasibleSet vMax, IsUnit (A v))
    (ρ : ℝ) (wBar lamBar : EuclideanSpace ℝ E) :
    ∃ (uStar : EuclideanSpace ℝ N) (vStar : EuclideanSpace ℝ E),
      IsContSubprobOpt A f vMax ρ wBar lamBar uStar vStar := by
  obtain ⟨vStar, hvStar⟩ := exists_isContRedSubprobOpt hv
    (continuousOn_reducedCompliance f hCont hUnit) ρ wBar lamBar
  exact ⟨reducedState A f vStar, vStar,
    (isContSubprobOpt_iff_isContRedSubprobOpt hUnit).mpr ⟨rfl, hvStar⟩⟩

/-- Exact quadratic shift relating `contSubprobSec2Obj` to `contSubprobObj` at the negated
rescaled multiplier `-(ρ • lamBar)`. -/
theorem contSubprobSec2Obj_eq_add (f : EuclideanSpace ℝ N) (ρ : ℝ)
    (wBar lamBar : EuclideanSpace ℝ E) (u : EuclideanSpace ℝ N) (v : EuclideanSpace ℝ E) :
    contSubprobSec2Obj f ρ wBar lamBar u v =
      contSubprobObj f ρ wBar (-(ρ • lamBar)) u v + (ρ / 2) * ‖lamBar‖ ^ 2 := by
  rw [contSubprobSec2Obj_def, contSubprobObj_def, norm_sub_sq_real (wBar - v) lamBar,
    inner_neg_left, real_inner_smul_left, real_inner_comm (wBar - v) lamBar]
  ring

/-- Exact quadratic shift relating `contSubprobSec2RedObj` to `contSubprobRedObj` at the negated
rescaled multiplier `-(ρ • lamBar)`. -/
theorem contSubprobSec2RedObj_eq_add (φ : EuclideanSpace ℝ E → ℝ) (ρ : ℝ)
    (wBar lamBar v : EuclideanSpace ℝ E) :
    contSubprobSec2RedObj φ ρ wBar lamBar v =
      contSubprobRedObj φ ρ wBar (-(ρ • lamBar)) v + (ρ / 2) * ‖lamBar‖ ^ 2 := by
  rw [contSubprobSec2RedObj_def, contSubprobRedObj_def, norm_sub_sq_real (wBar - v) lamBar,
    inner_neg_left, real_inner_smul_left, real_inner_comm (wBar - v) lamBar]
  ring

/-- `IsContSubprobSec2Opt` coincides with `IsContSubprobOpt` at the negated rescaled multiplier
`-(ρ • lamBar)`. -/
theorem isContSubprobSec2Opt_iff_isContSubprobOpt_neg_smul
    {A : EuclideanSpace ℝ E → Matrix N N ℝ} {f : EuclideanSpace ℝ N} {vMax ρ : ℝ}
    {wBar lamBar : EuclideanSpace ℝ E} {uStar : EuclideanSpace ℝ N}
    {vStar : EuclideanSpace ℝ E} :
    IsContSubprobSec2Opt A f vMax ρ wBar lamBar uStar vStar ↔
      IsContSubprobOpt A f vMax ρ wBar (-(ρ • lamBar)) uStar vStar := by
  simp only [isContSubprobSec2Opt_iff, isContSubprobOpt_iff, contSubprobSec2Obj_eq_add,
    add_le_add_iff_right]

/-- `IsContRedSubprobSec2Opt` coincides with `IsContRedSubprobOpt` at the negated rescaled
multiplier `-(ρ • lamBar)`. -/
theorem isContRedSubprobSec2Opt_iff_isContRedSubprobOpt_neg_smul
    {φ : EuclideanSpace ℝ E → ℝ} {vMax ρ : ℝ} {wBar lamBar vStar : EuclideanSpace ℝ E} :
    IsContRedSubprobSec2Opt φ vMax ρ wBar lamBar vStar ↔
      IsContRedSubprobOpt φ vMax ρ wBar (-(ρ • lamBar)) vStar := by
  simp only [isContRedSubprobSec2Opt_iff, isContRedSubprobOpt_iff,
    contSubprobSec2RedObj_eq_add, add_le_add_iff_right]

private lemma augLagrangianSec2Full_neg_eq_contSubprobSec2Obj_add (f : EuclideanSpace ℝ N)
    (α : ℝ) (adj : E → Finset E) (s : E → E → ℝ) (ρ : ℝ) (u : EuclideanSpace ℝ N)
    (v wBar lamBar : EuclideanSpace ℝ E) :
    augLagrangianSec2Full f α adj s ρ u v wBar (-lamBar) =
      contSubprobSec2Obj f ρ wBar lamBar u v +
        (discreteTV α adj s wBar - (ρ / 2) * ‖lamBar‖ ^ 2) := by
  rw [augLagrangianSec2Full_def, contSubprobSec2Obj_def, ← sub_eq_add_neg (wBar - v) lamBar,
    norm_neg]
  ring

/-- `IsContSubprobSec2Opt` is equivalent to minimizing `augLagrangianSec2Full` at `-lamBar`
over pairs `(u, v)` satisfying `IsStateSol A f v u` and `v ∈ relaxedFeasibleSet vMax`,
exposing the sign flip between Eq. `(4)` (`‖w - v + λ‖²`) and Eq. `(5)` (`‖w̄ - v - λ̄‖²`) in
`sn-article.tex` (lines 250–269). -/
theorem isContSubprobSec2Opt_iff_augLagrangianSec2Full_neg_le
    (A : EuclideanSpace ℝ E → Matrix N N ℝ) (f : EuclideanSpace ℝ N) (α : ℝ)
    (adj : E → Finset E) (s : E → E → ℝ) (vMax ρ : ℝ) (wBar lamBar : EuclideanSpace ℝ E)
    (uStar : EuclideanSpace ℝ N) (vStar : EuclideanSpace ℝ E) :
    IsContSubprobSec2Opt A f vMax ρ wBar lamBar uStar vStar ↔
      IsStateSol A f vStar uStar ∧ vStar ∈ relaxedFeasibleSet vMax ∧
        ∀ (u : EuclideanSpace ℝ N) (v : EuclideanSpace ℝ E),
          IsStateSol A f v u → v ∈ relaxedFeasibleSet vMax →
            augLagrangianSec2Full f α adj s ρ uStar vStar wBar (-lamBar) ≤
              augLagrangianSec2Full f α adj s ρ u v wBar (-lamBar) := by
  simp only [isContSubprobSec2Opt_iff, augLagrangianSec2Full_neg_eq_contSubprobSec2Obj_add,
    add_le_add_iff_right]

/-- Exact equivalence between the state-explicit and reduced-space Section 2 continuous ADMM
subproblems whenever `A v` is nonsingular on `relaxedFeasibleSet vMax`. -/
theorem isContSubprobSec2Opt_iff_isContRedSubprobSec2Opt [DecidableEq N]
    {A : EuclideanSpace ℝ E → Matrix N N ℝ} {f : EuclideanSpace ℝ N} {vMax ρ : ℝ}
    (hUnit : ∀ v ∈ relaxedFeasibleSet vMax, IsUnit (A v))
    {wBar lamBar : EuclideanSpace ℝ E} {uStar : EuclideanSpace ℝ N}
    {vStar : EuclideanSpace ℝ E} :
    IsContSubprobSec2Opt A f vMax ρ wBar lamBar uStar vStar ↔
      uStar = reducedState A f vStar ∧
        IsContRedSubprobSec2Opt (reducedCompliance A f) vMax ρ wBar lamBar vStar := by
  rw [isContSubprobSec2Opt_iff_isContSubprobOpt_neg_smul,
    isContRedSubprobSec2Opt_iff_isContRedSubprobOpt_neg_smul]
  exact isContSubprobOpt_iff_isContRedSubprobOpt hUnit

/-- Existence of an optimal solution to the Section 2 reduced continuous ADMM subproblem whenever
`0 ≤ vMax` and `φ` is continuous on `relaxedFeasibleSet vMax`. -/
theorem exists_isContRedSubprobSec2Opt {φ : EuclideanSpace ℝ E → ℝ} {vMax : ℝ} (hv : 0 ≤ vMax)
    (hφ : ContinuousOn φ (relaxedFeasibleSet vMax)) (ρ : ℝ)
    (wBar lamBar : EuclideanSpace ℝ E) :
    ∃ vStar : EuclideanSpace ℝ E, IsContRedSubprobSec2Opt φ vMax ρ wBar lamBar vStar := by
  obtain ⟨vStar, hvStar⟩ := exists_isContRedSubprobOpt hv hφ ρ wBar (-(ρ • lamBar))
  exact ⟨vStar, isContRedSubprobSec2Opt_iff_isContRedSubprobOpt_neg_smul.mpr hvStar⟩

/-- Existence of an optimal state-control pair for the Section 2 state-explicit continuous ADMM
subproblem whenever `0 ≤ vMax` and `A` is continuous and nonsingular on `relaxedFeasibleSet vMax`.
-/
theorem exists_isContSubprobSec2Opt [DecidableEq N] {A : EuclideanSpace ℝ E → Matrix N N ℝ}
    (f : EuclideanSpace ℝ N) {vMax : ℝ} (hv : 0 ≤ vMax)
    (hCont : ContinuousOn A (relaxedFeasibleSet vMax))
    (hUnit : ∀ v ∈ relaxedFeasibleSet vMax, IsUnit (A v))
    (ρ : ℝ) (wBar lamBar : EuclideanSpace ℝ E) :
    ∃ (uStar : EuclideanSpace ℝ N) (vStar : EuclideanSpace ℝ E),
      IsContSubprobSec2Opt A f vMax ρ wBar lamBar uStar vStar := by
  obtain ⟨uStar, vStar, hOpt⟩ := exists_isContSubprobOpt f hv hCont hUnit ρ wBar (-(ρ • lamBar))
  exact ⟨uStar, vStar, isContSubprobSec2Opt_iff_isContSubprobOpt_neg_smul.mpr hOpt⟩

end ContSubproblem

/-! #### Subproblem 2 (`Disc`): Discrete TV-Regularized Binary Subproblem -/

section DiscSubproblem
variable {E N : Type*} [Fintype E] [Fintype N]

section ExplicitDisc
variable (α : ℝ) (adj : E → Finset E) (s : E → E → ℝ) (vMax ρ : ℝ)
  (vBar lamBar : EuclideanSpace ℝ E)

/-- Appendix unscaled objective of the discrete ADMM subproblem `Disc(w; v̄, λ̄)`
(counterpart to `sn-article.tex`, lines 389–392, 437–438). -/
noncomputable def discSubprobObj (w : EuclideanSpace ℝ E) : ℝ :=
  discreteTV α adj s w + ⟪lamBar, w - vBar⟫_ℝ + (ρ / 2) * ‖w - vBar‖ ^ 2
lemma discSubprobObj_def (w : EuclideanSpace ℝ E) : discSubprobObj α adj s ρ vBar lamBar w =
    discreteTV α adj s w + ⟪lamBar, w - vBar⟫_ℝ + (ρ / 2) * ‖w - vBar‖ ^ 2 := rfl
@[simp, grind =] lemma discSubprobObj_apply (w : EuclideanSpace ℝ E) :
    discSubprobObj α adj s ρ vBar lamBar w =
      discreteTV α adj s w + ⟪lamBar, w - vBar⟫_ℝ + (ρ / 2) * ‖w - vBar‖ ^ 2 := rfl

/-- Section 2 objective of the discrete ADMM subproblem `Disc(w; v̄, λ̄)` (`sn-article.tex`,
Eq. `(6)` `\label{eq:subproblem2}`, lines 274–285). -/
noncomputable def discSubprobSec2Obj (w : EuclideanSpace ℝ E) : ℝ :=
  discreteTV α adj s w + (ρ / 2) * ‖w - vBar - lamBar‖ ^ 2
lemma discSubprobSec2Obj_def (w : EuclideanSpace ℝ E) :
    discSubprobSec2Obj α adj s ρ vBar lamBar w =
      discreteTV α adj s w + (ρ / 2) * ‖w - vBar - lamBar‖ ^ 2 := rfl
@[simp, grind =] lemma discSubprobSec2Obj_apply (w : EuclideanSpace ℝ E) :
    discSubprobSec2Obj α adj s ρ vBar lamBar w =
      discreteTV α adj s w + (ρ / 2) * ‖w - vBar - lamBar‖ ^ 2 := rfl

/-- Global optimality for the Appendix unscaled discrete ADMM subproblem `Disc(w; v̄, λ̄)`. -/
def IsDiscSubprobOpt (wStar : EuclideanSpace ℝ E) : Prop :=
  wStar ∈ discreteFeasibleSet vMax ∧ ∀ w ∈ discreteFeasibleSet vMax,
    discSubprobObj α adj s ρ vBar lamBar wStar ≤ discSubprobObj α adj s ρ vBar lamBar w
lemma isDiscSubprobOpt_def (wStar : EuclideanSpace ℝ E) :
    IsDiscSubprobOpt α adj s vMax ρ vBar lamBar wStar = (wStar ∈ discreteFeasibleSet vMax ∧
      ∀ w ∈ discreteFeasibleSet vMax,
        discSubprobObj α adj s ρ vBar lamBar wStar ≤ discSubprobObj α adj s ρ vBar lamBar w) := rfl

/-- Global optimality for the Section 2 discrete ADMM subproblem `Disc(w; v̄, λ̄)`
(`sn-article.tex`, Eq. `(6)` `\label{eq:subproblem2}`, lines 274–285). -/
def IsDiscSubprobSec2Opt (wStar : EuclideanSpace ℝ E) : Prop :=
  wStar ∈ discreteFeasibleSet vMax ∧ ∀ w ∈ discreteFeasibleSet vMax,
    discSubprobSec2Obj α adj s ρ vBar lamBar wStar ≤
      discSubprobSec2Obj α adj s ρ vBar lamBar w
lemma isDiscSubprobSec2Opt_def (wStar : EuclideanSpace ℝ E) :
    IsDiscSubprobSec2Opt α adj s vMax ρ vBar lamBar wStar = (wStar ∈ discreteFeasibleSet vMax ∧
      ∀ w ∈ discreteFeasibleSet vMax,
        discSubprobSec2Obj α adj s ρ vBar lamBar wStar ≤
          discSubprobSec2Obj α adj s ρ vBar lamBar w) := rfl

end ExplicitDisc

@[simp, grind =] lemma isDiscSubprobOpt_iff {α : ℝ} {adj : E → Finset E} {s : E → E → ℝ}
    {vMax ρ : ℝ} {vBar lamBar wStar : EuclideanSpace ℝ E} :
    IsDiscSubprobOpt α adj s vMax ρ vBar lamBar wStar ↔ wStar ∈ discreteFeasibleSet vMax ∧
      ∀ w ∈ discreteFeasibleSet vMax,
        discSubprobObj α adj s ρ vBar lamBar wStar ≤ discSubprobObj α adj s ρ vBar lamBar w :=
  Iff.rfl

@[simp, grind =] lemma isDiscSubprobSec2Opt_iff {α : ℝ} {adj : E → Finset E} {s : E → E → ℝ}
    {vMax ρ : ℝ} {vBar lamBar wStar : EuclideanSpace ℝ E} :
    IsDiscSubprobSec2Opt α adj s vMax ρ vBar lamBar wStar ↔ wStar ∈ discreteFeasibleSet vMax ∧
      ∀ w ∈ discreteFeasibleSet vMax,
        discSubprobSec2Obj α adj s ρ vBar lamBar wStar ≤
          discSubprobSec2Obj α adj s ρ vBar lamBar w :=
  Iff.rfl

/-- Decomposition of `augLagrangianFull` into `⟪f, u⟫_ℝ` plus `discSubprobObj`. -/
theorem augLagrangianFull_eq_inner_add_discSubprobObj (f : EuclideanSpace ℝ N) (α : ℝ)
    (adj : E → Finset E) (s : E → E → ℝ) (ρ : ℝ) (u : EuclideanSpace ℝ N)
    (vBar w lamBar : EuclideanSpace ℝ E) :
    augLagrangianFull f α adj s ρ u vBar w lamBar =
      ⟪f, u⟫_ℝ + discSubprobObj α adj s ρ vBar lamBar w := by
  rw [augLagrangianFull_def, discSubprobObj_def]; ring

/-- Decomposition of `augLagrangianRed` into `φ vBar` plus `discSubprobObj`. -/
theorem augLagrangianRed_eq_add_discSubprobObj (φ : EuclideanSpace ℝ E → ℝ) (α : ℝ)
    (adj : E → Finset E) (s : E → E → ℝ) (ρ : ℝ) (vBar w lamBar : EuclideanSpace ℝ E) :
    augLagrangianRed φ α adj s ρ vBar w lamBar =
      φ vBar + discSubprobObj α adj s ρ vBar lamBar w := by
  rw [augLagrangianRed_def, discSubprobObj_def]; ring

/-- `IsDiscSubprobOpt` is equivalent to minimizing `augLagrangianFull f α adj s ρ u vBar · lamBar`
over `discreteFeasibleSet vMax` for any fixed state `u` (Appendix unscaled counterpart to
Eq. `(6)` `\label{eq:subproblem2}`, `sn-article.tex`, lines 389–392, 437–438, and 274–285). -/
theorem isDiscSubprobOpt_iff_augLagrangianFull_le (f : EuclideanSpace ℝ N) (α : ℝ)
    (adj : E → Finset E) (s : E → E → ℝ) (vMax ρ : ℝ) (u : EuclideanSpace ℝ N)
    (vBar lamBar wStar : EuclideanSpace ℝ E) :
    IsDiscSubprobOpt α adj s vMax ρ vBar lamBar wStar ↔ wStar ∈ discreteFeasibleSet vMax ∧
      ∀ w ∈ discreteFeasibleSet vMax, augLagrangianFull f α adj s ρ u vBar wStar lamBar ≤
        augLagrangianFull f α adj s ρ u vBar w lamBar := by
  simp only [isDiscSubprobOpt_iff, augLagrangianFull_eq_inner_add_discSubprobObj,
    add_le_add_iff_left]

/-- `IsDiscSubprobOpt` is equivalent to minimizing `augLagrangianRed φ α adj s ρ vBar · lamBar`
over `discreteFeasibleSet vMax`. -/
theorem isDiscSubprobOpt_iff_augLagrangianRed_le (φ : EuclideanSpace ℝ E → ℝ) (α : ℝ)
    (adj : E → Finset E) (s : E → E → ℝ) (vMax ρ : ℝ) (vBar lamBar wStar : EuclideanSpace ℝ E) :
    IsDiscSubprobOpt α adj s vMax ρ vBar lamBar wStar ↔ wStar ∈ discreteFeasibleSet vMax ∧
      ∀ w ∈ discreteFeasibleSet vMax, augLagrangianRed φ α adj s ρ vBar wStar lamBar ≤
        augLagrangianRed φ α adj s ρ vBar w lamBar := by
  simp only [isDiscSubprobOpt_iff, augLagrangianRed_eq_add_discSubprobObj, add_le_add_iff_left]

/-- Unconditional existence of an optimal binary control for `Disc(w; v̄, λ̄)` whenever
`0 ≤ vMax`. -/
theorem exists_isDiscSubprobOpt (α : ℝ) (adj : E → Finset E) (s : E → E → ℝ) {vMax : ℝ}
    (hv : 0 ≤ vMax) (ρ : ℝ) (vBar lamBar : EuclideanSpace ℝ E) :
    ∃ wStar : EuclideanSpace ℝ E, IsDiscSubprobOpt α adj s vMax ρ vBar lamBar wStar := by
  let S := (finite_discreteFeasibleSet (E := E) vMax).toFinset
  have hne : S.Nonempty := let ⟨w₀, hw₀⟩ := discreteFeasibleSet_nonempty (E := E) hv
    ⟨w₀, (Set.Finite.mem_toFinset _).mpr hw₀⟩
  obtain ⟨wStar, hwStarMem, hwStarMin⟩ :=
    S.exists_min_image (discSubprobObj α adj s ρ vBar lamBar) hne
  exact ⟨wStar, (Set.Finite.mem_toFinset _).mp hwStarMem,
    fun w hw ↦ hwStarMin w ((Set.Finite.mem_toFinset _).mpr hw)⟩

/-- Exact quadratic shift relating `discSubprobSec2Obj` to `discSubprobObj` at the negated
rescaled multiplier `-(ρ • lamBar)`. -/
theorem discSubprobSec2Obj_eq_add (α : ℝ) (adj : E → Finset E) (s : E → E → ℝ) (ρ : ℝ)
    (vBar lamBar w : EuclideanSpace ℝ E) :
    discSubprobSec2Obj α adj s ρ vBar lamBar w =
      discSubprobObj α adj s ρ vBar (-(ρ • lamBar)) w + (ρ / 2) * ‖lamBar‖ ^ 2 := by
  rw [discSubprobSec2Obj_def, discSubprobObj_def, norm_sub_sq_real (w - vBar) lamBar,
    inner_neg_left, real_inner_smul_left, real_inner_comm (w - vBar) lamBar]
  ring

/-- `IsDiscSubprobSec2Opt` coincides with `IsDiscSubprobOpt` at the negated rescaled multiplier
`-(ρ • lamBar)`. -/
theorem isDiscSubprobSec2Opt_iff_isDiscSubprobOpt_neg_smul {α : ℝ} {adj : E → Finset E}
    {s : E → E → ℝ} {vMax ρ : ℝ} {vBar lamBar wStar : EuclideanSpace ℝ E} :
    IsDiscSubprobSec2Opt α adj s vMax ρ vBar lamBar wStar ↔
      IsDiscSubprobOpt α adj s vMax ρ vBar (-(ρ • lamBar)) wStar := by
  simp only [isDiscSubprobSec2Opt_iff, isDiscSubprobOpt_iff, discSubprobSec2Obj_eq_add,
    add_le_add_iff_right]

private lemma augLagrangianSec2Full_neg_eq_discSubprobSec2Obj_add (f : EuclideanSpace ℝ N)
    (α : ℝ) (adj : E → Finset E) (s : E → E → ℝ) (ρ : ℝ) (u : EuclideanSpace ℝ N)
    (vBar w lamBar : EuclideanSpace ℝ E) :
    augLagrangianSec2Full f α adj s ρ u vBar w (-lamBar) =
      discSubprobSec2Obj α adj s ρ vBar lamBar w + (⟪f, u⟫_ℝ - (ρ / 2) * ‖lamBar‖ ^ 2) := by
  rw [augLagrangianSec2Full_def, discSubprobSec2Obj_def, ← sub_eq_add_neg (w - vBar) lamBar,
    norm_neg]
  ring

/-- `IsDiscSubprobSec2Opt` is equivalent to minimizing `augLagrangianSec2Full` at `-lamBar`
over `discreteFeasibleSet vMax` for any fixed state `u`, exposing the sign flip between
Eq. `(4)` (`‖w - v + λ‖²`) and Eq. `(6)` (`‖w - v̄ - λ̄‖²`) in `sn-article.tex`
(lines 250–256 and 274–285). -/
theorem isDiscSubprobSec2Opt_iff_augLagrangianSec2Full_neg_le (f : EuclideanSpace ℝ N) (α : ℝ)
    (adj : E → Finset E) (s : E → E → ℝ) (vMax ρ : ℝ) (u : EuclideanSpace ℝ N)
    (vBar lamBar wStar : EuclideanSpace ℝ E) :
    IsDiscSubprobSec2Opt α adj s vMax ρ vBar lamBar wStar ↔ wStar ∈ discreteFeasibleSet vMax ∧
      ∀ w ∈ discreteFeasibleSet vMax,
        augLagrangianSec2Full f α adj s ρ u vBar wStar (-lamBar) ≤
          augLagrangianSec2Full f α adj s ρ u vBar w (-lamBar) := by
  simp only [isDiscSubprobSec2Opt_iff, augLagrangianSec2Full_neg_eq_discSubprobSec2Obj_add,
    add_le_add_iff_right]

/-- Unconditional existence of an optimal binary control for the Section 2 discrete ADMM
subproblem `Disc(w; v̄, λ̄)` whenever `0 ≤ vMax`. -/
theorem exists_isDiscSubprobSec2Opt (α : ℝ) (adj : E → Finset E) (s : E → E → ℝ) {vMax : ℝ}
    (hv : 0 ≤ vMax) (ρ : ℝ) (vBar lamBar : EuclideanSpace ℝ E) :
    ∃ wStar : EuclideanSpace ℝ E, IsDiscSubprobSec2Opt α adj s vMax ρ vBar lamBar wStar := by
  obtain ⟨wStar, hwStar⟩ := exists_isDiscSubprobOpt α adj s hv ρ vBar (-(ρ • lamBar))
  exact ⟨wStar, isDiscSubprobSec2Opt_iff_isDiscSubprobOpt_neg_smul.mpr hwStar⟩

end DiscSubproblem
end AugmentedLagrangianAndADMM

end Papers.arxiv_2509_19888
