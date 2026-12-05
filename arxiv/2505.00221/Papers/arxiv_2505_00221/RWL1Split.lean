/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatih Selim Aktas, Christian Kroer,
   "Strongly Convex Maximization via the Frank-Wolfe Algorithm with the Kurdyka-Łojasiewicz
   Inequality", arXiv:2505.00221, https://arxiv.org/abs/2505.00221. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00221.Basic
public import Papers.arxiv_2505_00221.GradientLikeKL
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import PaperLib.Analysis.AnalyticOMinimality.AnalyticOMinimality
import PaperLib.Analysis.AnalyticOMinimality.AnalyticPowerField
import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Basic
import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
import PaperLib.Optimization.VariationalAnalysis.DefinableEReal
import PaperLib.Optimization.VariationalAnalysis.DefinableKL
import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

/-!
# Application 4.1: Reweighted $\ell_1$ Split Minimization for the $\ell_0$ Norm

This module formalizes Section 4.1 of Aktaş and Kroer (`arXiv:2505.00221`):

1. **$\ell_0$ Pseudo-Norm and Positive/Negative Split (`\eqref{eq:compressed_sensing}` and
   `\eqref{eq:compressed_sensing_decomposed}`)**: `l0Norm`, `splitPos`, `splitNeg`, and
   `compressed_sensing_decomposed_equiv`.
2. **RWL1 Split Objective and GFW Equivalence (`\eqref{eq:rwl1_star}` and
   `\eqref{eq:rwl1_star_algorithm}`)**: `rwl1SplitObj`, `rwl1NoiselessSet`, `rwl1NoisySet`,
   `rwl1BoundSet`, `hasGradientAt_rwl1SplitObj`, and `rwl1_split_gfw_step_iff`.
3. **Sublevel Boundedness, Global $C^2$ Extension, and $\mathbb{R}_{\mathrm{an}}$ KL**
   KL Convergence (`Section 4.1`)**: `rwl1SplitObj_coord_le_of_le`, `isCompact_rwl1BoundSet`,
   `rwl1_split_noiseless_convergence_and_rate`, and `rwl1_split_noisy_convergence_and_rate`.

## Main declarations

- `Papers.arxiv_2505_00221.l0Norm`,
  `Papers.arxiv_2505_00221.splitPos`,
  `Papers.arxiv_2505_00221.splitNeg`,
  `Papers.arxiv_2505_00221.compressed_sensing_decomposed_equiv`.
- `Papers.arxiv_2505_00221.rwl1SplitObj`,
  `Papers.arxiv_2505_00221.rwl1NoiselessSet`,
  `Papers.arxiv_2505_00221.rwl1NoisySet`,
  `Papers.arxiv_2505_00221.rwl1BoundSet`,
  `Papers.arxiv_2505_00221.rwl1_split_gfw_step_iff`,
  `Papers.arxiv_2505_00221.rwl1_split_noiseless_convergence_and_rate`,
  `Papers.arxiv_2505_00221.rwl1_split_noisy_convergence_and_rate`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.00221`, Section 4.1):
- `\eqref{eq:compressed_sensing}` and `\eqref{eq:compressed_sensing_decomposed}`:
  `compressed_sensing_decomposed_equiv`.
- `\eqref{eq:rwl1_star}` and `\eqref{eq:rwl1_star_algorithm}`:
  `rwl1SplitObj`, `rwl1_split_gfw_step_iff`.
- Noiseless and noisy last-iterate convergence and rate results (Section 4.1):
  `rwl1_split_noiseless_convergence_and_rate`, `rwl1_split_noisy_convergence_and_rate`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology MvPolynomial Real.OMinimalStructure VariationalAnalysis
open scoped InnerProductSpace BigOperators NNReal

namespace Papers.arxiv_2505_00221

open VariationalAnalysis.OMinimalDefinable

/-! ### Euclidean Coordinate Helpers -/

section Helpers

private noncomputable def coordCLM {ι : Type*} [Fintype ι] (i : ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
    (EuclideanSpace.equiv ι ℝ).toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
private lemma coordCLM_apply {ι : Type*} [Fintype ι] (i : ι) (x : EuclideanSpace ℝ ι) :
    coordCLM i x = x i := rfl

private lemma continuous_finset_sum_local {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasGradientAt_of_sum_coord {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} {g : ι → ℝ}
    (hf : HasFDerivAt f (∑ i : ι, g i • coordCLM i) x) :
    HasGradientAt f (WithLp.toLp 2 g) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hf using 1
  ext v
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

end Helpers

/-! ### $\ell_0$ Pseudo-Norm and Positive/Negative Split Equivalence -/

section L0Split

/-- The $\ell_0$ pseudo-norm `‖x‖₀` counting the number of nonzero coordinates of `x`. -/
noncomputable def l0Norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℕ :=
  by classical exact (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card

/-- Positive part `x⁺` (`(x⁺)_i = max 0 (x i)`) in `EuclideanSpace ℝ (Fin n)`. -/
def splitPos {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ max 0 (x i)

/-- Negative part `x⁻` (`(x⁻)_i = max 0 (-x i)`) in `EuclideanSpace ℝ (Fin n)`. -/
def splitNeg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ max 0 (-x i)

@[simp]
lemma splitPos_sub_splitNeg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    splitPos x - splitNeg x = x := by
  ext i
  simp only [PiLp.sub_apply, splitPos, splitNeg]
  rcases le_total 0 (x i) with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonpos.2 h), sub_zero]
  · rw [max_eq_left h, max_eq_right (neg_nonneg.2 h), zero_sub, neg_neg]

lemma l0Norm_splitPos_add_splitNeg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    l0Norm (splitPos x) + l0Norm (splitNeg x) = l0Norm x := by
  classical
  dsimp only [l0Norm, splitPos, splitNeg]
  rw [← Finset.card_union_of_disjoint, ← Finset.filter_or]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_trichotomy (x i) 0 with hlt | heq | hgt
    · simp [max_eq_left hlt.le, max_eq_right (neg_pos.2 hlt).le, hlt.ne]
    · simp [heq]
    · simp [max_eq_right hgt.le, max_eq_left (neg_nonpos.2 hgt.le), hgt.ne']
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    rcases le_total 0 (x i) with h | h
    · exact h2 (max_eq_left (neg_nonpos.2 h))
    · exact h1 (max_eq_left h)

lemma l0Norm_le_l0Norm_add_of_sub_eq {n : ℕ}
    {x xPos xNeg : EuclideanSpace ℝ (Fin n)} (h : x = xPos - xNeg) :
    l0Norm x ≤ l0Norm xPos + l0Norm xNeg := by
  classical
  dsimp only [l0Norm]
  calc (Finset.univ.filter fun i ↦ x i ≠ 0).card
      ≤ ((Finset.univ.filter fun i ↦ xPos i ≠ 0) ∪
          (Finset.univ.filter fun i ↦ xNeg i ≠ 0)).card := by
        refine Finset.card_le_card fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
        rw [h, PiLp.sub_apply] at hi
        by_contra! hall
        exact hi (by simp [hall.1, hall.2])
    _ ≤ (Finset.univ.filter fun i ↦ xPos i ≠ 0).card +
          (Finset.univ.filter fun i ↦ xNeg i ≠ 0).card := Finset.card_union_le _ _

/-- **Equivalence of `\eqref{eq:compressed_sensing}` and
`\eqref{eq:compressed_sensing_decomposed}`**:
a point `x` minimizes `‖x‖₀` subject to `A x = b` if and only if `(x⁺, x⁻)` minimizes
`‖x⁺‖₀ + ‖x⁻‖₀` subject to `A x⁺ - A x⁻ = b`, `x⁺ ≥ 0`, `x⁻ ≥ 0`. -/
theorem compressed_sensing_decomposed_equiv {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn l0Norm {y | A.mulVec y = b} x ↔
      ∃ xPos xNeg : EuclideanSpace ℝ (Fin n),
        (∀ i, 0 ≤ xPos i) ∧ (∀ i, 0 ≤ xNeg i) ∧ x = xPos - xNeg ∧
        IsMinOn (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            l0Norm z.1 + l0Norm z.2)
          {z | (∀ i, 0 ≤ z.1 i) ∧ (∀ i, 0 ≤ z.2 i) ∧
            A.mulVec z.1 - A.mulVec z.2 = b}
          (xPos, xNeg) := by
  constructor
  · intro hmin
    refine ⟨splitPos x, splitNeg x, fun i ↦ le_max_left _ _, fun i ↦ le_max_left _ _,
      (splitPos_sub_splitNeg x).symm, fun z hz ↦ ?_⟩
    dsimp only
    rw [l0Norm_splitPos_add_splitNeg]
    have hmem : z.1 - z.2 ∈ {y : EuclideanSpace ℝ (Fin n) | A.mulVec y = b} := by
      change A.mulVec (z.1 - z.2) = b
      rw [Matrix.mulVec_sub]
      exact hz.2.2
    exact (hmin hmem).trans (l0Norm_le_l0Norm_add_of_sub_eq rfl)
  · rintro ⟨xPos, xNeg, _, _, rfl, hmin⟩ y hy
    have hmem : (splitPos y, splitNeg y) ∈
        {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          (∀ i, 0 ≤ z.1 i) ∧ (∀ i, 0 ≤ z.2 i) ∧ A.mulVec z.1 - A.mulVec z.2 = b} := by
      refine ⟨fun i ↦ le_max_left _ _, fun i ↦ le_max_left _ _, ?_⟩
      dsimp only
      rw [← Matrix.mulVec_sub]
      have hsub : (splitPos y).ofLp - (splitNeg y).ofLp = y.ofLp :=
        congrArg WithLp.ofLp (splitPos_sub_splitNeg y)
      rw [hsub]
      exact hy
    have h1 := hmin hmem
    dsimp only [IsMinOn, IsMinFilter, eventually_principal, mem_ofPred_eq] at h1 ⊢
    rw [l0Norm_splitPos_add_splitNeg] at h1
    exact (l0Norm_le_l0Norm_add_of_sub_eq rfl).trans h1

end L0Split

/-! ### RWL1 Split Surrogate, GFW Equivalence, and Convergence under KL -/

section RWL1Split

/-- Decoupled logarithmic surrogate objective (`\eqref{eq:rwl1_star}`):
`f_ε(x⁺, x⁻) = ∑_{i=1}^n (log(ε + x⁺_i) + log(ε + x⁻_i))` on `EuclideanSpace ℝ (Fin (n + n))`. -/
noncomputable def rwl1SplitObj {n : ℕ} (ε : ℝ) (z : EuclideanSpace ℝ (Fin (n + n))) : ℝ :=
  ∑ j : Fin (n + n), Real.log (ε + z j)

/-- Noiseless feasible region for RWL1 Split (`\eqref{eq:rwl1_star}`):
`{z = (x⁺, x⁻) ≥ 0 | A x⁺ - A x⁻ = b}`. -/
def rwl1NoiselessSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + n))) :=
  {z | (∀ j, 0 ≤ z j) ∧
    A.mulVec (fun i ↦ z (Fin.castAdd n i)) - A.mulVec (fun i ↦ z (Fin.natAdd n i)) = b}

/-- Noisy feasible region for RWL1 Split (Section 4.1):
`{z = (x⁺, x⁻) ≥ 0 | ‖A x⁺ - A x⁻ - b‖₂ ≤ δ}`. -/
def rwl1NoisySet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + n))) :=
  {z | (∀ j, 0 ≤ z j) ∧
    ‖WithLp.toLp 2 (A.mulVec (fun i ↦ z (Fin.castAdd n i)) -
      A.mulVec (fun i ↦ z (Fin.natAdd n i))) - b‖ ≤ δ}

/-- Box-truncated feasible set `X ∩ [0, M]^{2n}` used in the compactness reduction of
Section 4.1. -/
def rwl1BoundSet {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin (n + n)))) (M : ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + n))) :=
  X ∩ {z | ∀ j, z j ≤ M}

lemma hasGradientAt_rwl1SplitObj {n : ℕ} {ε : ℝ} {z : EuclideanSpace ℝ (Fin (n + n))}
    (hz : ∀ j, 0 < ε + z j) :
    HasGradientAt (rwl1SplitObj ε) (WithLp.toLp 2 fun j ↦ (ε + z j)⁻¹) z := by
  refine hasGradientAt_of_sum_coord ?_
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (n + n))),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + n)) ↦ Real.log (ε + y j))
        ((ε + z j)⁻¹ • coordCLM j) z := fun j _ ↦ by
    have haff : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + n)) ↦ ε + y j)
        (0 + coordCLM j) z :=
      (hasFDerivAt_const ε z).add (coordCLM j).hasFDerivAt
    rw [zero_add] at haff
    exact haff.log (hz j).ne'
  convert HasFDerivAt.sum hterm using 1
  ext y
  simp [rwl1SplitObj]

lemma gradient_rwl1SplitObj_apply {n : ℕ} {ε : ℝ} {z : EuclideanSpace ℝ (Fin (n + n))}
    (hz : ∀ j, 0 < ε + z j) (j : Fin (n + n)) :
    gradient (rwl1SplitObj ε) z j = (ε + z j)⁻¹ := by
  rw [(hasGradientAt_rwl1SplitObj hz).gradient]

/-- **Equivalence of RWL1 Split (`\eqref{eq:rwl1_star_algorithm}`) with GFW**: for `ε > 0` and any
set `X ⊆ {z | ∀ j, 0 ≤ z j}`, a sequence `z` in `X` obeys the RWL1 Split reweighted-`ℓ₁` step
`z_{k+1} ∈ argmin_{y ∈ X} ∑_j y_j / (ε + (z_k)_j)` if and only if `IsGFWSequence (fun y ↦
-rwl1SplitObj ε y) X z`. -/
theorem rwl1_split_gfw_step_iff {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {X : Set (EuclideanSpace ℝ (Fin (n + n)))} (hX_nonneg : ∀ z ∈ X, ∀ j, 0 ≤ z j)
    {z : ℕ → EuclideanSpace ℝ (Fin (n + n))} :
    ((∀ k : ℕ, z k ∈ X) ∧
      ∀ k : ℕ, IsMinOn (fun y : EuclideanSpace ℝ (Fin (n + n)) ↦
        ∑ j : Fin (n + n), y j / (ε + z k j)) X (z (k + 1))) ↔
      IsGFWSequence (fun y ↦ -rwl1SplitObj ε y) X z := by
  have hgrad_inner : ∀ (u y : EuclideanSpace ℝ (Fin (n + n))), u ∈ X →
      ⟪gradient (fun w ↦ -rwl1SplitObj ε w) u, y⟫_ℝ =
        -(∑ j : Fin (n + n), y j / (ε + u j)) := by
    intro u y hu
    have hpos : ∀ j, 0 < ε + u j := fun j ↦ by linarith [hX_nonneg u hu j]
    have hfd : HasFDerivAt (fun w ↦ -rwl1SplitObj ε w)
        (-(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + n))))
          (WithLp.toLp 2 fun j ↦ (ε + u j)⁻¹)) u :=
      (hasGradientAt_rwl1SplitObj hpos).hasFDerivAt.neg
    have hg : HasGradientAt (fun w ↦ -rwl1SplitObj ε w)
        (-(WithLp.toLp 2 fun j ↦ (ε + u j)⁻¹)) u := by
      rw [hasGradientAt_iff_hasFDerivAt, map_neg]
      exact hfd
    have hgeq : gradient (fun w ↦ -rwl1SplitObj ε w) u = -(WithLp.toLp 2 fun j ↦ (ε + u j)⁻¹) :=
      hg.gradient
    rw [hgeq]
    simp [PiLp.inner_apply, RCLike.inner_apply, div_eq_mul_inv, mul_comm]
  constructor
  · rintro ⟨hz_mem, hz_min⟩
    refine ⟨hz_mem 0, fun k ↦ ⟨fun y hy ↦ ?_, hz_mem (k + 1)⟩⟩
    dsimp only [IsMaxOn, IsMaxFilter, eventually_principal, mem_ofPred_eq]
    rw [hgrad_inner (z k) y (hz_mem k), hgrad_inner (z k) (z (k + 1)) (hz_mem k), neg_le_neg_iff]
    exact hz_min k hy
  · intro hgfw
    refine ⟨hgfw.mem, fun k y hy ↦ ?_⟩
    have hstep := hgfw.inner_grad_le k hy
    dsimp only [IsMinOn, IsMinFilter, eventually_principal, mem_ofPred_eq]
    rwa [hgrad_inner (z k) y (hgfw.mem k), hgrad_inner (z k) (z (k + 1)) (hgfw.mem k),
      neg_le_neg_iff] at hstep

/-- Sublevel-set coordinate bound for `rwl1SplitObj ε` on the nonnegative orthant. -/
lemma rwl1SplitObj_coord_le_of_le {n : ℕ} {ε C : ℝ} (hε : 0 < ε)
    {z : EuclideanSpace ℝ (Fin (n + n))} (hz : ∀ j, 0 ≤ z j)
    (hC : rwl1SplitObj ε z ≤ C) (j₀ : Fin (n + n)) :
    z j₀ ≤ Real.exp (C - ((n + n - 1 : ℕ) : ℝ) * Real.log ε) := by
  have hsum : Real.log (ε + z j₀) + ((n + n - 1 : ℕ) : ℝ) * Real.log ε ≤ rwl1SplitObj ε z := by
    dsimp only [rwl1SplitObj]
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin (n + n) ↦ Real.log (ε + z j))
      (Finset.mem_univ j₀)
    have hrest : ((n + n - 1 : ℕ) : ℝ) * Real.log ε ≤
        ∑ j ∈ Finset.univ.erase j₀, Real.log (ε + z j) := by
      have hcard : (Finset.univ.erase j₀ : Finset (Fin (n + n))).card = n + n - 1 := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ j₀)]
      calc ((n + n - 1 : ℕ) : ℝ) * Real.log ε
          = ∑ _j ∈ Finset.univ.erase j₀, Real.log ε := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.univ.erase j₀, Real.log (ε + z j) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact Real.log_le_log hε (by linarith [hz j])
    linarith
  have hlog : Real.log (ε + z j₀) ≤ C - ((n + n - 1 : ℕ) : ℝ) * Real.log ε := by linarith
  have hexp : ε + z j₀ ≤ Real.exp (C - ((n + n - 1 : ℕ) : ℝ) * Real.log ε) := by
    calc ε + z j₀ = Real.exp (Real.log (ε + z j₀)) := (Real.exp_log (by linarith [hz j₀])).symm
      _ ≤ Real.exp (C - ((n + n - 1 : ℕ) : ℝ) * Real.log ε) := Real.exp_le_exp.2 hlog
  linarith

lemma isCompact_rwl1BoundSet {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin (n + n)))}
    (hX_closed : IsClosed X) (hX_nonneg : ∀ z ∈ X, ∀ j, 0 ≤ z j) (M : ℝ) :
    IsCompact (rwl1BoundSet X M) := by
  have hclosed : IsClosed (rwl1BoundSet X M) := by
    rw [rwl1BoundSet]
    refine hX_closed.inter ?_
    rw [ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_le (coordCLM j).continuous continuous_const
  have hbdd : Bornology.IsBounded (rwl1BoundSet X M) := by
    rw [isBounded_iff_forall_norm_le]
    let B : ℝ := ((Fintype.card (Fin (n + n)) : ℝ) + 1) * max |M| 0
    have hB_nn : 0 ≤ B := by positivity
    refine ⟨B, fun z hz ↦ ?_⟩
    rw [← sq_le_sq₀ (norm_nonneg _) hB_nn, EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ j : Fin (n + n), ‖z j‖ ^ 2 ≤ (max |M| 0) ^ 2 := fun j ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hX_nonneg z hz.1 j)]
      have hj : z j ≤ max |M| 0 := (hz.2 j).trans ((le_abs_self M).trans (le_max_left _ _))
      exact (sq_le_sq₀ (hX_nonneg z hz.1 j) (le_max_right _ _)).2 hj
    calc ∑ j : Fin (n + n), ‖z j‖ ^ 2
        ≤ ∑ _j : Fin (n + n), (max |M| 0) ^ 2 := Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = (Fintype.card (Fin (n + n)) : ℝ) * (max |M| 0) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ B ^ 2 := by
          dsimp only [B]
          have hN : (0 : ℝ) ≤ (Fintype.card (Fin (n + n)) : ℝ) := Nat.cast_nonneg _
          have hM : 0 ≤ max |M| 0 := le_max_right _ _
          nlinarith [sq_nonneg (Fintype.card (Fin (n + n)) : ℝ), sq_nonneg (max |M| 0)]
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

private noncomputable def logTiltExt (ε M t : ℝ) : ℝ :=
  if t < 0 then
    -Real.log ε - t / ε + t ^ 2 / (2 * ε ^ 2)
  else if t ≤ M then
    -Real.log (ε + t)
  else
    -Real.log (ε + M) - (t - M) / (ε + M) + (t - M) ^ 2 / (2 * (ε + M) ^ 2)

private noncomputable def logTiltExtDeriv (ε M t : ℝ) : ℝ :=
  if t < 0 then
    -ε⁻¹ + t / ε ^ 2
  else if t ≤ M then
    -(ε + t)⁻¹
  else
    -(ε + M)⁻¹ + (t - M) / (ε + M) ^ 2

private lemma logTiltExt_eq_neg_log {ε M t : ℝ} (ht0 : 0 ≤ t) (htM : t ≤ M) :
    logTiltExt ε M t = -Real.log (ε + t) := by
  simp [logTiltExt, not_lt.2 ht0, htM]

private lemma logTiltExtDeriv_eq_neg_inv {ε M t : ℝ} (ht0 : 0 ≤ t) (htM : t ≤ M) :
    logTiltExtDeriv ε M t = -(ε + t)⁻¹ := by
  simp [logTiltExtDeriv, not_lt.2 ht0, htM]

private lemma hasDerivAt_logTiltExt {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (t : ℝ) :
    HasDerivAt (logTiltExt ε M) (logTiltExtDeriv ε M t) t := by
  have h_left : ∀ s : ℝ, HasDerivAt
      (fun u ↦ -Real.log ε - u / ε + u ^ 2 / (2 * ε ^ 2)) (-ε⁻¹ + s / ε ^ 2) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ ↦ -Real.log ε - u / ε) (-ε⁻¹) s := by
      convert (hasDerivAt_const s (-Real.log ε)).sub ((hasDerivAt_id s).div_const ε) using 1
      · ext u; simp [div_eq_mul_inv]
      · ring
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / (2 * ε ^ 2)) (s / ε ^ 2) s := by
      convert ((hasDerivAt_pow 2 s).div_const (2 * ε ^ 2)) using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp [hε.ne']
    exact h1.add h2
  have h_mid : ∀ s : ℝ, -ε < s →
      HasDerivAt (fun u ↦ -Real.log (ε + u)) (-(ε + s)⁻¹) s := by
    intro s hs
    have hpos : ε + s ≠ 0 := by linarith
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (ε + u)) ((ε + s)⁻¹) s := by
      simpa using ((hasDerivAt_id s).const_add ε).log hpos
    exact hlog.neg
  have h_right : ∀ s : ℝ, HasDerivAt
      (fun u ↦ -Real.log (ε + M) - (u - M) / (ε + M) + (u - M) ^ 2 / (2 * (ε + M) ^ 2))
      (-(ε + M)⁻¹ + (s - M) / (ε + M) ^ 2) s := by
    intro s
    have hεM : 0 < ε + M := by linarith
    have h1 : HasDerivAt (fun u : ℝ ↦ -Real.log (ε + M) - (u - M) / (ε + M))
        (-(ε + M)⁻¹) s := by
      convert (hasDerivAt_const s (-Real.log (ε + M))).sub
        (((hasDerivAt_id s).sub_const M).div_const (ε + M)) using 1
      · ext u; simp [div_eq_mul_inv]
      · ring
    have h2 : HasDerivAt (fun u : ℝ ↦ (u - M) ^ 2 / (2 * (ε + M) ^ 2))
        ((s - M) / (ε + M) ^ 2) s := by
      have hsq : HasDerivAt (fun u : ℝ ↦ (u - M) ^ 2) (2 * (s - M)) s := by
        simpa [Function.comp_def] using
          (hasDerivAt_pow 2 (s - M)).comp s ((hasDerivAt_id s).sub_const M)
      convert hsq.div_const (2 * (ε + M) ^ 2) using 1
      field_simp [hεM.ne']
    exact h1.add h2
  have h_at_zero : HasDerivAt (logTiltExt ε M) (-ε⁻¹) 0 := by
    have h0_val : logTiltExt ε M 0 = -Real.log ε := by simp [logTiltExt, hM]
    have hd_lt : HasDerivWithinAt (logTiltExt ε M) (-ε⁻¹) (Iio 0) 0 := by
      have h1 : HasDerivWithinAt
          (fun u ↦ -Real.log ε - u / ε + u ^ 2 / (2 * ε ^ 2)) (-ε⁻¹) (Iio 0) 0 := by
        simpa using (h_left 0).hasDerivWithinAt
      exact h1.congr (fun u hu ↦ by simp [logTiltExt, show u < 0 from hu]) (by simp [h0_val])
    have hd_ge : HasDerivWithinAt (logTiltExt ε M) (-ε⁻¹) (Ici 0) 0 := by
      rcases eq_or_lt_of_le hM with rfl | hM_pos
      · have h1 : HasDerivWithinAt
            (fun u ↦ -Real.log (ε + 0) - (u - 0) / (ε + 0) + (u - 0) ^ 2 / (2 * (ε + 0) ^ 2))
            (-ε⁻¹) (Ici 0) 0 := by
          simpa using (h_right 0).hasDerivWithinAt
        refine h1.congr (fun u hu ↦ ?_) (by simp [h0_val])
        rcases eq_or_lt_of_le hu with rfl | hu_pos
        · simp [logTiltExt]
        · simp [logTiltExt, not_lt.2 hu_pos.le, not_le.2 hu_pos]
      · have h1 : HasDerivWithinAt (fun u ↦ -Real.log (ε + u)) (-ε⁻¹) (Ici 0) 0 := by
          simpa using (h_mid 0 (by linarith)).hasDerivWithinAt
        refine h1.congr_of_eventuallyEq ?_ (by simp [h0_val])
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hM_pos),
          self_mem_nhdsWithin] with u huM hu0
        simp [logTiltExt, not_lt.2 hu0, huM.le]
    simpa [Iio_union_Ici] using hd_lt.union hd_ge
  have h_at_M : HasDerivAt (logTiltExt ε M) (-(ε + M)⁻¹) M := by
    rcases eq_or_lt_of_le hM with rfl | hM_pos
    · simpa using h_at_zero
    · have hM_val : logTiltExt ε M M = -Real.log (ε + M) := by
        simp [logTiltExt, not_lt.2 hM]
      have hd_lt : HasDerivWithinAt (logTiltExt ε M) (-(ε + M)⁻¹) (Iio M) M := by
        have h1 : HasDerivWithinAt (fun u ↦ -Real.log (ε + u)) (-(ε + M)⁻¹) (Iio M) M :=
          (h_mid M (by linarith)).hasDerivWithinAt
        refine h1.congr_of_eventuallyEq ?_ (by simp [hM_val])
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hM_pos),
          self_mem_nhdsWithin] with u hu0 huM
        simp [logTiltExt, not_lt.2 hu0.le, huM.le]
      have hd_ge : HasDerivWithinAt (logTiltExt ε M) (-(ε + M)⁻¹) (Ici M) M := by
        have h1 : HasDerivWithinAt
            (fun u ↦ -Real.log (ε + M) - (u - M) / (ε + M) + (u - M) ^ 2 / (2 * (ε + M) ^ 2))
            (-(ε + M)⁻¹) (Ici M) M := by
          simpa using (h_right M).hasDerivWithinAt
        refine h1.congr (fun u hu ↦ ?_) (by simp [hM_val])
        rcases eq_or_lt_of_le hu with rfl | hu_gt
        · simp [logTiltExt, not_lt.2 hM]
        · simp [logTiltExt, not_lt.2 (hM.trans hu_gt.le), not_le.2 hu_gt]
      simpa [Iio_union_Ici] using hd_lt.union hd_ge
  rcases lt_trichotomy t 0 with hlt0 | rfl | hgt0
  · simp only [logTiltExtDeriv, hlt0, ↓reduceIte]
    refine (h_left t).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hlt0] with u hu
    simp [logTiltExt, hu]
  · simpa [logTiltExtDeriv, hM] using h_at_zero
  · rcases lt_trichotomy t M with hltM | rfl | hgtM
    · simp only [logTiltExtDeriv, not_lt.2 hgt0.le, hltM.le, ↓reduceIte]
      refine (h_mid t (by linarith)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hgt0, eventually_lt_nhds hltM] with u hu0 huM
      simp [logTiltExt, not_lt.2 hu0.le, huM.le]
    · simpa [logTiltExtDeriv, not_lt.2 hM] using h_at_M
    · simp only [logTiltExtDeriv, not_lt.2 (hM.trans hgtM.le), not_le.2 hgtM, ↓reduceIte]
      refine (h_right t).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hgtM] with u huM
      simp [logTiltExt, not_lt.2 (hM.trans huM.le), not_le.2 huM]

private lemma logTiltExtDeriv_slope_bounds {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    {s t : ℝ} (hst : s ≤ t) :
    (ε + M) ^ (-2 : ℤ) * (t - s) ≤ logTiltExtDeriv ε M t - logTiltExtDeriv ε M s ∧
      logTiltExtDeriv ε M t - logTiltExtDeriv ε M s ≤ ε ^ (-2 : ℤ) * (t - s) := by
  have hεM : 0 < ε + M := by linarith
  have hm_le_L : (ε + M) ^ (-2 : ℤ) ≤ ε ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_neg, zpow_two, zpow_two, ← sq, ← sq]
    exact inv_anti₀ (sq_pos_of_pos hε)
      (sq_le_sq.2 (by rw [abs_of_pos hε, abs_of_pos hεM]; linarith))
  have hpiece_left : ∀ a b : ℝ, a ≤ b → b ≤ 0 →
      (ε + M) ^ (-2 : ℤ) * (b - a) ≤ logTiltExtDeriv ε M b - logTiltExtDeriv ε M a ∧
        logTiltExtDeriv ε M b - logTiltExtDeriv ε M a ≤ ε ^ (-2 : ℤ) * (b - a) := by
    intro a b hab hb0
    have ha : logTiltExtDeriv ε M a = -ε⁻¹ + a / ε ^ 2 := by
      rcases eq_or_lt_of_le (hab.trans hb0) with rfl | ha0
      · simp [logTiltExtDeriv, hM]
      · simp [logTiltExtDeriv, ha0]
    have hb : logTiltExtDeriv ε M b = -ε⁻¹ + b / ε ^ 2 := by
      rcases eq_or_lt_of_le hb0 with rfl | hb0'
      · simp [logTiltExtDeriv, hM]
      · simp [logTiltExtDeriv, hb0']
    have hdiff : logTiltExtDeriv ε M b - logTiltExtDeriv ε M a = ε ^ (-2 : ℤ) * (b - a) := by
      rw [ha, hb, zpow_neg, zpow_two]
      ring
    rw [hdiff]
    exact ⟨mul_le_mul_of_nonneg_right hm_le_L (sub_nonneg.2 hab), le_rfl⟩
  have hpiece_mid : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ M →
      (ε + M) ^ (-2 : ℤ) * (b - a) ≤ logTiltExtDeriv ε M b - logTiltExtDeriv ε M a ∧
        logTiltExtDeriv ε M b - logTiltExtDeriv ε M a ≤ ε ^ (-2 : ℤ) * (b - a) := by
    intro a b ha0 hab hbM
    rw [logTiltExtDeriv_eq_neg_inv ha0 (hab.trans hbM),
      logTiltExtDeriv_eq_neg_inv (ha0.trans hab) hbM]
    have hεa : 0 < ε + a := by linarith
    have hεb : 0 < ε + b := by linarith
    have hdiff : -(ε + b)⁻¹ - -(ε + a)⁻¹ = ((ε + a) * (ε + b))⁻¹ * (b - a) := by
      field_simp [hεa.ne', hεb.ne']
      ring
    rw [hdiff]
    have hprod_ge : ε ^ 2 ≤ (ε + a) * (ε + b) := by nlinarith
    have hprod_le : (ε + a) * (ε + b) ≤ (ε + M) ^ 2 := by nlinarith
    rw [zpow_neg, zpow_neg, zpow_two, zpow_two, ← sq, ← sq]
    exact ⟨mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hprod_le) (sub_nonneg.2 hab),
      mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos hε) hprod_ge) (sub_nonneg.2 hab)⟩
  have hpiece_right : ∀ a b : ℝ, M ≤ a → a ≤ b →
      (ε + M) ^ (-2 : ℤ) * (b - a) ≤ logTiltExtDeriv ε M b - logTiltExtDeriv ε M a ∧
        logTiltExtDeriv ε M b - logTiltExtDeriv ε M a ≤ ε ^ (-2 : ℤ) * (b - a) := by
    intro a b hMa hab
    have ha : logTiltExtDeriv ε M a = -(ε + M)⁻¹ + (a - M) / (ε + M) ^ 2 := by
      rcases eq_or_lt_of_le hMa with rfl | haM
      · simp [logTiltExtDeriv, not_lt.2 hM]
      · simp [logTiltExtDeriv, not_lt.2 (hM.trans haM.le), not_le.2 haM]
    have hb : logTiltExtDeriv ε M b = -(ε + M)⁻¹ + (b - M) / (ε + M) ^ 2 := by
      rcases eq_or_lt_of_le (hMa.trans hab) with rfl | hbM
      · simp [logTiltExtDeriv, not_lt.2 hM]
      · simp [logTiltExtDeriv, not_lt.2 (hM.trans hbM.le), not_le.2 hbM]
    have hdiff : logTiltExtDeriv ε M b - logTiltExtDeriv ε M a = (ε + M) ^ (-2 : ℤ) * (b - a) := by
      rw [ha, hb, zpow_neg, zpow_two]
      ring
    rw [hdiff]
    exact ⟨le_rfl, mul_le_mul_of_nonneg_right hm_le_L (sub_nonneg.2 hab)⟩
  rcases le_total t 0 with ht0 | ht0
  · exact hpiece_left s t hst ht0
  · rcases le_total s 0 with hs0 | hs0
    · rcases le_total t M with htM | htM
      · have h1 := hpiece_left s 0 hs0 le_rfl
        have h2 := hpiece_mid 0 t le_rfl ht0 htM
        exact ⟨by linarith, by linarith⟩
      · have h1 := hpiece_left s 0 hs0 le_rfl
        have h2 := hpiece_mid 0 M le_rfl hM le_rfl
        have h3 := hpiece_right M t le_rfl htM
        exact ⟨by linarith, by linarith⟩
    · rcases le_total t M with htM | htM
      · exact hpiece_mid s t hs0 hst htM
      · rcases le_total s M with hsM | hsM
        · have h1 := hpiece_mid s M hs0 hsM le_rfl
          have h2 := hpiece_right M t le_rfl htM
          exact ⟨by linarith, by linarith⟩
        · exact hpiece_right s t hsM hst

private noncomputable def rwl1SplitExtObj {n : ℕ} (ε M : ℝ)
    (z : EuclideanSpace ℝ (Fin (n + n))) : ℝ :=
  ∑ j : Fin (n + n), logTiltExt ε M (z j)

private lemma rwl1SplitExtObj_eq_neg_of_mem {n : ℕ} {ε M : ℝ}
    {z : EuclideanSpace ℝ (Fin (n + n))} (hz0 : ∀ j, 0 ≤ z j) (hzM : ∀ j, z j ≤ M) :
    rwl1SplitExtObj ε M z = -rwl1SplitObj ε z := by
  simp only [rwl1SplitExtObj, rwl1SplitObj]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ logTiltExt_eq_neg_log (hz0 j) (hzM j)

private lemma hasGradientAt_rwl1SplitExtObj {n : ℕ} {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (z : EuclideanSpace ℝ (Fin (n + n))) :
    HasGradientAt (rwl1SplitExtObj ε M)
      (WithLp.toLp 2 fun j ↦ logTiltExtDeriv ε M (z j)) z := by
  refine hasGradientAt_of_sum_coord ?_
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (n + n))),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + n)) ↦ logTiltExt ε M (y j))
        (logTiltExtDeriv ε M (z j) • coordCLM j) z := fun j _ ↦ by
    have hcomp := (hasDerivAt_logTiltExt hε hM (z j)).hasFDerivAt.comp z (coordCLM j).hasFDerivAt
    exact hcomp.congr_fderiv (by ext v; simp [mul_comm])
  convert HasFDerivAt.sum hterm using 1
  ext y
  simp [rwl1SplitExtObj]

private lemma strongConvexOn_rwl1SplitExtObj {n : ℕ} {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) :
    StrongConvexOn univ ((ε + M) ^ (-2 : ℤ)) (rwl1SplitExtObj (n := n) ε M) := by
  let m₀ : ℝ := (ε + M) ^ (-2 : ℤ)
  rw [strongConvexOn_iff_convex]
  have h1d : ConvexOn ℝ univ (fun t : ℝ ↦ logTiltExt ε M t - m₀ / 2 * t ^ 2) := by
    have hd : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ logTiltExt ε M u - m₀ / 2 * u ^ 2)
        (logTiltExtDeriv ε M t - m₀ * t) t := by
      intro t
      have h2 : HasDerivAt (fun u : ℝ ↦ m₀ / 2 * u ^ 2) (m₀ * t) t := by
        convert ((hasDerivAt_pow 2 t).const_mul (m₀ / 2)) using 1
        ring
      exact (hasDerivAt_logTiltExt hε hM t).sub h2
    have hmono : Monotone (fun t : ℝ ↦ logTiltExtDeriv ε M t - m₀ * t) := by
      intro s t hst
      have hb := (logTiltExtDeriv_slope_bounds hε hM hst).1
      dsimp only [m₀]
      linarith
    refine MonotoneOn.convexOn_of_deriv convex_univ
      (continuous_iff_continuousAt.2 fun t ↦ (hd t).continuousAt).continuousOn
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) ?_
    rw [interior_univ]
    intro s _ t _ hst
    rw [(hd s).deriv, (hd t).deriv]
    exact hmono hst
  have heq : (fun z : EuclideanSpace ℝ (Fin (n + n)) ↦
      rwl1SplitExtObj ε M z - m₀ / 2 * ‖z‖ ^ 2) =
      fun z ↦ ∑ j : Fin (n + n), (logTiltExt ε M (z j) - m₀ / 2 * (z j) ^ 2) := by
    ext z
    rw [EuclideanSpace.norm_sq_eq]
    simp [rwl1SplitExtObj, Real.norm_eq_abs, sq_abs, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [heq]
  have hsum_conv : ConvexOn ℝ univ
      (∑ j ∈ (Finset.univ : Finset (Fin (n + n))),
        fun z : EuclideanSpace ℝ (Fin (n + n)) ↦ logTiltExt ε M (z j) - m₀ / 2 * (z j) ^ 2) :=
    Finset.sum_induction (s := Finset.univ)
      (fun j ↦ fun z : EuclideanSpace ℝ (Fin (n + n)) ↦ logTiltExt ε M (z j) - m₀ / 2 * (z j) ^ 2)
      (fun f ↦ ConvexOn ℝ univ f) (fun _ _ hf hg ↦ hf.add hg)
      (convexOn_const 0 convex_univ) (fun j _ ↦ h1d.comp_linearMap (coordCLM j).toLinearMap)
  convert hsum_conv using 1
  ext z
  simp

private lemma lipschitzWith_gradient_rwl1SplitExtObj {n : ℕ} {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) :
    LipschitzWith (Real.toNNReal (ε ^ (-2 : ℤ))) (gradient (rwl1SplitExtObj (n := n) ε M)) := by
  rw [lipschitzWith_iff_norm_sub_le, Real.coe_toNNReal _ (zpow_nonneg hε.le _)]
  intro x y
  rw [(hasGradientAt_rwl1SplitExtObj hε hM x).gradient,
    (hasGradientAt_rwl1SplitExtObj hε hM y).gradient]
  have h1d : ∀ s t : ℝ,
      |logTiltExtDeriv ε M s - logTiltExtDeriv ε M t| ≤ ε ^ (-2 : ℤ) * |s - t| := by
    intro s t
    rcases le_total t s with hts | hst
    · have hb := logTiltExtDeriv_slope_bounds hε hM hts
      have hnn : 0 ≤ logTiltExtDeriv ε M s - logTiltExtDeriv ε M t :=
        le_trans (mul_nonneg (zpow_nonneg (by linarith) _) (sub_nonneg.2 hts)) hb.1
      rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.2 hts)]
      exact hb.2
    · have hb := logTiltExtDeriv_slope_bounds hε hM hst
      have hnp : logTiltExtDeriv ε M s - logTiltExtDeriv ε M t ≤ 0 := by
        have h1 : 0 ≤ logTiltExtDeriv ε M t - logTiltExtDeriv ε M s :=
          le_trans (mul_nonneg (zpow_nonneg (by linarith) _) (sub_nonneg.2 hst)) hb.1
        linarith
      rw [abs_of_nonpos hnp, abs_of_nonpos (sub_nonpos.2 hst)]
      linarith [hb.2]
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (zpow_nonneg hε.le _) (norm_nonneg _)),
    mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hsq : (logTiltExtDeriv ε M (x j) - logTiltExtDeriv ε M (y j)) ^ 2 ≤
      (ε ^ (-2 : ℤ) * |x j - y j|) ^ 2 :=
    sq_le_sq.2 (by
      rw [abs_of_nonneg (mul_nonneg (zpow_nonneg hε.le _) (abs_nonneg _))]
      exact h1d _ _)
  calc (logTiltExtDeriv ε M (x j) - logTiltExtDeriv ε M (y j)) ^ 2
      ≤ (ε ^ (-2 : ℤ) * |x j - y j|) ^ 2 := hsq
    _ = (ε ^ (-2 : ℤ)) ^ 2 * (x j - y j) ^ 2 := by rw [mul_pow, sq_abs]

private lemma isSemialgebraic_rwl1NoiselessSet {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    TauCeti.IsSemialgebraic
      ((EuclideanSpace.equiv (Fin (n + n)) ℝ) '' rwl1NoiselessSet A b) := by
  let S_nonneg : Set (Fin (n + n) → ℝ) :=
    ⋂ j ∈ (Finset.univ : Finset (Fin (n + n))), {u | 0 ≤ MvPolynomial.eval u (X j)}
  let S_lin : Set (Fin (n + n) → ℝ) :=
    ⋂ i ∈ (Finset.univ : Finset (Fin m)), {u | MvPolynomial.eval u
      ((∑ k : Fin n, C (A i k) * X (Fin.castAdd n k)) -
        (∑ k : Fin n, C (A i k) * X (Fin.natAdd n k)) - C (b i)) = 0}
  have h1 : TauCeti.IsSemialgebraic S_nonneg :=
    TauCeti.isSetAlgebra_setOf_isSemialgebraic.biInter_mem Finset.univ fun j _ ↦
      TauCeti.isSemialgebraic_eval_nonneg (X j)
  have h2 : TauCeti.IsSemialgebraic S_lin :=
    TauCeti.isSetAlgebra_setOf_isSemialgebraic.biInter_mem Finset.univ fun i _ ↦
      TauCeti.isSemialgebraic_eval_eq_zero _
  convert h1.inter h2 using 1
  ext u
  dsimp only [S_nonneg, S_lin]
  simp only [mem_image, mem_inter_iff, mem_iInter, Finset.mem_univ, forall_true_left,
    mem_ofPred_eq, map_sub, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    sub_eq_zero, rwl1NoiselessSet]
  constructor
  · rintro ⟨z, ⟨hz0, hzb⟩, rfl⟩
    exact ⟨hz0, fun i ↦ congrFun hzb i⟩
  · rintro ⟨hu0, hub⟩
    exact ⟨WithLp.toLp 2 u, ⟨hu0, funext hub⟩, rfl⟩

private lemma isSemialgebraic_rwl1NoisySet {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {δ : ℝ} (hδ : 0 ≤ δ) :
    TauCeti.IsSemialgebraic
      ((EuclideanSpace.equiv (Fin (n + n)) ℝ) '' rwl1NoisySet A b δ) := by
  let S_nonneg : Set (Fin (n + n) → ℝ) :=
    ⋂ j ∈ (Finset.univ : Finset (Fin (n + n))), {u | 0 ≤ MvPolynomial.eval u (X j)}
  let P_norm : MvPolynomial (Fin (n + n)) ℝ :=
    (∑ i : Fin m, ((∑ k : Fin n, C (A i k) * X (Fin.castAdd n k)) -
      (∑ k : Fin n, C (A i k) * X (Fin.natAdd n k)) - C (b i)) ^ 2) - C (δ ^ 2)
  have h1 : TauCeti.IsSemialgebraic S_nonneg :=
    TauCeti.isSetAlgebra_setOf_isSemialgebraic.biInter_mem Finset.univ fun j _ ↦
      TauCeti.isSemialgebraic_eval_nonneg (X j)
  have h2 : TauCeti.IsSemialgebraic {u | MvPolynomial.eval u P_norm ≤ 0} :=
    TauCeti.isSemialgebraic_eval_nonpos P_norm
  convert h1.inter h2 using 1
  ext u
  dsimp only [S_nonneg, P_norm]
  simp only [mem_image, mem_inter_iff, mem_iInter, Finset.mem_univ, forall_true_left,
    mem_ofPred_eq, map_sub, map_sum, map_pow, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    sub_nonpos, rwl1NoisySet]
  constructor
  · rintro ⟨z, ⟨hz0, hzb⟩, rfl⟩
    refine ⟨hz0, ?_⟩
    have hsq := sq_le_sq₀ (norm_nonneg _) hδ |>.2 hzb
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [Matrix.mulVec, dotProduct, PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hsq
  · rintro ⟨hu0, hub⟩
    refine ⟨WithLp.toLp 2 u, ⟨hu0, ?_⟩, rfl⟩
    rw [← sq_le_sq₀ (norm_nonneg _) hδ, EuclideanSpace.norm_sq_eq]
    simpa [Matrix.mulVec, dotProduct, PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hub

private lemma isDefinable_ran_of_isSemialgebraic {k : ℕ} {S : Set (Fin k → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) :
    (FirstOrder.Language.toOMinimalStructureOfRealExpansion
      FirstOrder.Language.isOMinimal_restrictedAnalytic_real).IsDefinable S := by
  rw [FirstOrder.Language.toOMinimalStructureOfRealExpansion_isDefinable_iff]
  have h0 : (FirstOrder.Language.toOMinimalStructureOfRealExpansion
      FirstOrder.Language.isOMinimal_realExpansion_empty).IsDefinable S := by
    rw [FirstOrder.Language.toOMinimalStructureOfRealExpansion_empty_eq_semialgebraic,
      isDefinable_iff, Real.mem_semialgebraicOMinimalStructure_definableSets_iff]
    exact hS
  rw [FirstOrder.Language.toOMinimalStructureOfRealExpansion_isDefinable_iff] at h0
  exact FirstOrder.Language.realExpansion_definable_mono (fun _ ↦ Set.empty_subset _) h0

private lemma rwl1_ran_kl_of_semialgebraic {n : ℕ} {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    {X : Set (EuclideanSpace ℝ (Fin (n + n)))}
    (hX_nonneg : ∀ z ∈ X, ∀ j, 0 ≤ z j)
    (hX_sa : TauCeti.IsSemialgebraic ((EuclideanSpace.equiv (Fin (n + n)) ℝ) '' X)) :
    let F : EuclideanSpace ℝ (Fin (n + n)) → EReal :=
      fun z ↦ charIndicator (rwl1BoundSet X M) z + (-rwl1SplitExtObj ε M z : EReal)
    IsSubdiffKLFun F ∧
      ∀ zBar : EuclideanSpace ℝ (Fin (n + n)),
        ∃ U ∈ 𝓝 zBar, ∃ η c θ : ℝ, 0 < c ∧ θ ∈ Set.Ico 0 1 ∧
          SatisfiesSubdiffKLOn F U (F zBar).toReal η (TauCeti.lojasiewiczProfile c θ) := by
  classical
  intro F
  let D : Real.OMinimalStructure :=
    FirstOrder.Language.toOMinimalStructureOfRealExpansion
      FirstOrder.Language.isOMinimal_restrictedAnalytic_real
  have hExp : D.IsExpansion Real.restrictedAnalyticFamily :=
    FirstOrder.Language.isExpansion_toOMinimalStructureOfRealExpansion
      FirstOrder.Language.isOMinimal_restrictedAnalytic_real
  have hpoly : D.IsPolynomiallyBounded := Real.isPolynomiallyBounded_restrictedAnalytic
  let e : (Fin (n + n) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + n)) :=
    (EuclideanSpace.equiv (Fin (n + n)) ℝ).toContinuousLinearEquiv.symm
  let B_set : Set (Fin (n + n) → ℝ) := Real.compactBox (fun _ ↦ 0) (fun _ ↦ M + 1)
  have hB_def : D.IsDefinable B_set := by
    rw [show B_set = Real.compactBox (fun _ ↦ 0) (fun _ ↦ M + 1) from rfl, Real.compactBox_def]
    exact isDefinable_pi_Icc D (fun _ ↦ 0) (fun _ ↦ M + 1)
  have hU_open : IsOpen {u : Fin (n + n) → ℝ | ∀ j, -ε / 2 < u j} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply j)
  have hB_sub : B_set ⊆ {u : Fin (n + n) → ℝ | ∀ j, -ε / 2 < u j} := fun u hu j ↦ by
    have hj := ((Real.mem_compactBox_iff.1 hu) j).1
    linarith
  have han : AnalyticOnNhd ℝ (fun u : Fin (n + n) → ℝ ↦ ∑ j : Fin (n + n), Real.log (ε + u j))
      {u | ∀ j, -ε / 2 < u j} := fun u hu ↦ by
    refine Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ ?_
    have hpos : 0 < ε + u j := by linarith [hu j]
    have haff : AnalyticAt ℝ (fun v : Fin (n + n) → ℝ ↦ ε + v j) u :=
      analyticAt_const.add
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + n) ↦ ℝ) j).analyticAt u)
    exact (analyticAt_log hpos).comp_of_eq haff rfl
  have hlog_def : D.IsDefinableFun B_set
      (fun u : Fin (n + n) → ℝ ↦ ∑ j : Fin (n + n), Real.log (ε + u j)) :=
    isDefinableFun_compactBox_of_analyticOnNhd hExp (fun _ ↦ by linarith) hU_open hB_sub han
  let X_coord : Set (Fin (n + n) → ℝ) := (EuclideanSpace.equiv (Fin (n + n)) ℝ) '' X
  let B_upper : Set (Fin (n + n) → ℝ) := {u : Fin (n + n) → ℝ | ∀ j, u j ≤ M}
  have hB_upper_def : D.IsDefinable B_upper :=
    isDefinable_ran_of_isSemialgebraic (by
      have hsa : TauCeti.IsSemialgebraic
          (⋂ j ∈ (Finset.univ : Finset (Fin (n + n))),
            {u : Fin (n + n) → ℝ |
              MvPolynomial.eval u (MvPolynomial.X j - MvPolynomial.C M) ≤ 0}) :=
        TauCeti.isSetAlgebra_setOf_isSemialgebraic.biInter_mem Finset.univ fun j _ ↦
          TauCeti.isSemialgebraic_eval_nonpos (MvPolynomial.X j - MvPolynomial.C M)
      convert hsa using 1
      ext u
      simp [B_upper])
  have hXB_def : D.IsDefinable (X_coord ∩ B_upper) :=
    (isDefinable_ran_of_isSemialgebraic hX_sa).inter hB_upper_def
  let φ_coord : (Fin (n + n) → ℝ) → EReal :=
    fun u ↦ charIndicator (X_coord ∩ B_upper) u +
      (if u ∈ B_set then ((∑ j : Fin (n + n), Real.log (ε + u j) : ℝ) : EReal) else ⊤)
  have hφ_def : IsDefinableEReal D φ_coord :=
    isDefinableEReal_add (isDefinableEReal_charIndicator hXB_def) (isDefinableEReal_coeOn hlog_def)
  have hFe_eq : F ∘ e = φ_coord := by
    ext u
    simp only [Function.comp_apply, F, φ_coord, rwl1BoundSet]
    have he_mem : e u ∈ X ∩ {z | ∀ j, z j ≤ M} ↔ u ∈ X_coord ∩ B_upper := by
      simp only [mem_inter_iff, mem_ofPred_eq, X_coord, B_upper, mem_image]
      constructor
      · rintro ⟨huX, huM⟩
        exact ⟨⟨e u, huX, rfl⟩, huM⟩
      · rintro ⟨⟨z, hzX, rfl⟩, huM⟩
        exact ⟨hzX, huM⟩
    by_cases hu : u ∈ X_coord ∩ B_upper
    · have heu : e u ∈ X ∩ {z | ∀ j, z j ≤ M} := he_mem.2 hu
      have hu0 : ∀ j, 0 ≤ u j := fun j ↦ hX_nonneg (e u) heu.1 j
      have huB : u ∈ B_set := Real.mem_compactBox_iff.2 fun j ↦
        ⟨hu0 j, by linarith [hu.2 j]⟩
      rw [charIndicator_of_mem heu, charIndicator_of_mem hu, ite_eq_left_iff.2 fun h ↦ absurd huB h,
        zero_add, zero_add, ← EReal.coe_neg, EReal.coe_eq_coe_iff, neg_eq_iff_eq_neg]
      exact rwl1SplitExtObj_eq_neg_of_mem hu0 hu.2
    · have heu : e u ∉ X ∩ {z | ∀ j, z j ≤ M} := fun h ↦ hu (he_mem.1 h)
      rw [charIndicator_of_notMem heu, charIndicator_of_notMem hu, ← EReal.coe_neg,
        EReal.top_add_coe]
      by_cases huB : u ∈ B_set <;> simp [huB]
  rw [← hFe_eq] at hφ_def
  exact ⟨isSubdiffKLFun_of_isDefinableEReal_comp e hφ_def,
    fun zBar ↦ exists_lojasiewiczProfile_subdiffKL_of_isDefinableEReal_comp hpoly e hφ_def zBar⟩

private lemma rwl1_split_convergence_and_rate_of_sa {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {X : Set (EuclideanSpace ℝ (Fin (n + n)))} (hX_closed : IsClosed X)
    (hX_nonneg : ∀ z ∈ X, ∀ j, 0 ≤ z j)
    (hX_sa : TauCeti.IsSemialgebraic ((EuclideanSpace.equiv (Fin (n + n)) ℝ) '' X))
    {z : ℕ → EuclideanSpace ℝ (Fin (n + n))}
    (hz_mem : ∀ k : ℕ, z k ∈ X)
    (hz_step : ∀ k : ℕ, IsMinOn (fun y : EuclideanSpace ℝ (Fin (n + n)) ↦
      ∑ j : Fin (n + n), y j / (ε + z k j)) X (z (k + 1))) :
    Summable (fun k : ℕ ↦ ‖z (k + 1) - z k‖) ∧
      ∃ zStar ∈ X, Tendsto z atTop (𝓝 zStar) ∧
        IsStationaryOn (fun y ↦ -rwl1SplitObj ε y) X zStar ∧
        ∃ c θ : ℝ, 0 < c ∧ θ ∈ Set.Ico 0 1 ∧
          (θ = 0 → ∃ k₀ : ℕ, ∀ k ≥ k₀, z k = zStar) ∧
          (θ ∈ Set.Ioc 0 (1 / 2) → Optimization.ConvergesRLinearlyTo z zStar) ∧
          (θ ∈ Set.Ioo (1 / 2) 1 →
            ∃ ω > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀,
              ‖z k - zStar‖ ≤ ω * (k : ℝ) ^ (-((1 - θ) / (2 * θ - 1)))) := by
  let M : ℝ := max 1 (Real.exp (rwl1SplitObj ε (z 0) - ((n + n - 1 : ℕ) : ℝ) * Real.log ε))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let X_M : Set (EuclideanSpace ℝ (Fin (n + n))) := rwl1BoundSet X M
  have hXM_comp : IsCompact X_M := isCompact_rwl1BoundSet hX_closed hX_nonneg M
  have hm_pos : 0 < (ε + M) ^ (-2 : ℤ) := zpow_pos (by linarith) _
  have hg_sc : StrongConvexOn univ ((ε + M) ^ (-2 : ℤ)) (rwl1SplitExtObj (n := n) ε M) :=
    strongConvexOn_rwl1SplitExtObj (n := n) hε hM_pos.le
  have hg_diff : ∀ y : EuclideanSpace ℝ (Fin (n + n)),
      DifferentiableAt ℝ (rwl1SplitExtObj (n := n) ε M) y :=
    fun y ↦ (hasGradientAt_rwl1SplitExtObj hε hM_pos.le y).differentiableAt
  have hg_lip : LipschitzWith (Real.toNNReal (ε ^ (-2 : ℤ)))
      (gradient (rwl1SplitExtObj (n := n) ε M)) :=
    lipschitzWith_gradient_rwl1SplitExtObj (n := n) hε hM_pos.le
  have hgrad_agree : ∀ u ∈ X_M,
      gradient (rwl1SplitExtObj ε M) u = gradient (fun w ↦ -rwl1SplitObj ε w) u := by
    intro u hu
    have hpos : ∀ j, 0 < ε + u j := fun j ↦ by linarith [hX_nonneg u hu.1 j]
    have hfd : HasFDerivAt (fun w ↦ -rwl1SplitObj ε w)
        (-(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + n))))
          (WithLp.toLp 2 fun j ↦ (ε + u j)⁻¹)) u :=
      (hasGradientAt_rwl1SplitObj hpos).hasFDerivAt.neg
    have hg_neg : HasGradientAt (fun w ↦ -rwl1SplitObj ε w)
        (-(WithLp.toLp 2 fun j ↦ (ε + u j)⁻¹)) u := by
      rw [hasGradientAt_iff_hasFDerivAt, map_neg]
      exact hfd
    rw [hg_neg.gradient, (hasGradientAt_rwl1SplitExtObj hε hM_pos.le u).gradient]
    ext j
    simp [logTiltExtDeriv_eq_neg_inv (hX_nonneg u hu.1 j) (hu.2 j)]
  have hobj_anti : Antitone (fun k : ℕ ↦ rwl1SplitObj ε (z k)) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hlin : ∑ j : Fin (n + n), z (k + 1) j / (ε + z k j) ≤
        ∑ j : Fin (n + n), z k j / (ε + z k j) := hz_step k (hz_mem k)
    have hdiff_nonpos : ∑ j : Fin (n + n), (z (k + 1) j - z k j) / (ε + z k j) ≤ 0 := by
      have heq : ∑ j : Fin (n + n), (z (k + 1) j - z k j) / (ε + z k j) =
          (∑ j : Fin (n + n), z (k + 1) j / (ε + z k j)) -
            (∑ j : Fin (n + n), z k j / (ε + z k j)) := by
        simp [sub_div, Finset.sum_sub_distrib]
      linarith
    have hlog_le : ∀ j : Fin (n + n),
        Real.log (ε + z (k + 1) j) ≤
          Real.log (ε + z k j) + (z (k + 1) j - z k j) / (ε + z k j) := fun j ↦ by
      have hu : 0 < ε + z k j := by linarith [hX_nonneg (z k) (hz_mem k) j]
      have hv : 0 < ε + z (k + 1) j := by linarith [hX_nonneg (z (k + 1)) (hz_mem (k + 1)) j]
      have h1 := Real.log_le_sub_one_of_pos (div_pos hv hu)
      rw [Real.log_div hv.ne' hu.ne'] at h1
      have h2 : (ε + z (k + 1) j) / (ε + z k j) - 1 = (z (k + 1) j - z k j) / (ε + z k j) := by
        field_simp [hu.ne']
        ring
      linarith
    calc rwl1SplitObj ε (z (k + 1))
        = ∑ j : Fin (n + n), Real.log (ε + z (k + 1) j) := rfl
      _ ≤ ∑ j : Fin (n + n), (Real.log (ε + z k j) + (z (k + 1) j - z k j) / (ε + z k j)) :=
          Finset.sum_le_sum fun j _ ↦ hlog_le j
      _ = rwl1SplitObj ε (z k) + ∑ j : Fin (n + n), (z (k + 1) j - z k j) / (ε + z k j) := by
          rw [Finset.sum_add_distrib]; rfl
      _ ≤ rwl1SplitObj ε (z k) := by linarith
  have hz_XM : ∀ k : ℕ, z k ∈ X_M := fun k ↦
    ⟨hz_mem k, fun j ↦
      (rwl1SplitObj_coord_le_of_le hε (hX_nonneg (z k) (hz_mem k))
        (hobj_anti (Nat.zero_le k)) j).trans (le_max_right _ _)⟩
  have hgfw_ext : IsGFWSequence (rwl1SplitExtObj ε M) X_M z := by
    refine ⟨hz_XM 0, fun k ↦ ⟨fun y hy ↦ ?_, hz_XM (k + 1)⟩⟩
    rw [hgrad_agree (z k) (hz_XM k)]
    exact ((rwl1_split_gfw_step_iff hε hX_nonneg).1 ⟨hz_mem, hz_step⟩).inner_grad_le k hy.1
  obtain ⟨hkl_fun, hkl_prof⟩ := rwl1_ran_kl_of_semialgebraic hε hM_pos.le hX_nonneg hX_sa
  obtain ⟨hsumm, zStar, hzStar_XM, hz_lim, _, _⟩ :=
    gfw_global_convergence hXM_comp hm_pos hg_sc hg_diff hg_lip hkl_fun hgfw_ext
  have hstat : IsStationaryOn (fun y ↦ -rwl1SplitObj ε y) X zStar := by
    refine ⟨hzStar_XM.1, fun y hy ↦ ?_⟩
    have hfd_star : HasFDerivAt (fun w ↦ -rwl1SplitObj ε w)
        (-(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + n))))
          (WithLp.toLp 2 fun j ↦ (ε + zStar j)⁻¹)) zStar :=
      (hasGradientAt_rwl1SplitObj fun j ↦ by
        linarith [hX_nonneg zStar hzStar_XM.1 j]).hasFDerivAt.neg
    have hgrad_star : HasGradientAt (fun w ↦ -rwl1SplitObj ε w)
        (-(WithLp.toLp 2 fun j ↦ (ε + zStar j)⁻¹)) zStar := by
      rw [hasGradientAt_iff_hasFDerivAt, map_neg]
      exact hfd_star
    rw [hgrad_star.gradient, inner_sub_right]
    simp only [PiLp.inner_apply, PiLp.neg_apply, RCLike.inner_apply,
      starRingEnd_apply, star_trivial]
    have hsum_cont : Continuous (fun w : Fin (n + n) → ℝ ↦ ∑ j : Fin (n + n), w j) :=
      continuous_finset_sum_local Finset.univ fun j _ ↦ continuous_apply j
    have hlhs_lim : Tendsto (fun k : ℕ ↦ ∑ j : Fin (n + n), z (k + 1) j / (ε + z k j))
        atTop (𝓝 (∑ j : Fin (n + n), zStar j / (ε + zStar j))) := by
      refine (hsum_cont.tendsto _).comp (tendsto_pi_nhds.2 fun j ↦ ?_)
      have hnum : Tendsto (fun k : ℕ ↦ z (k + 1) j) atTop (𝓝 (zStar j)) :=
        ((coordCLM j).continuous.tendsto zStar).comp (hz_lim.comp (tendsto_add_atTop_nat 1))
      have hden : Tendsto (fun k : ℕ ↦ ε + z k j) atTop (𝓝 (ε + zStar j)) :=
        tendsto_const_nhds.add (((coordCLM j).continuous.tendsto zStar).comp hz_lim)
      exact hnum.div hden (by linarith [hX_nonneg zStar hzStar_XM.1 j])
    have hrhs_lim : Tendsto (fun k : ℕ ↦ ∑ j : Fin (n + n), y j / (ε + z k j))
        atTop (𝓝 (∑ j : Fin (n + n), y j / (ε + zStar j))) := by
      refine (hsum_cont.tendsto _).comp (tendsto_pi_nhds.2 fun j ↦ ?_)
      have hden : Tendsto (fun k : ℕ ↦ ε + z k j) atTop (𝓝 (ε + zStar j)) :=
        tendsto_const_nhds.add (((coordCLM j).continuous.tendsto zStar).comp hz_lim)
      exact tendsto_const_nhds.div hden (by linarith [hX_nonneg zStar hzStar_XM.1 j])
    have hle_lim : ∑ j : Fin (n + n), zStar j / (ε + zStar j) ≤
        ∑ j : Fin (n + n), y j / (ε + zStar j) :=
      le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall fun k ↦ hz_step k hy)
    have hsimp_inner : ∀ w : EuclideanSpace ℝ (Fin (n + n)),
        ∑ j : Fin (n + n), w j * -(ε + zStar j)⁻¹ =
          -(∑ j : Fin (n + n), w j / (ε + zStar j)) := fun w ↦ by
      simp [div_eq_mul_inv, Finset.sum_neg_distrib]
    rw [hsimp_inner y, hsimp_inner zStar]
    linarith
  obtain ⟨U, hU, η, c, θ, hc, hθ, hkl_z⟩ := hkl_prof zStar
  dsimp only [X_M] at hXM_comp hgfw_ext hz_lim
  have hc' : 0 < c / (1 - θ) := div_pos hc (sub_pos.2 hθ.2)
  have hkl_z' := satisfiesSubdiffKLOn_pow_of_lojasiewiczProfile hc hθ hkl_z
  have hrate := gfw_convergence_rate hXM_comp hm_pos hg_sc hg_diff hg_lip hgfw_ext
    hc' hθ hz_lim ⟨U, hU, η, hkl_z.1.eta_pos, hkl_z'⟩
  exact ⟨hsumm, zStar, hzStar_XM.1, hz_lim, hstat, c / (1 - θ), θ, hc', hθ, hrate⟩

/-- **RWL1 Split Convergence & Rate — Noiseless Model (`\eqref{eq:rwl1_star}`, Section 4.1)**:
every sequence generated by the decoupled reweighted-`ℓ₁` update (`\eqref{eq:rwl1_star_algorithm}`)
on `rwl1NoiselessSet A b` has finite length, converges to a stationary point `zStar` in
`rwl1NoiselessSet A b`, and obeys the power-KL convergence rate trichotomy. -/
theorem rwl1_split_noiseless_convergence_and_rate {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε)
    {z : ℕ → EuclideanSpace ℝ (Fin (n + n))}
    (hz_mem : ∀ k : ℕ, z k ∈ rwl1NoiselessSet A b)
    (hz_step : ∀ k : ℕ, IsMinOn (fun y : EuclideanSpace ℝ (Fin (n + n)) ↦
      ∑ j : Fin (n + n), y j / (ε + z k j)) (rwl1NoiselessSet A b) (z (k + 1))) :
    Summable (fun k : ℕ ↦ ‖z (k + 1) - z k‖) ∧
      ∃ zStar ∈ rwl1NoiselessSet A b, Tendsto z atTop (𝓝 zStar) ∧
        IsStationaryOn (fun y ↦ -rwl1SplitObj ε y) (rwl1NoiselessSet A b) zStar ∧
        ∃ c θ : ℝ, 0 < c ∧ θ ∈ Set.Ico 0 1 ∧
          (θ = 0 → ∃ k₀ : ℕ, ∀ k ≥ k₀, z k = zStar) ∧
          (θ ∈ Set.Ioc 0 (1 / 2) → Optimization.ConvergesRLinearlyTo z zStar) ∧
          (θ ∈ Set.Ioo (1 / 2) 1 →
            ∃ ω > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀,
              ‖z k - zStar‖ ≤ ω * (k : ℝ) ^ (-((1 - θ) / (2 * θ - 1)))) := by
  have hclosed : IsClosed (rwl1NoiselessSet A b) := by
    rw [show rwl1NoiselessSet A b =
        {z : EuclideanSpace ℝ (Fin (n + n)) | ∀ j, 0 ≤ z j} ∩
        {z : EuclideanSpace ℝ (Fin (n + n)) |
          A.mulVec (fun i ↦ z (Fin.castAdd n i)) - A.mulVec (fun i ↦ z (Fin.natAdd n i)) = b} by
      ext z; rfl]
    have hnonneg : IsClosed {z : EuclideanSpace ℝ (Fin (n + n)) | ∀ j, 0 ≤ z j} := by
      rw [ofPred_forall]
      exact isClosed_iInter fun j ↦ isClosed_le continuous_const (coordCLM j).continuous
    refine hnonneg.inter ?_
    refine isClosed_eq ?_ continuous_const
    rw [continuous_pi_iff]
    intro i
    exact (continuous_finset_sum_local Finset.univ fun k _ ↦
      continuous_const.mul (coordCLM (Fin.castAdd n k)).continuous).sub
      (continuous_finset_sum_local Finset.univ fun k _ ↦
        continuous_const.mul (coordCLM (Fin.natAdd n k)).continuous)
  exact rwl1_split_convergence_and_rate_of_sa hε hclosed (fun _ hz ↦ hz.1)
    (isSemialgebraic_rwl1NoiselessSet A b) hz_mem hz_step

/-- **RWL1 Split Convergence & Rate — Noisy Model (`‖Ax⁺ - Ax⁻ - b‖₂ ≤ δ`, Section 4.1)**:
unlike the polyhedral finite-convergence argument, RWL1 Split retains global finite-length
convergence to a stationary point and the power-KL convergence rate trichotomy under the
non-polyhedral noisy constraint `rwl1NoisySet A b δ`. -/
theorem rwl1_split_noisy_convergence_and_rate {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 < ε)
    {z : ℕ → EuclideanSpace ℝ (Fin (n + n))}
    (hz_mem : ∀ k : ℕ, z k ∈ rwl1NoisySet A b δ)
    (hz_step : ∀ k : ℕ, IsMinOn (fun y : EuclideanSpace ℝ (Fin (n + n)) ↦
      ∑ j : Fin (n + n), y j / (ε + z k j)) (rwl1NoisySet A b δ) (z (k + 1))) :
    Summable (fun k : ℕ ↦ ‖z (k + 1) - z k‖) ∧
      ∃ zStar ∈ rwl1NoisySet A b δ, Tendsto z atTop (𝓝 zStar) ∧
        IsStationaryOn (fun y ↦ -rwl1SplitObj ε y) (rwl1NoisySet A b δ) zStar ∧
        ∃ c θ : ℝ, 0 < c ∧ θ ∈ Set.Ico 0 1 ∧
          (θ = 0 → ∃ k₀ : ℕ, ∀ k ≥ k₀, z k = zStar) ∧
          (θ ∈ Set.Ioc 0 (1 / 2) → Optimization.ConvergesRLinearlyTo z zStar) ∧
          (θ ∈ Set.Ioo (1 / 2) 1 →
            ∃ ω > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀,
              ‖z k - zStar‖ ≤ ω * (k : ℝ) ^ (-((1 - θ) / (2 * θ - 1)))) := by
  have hclosed : IsClosed (rwl1NoisySet A b δ) := by
    rw [show rwl1NoisySet A b δ =
        {z : EuclideanSpace ℝ (Fin (n + n)) | ∀ j, 0 ≤ z j} ∩
        {z : EuclideanSpace ℝ (Fin (n + n)) |
          ‖WithLp.toLp 2 (A.mulVec (fun i ↦ z (Fin.castAdd n i)) -
            A.mulVec (fun i ↦ z (Fin.natAdd n i))) - b‖ ≤ δ} by
      ext z; rfl]
    have hnonneg : IsClosed {z : EuclideanSpace ℝ (Fin (n + n)) | ∀ j, 0 ≤ z j} := by
      rw [ofPred_forall]
      exact isClosed_iInter fun j ↦ isClosed_le continuous_const (coordCLM j).continuous
    refine hnonneg.inter ?_
    refine isClosed_le ?_ continuous_const
    refine Continuous.norm (Continuous.sub
      ((EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp ?_) continuous_const)
    rw [continuous_pi_iff]
    intro i
    exact (continuous_finset_sum_local Finset.univ fun k _ ↦
      continuous_const.mul (coordCLM (Fin.castAdd n k)).continuous).sub
      (continuous_finset_sum_local Finset.univ fun k _ ↦
        continuous_const.mul (coordCLM (Fin.natAdd n k)).continuous)
  exact rwl1_split_convergence_and_rate_of_sa hε hclosed (fun _ hz ↦ hz.1)
    (isSemialgebraic_rwl1NoisySet A b hδ) hz_mem hz_step

end RWL1Split

end Papers.arxiv_2505_00221
