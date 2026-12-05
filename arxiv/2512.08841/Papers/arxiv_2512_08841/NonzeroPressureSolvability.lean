module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mukthesh Mahadev, Marc Gerritsma,
   "Space-time discretization for barotropic flow stemming from a multisymplectic variational
   formulation", arXiv:2512.08841 (v1), https://arxiv.org/abs/2512.08841. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08841.LagrangianContinuum
public import Papers.arxiv_2512_08841.SpaceTimeBasis
public import Papers.arxiv_2512_08841.AlgebraicReduction
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Nonzero-Pressure Single-Slab Solvability of the Discrete Space-Time System

This module formalizes (under standard Lean axioms) single-slab algebraic reduction and
well-posedness (global linear solvability for nonzero gauge pressure `Pw` and local nonlinear
pressure-coupled solvability via Banach/Picard fixed-point contraction) for the `6 × 6` discrete
space-time variational system `IsDiscreteSpaceTimeSolution` from Mukthesh Mahadev and Marc
Gerritsma, *"Space-time discretization for barotropic flow stemming from a multisymplectic
variational formulation"*, `arXiv:2512.08841v1` (Sections 5.3 and 7.1).

## Main declarations

- **Temporal lifting & discrete antiderivatives**: `constTimeTrace`, `forwardTimeAntideriv`,
  `backwardTimeAntideriv`, `eq_constTimeTrace_add_forwardTimeAntideriv`,
  `eq_zero_of_traceFinal_and_backwardTimeAntideriv`.
- **Reduced `2 × 2` block-matrix equivalence**: `reducedPKMatrix`, `reducedRHSX`, `reducedRHSY`,
  `reducedSpaceTimeMatrix`, `reducedSpaceTime_iff_isDiscreteSpaceTimeSolution`.
- **Global unique solvability for fixed nonzero pressure `Pw`**:
  `existsUnique_isDiscreteSpaceTimeSolution_of_coercive`,
  `existsUnique_isDiscreteSpaceTimeSolution_small_pressure`,
  `existsUnique_isDiscreteSpaceTimeSolution_spatialOrder_zero`.
- See `NonlinearPressureSolvability` for local nonlinear pressure-coupled solvability via
  Picard/Banach fixed-point contraction.
-/

namespace Papers.arxiv_2512_08841

open Matrix MeasureTheory Set
open scoped BigOperators Interval Polynomial

public section

/-! ### Internal Summation and Integration Helpers -/

private lemma sum_prod3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α × β × γ → ℝ) : (∑ x : α × β × γ, f x) = ∑ a : α, ∑ b : β, ∑ c : γ, f (a, b, c) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ ↦ Fintype.sum_prod_type _

private lemma sum2_ite_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (a₀ : α) (b₀ : β) (g : α → β → ℝ) :
    (∑ a : α, ∑ b : β, if a = a₀ ∧ b = b₀ then g a b else 0) = g a₀ b₀ := by
  rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [ha]) (fun h ↦ (h (Finset.mem_univ a₀)).elim)]
  simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma sum3_ite_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (a₀ : α) (b₀ : β) (c₀ : γ)
    (g : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, if a = a₀ ∧ b = b₀ ∧ c = c₀ then g a b c else 0) =
      g a₀ b₀ c₀ := by
  rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [ha]) (fun h ↦ (h (Finset.mem_univ a₀)).elim)]
  simp only [true_and]; exact sum2_ite_eq b₀ c₀ (g a₀)

private lemma dotProduct_mulVec_eq {α β : Type*} [Fintype α] [Fintype β]
    (u : α → ℝ) (A : Matrix α β ℝ) (v : β → ℝ) : u ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-! ## 1. Temporal Lifting and Discrete Antiderivative Operators -/

/-- Lift a 2D spatial nodal field `u` to a constant-in-time space-time primal nodal field. -/
def constTimeTrace {N Nt : ℕ} (u : SpatialNodeIdx N → ℝ) : PrimalNodeIdx N Nt → ℝ :=
  fun (i, j, _) ↦ u (i, j)

/-- Unapplied definitional unfolding of `constTimeTrace`. -/
theorem constTimeTrace_def {N Nt : ℕ} (u : SpatialNodeIdx N → ℝ) :
    constTimeTrace (Nt := Nt) u = fun (i, j, _) ↦ u (i, j) := by rfl

/-- Pointwise evaluation formula for `constTimeTrace`. -/
@[simp, grind =]
theorem constTimeTrace_apply {N Nt : ℕ} (u : SpatialNodeIdx N → ℝ) (idx : PrimalNodeIdx N Nt) :
    constTimeTrace u idx = u (idx.1, idx.2.1) := by rfl

/-- Constant-in-time primal nodal fields lie in the kernel of `spaceTimeEt`. -/
@[simp]
theorem spaceTimeEt_mulVec_constTimeTrace {N Nt : ℕ} (u : SpatialNodeIdx N → ℝ) :
    spaceTimeEt N Nt *ᵥ constTimeTrace u = 0 := by
  ext ⟨i, j, k⟩; simp [spaceTimeEt_mulVec, FiniteElement.tensorGrad_snd_snd_apply]

/-- Initial temporal trace restriction of `constTimeTrace u` recovers `u`. -/
theorem transpose_temporalTraceInit_mulVec_constTimeTrace {N Nt : ℕ}
    (u : SpatialNodeIdx N → ℝ) :
    (temporalTraceInit N Nt)ᵀ *ᵥ constTimeTrace u = u := by
  ext ⟨i, j⟩; rw [transpose_temporalTraceInit_mulVec]; rfl

/-- Final temporal trace restriction of `constTimeTrace u` recovers `u`. -/
theorem transpose_temporalTraceFinal_mulVec_constTimeTrace {N Nt : ℕ}
    (u : SpatialNodeIdx N → ℝ) :
    (temporalTraceFinal N Nt)ᵀ *ᵥ constTimeTrace u = u := by
  ext ⟨i, j⟩; rw [transpose_temporalTraceFinal_mulVec]; rfl

/-- Forward discrete temporal antiderivative mapping temporal-edge fields `V` to primal nodal
fields vanishing at `k = 0`. -/
def forwardTimeAntideriv {N Nt : ℕ} (V : TauEdgeIdx N Nt → ℝ) : PrimalNodeIdx N Nt → ℝ :=
  fun (i, j, k) ↦ ∑ m : Fin Nt, if m.val < k.val then V (i, j, m) else 0

/-- Unapplied definitional unfolding of `forwardTimeAntideriv`. -/
theorem forwardTimeAntideriv_def {N Nt : ℕ} (V : TauEdgeIdx N Nt → ℝ) :
    forwardTimeAntideriv V =
      fun (i, j, k) ↦ ∑ m : Fin Nt, if m.val < k.val then V (i, j, m) else 0 := by rfl

/-- Pointwise evaluation formula for `forwardTimeAntideriv`. -/
@[simp, grind =]
theorem forwardTimeAntideriv_apply {N Nt : ℕ} (V : TauEdgeIdx N Nt → ℝ)
    (idx : PrimalNodeIdx N Nt) :
    forwardTimeAntideriv V idx =
      ∑ m : Fin Nt, if m.val < idx.2.2.val then V (idx.1, idx.2.1, m) else 0 := by rfl

/-- `forwardTimeAntideriv` is a right inverse to `spaceTimeEt`. -/
@[simp]
theorem spaceTimeEt_mulVec_forwardTimeAntideriv {N Nt : ℕ} (V : TauEdgeIdx N Nt → ℝ) :
    spaceTimeEt N Nt *ᵥ forwardTimeAntideriv V = V := by
  ext ⟨i, j, k₀⟩
  rw [spaceTimeEt_mulVec, FiniteElement.tensorGrad_snd_snd_apply]
  dsimp only [forwardTimeAntideriv]
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k₀]
  · simp [Fin.val_succ, Fin.val_castSucc]
  · intro m _ hm
    have hne : m.val ≠ k₀.val := fun hval ↦ hm (Fin.ext hval)
    have hiff : m.val < k₀.val + 1 ↔ m.val < k₀.val := by omega
    simp only [Fin.val_succ, Fin.val_castSucc]
    by_cases hlt : m.val < k₀.val
    · simp [hlt, hiff.mpr hlt]
    · simp [hlt, mt hiff.mp hlt]
  · intro hk₀; exact (hk₀ (Finset.mem_univ k₀)).elim

/-- Initial temporal trace of `forwardTimeAntideriv V` vanishes identically. -/
theorem transpose_temporalTraceInit_mulVec_forwardTimeAntideriv {N Nt : ℕ}
    (V : TauEdgeIdx N Nt → ℝ) :
    (temporalTraceInit N Nt)ᵀ *ᵥ forwardTimeAntideriv V = 0 := by
  ext ⟨i, j⟩; rw [transpose_temporalTraceInit_mulVec]; simp

/-- Exact affine decomposition of any primal nodal field `φ` into its initial trace
`constTimeTrace ((temporalTraceInit N Nt)ᵀ *ᵥ φ)` and
`forwardTimeAntideriv (spaceTimeEt N Nt *ᵥ φ)`. -/
theorem eq_constTimeTrace_add_forwardTimeAntideriv {N Nt : ℕ} (φ : PrimalNodeIdx N Nt → ℝ) :
    φ = constTimeTrace ((temporalTraceInit N Nt)ᵀ *ᵥ φ) +
      forwardTimeAntideriv (spaceTimeEt N Nt *ᵥ φ) := by
  let ψ := φ - (constTimeTrace ((temporalTraceInit N Nt)ᵀ *ᵥ φ) +
    forwardTimeAntideriv (spaceTimeEt N Nt *ᵥ φ))
  have h0 : (temporalTraceInit N Nt)ᵀ *ᵥ ψ = 0 := by
    simp [ψ, Matrix.mulVec_sub, Matrix.mulVec_add]; rfl
  have ht : spaceTimeEt N Nt *ᵥ ψ = 0 := by
    simp [ψ, Matrix.mulVec_sub, Matrix.mulVec_add]
  suffices h : ψ = 0 from sub_eq_zero.mp h
  ext ⟨i, j, k⟩
  exact Fin.induction (by simpa [transpose_temporalTraceInit_mulVec] using congrFun h0 (i, j))
    (fun m ih ↦ by
      have hm := congrFun ht (i, j, m)
      rw [spaceTimeEt_mulVec, FiniteElement.tensorGrad_snd_snd_apply] at hm
      simp only [Pi.zero_apply] at hm ih ⊢; linarith) k

/-- Dual temporal cumulative operator mapping primal nodal residuals `R` to temporal-edge
cochains via cumulative summation from `0` up to `m`. -/
def backwardTimeAntideriv {N Nt : ℕ} (R : PrimalNodeIdx N Nt → ℝ) : TauEdgeIdx N Nt → ℝ :=
  fun (i, j, m) ↦ ∑ k : Fin (Nt + 1), if k.val ≤ m.val then R (i, j, k) else 0

/-- Unapplied definitional unfolding of `backwardTimeAntideriv`. -/
theorem backwardTimeAntideriv_def {N Nt : ℕ} (R : PrimalNodeIdx N Nt → ℝ) :
    backwardTimeAntideriv R =
      fun (i, j, m) ↦ ∑ k : Fin (Nt + 1), if k.val ≤ m.val then R (i, j, k) else 0 := by rfl

/-- Pointwise evaluation formula for `backwardTimeAntideriv`. -/
@[simp, grind =]
theorem backwardTimeAntideriv_apply {N Nt : ℕ} (R : PrimalNodeIdx N Nt → ℝ)
    (idx : TauEdgeIdx N Nt) :
    backwardTimeAntideriv R idx =
      ∑ k : Fin (Nt + 1), if k.val ≤ idx.2.2.val then R (idx.1, idx.2.1, k) else 0 := by rfl

/-- `backwardTimeAntideriv` is a negative left inverse to `(spaceTimeEt N Nt)ᵀ`. -/
@[simp]
theorem backwardTimeAntideriv_transpose_spaceTimeEt_mulVec {N Nt : ℕ}
    (π : TauEdgeIdx N Nt → ℝ) :
    backwardTimeAntideriv ((spaceTimeEt N Nt)ᵀ *ᵥ π) = -π := by
  ext ⟨i, j, m⟩
  let ψ : PrimalNodeIdx N Nt → ℝ :=
    fun (i', j', k) ↦ if i' = i ∧ j' = j ∧ k.val ≤ m.val then 1 else 0
  have hlhs : backwardTimeAntideriv ((spaceTimeEt N Nt)ᵀ *ᵥ π) (i, j, m) =
      ψ ⬝ᵥ ((spaceTimeEt N Nt)ᵀ *ᵥ π) := by
    rw [backwardTimeAntideriv_apply, dotProduct, sum_prod3,
      Finset.sum_eq_single i (fun _ _ hi' ↦ by simp [ψ, hi']) (by simp),
      Finset.sum_eq_single j (fun _ _ hj' ↦ by simp [ψ, hj']) (by simp)]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k.val ≤ m.val <;> simp [ψ, hk]
  have hstep : spaceTimeEt N Nt *ᵥ ψ =
      fun (i', j', m') ↦ if i' = i ∧ j' = j ∧ m' = m then -1 else 0 := by
    ext ⟨i', j', m'⟩
    rw [spaceTimeEt_mulVec, FiniteElement.tensorGrad_snd_snd_apply]
    by_cases hi : i' = i <;> by_cases hj : j' = j
    · subst hi hj
      by_cases hm : m' = m
      · subst hm; simp [ψ, Fin.val_succ, Fin.val_castSucc]
      · have hne : m'.val ≠ m.val := fun hval ↦ hm (Fin.ext hval)
        have hiff : m'.val + 1 ≤ m.val ↔ m'.val ≤ m.val := by omega
        simp only [ψ, Fin.val_succ, Fin.val_castSucc, true_and, hm, ↓reduceIte]
        by_cases hle : m'.val ≤ m.val <;> simp [hle, hiff]
    · simp [ψ, hi, hj]
    · simp [ψ, hi, hj]
    · simp [ψ, hi, hj]
  rw [hlhs, dotProduct_mulVec_eq, Matrix.transpose_transpose, hstep, dotProduct, sum_prod3,
    Pi.neg_apply,
    Finset.sum_eq_single i (fun _ _ hi' ↦ by simp [hi']) (by simp),
    Finset.sum_eq_single j (fun _ _ hj' ↦ by simp [hj']) (by simp),
    Finset.sum_eq_single m (fun _ _ hm' ↦ by simp [hm']) (by simp)]
  simp

/-- `backwardTimeAntideriv` annihilates the image of `temporalTraceFinal`. -/
@[simp]
theorem backwardTimeAntideriv_temporalTraceFinal_mulVec {N Nt : ℕ}
    (p : SpatialNodeIdx N → ℝ) :
    backwardTimeAntideriv (temporalTraceFinal N Nt *ᵥ p) = 0 := by
  ext ⟨i, j, m⟩
  rw [backwardTimeAntideriv_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  split_ifs with hk
  · have hne : k ≠ Fin.last Nt := fun heq ↦ by
      have hval := congrArg Fin.val heq
      simp only [Fin.val_last] at hval
      omega
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j' _ ↦ by
      simp [temporalTraceFinal_apply, hne]
  · rfl

/-- `backwardTimeAntideriv` maps `temporalTraceInit N Nt *ᵥ p` to the constant-in-time edge
extension of `p`. -/
theorem backwardTimeAntideriv_temporalTraceInit_mulVec {N Nt : ℕ}
    (p : SpatialNodeIdx N → ℝ) (idx : TauEdgeIdx N Nt) :
    backwardTimeAntideriv (temporalTraceInit N Nt *ᵥ p) idx = p (idx.1, idx.2.1) := by
  rcases idx with ⟨i, j, m⟩
  rw [backwardTimeAntideriv_apply]
  rw [Finset.sum_eq_single (0 : Fin (Nt + 1))]
  · simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, temporalTraceInit_apply, ite_mul, one_mul, zero_mul, and_true]
    simpa [eq_comm] using sum2_ite_eq i j fun i' j' ↦ p (i', j')
  · intro k _ hk
    have hkpos : k.val ≠ 0 := fun hval ↦ hk (Fin.ext hval)
    split_ifs with hle
    · rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j' _ ↦ by
        simp [temporalTraceInit_apply, hk]
    · rfl
  · intro h0; exact (h0 (Finset.mem_univ 0)).elim

/-- A primal nodal field `R` vanishes identically whenever both its final temporal trace
`(temporalTraceFinal N Nt)ᵀ *ᵥ R` and its `backwardTimeAntideriv R` vanish. -/
theorem eq_zero_of_traceFinal_and_backwardTimeAntideriv {N Nt : ℕ}
    {R : PrimalNodeIdx N Nt → ℝ}
    (hfinal : (temporalTraceFinal N Nt)ᵀ *ᵥ R = 0)
    (hback : backwardTimeAntideriv R = 0) : R = 0 := by
  ext ⟨i, j, k⟩
  rw [Pi.zero_apply]
  by_cases hlast : k.val = Nt
  · rw [(Fin.ext hlast : k = Fin.last Nt)]
    simpa [transpose_temporalTraceFinal_mulVec] using congrFun hfinal (i, j)
  · have hklt : k.val < Nt := by omega
    let m : Fin Nt := ⟨k.val, hklt⟩
    rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
    · have hb := congrFun hback (i, j, m)
      rw [backwardTimeAntideriv_apply, Pi.zero_apply, Finset.sum_eq_single k] at hb
      · simpa [m] using hb
      · intro k' _ hk'
        have hne : k'.val ≠ k.val := fun hval ↦ hk' (Fin.ext hval)
        have hnot : ¬(k'.val ≤ m.val) := by dsimp [m]; omega
        simp [hnot]
      · simp
    · let m₀ : Fin Nt := ⟨k.val - 1, by omega⟩
      have hb1 := congrFun hback (i, j, m)
      have hb0 := congrFun hback (i, j, m₀)
      rw [backwardTimeAntideriv_apply, Pi.zero_apply] at hb1 hb0
      have hdiff :
          (∑ k' : Fin (Nt + 1), if k'.val ≤ m.val then R (i, j, k') else 0) -
          (∑ k' : Fin (Nt + 1), if k'.val ≤ m₀.val then R (i, j, k') else 0) =
          R (i, j, k) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
        · have h1 : k.val ≤ m.val := by dsimp [m]; omega
          have h0 : ¬(k.val ≤ m₀.val) := by dsimp [m₀]; omega
          simp [h1, h0]
        · intro k' _ hk'
          have hne : k'.val ≠ k.val := fun hval ↦ hk' (Fin.ext hval)
          have hiff : k'.val ≤ m.val ↔ k'.val ≤ m₀.val := by dsimp [m, m₀]; omega
          by_cases hle : k'.val ≤ m₀.val <;> simp [hle, hiff]
        · simp
      linarith

/-! ## 2. Reduced `2 × 2` Block-Matrix Space-Time System -/

/-- Reduced temporal-edge Piola–Kirchhoff operator
`V ↦ - backwardTimeAntideriv (discretePKMatrix ξ η τ Pw *ᵥ forwardTimeAntideriv V)`. -/
noncomputable def reducedPKMatrix {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (Pw : ℝ → ℝ → ℝ → ℝ) :
    Matrix (TauEdgeIdx N Nt) (TauEdgeIdx N Nt) ℝ :=
  Matrix.of fun (i, j, m) (i', j', m') ↦
    - ∑ k : Fin (Nt + 1), ∑ k' : Fin (Nt + 1),
      if k.val ≤ m.val ∧ m'.val < k'.val then
        discretePKMatrix ξ η τ Pw (i, j, k) (i', j', k')
      else 0

/-- Unapplied definitional unfolding of `reducedPKMatrix`. -/
theorem reducedPKMatrix_def {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (Pw : ℝ → ℝ → ℝ → ℝ) :
    reducedPKMatrix ξ η τ Pw = Matrix.of fun (i, j, m) (i', j', m') ↦
      - ∑ k : Fin (Nt + 1), ∑ k' : Fin (Nt + 1),
        if k.val ≤ m.val ∧ m'.val < k'.val then
          discretePKMatrix ξ η τ Pw (i, j, k) (i', j', k')
        else 0 := by rfl

/-- Entrywise evaluation formula for `reducedPKMatrix`. -/
@[simp, grind =]
theorem reducedPKMatrix_apply {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (Pw : ℝ → ℝ → ℝ → ℝ) (a b : TauEdgeIdx N Nt) :
    reducedPKMatrix ξ η τ Pw a b =
      - ∑ k : Fin (Nt + 1), ∑ k' : Fin (Nt + 1),
        if k.val ≤ a.2.2.val ∧ b.2.2.val < k'.val then
          discretePKMatrix ξ η τ Pw (a.1, a.2.1, k) (b.1, b.2.1, k')
        else 0 := by rfl

private lemma sum_ite_swap_time {Nt : ℕ} (D : Fin (Nt + 1) → Fin (Nt + 1) → ℝ)
    (V : Fin Nt → ℝ) (m : Fin Nt) :
    (∑ m' : Fin Nt, (∑ k : Fin (Nt + 1), ∑ k' : Fin (Nt + 1),
      if k.val ≤ m.val ∧ m'.val < k'.val then D k k' else 0) * V m') =
    ∑ k : Fin (Nt + 1), if k.val ≤ m.val then
      ∑ k' : Fin (Nt + 1), D k k' * (∑ m' : Fin Nt, if m'.val < k'.val then V m' else 0)
    else 0 := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k.val ≤ m.val
  · simp only [hk, true_and, ↓reduceIte]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    by_cases hm' : m'.val < k'.val <;> simp [hm']
  · simp [hk]

/-- Action of `reducedPKMatrix` on a temporal-edge vector `V` expressed via `backwardTimeAntideriv`,
`discretePKMatrix`, and `forwardTimeAntideriv`. -/
theorem reducedPKMatrix_mulVec {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (Pw : ℝ → ℝ → ℝ → ℝ) (V : TauEdgeIdx N Nt → ℝ) :
    reducedPKMatrix ξ η τ Pw *ᵥ V =
      - backwardTimeAntideriv (discretePKMatrix ξ η τ Pw *ᵥ forwardTimeAntideriv V) := by
  ext ⟨i, j, m⟩
  rw [Matrix.mulVec, dotProduct, sum_prod3, Pi.neg_apply, backwardTimeAntideriv_apply]
  simp_rw [reducedPKMatrix_apply, neg_mul, Finset.sum_neg_distrib]
  congr 1
  let F : Fin (N + 1) → Fin (N + 1) → Fin (Nt + 1) → ℝ := fun i' j' k ↦
    if k.val ≤ m.val then
      ∑ k' : Fin (Nt + 1), discretePKMatrix ξ η τ Pw (i, j, k) (i', j', k') *
        (∑ m' : Fin Nt, if m'.val < k'.val then V (i', j', m') else 0)
    else 0
  have h1 : (∑ i' : Fin (N + 1), ∑ j' : Fin (N + 1), ∑ m' : Fin Nt,
      (∑ k : Fin (Nt + 1), ∑ k' : Fin (Nt + 1),
        if k.val ≤ m.val ∧ m'.val < k'.val then
          discretePKMatrix ξ η τ Pw (i, j, k) (i', j', k') else 0) * V (i', j', m')) =
      ∑ i' : Fin (N + 1), ∑ j' : Fin (N + 1), ∑ k : Fin (Nt + 1), F i' j' k :=
    Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦
      sum_ite_swap_time (fun k k' ↦ discretePKMatrix ξ η τ Pw (i, j, k) (i', j', k'))
        (fun m' ↦ V (i', j', m')) m
  have h2 : (∑ i' : Fin (N + 1), ∑ j' : Fin (N + 1), ∑ k : Fin (Nt + 1), F i' j' k) =
      ∑ k : Fin (Nt + 1), ∑ i' : Fin (N + 1), ∑ j' : Fin (N + 1), F i' j' k :=
    (Finset.sum_congr rfl fun i' _ ↦ Finset.sum_comm (f := F i')).trans Finset.sum_comm
  rw [h1, h2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [F]
  by_cases hk : k.val ≤ m.val
  · simp only [hk, ↓reduceIte]
    rw [Matrix.mulVec, dotProduct, sum_prod3]
    refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
    simp_rw [forwardTimeAntideriv_apply]
  · simp [hk]

/-- Zero gauge pressure produces the zero `reducedPKMatrix`. -/
@[simp]
theorem reducedPKMatrix_zero {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ) :
    reducedPKMatrix ξ η τ (fun _ _ _ ↦ 0) = 0 := by
  ext a b; simp [reducedPKMatrix_apply]

/-- Reduced `x`-momentum right-hand side incorporating `πhat0_x` and `φ0_y`. -/
noncomputable def reducedRHSX {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (Pw : ℝ → ℝ → ℝ → ℝ)
    (φ0_y πhat0_x : SpatialNodeIdx N → ℝ) : TauEdgeIdx N Nt → ℝ :=
  fun (i, j, m) ↦ πhat0_x (i, j) +
    backwardTimeAntideriv (discretePKMatrix ξ η τ Pw *ᵥ constTimeTrace φ0_y) (i, j, m)

/-- Unapplied definitional unfolding of `reducedRHSX`. -/
theorem reducedRHSX_def {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (Pw : ℝ → ℝ → ℝ → ℝ)
    (φ0_y πhat0_x : SpatialNodeIdx N → ℝ) :
    reducedRHSX ξ η τ Pw φ0_y πhat0_x = fun (i, j, m) ↦ πhat0_x (i, j) +
      backwardTimeAntideriv (discretePKMatrix ξ η τ Pw *ᵥ constTimeTrace φ0_y) (i, j, m) := by
  rfl

/-- Pointwise evaluation formula for `reducedRHSX`. -/
@[simp, grind =]
theorem reducedRHSX_apply {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (Pw : ℝ → ℝ → ℝ → ℝ)
    (φ0_y πhat0_x : SpatialNodeIdx N → ℝ) (idx : TauEdgeIdx N Nt) :
    reducedRHSX ξ η τ Pw φ0_y πhat0_x idx = πhat0_x (idx.1, idx.2.1) +
      backwardTimeAntideriv (discretePKMatrix ξ η τ Pw *ᵥ constTimeTrace φ0_y) idx := by
  rfl

/-- Reduced `y`-momentum right-hand side incorporating `πhat0_y` and `φ0_x`. -/
noncomputable def reducedRHSY {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (Pw : ℝ → ℝ → ℝ → ℝ)
    (φ0_x πhat0_y : SpatialNodeIdx N → ℝ) : TauEdgeIdx N Nt → ℝ :=
  fun (i, j, m) ↦ πhat0_y (i, j) -
    backwardTimeAntideriv (discretePKMatrix ξ η τ Pw *ᵥ constTimeTrace φ0_x) (i, j, m)

/-- Unapplied definitional unfolding of `reducedRHSY`. -/
theorem reducedRHSY_def {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (Pw : ℝ → ℝ → ℝ → ℝ)
    (φ0_x πhat0_y : SpatialNodeIdx N → ℝ) :
    reducedRHSY ξ η τ Pw φ0_x πhat0_y = fun (i, j, m) ↦ πhat0_y (i, j) -
      backwardTimeAntideriv (discretePKMatrix ξ η τ Pw *ᵥ constTimeTrace φ0_x) (i, j, m) := by
  rfl

/-- Pointwise evaluation formula for `reducedRHSY`. -/
@[simp, grind =]
theorem reducedRHSY_apply {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (Pw : ℝ → ℝ → ℝ → ℝ)
    (φ0_x πhat0_y : SpatialNodeIdx N → ℝ) (idx : TauEdgeIdx N Nt) :
    reducedRHSY ξ η τ Pw φ0_x πhat0_y idx = πhat0_y (idx.1, idx.2.1) -
      backwardTimeAntideriv (discretePKMatrix ξ η τ Pw *ᵥ constTimeTrace φ0_x) idx := by
  rfl

/-- Reduced `2 × 2` block-matrix operator on
`(Vx, Vy) ∈ (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ)`. -/
noncomputable def reducedSpaceTimeMatrix {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (ρ₀ : ℝ) (Pw : ℝ → ℝ → ℝ → ℝ) :
    Matrix (TauEdgeIdx N Nt ⊕ TauEdgeIdx N Nt) (TauEdgeIdx N Nt ⊕ TauEdgeIdx N Nt) ℝ :=
  Matrix.fromBlocks (velocityMassMatrix ξ η τ ρ₀) (reducedPKMatrix ξ η τ Pw)
    (-reducedPKMatrix ξ η τ Pw) (velocityMassMatrix ξ η τ ρ₀)

/-- Unapplied definitional unfolding of `reducedSpaceTimeMatrix`. -/
theorem reducedSpaceTimeMatrix_def {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (ρ₀ : ℝ) (Pw : ℝ → ℝ → ℝ → ℝ) :
    reducedSpaceTimeMatrix ξ η τ ρ₀ Pw =
      Matrix.fromBlocks (velocityMassMatrix ξ η τ ρ₀) (reducedPKMatrix ξ η τ Pw)
        (-reducedPKMatrix ξ η τ Pw) (velocityMassMatrix ξ η τ ρ₀) := by rfl

/-- Entrywise evaluation formula for `reducedSpaceTimeMatrix`. -/
@[simp, grind =]
theorem reducedSpaceTimeMatrix_apply {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (ρ₀ : ℝ) (Pw : ℝ → ℝ → ℝ → ℝ)
    (a b : TauEdgeIdx N Nt ⊕ TauEdgeIdx N Nt) :
    reducedSpaceTimeMatrix ξ η τ ρ₀ Pw a b =
      Matrix.fromBlocks (velocityMassMatrix ξ η τ ρ₀) (reducedPKMatrix ξ η τ Pw)
        (-reducedPKMatrix ξ η τ Pw) (velocityMassMatrix ξ η τ ρ₀) a b := by rfl

/-- Block matrix-vector product formula for `reducedSpaceTimeMatrix`. -/
theorem reducedSpaceTimeMatrix_mulVec {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (ρ₀ : ℝ) (Pw : ℝ → ℝ → ℝ → ℝ)
    (Vx Vy : TauEdgeIdx N Nt → ℝ) :
    reducedSpaceTimeMatrix ξ η τ ρ₀ Pw *ᵥ Sum.elim Vx Vy =
      Sum.elim
        (velocityMassMatrix ξ η τ ρ₀ *ᵥ Vx + reducedPKMatrix ξ η τ Pw *ᵥ Vy)
        (-reducedPKMatrix ξ η τ Pw *ᵥ Vx + velocityMassMatrix ξ η τ ρ₀ *ᵥ Vy) := by
  rw [reducedSpaceTimeMatrix_def, Matrix.fromBlocks_mulVec]
  ext s; rcases s with a | a <;> rfl

/-- Additivity of `backwardTimeAntideriv`. -/
theorem backwardTimeAntideriv_add {N Nt : ℕ} (R₁ R₂ : PrimalNodeIdx N Nt → ℝ) :
    backwardTimeAntideriv (R₁ + R₂) = backwardTimeAntideriv R₁ + backwardTimeAntideriv R₂ := by
  ext ⟨i, j, m⟩; simp only [backwardTimeAntideriv_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring

/-- Negation compatibility of `backwardTimeAntideriv`. -/
theorem backwardTimeAntideriv_neg {N Nt : ℕ} (R : PrimalNodeIdx N Nt → ℝ) :
    backwardTimeAntideriv (-R) = -backwardTimeAntideriv R := by
  ext ⟨i, j, m⟩; simp only [backwardTimeAntideriv_apply, Pi.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring

private lemma transpose_temporalTraceFinal_mulVec_transpose_spaceTimeEt {N Nt : ℕ}
    (π : TauEdgeIdx N Nt → ℝ) (i j : Fin (N + 1)) :
    ((temporalTraceFinal N Nt)ᵀ *ᵥ ((spaceTimeEt N Nt)ᵀ *ᵥ π)) (i, j) =
      ∑ m : Fin Nt, if m.val + 1 = Nt then π (i, j, m) else 0 := by
  rw [transpose_temporalTraceFinal_mulVec]; dsimp only
  let ψ : PrimalNodeIdx N Nt → ℝ :=
    fun (i', j', k) ↦ if i' = i ∧ j' = j ∧ k = Fin.last Nt then 1 else 0
  have hlhs : ((spaceTimeEt N Nt)ᵀ *ᵥ π) (i, j, Fin.last Nt) =
      ψ ⬝ᵥ ((spaceTimeEt N Nt)ᵀ *ᵥ π) := by
    rw [dotProduct, sum_prod3,
      Finset.sum_eq_single i (fun _ _ hi' ↦ by simp [ψ, hi']) (by simp),
      Finset.sum_eq_single j (fun _ _ hj' ↦ by simp [ψ, hj']) (by simp),
      Finset.sum_eq_single (Fin.last Nt) (fun _ _ hk ↦ by simp [ψ, hk]) (by simp)]
    simp [ψ]
  have hstep : spaceTimeEt N Nt *ᵥ ψ =
      fun (i', j', m) ↦ if i' = i ∧ j' = j ∧ m.val + 1 = Nt then 1 else 0 := by
    ext ⟨i', j', m⟩
    rw [spaceTimeEt_mulVec, FiniteElement.tensorGrad_snd_snd_apply]
    by_cases hi : i' = i <;> by_cases hj : j' = j
    · subst hi hj
      have hcast : (m.castSucc : Fin (Nt + 1)) ≠ Fin.last Nt := fun heq ↦ by
        have hval := congrArg Fin.val heq; simp only [Fin.val_castSucc, Fin.val_last] at hval; omega
      have hsucc : (m.succ : Fin (Nt + 1)) = Fin.last Nt ↔ m.val + 1 = Nt := by
        simp [Fin.ext_iff, Fin.val_succ, Fin.val_last]
      simp only [ψ, hcast, hsucc, and_false, ↓reduceIte, sub_zero, true_and]
    · simp [ψ, hi, hj]
    · simp [ψ, hi, hj]
    · simp [ψ, hi, hj]
  rw [hlhs, dotProduct_mulVec_eq, Matrix.transpose_transpose, hstep, dotProduct, sum_prod3,
    Finset.sum_eq_single i (fun _ _ hi' ↦ by simp [hi']) (by simp),
    Finset.sum_eq_single j (fun _ _ hj' ↦ by simp [hj']) (by simp)]
  exact Finset.sum_congr rfl fun m _ ↦ by by_cases hm : m.val + 1 = Nt <;> simp [hm]

private lemma sum_fin_succ_eq_sum_le_add_last {Nt : ℕ} (hNt : 0 < Nt)
    (g : Fin (Nt + 1) → ℝ) :
    (∑ k : Fin (Nt + 1), g k) =
      (∑ k : Fin (Nt + 1), if k.val ≤ Nt - 1 then g k else 0) + g (Fin.last Nt) := by
  have h1 : (∑ k : Fin (Nt + 1), g k) =
      ∑ k : Fin (Nt + 1),
        ((if k.val ≤ Nt - 1 then g k else 0) + (if k = Fin.last Nt then g k else 0)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k = Fin.last Nt
    · rw [hk]
      have hnot : ¬((Fin.last Nt : Fin (Nt + 1)).val ≤ Nt - 1) := by
        rw [Fin.val_last]; omega
      simp only [hnot, ↓reduceIte, zero_add]
    · have hk' : k.val ≠ Nt := fun hval ↦ hk (Fin.ext hval)
      have hle : k.val ≤ Nt - 1 := by omega
      simp [hle, hk]
  rw [h1, Finset.sum_add_distrib]
  simp

private lemma momentum_eq_iff_backward_and_final {N Nt : ℕ}
    (π : TauEdgeIdx N Nt → ℝ) (F : PrimalNodeIdx N Nt → ℝ)
    (πhat0 πhat1 : SpatialNodeIdx N → ℝ) :
    ((spaceTimeEt N Nt)ᵀ *ᵥ π + F - temporalTraceFinal N Nt *ᵥ πhat1 =
      -(temporalTraceInit N Nt *ᵥ πhat0)) ↔
      (π = (fun idx : TauEdgeIdx N Nt ↦
        πhat0 (idx.1, idx.2.1) + backwardTimeAntideriv F idx) ∧
       πhat1 = (fun idx : SpatialNodeIdx N ↦
        πhat0 idx + ∑ k : Fin (Nt + 1), F (idx.1, idx.2, k))) := by
  let R : PrimalNodeIdx N Nt → ℝ :=
    (spaceTimeEt N Nt)ᵀ *ᵥ π + F - temporalTraceFinal N Nt *ᵥ πhat1 +
      temporalTraceInit N Nt *ᵥ πhat0
  have hR_iff : ((spaceTimeEt N Nt)ᵀ *ᵥ π + F - temporalTraceFinal N Nt *ᵥ πhat1 =
      -(temporalTraceInit N Nt *ᵥ πhat0)) ↔ R = 0 := by
    rw [← sub_eq_zero, sub_neg_eq_add]
  rw [hR_iff]
  have hback_R : backwardTimeAntideriv R =
      -π + backwardTimeAntideriv F + fun idx : TauEdgeIdx N Nt ↦ πhat0 (idx.1, idx.2.1) := by
    dsimp only [R]
    rw [sub_eq_add_neg ((spaceTimeEt N Nt)ᵀ *ᵥ π + F), backwardTimeAntideriv_add,
      backwardTimeAntideriv_add, backwardTimeAntideriv_add, backwardTimeAntideriv_neg,
      backwardTimeAntideriv_transpose_spaceTimeEt_mulVec,
      backwardTimeAntideriv_temporalTraceFinal_mulVec, neg_zero, add_zero]
    funext idx
    change (-π + backwardTimeAntideriv F) idx +
      backwardTimeAntideriv (temporalTraceInit N Nt *ᵥ πhat0) idx =
      (-π + backwardTimeAntideriv F) idx + πhat0 (idx.1, idx.2.1)
    rw [backwardTimeAntideriv_temporalTraceInit_mulVec]
  have hπ_iff : backwardTimeAntideriv R = 0 ↔
      π = (fun idx : TauEdgeIdx N Nt ↦
        πhat0 (idx.1, idx.2.1) + backwardTimeAntideriv F idx) := by
    rw [hback_R, funext_iff, funext_iff]
    refine forall_congr' fun idx ↦ ?_
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
    constructor <;> intro h <;> linarith
  have hfinal_R : ∀ i j : Fin (N + 1),
      ((temporalTraceFinal N Nt)ᵀ *ᵥ R) (i, j) =
        (∑ m : Fin Nt, if m.val + 1 = Nt then π (i, j, m) else 0) +
          F (i, j, Fin.last Nt) - πhat1 (i, j) +
          (if Nt = 0 then πhat0 (i, j) else 0) := by
    intro i j
    dsimp only [R]
    rw [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply,
      Pi.add_apply, transpose_temporalTraceFinal_mulVec_transpose_spaceTimeEt]
    have hF : ((temporalTraceFinal N Nt)ᵀ *ᵥ F) (i, j) = F (i, j, Fin.last Nt) := by
      rw [transpose_temporalTraceFinal_mulVec]
    have h1 : ((temporalTraceFinal N Nt)ᵀ *ᵥ (temporalTraceFinal N Nt *ᵥ πhat1)) (i, j) =
        πhat1 (i, j) := by
      rw [transpose_temporalTraceFinal_mulVec]
      simp_rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      simp only [temporalTraceFinal_apply, ite_mul, one_mul, zero_mul, and_true]
      simpa [eq_comm] using sum2_ite_eq i j fun i' j' ↦ πhat1 (i', j')
    have h0 : ((temporalTraceFinal N Nt)ᵀ *ᵥ (temporalTraceInit N Nt *ᵥ πhat0)) (i, j) =
        if Nt = 0 then πhat0 (i, j) else 0 := by
      rw [transpose_temporalTraceFinal_mulVec]
      by_cases hNt : Nt = 0
      · subst hNt
        simp_rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        simp only [temporalTraceInit_apply, ite_mul, one_mul, zero_mul, Fin.last_zero, and_true,
          ↓reduceIte]
        simpa [eq_comm] using sum2_ite_eq i j fun i' j' ↦ πhat0 (i', j')
      · have hne : (Fin.last Nt : Fin (Nt + 1)) ≠ 0 := fun heq ↦
          hNt (by simpa [Fin.val_last, Fin.val_zero] using congrArg Fin.val heq)
        simp_rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        simp [temporalTraceInit_apply, hne, hNt]
    rw [hF, h1, h0]
  have hlast_sum : ∀ (hNt : 0 < Nt) (i j : Fin (N + 1)),
      (∑ m : Fin Nt, if m.val + 1 = Nt then
        πhat0 (i, j) + backwardTimeAntideriv F (i, j, m) else 0) =
      πhat0 (i, j) + ∑ k : Fin (Nt + 1), if k.val ≤ Nt - 1 then F (i, j, k) else 0 := by
    intro hNt i j
    let mlast : Fin Nt := ⟨Nt - 1, by omega⟩
    rw [Finset.sum_eq_single mlast]
    · have hml : mlast.val + 1 = Nt := by dsimp [mlast]; omega
      simp [hml, backwardTimeAntideriv_apply, mlast]
    · intro m _ hm
      have hne : m.val + 1 ≠ Nt := fun hval ↦ hm (Fin.ext (by dsimp [mlast]; omega))
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ mlast)).elim
  have hsum_eq : ∀ i j : Fin (N + 1),
      (∑ m : Fin Nt, if m.val + 1 = Nt then
        πhat0 (i, j) + backwardTimeAntideriv F (i, j, m) else 0) +
      F (i, j, Fin.last Nt) - πhat1 (i, j) + (if Nt = 0 then πhat0 (i, j) else 0) =
      πhat0 (i, j) + (∑ k : Fin (Nt + 1), F (i, j, k)) - πhat1 (i, j) := by
    intro i j
    rcases Nat.eq_zero_or_pos Nt with rfl | hNt
    · simp; ring
    · have hne0 : Nt ≠ 0 := by omega
      have hsplit := sum_fin_succ_eq_sum_le_add_last hNt (fun k ↦ F (i, j, k))
      simp only [hne0, ↓reduceIte, hlast_sum hNt i j, hsplit]
      ring
  constructor
  · intro hR0
    have hπ := hπ_iff.mp (by rw [hR0]; ext ⟨i, j, m⟩; simp)
    refine ⟨hπ, ?_⟩
    have hfin0 : (temporalTraceFinal N Nt)ᵀ *ᵥ R = 0 := by rw [hR0, Matrix.mulVec_zero]
    ext ⟨i, j⟩
    have hrow := congrFun hfin0 (i, j)
    rw [hfinal_R, hπ, hsum_eq, Pi.zero_apply] at hrow
    linarith
  · rintro ⟨hπ, hπ1⟩
    refine eq_zero_of_traceFinal_and_backwardTimeAntideriv ?_ (hπ_iff.mpr hπ)
    ext ⟨i, j⟩
    rw [hfinal_R, hπ, hsum_eq, hπ1, Pi.zero_apply, sub_self]

private lemma traceInit_eq_iff_constTimeTrace_add {N Nt : ℕ}
    (φ : PrimalNodeIdx N Nt → ℝ) (φ0 : SpatialNodeIdx N → ℝ) :
    (temporalTraceInit N Nt)ᵀ *ᵥ φ = φ0 ↔
      φ = constTimeTrace φ0 + forwardTimeAntideriv (spaceTimeEt N Nt *ᵥ φ) :=
  ⟨fun h ↦ by rw [← h]; exact eq_constTimeTrace_add_forwardTimeAntideriv φ,
   fun h ↦ by
     conv_lhs => rw [h]
     rw [Matrix.mulVec_add, transpose_temporalTraceInit_mulVec_constTimeTrace,
       transpose_temporalTraceInit_mulVec_forwardTimeAntideriv, add_zero]⟩

private lemma discretePKMatrix_mulVec_split {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (Pw : ℝ → ℝ → ℝ → ℝ)
    (φ : PrimalNodeIdx N Nt → ℝ) (φ0 : SpatialNodeIdx N → ℝ)
    (hφ : φ = constTimeTrace φ0 + forwardTimeAntideriv (spaceTimeEt N Nt *ᵥ φ)) :
    discretePKMatrix ξ η τ Pw *ᵥ φ =
      discretePKMatrix ξ η τ Pw *ᵥ constTimeTrace φ0 +
      discretePKMatrix ξ η τ Pw *ᵥ forwardTimeAntideriv (spaceTimeEt N Nt *ᵥ φ) := by
  rw [← Matrix.mulVec_add, ← hφ]

/-- Exact equivalence between the `6 × 6` block system `IsDiscreteSpaceTimeSolution` and the
reduced `2 × 2` block system `reducedSpaceTimeMatrix` for `(spaceTimeEt N Nt *ᵥ φx,
spaceTimeEt N Nt *ᵥ φy)` paired with closed-form reconstruction of
`(πx, πy, φx, φy, πhat1_x, πhat1_y)`. -/
theorem reducedSpaceTime_iff_isDiscreteSpaceTimeSolution {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ}
    (hρ : 0 < ρ₀) (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) (Pw : ℝ → ℝ → ℝ → ℝ)
    (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ)
    (πx πy : TauEdgeIdx N Nt → ℝ) (φx φy : PrimalNodeIdx N Nt → ℝ)
    (πhat1_x πhat1_y : SpatialNodeIdx N → ℝ) :
    IsDiscreteSpaceTimeSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
        πx πy φx φy πhat1_x πhat1_y ↔
      let Vx := spaceTimeEt N Nt *ᵥ φx
      let Vy := spaceTimeEt N Nt *ᵥ φy
      reducedSpaceTimeMatrix ξ η τ ρ₀ Pw *ᵥ Sum.elim Vx Vy =
        Sum.elim (reducedRHSX ξ η τ Pw φ0_y πhat0_x)
          (reducedRHSY ξ η τ Pw φ0_x πhat0_y) ∧
      πx = velocityMassMatrix ξ η τ ρ₀ *ᵥ Vx ∧
      πy = velocityMassMatrix ξ η τ ρ₀ *ᵥ Vy ∧
      φx = constTimeTrace φ0_x + forwardTimeAntideriv Vx ∧
      φy = constTimeTrace φ0_y + forwardTimeAntideriv Vy ∧
      πhat1_x = (fun idx : SpatialNodeIdx N ↦ πhat0_x idx +
        ∑ k : Fin (Nt + 1), (discretePKMatrix ξ η τ Pw *ᵥ φy) (idx.1, idx.2, k)) ∧
      πhat1_y = (fun idx : SpatialNodeIdx N ↦ πhat0_y idx -
        ∑ k : Fin (Nt + 1), (discretePKMatrix ξ η τ Pw *ᵥ φx) (idx.1, idx.2, k)) := by
  dsimp only
  rw [isDiscreteSpaceTimeSolution_iff,
    algebraicConstitutive_iff_eq_mulVec hρ hξ hη hτ πx φx,
    algebraicConstitutive_iff_eq_mulVec hρ hξ hη hτ πy φy,
    traceInit_eq_iff_constTimeTrace_add φx φ0_x,
    traceInit_eq_iff_constTimeTrace_add φy φ0_y]
  constructor
  · rintro ⟨hπx, hπy, hmomx, hmomy, hφx, hφy⟩
    obtain ⟨hπx_back, hπhat1_x⟩ :=
      (momentum_eq_iff_backward_and_final πx (discretePKMatrix ξ η τ Pw *ᵥ φy)
        πhat0_x πhat1_x).mp hmomx
    obtain ⟨hπy_back, hπhat1_y⟩ :=
      (momentum_eq_iff_backward_and_final πy (-(discretePKMatrix ξ η τ Pw *ᵥ φx))
        πhat0_y πhat1_y).mp (by simpa [sub_eq_add_neg] using hmomy)
    have hredx : velocityMassMatrix ξ η τ ρ₀ *ᵥ (spaceTimeEt N Nt *ᵥ φx) +
        reducedPKMatrix ξ η τ Pw *ᵥ (spaceTimeEt N Nt *ᵥ φy) =
        reducedRHSX ξ η τ Pw φ0_y πhat0_x := by
      rw [← hπx, hπx_back, reducedPKMatrix_mulVec,
        discretePKMatrix_mulVec_split _ _ _ _ φy φ0_y hφy, backwardTimeAntideriv_add]
      ext ⟨i, j, m⟩; simp [reducedRHSX_apply]; ring
    have hredy : -reducedPKMatrix ξ η τ Pw *ᵥ (spaceTimeEt N Nt *ᵥ φx) +
        velocityMassMatrix ξ η τ ρ₀ *ᵥ (spaceTimeEt N Nt *ᵥ φy) =
        reducedRHSY ξ η τ Pw φ0_x πhat0_y := by
      rw [← hπy, hπy_back, Matrix.neg_mulVec, reducedPKMatrix_mulVec, neg_neg,
        backwardTimeAntideriv_neg, discretePKMatrix_mulVec_split _ _ _ _ φx φ0_x hφx,
        backwardTimeAntideriv_add]
      ext ⟨i, j, m⟩; simp [reducedRHSY_apply]; ring
    refine ⟨?_, hπx, hπy, hφx, hφy, hπhat1_x, ?_⟩
    · rw [reducedSpaceTimeMatrix_mulVec, hredx, hredy]
    · ext ⟨i, j⟩; simp [hπhat1_y, sub_eq_add_neg]
  · rintro ⟨hred, hπx, hπy, hφx, hφy, hπhat1_x, hπhat1_y⟩
    rw [reducedSpaceTimeMatrix_mulVec] at hred
    have hredx : velocityMassMatrix ξ η τ ρ₀ *ᵥ (spaceTimeEt N Nt *ᵥ φx) +
        reducedPKMatrix ξ η τ Pw *ᵥ (spaceTimeEt N Nt *ᵥ φy) =
        reducedRHSX ξ η τ Pw φ0_y πhat0_x := by
      ext x; simpa using congrFun hred (Sum.inl x)
    have hredy : -reducedPKMatrix ξ η τ Pw *ᵥ (spaceTimeEt N Nt *ᵥ φx) +
        velocityMassMatrix ξ η τ ρ₀ *ᵥ (spaceTimeEt N Nt *ᵥ φy) =
        reducedRHSY ξ η τ Pw φ0_x πhat0_y := by
      ext x; simpa using congrFun hred (Sum.inr x)
    have hπx_back : πx = (fun idx : TauEdgeIdx N Nt ↦
        πhat0_x (idx.1, idx.2.1) +
        backwardTimeAntideriv (discretePKMatrix ξ η τ Pw *ᵥ φy) idx) := by
      rw [hπx, eq_sub_of_add_eq hredx, reducedPKMatrix_mulVec,
        discretePKMatrix_mulVec_split _ _ _ _ φy φ0_y hφy, backwardTimeAntideriv_add]
      ext ⟨i, j, m⟩; simp [reducedRHSX_apply]; ring
    have hπy_back : πy = (fun idx : TauEdgeIdx N Nt ↦
        πhat0_y (idx.1, idx.2.1) +
        backwardTimeAntideriv (-(discretePKMatrix ξ η τ Pw *ᵥ φx)) idx) := by
      rw [hπy, eq_sub_of_add_eq' hredy, Matrix.neg_mulVec, sub_neg_eq_add,
        reducedPKMatrix_mulVec, backwardTimeAntideriv_neg,
        discretePKMatrix_mulVec_split _ _ _ _ φx φ0_x hφx, backwardTimeAntideriv_add]
      ext ⟨i, j, m⟩; simp [reducedRHSY_apply]; ring
    have hmomx := (momentum_eq_iff_backward_and_final πx (discretePKMatrix ξ η τ Pw *ᵥ φy)
      πhat0_x πhat1_x).mpr ⟨hπx_back, hπhat1_x⟩
    have hmomy' := (momentum_eq_iff_backward_and_final πy (-(discretePKMatrix ξ η τ Pw *ᵥ φx))
      πhat0_y πhat1_y).mpr ⟨hπy_back, by ext ⟨i, j⟩; simp [hπhat1_y, sub_eq_add_neg]⟩
    exact ⟨hπx, hπy, hmomx, by simpa [sub_eq_add_neg] using hmomy', hφx, hφy⟩

/-! ## 3. Global Unique Solvability for Fixed Nonzero Gauge Pressure -/

private lemma reducedSpaceTimeMatrix_isUnit_of_coercive {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ}
    (hρ : 0 < ρ₀) (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) (Pw : ℝ → ℝ → ℝ → ℝ)
    (hcoerc : ∀ Vx Vy : TauEdgeIdx N Nt → ℝ, (Vx ≠ 0 ∨ Vy ≠ 0) →
      0 < Vx ⬝ᵥ (velocityMassMatrix ξ η τ ρ₀ *ᵥ Vx) +
        Vy ⬝ᵥ (velocityMassMatrix ξ η τ ρ₀ *ᵥ Vy) +
        2 * (Vx ⬝ᵥ (reducedPKMatrix ξ η τ Pw *ᵥ Vy))) :
    IsUnit (reducedSpaceTimeMatrix ξ η τ ρ₀ Pw) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have hzero : reducedSpaceTimeMatrix ξ η τ ρ₀ Pw *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  let x : TauEdgeIdx N Nt → ℝ := fun a ↦ (u - v) (Sum.inl a)
  let y : TauEdgeIdx N Nt → ℝ := fun a ↦ (u - v) (Sum.inr a)
  have huv_eq : u - v = Sum.elim x y := by ext s; rcases s with a | a <;> rfl
  rw [huv_eq, reducedSpaceTimeMatrix_mulVec] at hzero
  let M := velocityMassMatrix ξ η τ ρ₀
  let K := reducedPKMatrix ξ η τ Pw
  have hx : M *ᵥ x + K *ᵥ y = 0 := by ext a; simpa [M, K] using congrFun hzero (Sum.inl a)
  have hy : M *ᵥ y - K *ᵥ x = 0 := by
    ext a
    have ha := congrFun hzero (Sum.inr a)
    simp only [Sum.elim_inr, Pi.zero_apply, Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply] at ha
    rw [Pi.sub_apply]
    change (M *ᵥ y) a - (K *ᵥ x) a = 0
    linarith
  have hM_det : IsUnit M.det :=
    M.isUnit_iff_isUnit_det.mp (isUnit_velocityMassMatrix hρ hξ hη hτ)
  have hcancel : ∀ w : TauEdgeIdx N Nt → ℝ, M⁻¹ *ᵥ (M *ᵥ w) = w := fun w ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM_det, Matrix.one_mulVec]
  have hbound : ∀ w : TauEdgeIdx N Nt → ℝ, w ≠ 0 →
      (K *ᵥ w) ⬝ᵥ (M⁻¹ *ᵥ (K *ᵥ w)) < w ⬝ᵥ (M *ᵥ w) := by
    intro w hw
    let z : TauEdgeIdx N Nt → ℝ := -(M⁻¹ *ᵥ (K *ᵥ w))
    have hpos := hcoerc z w (Or.inr hw)
    have hMz : M *ᵥ z = -(K *ᵥ w) := by
      dsimp only [z]
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM_det,
        Matrix.one_mulVec]
    have hzMz : z ⬝ᵥ (M *ᵥ z) = (K *ᵥ w) ⬝ᵥ (M⁻¹ *ᵥ (K *ᵥ w)) := by
      rw [hMz]; dsimp only [z]; rw [neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_comm]
    have hzKw : z ⬝ᵥ (K *ᵥ w) = -((K *ᵥ w) ⬝ᵥ (M⁻¹ *ᵥ (K *ᵥ w))) := by
      dsimp only [z]; rw [neg_dotProduct, dotProduct_comm]
    change 0 < z ⬝ᵥ (M *ᵥ z) + w ⬝ᵥ (M *ᵥ w) + 2 * (z ⬝ᵥ (K *ᵥ w)) at hpos
    rw [hzMz, hzKw] at hpos; linarith
  have hxy0 : x = 0 ∧ y = 0 := by
    by_cases hx0 : x = 0
    · refine ⟨hx0, ?_⟩
      rw [hx0, Matrix.mulVec_zero, sub_zero] at hy
      rw [← hcancel y, hy, Matrix.mulVec_zero]
    · by_cases hy0 : y = 0
      · refine ⟨?_, hy0⟩
        rw [hy0, Matrix.mulVec_zero, add_zero] at hx
        rw [← hcancel x, hx, Matrix.mulVec_zero]
      · exfalso
        have hKy : K *ᵥ y = -(M *ᵥ x) := eq_neg_of_add_eq_zero_right hx
        have hKx : K *ᵥ x = M *ᵥ y := (sub_eq_zero.mp hy).symm
        have h1 : (K *ᵥ y) ⬝ᵥ (M⁻¹ *ᵥ (K *ᵥ y)) = x ⬝ᵥ (M *ᵥ x) := by
          rw [hKy, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, hcancel,
            dotProduct_comm]
        have h2 : (K *ᵥ x) ⬝ᵥ (M⁻¹ *ᵥ (K *ᵥ x)) = y ⬝ᵥ (M *ᵥ y) := by
          rw [hKx, hcancel, dotProduct_comm]
        have hlt1 := hbound y hy0; have hlt2 := hbound x hx0
        rw [h1] at hlt1; rw [h2] at hlt2; linarith
  exact sub_eq_zero.mp (by rw [huv_eq, hxy0.1, hxy0.2]; ext s; rcases s with a | a <;> simp)

/-- Global unique solvability of `IsDiscreteSpaceTimeSolution` for fixed gauge pressure `Pw`
whenever the reduced `2 × 2` block operator is coercive on `(TauEdgeIdx N Nt → ℝ) ×
(TauEdgeIdx N Nt → ℝ)`. -/
theorem existsUnique_isDiscreteSpaceTimeSolution_of_coercive {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ}
    (hρ : 0 < ρ₀) (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) (Pw : ℝ → ℝ → ℝ → ℝ)
    (hcoerc : ∀ Vx Vy : TauEdgeIdx N Nt → ℝ, (Vx ≠ 0 ∨ Vy ≠ 0) →
      0 < Vx ⬝ᵥ (velocityMassMatrix ξ η τ ρ₀ *ᵥ Vx) +
        Vy ⬝ᵥ (velocityMassMatrix ξ η τ ρ₀ *ᵥ Vy) +
        2 * (Vx ⬝ᵥ (reducedPKMatrix ξ η τ Pw *ᵥ Vy)))
    (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ) :
    ∃! sol : (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ) ×
        (PrimalNodeIdx N Nt → ℝ) × (PrimalNodeIdx N Nt → ℝ) ×
        (SpatialNodeIdx N → ℝ) × (SpatialNodeIdx N → ℝ),
      IsDiscreteSpaceTimeSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
        sol.1 sol.2.1 sol.2.2.1 sol.2.2.2.1 sol.2.2.2.2.1 sol.2.2.2.2.2 := by
  let A := reducedSpaceTimeMatrix ξ η τ ρ₀ Pw
  have hA_det : IsUnit A.det :=
    A.isUnit_iff_isUnit_det.mp
      (reducedSpaceTimeMatrix_isUnit_of_coercive hρ hξ hη hτ Pw hcoerc)
  let rhs : TauEdgeIdx N Nt ⊕ TauEdgeIdx N Nt → ℝ :=
    Sum.elim (reducedRHSX ξ η τ Pw φ0_y πhat0_x) (reducedRHSY ξ η τ Pw φ0_x πhat0_y)
  let V_sol := A⁻¹ *ᵥ rhs
  let Vx₀ : TauEdgeIdx N Nt → ℝ := fun a ↦ V_sol (Sum.inl a)
  let Vy₀ : TauEdgeIdx N Nt → ℝ := fun a ↦ V_sol (Sum.inr a)
  have hV_elim : Sum.elim Vx₀ Vy₀ = V_sol := by ext s; rcases s with a | a <;> rfl
  have hA_sol : A *ᵥ Sum.elim Vx₀ Vy₀ = rhs := by
    rw [hV_elim, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_det, Matrix.one_mulVec]
  let φx₀ : PrimalNodeIdx N Nt → ℝ := constTimeTrace φ0_x + forwardTimeAntideriv Vx₀
  let φy₀ : PrimalNodeIdx N Nt → ℝ := constTimeTrace φ0_y + forwardTimeAntideriv Vy₀
  let πx₀ : TauEdgeIdx N Nt → ℝ := velocityMassMatrix ξ η τ ρ₀ *ᵥ Vx₀
  let πy₀ : TauEdgeIdx N Nt → ℝ := velocityMassMatrix ξ η τ ρ₀ *ᵥ Vy₀
  let πhat1_x₀ : SpatialNodeIdx N → ℝ := fun idx ↦
    πhat0_x idx + ∑ k : Fin (Nt + 1), (discretePKMatrix ξ η τ Pw *ᵥ φy₀) (idx.1, idx.2, k)
  let πhat1_y₀ : SpatialNodeIdx N → ℝ := fun idx ↦
    πhat0_y idx - ∑ k : Fin (Nt + 1), (discretePKMatrix ξ η τ Pw *ᵥ φx₀) (idx.1, idx.2, k)
  have hVx_eq : spaceTimeEt N Nt *ᵥ φx₀ = Vx₀ := by
    simp [φx₀, Matrix.mulVec_add]
  have hVy_eq : spaceTimeEt N Nt *ᵥ φy₀ = Vy₀ := by
    simp [φy₀, Matrix.mulVec_add]
  refine ⟨(πx₀, πy₀, φx₀, φy₀, πhat1_x₀, πhat1_y₀), ?_, ?_⟩
  · dsimp only
    rw [reducedSpaceTime_iff_isDiscreteSpaceTimeSolution hρ hξ hη hτ Pw
      φ0_x φ0_y πhat0_x πhat0_y πx₀ πy₀ φx₀ φy₀ πhat1_x₀ πhat1_y₀]
    dsimp only; rw [hVx_eq, hVy_eq]; exact ⟨hA_sol, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨πx, πy, φx, φy, πhat1_x, πhat1_y⟩ hsol
    dsimp only at hsol
    rw [reducedSpaceTime_iff_isDiscreteSpaceTimeSolution hρ hξ hη hτ Pw
      φ0_x φ0_y πhat0_x πhat0_y πx πy φx φy πhat1_x πhat1_y] at hsol
    dsimp only at hsol
    rcases hsol with ⟨hred, hπx, hπy, hφx, hφy, hπhat1_x, hπhat1_y⟩
    have hV_eq : Sum.elim (spaceTimeEt N Nt *ᵥ φx) (spaceTimeEt N Nt *ᵥ φy) =
        Sum.elim Vx₀ Vy₀ := by
      calc Sum.elim (spaceTimeEt N Nt *ᵥ φx) (spaceTimeEt N Nt *ᵥ φy)
          = (A⁻¹ * A) *ᵥ Sum.elim (spaceTimeEt N Nt *ᵥ φx) (spaceTimeEt N Nt *ᵥ φy) := by
            rw [Matrix.nonsing_inv_mul _ hA_det, Matrix.one_mulVec]
        _ = A⁻¹ *ᵥ rhs := by rw [← Matrix.mulVec_mulVec, hred]
        _ = Sum.elim Vx₀ Vy₀ := hV_elim.symm
    have hVx : spaceTimeEt N Nt *ᵥ φx = Vx₀ := by ext a; simpa using congrFun hV_eq (Sum.inl a)
    have hVy : spaceTimeEt N Nt *ᵥ φy = Vy₀ := by ext a; simpa using congrFun hV_eq (Sum.inr a)
    have hφx' : φx = φx₀ := by rw [hφx, hVx]
    have hφy' : φy = φy₀ := by rw [hφy, hVy]
    have hπx' : πx = πx₀ := by rw [hπx, hVx]
    have hπy' : πy = πy₀ := by rw [hπy, hVy]
    have hπhat1_x' : πhat1_x = πhat1_x₀ := by rw [hπhat1_x, hφy']
    have hπhat1_y' : πhat1_y = πhat1_y₀ := by rw [hπhat1_y, hφx']
    subst hφx' hφy' hπx' hπy' hπhat1_x' hπhat1_y'; rfl

private lemma abs_intervalIntegral_neg_one_one_le {g : ℝ → ℝ} {C : ℝ}
    (hg : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |g t| ≤ C) :
    |∫ t in (-1 : ℝ)..1, g t| ≤ 2 * C := by
  have hsub : Set.uIoc (-1 : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact Set.Ioc_subset_Icc_self
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
    (C := C) (f := g) fun t ht ↦ by simpa only [Real.norm_eq_abs] using hg t (hsub ht)
  rw [Real.norm_eq_abs] at h; norm_num at h; linarith

private lemma abs_spaceTimeRefIntegral_le {f : ℝ → ℝ → ℝ → ℝ} {M : ℝ}
    (hf : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |f x y t| ≤ M) :
    |spaceTimeRefIntegral f| ≤ 8 * M := by
  rw [spaceTimeRefIntegral_apply]
  have h1 := abs_intervalIntegral_neg_one_one_le fun x hx ↦
    abs_intervalIntegral_neg_one_one_le fun y hy ↦
      abs_intervalIntegral_neg_one_one_le (hf x hx y hy)
  linarith

private lemma poly_eval_continuous (q : ℝ[X]) : Continuous fun x : ℝ ↦ q.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (q.hasDerivAt x).continuousAt

private lemma continuous_basis3 (p q r : ℝ[X]) :
    Continuous fun x : ℝ × ℝ × ℝ ↦ p.eval x.1 * q.eval x.2.1 * r.eval x.2.2 :=
  (((poly_eval_continuous p).comp continuous_fst).mul
    ((poly_eval_continuous q).comp (continuous_fst.comp continuous_snd))).mul
    ((poly_eval_continuous r).comp (continuous_snd.comp continuous_snd))

private lemma abs_transpose_mul_mul_le {α β γ : Type*} [Fintype β] [Fintype γ]
    (A : Matrix β α ℝ) (P : Matrix β γ ℝ) (B : Matrix γ α ℝ)
    (CA CP CB : ℝ) (hCA : ∀ u, ∑ e, |A e u| ≤ CA)
    (hCP : ∀ e₁ e₂, |P e₁ e₂| ≤ CP) (hCB : ∀ v, ∑ e, |B e v| ≤ CB)
    (hCP0 : 0 ≤ CP) (hCB0 : 0 ≤ CB) (u v : α) :
    |((Aᵀ * P * B) u v)| ≤ CA * CB * CP := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ e₁, |(Aᵀ u e₁) * (P * B) e₁ v|
      = ∑ e₁, |A e₁ u| * |(P * B) e₁ v| := by simp_rw [abs_mul, Matrix.transpose_apply]
    _ ≤ ∑ e₁, |A e₁ u| * (CB * CP) := by
        refine Finset.sum_le_sum fun e₁ _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [Matrix.mul_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ e₂, |P e₁ e₂ * B e₂ v|
            = ∑ e₂, |P e₁ e₂| * |B e₂ v| := by simp_rw [abs_mul]
          _ ≤ ∑ e₂, CP * |B e₂ v| :=
              Finset.sum_le_sum fun e₂ _ ↦ mul_le_mul_of_nonneg_right (hCP e₁ e₂) (abs_nonneg _)
          _ = CP * ∑ e₂, |B e₂ v| := (Finset.mul_sum _ _ _).symm
          _ ≤ CP * CB := mul_le_mul_of_nonneg_left (hCB v) hCP0
          _ = CB * CP := mul_comm _ _
    _ = (CB * CP) * ∑ e₁, |A e₁ u| := by
        simp_rw [mul_comm |A _ u|]; exact (Finset.mul_sum _ _ _).symm
    _ ≤ (CB * CP) * CA := mul_le_mul_of_nonneg_left (hCA u) (mul_nonneg hCB0 hCP0)
    _ = CA * CB * CP := by ring

/-- Uniform entrywise bound on `discretePKMatrix` linear in the sup-norm of `Pw` on `[-1, 1]^3`. -/
theorem exists_discretePKMatrix_entry_bound {N Nt : ℕ}
    (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ) :
    ∃ C_pk ≥ (0 : ℝ), ∀ (Pw : ℝ → ℝ → ℝ → ℝ) (δ : ℝ),
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        |Pw x y t| ≤ δ) →
      ∀ u v : PrimalNodeIdx N Nt, |discretePKMatrix ξ η τ Pw u v| ≤ C_pk * δ := by
  let cube : Set (ℝ × ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)
  have hcube_comp : IsCompact cube := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hbasis_bound : ∀ (a : XiEdgeIdx N Nt) (b : EtaEdgeIdx N Nt), ∃ B ≥ (0 : ℝ),
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        |psi1XiBasis ξ η τ a x y t * psi1EtaBasis ξ η τ b x y t| ≤ B := fun a b ↦ by
    have hcont : Continuous fun p : ℝ × ℝ × ℝ ↦
        psi1XiBasis ξ η τ a p.1 p.2.1 p.2.2 * psi1EtaBasis ξ η τ b p.1 p.2.1 p.2.2 := by
      simp only [psi1XiBasis_apply, psi1EtaBasis_apply]
      exact (continuous_basis3 _ _ _).mul (continuous_basis3 _ _ _)
    obtain ⟨B, hB⟩ := hcube_comp.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun x hx y hy t ht ↦ ?_⟩
    have hb := hB (x, y, t) ⟨hx, hy, ht⟩
    rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left _ _)
  choose B_mat hB_nonneg hB_bound using hbasis_bound
  let B_max : ℝ := ∑ a : XiEdgeIdx N Nt, ∑ b : EtaEdgeIdx N Nt, B_mat a b
  have hB_max_nonneg : 0 ≤ B_max :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hB_nonneg a b
  have hP_bound : ∀ (Pw : ℝ → ℝ → ℝ → ℝ) (δ : ℝ),
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        |Pw x y t| ≤ δ) →
      ∀ (a : XiEdgeIdx N Nt) (b : EtaEdgeIdx N Nt),
        |pressureEdgeMatrix ξ η τ Pw a b| ≤ (8 * B_max) * δ := fun Pw δ hPw a b ↦ by
    have hδ : 0 ≤ δ := (abs_nonneg (Pw 0 0 0)).trans
      (hPw 0 ⟨by norm_num, by norm_num⟩ 0 ⟨by norm_num, by norm_num⟩ 0 ⟨by norm_num, by norm_num⟩)
    rw [pressureEdgeMatrix_apply]
    have hpt : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        |Pw x y t * psi1XiBasis ξ η τ a x y t * psi1EtaBasis ξ η τ b x y t| ≤
          B_max * δ := fun x hx y hy t ht ↦ by
      rw [mul_assoc, abs_mul]
      have h2 : |psi1XiBasis ξ η τ a x y t * psi1EtaBasis ξ η τ b x y t| ≤ B_max :=
        (hB_bound a b x hx y hy t ht).trans <|
          (Finset.single_le_sum (fun b' _ ↦ hB_nonneg a b') (Finset.mem_univ b)).trans
            (Finset.single_le_sum
              (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ hB_nonneg a' b') (Finset.mem_univ a))
      rw [mul_comm B_max δ]; exact mul_le_mul (hPw x hx y hy t ht) h2 (abs_nonneg _) hδ
    exact (abs_spaceTimeRefIntegral_le hpt).trans_eq (by ring)
  let C_ex : ℝ := ∑ u : PrimalNodeIdx N Nt, ∑ e : XiEdgeIdx N Nt, |spaceTimeEx N Nt e u|
  let C_ey : ℝ := ∑ v : PrimalNodeIdx N Nt, ∑ e : EtaEdgeIdx N Nt, |spaceTimeEy N Nt e v|
  have hC_ex : 0 ≤ C_ex := Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun e _ ↦ abs_nonneg _
  have hC_ey : 0 ≤ C_ey := Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦ abs_nonneg _
  refine ⟨2 * C_ex * C_ey * (8 * B_max), by positivity, fun Pw δ hPw u v ↦ ?_⟩
  have hδ : 0 ≤ δ := (abs_nonneg (Pw 0 0 0)).trans
    (hPw 0 ⟨by norm_num, by norm_num⟩ 0 ⟨by norm_num, by norm_num⟩ 0 ⟨by norm_num, by norm_num⟩)
  have hCA : ∀ u', ∑ e : XiEdgeIdx N Nt, |spaceTimeEx N Nt e u'| ≤ C_ex := fun u' ↦
    Finset.single_le_sum (f := fun u'' ↦ ∑ e, |spaceTimeEx N Nt e u''|)
      (fun u'' _ ↦ Finset.sum_nonneg fun e _ ↦ abs_nonneg _) (Finset.mem_univ u')
  have hCB : ∀ v', ∑ e : EtaEdgeIdx N Nt, |spaceTimeEy N Nt e v'| ≤ C_ey := fun v' ↦
    Finset.single_le_sum (f := fun v'' ↦ ∑ e, |spaceTimeEy N Nt e v''|)
      (fun v'' _ ↦ Finset.sum_nonneg fun e _ ↦ abs_nonneg _) (Finset.mem_univ v')
  have ht1 := abs_transpose_mul_mul_le (spaceTimeEx N Nt) (pressureEdgeMatrix ξ η τ Pw)
    (spaceTimeEy N Nt) C_ex ((8 * B_max) * δ) C_ey hCA (hP_bound Pw δ hPw) hCB
    (by positivity) hC_ey u v
  have ht2 := abs_transpose_mul_mul_le (spaceTimeEy N Nt) (pressureEdgeMatrix ξ η τ Pw)ᵀ
    (spaceTimeEx N Nt) C_ey ((8 * B_max) * δ) C_ex hCB
    (fun e₁ e₂ ↦ by rw [Matrix.transpose_apply]; exact hP_bound Pw δ hPw e₂ e₁) hCA
    (by positivity) hC_ex u v
  rw [discretePKMatrix_apply]
  exact (abs_sub _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))

/-- Uniform entrywise bound on `reducedPKMatrix` linear in the sup-norm of `Pw` on `[-1, 1]^3`. -/
theorem exists_reducedPKMatrix_entry_bound {N Nt : ℕ}
    (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ) :
    ∃ C_entry ≥ (0 : ℝ), ∀ (Pw : ℝ → ℝ → ℝ → ℝ) (δ : ℝ),
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        |Pw x y t| ≤ δ) →
      ∀ a b : TauEdgeIdx N Nt, |reducedPKMatrix ξ η τ Pw a b| ≤ C_entry * δ := by
  obtain ⟨C_pk, hC_pk, hD_bound⟩ := exists_discretePKMatrix_entry_bound ξ η τ
  refine ⟨((Nt + 1 : ℕ) : ℝ) * ((Nt + 1 : ℕ) : ℝ) * C_pk, by positivity, fun Pw δ hPw a b ↦ ?_⟩
  have hδ : 0 ≤ δ := (abs_nonneg (Pw 0 0 0)).trans
    (hPw 0 ⟨by norm_num, by norm_num⟩ 0 ⟨by norm_num, by norm_num⟩ 0 ⟨by norm_num, by norm_num⟩)
  rw [reducedPKMatrix_apply, abs_neg]
  calc |∑ k : Fin (Nt + 1), ∑ k' : Fin (Nt + 1),
        if k.val ≤ a.2.2.val ∧ b.2.2.val < k'.val then
          discretePKMatrix ξ η τ Pw (a.1, a.2.1, k) (b.1, b.2.1, k') else 0|
      ≤ ∑ k : Fin (Nt + 1), ∑ k' : Fin (Nt + 1),
        |if k.val ≤ a.2.2.val ∧ b.2.2.val < k'.val then
          discretePKMatrix ξ η τ Pw (a.1, a.2.1, k) (b.1, b.2.1, k') else 0| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _k : Fin (Nt + 1), ∑ _k' : Fin (Nt + 1), C_pk * δ :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun k' _ ↦ by
          split_ifs; exacts [hD_bound Pw δ hPw _ _, by rw [abs_zero]; exact mul_nonneg hC_pk hδ]
    _ = (((Nt + 1 : ℕ) : ℝ) * ((Nt + 1 : ℕ) : ℝ) * C_pk) * δ := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

private lemma exists_velocityMassMatrix_coerc_const {N Nt : ℕ} (hNt : 1 ≤ Nt)
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ}
    (hρ : 0 < ρ₀) (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) :
    ∃ c₀ > (0 : ℝ), ∀ V : TauEdgeIdx N Nt → ℝ,
      c₀ * ‖V‖ ^ 2 ≤ V ⬝ᵥ (velocityMassMatrix ξ η τ ρ₀ *ᵥ V) := by
  let S : Set (TauEdgeIdx N Nt → ℝ) := Metric.sphere 0 1
  let V₀ : TauEdgeIdx N Nt → ℝ := fun _ ↦ 1
  have hV₀_norm : ‖V₀‖ = 1 := le_antisymm
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num [V₀])
    (by simpa [V₀] using norm_le_pi_norm V₀ (0, 0, ⟨0, hNt⟩))
  let qf : (TauEdgeIdx N Nt → ℝ) → ℝ := fun V ↦ V ⬝ᵥ (velocityMassMatrix ξ η τ ρ₀ *ᵥ V)
  have hqf_cont : Continuous qf := by
    have hrew : qf = fun V ↦ ∑ a : TauEdgeIdx N Nt,
        V a * ∑ b : TauEdgeIdx N Nt, velocityMassMatrix ξ η τ ρ₀ a b * V b := by
      ext V; simp [qf, dotProduct, Matrix.mulVec]
    rw [hrew]
    exact continuous_finsetSum Finset.univ fun a _ ↦ (continuous_apply a).mul
      (continuous_finsetSum Finset.univ fun b _ ↦ continuous_const.mul (continuous_apply b))
  obtain ⟨V_min, hV_min_mem, hV_min_le⟩ :=
    (isCompact_sphere (0 : TauEdgeIdx N Nt → ℝ) 1).exists_isMinOn
      ⟨V₀, mem_sphere_zero_iff_norm.mpr hV₀_norm⟩ hqf_cont.continuousOn
  have hV_min_ne : V_min ≠ 0 := fun h0 ↦ by
    have h := mem_sphere_zero_iff_norm.mp hV_min_mem; rw [h0, norm_zero] at h; norm_num at h
  have hc₀_pos : 0 < qf V_min :=
    (posDef_velocityMassMatrix hρ hξ hη hτ).dotProduct_mulVec_pos hV_min_ne
  refine ⟨qf V_min, hc₀_pos, fun V ↦ ?_⟩
  by_cases hV : V = 0
  · subst hV; simp [qf]
  · have hnorm_pos : 0 < ‖V‖ := norm_pos_iff.mpr hV
    let U : TauEdgeIdx N Nt → ℝ := ‖V‖⁻¹ • V
    have hU_mem : U ∈ S := mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm_pos.ne'])
    have hmin : qf V_min ≤ (‖V‖ ^ 2)⁻¹ * qf V := by
      have h1 := hV_min_le hU_mem
      have h2 : qf U = (‖V‖ ^ 2)⁻¹ * qf V := by
        dsimp only [qf, U]
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
      rwa [← h2]
    have hsq_pos : 0 < ‖V‖ ^ 2 := sq_pos_of_pos hnorm_pos
    calc qf V_min * ‖V‖ ^ 2 ≤ ((‖V‖ ^ 2)⁻¹ * qf V) * ‖V‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hmin hsq_pos.le
      _ = qf V := by rw [mul_comm _ (qf V), mul_assoc, inv_mul_cancel₀ hsq_pos.ne', mul_one]

/-- Global unique solvability of `IsDiscreteSpaceTimeSolution` for any `1 ≤ Nt`, `0 < ρ₀`,
injective `ξ, η, τ`, and any continuous gauge pressure `Pw` sufficiently small on `[-1, 1]^3`
(including nonzero constant and spatially/temporally varying pressures). -/
theorem existsUnique_isDiscreteSpaceTimeSolution_small_pressure {N Nt : ℕ} (hNt : 1 ≤ Nt)
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ}
    (hρ : 0 < ρ₀) (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) :
    ∃ δ > (0 : ℝ), ∀ (Pw : ℝ → ℝ → ℝ → ℝ),
      Continuous (fun p : ℝ × ℝ × ℝ ↦ Pw p.1 p.2.1 p.2.2) →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        |Pw x y t| ≤ δ) →
      ∀ (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ),
      ∃! sol : (TauEdgeIdx N Nt → ℝ) × (TauEdgeIdx N Nt → ℝ) ×
          (PrimalNodeIdx N Nt → ℝ) × (PrimalNodeIdx N Nt → ℝ) ×
          (SpatialNodeIdx N → ℝ) × (SpatialNodeIdx N → ℝ),
        IsDiscreteSpaceTimeSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
          sol.1 sol.2.1 sol.2.2.1 sol.2.2.2.1 sol.2.2.2.2.1 sol.2.2.2.2.2 := by
  obtain ⟨c₀, hc₀_pos, hc₀_bound⟩ := exists_velocityMassMatrix_coerc_const hNt hρ hξ hη hτ
  obtain ⟨C_entry, hC_nonneg, hC_bound⟩ := exists_reducedPKMatrix_entry_bound ξ η τ
  let K_tot : ℝ :=
    (Fintype.card (TauEdgeIdx N Nt) : ℝ) * (Fintype.card (TauEdgeIdx N Nt) : ℝ) * C_entry
  have hK_nonneg : 0 ≤ K_tot := by positivity
  let δ : ℝ := c₀ / (2 * (K_tot + 1))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun Pw _hPw_cont hPw_bound φ0_x φ0_y πhat0_x πhat0_y ↦ ?_⟩
  refine existsUnique_isDiscreteSpaceTimeSolution_of_coercive hρ hξ hη hτ Pw ?_
    φ0_x φ0_y πhat0_x πhat0_y
  intro Vx Vy hne
  have hKδ : K_tot * δ ≤ c₀ / 2 := by
    dsimp only [δ]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hc₀_pos, hK_nonneg]
  have hcross : |2 * (Vx ⬝ᵥ (reducedPKMatrix ξ η τ Pw *ᵥ Vy))| ≤
      (K_tot * δ) * (‖Vx‖ ^ 2 + ‖Vy‖ ^ 2) := by
    simp_rw [dotProduct, Matrix.mulVec, dotProduct]
    have hsum : (2 * ∑ a : TauEdgeIdx N Nt, Vx a *
        ∑ b : TauEdgeIdx N Nt, reducedPKMatrix ξ η τ Pw a b * Vy b) =
        ∑ a : TauEdgeIdx N Nt, ∑ b : TauEdgeIdx N Nt,
          reducedPKMatrix ξ η τ Pw a b * (2 * Vx a * Vy b) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hsum]
    calc |∑ a : TauEdgeIdx N Nt, ∑ b : TauEdgeIdx N Nt,
          reducedPKMatrix ξ η τ Pw a b * (2 * Vx a * Vy b)|
        ≤ ∑ a : TauEdgeIdx N Nt, ∑ b : TauEdgeIdx N Nt,
          |reducedPKMatrix ξ η τ Pw a b * (2 * Vx a * Vy b)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _a : TauEdgeIdx N Nt, ∑ _b : TauEdgeIdx N Nt,
          (C_entry * δ) * (‖Vx‖ ^ 2 + ‖Vy‖ ^ 2) := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
          rw [abs_mul]
          have ha := abs_le.mp (by simpa [Real.norm_eq_abs] using norm_le_pi_norm Vx a)
          have hb := abs_le.mp (by simpa [Real.norm_eq_abs] using norm_le_pi_norm Vy b)
          have h2 : |2 * Vx a * Vy b| ≤ ‖Vx‖ ^ 2 + ‖Vy‖ ^ 2 := by
            rw [abs_le]
            constructor <;> nlinarith [sq_nonneg (Vx a - Vy b), sq_nonneg (Vx a + Vy b),
              sq_nonneg (‖Vx‖ - |Vx a|), sq_nonneg (‖Vy‖ - |Vy b|)]
          exact mul_le_mul (hC_bound Pw δ hPw_bound a b) h2 (abs_nonneg _)
            (mul_nonneg hC_nonneg hδ_pos.le)
      _ = (K_tot * δ) * (‖Vx‖ ^ 2 + ‖Vy‖ ^ 2) := by
          simp [K_tot, Finset.sum_const, Finset.card_univ]; ring
  have hnorm_pos : 0 < ‖Vx‖ ^ 2 + ‖Vy‖ ^ 2 := by
    rcases hne with hx | hy
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hx)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hy))
  have hx_coerc := hc₀_bound Vx; have hy_coerc := hc₀_bound Vy
  have hneg_cross : -((K_tot * δ) * (‖Vx‖ ^ 2 + ‖Vy‖ ^ 2)) ≤
      2 * (Vx ⬝ᵥ (reducedPKMatrix ξ η τ Pw *ᵥ Vy)) := (abs_le.mp hcross).1
  have hhalf : (c₀ / 2) * (‖Vx‖ ^ 2 + ‖Vy‖ ^ 2) ≤
      (c₀ - K_tot * δ) * (‖Vx‖ ^ 2 + ‖Vy‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hnorm_pos.le
  have hpos_half : 0 < (c₀ / 2) * (‖Vx‖ ^ 2 + ‖Vy‖ ^ 2) :=
    mul_pos (half_pos hc₀_pos) hnorm_pos
  linarith

/-- Global unique solvability of `IsDiscreteSpaceTimeSolution` at spatial polynomial degree
`N = 0` for arbitrary (possibly discontinuous or large) gauge pressure `Pw : ℝ → ℝ → ℝ → ℝ`. -/
theorem existsUnique_isDiscreteSpaceTimeSolution_spatialOrder_zero {Nt : ℕ}
    {ξ η : Fin 1 → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ}
    (hρ : 0 < ρ₀) (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) (Pw : ℝ → ℝ → ℝ → ℝ)
    (φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx 0 → ℝ) :
    ∃! sol : (TauEdgeIdx 0 Nt → ℝ) × (TauEdgeIdx 0 Nt → ℝ) ×
        (PrimalNodeIdx 0 Nt → ℝ) × (PrimalNodeIdx 0 Nt → ℝ) ×
        (SpatialNodeIdx 0 → ℝ) × (SpatialNodeIdx 0 → ℝ),
      IsDiscreteSpaceTimeSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
        sol.1 sol.2.1 sol.2.2.1 sol.2.2.2.1 sol.2.2.2.2.1 sol.2.2.2.2.2 := by
  have hpk0 : discretePKMatrix ξ η τ Pw = 0 := by
    rw [discretePKMatrix_def]
    have hEx : spaceTimeEx 0 Nt = 0 := by ext ⟨i, _⟩; exact Fin.elim0 i
    have hEy : spaceTimeEy 0 Nt = 0 := by ext ⟨_, j, _⟩; exact Fin.elim0 j
    simp [hEx, hEy]
  have hrpk0 : reducedPKMatrix ξ η τ Pw = 0 := by
    ext a b; rw [reducedPKMatrix_apply, hpk0]; simp
  refine existsUnique_isDiscreteSpaceTimeSolution_of_coercive hρ hξ hη hτ Pw ?_
    φ0_x φ0_y πhat0_x πhat0_y
  intro Vx Vy hne
  rw [hrpk0, Matrix.zero_mulVec, dotProduct_zero, mul_zero, add_zero]
  have hpd := posDef_velocityMassMatrix hρ hξ hη hτ
  rcases hne with hx | hy
  · exact add_pos_of_pos_of_nonneg (hpd.dotProduct_mulVec_pos hx)
      (hpd.posSemidef.dotProduct_mulVec_nonneg Vy)
  · exact add_pos_of_nonneg_of_pos (hpd.posSemidef.dotProduct_mulVec_nonneg Vx)
      (hpd.dotProduct_mulVec_pos hy)

end

end Papers.arxiv_2512_08841
