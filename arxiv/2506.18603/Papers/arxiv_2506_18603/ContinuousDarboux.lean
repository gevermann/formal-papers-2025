module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Smirnov, "Darboux formulae for
   linear hyperbolic equations in discrete case", arXiv:2506.18603 (v1),
   https://arxiv.org/abs/2506.18603. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18603.ContinuousCascade
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import TauCeti.Analysis.ODE.DysonSeries

import all Papers.arxiv_2506_18603.Continuous
import all Papers.arxiv_2506_18603.ContinuousCascade

/-!
# Continuous Darboux Expansion and Determinant Theorems (Theorems 2 & 3)

This module formalizes Section 3 (`\label{uuu}` and `\label{aaa,arb}`, lines 199–250) of Sergey V.
Smirnov, *"Darboux formulae for linear hyperbolic equations in discrete case"*
(`arXiv:2506.18603v1`), building on `ContinuousCascade` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_18603.theorem2_forward`, `Papers.arxiv_2506_18603.theorem2_converse`,
  `Papers.arxiv_2506_18603.theorem2_converse_exact`: continuous Darboux derivative expansion
  characterization (Theorem 2, forward and both general and minimal-order converses).
* `Papers.arxiv_2506_18603.wronskianMatrix`, `Papers.arxiv_2506_18603.darbouxTerminalOp`,
  `Papers.arxiv_2506_18603.theorem3_forward`, `Papers.arxiv_2506_18603.theorem3_converse`:
  continuous Darboux Wronskian determinant theorem (Theorem 3, forward and converse).

## Source correspondence

* Section 3, Theorem 2 (`\label{uuu}`, lines 203–214):
  `theorem2_forward`, `theorem2_converse`, `theorem2_converse_exact`.
* Section 3, Theorem 3 (`\label{aaa}`, lines 227–250):
  `wronskianMatrix`, `darbouxTerminalOp`, `theorem3_forward`, `theorem3_converse`.
-/

public section

namespace Papers.arxiv_2506_18603

open Matrix

/-! ### Section 3: Theorem 2 (Continuous Darboux Derivative Expansion) -/

private lemma isSmooth2_comp_fst {f : ℝ → ℝ} (hf : IsSmooth1 f) :
    IsSmooth2 (fun x _ ↦ f x) := hf.comp contDiff_fst

private lemma isSmooth2_comp_snd {g : ℝ → ℝ} (hg : IsSmooth1 g) :
    IsSmooth2 (fun _ y ↦ g y) := hg.comp contDiff_snd

private lemma isSmooth2_mul {f g : ℝ → ℝ → ℝ} (hf : IsSmooth2 f) (hg : IsSmooth2 g) :
    IsSmooth2 (fun x y ↦ f x y * g x y) := hf.mul hg

private lemma isSmooth2_sub {f g : ℝ → ℝ → ℝ} (hf : IsSmooth2 f) (hg : IsSmooth2 g) :
    IsSmooth2 (fun x y ↦ f x y - g x y) := hf.sub hg

private lemma isSmooth2_neg {f : ℝ → ℝ → ℝ} (hf : IsSmooth2 f) :
    IsSmooth2 (fun x y ↦ -f x y) := hf.neg

private lemma isSmooth2_exp {f : ℝ → ℝ → ℝ} (hf : IsSmooth2 f) :
    IsSmooth2 (fun x y ↦ Real.exp (f x y)) := hf.exp

private lemma isSmooth2_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ → ℝ}
    (hf : ∀ i ∈ s, IsSmooth2 (f i)) :
    IsSmooth2 (fun x y ↦ ∑ i ∈ s, f i x y) := by
  rw [isSmooth2_iff, show Function.uncurry (fun x y ↦ ∑ i ∈ s, f i x y) =
      fun p : ℝ × ℝ ↦ ∑ i ∈ s, Function.uncurry (f i) p from
    funext fun ⟨x, y⟩ ↦ by simp]
  exact ContDiff.sum hf

private noncomputable def cascadeCoeffsPos (L : ContinuousHyperbolicOp) :
    ∀ r : ℕ, (ℝ → ℝ → ℝ) → Fin (r + 1) → ℝ → ℝ → ℝ
  | 0, β, _ => β
  | r + 1, β, m => fun x y ↦
      let B' := cascadeCoeffsPos L.laplaceForward r β
      (if h1 : m.val < r + 1 then L.forwardDarbouxInvOp (B' ⟨m.val, h1⟩) x y else 0) +
      (if h2 : 0 < m.val then -(L.hInv x y)⁻¹ * B' ⟨m.val - 1, by omega⟩ x y else 0)

private lemma cascadeCoeffsPos_isSmooth (L : ContinuousHyperbolicOp) (r : ℕ) (β : ℝ → ℝ → ℝ)
    (hL : L.IsSmooth) (hβ : IsSmooth2 β)
    (hh : ∀ j < r, ∀ x y, (L.laplaceSeriesPos j).hInv x y ≠ 0) :
    ∀ m : Fin (r + 1), IsSmooth2 (cascadeCoeffsPos L r β m) := by
  induction r generalizing L with
  | zero => intro _; exact hβ
  | succ r ih =>
    have hh0 := hh 0 (Nat.zero_lt_succ r)
    have hrec := ih L.laplaceForward (laplaceForward_isSmooth hL hh0)
      fun j hj x y ↦ by rw [L.laplaceForward_laplaceSeriesPos j]; exact hh (j + 1) (by omega) x y
    intro m
    have h1S : IsSmooth2 (if h1 : m.val < r + 1 then
        L.forwardDarbouxInvOp (cascadeCoeffsPos L.laplaceForward r β ⟨m.val, h1⟩)
      else fun _ _ ↦ 0) := by
      split_ifs
      · exact isSmooth2_forwardDarbouxInvOp hL (hrec _) hh0
      · exact contDiff_const
    have h2S : IsSmooth2 (if h2 : 0 < m.val then fun x y ↦
        -(L.hInv x y)⁻¹ * cascadeCoeffsPos L.laplaceForward r β ⟨m.val - 1, by omega⟩ x y
      else fun _ _ ↦ 0) := by
      split_ifs
      · exact (((isSmooth2_hInv hL).inv fun p ↦ hh0 p.1 p.2).neg).mul (hrec _)
      · exact contDiff_const
    rw [isSmooth2_iff]; convert h1S.add h2S using 1; ext ⟨x, y⟩
    dsimp only [Function.uncurry, cascadeCoeffsPos]; split_ifs <;> ring

private lemma cascadeCoeffsPos_last_ne_zero (L : ContinuousHyperbolicOp) (r : ℕ)
    (β : ℝ → ℝ → ℝ) (hβ0 : ∀ x y, β x y ≠ 0)
    (hh : ∀ j < r, ∀ x y, (L.laplaceSeriesPos j).hInv x y ≠ 0) (x y : ℝ) :
    cascadeCoeffsPos L r β (Fin.last r) x y ≠ 0 := by
  induction r generalizing L with
  | zero => exact hβ0 x y
  | succ r ih =>
    have hh0 := hh 0 (Nat.zero_lt_succ r)
    have hrec := ih L.laplaceForward fun j hj x' y' ↦ by
      rw [L.laplaceForward_laplaceSeriesPos j]; exact hh (j + 1) (by omega) x' y'
    have hval : cascadeCoeffsPos L (r + 1) β (Fin.last (r + 1)) x y =
        -(L.hInv x y)⁻¹ * cascadeCoeffsPos L.laplaceForward r β (Fin.last r) x y := by
      change (if h1 : (r + 1 : ℕ) < r + 1 then _ else 0) + (if h2 : 0 < (r + 1 : ℕ) then
        -(L.hInv x y)⁻¹ * cascadeCoeffsPos L.laplaceForward r β ⟨r, by omega⟩ x y else 0) = _
      simp only [lt_self_iff_false, ↓reduceDIte, zero_add, Nat.zero_lt_succ]; rfl
    rw [hval]; exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hh0 x y))) hrec

private lemma contCascadeInvPos_mul_Y (L : ContinuousHyperbolicOp) (r : ℕ) (β : ℝ → ℝ → ℝ)
    (hL : L.IsSmooth) (hβ : IsSmooth2 β)
    (hh : ∀ j < r, ∀ x y, (L.laplaceSeriesPos j).hInv x y ≠ 0) (Y : ℝ → ℝ) (hY : IsSmooth1 Y) :
    contCascadeInvPos L r (fun x y ↦ Y y * β x y) =
      fun x y ↦ ∑ j : Fin (r + 1), cascadeCoeffsPos L r β j x y * deriv^[j.val] Y y := by
  induction r generalizing L with
  | zero => ext x y; simp [cascadeCoeffsPos, mul_comm]
  | succ r ih =>
    have hh0 := hh 0 (Nat.zero_lt_succ r)
    have hh1 : ∀ j < r, ∀ x y, (L.laplaceForward.laplaceSeriesPos j).hInv x y ≠ 0 :=
      fun j hj x y ↦ by rw [L.laplaceForward_laplaceSeriesPos j]; exact hh (j + 1) (by omega) x y
    have hL1 := laplaceForward_isSmooth hL hh0
    have hB'S := cascadeCoeffsPos_isSmooth L.laplaceForward r β hL1 hβ hh1
    change L.forwardDarbouxInvOp (contCascadeInvPos L.laplaceForward r fun x y ↦ Y y * β x y) = _
    rw [ih L.laplaceForward hL1 hh1]; ext x y
    have hd : partialY (fun x' y' ↦ ∑ j : Fin (r + 1),
        cascadeCoeffsPos L.laplaceForward r β j x' y' * deriv^[j.val] Y y') x y =
        ∑ j : Fin (r + 1), (partialY (cascadeCoeffsPos L.laplaceForward r β j) x y *
          deriv^[j.val] Y y + cascadeCoeffsPos L.laplaceForward r β j x y *
          deriv^[j.val + 1] Y y) :=
      (HasDerivAt.fun_sum fun j _ ↦ (diffY_of_smooth (hB'S j) x y).hasDerivAt.mul
        (hasDerivAt_iterDeriv hY j.val y)).deriv
    rw [ContinuousHyperbolicOp.forwardDarbouxInvOp_def,
      ContinuousHyperbolicOp.backwardDarbouxOp_def, hd]
    have hR1 : (∑ m : Fin (r + 2), (if h1 : m.val < r + 1 then
        L.forwardDarbouxInvOp (cascadeCoeffsPos L.laplaceForward r β ⟨m.val, h1⟩) x y else 0) *
        deriv^[m.val] Y y) = ∑ j : Fin (r + 1),
        L.forwardDarbouxInvOp (cascadeCoeffsPos L.laplaceForward r β j) x y *
          deriv^[j.val] Y y := by
      rw [Fin.sum_univ_castSucc, dite_eq_right_iff.mpr (fun h ↦ by simp at h), zero_mul, add_zero]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte]
    have hR2 : (∑ m : Fin (r + 2), (if h2 : 0 < m.val then -(L.hInv x y)⁻¹ *
        cascadeCoeffsPos L.laplaceForward r β ⟨m.val - 1, by omega⟩ x y else 0) *
        deriv^[m.val] Y y) = ∑ j : Fin (r + 1),
        -(L.hInv x y)⁻¹ * cascadeCoeffsPos L.laplaceForward r β j x y * deriv^[j.val + 1] Y y := by
      rw [Fin.sum_univ_succ]; simp
    have hsum : (∑ m : Fin (r + 2), cascadeCoeffsPos L (r + 1) β m x y * deriv^[m.val] Y y) =
        (∑ j : Fin (r + 1), L.forwardDarbouxInvOp (cascadeCoeffsPos L.laplaceForward r β j) x y *
          deriv^[j.val] Y y) + ∑ j : Fin (r + 1),
          -(L.hInv x y)⁻¹ * cascadeCoeffsPos L.laplaceForward r β j x y *
            deriv^[j.val + 1] Y y := by
      rw [← hR1, ← hR2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by change (_ + _) * _ = _; rw [add_mul]
    rw [hsum]; simp only [ContinuousHyperbolicOp.forwardDarbouxInvOp_def,
      ContinuousHyperbolicOp.backwardDarbouxOp_def, Finset.sum_add_distrib, Finset.mul_sum]
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      add_right_comm, ← Finset.sum_add_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by ring

private noncomputable def cascadeCoeffsNeg (L : ContinuousHyperbolicOp) :
    ∀ s : ℕ, (ℝ → ℝ → ℝ) → Fin (s + 1) → ℝ → ℝ → ℝ
  | 0, α, _ => α
  | s + 1, α, m => fun x y ↦
      let A' := cascadeCoeffsNeg L.laplaceBackward s α
      (if h1 : m.val < s + 1 then L.backwardDarbouxInvOp (A' ⟨m.val, h1⟩) x y else 0) +
      (if h2 : 0 < m.val then -(L.kInv x y)⁻¹ * A' ⟨m.val - 1, by omega⟩ x y else 0)

private lemma cascadeCoeffsNeg_isSmooth (L : ContinuousHyperbolicOp) (s : ℕ) (α : ℝ → ℝ → ℝ)
    (hL : L.IsSmooth) (hα : IsSmooth2 α)
    (hk : ∀ i < s, ∀ x y, (L.laplaceSeriesNeg i).kInv x y ≠ 0) :
    ∀ m : Fin (s + 1), IsSmooth2 (cascadeCoeffsNeg L s α m) := by
  induction s generalizing L with
  | zero => intro _; exact hα
  | succ s ih =>
    have hk0 := hk 0 (Nat.zero_lt_succ s)
    have hrec := ih L.laplaceBackward (laplaceBackward_isSmooth hL hk0)
      fun i hi x y ↦ by rw [L.laplaceBackward_laplaceSeriesNeg i]; exact hk (i + 1) (by omega) x y
    intro m
    have h1S : IsSmooth2 (if h1 : m.val < s + 1 then
        L.backwardDarbouxInvOp (cascadeCoeffsNeg L.laplaceBackward s α ⟨m.val, h1⟩)
      else fun _ _ ↦ 0) := by
      split_ifs
      · exact isSmooth2_backwardDarbouxInvOp hL (hrec _) hk0
      · exact contDiff_const
    have h2S : IsSmooth2 (if h2 : 0 < m.val then fun x y ↦
        -(L.kInv x y)⁻¹ * cascadeCoeffsNeg L.laplaceBackward s α ⟨m.val - 1, by omega⟩ x y
      else fun _ _ ↦ 0) := by
      split_ifs
      · exact (((isSmooth2_kInv hL).inv fun p ↦ hk0 p.1 p.2).neg).mul (hrec _)
      · exact contDiff_const
    rw [isSmooth2_iff]; convert h1S.add h2S using 1; ext ⟨x, y⟩
    dsimp only [Function.uncurry, cascadeCoeffsNeg]; split_ifs <;> ring

private lemma cascadeCoeffsNeg_last_ne_zero (L : ContinuousHyperbolicOp) (s : ℕ)
    (α : ℝ → ℝ → ℝ) (hα0 : ∀ x y, α x y ≠ 0)
    (hk : ∀ i < s, ∀ x y, (L.laplaceSeriesNeg i).kInv x y ≠ 0) (x y : ℝ) :
    cascadeCoeffsNeg L s α (Fin.last s) x y ≠ 0 := by
  induction s generalizing L with
  | zero => exact hα0 x y
  | succ s ih =>
    have hk0 := hk 0 (Nat.zero_lt_succ s)
    have hrec := ih L.laplaceBackward fun i hi x' y' ↦ by
      rw [L.laplaceBackward_laplaceSeriesNeg i]; exact hk (i + 1) (by omega) x' y'
    have hval : cascadeCoeffsNeg L (s + 1) α (Fin.last (s + 1)) x y =
        -(L.kInv x y)⁻¹ * cascadeCoeffsNeg L.laplaceBackward s α (Fin.last s) x y := by
      change (if h1 : (s + 1 : ℕ) < s + 1 then _ else 0) + (if h2 : 0 < (s + 1 : ℕ) then
        -(L.kInv x y)⁻¹ * cascadeCoeffsNeg L.laplaceBackward s α ⟨s, by omega⟩ x y else 0) = _
      simp only [lt_self_iff_false, ↓reduceDIte, zero_add, Nat.zero_lt_succ]; rfl
    rw [hval]; exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hk0 x y))) hrec

private lemma contCascadeInvNeg_mul_X (L : ContinuousHyperbolicOp) (s : ℕ) (α : ℝ → ℝ → ℝ)
    (hL : L.IsSmooth) (hα : IsSmooth2 α)
    (hk : ∀ i < s, ∀ x y, (L.laplaceSeriesNeg i).kInv x y ≠ 0) (X : ℝ → ℝ) (hX : IsSmooth1 X) :
    contCascadeInvNeg L s (fun x y ↦ X x * α x y) =
      fun x y ↦ ∑ i : Fin (s + 1), cascadeCoeffsNeg L s α i x y * deriv^[i.val] X x := by
  induction s generalizing L with
  | zero => ext x y; simp [cascadeCoeffsNeg, mul_comm]
  | succ s ih =>
    have hk0 := hk 0 (Nat.zero_lt_succ s)
    have hk1 : ∀ i < s, ∀ x y, (L.laplaceBackward.laplaceSeriesNeg i).kInv x y ≠ 0 :=
      fun i hi x y ↦ by rw [L.laplaceBackward_laplaceSeriesNeg i]; exact hk (i + 1) (by omega) x y
    have hL1 := laplaceBackward_isSmooth hL hk0
    have hA'S := cascadeCoeffsNeg_isSmooth L.laplaceBackward s α hL1 hα hk1
    change L.backwardDarbouxInvOp (contCascadeInvNeg L.laplaceBackward s fun x y ↦ X x * α x y) = _
    rw [ih L.laplaceBackward hL1 hk1]; ext x y
    have hd : partialX (fun x' y' ↦ ∑ i : Fin (s + 1),
        cascadeCoeffsNeg L.laplaceBackward s α i x' y' * deriv^[i.val] X x') x y =
        ∑ i : Fin (s + 1), (partialX (cascadeCoeffsNeg L.laplaceBackward s α i) x y *
          deriv^[i.val] X x + cascadeCoeffsNeg L.laplaceBackward s α i x y *
          deriv^[i.val + 1] X x) :=
      (HasDerivAt.fun_sum fun i _ ↦ (diffX_of_smooth (hA'S i) x y).hasDerivAt.mul
        (hasDerivAt_iterDeriv hX i.val x)).deriv
    rw [ContinuousHyperbolicOp.backwardDarbouxInvOp_def,
      ContinuousHyperbolicOp.forwardDarbouxOp_def, hd]
    have hR1 : (∑ m : Fin (s + 2), (if h1 : m.val < s + 1 then
        L.backwardDarbouxInvOp (cascadeCoeffsNeg L.laplaceBackward s α ⟨m.val, h1⟩) x y else 0) *
        deriv^[m.val] X x) = ∑ i : Fin (s + 1),
        L.backwardDarbouxInvOp (cascadeCoeffsNeg L.laplaceBackward s α i) x y *
          deriv^[i.val] X x := by
      rw [Fin.sum_univ_castSucc, dite_eq_right_iff.mpr (fun h ↦ by simp at h), zero_mul, add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
    have hR2 : (∑ m : Fin (s + 2), (if h2 : 0 < m.val then -(L.kInv x y)⁻¹ *
        cascadeCoeffsNeg L.laplaceBackward s α ⟨m.val - 1, by omega⟩ x y else 0) *
        deriv^[m.val] X x) = ∑ i : Fin (s + 1),
        -(L.kInv x y)⁻¹ * cascadeCoeffsNeg L.laplaceBackward s α i x y * deriv^[i.val + 1] X x := by
      rw [Fin.sum_univ_succ]; simp
    have hsum : (∑ m : Fin (s + 2), cascadeCoeffsNeg L (s + 1) α m x y * deriv^[m.val] X x) =
        (∑ i : Fin (s + 1), L.backwardDarbouxInvOp (cascadeCoeffsNeg L.laplaceBackward s α i) x y *
          deriv^[i.val] X x) + ∑ i : Fin (s + 1),
          -(L.kInv x y)⁻¹ * cascadeCoeffsNeg L.laplaceBackward s α i x y *
            deriv^[i.val + 1] X x := by
      rw [← hR1, ← hR2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by change (_ + _) * _ = _; rw [add_mul]
    rw [hsum]; simp only [ContinuousHyperbolicOp.backwardDarbouxInvOp_def,
      ContinuousHyperbolicOp.forwardDarbouxOp_def, Finset.sum_add_distrib, Finset.mul_sum]
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      add_right_comm, ← Finset.sum_add_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma isSolution_add {L : ContinuousHyperbolicOp} {f g : ℝ → ℝ → ℝ}
    (hf : IsSmooth2 f) (hg : IsSmooth2 g) (h1 : L.IsSolution f) (h2 : L.IsSolution g) :
    L.IsSolution (fun x y ↦ f x y + g x y) := fun x y ↦ by
  have hpy : (fun x' ↦ partialY (fun x'' y' ↦ f x'' y' + g x'' y') x' y) =
      fun x' ↦ partialY f x' y + partialY g x' y :=
    funext fun x' ↦ partialY_add (diffY_of_smooth hf x' y) (diffY_of_smooth hg x' y)
  have hpxy : partialXY (fun x' y' ↦ f x' y' + g x' y') x y =
      partialXY f x y + partialXY g x y := by
    rw [partialXY_def]
    change deriv (fun x' ↦ partialY (fun x'' y' ↦ f x'' y' + g x'' y') x' y) x = _
    rw [hpy]; exact partialX_add (diffX_of_smooth (isSmooth2_partialY hf) x y)
      (diffX_of_smooth (isSmooth2_partialY hg) x y)
  have hs := h1 x y; have ht := h2 x y
  rw [ContinuousHyperbolicOp.eval_def] at hs ht ⊢
  rw [hpxy, partialX_add (diffX_of_smooth hf x y) (diffX_of_smooth hg x y),
    partialY_add (diffY_of_smooth hf x y) (diffY_of_smooth hg x y)]
  linarith

private lemma contCascadeInvPos_add (r : ℕ) (L : ContinuousHyperbolicOp) (f g : ℝ → ℝ → ℝ)
    (hL : L.IsSmooth) (hf : IsSmooth2 f) (hg : IsSmooth2 g)
    (hh : ∀ j < r, ∀ x y, (L.laplaceSeriesPos j).hInv x y ≠ 0) :
    contCascadeInvPos L r (fun x y ↦ f x y + g x y) =
      fun x y ↦ contCascadeInvPos L r f x y + contCascadeInvPos L r g x y := by
  induction r generalizing L with
  | zero => rfl
  | succ r ih =>
    have hh0 := hh 0 (Nat.zero_lt_succ r)
    have hh1 : ∀ j < r, ∀ x y, (L.laplaceForward.laplaceSeriesPos j).hInv x y ≠ 0 :=
      fun j hj x y ↦ by rw [L.laplaceForward_laplaceSeriesPos j]; exact hh (j + 1) (by omega) x y
    have hL1 := laplaceForward_isSmooth hL hh0
    have hfS := isSmooth2_contCascadeInvPos r L.laplaceForward f hL1 hf hh1
    have hgS := isSmooth2_contCascadeInvPos r L.laplaceForward g hL1 hg hh1
    change L.forwardDarbouxInvOp (contCascadeInvPos L.laplaceForward r fun x y ↦ f x y + g x y) = _
    rw [ih L.laplaceForward hL1 hh1]; ext x y
    rw [ContinuousHyperbolicOp.forwardDarbouxInvOp_def,
      ContinuousHyperbolicOp.backwardDarbouxOp_def,
      contCascadeInvPos_succ, ContinuousHyperbolicOp.forwardDarbouxInvOp_def,
      ContinuousHyperbolicOp.backwardDarbouxOp_def,
      contCascadeInvPos_succ, ContinuousHyperbolicOp.forwardDarbouxInvOp_def,
      ContinuousHyperbolicOp.backwardDarbouxOp_def,
      partialY_add (diffY_of_smooth hfS x y) (diffY_of_smooth hgS x y)]
    ring

private lemma contCascadeInvPos_zero_x : ∀ (r : ℕ) (L : ContinuousHyperbolicOp) (φ : ℝ → ℝ → ℝ),
    (∀ y, φ 0 y = 0) → ∀ y, contCascadeInvPos L r φ 0 y = 0
  | 0, _, _, h0, y => h0 y
  | r + 1, L, φ, h0, y => by
    have hrec := contCascadeInvPos_zero_x r L.laplaceForward φ h0
    have hpy : partialY (contCascadeInvPos L.laplaceForward r φ) 0 y = 0 := by
      rw [partialY_def, show contCascadeInvPos L.laplaceForward r φ 0 = fun _ ↦ 0 from
        funext hrec, deriv_const]
    change L.forwardDarbouxInvOp (contCascadeInvPos L.laplaceForward r φ) 0 y = 0
    rw [ContinuousHyperbolicOp.forwardDarbouxInvOp_def,
      ContinuousHyperbolicOp.backwardDarbouxOp_def, hpy, hrec y]; ring

private lemma contCascadeNeg_zero_x : ∀ (s : ℕ) (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ),
    (∀ y, ψ 0 y = 0) → ∀ y, contCascadeNeg L s ψ 0 y = 0
  | 0, _, _, h0, y => h0 y
  | s + 1, L, ψ, h0, y => by
    refine contCascadeNeg_zero_x s L.laplaceBackward (L.backwardDarbouxOp ψ) (fun y' ↦ ?_) y
    have hpy : partialY ψ 0 y' = 0 := by
      rw [partialY_def, show ψ 0 = fun _ ↦ 0 from funext h0, deriv_const]
    rw [ContinuousHyperbolicOp.backwardDarbouxOp_def, hpy, h0 y']; ring

/-- **Theorem 2 (forward direction)**: if the Laplace series of $\mathcal{L}_0$ is finite with
$h_r = k_{-s} = 0$ (and $h_j \ne 0$ for $j < r$, $k_{-i} \ne 0$ for $i < s$), then there exist
smooth coefficients $A_0, \dots, A_s$ and $B_0, \dots, B_r$ with $A_s \ne 0$ and $B_r \ne 0$
everywhere such that `continuousDarbouxExpansion A B X Y` solves $\mathcal{L}_0 \psi = 0$ for
all smooth $X, Y$ and represents every smooth solution of $\mathcal{L}_0 \psi = 0$. -/
theorem theorem2_forward (r s : ℕ) (L₀ : ContinuousHyperbolicOp) (hL₀ : L₀.IsSmooth)
    (hh_nz : ∀ j < r, ∀ x y, (L₀.laplaceSeriesPos j).hInv x y ≠ 0)
    (hh_term : ∀ x y, (L₀.laplaceSeriesPos r).hInv x y = 0)
    (hk_nz : ∀ i < s, ∀ x y, (L₀.laplaceSeriesNeg i).kInv x y ≠ 0)
    (hk_term : ∀ x y, (L₀.laplaceSeriesNeg s).kInv x y = 0) :
    ∃ (A : Fin (s + 1) → ℝ → ℝ → ℝ) (B : Fin (r + 1) → ℝ → ℝ → ℝ),
      (∀ i, IsSmooth2 (A i)) ∧ (∀ j, IsSmooth2 (B j)) ∧
      (∀ x y, A (Fin.last s) x y ≠ 0) ∧ (∀ x y, B (Fin.last r) x y ≠ 0) ∧
      (∀ X Y : ℝ → ℝ, IsSmooth1 X → IsSmooth1 Y →
        L₀.IsSolution (continuousDarbouxExpansion A B X Y)) ∧
      (∀ ψ : ℝ → ℝ → ℝ, IsSmooth2 ψ → L₀.IsSolution ψ →
        ∃ X Y : ℝ → ℝ, IsSmooth1 X ∧ IsSmooth1 Y ∧ ψ = continuousDarbouxExpansion A B X Y) := by
  let Lr := L₀.laplaceSeriesPos r; let Ls := L₀.laplaceSeriesNeg s
  have hLr := laplaceSeriesPos_isSmooth L₀ hL₀ r hh_nz
  have hLs := laplaceSeriesNeg_isSmooth L₀ hL₀ s hk_nz
  let α : ℝ → ℝ → ℝ := fun x y ↦ Real.exp (-antiDerivY Ls.a x y)
  let β : ℝ → ℝ → ℝ := fun x y ↦ Real.exp (-antiDerivX Lr.b x y)
  have hα : IsSmooth2 α := isSmooth2_exp (isSmooth2_neg (isSmooth2_antiDerivY hLs.1))
  have hβ : IsSmooth2 β := isSmooth2_exp (isSmooth2_neg (isSmooth2_antiDerivX hLr.2.1))
  let A := cascadeCoeffsNeg L₀ s α; let B := cascadeCoeffsPos L₀ r β
  have hAS := cascadeCoeffsNeg_isSmooth L₀ s α hL₀ hα hk_nz
  have hBS := cascadeCoeffsPos_isSmooth L₀ r β hL₀ hβ hh_nz
  refine ⟨A, B, hAS, hBS, cascadeCoeffsNeg_last_ne_zero L₀ s α (fun _ _ ↦ Real.exp_ne_zero _) hk_nz,
    cascadeCoeffsPos_last_ne_zero L₀ r β (fun _ _ ↦ Real.exp_ne_zero _) hh_nz, ?_, ?_⟩
  · intro X Y hX hY
    refine isSolution_add
      (isSmooth2_sum Finset.univ fun i _ ↦
        isSmooth2_mul (hAS i) (isSmooth2_comp_fst (isSmooth1_iteratedDeriv hX i.val)))
      (isSmooth2_sum Finset.univ fun j _ ↦
        isSmooth2_mul (hBS j) (isSmooth2_comp_snd (isSmooth1_iteratedDeriv hY j.val)))
      ?_ ?_
    · rw [← contCascadeInvNeg_mul_X L₀ s α hL₀ hα hk_nz X hX]
      exact (theorem1_neg_iff s L₀ hL₀ hk_nz hk_term _
        (isSmooth2_contCascadeInvNeg s L₀ _ hL₀
          (isSmooth2_mul (isSmooth2_comp_fst hX) hα) hk_nz)).mpr
        ⟨X, fun _ ↦ 0, hX, contDiff_const, by
          congr 1; ext x y; simp [factorizedSolK_def, antiDerivY_def, α, Ls]⟩
    · rw [← contCascadeInvPos_mul_Y L₀ r β hL₀ hβ hh_nz Y hY]
      exact (theorem1_pos_iff r L₀ hL₀ hh_nz hh_term _
        (isSmooth2_contCascadeInvPos r L₀ _ hL₀
          (isSmooth2_mul (isSmooth2_comp_snd hY) hβ) hh_nz)).mpr
        ⟨fun _ ↦ 0, Y, contDiff_const, hY, by
          congr 1; ext x y; simp [factorizedSolH_def, antiDerivX_def, β, Lr]⟩
  · intro ψ hψ hsol
    obtain ⟨X₁, Y₁, hX₁, hY₁, hfac⟩ := (theorem1_pos_iff r L₀ hL₀ hh_nz hh_term ψ hψ).mp hsol
    let I := antiDerivX fun x' y' ↦ X₁ x' * Real.exp (antiDerivX Lr.b x' y' - antiDerivY Lr.a x' y')
    have hIβ : IsSmooth2 (fun x y ↦ I x y * β x y) := isSmooth2_mul
      (isSmooth2_antiDerivX (isSmooth2_mul (isSmooth2_comp_fst hX₁)
        (isSmooth2_exp (isSmooth2_sub (isSmooth2_antiDerivX hLr.2.1)
          (isSmooth2_antiDerivY hLr.1))))) hβ
    have hsplit : factorizedSolH (antiDerivX Lr.b) I Y₁ = fun x y ↦ I x y * β x y + Y₁ y * β x y :=
      funext fun x ↦ funext fun y ↦ by simp only [factorizedSolH_def, β]; ring
    rw [hsplit,
      contCascadeInvPos_add r L₀ _ _ hL₀ hIβ (isSmooth2_mul (isSmooth2_comp_snd hY₁) hβ) hh_nz,
      contCascadeInvPos_mul_Y L₀ r β hL₀ hβ hh_nz Y₁ hY₁] at hfac
    let ψ₁ := contCascadeInvPos L₀ r (fun x y ↦ I x y * β x y)
    have hψ₁S := isSmooth2_contCascadeInvPos r L₀ _ hL₀ hIβ hh_nz
    have hψ₁sol : L₀.IsSolution ψ₁ := (theorem1_pos_iff r L₀ hL₀ hh_nz hh_term _ hψ₁S).mpr
      ⟨X₁, fun _ ↦ 0, hX₁, contDiff_const, by congr 1; ext x y; simp [factorizedSolH_def, β, Lr, I]⟩
    let φ₁ := contCascadeNeg L₀ s ψ₁
    have hφ₁S := isSmooth2_contCascadeNeg s L₀ ψ₁ hL₀ hψ₁S hk_nz
    have hφ₁0 : ∀ y, φ₁ 0 y = 0 := contCascadeNeg_zero_x s L₀ ψ₁
      (contCascadeInvPos_zero_x r L₀ _ (fun y' ↦ by simp [I, antiDerivX_def]))
    have hφ₁_eq : φ₁ = fun x y ↦ φ₁ x 0 * α x y := by
      ext x y; conv_lhs => dsimp only [φ₁]
      rw [factorizedSolK_eq_canonical hLs hk_term hφ₁S
        (isSolution_contCascadeNeg_fwd s L₀ ψ₁ hL₀ hψ₁S hψ₁sol hk_nz)]
      have hJ0 : antiDerivY (fun x' y' ↦ (L₀.laplaceSeriesNeg s).backwardDarbouxOp φ₁ 0 y' *
          Real.exp (antiDerivY (L₀.laplaceSeriesNeg s).a x' y' -
            antiDerivX (L₀.laplaceSeriesNeg s).b x' y')) x y = 0 := by
        rw [antiDerivY_def]
        have h0 : ∀ τ, (L₀.laplaceSeriesNeg s).backwardDarbouxOp φ₁ 0 τ *
            Real.exp (antiDerivY (L₀.laplaceSeriesNeg s).a x τ -
              antiDerivX (L₀.laplaceSeriesNeg s).b x τ) = 0 := fun τ ↦ by
          have hpy : partialY φ₁ 0 τ = 0 := by
            rw [partialY_def, show φ₁ 0 = fun _ ↦ 0 from funext hφ₁0, deriv_const]
          rw [ContinuousHyperbolicOp.backwardDarbouxOp_def, hpy, hφ₁0 τ]; ring
        simp_rw [h0]; exact intervalIntegral.integral_zero
      rw [factorizedSolK_def, hJ0, zero_add]
    have hψ₁_eq : ψ₁ = fun x y ↦ ∑ i : Fin (s + 1), A i x y * deriv^[i.val] (fun t ↦ φ₁ t 0) x :=
      (contCascadeInvNeg_contCascadeNeg s L₀ ψ₁ hL₀ hψ₁S hψ₁sol hk_nz).symm.trans
        ((congrArg _ hφ₁_eq).trans
          (contCascadeInvNeg_mul_X L₀ s α hL₀ hα hk_nz (fun t ↦ φ₁ t 0) (isSmooth2_sliceX hφ₁S 0)))
    exact ⟨fun t ↦ φ₁ t 0, Y₁, isSmooth2_sliceX hφ₁S 0, hY₁, by
      ext x y; rw [hfac, continuousDarbouxExpansion_def]
      exact congrArg (· + _) (congrFun (congrFun hψ₁_eq x) y)⟩

private lemma eval_expansionY_eq (L : ContinuousHyperbolicOp) (hL : L.IsSmooth) (r : ℕ)
    (B : Fin (r + 1) → ℝ → ℝ → ℝ) (hB : ∀ j, IsSmooth2 (B j)) (Y : ℝ → ℝ) (hY : IsSmooth1 Y)
    (x y : ℝ) :
    L.eval (fun x' y' ↦ ∑ j : Fin (r + 1), B j x' y' * deriv^[j.val] Y y') x y =
      (∑ j : Fin (r + 1), L.eval (B j) x y * deriv^[j.val] Y y) +
        ∑ j : Fin (r + 1), L.forwardDarbouxOp (B j) x y * deriv^[j.val + 1] Y y := by
  let φ : ℝ → ℝ → ℝ := fun x' y' ↦ ∑ j : Fin (r + 1), B j x' y' * deriv^[j.val] Y y'
  have hφS : IsSmooth2 φ := ContDiff.sum fun j _ ↦
    (hB j).mul ((isSmooth1_iteratedDeriv hY j.val).comp contDiff_snd)
  have hD : ∀ x' y', L.forwardDarbouxOp φ x' y' =
      ∑ j : Fin (r + 1), L.forwardDarbouxOp (B j) x' y' * deriv^[j.val] Y y' := fun x' y' ↦ by
    have hd : partialX φ x' y' = ∑ j : Fin (r + 1), partialX (B j) x' y' * deriv^[j.val] Y y' :=
      (HasDerivAt.fun_sum fun j _ ↦ (diffX_of_smooth (hB j) x' y').hasDerivAt.mul_const _).deriv
    rw [ContinuousHyperbolicOp.forwardDarbouxOp_def, hd, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ContinuousHyperbolicOp.forwardDarbouxOp_def]; ring
  have hdy : partialY (L.forwardDarbouxOp φ) x y = ∑ j : Fin (r + 1),
      (partialY (L.forwardDarbouxOp (B j)) x y * deriv^[j.val] Y y +
        L.forwardDarbouxOp (B j) x y * deriv^[j.val + 1] Y y) := by
    rw [partialY_def, show L.forwardDarbouxOp φ x = fun y' ↦
        ∑ j : Fin (r + 1), L.forwardDarbouxOp (B j) x y' * deriv^[j.val] Y y' from funext (hD x)]
    exact (HasDerivAt.fun_sum fun j _ ↦
      (diffY_of_smooth (isSmooth2_forwardDarbouxOp hL (hB j)) x y).hasDerivAt.mul
        (hasDerivAt_iterDeriv hY j.val y)).deriv
  rw [← L.backward_forward_add_hInv φ x y (diffY_of_smooth (isSmooth2_partialX hφS) x y)
    (diffY_of_smooth hL.2.1 x y) (diffY_of_smooth hφS x y) (isSmooth2_partialYX_eq hφS x y),
    ContinuousHyperbolicOp.backwardDarbouxOp_def, hdy, hD x y, Finset.mul_sum, Finset.mul_sum]
  simp only [Finset.sum_add_distrib]
  have hs : (∑ j : Fin (r + 1), (partialY (L.forwardDarbouxOp (B j)) x y * deriv^[j.val] Y y +
      L.a x y * (L.forwardDarbouxOp (B j) x y * deriv^[j.val] Y y) +
      L.hInv x y * (B j x y * deriv^[j.val] Y y))) =
      ∑ j : Fin (r + 1), L.eval (B j) x y * deriv^[j.val] Y y :=
    Finset.sum_congr rfl fun j _ ↦ by
      have hback := L.backward_forward_add_hInv (B j) x y
        (diffY_of_smooth (isSmooth2_partialX (hB j)) x y) (diffY_of_smooth hL.2.1 x y)
        (diffY_of_smooth (hB j) x y) (isSmooth2_partialYX_eq (hB j) x y)
      rw [ContinuousHyperbolicOp.backwardDarbouxOp_def] at hback
      linear_combination deriv^[j.val] Y y * hback
  simp only [Finset.sum_add_distrib] at hs; linarith [hs]

private lemma eval_expansionX_eq (L : ContinuousHyperbolicOp) (hL : L.IsSmooth) (s : ℕ)
    (A : Fin (s + 1) → ℝ → ℝ → ℝ) (hA : ∀ i, IsSmooth2 (A i)) (X : ℝ → ℝ) (hX : IsSmooth1 X)
    (x y : ℝ) :
    L.eval (fun x' y' ↦ ∑ i : Fin (s + 1), A i x' y' * deriv^[i.val] X x') x y =
      (∑ i : Fin (s + 1), L.eval (A i) x y * deriv^[i.val] X x) +
        ∑ i : Fin (s + 1), L.backwardDarbouxOp (A i) x y * deriv^[i.val + 1] X x := by
  let φ : ℝ → ℝ → ℝ := fun x' y' ↦ ∑ i : Fin (s + 1), A i x' y' * deriv^[i.val] X x'
  have hφS : IsSmooth2 φ := ContDiff.sum fun i _ ↦
    (hA i).mul ((isSmooth1_iteratedDeriv hX i.val).comp contDiff_fst)
  have hD : ∀ x' y', L.backwardDarbouxOp φ x' y' =
      ∑ i : Fin (s + 1), L.backwardDarbouxOp (A i) x' y' * deriv^[i.val] X x' := fun x' y' ↦ by
    have hd : partialY φ x' y' = ∑ i : Fin (s + 1), partialY (A i) x' y' * deriv^[i.val] X x' :=
      (HasDerivAt.fun_sum fun i _ ↦ (diffY_of_smooth (hA i) x' y').hasDerivAt.mul_const _).deriv
    rw [ContinuousHyperbolicOp.backwardDarbouxOp_def, hd, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [ContinuousHyperbolicOp.backwardDarbouxOp_def]; ring
  have hdx : partialX (L.backwardDarbouxOp φ) x y = ∑ i : Fin (s + 1),
      (partialX (L.backwardDarbouxOp (A i)) x y * deriv^[i.val] X x +
        L.backwardDarbouxOp (A i) x y * deriv^[i.val + 1] X x) := by
    rw [partialX_def, show (fun x' ↦ L.backwardDarbouxOp φ x' y) = fun x' ↦
        ∑ i : Fin (s + 1), L.backwardDarbouxOp (A i) x' y * deriv^[i.val] X x' from
      funext fun x' ↦ hD x' y]
    exact (HasDerivAt.fun_sum fun i _ ↦
      (diffX_of_smooth (isSmooth2_backwardDarbouxOp hL (hA i)) x y).hasDerivAt.mul
        (hasDerivAt_iterDeriv hX i.val x)).deriv
  rw [← L.forward_backward_add_kInv φ x y (diffX_of_smooth (isSmooth2_partialY hφS) x y)
    (diffX_of_smooth hL.1 x y) (diffX_of_smooth hφS x y),
    ContinuousHyperbolicOp.forwardDarbouxOp_def, hdx, hD x y, Finset.mul_sum, Finset.mul_sum]
  simp only [Finset.sum_add_distrib]
  have hs : (∑ i : Fin (s + 1), (partialX (L.backwardDarbouxOp (A i)) x y * deriv^[i.val] X x +
      L.b x y * (L.backwardDarbouxOp (A i) x y * deriv^[i.val] X x) +
      L.kInv x y * (A i x y * deriv^[i.val] X x))) =
      ∑ i : Fin (s + 1), L.eval (A i) x y * deriv^[i.val] X x :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hforw := L.forward_backward_add_kInv (A i) x y
        (diffX_of_smooth (isSmooth2_partialY (hA i)) x y) (diffX_of_smooth hL.1 x y)
        (diffX_of_smooth (hA i) x y)
      rw [ContinuousHyperbolicOp.forwardDarbouxOp_def] at hforw
      linear_combination deriv^[i.val] X x * hforw
  simp only [Finset.sum_add_distrib] at hs; linarith [hs]

private lemma expansionY_step (r : ℕ) (L : ContinuousHyperbolicOp) (hL : L.IsSmooth)
    (B : Fin (r + 2) → ℝ → ℝ → ℝ) (hB : ∀ j, IsSmooth2 (B j))
    (hBr : ∀ x y, B (Fin.last (r + 1)) x y ≠ 0) (hh0 : ∀ x y, L.hInv x y ≠ 0)
    (hsol : ∀ Y : ℝ → ℝ, IsSmooth1 Y →
      L.IsSolution (fun x y ↦ ∑ j : Fin (r + 2), B j x y * deriv^[j.val] Y y)) :
    let B' : Fin (r + 1) → ℝ → ℝ → ℝ := fun j ↦ L.forwardDarbouxOp (B j.castSucc)
    (∀ j, IsSmooth2 (B' j)) ∧ (∀ x y, B' (Fin.last r) x y ≠ 0) ∧
      (∀ Y : ℝ → ℝ, IsSmooth1 Y →
        L.forwardDarbouxOp (fun x y ↦ ∑ j : Fin (r + 2), B j x y * deriv^[j.val] Y y) =
          fun x y ↦ ∑ j : Fin (r + 1), B' j x y * deriv^[j.val] Y y) ∧
      (∀ Y : ℝ → ℝ, IsSmooth1 Y →
        L.laplaceForward.IsSolution
          (fun x y ↦ ∑ j : Fin (r + 1), B' j x y * deriv^[j.val] Y y)) := by
  have htop : ∀ x y, L.forwardDarbouxOp (B (Fin.last (r + 1))) x y = 0 := fun x y ↦ by
    let c : Fin (r + 3) → ℝ := fun m ↦
      (if hm1 : m.val < r + 2 then L.eval (B ⟨m.val, hm1⟩) x y else 0) +
      (if hm2 : 0 < m.val then L.forwardDarbouxOp (B ⟨m.val - 1, by omega⟩) x y else 0)
    have hc := coeff_eq_zero_of_sum_iterDeriv_eq_zero c y (fun Y hY ↦ by
      have hs := hsol Y hY x y; rw [eval_expansionY_eq L hL (r + 1) B hB Y hY x y] at hs
      have hsplit : (∑ m : Fin (r + 3), c m * deriv^[m.val] Y y) =
          (∑ j : Fin (r + 2), L.eval (B j) x y * deriv^[j.val] Y y) +
          ∑ j : Fin (r + 2), L.forwardDarbouxOp (B j) x y * deriv^[j.val + 1] Y y := by
        simp only [c, add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero,
            Fin.val_castSucc, Fin.isLt]
        · rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add,
            Fin.val_succ, Nat.zero_lt_succ, Nat.add_sub_cancel]
      rw [hsplit]; exact hs) (Fin.last (r + 2))
    simp only [c, Fin.val_last, lt_self_iff_false, ↓reduceDIte, Nat.zero_lt_succ, zero_add] at hc
    exact hc
  let B' : Fin (r + 1) → ℝ → ℝ → ℝ := fun j ↦ L.forwardDarbouxOp (B j.castSucc)
  have hB'eq : ∀ Y : ℝ → ℝ, IsSmooth1 Y →
      L.forwardDarbouxOp (fun x y ↦ ∑ j : Fin (r + 2), B j x y * deriv^[j.val] Y y) =
        fun x y ↦ ∑ j : Fin (r + 1), B' j x y * deriv^[j.val] Y y := fun Y _ ↦
    funext fun x ↦ funext fun y ↦ forwardDarbouxOp_expansionY_succ L r B Y x y
      (fun j ↦ diffX_of_smooth (hB j) x y) (htop x y)
  have hB'r : ∀ x y, B' (Fin.last r) x y ≠ 0 := fun x y ↦ by
    have hY : IsSmooth1 (fun t ↦ (t - y) ^ (r + 1) / ((r + 1).factorial : ℝ)) :=
      ((contDiff_id.sub contDiff_const).pow (r + 1)).div_const _
    have hc := hsol _ hY x y; rw [eval_expansionY_eq L hL (r + 1) B hB _ hY x y] at hc
    have hBtop : L.eval (B (Fin.last (r + 1))) x y = L.hInv x y * B (Fin.last (r + 1)) x y := by
      have hfac := L.backward_forward_add_hInv (B (Fin.last (r + 1))) x y
        (diffY_of_smooth (isSmooth2_partialX (hB _)) x y) (diffY_of_smooth hL.2.1 x y)
        (diffY_of_smooth (hB _) x y) (isSmooth2_partialYX_eq (hB _) x y)
      rw [ContinuousHyperbolicOp.backwardDarbouxOp_def, partialY_def,
        show L.forwardDarbouxOp (B (Fin.last (r + 1))) x = fun _ ↦ 0 from funext (htop x),
        deriv_const] at hfac
      dsimp only at hfac; linarith
    simp_rw [iterDeriv_taylor_monomial (r + 1) _ y] at hc
    have h1 : (∑ j : Fin (r + 2), L.eval (B j) x y * if j.val = r + 1 then (1 : ℝ) else 0) =
        L.eval (B (Fin.last (r + 1))) x y :=
      (Finset.sum_eq_single (Fin.last (r + 1)) (fun j _ hj ↦ by
        rw [ite_eq_right_iff.mpr fun hv ↦ absurd (Fin.ext (by simpa using hv)) hj, mul_zero])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)).trans (by simp)
    have h2 : (∑ j : Fin (r + 2), L.forwardDarbouxOp (B j) x y *
        if j.val + 1 = r + 1 then (1 : ℝ) else 0) = B' (Fin.last r) x y :=
      (Finset.sum_eq_single (Fin.last r).castSucc (fun j _ hj ↦ by
        rw [ite_eq_right_iff.mpr fun hv ↦ absurd (Fin.ext (by simp; omega)) hj, mul_zero])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)).trans (by simp [B'])
    rw [h1, h2, hBtop] at hc; intro h0; rw [h0, add_zero] at hc
    exact hBr x y ((mul_eq_zero.mp hc).resolve_left (hh0 x y))
  exact ⟨fun j ↦ isSmooth2_forwardDarbouxOp hL (hB j.castSucc), hB'r, hB'eq, fun Y hY ↦ by
    rw [← hB'eq Y hY]; exact isSolution_forwardDarbouxOp hL
      (isSmooth2_sum Finset.univ fun j _ ↦
        isSmooth2_mul (hB j) (isSmooth2_comp_snd (isSmooth1_iteratedDeriv hY j.val)))
      (hsol Y hY) hh0⟩

private lemma expansionY_converse_aux (r : ℕ) (L : ContinuousHyperbolicOp) (hL : L.IsSmooth)
    (B : Fin (r + 1) → ℝ → ℝ → ℝ) (hB : ∀ j, IsSmooth2 (B j)) (hBr : ∀ x y, B (Fin.last r) x y ≠ 0)
    (hsol : ∀ Y : ℝ → ℝ, IsSmooth1 Y →
      L.IsSolution (fun x y ↦ ∑ j : Fin (r + 1), B j x y * deriv^[j.val] Y y))
    (hh : ∀ j < r, ∀ x y, (L.laplaceSeriesPos j).hInv x y ≠ 0) :
    ∀ x y, (L.laplaceSeriesPos r).hInv x y = 0 := by
  induction r generalizing L with
  | zero =>
    intro x y
    have hcoeff : ∀ (x' y' : ℝ) (m : Fin 2),
        (if m.val = 0 then L.eval (B 0) x' y' else L.forwardDarbouxOp (B 0) x' y') = 0 :=
      fun x' y' m ↦ coeff_eq_zero_of_sum_iterDeriv_eq_zero
        (fun k : Fin 2 ↦ if k.val = 0 then L.eval (B 0) x' y' else L.forwardDarbouxOp (B 0) x' y')
        y' (fun Y hY ↦ by
          have hs := hsol Y hY x' y'; rw [eval_expansionY_eq L hL 0 B hB Y hY x' y'] at hs
          simpa [Fin.sum_univ_two, Fin.sum_univ_one] using hs) m
    have h1 : ∀ y', L.forwardDarbouxOp (B 0) x y' = 0 := fun y' ↦ by simpa using hcoeff x y' 1
    have h0 : L.eval (B 0) x y = 0 := by simpa using hcoeff x y 0
    have hfac := L.backward_forward_add_hInv (B 0) x y
      (diffY_of_smooth (isSmooth2_partialX (hB 0)) x y) (diffY_of_smooth hL.2.1 x y)
      (diffY_of_smooth (hB 0) x y) (isSmooth2_partialYX_eq (hB 0) x y)
    rw [ContinuousHyperbolicOp.backwardDarbouxOp_def, partialY_def,
      show L.forwardDarbouxOp (B 0) x = fun _ ↦ 0 from funext h1,
      deriv_const, h0] at hfac
    have hBr0 : B 0 x y ≠ 0 := by simpa using hBr x y
    change L.hInv x y = 0
    exact (mul_eq_zero.mp (by linear_combination hfac)).resolve_right hBr0
  | succ r ih =>
    have hh0 := hh 0 (Nat.zero_lt_succ r)
    obtain ⟨hB'S, hB'r, _, hB'sol⟩ := expansionY_step r L hL B hB hBr hh0 hsol
    intro x y; rw [← L.laplaceForward_laplaceSeriesPos r]
    exact ih L.laplaceForward (laplaceForward_isSmooth hL hh0) _ hB'S hB'r hB'sol
      (fun j hj x' y' ↦ by
        rw [L.laplaceForward_laplaceSeriesPos j]; exact hh (j + 1) (by omega) x' y')
      x y

private lemma expansionX_converse_aux (s : ℕ) (L : ContinuousHyperbolicOp) (hL : L.IsSmooth)
    (A : Fin (s + 1) → ℝ → ℝ → ℝ) (hA : ∀ i, IsSmooth2 (A i)) (hAs : ∀ x y, A (Fin.last s) x y ≠ 0)
    (hsol : ∀ X : ℝ → ℝ, IsSmooth1 X →
      L.IsSolution (fun x y ↦ ∑ i : Fin (s + 1), A i x y * deriv^[i.val] X x))
    (hk : ∀ i < s, ∀ x y, (L.laplaceSeriesNeg i).kInv x y ≠ 0) :
    ∀ x y, (L.laplaceSeriesNeg s).kInv x y = 0 := by
  induction s generalizing L with
  | zero =>
    intro x y
    have hcoeff : ∀ (x' y' : ℝ) (m : Fin 2),
        (if m.val = 0 then L.eval (A 0) x' y' else L.backwardDarbouxOp (A 0) x' y') = 0 :=
      fun x' y' m ↦ coeff_eq_zero_of_sum_iterDeriv_eq_zero
        (fun k : Fin 2 ↦ if k.val = 0 then L.eval (A 0) x' y' else L.backwardDarbouxOp (A 0) x' y')
        x' (fun X hX ↦ by
          have hs := hsol X hX x' y'; rw [eval_expansionX_eq L hL 0 A hA X hX x' y'] at hs
          simpa [Fin.sum_univ_two, Fin.sum_univ_one] using hs) m
    have h1 : ∀ x', L.backwardDarbouxOp (A 0) x' y = 0 := fun x' ↦ by simpa using hcoeff x' y 1
    have h0 : L.eval (A 0) x y = 0 := by simpa using hcoeff x y 0
    have hfac := L.forward_backward_add_kInv (A 0) x y
      (diffX_of_smooth (isSmooth2_partialY (hA 0)) x y) (diffX_of_smooth hL.1 x y)
      (diffX_of_smooth (hA 0) x y)
    rw [ContinuousHyperbolicOp.forwardDarbouxOp_def, partialX_def,
      show (fun x' ↦ L.backwardDarbouxOp (A 0) x' y) = fun _ ↦ 0 from funext h1,
      deriv_const, h1 x, h0] at hfac
    have hAs0 : A 0 x y ≠ 0 := by simpa using hAs x y
    change L.kInv x y = 0
    exact (mul_eq_zero.mp (by linear_combination hfac)).resolve_right hAs0
  | succ s ih =>
    have hk0 := hk 0 (Nat.zero_lt_succ s); have hL1 := laplaceBackward_isSmooth hL hk0
    have hk1 : ∀ i < s, ∀ x y, (L.laplaceBackward.laplaceSeriesNeg i).kInv x y ≠ 0 :=
      fun i hi x y ↦ by rw [L.laplaceBackward_laplaceSeriesNeg i]; exact hk (i + 1) (by omega) x y
    have htop : ∀ x y, L.backwardDarbouxOp (A (Fin.last (s + 1))) x y = 0 := fun x y ↦ by
      let c : Fin (s + 3) → ℝ := fun m ↦
        (if hm1 : m.val < s + 2 then L.eval (A ⟨m.val, hm1⟩) x y else 0) +
        (if hm2 : 0 < m.val then L.backwardDarbouxOp (A ⟨m.val - 1, by omega⟩) x y else 0)
      have hc := coeff_eq_zero_of_sum_iterDeriv_eq_zero c x (fun X hX ↦ by
        have hs := hsol X hX x y; rw [eval_expansionX_eq L hL (s + 1) A hA X hX x y] at hs
        have hsplit : (∑ m : Fin (s + 3), c m * deriv^[m.val] X x) =
            (∑ i : Fin (s + 2), L.eval (A i) x y * deriv^[i.val] X x) +
            ∑ i : Fin (s + 2), L.backwardDarbouxOp (A i) x y * deriv^[i.val + 1] X x := by
          simp only [c, add_mul, Finset.sum_add_distrib]
          congr 1
          · rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero,
              Fin.val_castSucc, Fin.isLt]
          · rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add,
              Fin.val_succ, Nat.zero_lt_succ, Nat.add_sub_cancel]
        rw [hsplit]; exact hs) (Fin.last (s + 2))
      simp only [c, Fin.val_last, lt_self_iff_false, ↓reduceDIte, Nat.zero_lt_succ, zero_add] at hc
      exact hc
    let A' : Fin (s + 1) → ℝ → ℝ → ℝ := fun i ↦ L.backwardDarbouxOp (A i.castSucc)
    have hA'sol : ∀ X hX, L.laplaceBackward.IsSolution
        (fun x y ↦ ∑ i : Fin (s + 1), A' i x y * deriv^[i.val] X x) := fun X hX ↦ by
      rw [show (fun x y ↦ ∑ i : Fin (s + 1), A' i x y * deriv^[i.val] X x) =
          L.backwardDarbouxOp (fun x y ↦ ∑ i : Fin (s + 2), A i x y * deriv^[i.val] X x) from
        funext fun x ↦ funext fun y ↦ (backwardDarbouxOp_expansionX_succ L s A X x y
          (fun i ↦ diffY_of_smooth (hA i) x y) (htop x y)).symm]
      exact isSolution_backwardDarbouxOp hL
        (isSmooth2_sum Finset.univ fun i _ ↦
          isSmooth2_mul (hA i) (isSmooth2_comp_fst (isSmooth1_iteratedDeriv hX i.val)))
        (hsol X hX) hk0
    have hA's : ∀ x y, A' (Fin.last s) x y ≠ 0 := fun x y ↦ by
      have hX : IsSmooth1 (fun t ↦ (t - x) ^ (s + 1) / ((s + 1).factorial : ℝ)) :=
        ((contDiff_id.sub contDiff_const).pow (s + 1)).div_const _
      have hc := hsol _ hX x y; rw [eval_expansionX_eq L hL (s + 1) A hA _ hX x y] at hc
      have hAtop : L.eval (A (Fin.last (s + 1))) x y = L.kInv x y * A (Fin.last (s + 1)) x y := by
        have hfac := L.forward_backward_add_kInv (A (Fin.last (s + 1))) x y
          (diffX_of_smooth (isSmooth2_partialY (hA _)) x y) (diffX_of_smooth hL.1 x y)
          (diffX_of_smooth (hA _) x y)
        rw [ContinuousHyperbolicOp.forwardDarbouxOp_def, partialX_def,
          show (fun x' ↦ L.backwardDarbouxOp (A (Fin.last (s + 1))) x' y) = fun _ ↦ 0 from
            funext fun x' ↦ htop x' y, deriv_const, htop x y] at hfac; linarith
      simp_rw [iterDeriv_taylor_monomial (s + 1) _ x] at hc
      have h1 : (∑ i : Fin (s + 2), L.eval (A i) x y * if i.val = s + 1 then (1 : ℝ) else 0) =
          L.eval (A (Fin.last (s + 1))) x y :=
        (Finset.sum_eq_single (Fin.last (s + 1)) (fun i _ hi ↦ by
          rw [ite_eq_right_iff.mpr fun hv ↦ absurd (Fin.ext (by simpa using hv)) hi, mul_zero])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)).trans (by simp)
      have h2 : (∑ i : Fin (s + 2), L.backwardDarbouxOp (A i) x y *
          if i.val + 1 = s + 1 then (1 : ℝ) else 0) = A' (Fin.last s) x y :=
        (Finset.sum_eq_single (Fin.last s).castSucc (fun i _ hi ↦ by
          rw [ite_eq_right_iff.mpr fun hv ↦ absurd (Fin.ext (by simp; omega)) hi, mul_zero])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)).trans (by simp [A'])
      rw [h1, h2, hAtop] at hc; intro h0; rw [h0, add_zero] at hc
      exact hAs x y ((mul_eq_zero.mp hc).resolve_left (hk0 x y))
    intro x y; rw [← L.laplaceBackward_laplaceSeriesNeg s]
    exact ih L.laplaceBackward hL1 A'
      (fun i ↦ isSmooth2_backwardDarbouxOp hL (hA i.castSucc)) hA's hA'sol hk1 x y

private lemma sol_A_of_expansion {r s : ℕ} {L : ContinuousHyperbolicOp}
    {A : Fin (s + 1) → ℝ → ℝ → ℝ} {B : Fin (r + 1) → ℝ → ℝ → ℝ}
    (hsol : ∀ X Y : ℝ → ℝ, IsSmooth1 X → IsSmooth1 Y →
      L.IsSolution (continuousDarbouxExpansion A B X Y)) (X : ℝ → ℝ) (hX : IsSmooth1 X) :
    L.IsSolution (fun x y ↦ ∑ i : Fin (s + 1), A i x y * deriv^[i.val] X x) := by
  rw [show (fun x y ↦ ∑ i : Fin (s + 1), A i x y * deriv^[i.val] X x) =
      continuousDarbouxExpansion A B X 0 from
    funext fun x ↦ funext fun y ↦ by rw [continuousDarbouxExpansion_def]; simp [iterDeriv_zero]]
  exact hsol X 0 hX contDiff_const

private lemma sol_B_of_expansion {r s : ℕ} {L : ContinuousHyperbolicOp}
    {A : Fin (s + 1) → ℝ → ℝ → ℝ} {B : Fin (r + 1) → ℝ → ℝ → ℝ}
    (hsol : ∀ X Y : ℝ → ℝ, IsSmooth1 X → IsSmooth1 Y →
      L.IsSolution (continuousDarbouxExpansion A B X Y)) (Y : ℝ → ℝ) (hY : IsSmooth1 Y) :
    L.IsSolution (fun x y ↦ ∑ j : Fin (r + 1), B j x y * deriv^[j.val] Y y) := by
  rw [show (fun x y ↦ ∑ j : Fin (r + 1), B j x y * deriv^[j.val] Y y) =
      continuousDarbouxExpansion A B 0 Y from
    funext fun x ↦ funext fun y ↦ by rw [continuousDarbouxExpansion_def]; simp [iterDeriv_zero]]
  exact hsol 0 Y contDiff_const hY

/-- **Theorem 2 (minimal-order exact converse)**: if `continuousDarbouxExpansion A B X Y` solves
$\mathcal{L}_0 \psi = 0$ for all smooth $X, Y$, with $A_s \ne 0$, $B_r \ne 0$, and $h_j \ne 0$
for $j < r$, $k_{-i} \ne 0$ for $i < s$, then $h_r = 0$ and $k_{-s} = 0$ identically. -/
theorem theorem2_converse_exact (r s : ℕ) (L₀ : ContinuousHyperbolicOp) (hL₀ : L₀.IsSmooth)
    (A : Fin (s + 1) → ℝ → ℝ → ℝ) (B : Fin (r + 1) → ℝ → ℝ → ℝ)
    (hA : ∀ i, IsSmooth2 (A i)) (hB : ∀ j, IsSmooth2 (B j))
    (hAs : ∀ x y, A (Fin.last s) x y ≠ 0) (hBr : ∀ x y, B (Fin.last r) x y ≠ 0)
    (hh_nz : ∀ j < r, ∀ x y, (L₀.laplaceSeriesPos j).hInv x y ≠ 0)
    (hk_nz : ∀ i < s, ∀ x y, (L₀.laplaceSeriesNeg i).kInv x y ≠ 0)
    (hsol : ∀ X Y : ℝ → ℝ, IsSmooth1 X → IsSmooth1 Y →
      L₀.IsSolution (continuousDarbouxExpansion A B X Y)) :
    (∀ x y, (L₀.laplaceSeriesPos r).hInv x y = 0) ∧
      (∀ x y, (L₀.laplaceSeriesNeg s).kInv x y = 0) :=
  ⟨expansionY_converse_aux r L₀ hL₀ B hB hBr (sol_B_of_expansion hsol) hh_nz,
   expansionX_converse_aux s L₀ hL₀ A hA hAs (sol_A_of_expansion hsol) hk_nz⟩

/-- **Theorem 2 (general converse)**: if `continuousDarbouxExpansion A B X Y` solves
$\mathcal{L}_0 \psi = 0$ for all smooth $X, Y$ (with nonvanishing top coefficients $A_s, B_r$ and
the nowhere-vanishing/identically-zero dichotomy on each Laplace invariant), then the Laplace
series terminates at some orders $p \le r$ and $q \le s$ with $h_p = k_{-q} = 0$. -/
theorem theorem2_converse (r s : ℕ) (L₀ : ContinuousHyperbolicOp) (hL₀ : L₀.IsSmooth)
    (A : Fin (s + 1) → ℝ → ℝ → ℝ) (B : Fin (r + 1) → ℝ → ℝ → ℝ)
    (hA : ∀ i, IsSmooth2 (A i)) (hB : ∀ j, IsSmooth2 (B j))
    (hAs : ∀ x y, A (Fin.last s) x y ≠ 0) (hBr : ∀ x y, B (Fin.last r) x y ≠ 0)
    (hh_dich : ∀ j < r, (∀ x y, (L₀.laplaceSeriesPos j).hInv x y = 0) ∨
      (∀ x y, (L₀.laplaceSeriesPos j).hInv x y ≠ 0))
    (hk_dich : ∀ i < s, (∀ x y, (L₀.laplaceSeriesNeg i).kInv x y = 0) ∨
      (∀ x y, (L₀.laplaceSeriesNeg i).kInv x y ≠ 0))
    (hsol : ∀ X Y : ℝ → ℝ, IsSmooth1 X → IsSmooth1 Y →
      L₀.IsSolution (continuousDarbouxExpansion A B X Y)) :
    ∃ p ≤ r, ∃ q ≤ s,
      (∀ j < p, ∀ x y, (L₀.laplaceSeriesPos j).hInv x y ≠ 0) ∧
      (∀ x y, (L₀.laplaceSeriesPos p).hInv x y = 0) ∧
      (∀ i < q, ∀ x y, (L₀.laplaceSeriesNeg i).kInv x y ≠ 0) ∧
      (∀ x y, (L₀.laplaceSeriesNeg q).kInv x y = 0) := by
  classical
  have hP : ∃ p ≤ r, (∀ j < p, ∀ x y, (L₀.laplaceSeriesPos j).hInv x y ≠ 0) ∧
      (∀ x y, (L₀.laplaceSeriesPos p).hInv x y = 0) := by
    by_cases hex : ∃ j < r, ∀ x y, (L₀.laplaceSeriesPos j).hInv x y = 0
    · exact ⟨Nat.find hex, Nat.le_of_lt (Nat.find_spec hex).1, fun j hj ↦
        (hh_dich j (lt_trans hj (Nat.find_spec hex).1)).resolve_left fun h0 ↦
          Nat.find_min hex hj ⟨lt_trans hj (Nat.find_spec hex).1, h0⟩, (Nat.find_spec hex).2⟩
    · have hnz : ∀ j < r, ∀ x y, (L₀.laplaceSeriesPos j).hInv x y ≠ 0 := fun j hj ↦
        (hh_dich j hj).resolve_left fun h0 ↦ hex ⟨j, hj, h0⟩
      exact ⟨r, le_rfl, hnz,
        expansionY_converse_aux r L₀ hL₀ B hB hBr (sol_B_of_expansion hsol) hnz⟩
  have hQ : ∃ q ≤ s, (∀ i < q, ∀ x y, (L₀.laplaceSeriesNeg i).kInv x y ≠ 0) ∧
      (∀ x y, (L₀.laplaceSeriesNeg q).kInv x y = 0) := by
    by_cases hex : ∃ i < s, ∀ x y, (L₀.laplaceSeriesNeg i).kInv x y = 0
    · exact ⟨Nat.find hex, Nat.le_of_lt (Nat.find_spec hex).1, fun i hi ↦
        (hk_dich i (lt_trans hi (Nat.find_spec hex).1)).resolve_left fun h0 ↦
          Nat.find_min hex hi ⟨lt_trans hi (Nat.find_spec hex).1, h0⟩, (Nat.find_spec hex).2⟩
    · have hnz : ∀ i < s, ∀ x y, (L₀.laplaceSeriesNeg i).kInv x y ≠ 0 := fun i hi ↦
        (hk_dich i hi).resolve_left fun h0 ↦ hex ⟨i, hi, h0⟩
      exact ⟨s, le_rfl, hnz,
        expansionX_converse_aux s L₀ hL₀ A hA hAs (sol_A_of_expansion hsol) hnz⟩
  obtain ⟨p, hp, hp1, hp2⟩ := hP; obtain ⟨q, hq, hq1, hq2⟩ := hQ
  exact ⟨p, hp, q, hq, hp1, hp2, hq1, hq2⟩

/-! ### Section 3: Theorem 3 (Continuous Darboux Wronskian Determinant Formula) -/

/-- Wronskian matrix $(\xi_k^{(i)}(x))_{k, i \in \text{Fin } N}$ of a family of $N$ single-variable
functions. -/
noncomputable def wronskianMatrix (N : ℕ) (ξ : Fin N → ℝ → ℝ) (x : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k i ↦ deriv^[i.val] (ξ k) x

/-- Explicit continuous hyperbolic operator $\mathcal{L}_0 = \partial_x \partial_y +
a_0 \partial_x + b_0 \partial_y + c_0$ associated via Remark 3 to a Darboux expansion with
coefficients $A_0, \dots, A_s$ and $B_0, \dots, B_r$: $a_0 = -\partial_y A_s / A_s$,
$b_0 = -\partial_x B_r / B_r$, and
$c_0 = -(\partial_x \partial_y B_0 + a_0 \partial_x B_0 + b_0 \partial_y B_0) / B_0$. -/
noncomputable def darbouxTerminalOp (r s : ℕ) (A : Fin (s + 1) → ℝ → ℝ → ℝ)
    (B : Fin (r + 1) → ℝ → ℝ → ℝ) : ContinuousHyperbolicOp where
  a x y := -partialY (A (Fin.last s)) x y / A (Fin.last s) x y
  b x y := -partialX (B (Fin.last r)) x y / B (Fin.last r) x y
  c x y := -(partialXY (B 0) x y +
    (-partialY (A (Fin.last s)) x y / A (Fin.last s) x y) * partialX (B 0) x y +
    (-partialX (B (Fin.last r)) x y / B (Fin.last r) x y) * partialY (B 0) x y) / B 0 x y

private noncomputable def forwardStepCoeffsX (L : ContinuousHyperbolicOp) (m : ℕ)
    (C : Fin (m + 1) → ℝ → ℝ → ℝ) (k : Fin (m + 2)) : ℝ → ℝ → ℝ := fun x y ↦
  (if h1 : k.val < m + 1 then L.forwardDarbouxOp (C ⟨k.val, h1⟩) x y else 0) +
  (if h2 : 0 < k.val then C ⟨k.val - 1, by omega⟩ x y else 0)

private lemma forwardStepCoeffsX_isSmooth (L : ContinuousHyperbolicOp) (m : ℕ)
    (C : Fin (m + 1) → ℝ → ℝ → ℝ) (hL : L.IsSmooth) (hC : ∀ i, IsSmooth2 (C i)) :
    ∀ k : Fin (m + 2), IsSmooth2 (forwardStepCoeffsX L m C k) := by
  intro k
  have h1 : IsSmooth2 (if h1 : k.val < m + 1 then L.forwardDarbouxOp (C ⟨k.val, h1⟩)
      else fun _ _ ↦ 0) := by
    split_ifs
    · exact isSmooth2_forwardDarbouxOp hL (hC _)
    · exact contDiff_const
  have h2 : IsSmooth2 (if h2 : 0 < k.val then C ⟨k.val - 1, by omega⟩ else fun _ _ ↦ 0) := by
    split_ifs
    · exact hC _
    · exact contDiff_const
  rw [isSmooth2_iff]; convert h1.add h2 using 1; ext ⟨x, y⟩
  dsimp only [Function.uncurry, forwardStepCoeffsX]; split_ifs <;> ring

private lemma forwardDarbouxOp_expansionX (L : ContinuousHyperbolicOp) (m : ℕ)
    (C : Fin (m + 1) → ℝ → ℝ → ℝ) (hC : ∀ i, IsSmooth2 (C i)) (X : ℝ → ℝ) (hX : IsSmooth1 X)
    (x y : ℝ) :
    L.forwardDarbouxOp (fun x' y' ↦ ∑ i : Fin (m + 1), C i x' y' * deriv^[i.val] X x') x y =
      ∑ k : Fin (m + 2), forwardStepCoeffsX L m C k x y * deriv^[k.val] X x := by
  have hd : partialX (fun x' y' ↦ ∑ i : Fin (m + 1), C i x' y' * deriv^[i.val] X x') x y =
      ∑ i : Fin (m + 1), (partialX (C i) x y * deriv^[i.val] X x +
        C i x y * deriv^[i.val + 1] X x) :=
    (HasDerivAt.fun_sum fun i _ ↦ (diffX_of_smooth (hC i) x y).hasDerivAt.mul
      (hasDerivAt_iterDeriv hX i.val x)).deriv
  rw [ContinuousHyperbolicOp.forwardDarbouxOp_def, hd, Finset.mul_sum, Finset.sum_add_distrib,
    add_right_comm, ← Finset.sum_add_distrib]
  have hL1 : (∑ i : Fin (m + 1), (partialX (C i) x y * deriv^[i.val] X x +
      L.b x y * (C i x y * deriv^[i.val] X x))) =
      ∑ i : Fin (m + 1), L.forwardDarbouxOp (C i) x y * deriv^[i.val] X x :=
    Finset.sum_congr rfl fun i _ ↦ by rw [ContinuousHyperbolicOp.forwardDarbouxOp_def]; ring
  rw [hL1]
  have hR1 : (∑ k : Fin (m + 2), (if h1 : k.val < m + 1 then
      L.forwardDarbouxOp (C ⟨k.val, h1⟩) x y else 0) * deriv^[k.val] X x) =
      ∑ i : Fin (m + 1), L.forwardDarbouxOp (C i) x y * deriv^[i.val] X x := by
    rw [Fin.sum_univ_castSucc, dite_eq_right_iff.mpr (fun h ↦ by simp at h), zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
  have hR2 : (∑ k : Fin (m + 2), (if h2 : 0 < k.val then C ⟨k.val - 1, by omega⟩ x y else 0) *
      deriv^[k.val] X x) = ∑ i : Fin (m + 1), C i x y * deriv^[i.val + 1] X x := by
    rw [Fin.sum_univ_succ]; simp
  symm; rw [← hR1, ← hR2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by change (_ + _) * _ = _; rw [add_mul]

private noncomputable def cascadePosCoeffsX (L : ContinuousHyperbolicOp) (s : ℕ) :
    ∀ r : ℕ, (Fin (s + 1) → ℝ → ℝ → ℝ) → Fin (s + r + 1) → ℝ → ℝ → ℝ
  | 0, A => A
  | r + 1, A => forwardStepCoeffsX (L.laplaceSeriesPos r) (s + r) (cascadePosCoeffsX L s r A)

private lemma cascadePosCoeffsX_isSmooth (L : ContinuousHyperbolicOp) (s : ℕ)
    (A : Fin (s + 1) → ℝ → ℝ → ℝ) (hL : L.IsSmooth) (hA : ∀ i, IsSmooth2 (A i)) :
    ∀ r, (∀ j < r, ∀ x y, (L.laplaceSeriesPos j).hInv x y ≠ 0) →
      ∀ k : Fin (s + r + 1), IsSmooth2 (cascadePosCoeffsX L s r A k)
  | 0, _ => hA
  | r + 1, hh => forwardStepCoeffsX_isSmooth (L.laplaceSeriesPos r) (s + r) _
      (laplaceSeriesPos_isSmooth L hL r fun j hj ↦ hh j (Nat.lt_succ_of_lt hj))
      (cascadePosCoeffsX_isSmooth L s A hL hA r fun j hj ↦ hh j (Nat.lt_succ_of_lt hj))

private lemma cascadePosCoeffsX_last (L : ContinuousHyperbolicOp) (s : ℕ)
    (A : Fin (s + 1) → ℝ → ℝ → ℝ) :
    ∀ r, cascadePosCoeffsX L s r A (Fin.last (s + r)) = A (Fin.last s)
  | 0 => rfl
  | r + 1 => by
    ext x y
    change (if h1 : s + (r + 1) < s + r + 1 then _ else 0) +
      (if h2 : 0 < s + (r + 1) then
        cascadePosCoeffsX L s r A ⟨s + (r + 1) - 1, by omega⟩ x y else 0) = A (Fin.last s) x y
    simp only [show ¬(s + (r + 1) < s + r + 1) by omega, ↓reduceDIte,
      show 0 < s + (r + 1) by omega, zero_add]
    exact congrFun (congrFun (cascadePosCoeffsX_last L s A r) x) y

private lemma contCascadePos_expansionX (L : ContinuousHyperbolicOp) (s : ℕ)
    (A : Fin (s + 1) → ℝ → ℝ → ℝ) (hL : L.IsSmooth) (hA : ∀ i, IsSmooth2 (A i))
    (X : ℝ → ℝ) (hX : IsSmooth1 X) :
    ∀ r, (∀ j < r, ∀ x y, (L.laplaceSeriesPos j).hInv x y ≠ 0) →
      contCascadePos L r (fun x' y' ↦ ∑ i : Fin (s + 1), A i x' y' * deriv^[i.val] X x') =
        fun x y ↦ ∑ k : Fin (s + r + 1), cascadePosCoeffsX L s r A k x y * deriv^[k.val] X x
  | 0, _ => rfl
  | r + 1, hh => by
    have hh1 : ∀ j < r, ∀ x y, (L.laplaceSeriesPos j).hInv x y ≠ 0 :=
      fun j hj ↦ hh j (Nat.lt_succ_of_lt hj)
    rw [contCascadePos_succ_right, contCascadePos_expansionX L s A hL hA X hX r hh1]
    exact funext fun x ↦ funext fun y ↦ forwardDarbouxOp_expansionX (L.laplaceSeriesPos r) (s + r)
      (cascadePosCoeffsX L s r A) (cascadePosCoeffsX_isSmooth L s A hL hA r hh1) X hX x y

private lemma contCascadePos_expansionY_eq (r : ℕ) (L : ContinuousHyperbolicOp) (hL : L.IsSmooth)
    (B : Fin (r + 1) → ℝ → ℝ → ℝ) (hB : ∀ j, IsSmooth2 (B j))
    (hBr : ∀ x y, B (Fin.last r) x y ≠ 0)
    (hsol : ∀ Y : ℝ → ℝ, IsSmooth1 Y →
      L.IsSolution (fun x y ↦ ∑ j : Fin (r + 1), B j x y * deriv^[j.val] Y y))
    (hh : ∀ j < r, ∀ x y, (L.laplaceSeriesPos j).hInv x y ≠ 0) :
    ∃ bTop : ℝ → ℝ → ℝ, IsSmooth2 bTop ∧ (∀ x y, bTop x y ≠ 0) ∧
      ∀ Y : ℝ → ℝ, IsSmooth1 Y →
        contCascadePos L r (fun x y ↦ ∑ j : Fin (r + 1), B j x y * deriv^[j.val] Y y) =
          fun x y ↦ bTop x y * Y y := by
  induction r generalizing L with
  | zero => exact ⟨B 0, hB 0, hBr, fun Y _ ↦ by ext x y; simp [contCascadePos_zero]⟩
  | succ r ih =>
    have hh0 := hh 0 (Nat.zero_lt_succ r)
    obtain ⟨hB'S, hB'r, hB'eq, hB'sol⟩ := expansionY_step r L hL B hB hBr hh0 hsol
    obtain ⟨bTop, hbS, hb0, hbeq⟩ := ih L.laplaceForward (laplaceForward_isSmooth hL hh0) _
      hB'S hB'r hB'sol
      (fun j hj x y ↦ by rw [L.laplaceForward_laplaceSeriesPos j]; exact hh (j + 1) (by omega) x y)
    exact ⟨bTop, hbS, hb0, fun Y hY ↦ by rw [contCascadePos_succ, hB'eq Y hY, hbeq Y hY]⟩

private lemma contCascadePos_expansionY_factor (r : ℕ) (L₀ : ContinuousHyperbolicOp)
    (hL₀ : L₀.IsSmooth) (B : Fin (r + 1) → ℝ → ℝ → ℝ) (hB : ∀ j, IsSmooth2 (B j))
    (hBr : ∀ x y, B (Fin.last r) x y ≠ 0)
    (hsol : ∀ Y : ℝ → ℝ, IsSmooth1 Y →
      L₀.IsSolution (fun x y ↦ ∑ j : Fin (r + 1), B j x y * deriv^[j.val] Y y))
    (hh_nz : ∀ j < r, ∀ x y, (L₀.laplaceSeriesPos j).hInv x y ≠ 0) :
    ∃ b0 : ℝ → ℝ, IsSmooth1 b0 ∧ (∀ y, b0 y ≠ 0) ∧ ∀ Y : ℝ → ℝ, IsSmooth1 Y →
      contCascadePos L₀ r (fun x y ↦ ∑ j : Fin (r + 1), B j x y * deriv^[j.val] Y y) =
        fun x y ↦ (b0 y * Y y) * Real.exp (-antiDerivX (L₀.laplaceSeriesPos r).b x y) := by
  obtain ⟨bTop, hbS, hb0, hbeq⟩ := contCascadePos_expansionY_eq r L₀ hL₀ B hB hBr hsol hh_nz
  let Lr := L₀.laplaceSeriesPos r
  have hLr := laplaceSeriesPos_isSmooth L₀ hL₀ r hh_nz
  have hD0 : ∀ x y, Lr.forwardDarbouxOp bTop x y = 0 := fun x y ↦ by
    have hY : IsSmooth1 (fun t ↦ t - y) := contDiff_id.sub contDiff_const
    have hs : Lr.eval (fun x' y' ↦ bTop x' y' * (y' - y)) x y = 0 := by
      rw [← hbeq _ hY]; exact isSolution_contCascadePos r L₀ _ hL₀
        (isSmooth2_sum Finset.univ fun j _ ↦
          isSmooth2_mul (hB j) (isSmooth2_comp_snd (isSmooth1_iteratedDeriv hY j.val)))
        (hsol _ hY) hh_nz x y
    have hpy : (fun x' ↦ partialY (fun x'' y' ↦ bTop x'' y' * (y' - y)) x' y) =
        fun x' ↦ bTop x' y :=
      funext fun x' ↦ by
        rw [partialY_def]
        exact (((diffY_of_smooth hbS x' y).hasDerivAt.mul
          ((hasDerivAt_id y).sub_const y)).deriv).trans (by simp)
    have hpxy : partialXY (fun x' y' ↦ bTop x' y' * (y' - y)) x y = partialX bTop x y := by
      rw [partialXY_def]
      change deriv (fun x' ↦ partialY (fun x'' y' ↦ bTop x'' y' * (y' - y)) x' y) x = _
      rw [hpy]; rfl
    have hpx : partialX (fun x' y' ↦ bTop x' y' * (y' - y)) x y = 0 := by
      change deriv (fun x' ↦ bTop x' y * (y - y)) x = 0
      rw [show (fun x' ↦ bTop x' y * (y - y)) = fun _ ↦ 0 from funext fun _ ↦ by ring, deriv_const]
    rw [ContinuousHyperbolicOp.eval_def, hpxy, hpx, congr_fun hpy x] at hs
    rw [ContinuousHyperbolicOp.forwardDarbouxOp_def]; linear_combination hs
  refine ⟨fun y ↦ bTop 0 y, isSmooth2_sliceY hbS 0, fun y ↦ hb0 0 y, fun Y hY ↦ ?_⟩
  ext x y; rw [congrFun (congrFun (hbeq Y hY) x) y,
    exp_antiDerivX_mul_eq_zero hLr.2.1 hbS hD0 x y]; ring

private lemma isSmooth2_continuousDarbouxMatrix00 {r s : ℕ} {ξ η : Fin (r + s + 1) → ℝ → ℝ}
    (hξ : ∀ k, IsSmooth1 (ξ k)) (hη : ∀ k, IsSmooth1 (η k)) (i j : Fin (r + s + 2)) :
    IsSmooth2 (fun x y ↦ continuousDarbouxMatrix r s ξ η 0 0 x y i j) := by
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · rw [isSmooth2_iff, show Function.uncurry (fun x y ↦
        continuousDarbouxMatrix r s ξ η 0 0 x y 0 j) = fun _ : ℝ × ℝ ↦ (0 : ℝ) from
      funext fun ⟨x, y⟩ ↦ by
        dsimp only [Function.uncurry]; rw [continuousDarbouxMatrix_zero, continuousDarbouxRow_def]
        simp [iterDeriv_zero]]
    exact contDiff_const
  · rw [isSmooth2_iff, show Function.uncurry (fun x y ↦
        continuousDarbouxMatrix r s ξ η 0 0 x y k.succ j) = fun p : ℝ × ℝ ↦
        if j.val < s + 1 then deriv^[j.val] (ξ k) p.1
        else deriv^[j.val - (s + 1)] (η k) p.2 from
      funext fun ⟨x, y⟩ ↦ by
        dsimp only [Function.uncurry]; rw [continuousDarbouxMatrix_succ, continuousDarbouxRow_def]]
    split_ifs
    · exact (isSmooth1_iteratedDeriv (hξ k) _).comp contDiff_fst
    · exact (isSmooth1_iteratedDeriv (hη k) _).comp contDiff_snd

private lemma contCascadePos_add (r : ℕ) (L : ContinuousHyperbolicOp) (f g : ℝ → ℝ → ℝ)
    (hL : L.IsSmooth) (hf : IsSmooth2 f) (hg : IsSmooth2 g)
    (hh : ∀ j < r, ∀ x y, (L.laplaceSeriesPos j).hInv x y ≠ 0) :
    contCascadePos L r (fun x y ↦ f x y + g x y) =
      fun x y ↦ contCascadePos L r f x y + contCascadePos L r g x y := by
  induction r generalizing L f g with
  | zero => rfl
  | succ r ih =>
    have hh0 := hh 0 (Nat.zero_lt_succ r)
    rw [contCascadePos_succ, contCascadePos_succ, contCascadePos_succ]
    rw [show L.forwardDarbouxOp (fun x y ↦ f x y + g x y) =
        fun x y ↦ L.forwardDarbouxOp f x y + L.forwardDarbouxOp g x y from
      funext fun x ↦ funext fun y ↦ by
        rw [ContinuousHyperbolicOp.forwardDarbouxOp_def,
          ContinuousHyperbolicOp.forwardDarbouxOp_def, ContinuousHyperbolicOp.forwardDarbouxOp_def,
          partialX_add (diffX_of_smooth hf x y) (diffX_of_smooth hg x y)]; ring]
    exact ih L.laplaceForward (L.forwardDarbouxOp f) (L.forwardDarbouxOp g)
      (laplaceForward_isSmooth hL hh0) (isSmooth2_forwardDarbouxOp hL hf)
      (isSmooth2_forwardDarbouxOp hL hg)
      fun j hj x y ↦ by rw [L.laplaceForward_laplaceSeriesPos j]; exact hh (j + 1) (by omega) x y

private lemma cascadePos_topODE (r s : ℕ) (L₀ : ContinuousHyperbolicOp) (hL₀ : L₀.IsSmooth)
    (A : Fin (s + 1) → ℝ → ℝ → ℝ) (hAS : ∀ i, IsSmooth2 (A i))
    (hAs : ∀ x y, A (Fin.last s) x y ≠ 0)
    (hh_nz : ∀ j < r, ∀ x y, (L₀.laplaceSeriesPos j).hInv x y ≠ 0) :
    ∃ c : Fin ((r + s) + 2) → ℝ → ℝ, (∀ m, IsSmooth1 (c m)) ∧
      (∀ x, c (Fin.last (r + s + 1)) x ≠ 0) ∧
      (∀ X : ℝ → ℝ, IsSmooth1 X → ∀ t,
        (L₀.laplaceSeriesPos r).forwardDarbouxOp
          (contCascadePos L₀ r (fun x y ↦ ∑ i : Fin (s + 1), A i x y * deriv^[i.val] X x)) t 0 =
        ∑ m : Fin ((r + s) + 2), c m t * deriv^[m.val] X t) := by
  let Lr := L₀.laplaceSeriesPos r; have hLr := laplaceSeriesPos_isSmooth L₀ hL₀ r hh_nz
  let C := forwardStepCoeffsX Lr (s + r) (cascadePosCoeffsX L₀ s r A)
  have hCS := forwardStepCoeffsX_isSmooth Lr (s + r) _ hLr
    (cascadePosCoeffsX_isSmooth L₀ s A hL₀ hAS r hh_nz)
  refine ⟨fun m x ↦ C ⟨m.val, by omega⟩ x 0, fun m ↦ isSmooth2_sliceX (hCS _) 0,
    fun x ↦ ?_, fun X hX t ↦ ?_⟩
  · have h1 : (⟨(Fin.last (r + s + 1)).val, by omega⟩ : Fin (s + r + 2)) = Fin.last (s + r + 1) :=
      Fin.ext (by simp; omega)
    have h2 : C (Fin.last (s + r + 1)) x 0 = A (Fin.last s) x 0 := by
      simp only [C, forwardStepCoeffsX, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
        Nat.zero_lt_succ, zero_add]
      exact congrFun (congrFun (cascadePosCoeffsX_last L₀ s A r) x) 0
    change C ⟨(Fin.last (r + s + 1)).val, _⟩ x 0 ≠ 0; rw [h1, h2]; exact hAs x 0
  · rw [contCascadePos_expansionX L₀ s A hL₀ hAS X hX r hh_nz,
      forwardDarbouxOp_expansionX Lr (s + r) _
        (cascadePosCoeffsX_isSmooth L₀ s A hL₀ hAS r hh_nz) X hX t 0]
    exact Finset.sum_bij (fun m _ ↦ ⟨m.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun m _ ↦ ⟨⟨m.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)

private lemma contCascadePos_eq_zero_slice_mul_exp {r : ℕ} {L₀ : ContinuousHyperbolicOp}
    (hL₀ : L₀.IsSmooth) (hh_nz : ∀ j < r, ∀ x y, (L₀.laplaceSeriesPos j).hInv x y ≠ 0)
    (hh_term : ∀ x y, (L₀.laplaceSeriesPos r).hInv x y = 0)
    {ψ : ℝ → ℝ → ℝ} (hψS : IsSmooth2 ψ) (hψsol : L₀.IsSolution ψ)
    (hDx0 : ∀ t, (L₀.laplaceSeriesPos r).forwardDarbouxOp (contCascadePos L₀ r ψ) t 0 = 0) :
    contCascadePos L₀ r ψ = fun x y ↦
      contCascadePos L₀ r ψ 0 y * Real.exp (-antiDerivX (L₀.laplaceSeriesPos r).b x y) := by
  let Lr := L₀.laplaceSeriesPos r; have hLr := laplaceSeriesPos_isSmooth L₀ hL₀ r hh_nz
  ext x y; conv_lhs => rw [factorizedSolH_eq_canonical hLr hh_term
    (isSmooth2_contCascadePos r L₀ ψ hL₀ hψS hh_nz)
    (isSolution_contCascadePos r L₀ ψ hL₀ hψS hψsol hh_nz)]
  have hI0 : antiDerivX (fun t τ ↦ Lr.forwardDarbouxOp (contCascadePos L₀ r ψ) t 0 *
      Real.exp (antiDerivX Lr.b t τ - antiDerivY Lr.a t τ)) x y = 0 := by
    rw [antiDerivX_def]; dsimp only [Lr]; simp_rw [hDx0, zero_mul]
    exact intervalIntegral.integral_zero
  rw [factorizedSolH_def, hI0, zero_add]

/-- **Theorem 3 (forward direction)**: if $\mathcal{L}_0$ has a finite Laplace series with
$h_r = k_{-s} = 0$ (and $h_j \ne 0$ for $j < r$, $k_{-i} \ne 0$ for $i < s$), then there exist
smooth seed families $\xi_1, \dots, \xi_{r+s+1}(x)$ (with everywhere nonvanishing Wronskian
determinant) and $\eta_1, \dots, \eta_{r+s+1}(y)$ together with smooth Darboux expansion
coefficients $A_0, \dots, A_s$ and $B_0, \dots, B_r$ ($A_s, B_r \ne 0$) such that:
1. `continuousDarbouxExpansion A B X Y` gives the general smooth solution of
   $\mathcal{L}_0\psi = 0$;
2. each seed pair $(\xi_k, \eta_k)$ annihilates the expansion;
3. the cleared-denominator Darboux determinant identity holds globally on $\mathbb{R}^2$, and
   wherever the seed cofactor is nonvanishing
   $\psi = \text{continuousDarbouxSol } r\ s\ \omega\ \xi\ \eta\ X\ Y$ gives the general smooth
   solution of $\mathcal{L}_0\psi = 0$. -/
theorem theorem3_forward (r s : ℕ) (L₀ : ContinuousHyperbolicOp) (hL₀ : L₀.IsSmooth)
    (hh_nz : ∀ j < r, ∀ x y, (L₀.laplaceSeriesPos j).hInv x y ≠ 0)
    (hh_term : ∀ x y, (L₀.laplaceSeriesPos r).hInv x y = 0)
    (hk_nz : ∀ i < s, ∀ x y, (L₀.laplaceSeriesNeg i).kInv x y ≠ 0)
    (hk_term : ∀ x y, (L₀.laplaceSeriesNeg s).kInv x y = 0) :
    ∃ (ξ η : Fin (r + s + 1) → ℝ → ℝ)
      (A : Fin (s + 1) → ℝ → ℝ → ℝ) (B : Fin (r + 1) → ℝ → ℝ → ℝ),
      (∀ k, IsSmooth1 (ξ k)) ∧ (∀ k, IsSmooth1 (η k)) ∧
      (∀ x, (wronskianMatrix (r + s + 1) ξ x).det ≠ 0) ∧
      (∀ i, IsSmooth2 (A i)) ∧ (∀ j, IsSmooth2 (B j)) ∧
      (∀ x y, A (Fin.last s) x y ≠ 0) ∧ (∀ x y, B (Fin.last r) x y ≠ 0) ∧
      (∀ X Y : ℝ → ℝ, IsSmooth1 X → IsSmooth1 Y →
        L₀.IsSolution (continuousDarbouxExpansion A B X Y)) ∧
      (∀ ψ : ℝ → ℝ → ℝ, IsSmooth2 ψ → L₀.IsSolution ψ →
        ∃ X Y : ℝ → ℝ, IsSmooth1 X ∧ IsSmooth1 Y ∧ ψ = continuousDarbouxExpansion A B X Y) ∧
      (∀ k : Fin (r + s + 1), ∀ x y, continuousDarbouxExpansion A B (ξ k) (η k) x y = 0) ∧
      (∀ X Y : ℝ → ℝ, ∀ x y : ℝ,
        (continuousDarbouxMatrix r s ξ η 0 0 x y).adjugate
            (darbouxColY r s (Fin.last r)) 0 * continuousDarbouxExpansion A B X Y x y =
          B (Fin.last r) x y * (continuousDarbouxMatrix r s ξ η X Y x y).det) ∧
      ((∀ x y, (continuousDarbouxMatrix r s ξ η 0 0 x y).adjugate
          (darbouxColY r s (Fin.last r)) 0 ≠ 0) →
        let ω : ℝ → ℝ → ℝ := fun x y ↦ B (Fin.last r) x y /
          (continuousDarbouxMatrix r s ξ η 0 0 x y).adjugate (darbouxColY r s (Fin.last r)) 0
        IsSmooth2 ω ∧ (∀ x y, ω x y ≠ 0) ∧
        (∀ X Y : ℝ → ℝ, IsSmooth1 X → IsSmooth1 Y →
          L₀.IsSolution (continuousDarbouxSol r s ω ξ η X Y)) ∧
        (∀ ψ : ℝ → ℝ → ℝ, IsSmooth2 ψ → L₀.IsSolution ψ →
          ∃ X Y : ℝ → ℝ, IsSmooth1 X ∧ IsSmooth1 Y ∧
            ψ = continuousDarbouxSol r s ω ξ η X Y)) := by
  obtain ⟨A, B, hAS, hBS, hAs, hBr, hsolAB, hgenAB⟩ :=
    theorem2_forward r s L₀ hL₀ hh_nz hh_term hk_nz hk_term
  obtain ⟨c, hcS, hc_top, htopODE⟩ := cascadePos_topODE r s L₀ hL₀ A hAS hAs hh_nz
  obtain ⟨ξ, hξS, hξode, hξdet⟩ := nthOrderODE_fundamentalSystem (r + s) c hcS hc_top
  obtain ⟨b0, hb0S, hb0_nz, hBfac⟩ :=
    contCascadePos_expansionY_factor r L₀ hL₀ B hBS hBr (sol_B_of_expansion hsolAB) hh_nz
  let ψA : (ℝ → ℝ) → ℝ → ℝ → ℝ := fun X x y ↦ ∑ i : Fin (s + 1), A i x y * deriv^[i.val] X x
  have hψAS : ∀ X, IsSmooth1 X → IsSmooth2 (ψA X) := fun X hX ↦
    ContDiff.sum fun i _ ↦ (hAS i).mul ((isSmooth1_iteratedDeriv hX i.val).comp contDiff_fst)
  let η : Fin (r + s + 1) → ℝ → ℝ := fun k y ↦ -(contCascadePos L₀ r (ψA (ξ k)) 0 y / b0 y)
  have hηS : ∀ k, IsSmooth1 (η k) := fun k ↦
    ((isSmooth2_sliceY (isSmooth2_contCascadePos r L₀ _ hL₀ (hψAS _ (hξS k)) hh_nz) 0).div
      hb0S hb0_nz).neg
  have hseeds : ∀ k : Fin (r + s + 1), ∀ x y,
      continuousDarbouxExpansion A B (ξ k) (η k) x y = 0 := by
    intro k x y
    have hφ_eq := contCascadePos_eq_zero_slice_mul_exp hL₀ hh_nz hh_term
      (hψAS _ (hξS k)) (sol_A_of_expansion hsolAB (ξ k) (hξS k))
      fun t ↦ by rw [htopODE (ξ k) (hξS k) t, hξode k t]
    let ψB_k : ℝ → ℝ → ℝ := fun x'' y'' ↦ ∑ j : Fin (r + 1), B j x'' y'' * deriv^[j.val] (η k) y''
    have hψBS : IsSmooth2 ψB_k := ContDiff.sum fun j _ ↦
      (hBS j).mul ((isSmooth1_iteratedDeriv (hηS k) j.val).comp contDiff_snd)
    have hexp_eq : continuousDarbouxExpansion A B (ξ k) (η k) = fun x'' y'' ↦
        ψA (ξ k) x'' y'' + ψB_k x'' y'' :=
      funext fun x'' ↦ funext fun y'' ↦ continuousDarbouxExpansion_def A B (ξ k) (η k) x'' y''
    have hcas0 : contCascadePos L₀ r (continuousDarbouxExpansion A B (ξ k) (η k)) =
        fun _ _ ↦ 0 := by
      rw [hexp_eq, contCascadePos_add r L₀ _ _ hL₀ (hψAS _ (hξS k)) hψBS hh_nz]; ext x' y'
      rw [congrFun (congrFun hφ_eq x') y', congrFun (congrFun (hBfac (η k) (hηS k)) x') y']
      have hb0y := hb0_nz y'; dsimp only [η]; field_simp [hb0y]; ring
    have hinv := contCascadeInvPos_contCascadePos r L₀ (continuousDarbouxExpansion A B (ξ k) (η k))
      hL₀ (hexp_eq ▸ (hψAS _ (hξS k)).add hψBS) (hsolAB (ξ k) (η k) (hξS k) (hηS k)) hh_nz
    rw [hcas0] at hinv
    have hinv0 : ∀ m (L' : ContinuousHyperbolicOp),
        contCascadeInvPos L' m (fun _ _ ↦ 0) = fun _ _ ↦ 0 := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro L'
        change L'.forwardDarbouxInvOp (contCascadeInvPos L'.laplaceForward m (fun _ _ ↦ 0)) = _
        rw [ihm]; ext x' y'
        rw [ContinuousHyperbolicOp.forwardDarbouxInvOp_def,
          ContinuousHyperbolicOp.backwardDarbouxOp_def, partialY_def, deriv_const]; ring
    rw [hinv0] at hinv; exact (congrFun (congrFun hinv x) y).symm
  refine ⟨ξ, η, A, B, hξS, hηS, hξdet, hAS, hBS, hAs, hBr, hsolAB, hgenAB, hseeds, ?_, ?_⟩
  · intro X Y x y
    let k₀ := darbouxColY r s (Fin.last r); let M₀ := continuousDarbouxMatrix r s ξ η 0 0 x y
    by_cases hc : M₀.adjugate k₀ 0 = 0
    · rw [hc, zero_mul, det_eq_sum_row_zero_mul_adjugate]
      have h0 : ∀ j : Fin (r + s + 2), continuousDarbouxMatrix r s ξ η X Y x y 0 j *
            (continuousDarbouxMatrix r s ξ η X Y x y).adjugate j 0 = 0 := fun j ↦ by
        rw [continuousDarbouxMatrix_adjugate_zero_eq r s ξ η X Y 0 0 x y j,
          continuousDarbouxMatrix_zero]
        by_cases hj : j = k₀
        · subst hj; rw [hc, mul_zero]
        · let M' := M₀.updateRow 0 (Pi.single j (1 : ℝ)); let v := darbouxCoeffVec A B x y
          have hM'v : M' *ᵥ v = Pi.single 0 (v j) := funext fun i ↦
            Fin.cases (by simp [M', Matrix.mulVec, dotProduct, Pi.single_apply])
              (fun i' ↦ by
                simp only [M', Matrix.mulVec, dotProduct, Matrix.updateRow_ne (Fin.succ_ne_zero i'),
                  M₀, continuousDarbouxMatrix_succ, Pi.single_apply, Fin.succ_ne_zero, ↓reduceIte]
                change (∑ m : Fin (r + s + 2),
                  continuousDarbouxRow r s (ξ i') (η i') x y m * v m) = 0
                rw [sum_continuousDarbouxRow_mul_darbouxCoeffVec, hseeds i' x y]) i
          have hrel := congrArg (fun u : Fin (r + s + 2) → ℝ ↦ u k₀)
            (congrArg (M'.adjugate *ᵥ ·) hM'v)
          rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
            Matrix.mulVec_single] at hrel
          simp only [Pi.smul_apply, smul_eq_mul, op_smul_eq_mul, Matrix.col_apply] at hrel
          rw [show M'.adjugate k₀ 0 = M₀.adjugate k₀ 0 from
            adjugate_apply_zero_indep_of_row_zero M' M₀ (fun _ _ ↦ rfl) k₀, hc, zero_mul,
            (Matrix.adjugate_apply M₀ j 0).symm] at hrel
          have hvk₀ : v k₀ ≠ 0 := by
            simp only [v, k₀, darbouxCoeffVec_darbouxColY]; exact hBr x y
          rw [(mul_eq_zero.mp hrel).resolve_right hvk₀, mul_zero]
      simp_rw [h0]; simp
    · have hrec := continuousDarbouxExpansion_eq_continuousDarbouxSol A B ξ η X Y x y
        (fun i ↦ hseeds i x y) hc
      have hc' : (continuousDarbouxMatrix r s ξ η 0 0 x y).adjugate k₀ 0 ≠ 0 := hc
      rw [hrec, continuousDarbouxSol_def, darbouxCoeffVec_darbouxColY]
      field_simp [hc']; ring
  · intro hcof
    let ω : ℝ → ℝ → ℝ := fun x y ↦ B (Fin.last r) x y /
      (continuousDarbouxMatrix r s ξ η 0 0 x y).adjugate (darbouxColY r s (Fin.last r)) 0
    have hωS : IsSmooth2 ω := (hBS (Fin.last r)).div
      (isSmooth2_adjugate (isSmooth2_continuousDarbouxMatrix00 hξS hηS) _ 0) fun p ↦ hcof p.1 p.2
    have heq : ∀ X Y x y, continuousDarbouxSol r s ω ξ η X Y x y =
        continuousDarbouxExpansion A B X Y x y := fun X Y x y ↦ by
      rw [continuousDarbouxExpansion_eq_continuousDarbouxSol A B ξ η X Y x y
        (fun i ↦ hseeds i x y) (hcof x y)]
      simp only [continuousDarbouxSol_def, darbouxCoeffVec_darbouxColY, ω]
    refine ⟨hωS, fun x y ↦ div_ne_zero (hBr x y) (hcof x y), fun X Y hX hY ↦ ?_,
      fun ψ hψ hsol ↦ ?_⟩
    · rw [show continuousDarbouxSol r s ω ξ η X Y = continuousDarbouxExpansion A B X Y from
        funext fun x ↦ funext fun y ↦ heq X Y x y]
      exact hsolAB X Y hX hY
    · obtain ⟨X, Y, hX, hY, hψeq⟩ := hgenAB ψ hψ hsol
      exact ⟨X, Y, hX, hY, by ext x y; rw [hψeq, heq]⟩

private lemma darbouxTerminalOp_isSmooth {r s : ℕ} {A : Fin (s + 1) → ℝ → ℝ → ℝ}
    {B : Fin (r + 1) → ℝ → ℝ → ℝ} (hA : ∀ i, IsSmooth2 (A i)) (hB : ∀ j, IsSmooth2 (B j))
    (hAs : ∀ x y, A (Fin.last s) x y ≠ 0) (hBr : ∀ x y, B (Fin.last r) x y ≠ 0)
    (hB0 : ∀ x y, B 0 x y ≠ 0) : (darbouxTerminalOp r s A B).IsSmooth :=
  have ha := ((isSmooth2_partialY (hA (Fin.last s))).neg).div (hA (Fin.last s)) fun p ↦ hAs p.1 p.2
  have hb := ((isSmooth2_partialX (hB (Fin.last r))).neg).div (hB (Fin.last r)) fun p ↦ hBr p.1 p.2
  ⟨ha, hb, ((((isSmooth2_partialX (isSmooth2_partialY (hB 0))).add
    (ha.mul (isSmooth2_partialX (hB 0)))).add (hb.mul (isSmooth2_partialY (hB 0)))).neg).div
    (hB 0) fun p ↦ hB0 p.1 p.2⟩

private lemma darbouxTerminalOp_eval_expansion_eq_zero {r s : ℕ}
    {A : Fin (s + 1) → ℝ → ℝ → ℝ} {B : Fin (r + 1) → ℝ → ℝ → ℝ}
    (hA : ∀ i, IsSmooth2 (A i)) (hB : ∀ j, IsSmooth2 (B j))
    (hAs : ∀ x y, A (Fin.last s) x y ≠ 0) (hBr : ∀ x y, B (Fin.last r) x y ≠ 0)
    (hB0 : ∀ x y, B 0 x y ≠ 0) (ξ η : Fin (r + s + 1) → ℝ → ℝ)
    (hξ : ∀ k, IsSmooth1 (ξ k)) (hη : ∀ k, IsSmooth1 (η k))
    (hseeds : ∀ k : Fin (r + s + 1), ∀ x y, continuousDarbouxExpansion A B (ξ k) (η k) x y = 0)
    (hcof_B0 : ∀ x y, (continuousDarbouxMatrix r s ξ η 0 0 x y).adjugate
      (darbouxColY r s 0) 0 ≠ 0)
    (X Y : ℝ → ℝ) (hX : IsSmooth1 X) (hY : IsSmooth1 Y) :
    (darbouxTerminalOp r s A B).IsSolution (continuousDarbouxExpansion A B X Y) := by
  let L₀ := darbouxTerminalOp r s A B
  have hL₀ := darbouxTerminalOp_isSmooth hA hB hAs hBr hB0
  have htopA : ∀ x y, L₀.backwardDarbouxOp (A (Fin.last s)) x y = 0 := fun x y ↦ by
    rw [ContinuousHyperbolicOp.backwardDarbouxOp_def]
    have h0 := hAs x y; dsimp only [L₀, darbouxTerminalOp]; field_simp [h0]; ring
  have htopB : ∀ x y, L₀.forwardDarbouxOp (B (Fin.last r)) x y = 0 := fun x y ↦ by
    rw [ContinuousHyperbolicOp.forwardDarbouxOp_def]
    have h0 := hBr x y; dsimp only [L₀, darbouxTerminalOp]; field_simp [h0]; ring
  have hevB0 : ∀ x y, L₀.eval (B 0) x y = 0 := fun x y ↦ by
    rw [ContinuousHyperbolicOp.eval_def]
    have h0 := hB0 x y; dsimp only [L₀, darbouxTerminalOp]; field_simp [h0]; ring
  let uA : Fin (s + 1) → ℝ → ℝ → ℝ := fun i x y ↦ L₀.eval (A i) x y +
    if h : 0 < i.val then L₀.backwardDarbouxOp (A ⟨i.val - 1, by omega⟩) x y else 0
  let uB : Fin (r + 1) → ℝ → ℝ → ℝ := fun j x y ↦ L₀.eval (B j) x y +
    if h : 0 < j.val then L₀.forwardDarbouxOp (B ⟨j.val - 1, by omega⟩) x y else 0
  have heval : ∀ (F G : ℝ → ℝ) (hF : IsSmooth1 F) (hG : IsSmooth1 G) (x y : ℝ),
      L₀.eval (continuousDarbouxExpansion A B F G) x y =
        ∑ m : Fin (r + s + 2),
          continuousDarbouxRow r s F G x y m * darbouxCoeffVec uA uB x y m := by
    intro F G hF hG x y
    let ψX : ℝ → ℝ → ℝ := fun x' y' ↦ ∑ i : Fin (s + 1), A i x' y' * deriv^[i.val] F x'
    let ψY : ℝ → ℝ → ℝ := fun x' y' ↦ ∑ j : Fin (r + 1), B j x' y' * deriv^[j.val] G y'
    have hψXS : IsSmooth2 ψX := ContDiff.sum fun i _ ↦
      (hA i).mul ((isSmooth1_iteratedDeriv hF i.val).comp contDiff_fst)
    have hψYS : IsSmooth2 ψY := ContDiff.sum fun j _ ↦
      (hB j).mul ((isSmooth1_iteratedDeriv hG j.val).comp contDiff_snd)
    have hadd_eval : L₀.eval (continuousDarbouxExpansion A B F G) x y =
        L₀.eval ψX x y + L₀.eval ψY x y := by
      have hpy : (fun x' ↦ partialY (continuousDarbouxExpansion A B F G) x' y) =
          fun x' ↦ partialY ψX x' y + partialY ψY x' y := funext fun x' ↦ by
        rw [partialY_def, show continuousDarbouxExpansion A B F G x' = fun y' ↦ ψX x' y' + ψY x' y'
          from funext fun y' ↦ continuousDarbouxExpansion_def A B F G x' y']
        exact partialY_add (diffY_of_smooth hψXS x' y) (diffY_of_smooth hψYS x' y)
      have hpxy : partialXY (continuousDarbouxExpansion A B F G) x y =
          partialXY ψX x y + partialXY ψY x y := by
        rw [partialXY_def]
        change deriv (fun x' ↦ partialY (continuousDarbouxExpansion A B F G) x' y) x = _
        rw [hpy]; exact partialX_add (diffX_of_smooth (isSmooth2_partialY hψXS) x y)
          (diffX_of_smooth (isSmooth2_partialY hψYS) x y)
      have hpx : partialX (continuousDarbouxExpansion A B F G) x y =
          partialX ψX x y + partialX ψY x y := by
        rw [partialX_def, show (fun x' ↦ continuousDarbouxExpansion A B F G x' y) =
          fun x' ↦ ψX x' y + ψY x' y from
          funext fun x' ↦ continuousDarbouxExpansion_def A B F G x' y]
        exact partialX_add (diffX_of_smooth hψXS x y) (diffX_of_smooth hψYS x y)
      rw [ContinuousHyperbolicOp.eval_def, ContinuousHyperbolicOp.eval_def,
        ContinuousHyperbolicOp.eval_def, hpxy, hpx, congr_fun hpy x,
        continuousDarbouxExpansion_def]; ring
    have hXsum : L₀.eval ψX x y = ∑ i : Fin (s + 1), deriv^[i.val] F x * uA i x y := by
      rw [eval_expansionX_eq L₀ hL₀ s A hA F hF x y]
      have hshift : (∑ i : Fin (s + 1), L₀.backwardDarbouxOp (A i) x y * deriv^[i.val + 1] F x) =
          ∑ i : Fin (s + 1), (if h : 0 < i.val then
            L₀.backwardDarbouxOp (A ⟨i.val - 1, by omega⟩) x y else 0) * deriv^[i.val] F x := by
        symm; rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte,
          zero_mul, zero_add, Fin.val_succ, Nat.zero_lt_succ, Nat.add_sub_cancel]
        rw [Fin.sum_univ_castSucc, htopA x y, zero_mul, add_zero]
        exact Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [hshift, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [uA]; ring
    have hYsum : L₀.eval ψY x y = ∑ j : Fin (r + 1), deriv^[j.val] G y * uB j x y := by
      rw [eval_expansionY_eq L₀ hL₀ r B hB G hG x y]
      have hshift : (∑ j : Fin (r + 1), L₀.forwardDarbouxOp (B j) x y * deriv^[j.val + 1] G y) =
          ∑ j : Fin (r + 1), (if h : 0 < j.val then
            L₀.forwardDarbouxOp (B ⟨j.val - 1, by omega⟩) x y else 0) * deriv^[j.val] G y := by
        symm; rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte,
          zero_mul, zero_add, Fin.val_succ, Nat.zero_lt_succ, Nat.add_sub_cancel]
        rw [Fin.sum_univ_castSucc, htopB x y, zero_mul, add_zero]
        exact Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [hshift, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [uB]; ring
    rw [hadd_eval, hXsum, hYsum, sum_fin_split_darbouxCol]
    simp only [continuousDarbouxRow_darbouxColX, darbouxCoeffVec_darbouxColX,
      continuousDarbouxRow_darbouxColY, darbouxCoeffVec_darbouxColY]
  intro x y; let u := darbouxCoeffVec uA uB x y
  let N := (continuousDarbouxMatrix r s ξ η 0 0 x y).updateRow 0 (Pi.single (darbouxColY r s 0) 1)
  have hNu : N *ᵥ u = 0 := by
    ext m; refine Fin.cases ?_ (fun k ↦ ?_) m
    · simp only [N, u, Matrix.mulVec, dotProduct, Matrix.updateRow_self, Pi.single_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        darbouxCoeffVec_darbouxColY, Pi.zero_apply, uB, Fin.val_zero, lt_self_iff_false,
        ↓reduceDIte, add_zero]
      exact hevB0 x y
    · change (∑ j : Fin (r + s + 2), continuousDarbouxRow r s (ξ k) (η k) x y j * u j) = 0
      rw [← heval (ξ k) (η k) (hξ k) (hη k) x y,
        show continuousDarbouxExpansion A B (ξ k) (η k) = fun _ _ ↦ 0 from
          funext fun x' ↦ funext fun y' ↦ hseeds k x' y']
      simp [ContinuousHyperbolicOp.eval_def, partialXY_def, partialX_def, partialY_def]
  have hu0 : ∀ m, u m = 0 := fun m ↦ by
    have h := congrArg (fun w : Fin (r + s + 2) → ℝ ↦ w m) (congrArg (N.adjugate *ᵥ ·) hNu)
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_left (by rw [← Matrix.adjugate_apply]; exact hcof_B0 x y)
  rw [heval X Y hX hY x y]; simp_rw [show ∀ m, darbouxCoeffVec uA uB x y m = 0 from hu0, mul_zero]
  simp

private lemma contCascadePos_sub (r : ℕ) (L : ContinuousHyperbolicOp) (f g : ℝ → ℝ → ℝ)
    (hL : L.IsSmooth) (hf : IsSmooth2 f) (hg : IsSmooth2 g)
    (hh : ∀ j < r, ∀ x y, (L.laplaceSeriesPos j).hInv x y ≠ 0) :
    contCascadePos L r (fun x y ↦ f x y - g x y) =
      fun x y ↦ contCascadePos L r f x y - contCascadePos L r g x y := by
  induction r generalizing L f g with
  | zero => rfl
  | succ r ih =>
    have hh0 := hh 0 (Nat.zero_lt_succ r)
    rw [contCascadePos_succ, contCascadePos_succ, contCascadePos_succ]
    rw [show L.forwardDarbouxOp (fun x y ↦ f x y - g x y) =
        fun x y ↦ L.forwardDarbouxOp f x y - L.forwardDarbouxOp g x y from
      funext fun x ↦ funext fun y ↦ by
        have hdsub : deriv (fun x' ↦ f x' y - g x' y) x =
            deriv (fun x' ↦ f x' y) x - deriv (fun x' ↦ g x' y) x :=
          ((diffX_of_smooth hf x y).hasDerivAt.sub (diffX_of_smooth hg x y).hasDerivAt).deriv
        rw [ContinuousHyperbolicOp.forwardDarbouxOp_def,
          ContinuousHyperbolicOp.forwardDarbouxOp_def, ContinuousHyperbolicOp.forwardDarbouxOp_def,
          partialX_def, partialX_def, partialX_def, hdsub]
        ring]
    exact ih L.laplaceForward (L.forwardDarbouxOp f) (L.forwardDarbouxOp g)
      (laplaceForward_isSmooth hL hh0) (isSmooth2_forwardDarbouxOp hL hf)
      (isSmooth2_forwardDarbouxOp hL hg)
      fun j hj x y ↦ by rw [L.laplaceForward_laplaceSeriesPos j]; exact hh (j + 1) (by omega) x y

/-- **Theorem 3 (converse direction)**: given smooth $\omega(x, y) \ne 0$ and smooth seed
families $\xi_1, \dots, \xi_{r+s+1}(x)$ and $\eta_1, \dots, \eta_{r+s+1}(y)$ whose boundary
cofactors in `continuousDarbouxMatrix` are nowhere vanishing (and whose associated operator
`L₀ := darbouxTerminalOp r s (darbouxCoeffA r s ω ξ η) (darbouxCoeffB r s ω ξ η)` has
nonvanishing intermediate Laplace invariants $h_j \ne 0$ for $j < r$, $k_{-i} \ne 0$ for $i < s$),
$\mathcal{L}_0$ is smooth, its Laplace series terminates at $r$ and $-s$ ($h_r = k_{-s} = 0$),
and `continuousDarbouxSol r s ω ξ η X Y` gives the general smooth solution of
$\mathcal{L}_0 \psi = 0$. -/
theorem theorem3_converse (r s : ℕ) (ω : ℝ → ℝ → ℝ) (hω : IsSmooth2 ω) (hω0 : ∀ x y, ω x y ≠ 0)
    (ξ η : Fin (r + s + 1) → ℝ → ℝ) (hξ : ∀ k, IsSmooth1 (ξ k)) (hη : ∀ k, IsSmooth1 (η k))
    (hcof_As : ∀ x y, (continuousDarbouxMatrix r s ξ η 0 0 x y).adjugate
      (darbouxColX r s (Fin.last s)) 0 ≠ 0)
    (hcof_Br : ∀ x y, (continuousDarbouxMatrix r s ξ η 0 0 x y).adjugate
      (darbouxColY r s (Fin.last r)) 0 ≠ 0)
    (hcof_B0 : ∀ x y, (continuousDarbouxMatrix r s ξ η 0 0 x y).adjugate
      (darbouxColY r s 0) 0 ≠ 0)
    (hh_nz : ∀ j < r, ∀ x y, ((darbouxTerminalOp r s (darbouxCoeffA r s ω ξ η)
      (darbouxCoeffB r s ω ξ η)).laplaceSeriesPos j).hInv x y ≠ 0)
    (hk_nz : ∀ i < s, ∀ x y, ((darbouxTerminalOp r s (darbouxCoeffA r s ω ξ η)
      (darbouxCoeffB r s ω ξ η)).laplaceSeriesNeg i).kInv x y ≠ 0) :
    let A := darbouxCoeffA r s ω ξ η
    let B := darbouxCoeffB r s ω ξ η
    let L₀ := darbouxTerminalOp r s A B
    L₀.IsSmooth ∧
      (∀ x y, (L₀.laplaceSeriesPos r).hInv x y = 0) ∧
      (∀ x y, (L₀.laplaceSeriesNeg s).kInv x y = 0) ∧
      (∀ X Y : ℝ → ℝ, IsSmooth1 X → IsSmooth1 Y →
        L₀.IsSolution (continuousDarbouxSol r s ω ξ η X Y)) ∧
      (∀ ψ : ℝ → ℝ → ℝ, IsSmooth2 ψ → L₀.IsSolution ψ →
        ∃ X Y : ℝ → ℝ, IsSmooth1 X ∧ IsSmooth1 Y ∧
          ψ = continuousDarbouxSol r s ω ξ η X Y) := by
  let A := darbouxCoeffA r s ω ξ η; let B := darbouxCoeffB r s ω ξ η
  let L₀ := darbouxTerminalOp r s A B; have hM0S := isSmooth2_continuousDarbouxMatrix00 hξ hη
  have hAS : ∀ i, IsSmooth2 (A i) := fun i ↦ hω.mul (isSmooth2_adjugate hM0S (darbouxColX r s i) 0)
  have hBS : ∀ j, IsSmooth2 (B j) := fun j ↦ hω.mul (isSmooth2_adjugate hM0S (darbouxColY r s j) 0)
  have hAs : ∀ x y, A (Fin.last s) x y ≠ 0 := fun x y ↦ mul_ne_zero (hω0 x y) (hcof_As x y)
  have hBr : ∀ x y, B (Fin.last r) x y ≠ 0 := fun x y ↦ mul_ne_zero (hω0 x y) (hcof_Br x y)
  have hB0 : ∀ x y, B 0 x y ≠ 0 := fun x y ↦ mul_ne_zero (hω0 x y) (hcof_B0 x y)
  have hL₀ := darbouxTerminalOp_isSmooth hAS hBS hAs hBr hB0
  have hseeds : ∀ k : Fin (r + s + 1), ∀ x y, continuousDarbouxExpansion A B (ξ k) (η k) x y = 0 :=
    fun k x y ↦ by
      rw [← continuousDarbouxSol_eq_expansion, continuousDarbouxSol_eq_zero_of_eq_seed]
  have hsolExp := darbouxTerminalOp_eval_expansion_eq_zero
    hAS hBS hAs hBr hB0 ξ η hξ hη hseeds hcof_B0
  obtain ⟨hh_term, hk_term⟩ :=
    theorem2_converse_exact r s L₀ hL₀ A B hAS hBS hAs hBr hh_nz hk_nz hsolExp
  refine ⟨hL₀, hh_term, hk_term, fun X Y hX hY ↦ ?_, fun ψ hψ hsol ↦ ?_⟩
  · rw [show continuousDarbouxSol r s ω ξ η X Y = continuousDarbouxExpansion A B X Y from
      funext fun x ↦ funext fun y ↦ continuousDarbouxSol_eq_expansion r s ω ξ η X Y x y]
    exact hsolExp X Y hX hY
  · let Lr := L₀.laplaceSeriesPos r; have hLr := laplaceSeriesPos_isSmooth L₀ hL₀ r hh_nz
    obtain ⟨c, hcS, hc_top, htopODE⟩ := cascadePos_topODE r s L₀ hL₀ A hAS hAs hh_nz
    let f : ℝ → ℝ := fun x ↦ Lr.forwardDarbouxOp (contCascadePos L₀ r ψ) x 0
    obtain ⟨X, hXS, hXode⟩ := nthOrderODE_solve_inhomog (r + s) c hcS hc_top f
      (isSmooth2_sliceX (isSmooth2_forwardDarbouxOp hLr
        (isSmooth2_contCascadePos r L₀ ψ hL₀ hψ hh_nz)) 0)
    let ψA : ℝ → ℝ → ℝ := fun x y ↦ ∑ i : Fin (s + 1), A i x y * deriv^[i.val] X x
    have hψAS : IsSmooth2 ψA := ContDiff.sum fun i _ ↦
      (hAS i).mul ((isSmooth1_iteratedDeriv hXS i.val).comp contDiff_fst)
    let ψ₁ : ℝ → ℝ → ℝ := fun x y ↦ ψ x y - ψA x y
    have hψ₁S : IsSmooth2 ψ₁ := hψ.sub hψAS
    have hψ₁sol : L₀.IsSolution ψ₁ := by
      have hneg : L₀.IsSolution (fun x y ↦ -ψA x y) := fun x y ↦ by
        have hs := sol_A_of_expansion hsolExp X hXS x y
        have hpy : (fun x' ↦ partialY (fun x'' y' ↦ -ψA x'' y') x' y) =
            fun x' ↦ -partialY ψA x' y :=
          funext fun x' ↦ (diffY_of_smooth hψAS x' y).hasDerivAt.neg.deriv
        have hpxy : partialXY (fun x' y' ↦ -ψA x' y') x y = -partialXY ψA x y := by
          rw [partialXY_def]; change deriv (fun x' ↦ partialY (fun x'' y' ↦ -ψA x'' y') x' y) x = _
          rw [hpy]; exact (diffX_of_smooth (isSmooth2_partialY hψAS) x y).hasDerivAt.neg.deriv
        have hdneg : deriv (fun x' ↦ -ψA x' y) x = -deriv (fun x' ↦ ψA x' y) x :=
          (diffX_of_smooth hψAS x y).hasDerivAt.neg.deriv
        rw [ContinuousHyperbolicOp.eval_def, partialX_def] at hs ⊢
        rw [hpxy, hdneg, congr_fun hpy x]
        linear_combination -hs
      simpa [ψ₁, sub_eq_add_neg] using isSolution_add hψ (isSmooth2_neg hψAS) hsol hneg
    have hDx0 : ∀ t, Lr.forwardDarbouxOp (contCascadePos L₀ r ψ₁) t 0 = 0 := fun t ↦ by
      have hdsub : deriv (fun x' ↦ contCascadePos L₀ r ψ x' 0 - contCascadePos L₀ r ψA x' 0) t =
          deriv (fun x' ↦ contCascadePos L₀ r ψ x' 0) t -
            deriv (fun x' ↦ contCascadePos L₀ r ψA x' 0) t :=
        ((diffX_of_smooth (isSmooth2_contCascadePos r L₀ ψ hL₀ hψ hh_nz) t 0).hasDerivAt.sub
          (diffX_of_smooth (isSmooth2_contCascadePos r L₀ ψA hL₀ hψAS hh_nz) t 0).hasDerivAt).deriv
      rw [ContinuousHyperbolicOp.forwardDarbouxOp_def,
        contCascadePos_sub r L₀ ψ ψA hL₀ hψ hψAS hh_nz, partialX_def, hdsub]
      have hDψA := htopODE X hXS t; rw [hXode t] at hDψA
      rw [ContinuousHyperbolicOp.forwardDarbouxOp_def, partialX_def] at hDψA
      have hf : deriv (fun x' ↦ contCascadePos L₀ r ψ x' 0) t +
          Lr.b t 0 * contCascadePos L₀ r ψ t 0 = f t := by
        dsimp only [f]; rw [ContinuousHyperbolicOp.forwardDarbouxOp_def, partialX_def]
      linear_combination hf - hDψA
    have hφ₁S := isSmooth2_contCascadePos r L₀ ψ₁ hL₀ hψ₁S hh_nz
    have hφ₁sol := isSolution_contCascadePos r L₀ ψ₁ hL₀ hψ₁S hψ₁sol hh_nz
    have hφ₁_eq := contCascadePos_eq_zero_slice_mul_exp hL₀ hh_nz hh_term hψ₁S hψ₁sol hDx0
    obtain ⟨b0, hb0S, hb0_nz, hBfac⟩ :=
      contCascadePos_expansionY_factor r L₀ hL₀ B hBS hBr (sol_B_of_expansion hsolExp) hh_nz
    let Y : ℝ → ℝ := fun y ↦ contCascadePos L₀ r ψ₁ 0 y / b0 y
    have hYS : IsSmooth1 Y := (isSmooth2_sliceY hφ₁S 0).div hb0S hb0_nz
    have hcas_eq : contCascadePos L₀ r ψ₁ =
        contCascadePos L₀ r (fun x y ↦ ∑ j : Fin (r + 1), B j x y * deriv^[j.val] Y y) := by
      ext x y; rw [congrFun (congrFun hφ₁_eq x) y, congrFun (congrFun (hBfac Y hYS) x) y]
      have hb0y := hb0_nz y; dsimp only [Y]; field_simp [hb0y]; rfl
    have hψ₁_eq : ψ₁ = fun x y ↦ ∑ j : Fin (r + 1), B j x y * deriv^[j.val] Y y := by
      rw [← contCascadeInvPos_contCascadePos r L₀ ψ₁ hL₀ hψ₁S hψ₁sol hh_nz,
        ← contCascadeInvPos_contCascadePos r L₀
          (fun x y ↦ ∑ j : Fin (r + 1), B j x y * deriv^[j.val] Y y) hL₀
          (ContDiff.sum fun j _ ↦
            (hBS j).mul ((isSmooth1_iteratedDeriv hYS j.val).comp contDiff_snd))
          (sol_B_of_expansion hsolExp Y hYS) hh_nz, hcas_eq]
    refine ⟨X, Y, hXS, hYS, ?_⟩
    ext x y; rw [continuousDarbouxSol_eq_expansion, continuousDarbouxExpansion_def]
    have hxy := congrFun (congrFun hψ₁_eq x) y; dsimp only [ψ₁, ψA] at hxy; linarith

end Papers.arxiv_2506_18603

