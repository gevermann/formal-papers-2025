module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyad AlSharawi, Jose S. Cánovas,
   "Increasing delay as a strategy to prove stability", arXiv:2505.11372v2,
   https://arxiv.org/abs/2505.11372, DOI: https://doi.org/10.1080/10236198.2025.2508263.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.DelayExpansion
public import PaperLib.Dynamics.DifferenceEquation.MixedMonotoneDelay
public import PaperLib.Dynamics.DifferenceEquation.Stability
public import PaperLib.Dynamics.DiscreteStability.Basic
public import Papers.arxiv_2505_11372.ConeInstability

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nonlinear Delay Expansion, Co-Linearization, and Mixed-Monotone Global Stability

Section 4 of Ziyad AlSharawi and Jose S. Cánovas, *Increasing delay as a strategy to prove
stability* (`arXiv:2505.11372v2`), in Lean under standard Lean axioms on top of `PaperLib` and
`Papers.«arxiv-2505.11372».ConeInstability`: nonlinear delay-expansion recurrences and padded
Jacobian, spectral vs. trajectory stability, Theorem 4.1, Theorems 4.2–4.3 (mixed-monotone global
stability), and a concrete `C¹` 2-lag nonlinear witness (`witnessOp` on `[0, ∞)`).
-/

@[expose] public section

namespace Dynamics
export PaperLib.Dynamics (l1Norm l1Norm_def OrthantLE orthantLE_iff_ite)
end Dynamics

open Filter Topology
open scoped ContDiff Matrix Polynomial

namespace Papers.arxiv_2505_11372

/-! ### 1. Nonlinear delay-expansion recurrences and Jacobian of the padded step map -/
section NonlinearExpansion
variable {α : Type*} {k : ℕ}

/-- One-step nonlinear delay expansion identity `F₁(u) = F₀(F₀(u), u₀, ..., u_{k-1})`. -/
theorem delayExpand_one_eq (F₀ : (Fin (k + 1) → α) → α) (u : Fin (k + 1) → α) :
    Dynamics.delayExpand F₀ 1 u = F₀ (Fin.cons (F₀ u) (Fin.init u)) := by
  rw [Dynamics.delayExpand_succ, Dynamics.delayExpand_zero, Dynamics.delayStepMap_def]

/-- Recursive nonlinear delay expansion identity `F_{m+1}(u) = F_m(F₀(u), u₀, ..., u_{k-1})`. -/
theorem delayExpand_succ_eq (F₀ : (Fin (k + 1) → α) → α) (m : ℕ) (u : Fin (k + 1) → α) :
    Dynamics.delayExpand F₀ (m + 1) u =
      Dynamics.delayExpand F₀ m (Fin.cons (F₀ u) (Fin.init u)) := by
  rw [Dynamics.delayExpand_succ, Dynamics.delayStepMap_def]
private lemma lagRec_of_sol {F₀ : (Fin (k + 1) → α) → α} {x : ℕ → α}
    (hx : Dynamics.IsLagDelaySolution F₀ x) (n : ℕ) :
    x (n + (k + 1)) = F₀ (fun j : Fin (k + 1) ↦ x (n + (k - j.1))) := by
  simpa only [Nat.add_sub_cancel] using hx n

/-- One-step expansion recurrence along any lag-ordered solution `x` of `F₀`. -/
theorem isLagDelaySolution_delayExpand_one {F₀ : (Fin (k + 1) → α) → α} {x : ℕ → α}
    (hx : Dynamics.IsLagDelaySolution F₀ x) (n : ℕ) :
    x (n + (k + 2)) = F₀ (Fin.cons (F₀ (fun j : Fin (k + 1) ↦ x (n + (k - j.1))))
      (Fin.init (fun j : Fin (k + 1) ↦ x (n + (k - j.1))))) := by
  simpa only [Nat.add_assoc, delayExpand_one_eq] using
    Dynamics.delayExpand_solution_of_rec (lagRec_of_sol hx) 1 n

/-- General `(m + 1)`-step expansion recurrence along any lag-ordered solution `x` of `F₀`. -/
theorem isLagDelaySolution_delayExpand_succ {F₀ : (Fin (k + 1) → α) → α} {x : ℕ → α}
    (hx : Dynamics.IsLagDelaySolution F₀ x) (m n : ℕ) :
    x (n + (k + 1 + (m + 1))) = Dynamics.delayExpand F₀ m
      (Fin.cons (F₀ (fun j : Fin (k + 1) ↦ x (n + (k - j.1))))
        (Fin.init (fun j : Fin (k + 1) ↦ x (n + (k - j.1))))) := by
  simpa only [delayExpand_succ_eq] using
    Dynamics.delayExpand_solution_of_rec (lagRec_of_sol hx) (m + 1) n

/-- Every scalar fixed point of `F₀` stays a scalar fixed point of `delayExpand F₀ m`. -/
theorem isScalarFixedPt_delayExpand {F₀ : (Fin (k + 1) → α) → α} {xbar : α}
    (hfix : Dynamics.IsScalarFixedPt F₀ xbar) (m : ℕ) :
    Dynamics.IsScalarFixedPt (Dynamics.delayExpand F₀ m) xbar :=
  Dynamics.isScalarFixedPt_delayExpand_of_isScalarFixedPt hfix m

/-- Every scalar fixed point of `F₀` stays a scalar fixed point of `delayExpandPadded F₀ m`. -/
theorem isScalarFixedPt_delayExpandPadded {F₀ : (Fin (k + 1) → α) → α} {xbar : α}
    (hfix : Dynamics.IsScalarFixedPt F₀ xbar) (m : ℕ) :
    Dynamics.IsScalarFixedPt (Dynamics.delayExpandPadded F₀ m) xbar :=
  (Dynamics.isScalarFixedPt_delayExpandPadded_iff F₀ m xbar).mpr
    (isScalarFixedPt_delayExpand hfix m)
private lemma fin_cons_const_eq {β : Type*} {n : ℕ} (x : β) :
    Fin.cons x (fun _ : Fin n ↦ x) = (fun _ : Fin (n + 1) ↦ x) := by
  ext i; cases i using Fin.cases <;> rfl

/-- Leading-argument monotonicity on `V` ensures fixed points of `delayExpand F₀ m` fix `F₀`. -/
theorem isScalarFixedPt_of_isScalarFixedPt_delayExpand_on
    {F₀ : (Fin (k + 1) → ℝ) → ℝ} {V : Set ℝ} {m : ℕ} {x : ℝ}
    (hmaps : Set.MapsTo F₀ (Set.univ.pi fun _ : Fin (k + 1) ↦ V) V)
    (hmono : ∀ j < m, ∀ z ∈ V,
      MonotoneOn (fun t : ℝ ↦ Dynamics.delayExpand F₀ j (Fin.cons t (fun _ : Fin k ↦ z))) V)
    (hx : x ∈ V) (hfixm : Dynamics.IsScalarFixedPt (Dynamics.delayExpand F₀ m) x) :
    Dynamics.IsScalarFixedPt F₀ x := by
  cases m with
  | zero => simpa using hfixm
  | succ m' =>
    rw [Dynamics.isScalarFixedPt_iff] at hfixm ⊢
    set y := F₀ (fun _ ↦ x); have hy : y ∈ V := hmaps fun _ _ ↦ hx
    rcases le_total x y with hxy | hyx
    · have hge : ∀ j ≤ m' + 1, y ≤ Dynamics.delayExpand F₀ j (fun _ ↦ x) := fun j ↦ by
        induction j with
        | zero => exact fun _ ↦ le_rfl
        | succ j ih =>
          intro hj; have h2 := hmono j (Nat.lt_of_succ_le hj) x hx hx hy hxy; dsimp only at h2
          rw [fin_cons_const_eq, ← Dynamics.delayExpand_const_succ F₀ j x] at h2
          exact (ih (Nat.le_of_succ_le hj)).trans h2
      exact le_antisymm ((hge (m' + 1) le_rfl).trans_eq hfixm) hxy
    · have hle : ∀ j ≤ m' + 1, Dynamics.delayExpand F₀ j (fun _ ↦ x) ≤ y := fun j ↦ by
        induction j with
        | zero => exact fun _ ↦ le_rfl
        | succ j ih =>
          intro hj; have h2 := hmono j (Nat.lt_of_succ_le hj) x hx hy hx hyx; dsimp only at h2
          rw [fin_cons_const_eq, ← Dynamics.delayExpand_const_succ F₀ j x] at h2
          exact h2.trans (ih (Nat.le_of_succ_le hj))
      exact le_antisymm hyx (hfixm.symm.trans_le (hle (m' + 1) le_rfl))
end NonlinearExpansion
section NonlinearJacobian
variable {k : ℕ}

/-- Entry `j` of `delayGrad F₀ (fun _ ↦ xbar)` is the `j`-th partial derivative at `xbar`. -/
theorem delayGrad_const_apply_eq_deriv {F₀ : (Fin (k + 1) → ℝ) → ℝ} {xbar : ℝ}
    (hdiff : DifferentiableAt ℝ F₀ (fun _ ↦ xbar)) (j : Fin (k + 1)) :
    Dynamics.delayGrad F₀ (fun _ ↦ xbar) j =
      deriv (fun t : ℝ ↦ F₀ (Function.update (fun _ ↦ xbar) j t)) xbar :=
  Dynamics.delayGrad_apply_eq_deriv hdiff j

/-- Gradient identity `∇ F_m(x̄, ..., x̄) = delayExpandCoeffs (∇ F₀(x̄, ..., x̄)) m`. -/
theorem delayGrad_delayExpand_const_eq {F₀ : (Fin (k + 1) → ℝ) → ℝ} {xbar : ℝ}
    (hfix : Dynamics.IsScalarFixedPt F₀ xbar) (hdiff : DifferentiableAt ℝ F₀ (fun _ ↦ xbar))
    (m : ℕ) : Dynamics.delayGrad (Dynamics.delayExpand F₀ m) (fun _ ↦ xbar) =
      Dynamics.delayExpandCoeffs (Dynamics.delayGrad F₀ (fun _ ↦ xbar)) m :=
  Dynamics.delayGrad_delayExpand_const hfix hdiff m

/-- Matrix-power form `∇ F_m(x̄, ..., x̄) = (J₀ᵀ)^m V₀` at a differentiable scalar equilibrium. -/
theorem delayGrad_delayExpand_const_eq_mulVec {F₀ : (Fin (k + 1) → ℝ) → ℝ} {xbar : ℝ}
    (hfix : Dynamics.IsScalarFixedPt F₀ xbar) (hdiff : DifferentiableAt ℝ F₀ (fun _ ↦ xbar))
    (m : ℕ) : Dynamics.delayGrad (Dynamics.delayExpand F₀ m) (fun _ ↦ xbar) =
      ((Dynamics.delayCompanion (Dynamics.delayGrad F₀ (fun _ ↦ xbar)))ᵀ ^ m) *ᵥ
        Dynamics.delayGrad F₀ (fun _ ↦ xbar) := by
  rw [delayGrad_delayExpand_const_eq hfix hdiff m, Dynamics.delayExpandCoeffs_def]

/-- Coordinate Jacobian of `delayStepMap F₀` at `(xbar, ..., xbar)`. -/
theorem jacobianMatrix_delayStepMap_const {F₀ : (Fin (k + 1) → ℝ) → ℝ} {xbar : ℝ}
    (hdiff : DifferentiableAt ℝ F₀ (fun _ ↦ xbar)) :
    Dynamics.jacobianMatrix (Dynamics.delayStepMap F₀) (fun _ ↦ xbar) =
      Dynamics.delayCompanion (Dynamics.delayGrad F₀ (fun _ ↦ xbar)) :=
  Dynamics.jacobianMatrix_delayStepMap hdiff
private noncomputable def padTailProj (k m : ℕ) :
    (Fin (k + 1 + m) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
  ContinuousLinearMap.pi fun j : Fin (k + 1) ↦
    ContinuousLinearMap.proj (R := ℝ) ⟨m + j.1, by omega⟩

/-- Differentiability of `delayExpandPadded F₀ m` at `(xbar, ..., xbar)`. -/
theorem differentiableAt_delayExpandPadded_const {F₀ : (Fin (k + 1) → ℝ) → ℝ} {xbar : ℝ}
    (hfix : Dynamics.IsScalarFixedPt F₀ xbar) (hdiff : DifferentiableAt ℝ F₀ (fun _ ↦ xbar))
    (m : ℕ) : DifferentiableAt ℝ (Dynamics.delayExpandPadded F₀ m) (fun _ ↦ xbar) :=
  DifferentiableAt.comp (fun _ ↦ xbar) (Dynamics.differentiableAt_delayExpand_const hfix hdiff m)
    (padTailProj k m).differentiableAt

/-- Gradient formula for `delayExpandPadded F₀ m` at `(xbar, ..., xbar)`. -/
theorem delayGrad_delayExpandPadded_const_eq {F₀ : (Fin (k + 1) → ℝ) → ℝ} {xbar : ℝ}
    (hfix : Dynamics.IsScalarFixedPt F₀ xbar) (hdiff : DifferentiableAt ℝ F₀ (fun _ ↦ xbar))
    (m : ℕ) (idx : Fin (k + 1 + m)) :
    Dynamics.delayGrad (Dynamics.delayExpandPadded F₀ m) (fun _ ↦ xbar) idx =
      if h : m ≤ idx.1 then
        Dynamics.delayExpandCoeffs (Dynamics.delayGrad F₀ (fun _ ↦ xbar)) m ⟨idx.1 - m, by omega⟩
      else 0 := by
  set u₀ : Fin (k + 1 + m) → ℝ := fun _ ↦ xbar
  have hdm := Dynamics.differentiableAt_delayExpand_const hfix hdiff m
  change fderiv ℝ (Dynamics.delayExpand F₀ m ∘ padTailProj k m) u₀ (Pi.single idx 1) = _
  rw [fderiv_comp u₀ hdm (padTailProj k m).differentiableAt, ContinuousLinearMap.comp_apply,
    (padTailProj k m).hasFDerivAt.fderiv]
  by_cases h : m ≤ idx.1
  · have hge : padTailProj k m (Pi.single idx (1 : ℝ) : Fin (k + 1 + m) → ℝ) =
        Pi.single (⟨idx.1 - m, by omega⟩ : Fin (k + 1)) 1 := by
      ext j; change (Pi.single idx (1 : ℝ) : Fin (k + 1 + m) → ℝ) ⟨m + j.1, by omega⟩ =
        (Pi.single (⟨idx.1 - m, by omega⟩ : Fin (k + 1)) (1 : ℝ) : Fin (k + 1) → ℝ) j
      simp only [Pi.single_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega
    rw [dite_eq_left h, hge]
    change Dynamics.delayGrad (Dynamics.delayExpand F₀ m) (fun _ ↦ xbar) ⟨idx.1 - m, by omega⟩ = _
    rw [delayGrad_delayExpand_const_eq hfix hdiff m]
  · have hlt : padTailProj k m (Pi.single idx (1 : ℝ) : Fin (k + 1 + m) → ℝ) = 0 := by
      ext j; change (Pi.single idx (1 : ℝ) : Fin (k + 1 + m) → ℝ) ⟨m + j.1, by omega⟩ = 0
      rw [Pi.single_apply, ite_eq_right]
      intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
    rw [dite_eq_right h, hlt, map_zero]

/-- Equal $\ell^1$ gradient norms for `delayExpandPadded F₀ m` and `delayExpand F₀ m`. -/
theorem l1Norm_delayGrad_delayExpandPadded_const {F₀ : (Fin (k + 1) → ℝ) → ℝ} {xbar : ℝ}
    (hfix : Dynamics.IsScalarFixedPt F₀ xbar) (hdiff : DifferentiableAt ℝ F₀ (fun _ ↦ xbar))
    (m : ℕ) :
    Dynamics.l1Norm (Dynamics.delayGrad (Dynamics.delayExpandPadded F₀ m) (fun _ ↦ xbar)) =
      Dynamics.l1Norm (Dynamics.delayGrad (Dynamics.delayExpand F₀ m) (fun _ ↦ xbar)) := by
  rw [Dynamics.l1Norm_def, Dynamics.l1Norm_def]
  have hcomm : m + (k + 1) = k + 1 + m := Nat.add_comm m (k + 1)
  rw [← Equiv.sum_comp (finCongr hcomm), Fin.sum_univ_add]
  have hzero : ∑ i : Fin m, |Dynamics.delayGrad (Dynamics.delayExpandPadded F₀ m)
      (fun _ ↦ xbar) (finCongr hcomm (Fin.castAdd (k + 1) i))| = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [delayGrad_delayExpandPadded_const_eq hfix hdiff m, dite_eq_right (by simp [finCongr]),
        abs_zero]
  rw [hzero, zero_add]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [delayGrad_delayExpandPadded_const_eq hfix hdiff m, dite_eq_left (by simp [finCongr]),
    delayGrad_delayExpand_const_eq hfix hdiff m]; congr 2; ext; simp [finCongr]

/-- Reindexed `(k + m + 1)`-lag padded operator agreeing with `delayExpandPadded F₀ m`. -/
def delayExpandPaddedAligned (F₀ : (Fin (k + 1) → ℝ) → ℝ) (m : ℕ)
    (u : Fin (k + m + 1) → ℝ) : ℝ :=
  Dynamics.delayExpandPadded F₀ m (u ∘ finCongr (Nat.add_right_comm k 1 m))

/-- Companion matrix of `delayGrad (delayExpandPadded F₀ m)` at `(xbar, ..., xbar)` equals `J_m`. -/
theorem delayCompanion_delayGrad_delayExpandPadded_const {F₀ : (Fin (k + 1) → ℝ) → ℝ}
    {xbar : ℝ} (hfix : Dynamics.IsScalarFixedPt F₀ xbar)
    (hdiff : DifferentiableAt ℝ F₀ (fun _ ↦ xbar)) (m : ℕ) :
    Dynamics.delayCompanion (Dynamics.delayGrad (Dynamics.delayExpandPadded F₀ m) (fun _ ↦ xbar)) =
      Dynamics.delayExpandCompanion
        (Dynamics.delayExpandCoeffs (Dynamics.delayGrad F₀ (fun _ ↦ xbar)) m) m := by
  rw [Dynamics.delayExpandCompanion_def]; congr 1; ext idx
  exact delayGrad_delayExpandPadded_const_eq hfix hdiff m idx

/-- **Jacobian of `F_m^*`**: coordinate Jacobian of `delayStepMap (delayExpandPaddedAligned F₀ m)`
at `(xbar, ..., xbar)` equals the reindexed padded companion matrix `J_m`. -/
theorem jacobianMatrix_delayStepMap_delayExpandPadded_const {F₀ : (Fin (k + 1) → ℝ) → ℝ}
    {xbar : ℝ} (hfix : Dynamics.IsScalarFixedPt F₀ xbar)
    (hdiff : DifferentiableAt ℝ F₀ (fun _ ↦ xbar)) (m : ℕ) :
    Dynamics.jacobianMatrix (Dynamics.delayStepMap (delayExpandPaddedAligned F₀ m))
        (fun _ ↦ xbar) =
      (Dynamics.delayExpandCompanion
        (Dynamics.delayExpandCoeffs (Dynamics.delayGrad F₀ (fun _ ↦ xbar)) m) m).submatrix
        (finCongr (Nat.add_right_comm k m 1)) (finCongr (Nat.add_right_comm k m 1)) := by
  let e := finCongr (Nat.add_right_comm k 1 m)
  let L : (Fin (k + m + 1) → ℝ) →L[ℝ] (Fin (k + 1 + m) → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R := ℝ) (e i)
  have hcomp : delayExpandPaddedAligned F₀ m = Dynamics.delayExpandPadded F₀ m ∘ L := by ext u; rfl
  have hdp := differentiableAt_delayExpandPadded_const hfix hdiff m
  rw [Dynamics.jacobianMatrix_delayStepMap (hcomp ▸ DifferentiableAt.comp _ hdp L.differentiableAt)]
  ext i j; change Dynamics.delayCompanion (Dynamics.delayGrad (delayExpandPaddedAligned F₀ m)
      (fun _ ↦ xbar)) i j = Dynamics.delayExpandCompanion
    (Dynamics.delayExpandCoeffs (Dynamics.delayGrad F₀ (fun _ ↦ xbar)) m) m
    (e.symm i) (e.symm j)
  rw [Dynamics.delayCompanion_apply, Dynamics.delayExpandCompanion_def,
    Dynamics.delayCompanion_apply]
  have hi : (e.symm i).1 = i.1 := rfl; have hj : (e.symm j).1 = j.1 := rfl
  by_cases h0 : i.1 = 0
  · simp only [h0, hi, ↓reduceIte]
    have hL_single : L (Pi.single j (1 : ℝ) : Fin (k + m + 1) → ℝ) =
        (Pi.single (e.symm j) (1 : ℝ) : Fin (k + 1 + m) → ℝ) := by
      ext r; change (Pi.single j (1 : ℝ) : Fin (k + m + 1) → ℝ) (e r) =
        (Pi.single (e.symm j) (1 : ℝ) : Fin (k + 1 + m) → ℝ) r
      simp only [Pi.single_apply, e.eq_symm_apply]
    rw [Dynamics.delayGrad_apply, hcomp, fderiv_comp _ hdp L.differentiableAt,
      ContinuousLinearMap.comp_apply, L.hasFDerivAt.fderiv, hL_single]
    exact delayGrad_delayExpandPadded_const_eq hfix hdiff m (e.symm j)
  · simp only [h0, hi, hj, ↓reduceIte]
end NonlinearJacobian

/-! ### 2. Spectral stability, trajectory equivalence, and Stein cone instability -/
section SpectralAndTrajectoryStability

/-- Spectral local asymptotic stability predicate of `F` at `xbar`. -/
def IsSpectrallyLocallyAsymptoticallyStable {n : ℕ} (F : (Fin n → ℝ) → ℝ) (xbar : ℝ) : Prop :=
  Dynamics.IsScalarFixedPt F xbar ∧ ∀ z ∈ Dynamics.complexifiedSpectrum
    (Matrix.toLin' (Dynamics.delayCompanion (Dynamics.delayGrad F (fun _ ↦ xbar)))), ‖z‖ < 1
@[simp, grind =]
theorem isSpectrallyLocallyAsymptoticallyStable_iff {n : ℕ} (F : (Fin n → ℝ) → ℝ) (xbar : ℝ) :
    IsSpectrallyLocallyAsymptoticallyStable F xbar ↔
      Dynamics.IsScalarFixedPt F xbar ∧ ∀ z ∈ Dynamics.complexifiedSpectrum
        (Matrix.toLin' (Dynamics.delayCompanion (Dynamics.delayGrad F (fun _ ↦ xbar)))),
        ‖z‖ < 1 := Iff.rfl

/-- Spectral instability predicate of `F` at `xbar`: equilibrium with eigenvalue `‖z‖ > 1`. -/
def IsSpectrallyUnstable {n : ℕ} (F : (Fin n → ℝ) → ℝ) (xbar : ℝ) : Prop :=
  Dynamics.IsScalarFixedPt F xbar ∧ ∃ z ∈ Dynamics.complexifiedSpectrum
    (Matrix.toLin' (Dynamics.delayCompanion (Dynamics.delayGrad F (fun _ ↦ xbar)))), 1 < ‖z‖
@[simp, grind =]
theorem isSpectrallyUnstable_iff {n : ℕ} (F : (Fin n → ℝ) → ℝ) (xbar : ℝ) :
    IsSpectrallyUnstable F xbar ↔
      Dynamics.IsScalarFixedPt F xbar ∧ ∃ z ∈ Dynamics.complexifiedSpectrum
        (Matrix.toLin' (Dynamics.delayCompanion (Dynamics.delayGrad F (fun _ ↦ xbar)))),
        1 < ‖z‖ := Iff.rfl

/-- Spectral LAS is equivalent to Schur stability of the companion Jacobian. -/
theorem isSpectrallyLocallyAsymptoticallyStable_iff_isSchurStable {n : ℕ}
    (F : (Fin n → ℝ) → ℝ) (xbar : ℝ) :
    IsSpectrallyLocallyAsymptoticallyStable F xbar ↔ Dynamics.IsScalarFixedPt F xbar ∧
      (Dynamics.delayCompanion (Dynamics.delayGrad F (fun _ ↦ xbar))).IsSchurStable := by
  rw [isSpectrallyLocallyAsymptoticallyStable_iff,
    Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk, Polynomial.hasRootsInUnitDisk_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun z ↦ by
    rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly]
private lemma isFixedPt_delayStepMap_const_iff {k : ℕ} (F₀ : (Fin (k + 1) → ℝ) → ℝ) (xbar : ℝ) :
    Function.IsFixedPt (Dynamics.delayStepMap F₀) (fun _ ↦ xbar) ↔
      Dynamics.IsScalarFixedPt F₀ xbar :=
  ⟨fun h ↦ by simpa [Dynamics.delayStepMap_zero, Dynamics.isScalarFixedPt_iff] using congr_fun h 0,
    Dynamics.delayStepMap_const_of_isScalarFixedPt⟩

/-- Under differentiability at `(xbar, ..., xbar)`, spectral LAS agrees with
`IsDiscreteAttractingPt (delayStepMap F₀) (fun _ ↦ xbar)`. -/
theorem isSpectrallyLocallyAsymptoticallyStable_iff_isDiscreteAttractingPt {k : ℕ}
    {F₀ : (Fin (k + 1) → ℝ) → ℝ} {xbar : ℝ} (hdiff : DifferentiableAt ℝ F₀ (fun _ ↦ xbar)) :
    IsSpectrallyLocallyAsymptoticallyStable F₀ xbar ↔
      Dynamics.IsDiscreteAttractingPt (Dynamics.delayStepMap F₀) (fun _ ↦ xbar) := by
  rw [isSpectrallyLocallyAsymptoticallyStable_iff, Dynamics.isDiscreteAttractingPt_iff,
    isFixedPt_delayStepMap_const_iff, Dynamics.isDiscreteAttracting_iff,
    Dynamics.complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix,
    jacobianMatrix_delayStepMap_const hdiff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Dynamics.differentiableAt_delayStepMap hdiff, h2⟩, fun ⟨h1, _, h2⟩ ↦
    ⟨h1, h2⟩⟩

/-- Under discrete hyperbolicity and differentiability, spectral instability is `¬` spectral LAS. -/
theorem isSpectrallyUnstable_iff_not_isSpectrallyLAS_of_hyperbolic {k : ℕ}
    {F₀ : (Fin (k + 1) → ℝ) → ℝ} {xbar : ℝ}
    (hhyp : Dynamics.IsDiscreteHyperbolicPt (Dynamics.delayStepMap F₀) (fun _ ↦ xbar))
    (hdiff : DifferentiableAt ℝ F₀ (fun _ ↦ xbar)) :
    IsSpectrallyUnstable F₀ xbar ↔ ¬ IsSpectrallyLocallyAsymptoticallyStable F₀ xbar := by
  have hfix := (isFixedPt_delayStepMap_const_iff F₀ xbar).mp hhyp.isFixedPt
  have hhyp' : ∀ z ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' (Dynamics.delayCompanion
      (Dynamics.delayGrad F₀ (fun _ ↦ xbar)))), ‖z‖ ≠ 1 := by
    have h0 := hhyp.isDiscreteHyperbolic; rwa [Dynamics.isDiscreteHyperbolic_iff,
      Dynamics.complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix,
      jacobianMatrix_delayStepMap_const hdiff] at h0
  rw [isSpectrallyUnstable_iff, isSpectrallyLocallyAsymptoticallyStable_iff]
  refine ⟨fun ⟨_, z, hz, hgt⟩ ⟨_, hlt⟩ ↦ hgt.not_gt (hlt z hz), fun hnot ↦ ⟨hfix, ?_⟩⟩
  by_contra hno; push Not at hno; exact hnot ⟨hfix, fun z hz ↦ lt_of_le_of_ne (hno z hz)
    (hhyp' z hz)⟩
private lemma iterate_delayStepMap_eq_lagDelayOrbit {k : ℕ} (F₀ : (Fin (k + 1) → ℝ) → ℝ)
    (u : Fin (k + 1) → ℝ) (n : ℕ) : (Dynamics.delayStepMap F₀)^[n] u =
      fun j : Fin (k + 1) ↦ Dynamics.lagDelayOrbit F₀ u (n + (k - j.1)) := by
  have hi := Dynamics.iterate_delayStepMap_window_of_rec
    (lagRec_of_sol (Dynamics.isLagDelaySolution_lagDelayOrbit F₀ u)) n 0
  rw [Nat.zero_add] at hi
  rwa [show (fun j : Fin (k + 1) ↦ Dynamics.lagDelayOrbit F₀ u (0 + (k - j.1))) = u from by
    ext j
    simpa only [Nat.zero_add, Nat.add_sub_cancel] using Dynamics.lagDelayOrbit_sub F₀ u j] at hi
private lemma norm_sub_const_lt_iff {m : ℕ} (u : Fin m → ℝ) (xbar δ : ℝ) (hδ : 0 < δ) :
    ‖u - fun _ ↦ xbar‖ < δ ↔ ∀ i : Fin m, |u i - xbar| < δ := by
  refine ⟨fun h i ↦ (norm_le_pi_norm (u - fun _ ↦ xbar) i).trans_lt h |>.trans_eq' (by simp),
    fun h ↦ ?_⟩
  cases m with
  | zero => rw [Subsingleton.elim (u - fun _ ↦ xbar) 0, norm_zero]; exact hδ
  | succ m' =>
    obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_max_image (fun i : Fin (m' + 1) ↦ |u i - xbar|)
      Finset.univ_nonempty
    exact ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by
      simpa [Real.norm_eq_abs] using hi₀ i (Finset.mem_univ i)).trans_lt (h i₀)
private lemma lagDelayOrbit_eq_of_sol {k : ℕ} {F₀ : (Fin (k + 1) → ℝ) → ℝ} {x : ℕ → ℝ}
    (hx : Dynamics.IsLagDelaySolution F₀ x) :
    x = Dynamics.lagDelayOrbit F₀ (fun j : Fin (k + 1) ↦ x (k - j.1)) := by
  simpa only [Nat.add_sub_cancel] using Dynamics.eq_lagDelayOrbit_of_isLagDelaySolution hx

/-- Topological Lyapunov stability of `delayStepMap F₀` at `(xbar, ..., xbar)` is equivalent
to scalar `ε`-`δ` Lyapunov stability of lag-delay solutions. -/
theorem isDiscreteLyapunovStable_delayStepMap_iff_lag {k : ℕ}
    (F₀ : (Fin (k + 1) → ℝ) → ℝ) (xbar : ℝ) :
    Dynamics.IsDiscreteLyapunovStable (Dynamics.delayStepMap F₀) (fun _ ↦ xbar) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, Dynamics.IsLagDelaySolution F₀ x →
        (∀ j ≤ k, |x j - xbar| < δ) → ∀ n : ℕ, |x n - xbar| < ε := by
  rw [Dynamics.isDiscreteLyapunovStable_iff_norm]; constructor
  · intro hstab ε hε; obtain ⟨δ, hδ, hball⟩ := hstab ε hε; refine ⟨δ, hδ, fun x hx hinit n ↦ ?_⟩
    set u : Fin (k + 1) → ℝ := fun j ↦ x (k - j.1)
    have hlast : ((Dynamics.delayStepMap F₀)^[n] u) (Fin.last k) = x n := by
      rw [iterate_delayStepMap_eq_lagDelayOrbit F₀ u n]
      exact (congrArg (Dynamics.lagDelayOrbit F₀ u) (by simp [Fin.last])).trans
        (congr_fun (lagDelayOrbit_eq_of_sol hx) n).symm
    simpa [hlast] using ((norm_sub_const_lt_iff _ xbar ε hε).mp (hball u
      ((norm_sub_const_lt_iff u xbar δ hδ).mpr fun j ↦ hinit (k - j.1) (Nat.sub_le k j.1)) n))
      (Fin.last k)
  · intro hlag ε hε; obtain ⟨δ, hδ, hbound⟩ := hlag ε hε; refine ⟨δ, hδ, fun u hu n ↦ ?_⟩
    have hu_abs := (norm_sub_const_lt_iff u xbar δ hδ).mp hu
    rw [iterate_delayStepMap_eq_lagDelayOrbit F₀ u n, norm_sub_const_lt_iff _ xbar ε hε]
    exact fun j ↦ hbound _ (Dynamics.isLagDelaySolution_lagDelayOrbit F₀ u) (fun i hi ↦ by
      rw [Dynamics.lagDelayOrbit_lt F₀ u (Nat.lt_succ_of_le hi)]; exact hu_abs _) (n + (k - j.1))

/-- Topological LAS of `delayStepMap F₀` is equivalent to scalar lag-delay LAS. -/
theorem isDiscreteLocallyAsymptoticallyStable_delayStepMap_iff_lag {k : ℕ}
    (F₀ : (Fin (k + 1) → ℝ) → ℝ) (xbar : ℝ) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (Dynamics.delayStepMap F₀) (fun _ ↦ xbar) ↔
      (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, Dynamics.IsLagDelaySolution F₀ x →
        (∀ j ≤ k, |x j - xbar| < δ) → ∀ n : ℕ, |x n - xbar| < ε) ∧
      ∃ r > 0, ∀ x : ℕ → ℝ, Dynamics.IsLagDelaySolution F₀ x →
        (∀ j ≤ k, |x j - xbar| < r) → Tendsto x atTop (𝓝 xbar) := by
  rw [Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_lyapunov_and_attr,
    isDiscreteLyapunovStable_delayStepMap_iff_lag]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨W, hW, hattr⟩; obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hW
    refine ⟨r, hr, fun x hx hinit ↦ ?_⟩
    set u : Fin (k + 1) → ℝ := fun j ↦ x (k - j.1)
    have hu_mem : u ∈ W := hball <| by rw [Metric.mem_ball, dist_eq_norm]; exact
      (norm_sub_const_lt_iff u xbar r hr).mpr fun j ↦ hinit (k - j.1) (Nat.sub_le k j.1)
    refine ((continuous_apply (Fin.last k)).continuousAt.tendsto.comp (hattr u hu_mem)).congr
      fun n ↦ ?_
    rw [Function.comp_apply, iterate_delayStepMap_eq_lagDelayOrbit F₀ u n]
    exact (congrArg (Dynamics.lagDelayOrbit F₀ u) (by simp [Fin.last])).trans
      (congr_fun (lagDelayOrbit_eq_of_sol hx) n).symm
  · rintro ⟨r, hr, hattr⟩
    refine ⟨Metric.ball (fun _ ↦ xbar) r, Metric.ball_mem_nhds _ hr, fun u hu ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_const_lt_iff u xbar r hr] at hu
    have hlim := hattr _ (Dynamics.isLagDelaySolution_lagDelayOrbit F₀ u) fun j hj ↦ by
      rw [Dynamics.lagDelayOrbit_lt F₀ u (Nat.lt_succ_of_le hj)]; exact hu _
    exact tendsto_pi_nhds.mpr fun j ↦ ((tendsto_add_atTop_iff_nat (k - j.1)).mpr hlim).congr
      fun n ↦ (congr_fun (iterate_delayStepMap_eq_lagDelayOrbit F₀ u n) j).symm
private lemma hasFDerivAt_delayStepMap_const {k : ℕ} {F₀ : (Fin (k + 1) → ℝ) → ℝ} {xbar : ℝ}
    (hdiff : DifferentiableAt ℝ F₀ (fun _ ↦ xbar)) :
    HasFDerivAt (Dynamics.delayStepMap F₀)
      (Matrix.toLin' (Dynamics.delayCompanion
        (Dynamics.delayGrad F₀ (fun _ ↦ xbar)))).toContinuousLinearMap (fun _ ↦ xbar) := by
  have hd := Dynamics.differentiableAt_delayStepMap hdiff
  have heq : fderiv ℝ (Dynamics.delayStepMap F₀) (fun _ ↦ xbar) =
      (Matrix.toLin' (Dynamics.delayCompanion
        (Dynamics.delayGrad F₀ (fun _ ↦ xbar)))).toContinuousLinearMap := by
    rw [← jacobianMatrix_delayStepMap_const hdiff]
    exact ContinuousLinearMap.ext fun v ↦ by
      change (fderiv ℝ (Dynamics.delayStepMap F₀) (fun _ ↦ xbar)).toLinearMap v =
        Matrix.toLin' (Dynamics.jacobianMatrix (Dynamics.delayStepMap F₀) (fun _ ↦ xbar)) v
      rw [Dynamics.toLin'_jacobianMatrix]
  exact heq ▸ hd.hasFDerivAt

/-- Spectral instability refutes discrete-time Lyapunov stability of `delayStepMap F₀`. -/
theorem not_isDiscreteLyapunovStable_of_isSpectrallyUnstable {k : ℕ}
    {F₀ : (Fin (k + 1) → ℝ) → ℝ} {xbar : ℝ} (hdiff : DifferentiableAt ℝ F₀ (fun _ ↦ xbar))
    (hunst : IsSpectrallyUnstable F₀ xbar) :
    ¬ Dynamics.IsDiscreteLyapunovStable (Dynamics.delayStepMap F₀) (fun _ ↦ xbar) :=
  not_isDiscreteLyapunovStable_of_exists_norm_gt_one
    (Dynamics.delayStepMap_const_of_isScalarFixedPt hunst.1)
    (hasFDerivAt_delayStepMap_const hdiff) hunst.2

/-- Spectral instability refutes local asymptotic stability of `delayStepMap F₀`. -/
theorem not_isDiscreteLocallyAsymptoticallyStable_of_isSpectrallyUnstable {k : ℕ}
    {F₀ : (Fin (k + 1) → ℝ) → ℝ} {xbar : ℝ} (hdiff : DifferentiableAt ℝ F₀ (fun _ ↦ xbar))
    (hunst : IsSpectrallyUnstable F₀ xbar) :
    ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (Dynamics.delayStepMap F₀) (fun _ ↦ xbar) :=
  fun hlas ↦ not_isDiscreteLyapunovStable_of_isSpectrallyUnstable hdiff hunst
    hlas.isDiscreteLyapunovStable

end SpectralAndTrajectoryStability

/-! ### 3. Theorem 4.1 (`Co-Linearization`) -/
section CoLinearization
variable {k : ℕ}

/-- **Co-Linearization (Form 1: Spectral LAS equivalence)**. -/
theorem isSpectrallyLocallyAsymptoticallyStable_iff_exists_l1Norm_lt_one
    {F₀ : (Fin (k + 1) → ℝ) → ℝ} {xbar : ℝ}
    (hfix : Dynamics.IsScalarFixedPt F₀ xbar) (hdiff : DifferentiableAt ℝ F₀ (fun _ ↦ xbar)) :
    IsSpectrallyLocallyAsymptoticallyStable F₀ xbar ↔ ∃ m : ℕ, Dynamics.l1Norm
      (Dynamics.delayGrad (Dynamics.delayExpand F₀ m) (fun _ ↦ xbar)) < 1 := by
  rw [isSpectrallyLocallyAsymptoticallyStable_iff_isSchurStable]
  simp_rw [delayGrad_delayExpand_const_eq hfix hdiff]
  have heq := Dynamics.isSchurStable_delayCompanion_iff_exists_l1Norm_lt_one
    (Dynamics.delayGrad F₀ (fun _ ↦ xbar))
  exact ⟨fun ⟨_, hS⟩ ↦ heq.mp hS, fun hm ↦ ⟨hfix, heq.mpr hm⟩⟩

/-- **Co-Linearization (Form 1, `C¹` hypothesis)**. -/
theorem isSpectrallyLocallyAsymptoticallyStable_iff_exists_l1Norm_lt_one_of_contDiff
    {F₀ : (Fin (k + 1) → ℝ) → ℝ} {xbar : ℝ}
    (hfix : Dynamics.IsScalarFixedPt F₀ xbar) (hC1 : ContDiff ℝ 1 F₀) :
    IsSpectrallyLocallyAsymptoticallyStable F₀ xbar ↔ ∃ m : ℕ, Dynamics.l1Norm
      (Dynamics.delayGrad (Dynamics.delayExpand F₀ m) (fun _ ↦ xbar)) < 1 :=
  isSpectrallyLocallyAsymptoticallyStable_iff_exists_l1Norm_lt_one hfix
    (hC1.differentiable one_ne_zero _)

/-- **Co-Linearization (Form 1, characteristic polynomial $\ell^1$ form)**. -/
theorem isSpectrallyLocallyAsymptoticallyStable_iff_exists_polyL1Norm_lt_two
    {F₀ : (Fin (k + 1) → ℝ) → ℝ} {xbar : ℝ}
    (hfix : Dynamics.IsScalarFixedPt F₀ xbar) (hdiff : DifferentiableAt ℝ F₀ (fun _ ↦ xbar)) :
    IsSpectrallyLocallyAsymptoticallyStable F₀ xbar ↔ ∃ m : ℕ,
      (Dynamics.delayCharPoly (Dynamics.delayGrad F₀ (fun _ ↦ xbar)) m).l1Norm < 2 := by
  rw [isSpectrallyLocallyAsymptoticallyStable_iff_exists_l1Norm_lt_one hfix hdiff]
  exact exists_congr fun m ↦ by
    rw [delayGrad_delayExpand_const_eq hfix hdiff m, Dynamics.l1Norm_delayCharPoly]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Co-Linearization (Form 2: Sufficient topological LAS)**. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_exists_l1Norm_lt_one
    {F₀ : (Fin (k + 1) → ℝ) → ℝ} {xbar : ℝ} (hfix : Dynamics.IsScalarFixedPt F₀ xbar)
    (hdiff : DifferentiableAt ℝ F₀ (fun _ ↦ xbar)) (hm : ∃ m : ℕ, Dynamics.l1Norm
      (Dynamics.delayGrad (Dynamics.delayExpand F₀ m) (fun _ ↦ xbar)) < 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (Dynamics.delayStepMap F₀) (fun _ ↦ xbar) :=
  Dynamics.isDiscreteLocallyAsymptoticallyStable_delayStepMap_of_exists_l1Norm_lt_one hfix hdiff hm

/-- **Co-Linearization (Form 2: Scalar lag-delay trajectory translation)**. -/
theorem lagDelay_locallyAsymptoticallyStable_of_exists_l1Norm_lt_one
    {F₀ : (Fin (k + 1) → ℝ) → ℝ} {xbar : ℝ} (hfix : Dynamics.IsScalarFixedPt F₀ xbar)
    (hdiff : DifferentiableAt ℝ F₀ (fun _ ↦ xbar)) (hm : ∃ m : ℕ, Dynamics.l1Norm
      (Dynamics.delayGrad (Dynamics.delayExpand F₀ m) (fun _ ↦ xbar)) < 1) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, Dynamics.IsLagDelaySolution F₀ x →
      (∀ j ≤ k, |x j - xbar| < δ) → ∀ n : ℕ, |x n - xbar| < ε) ∧
    ∃ r > 0, ∀ x : ℕ → ℝ, Dynamics.IsLagDelaySolution F₀ x →
      (∀ j ≤ k, |x j - xbar| < r) → Tendsto x atTop (𝓝 xbar) :=
  (isDiscreteLocallyAsymptoticallyStable_delayStepMap_iff_lag F₀ xbar).mp
    (isDiscreteLocallyAsymptoticallyStable_of_exists_l1Norm_lt_one hfix hdiff hm)

/-- **Co-Linearization (Form 3: Hyperbolic topological LAS equivalence)**. -/
theorem isDiscreteLocallyLAS_iff_exists_l1Norm_lt_one_of_hyperbolic
    {F₀ : (Fin (k + 1) → ℝ) → ℝ} {xbar : ℝ}
    (hhyp : Dynamics.IsDiscreteHyperbolicPt (Dynamics.delayStepMap F₀) (fun _ ↦ xbar))
    (hdiff : DifferentiableAt ℝ F₀ (fun _ ↦ xbar)) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (Dynamics.delayStepMap F₀) (fun _ ↦ xbar) ↔
      ∃ m : ℕ, Dynamics.l1Norm
        (Dynamics.delayGrad (Dynamics.delayExpand F₀ m) (fun _ ↦ xbar)) < 1 := by
  have hfix := (isFixedPt_delayStepMap_const_iff F₀ xbar).mp hhyp.isFixedPt
  rw [isDiscreteLocallyLAS_iff_isDiscreteAttractingPt_of_hyperbolic hhyp,
    ← isSpectrallyLocallyAsymptoticallyStable_iff_isDiscreteAttractingPt hdiff,
    isSpectrallyLocallyAsymptoticallyStable_iff_exists_l1Norm_lt_one hfix hdiff]

/-- **Co-Linearization (Form 3, `C¹` hypothesis)**. -/
theorem isDiscreteLocallyLAS_iff_exists_l1Norm_lt_one_of_contDiff_hyperbolic
    {F₀ : (Fin (k + 1) → ℝ) → ℝ} {xbar : ℝ}
    (hhyp : Dynamics.IsDiscreteHyperbolicPt (Dynamics.delayStepMap F₀) (fun _ ↦ xbar))
    (hC1 : ContDiff ℝ 1 F₀) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (Dynamics.delayStepMap F₀) (fun _ ↦ xbar) ↔
      ∃ m : ℕ, Dynamics.l1Norm
        (Dynamics.delayGrad (Dynamics.delayExpand F₀ m) (fun _ ↦ xbar)) < 1 :=
  isDiscreteLocallyLAS_iff_exists_l1Norm_lt_one_of_hyperbolic hhyp
    (hC1.differentiable one_ne_zero _)

/-- **Co-Linearization (Form 3: Hyperbolic scalar-trajectory LAS equivalence)**. -/
theorem lagDelay_locallyAsymptoticallyStable_iff_exists_l1Norm_lt_one_of_hyperbolic
    {F₀ : (Fin (k + 1) → ℝ) → ℝ} {xbar : ℝ}
    (hhyp : Dynamics.IsDiscreteHyperbolicPt (Dynamics.delayStepMap F₀) (fun _ ↦ xbar))
    (hdiff : DifferentiableAt ℝ F₀ (fun _ ↦ xbar)) :
    ((∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, Dynamics.IsLagDelaySolution F₀ x →
      (∀ j ≤ k, |x j - xbar| < δ) → ∀ n : ℕ, |x n - xbar| < ε) ∧
      ∃ r > 0, ∀ x : ℕ → ℝ, Dynamics.IsLagDelaySolution F₀ x →
        (∀ j ≤ k, |x j - xbar| < r) → Tendsto x atTop (𝓝 xbar)) ↔ ∃ m : ℕ, Dynamics.l1Norm
      (Dynamics.delayGrad (Dynamics.delayExpand F₀ m) (fun _ ↦ xbar)) < 1 :=
  (isDiscreteLocallyAsymptoticallyStable_delayStepMap_iff_lag F₀ xbar).symm.trans
    (isDiscreteLocallyLAS_iff_exists_l1Norm_lt_one_of_hyperbolic hhyp hdiff)
end CoLinearization

/-! ### 4. Theorems 4.2 & 4.3 (`Th-GlobalStability` and `Th-GlobalStability-Main2`) -/

section MixedMonotoneGlobalStability
variable {k : ℕ}

/-- **Weak-inequality mixed-monotone global stability** on an order-connected set `V ⊆ ℝ`. -/
theorem globalAttractor_of_tauMonotone_le
    {F₀ : (Fin (k + 1) → ℝ) → ℝ} {V : Set ℝ} {τ : Fin (k + 1) → Bool} {xbar : ℝ}
    (hV : V.OrdConnected) (hcont : ContinuousOn F₀ (Set.univ.pi fun _ : Fin (k + 1) ↦ V))
    (hmono : Dynamics.IsTauMonotoneOn τ F₀ V)
    (huniq_fix : ∀ y ∈ V, Dynamics.IsScalarFixedPt F₀ y → y = xbar)
    (hno_pseudo : Dynamics.HasNoPseudoFixedPtsOn τ F₀ V)
    (hbox : ∀ X₀ : Fin (k + 1) → ℝ, (∀ i : Fin (k + 1), X₀ i ∈ V) →
      ∃ a b : ℝ, a ∈ V ∧ b ∈ V ∧ a ≤ b ∧
        a ≤ F₀ (Dynamics.tauLowerVertex τ a b) ∧ F₀ (Dynamics.tauUpperVertex τ a b) ≤ b ∧
        Dynamics.OrthantLE τ (Dynamics.tauLowerVertex τ a b) X₀ ∧
        Dynamics.OrthantLE τ X₀ (Dynamics.tauUpperVertex τ a b))
    {x : ℕ → ℝ} (hx : Dynamics.IsLagDelaySolution F₀ x) (hinit : ∀ j ≤ k, x j ∈ V) :
    (∀ n : ℕ, x n ∈ V) ∧ Tendsto x atTop (𝓝 xbar) := by
  have hmaps : Set.MapsTo F₀ (Set.univ.pi fun _ : Fin (k + 1) ↦ V) V := fun X₀ hX₀ ↦ by
    obtain ⟨a, b, ha, hb, _, hla, hub, hlo, hup⟩ := hbox X₀ fun i ↦ hX₀ i trivial
    exact hV.out ha hb ⟨hla.trans (hmono (Dynamics.tauLowerVertex_mem_pi τ ha hb) hX₀ hlo),
      (hmono hX₀ (Dynamics.tauUpperVertex_mem_pi τ ha hb) hup).trans hub⟩
  have hx_mem (n : ℕ) : x n ∈ V := by rw [lagDelayOrbit_eq_of_sol hx]; exact
    Dynamics.lagDelayOrbit_mem_of_mapsTo hmaps (fun i ↦ hinit (k - i.1) (Nat.sub_le k i.1)) n
  exact ⟨hx_mem, Dynamics.tendsto_of_isLagDelaySolution_tauMonotone (Nat.succ_pos k) hV hcont hmono
    (fun y hy hfy ↦ huniq_fix y hy hfy) hno_pseudo (fun X₀ hX₀ ↦ by
      obtain ⟨a, b, ha, hb, hab, hla, hub, hlo, hup⟩ := hbox X₀ hX₀
      exact ⟨a, ha, b, hb, hab, hla, hub, hlo, hup⟩)
    hx ⟨0, fun j hj ↦ by simpa only [Nat.zero_add] using hinit j (Nat.lt_succ_iff.mp hj)⟩⟩

/-- **Global attractivity of `F₀` under mixed monotonicity (`Th-GlobalStability`)**. -/
theorem globalAttractor_of_tauMonotone
    {F₀ : (Fin (k + 1) → ℝ) → ℝ} {V : Set ℝ} {τ : Fin (k + 1) → Bool} {xbar : ℝ}
    (hV : V.OrdConnected) (hcont : ContinuousOn F₀ (Set.univ.pi fun _ : Fin (k + 1) ↦ V))
    (hmono : Dynamics.IsTauMonotoneOn τ F₀ V)
    (huniq_fix : ∀ y ∈ V, Dynamics.IsScalarFixedPt F₀ y → y = xbar)
    (hno_pseudo : Dynamics.HasNoPseudoFixedPtsOn τ F₀ V)
    (hbox : ∀ X₀ : Fin (k + 1) → ℝ, (∀ i : Fin (k + 1), X₀ i ∈ V) →
      ∃ a b : ℝ, a ∈ V ∧ b ∈ V ∧ a ≤ b ∧
        a < F₀ (Dynamics.tauLowerVertex τ a b) ∧ F₀ (Dynamics.tauUpperVertex τ a b) < b ∧
        Dynamics.OrthantLE τ (Dynamics.tauLowerVertex τ a b) X₀ ∧
        Dynamics.OrthantLE τ X₀ (Dynamics.tauUpperVertex τ a b))
    {x : ℕ → ℝ} (hx : Dynamics.IsLagDelaySolution F₀ x) (hinit : ∀ j ≤ k, x j ∈ V) :
    (∀ n : ℕ, x n ∈ V) ∧ Tendsto x atTop (𝓝 xbar) :=
  globalAttractor_of_tauMonotone_le hV hcont hmono huniq_fix hno_pseudo
    (fun X₀ hX₀ ↦ by
      obtain ⟨a, b, ha, hb, hab, hla, hub, hlo, hup⟩ := hbox X₀ hX₀
      exact ⟨a, b, ha, hb, hab, hla.le, hub.le, hlo, hup⟩) hx hinit

/-- Orientation extension on `Fin (k + 1 + m) → Bool` for `delayExpandPadded`. -/
def delayExpandTau {k m : ℕ} (τ_pre : Fin m → Bool) (τ : Fin (k + 1) → Bool) :
    Fin (k + 1 + m) → Bool :=
  fun idx ↦ if h : idx.1 < m then τ_pre ⟨idx.1, h⟩ else τ ⟨idx.1 - m, by omega⟩

@[simp, grind =]
theorem delayExpandTau_apply {k m : ℕ} (τ_pre : Fin m → Bool) (τ : Fin (k + 1) → Bool)
    (idx : Fin (k + 1 + m)) : delayExpandTau τ_pre τ idx =
      if h : idx.1 < m then τ_pre ⟨idx.1, h⟩ else τ ⟨idx.1 - m, by omega⟩ := rfl

lemma delayExpandTau_add {k m : ℕ} (τ_pre : Fin m → Bool) (τ : Fin (k + 1) → Bool)
    (j : Fin (k + 1)) : delayExpandTau τ_pre τ ⟨m + j.1, by omega⟩ = τ j := by
  rw [delayExpandTau_apply, dite_eq_right (by dsimp; omega)]; congr 1; ext; dsimp; omega

private lemma delayExpandPadded_tauLowerVertex {k m : ℕ} (F₀ : (Fin (k + 1) → ℝ) → ℝ)
    (τ_pre : Fin m → Bool) (τ : Fin (k + 1) → Bool) (a b : ℝ) :
    Dynamics.delayExpandPadded F₀ m (Dynamics.tauLowerVertex (delayExpandTau τ_pre τ) a b) =
      Dynamics.delayExpand F₀ m (Dynamics.tauLowerVertex τ a b) := by
  rw [Dynamics.delayExpandPadded_def]; congr 1; ext j
  simp only [Dynamics.tauLowerVertex_apply, delayExpandTau_add]

private lemma delayExpandPadded_tauUpperVertex {k m : ℕ} (F₀ : (Fin (k + 1) → ℝ) → ℝ)
    (τ_pre : Fin m → Bool) (τ : Fin (k + 1) → Bool) (a b : ℝ) :
    Dynamics.delayExpandPadded F₀ m (Dynamics.tauUpperVertex (delayExpandTau τ_pre τ) a b) =
      Dynamics.delayExpand F₀ m (Dynamics.tauUpperVertex τ a b) := by
  rw [Dynamics.delayExpandPadded_def]; congr 1; ext j
  simp only [Dynamics.tauUpperVertex_apply, delayExpandTau_add]

/-- Continuity of `delayExpand F₀ m` on `V^(k+1)` lifts to `delayExpandPadded F₀ m`. -/
theorem continuousOn_delayExpandPadded {F₀ : (Fin (k + 1) → ℝ) → ℝ} {V : Set ℝ} {m : ℕ}
    (hcont : ContinuousOn (Dynamics.delayExpand F₀ m) (Set.univ.pi fun _ : Fin (k + 1) ↦ V)) :
    ContinuousOn (Dynamics.delayExpandPadded F₀ m) (Set.univ.pi fun _ : Fin (k + 1 + m) ↦ V) :=
  hcont.comp (continuous_pi fun j : Fin (k + 1) ↦
    continuous_apply (⟨m + j.1, by omega⟩ : Fin (k + 1 + m))).continuousOn fun u hu j _ ↦
      hu _ trivial

/-- `IsTauMonotoneOn` equivalence between `delayExpandPadded F₀ m` and `delayExpand F₀ m`. -/
theorem isTauMonotoneOn_delayExpandPadded_iff {F₀ : (Fin (k + 1) → ℝ) → ℝ} {V : Set ℝ}
    {m : ℕ} (τ_pre : Fin m → Bool) (τ : Fin (k + 1) → Bool) :
    Dynamics.IsTauMonotoneOn (delayExpandTau τ_pre τ) (Dynamics.delayExpandPadded F₀ m) V ↔
      Dynamics.IsTauMonotoneOn τ (Dynamics.delayExpand F₀ m) V := by
  simp only [Dynamics.isTauMonotoneOn_iff, Dynamics.orthantLE_iff_ite,
    Dynamics.delayExpandPadded_def]
  refine ⟨fun hpad u hu v hv hle ↦ ?_, fun hm u hu v hv hle ↦ hm (fun j _ ↦ hu _ trivial)
    (fun j _ ↦ hv _ trivial) fun j ↦ by
      simpa only [delayExpandTau_add] using hle ⟨m + j.1, by omega⟩⟩
  let u' : Fin (k + 1 + m) → ℝ := fun i ↦ if h : i.1 < m then u 0 else u ⟨i.1 - m, by omega⟩
  let v' : Fin (k + 1 + m) → ℝ := fun i ↦ if h : i.1 < m then u 0 else v ⟨i.1 - m, by omega⟩
  have hu' : u' ∈ Set.univ.pi fun _ : Fin (k + 1 + m) ↦ V := fun i _ ↦ by
    dsimp [u']; split_ifs; exacts [hu 0 trivial, hu _ trivial]
  have hv' : v' ∈ Set.univ.pi fun _ : Fin (k + 1 + m) ↦ V := fun i _ ↦ by
    dsimp [v']; split_ifs; exacts [hu 0 trivial, hv _ trivial]
  have hle' : ∀ idx : Fin (k + 1 + m), if delayExpandTau τ_pre τ idx = true then
      u' idx ≤ v' idx else v' idx ≤ u' idx := fun idx ↦ by
    by_cases h : idx.1 < m
    · simp only [u', v', delayExpandTau_apply, h, ↓reduceDIte]; split_ifs <;> exact le_rfl
    · simp only [u', v', delayExpandTau_apply, h, ↓reduceDIte]; exact hle ⟨idx.1 - m, by omega⟩
  have hpu : (fun j : Fin (k + 1) ↦ u' ⟨m + j.1, by omega⟩) = u := by
    ext j; dsimp [u']; rw [dite_eq_right (by omega)]; congr 1; ext; dsimp; omega
  have hpv : (fun j : Fin (k + 1) ↦ v' ⟨m + j.1, by omega⟩) = v := by
    ext j; dsimp [v']; rw [dite_eq_right (by omega)]; congr 1; ext; dsimp; omega
  have hres := hpad hu' hv' hle'; rwa [hpu, hpv] at hres

/-- `HasNoPseudoFixedPtsOn` equivalence between `delayExpandPadded F₀ m` and `delayExpand F₀ m`. -/
theorem hasNoPseudoFixedPtsOn_delayExpandPadded_iff {F₀ : (Fin (k + 1) → ℝ) → ℝ} {V : Set ℝ}
    {m : ℕ} (τ_pre : Fin m → Bool) (τ : Fin (k + 1) → Bool) :
    Dynamics.HasNoPseudoFixedPtsOn (delayExpandTau τ_pre τ) (Dynamics.delayExpandPadded F₀ m) V ↔
      Dynamics.HasNoPseudoFixedPtsOn τ (Dynamics.delayExpand F₀ m) V := by
  simp only [Dynamics.hasNoPseudoFixedPtsOn_iff_le,
    delayExpandPadded_tauLowerVertex, delayExpandPadded_tauUpperVertex]

/-- **Expanded mixed-monotone global stability (`Th-GlobalStability-Main2`, Part A, padded)**. -/
theorem globalAttractor_of_tauMonotone_delayExpandPadded
    {F₀ : (Fin (k + 1) → ℝ) → ℝ} {V : Set ℝ} {m : ℕ} {τ_star : Fin (k + 1 + m) → Bool} {xbar : ℝ}
    (hV : V.OrdConnected) (hmaps : Set.MapsTo F₀ (Set.univ.pi fun _ : Fin (k + 1) ↦ V) V)
    (hcont : ContinuousOn (Dynamics.delayExpandPadded F₀ m)
      (Set.univ.pi fun _ : Fin (k + 1 + m) ↦ V))
    (hmono : Dynamics.IsTauMonotoneOn τ_star (Dynamics.delayExpandPadded F₀ m) V)
    (huniq_fix : ∀ y ∈ V, Dynamics.IsScalarFixedPt (Dynamics.delayExpandPadded F₀ m) y → y = xbar)
    (hno_pseudo : Dynamics.HasNoPseudoFixedPtsOn τ_star (Dynamics.delayExpandPadded F₀ m) V)
    (hbox : ∀ Y₀ : Fin (k + 1 + m) → ℝ, (∀ i : Fin (k + 1 + m), Y₀ i ∈ V) →
      ∃ a b : ℝ, a ∈ V ∧ b ∈ V ∧ a ≤ b ∧
        a < Dynamics.delayExpandPadded F₀ m (Dynamics.tauLowerVertex τ_star a b) ∧
        Dynamics.delayExpandPadded F₀ m (Dynamics.tauUpperVertex τ_star a b) < b ∧
        Dynamics.OrthantLE τ_star (Dynamics.tauLowerVertex τ_star a b) Y₀ ∧
        Dynamics.OrthantLE τ_star Y₀ (Dynamics.tauUpperVertex τ_star a b))
    {x : ℕ → ℝ} (hx : Dynamics.IsLagDelaySolution F₀ x) (hinit : ∀ j ≤ k, x j ∈ V) :
    (∀ n : ℕ, x n ∈ V) ∧ Tendsto x atTop (𝓝 xbar) := by
  have hx_mem (n : ℕ) : x n ∈ V := by rw [lagDelayOrbit_eq_of_sol hx]; exact
    Dynamics.lagDelayOrbit_mem_of_mapsTo hmaps (fun i ↦ hinit (k - i.1) (Nat.sub_le k i.1)) n
  have hx_pad : Dynamics.IsLagDelaySolution (Dynamics.delayExpandPadded F₀ m) x := fun n ↦ by
    rw [Dynamics.delayExpandPadded_solution_of_rec (lagRec_of_sol hx) m n]; congr 1; ext j; congr 1
    omega
  exact ⟨hx_mem, Dynamics.tendsto_of_isLagDelaySolution_tauMonotone (by omega : 0 < k + 1 + m)
    hV hcont hmono (fun y hy hfy ↦ huniq_fix y hy hfy) hno_pseudo (fun Y₀ hY₀ ↦ by
      obtain ⟨a, b, ha, hb, hab, hla, hub, hlo, hup⟩ := hbox Y₀ hY₀
      exact ⟨a, ha, b, hb, hab, hla.le, hub.le, hlo, hup⟩)
    hx_pad ⟨0, fun j _ ↦ by simpa only [Nat.zero_add] using hx_mem j⟩⟩

/-- **Expanded mixed-monotone global stability (`Th-GlobalStability-Main2`, Part B, direct)**. -/
theorem globalAttractor_of_tauMonotone_delayExpand
    {F₀ : (Fin (k + 1) → ℝ) → ℝ} {V : Set ℝ} {m : ℕ} {τ : Fin (k + 1) → Bool} {xbar : ℝ}
    (hV : V.OrdConnected) (hmaps : Set.MapsTo F₀ (Set.univ.pi fun _ : Fin (k + 1) ↦ V) V)
    (hcont : ContinuousOn (Dynamics.delayExpand F₀ m) (Set.univ.pi fun _ : Fin (k + 1) ↦ V))
    (hmono : Dynamics.IsTauMonotoneOn τ (Dynamics.delayExpand F₀ m) V)
    (huniq_fix : ∀ y ∈ V, Dynamics.IsScalarFixedPt (Dynamics.delayExpand F₀ m) y → y = xbar)
    (hno_pseudo : Dynamics.HasNoPseudoFixedPtsOn τ (Dynamics.delayExpand F₀ m) V)
    (hbox : ∀ X₀ : Fin (k + 1) → ℝ, (∀ i : Fin (k + 1), X₀ i ∈ V) →
      ∃ a b : ℝ, a ∈ V ∧ b ∈ V ∧ a ≤ b ∧
        a < Dynamics.delayExpand F₀ m (Dynamics.tauLowerVertex τ a b) ∧
        Dynamics.delayExpand F₀ m (Dynamics.tauUpperVertex τ a b) < b ∧
        Dynamics.OrthantLE τ (Dynamics.tauLowerVertex τ a b) X₀ ∧
        Dynamics.OrthantLE τ X₀ (Dynamics.tauUpperVertex τ a b))
    {x : ℕ → ℝ} (hx : Dynamics.IsLagDelaySolution F₀ x) (hinit : ∀ j ≤ k, x j ∈ V) :
    (∀ n : ℕ, x n ∈ V) ∧ Tendsto x atTop (𝓝 xbar) := by
  cases k with
  | zero =>
    have hx_mem (n : ℕ) : x n ∈ V := by rw [lagDelayOrbit_eq_of_sol hx]; exact
      Dynamics.lagDelayOrbit_mem_of_mapsTo hmaps (fun i ↦ hinit (0 - i.1) (by omega)) n
    have hstep_m (n : ℕ) : x (n + (m + 1)) = Dynamics.delayExpand F₀ m (fun _ : Fin 1 ↦ x n) := by
      simpa [show n + (0 + 1 + m) = n + (m + 1) by omega, show (fun j : Fin 1 ↦ x (n + (0 - j.1))) =
        fun _ : Fin 1 ↦ x n by ext j; simp] using
        Dynamics.delayExpand_solution_of_rec (lagRec_of_sol hx) m n
    have hres_lim (r : Fin (m + 1)) :
        Tendsto (fun q : ℕ ↦ x (q * (m + 1) + r.1)) atTop (𝓝 xbar) := by
      let zr : ℕ → ℝ := fun q ↦ x (q * (m + 1) + r.1)
      have hzr_sol : Dynamics.IsLagDelaySolution (Dynamics.delayExpand F₀ m) zr := fun q ↦ by
        dsimp [zr]; rw [show q + (0 + 1) = q + 1 by rfl,
          show (q + 1) * (m + 1) + r.1 = (q * (m + 1) + r.1) + (m + 1) by ring, hstep_m]
        congr 1; ext j; simp [Fin.fin_one_eq_zero j]
      exact (globalAttractor_of_tauMonotone hV hcont hmono huniq_fix hno_pseudo hbox hzr_sol
        fun j hj ↦ by obtain rfl := Nat.eq_zero_of_le_zero hj; exact hx_mem _).2
    refine ⟨hx_mem, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    choose N hN using fun r : Fin (m + 1) ↦ Metric.tendsto_atTop.mp (hres_lim r) ε hε
    refine ⟨(Finset.univ.sup' Finset.univ_nonempty N) * (m + 1) + (m + 1), fun n hn ↦ ?_⟩
    let q := n / (m + 1); let r : Fin (m + 1) := ⟨n % (m + 1), Nat.mod_lt n (Nat.succ_pos m)⟩
    have hqr : q * (m + 1) + r.1 = n := by dsimp [q, r]; rw [Nat.mul_comm, Nat.div_add_mod]
    rw [← hqr]; exact hN r q ((Finset.le_sup' N (Finset.mem_univ r)).trans
      ((Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr (le_trans (Nat.le_add_right _ (m + 1)) hn)))
  | succ k' =>
    let τ_pre : Fin m → Bool := fun _ ↦ τ 0
    refine globalAttractor_of_tauMonotone_delayExpandPadded hV hmaps
      (continuousOn_delayExpandPadded hcont) ((isTauMonotoneOn_delayExpandPadded_iff τ_pre τ).mpr
        hmono) (fun y hy hfy ↦ huniq_fix y hy
        ((Dynamics.isScalarFixedPt_delayExpandPadded_iff F₀ m y).mp hfy))
      ((hasNoPseudoFixedPtsOn_delayExpandPadded_iff τ_pre τ).mpr hno_pseudo) (fun Y₀ hY₀ ↦ by
        let u_min := Finset.univ.inf' Finset.univ_nonempty Y₀
        let u_max := Finset.univ.sup' Finset.univ_nonempty Y₀
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty Y₀
        obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty Y₀
        let X₀ : Fin (k' + 2) → ℝ := fun j ↦ if j.1 = 0 then u_min else u_max
        obtain ⟨a, b, ha, hb, hab, hla, hub, hlo, hup⟩ := hbox X₀ fun j ↦ by
          dsimp [X₀, u_min, u_max]; split_ifs; exacts [hi₀ ▸ hY₀ i₀, hi₁ ▸ hY₀ i₁]
        have hX₀_icc := Dynamics.orthantLE_tauLowerVertex_iff.mp ⟨hlo, hup⟩
        have ha_min : a ≤ u_min := by simpa [X₀] using (hX₀_icc ⟨0, Nat.succ_pos _⟩).1
        have hb_max : u_max ≤ b := by simpa [X₀] using (hX₀_icc ⟨1, by omega⟩).2
        obtain ⟨hlo', hup'⟩ := (@Dynamics.orthantLE_tauLowerVertex_iff (k' + 1 + 1 + m)
          (delayExpandTau τ_pre τ) a b Y₀).mpr fun i ↦
            ⟨ha_min.trans (Finset.inf'_le Y₀ (Finset.mem_univ i)),
              (Finset.le_sup' Y₀ (Finset.mem_univ i)).trans hb_max⟩
        exact ⟨a, b, ha, hb, hab, by simpa only [delayExpandPadded_tauLowerVertex] using hla,
          by simpa only [delayExpandPadded_tauUpperVertex] using hub, hlo', hup'⟩) hx hinit

/-- Variant of `globalAttractor_of_tauMonotone_delayExpand` using leading-argument monotonicity. -/
theorem globalAttractor_of_tauMonotone_delayExpand_of_monotone_first
    {F₀ : (Fin (k + 1) → ℝ) → ℝ} {V : Set ℝ} {m : ℕ} {τ : Fin (k + 1) → Bool} {xbar : ℝ}
    (hV : V.OrdConnected) (hmaps : Set.MapsTo F₀ (Set.univ.pi fun _ : Fin (k + 1) ↦ V) V)
    (hcont : ContinuousOn (Dynamics.delayExpand F₀ m) (Set.univ.pi fun _ : Fin (k + 1) ↦ V))
    (hmono : Dynamics.IsTauMonotoneOn τ (Dynamics.delayExpand F₀ m) V)
    (hmono_first : ∀ j < m, ∀ z ∈ V,
      MonotoneOn (fun t : ℝ ↦ Dynamics.delayExpand F₀ j (Fin.cons t (fun _ : Fin k ↦ z))) V)
    (huniq_fix : ∀ y ∈ V, Dynamics.IsScalarFixedPt F₀ y → y = xbar)
    (hno_pseudo : Dynamics.HasNoPseudoFixedPtsOn τ (Dynamics.delayExpand F₀ m) V)
    (hbox : ∀ X₀ : Fin (k + 1) → ℝ, (∀ i : Fin (k + 1), X₀ i ∈ V) →
      ∃ a b : ℝ, a ∈ V ∧ b ∈ V ∧ a ≤ b ∧
        a < Dynamics.delayExpand F₀ m (Dynamics.tauLowerVertex τ a b) ∧
        Dynamics.delayExpand F₀ m (Dynamics.tauUpperVertex τ a b) < b ∧
        Dynamics.OrthantLE τ (Dynamics.tauLowerVertex τ a b) X₀ ∧
        Dynamics.OrthantLE τ X₀ (Dynamics.tauUpperVertex τ a b))
    {x : ℕ → ℝ} (hx : Dynamics.IsLagDelaySolution F₀ x) (hinit : ∀ j ≤ k, x j ∈ V) :
    (∀ n : ℕ, x n ∈ V) ∧ Tendsto x atTop (𝓝 xbar) :=
  globalAttractor_of_tauMonotone_delayExpand hV hmaps hcont hmono
    (fun y hy hfy ↦ huniq_fix y hy (isScalarFixedPt_of_isScalarFixedPt_delayExpand_on
      hmaps hmono_first hy hfy)) hno_pseudo hbox hx hinit
end MixedMonotoneGlobalStability

/-! ### 5. Concrete `C¹` 2-lag nonlinear witness on `[0, ∞)` -/
section ConcreteWitness
/-- Concrete `C¹` 2-lag witness `F₀(u₀, u₁) = (3/4) u₀ + (1/2) / (1 + u₁⁴)` on `[0, ∞)`. -/
noncomputable def witnessOp (u : Fin 2 → ℝ) : ℝ :=
  (3 / 4 : ℝ) * u 0 + (1 / 2 : ℝ) * (1 / (1 + u 1 ^ 4))
@[simp, grind =]
theorem witnessOp_apply (u : Fin 2 → ℝ) :
    witnessOp u = (3 / 4 : ℝ) * u 0 + (1 / 2 : ℝ) * (1 / (1 + u 1 ^ 4)) := rfl
private lemma one_add_pow_four_pos (t : ℝ) : 0 < 1 + t ^ 4 := by
  have : 0 ≤ (t ^ 2) ^ 2 := sq_nonneg _; linarith [show t ^ 4 = (t ^ 2) ^ 2 by ring]
private lemma one_add_pow_four_ne_zero (t : ℝ) : 1 + t ^ 4 ≠ 0 := (one_add_pow_four_pos t).ne'

/-- `witnessOp` is `C¹` (`ContDiff ℝ 1`) on all of `Fin 2 → ℝ`. -/
theorem contDiff_witnessOp : ContDiff ℝ 1 witnessOp :=
  (contDiff_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (0 : Fin 2)).contDiff).add
    (contDiff_const.mul (contDiff_const.div (contDiff_const.add
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (1 : Fin 2)).contDiff.pow 4))
      fun u ↦ one_add_pow_four_ne_zero (u 1)))

/-- `witnessOp` maps `[0, ∞)²` into `[0, ∞)`. -/
theorem mapsTo_witnessOp :
    Set.MapsTo witnessOp (Set.univ.pi fun _ : Fin 2 ↦ Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) := by
  intro u hu; change 0 ≤ (3 / 4 : ℝ) * u 0 + (1 / 2 : ℝ) * (1 / (1 + u 1 ^ 4))
  have hu0 : 0 ≤ u 0 := hu 0 trivial; have hden := one_add_pow_four_pos (u 1); positivity

private lemma eq_one_of_witness_rec {x a : ℝ} (hx : 0 ≤ x) (ha : a < 1)
    (heq : a * x + (2 * (1 - a)) * (1 / (1 + x ^ 4)) = x) : x = 1 := by
  have hden := one_add_pow_four_ne_zero x
  have hmul : a * x * (1 + x ^ 4) + 2 * (1 - a) = x * (1 + x ^ 4) := by
    have := congrArg (· * (1 + x ^ 4)) heq; field_simp [hden] at this ⊢; linarith
  have hfac : (1 - a) * (x - 1) * (x ^ 4 + x ^ 3 + x ^ 2 + x + 2) = 0 := by linarith
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha.ne'
  have hpos : 0 < x ^ 4 + x ^ 3 + x ^ 2 + x + 2 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos.ne')).resolve_left
    h1a)

/-- Exact characterization of scalar fixed points of `witnessOp` on `[0, ∞)`: `x = 1`. -/
theorem isScalarFixedPt_witnessOp_iff {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    Dynamics.IsScalarFixedPt witnessOp x ↔ x = 1 := by
  rw [Dynamics.isScalarFixedPt_iff, witnessOp_apply]
  exact ⟨fun h ↦ eq_one_of_witness_rec hx (a := 3 / 4) (by norm_num) (by linarith),
    fun h ↦ by subst h; norm_num⟩

/-- Formula for `delayExpand witnessOp 1 u` on `Fin 2 → ℝ`. -/
theorem delayExpand_witnessOp_one_apply (u : Fin 2 → ℝ) :
    Dynamics.delayExpand witnessOp 1 u = (9 / 16 : ℝ) * u 0 + (1 / 2 : ℝ) * (1 / (1 + u 0 ^ 4)) +
      (3 / 8 : ℝ) * (1 / (1 + u 1 ^ 4)) := by
  simp only [delayExpand_one_eq, witnessOp_apply]
  change (3 / 4 : ℝ) * ((3 / 4 : ℝ) * u 0 + (1 / 2 : ℝ) * (1 / (1 + u 1 ^ 4))) +
    (1 / 2 : ℝ) * (1 / (1 + u 0 ^ 4)) = _; ring

/-- Scalar fixed points of `delayExpand witnessOp 1` on `[0, ∞)` satisfy `x = 1`. -/
theorem isScalarFixedPt_delayExpand_witnessOp_one_iff {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    Dynamics.IsScalarFixedPt (Dynamics.delayExpand witnessOp 1) x ↔ x = 1 := by
  rw [Dynamics.isScalarFixedPt_iff, delayExpand_witnessOp_one_apply]
  exact ⟨fun h ↦ eq_one_of_witness_rec hx (a := 9 / 16) (by norm_num) (by linarith),
    fun h ↦ by subst h; norm_num⟩

private lemma differentiableAt_witnessOp_one : DifferentiableAt ℝ witnessOp (fun _ ↦ 1) :=
  contDiff_witnessOp.differentiable one_ne_zero _

/-- Gradient of `witnessOp` at `(1, 1)` is `![3/4, -1/2]`. -/
theorem delayGrad_witnessOp_one :
    Dynamics.delayGrad witnessOp (fun _ ↦ 1) = ![3 / 4, -(1 / 2)] := by
  ext j; rw [delayGrad_const_apply_eq_deriv differentiableAt_witnessOp_one]; fin_cases j
  · change deriv (fun t : ℝ ↦ witnessOp (Function.update (fun _ ↦ 1) (0 : Fin 2) t)) 1 = _
    rw [show (fun t : ℝ ↦ witnessOp (Function.update (fun _ ↦ 1) (0 : Fin 2) t)) =
        fun t ↦ (3 / 4 : ℝ) * t + 1 / 4 from funext fun t ↦ by simp [witnessOp_apply]; norm_num,
      (by simpa using ((hasDerivAt_id (1 : ℝ)).const_mul (3 / 4 : ℝ)).add_const (1 / 4 : ℝ) :
        HasDerivAt (fun t : ℝ ↦ (3 / 4 : ℝ) * t + 1 / 4) (3 / 4 : ℝ) 1).deriv]; norm_num
  · change deriv (fun t : ℝ ↦ witnessOp (Function.update (fun _ ↦ 1) (1 : Fin 2) t)) 1 = _
    have hd : HasDerivAt (fun t ↦ (3 / 4 : ℝ) + (1 / 2 : ℝ) * (1 + t ^ 4)⁻¹) (-(1 / 2 : ℝ)) 1 := by
      have hpow : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 4) 4 1 := by
        simpa using (hasDerivAt_pow 4 (1 : ℝ)).const_add 1
      convert ((HasDerivAt.inv hpow (by norm_num)).const_mul (1 / 2 : ℝ)).const_add (3 / 4 : ℝ)
        using 1; norm_num
    rw [show (fun t : ℝ ↦ witnessOp (Function.update (fun _ ↦ 1) (1 : Fin 2) t)) =
        fun t ↦ (3 / 4 : ℝ) + (1 / 2 : ℝ) * (1 + t ^ 4)⁻¹ from
      funext fun t ↦ by simp [witnessOp_apply, one_div], hd.deriv]; norm_num

/-- The `m = 0` $\ell^1$ test fails for `witnessOp` at `(1, 1)` since `‖∇ F₀(1, 1)‖₁ = 5/4 > 1`. -/
theorem l1Norm_delayGrad_witnessOp_one :
    Dynamics.l1Norm (Dynamics.delayGrad witnessOp (fun _ ↦ 1)) = 5 / 4 := by
  rw [delayGrad_witnessOp_one, Dynamics.l1Norm_def, Fin.sum_univ_two]; norm_num

/-- Gradient of `delayExpand witnessOp 1` at `(1, 1)` is `![1/16, -3/8]`. -/
theorem delayGrad_delayExpand_witnessOp_one :
    Dynamics.delayGrad (Dynamics.delayExpand witnessOp 1) (fun _ ↦ 1) = ![1 / 16, -(3 / 8)] := by
  rw [delayGrad_delayExpand_const_eq ((isScalarFixedPt_witnessOp_iff (by norm_num)).mpr rfl)
    differentiableAt_witnessOp_one 1, delayGrad_witnessOp_one]
  ext j; fin_cases j
  · change Dynamics.delayExpandCoeffs ![3 / 4, -(1 / 2)] 1 (Fin.castSucc (0 : Fin 1)) = _
    rw [Dynamics.delayExpandCoeffs_succ_castSucc, Dynamics.delayExpandCoeffs_zero]; norm_num
  · change Dynamics.delayExpandCoeffs ![3 / 4, -(1 / 2)] 1 (Fin.last 1) = _
    rw [Dynamics.delayExpandCoeffs_succ_last, Dynamics.delayExpandCoeffs_zero]; simp [Fin.last]
    norm_num

/-- The `m = 1` $\ell^1$ norm is `7/16 < 1`, so `Co-Linearization` certifies local stability. -/
theorem l1Norm_delayGrad_delayExpand_witnessOp_one :
    Dynamics.l1Norm (Dynamics.delayGrad (Dynamics.delayExpand witnessOp 1) (fun _ ↦ 1)) =
      7 / 16 := by
  rw [delayGrad_delayExpand_witnessOp_one, Dynamics.l1Norm_def, Fin.sum_univ_two]; norm_num

/-- Local asymptotic stability of `delayStepMap witnessOp` at `(1, 1)` via `m = 1`. -/
theorem isDiscreteLocallyAsymptoticallyStable_witnessOp :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (Dynamics.delayStepMap witnessOp) (fun _ ↦ 1) :=
  isDiscreteLocallyAsymptoticallyStable_of_exists_l1Norm_lt_one
    ((isScalarFixedPt_witnessOp_iff (by norm_num)).mpr rfl) differentiableAt_witnessOp_one
    ⟨1, by rw [l1Norm_delayGrad_delayExpand_witnessOp_one]; norm_num⟩

/-- `witnessOp` fails `HasNoPseudoFixedPtsOn ![true, false]` on `[0, ∞)`. -/
theorem not_hasNoPseudoFixedPtsOn_witnessOp :
    ¬ Dynamics.HasNoPseudoFixedPtsOn ![true, false] witnessOp (Set.Ici (0 : ℝ)) := by
  let f : ℝ → ℝ := fun t ↦ 2 / (1 + t ^ 4); let g : ℝ → ℝ := fun t ↦ f (f t) - t
  have hfc : Continuous f :=
    continuous_const.div (continuous_const.add (continuous_id.pow 4)) one_add_pow_four_ne_zero
  have hm : (0 : ℝ) ∈ Set.Icc (g (1 / 2)) (g 0) :=
    ⟨by dsimp [g, f]; norm_num, by dsimp [g, f]; norm_num⟩
  obtain ⟨a, ha_icc, ha_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    ((hfc.comp hfc).sub continuous_id).continuousOn hm
  let b := f a; have ha0 : 0 ≤ a := ha_icc.1; have ha_le : a ≤ 1 / 2 := ha_icc.2
  have hb_gt : 1 < b := by
    dsimp [b, f]; rw [one_lt_div (one_add_pow_four_pos a)]
    linarith [pow_le_pow_left₀ ha0 ha_le 4]
  have hfa : witnessOp (Dynamics.tauLowerVertex ![true, false] a b) = a := by
    change (3 / 4 : ℝ) * a + (1 / 2 : ℝ) * (1 / (1 + b ^ 4)) = a
    have hfb : f b = a := by dsimp [b, g] at ha_eq ⊢; linarith
    rw [show 1 / (1 + b ^ 4) = a / 2 by dsimp [f] at hfb; rw [div_eq_mul_inv] at hfb ⊢; linarith]
    ring
  have hfb : witnessOp (Dynamics.tauUpperVertex ![true, false] a b) = b := by
    change (3 / 4 : ℝ) * b + (1 / 2 : ℝ) * (1 / (1 + a ^ 4)) = b
    rw [show 1 / (1 + a ^ 4) = b / 2 by dsimp [b, f]; ring]; ring
  exact fun hno ↦ hno a b ⟨ha0, (by linarith : 0 ≤ b), (by linarith : a < b).ne, hfa, hfb⟩

/-- `delayExpand witnessOp 1` is `![true, false]`-monotone on `[0, ∞)`. -/
theorem isTauMonotoneOn_delayExpand_witnessOp_one :
    Dynamics.IsTauMonotoneOn ![true, false] (Dynamics.delayExpand witnessOp 1)
      (Set.Ici (0 : ℝ)) := by
  let g₁ : ℝ → ℝ := fun t ↦ (9 / 16 : ℝ) * t + (1 / 2 : ℝ) * (1 + t ^ 4)⁻¹
  have hd (t : ℝ) : HasDerivAt g₁ ((9 / 16 : ℝ) - 2 * t ^ 3 / (1 + t ^ 4) ^ 2) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (9 / 16 : ℝ) * s) (9 / 16 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (9 / 16 : ℝ)
    have hp : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 4) (4 * t ^ 3) t := by
      simpa using (hasDerivAt_pow 4 t).const_add 1
    convert h1.add ((HasDerivAt.inv hp (one_add_pow_four_ne_zero t)).const_mul (1 / 2 : ℝ))
      using 1; ring
  have hm : MonotoneOn g₁ (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht; rw [(hd t).deriv]
    have hden : 0 < 16 * (1 + t ^ 4) ^ 2 := by have := one_add_pow_four_pos t; positivity
    have hnum : 0 ≤ 9 * (1 + t ^ 4) ^ 2 - 32 * t ^ 3 := by
      rw [show 9 * (1 + t ^ 4) ^ 2 - 32 * t ^ 3 =
          (3 * t ^ 4 - 1) ^ 2 + 8 * (t - 1) ^ 2 * (3 * t ^ 2 + 2 * t + 1) by ring]
      have : 0 ≤ 3 * t ^ 2 + 2 * t + 1 := by nlinarith [ht.le]
      positivity
    rw [show (9 / 16 : ℝ) - 2 * t ^ 3 / (1 + t ^ 4) ^ 2 =
        (9 * (1 + t ^ 4) ^ 2 - 32 * t ^ 3) / (16 * (1 + t ^ 4) ^ 2) by
      field_simp [one_add_pow_four_ne_zero t]; ring]; exact div_nonneg hnum hden.le
  intro u hu v hv hle; rw [Dynamics.orthantLE_iff_ite] at hle
  have hinv1 := one_div_le_one_div_of_le (one_add_pow_four_pos (v 1))
    (by linarith [pow_le_pow_left₀ (hv 1 trivial) (hle 1) 4] : 1 + v 1 ^ 4 ≤ 1 + u 1 ^ 4)
  rw [delayExpand_witnessOp_one_apply, delayExpand_witnessOp_one_apply]
  have h0 := hm (hu 0 trivial) (hv 0 trivial) (hle 0); dsimp [g₁] at h0
  simp only [one_div] at hinv1 ⊢; linarith

/-- `delayExpand witnessOp 1` has no `![true, false]`-pseudo-fixed points on `[0, ∞)`. -/
theorem hasNoPseudoFixedPtsOn_delayExpand_witnessOp_one :
    Dynamics.HasNoPseudoFixedPtsOn ![true, false] (Dynamics.delayExpand witnessOp 1)
      (Set.Ici (0 : ℝ)) := by
  rw [Dynamics.hasNoPseudoFixedPtsOn_iff_le]; intro a ha b _ hab hfa hfb
  rw [delayExpand_witnessOp_one_apply] at hfa hfb
  change (9 / 16 : ℝ) * a + (1 / 2 : ℝ) * (1 / (1 + a ^ 4)) + (3 / 8 : ℝ) * (1 / (1 + b ^ 4)) =
    a at hfa
  change (9 / 16 : ℝ) * b + (1 / 2 : ℝ) * (1 / (1 + b ^ 4)) + (3 / 8 : ℝ) * (1 / (1 + a ^ 4)) =
    b at hfb
  linarith [one_div_le_one_div_of_le (one_add_pow_four_pos a)
    (by linarith [pow_le_pow_left₀ ha hab 4] : 1 + a ^ 4 ≤ 1 + b ^ 4)]

/-- Enclosing-box covering property `(4.3)` for `delayExpand witnessOp 1` on `[0, ∞)`. -/
theorem box_delayExpand_witnessOp_one (X₀ : Fin 2 → ℝ) (hX₀ : ∀ i : Fin 2, X₀ i ∈ Set.Ici (0 : ℝ)) :
    ∃ a b : ℝ, a ∈ Set.Ici (0 : ℝ) ∧ b ∈ Set.Ici (0 : ℝ) ∧ a ≤ b ∧
      a < Dynamics.delayExpand witnessOp 1 (Dynamics.tauLowerVertex ![true, false] a b) ∧
      Dynamics.delayExpand witnessOp 1 (Dynamics.tauUpperVertex ![true, false] a b) < b ∧
      Dynamics.OrthantLE ![true, false] (Dynamics.tauLowerVertex ![true, false] a b) X₀ ∧
      Dynamics.OrthantLE ![true, false] X₀ (Dynamics.tauUpperVertex ![true, false] a b) := by
  let b := max 3 (max (X₀ 0) (X₀ 1))
  have hb3 : 3 ≤ b := le_max_left _ _; have hb0 : X₀ 0 ≤ b := (le_max_left _ _).trans
    (le_max_right _ _); have hb1 : X₀ 1 ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨0, b, le_rfl, (by linarith : (0 : ℝ) ≤ b), by linarith, ?_, ?_, ?_, ?_⟩
  · rw [delayExpand_witnessOp_one_apply]; have := one_add_pow_four_pos b; dsimp; positivity
  · rw [delayExpand_witnessOp_one_apply]; dsimp
    have : 1 / (1 + b ^ 4) ≤ 1 := (div_le_one (one_add_pow_four_pos b)).mpr
      (by linarith [show (0 : ℝ) ≤ b ^ 4 by positivity])
    rw [show (3 / 8 : ℝ) * (1 / (1 + (0 : ℝ) ^ 4)) = 3 / 8 by norm_num]; linarith
  · rw [Dynamics.orthantLE_iff_ite]; intro i; fin_cases i <;> [exact hX₀ 0; exact hb1]
  · rw [Dynamics.orthantLE_iff_ite]; intro i; fin_cases i <;> [exact hb0; exact hX₀ 1]

/-- **Global attractivity of `witnessOp` on `[0, ∞)`** via `m = 1` mixed monotonicity. -/
theorem tendsto_witnessOp_of_isLagDelaySolution {x : ℕ → ℝ}
    (hx : Dynamics.IsLagDelaySolution witnessOp x) (hinit : ∀ j ≤ 1, 0 ≤ x j) :
    (∀ n : ℕ, 0 ≤ x n) ∧ Tendsto x atTop (𝓝 1) := by
  have hcont : ContinuousOn (Dynamics.delayExpand witnessOp 1)
      (Set.univ.pi fun _ : Fin 2 ↦ Set.Ici (0 : ℝ)) := Continuous.continuousOn <| by
    rw [show Dynamics.delayExpand witnessOp 1 = fun u : Fin 2 → ℝ ↦ (9 / 16 : ℝ) * u 0 +
        (1 / 2 : ℝ) * (1 / (1 + u 0 ^ 4)) + (3 / 8 : ℝ) * (1 / (1 + u 1 ^ 4)) from
      funext delayExpand_witnessOp_one_apply]
    exact ((continuous_const.mul (continuous_apply 0)).add (continuous_const.mul
      (continuous_const.div (continuous_const.add ((continuous_apply 0).pow 4))
        fun u ↦ one_add_pow_four_ne_zero (u 0)))).add (continuous_const.mul
      (continuous_const.div (continuous_const.add ((continuous_apply 1).pow 4))
        fun u ↦ one_add_pow_four_ne_zero (u 1)))
  exact globalAttractor_of_tauMonotone_delayExpand (k := 1) (m := 1) Set.ordConnected_Ici
    mapsTo_witnessOp hcont isTauMonotoneOn_delayExpand_witnessOp_one
    (fun y hy hfy ↦ (isScalarFixedPt_delayExpand_witnessOp_one_iff hy).mp hfy)
    hasNoPseudoFixedPtsOn_delayExpand_witnessOp_one box_delayExpand_witnessOp_one hx hinit
end ConcreteWitness
end Papers.arxiv_2505_11372
