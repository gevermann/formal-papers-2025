module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehanzeb H. Chaudhry, Owen L. Lewis, Md Al
   Amin Molla, "Adjoint-based A Posteriori Error Analysis for Semi-explicit Index-1 and
   Hessenberg Index-2 Differential-Algebraic Equations", arXiv:2507.03712,
   https://arxiv.org/abs/2507.03712, DOI: https://doi.org/10.1007/s10543-026-01155-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03712.Defs
public import Papers.arxiv_2507_03712.OpenCalculus

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Adjoint DAE System, Index Preservation, and Terminal Consistency
Global and piecewise solution predicates for the adjoint differential-algebraic equation (DAE)
system, preservation of index-1 and Hessenberg index-2 structure under small state errors,
consistent terminal conditions for adjoint algebraic variables at `t = T`, and a concrete
counterexample demonstrating the missing time-derivative term in the printed index-2 terminal
condition.
## Main declarations
- `Papers.arxiv_2507_03712`:
  - `IsAdjointDAESol`, `isAdjointDAESol_of_Ico`, `IsPiecewiseAdjointDAESol`,
    `IsAdjointDAESol.toIsPiecewiseAdjointDAESol`.
  - `exists_pos_adjoint_index1_of_norm_sub_lt`, `exists_pos_adjoint_index1_of_true_sol_norm_sub_lt`,
    `exists_pos_adjoint_index2_of_norm_sub_lt`, `exists_pos_adjoint_index2_of_true_sol_norm_sub_lt`,
    `exists_pos_adjoint_index1_of_norm_sub_lt_on`,
    `exists_pos_adjoint_index1_of_true_sol_norm_sub_lt_on`,
    `exists_pos_adjoint_index2_of_norm_sub_lt_on`,
    `exists_pos_adjoint_index2_of_true_sol_norm_sub_lt_on`.
  - `adjointPhiZTerminalIndex1`, `adjointPhiZTerminalIndex1_eq_of_alg`,
    `adjointPhiZTerminalIndex2Repaired`, `adjointPhiZTerminalIndex2Printed`,
    `adjointPhiZTerminalIndex2Repaired_eq_printed_of_deriv_zero`,
    `eq_adjointPhiZTerminalIndex2Repaired_of_isAdjointDAESol`,
    `exists_adjointPhiZTerminalIndex2Printed_discrepancy`,
    `not_forall_adjointPhiZTerminalIndex2Printed`.
## Source correspondence
- `paper_BIT.tex` (`arXiv:2507.03712`):
  - `\label{eq:adj_all_time}`, `\label{subsec:adjoint_dae_general}`:
    `IsAdjointDAESol`, `isAdjointDAESol_of_Ico`, `IsPiecewiseAdjointDAESol`,
    `IsAdjointDAESol.toIsPiecewiseAdjointDAESol`.
  - Theorem at `paper_BIT.tex:427` (index preservation of the adjoint DAE):
    `exists_pos_adjoint_index1_of_norm_sub_lt`, `exists_pos_adjoint_index1_of_true_sol_norm_sub_lt`,
    `exists_pos_adjoint_index2_of_norm_sub_lt`, `exists_pos_adjoint_index2_of_true_sol_norm_sub_lt`,
    `exists_pos_adjoint_index1_of_norm_sub_lt_on`,
    `exists_pos_adjoint_index1_of_true_sol_norm_sub_lt_on`,
    `exists_pos_adjoint_index2_of_norm_sub_lt_on`,
    `exists_pos_adjoint_index2_of_true_sol_norm_sub_lt_on`.
  - `\label{eq:phi_z_final}` (`paper_BIT.tex:416`):
    `adjointPhiZTerminalIndex1`, `adjointPhiZTerminalIndex1_eq_of_alg`,
    `adjointPhiZTerminalIndex2Repaired`, `adjointPhiZTerminalIndex2Printed`,
    `adjointPhiZTerminalIndex2Repaired_eq_printed_of_deriv_zero`,
    `eq_adjointPhiZTerminalIndex2Repaired_of_isAdjointDAESol`,
    `exists_adjointPhiZTerminalIndex2Printed_discrepancy`,
    `not_forall_adjointPhiZTerminalIndex2Printed`.
## Source Notes
- In `\label{eq:phi_z_final}` (`paper_BIT.tex:420`), the printed consistent terminal condition for
  the index-2 adjoint algebraic variable omits the time-derivative term
  `-(\mathrm{d}\bar{f}_z^T/\mathrm{d}t)\phi^{(y)}(T)` arising from differentiating the product
  `\bar{f}_z(t)^T\phi^{(y)}(t)` in `\label{eq:alg}`. Both `adjointPhiZTerminalIndex2Repaired`
  and `adjointPhiZTerminalIndex2Printed` are formalized below together with
  `adjointPhiZTerminalIndex2Repaired_eq_printed_of_deriv_zero`, the counterexample
  `exists_adjointPhiZTerminalIndex2Printed_discrepancy`, and the universal negation
  `not_forall_adjointPhiZTerminalIndex2Printed`.
-/

@[expose] public section

namespace Papers.arxiv_2507_03712

open MeasureTheory NumericalAnalysis
open scoped InnerProductSpace Topology Uniformity

section AdjointDAE
variable {n m : ℕ}

section PrivateSecantHelpers
variable {k : ℕ}

private theorem secantBarFst_const_snd
    (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (z Z : ℝ → EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    secantBarFst (fun u (_ : EuclideanSpace ℝ (Fin k)) s ↦ g u s) y Y z Z t =
      secantBarHessenberg g y Y t := by
  rw [secantBarFst_def, secantBarHessenberg_def, secantFDerivFst_const_snd]

private theorem secantBarSnd_const_snd
    (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin k))
    (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (z Z : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    secantBarSnd (fun u (_ : EuclideanSpace ℝ (Fin m)) s ↦ g u s) y Y z Z t = 0 := by
  rw [secantBarSnd_def, secantFDerivSnd_const_snd]

private theorem secantBarFst_self
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k))
    (Y : ℝ → EuclideanSpace ℝ (Fin n)) (Z : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    secantBarFst F Y Y Z Z t = daeFDerivY F (Y t) (Z t) t := by
  rw [secantBarFst_def, secantFDerivFst_self, daeFDerivY_def]

private theorem secantBarSnd_self
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k))
    (Y : ℝ → EuclideanSpace ℝ (Fin n)) (Z : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    secantBarSnd F Y Y Z Z t = daeFDerivZ F (Y t) (Z t) t := by
  rw [secantBarSnd_def, secantFDerivSnd_self, daeFDerivZ_def]

private theorem secantBarHessenberg_self
    (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (Y : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    secantBarHessenberg g Y Y t = hessenbergFDerivY g (Y t) t := by
  rw [secantBarHessenberg_def, secantFDeriv_self, hessenbergFDerivY_def]

private theorem secantPoint_one_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (y Y : E) (s : ℝ) : secantPoint Y y (1 - s) = secantPoint y Y s := by
  rw [secantPoint_def, secantPoint_def, sub_sub_cancel, add_comm]

private theorem secantBarSnd_comm
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k))
    (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (z Z : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    secantBarSnd F Y y Z z t = secantBarSnd F y Y z Z t := by
  rw [secantBarSnd_def, secantBarSnd_def, secantFDerivSnd_def, secantFDerivSnd_def]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun s ↦ fderiv ℝ (fun v ↦ F (secantPoint (Y t) (y t) s) v t) (secantPoint (Z t) (z t) s))
    (a := (0 : ℝ)) (b := 1) 1
  rw [sub_self, sub_zero] at hsub; rw [← hsub]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_; simp only [secantPoint_one_sub]

private theorem secantBarHessenberg_comm
    (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    secantBarHessenberg g Y y t = secantBarHessenberg g y Y t := by
  rw [secantBarHessenberg_def, secantBarHessenberg_def, secantFDeriv_def, secantFDeriv_def]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun s ↦ fderiv ℝ (fun u ↦ g u t) (secantPoint (Y t) (y t) s)) (a := (0 : ℝ)) (b := 1) 1
  rw [sub_self, sub_zero] at hsub; rw [← hsub]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_; simp only [secantPoint_one_sub]

end PrivateSecantHelpers

section AdjointDAEPreds
variable (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
  (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m))
  (T : ℝ)
section GlobalAdjointPred
variable (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (z Z : ℝ → EuclideanSpace ℝ (Fin m))
  (ψy : ℝ → EuclideanSpace ℝ (Fin n)) (ψz : ℝ → EuclideanSpace ℝ (Fin m))
  (φy : ℝ → EuclideanSpace ℝ (Fin n)) (φz : ℝ → EuclideanSpace ℝ (Fin m))
/-- Solution predicate for the adjoint DAE system on `[0, T]`:
`-\dot{\phi}^{(y)} = \bar{f}_y^T \phi^{(y)} + \bar{g}_y^T \phi^{(z)} + \psi^y` and
`0 = \bar{f}_z^T \phi^{(y)} + \bar{g}_z^T \phi^{(z)} + \psi^z`. -/
def IsAdjointDAESol : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T,
    -deriv φy t = (secantBarFst f y Y z Z t).adjoint (φy t) +
      (secantBarFst g y Y z Z t).adjoint (φz t) + ψy t ∧
    (secantBarSnd f y Y z Z t).adjoint (φy t) +
      (secantBarSnd g y Y z Z t).adjoint (φz t) + ψz t = 0
/-- Definitional formula for `IsAdjointDAESol`. -/
theorem isAdjointDAESol_def : IsAdjointDAESol f g T y Y z Z ψy ψz φy φz =
    (∀ t ∈ Set.Icc (0 : ℝ) T,
      -deriv φy t = (secantBarFst f y Y z Z t).adjoint (φy t) +
        (secantBarFst g y Y z Z t).adjoint (φz t) + ψy t ∧
      (secantBarSnd f y Y z Z t).adjoint (φy t) +
        (secantBarSnd g y Y z Z t).adjoint (φz t) + ψz t = 0) := rfl
@[simp, grind =] theorem isAdjointDAESol_iff : IsAdjointDAESol f g T y Y z Z ψy ψz φy φz ↔
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      -deriv φy t = (secantBarFst f y Y z Z t).adjoint (φy t) +
        (secantBarFst g y Y z Z t).adjoint (φz t) + ψy t ∧
      (secantBarSnd f y Y z Z t).adjoint (φy t) +
        (secantBarSnd g y Y z Z t).adjoint (φz t) + ψz t = 0 := Iff.rfl
end GlobalAdjointPred
section PiecewiseAdjointPred
variable {N : ℕ} (nodes : Fin (N + 1) → ℝ)
  (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (z Z : ℝ → EuclideanSpace ℝ (Fin m))
  (ψy : ℝ → EuclideanSpace ℝ (Fin n)) (ψz : ℝ → EuclideanSpace ℝ (Fin m))
  (φy : ℝ → EuclideanSpace ℝ (Fin n)) (φz : ℝ → EuclideanSpace ℝ (Fin m))
/-- Piecewise adjoint DAE solution predicate across an ordered partition
`0 = nodes 0 ≤ … ≤ nodes N = T`. -/
def IsPiecewiseAdjointDAESol : Prop :=
  (∀ k : Fin N, nodes k.castSucc ≤ nodes k.succ) ∧ nodes 0 = 0 ∧ nodes (Fin.last N) = T ∧
    ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      -deriv φy t = (secantBarFst f y Y z Z t).adjoint (φy t) +
        (secantBarFst g y Y z Z t).adjoint (φz t) + ψy t ∧
      (secantBarSnd f y Y z Z t).adjoint (φy t) +
        (secantBarSnd g y Y z Z t).adjoint (φz t) + ψz t = 0
/-- Definitional formula for `IsPiecewiseAdjointDAESol`. -/
theorem isPiecewiseAdjointDAESol_def :
    IsPiecewiseAdjointDAESol f g T nodes y Y z Z ψy ψz φy φz =
      ((∀ k : Fin N, nodes k.castSucc ≤ nodes k.succ) ∧ nodes 0 = 0 ∧ nodes (Fin.last N) = T ∧
        ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
          -deriv φy t = (secantBarFst f y Y z Z t).adjoint (φy t) +
            (secantBarFst g y Y z Z t).adjoint (φz t) + ψy t ∧
          (secantBarSnd f y Y z Z t).adjoint (φy t) +
            (secantBarSnd g y Y z Z t).adjoint (φz t) + ψz t = 0) := rfl
@[simp, grind =] theorem isPiecewiseAdjointDAESol_iff :
    IsPiecewiseAdjointDAESol f g T nodes y Y z Z ψy ψz φy φz ↔
      (∀ k : Fin N, nodes k.castSucc ≤ nodes k.succ) ∧ nodes 0 = 0 ∧ nodes (Fin.last N) = T ∧
        ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
          -deriv φy t = (secantBarFst f y Y z Z t).adjoint (φy t) +
            (secantBarFst g y Y z Z t).adjoint (φz t) + ψy t ∧
          (secantBarSnd f y Y z Z t).adjoint (φy t) +
            (secantBarSnd g y Y z Z t).adjoint (φz t) + ψz t = 0 := Iff.rfl
end PiecewiseAdjointPred
end AdjointDAEPreds
/-- Every global solution of `IsAdjointDAESol` on `[0, T]` satisfies `IsPiecewiseAdjointDAESol`
across any ordered partition `0 = nodes 0 ≤ … ≤ nodes N = T`. -/
theorem IsAdjointDAESol.toIsPiecewiseAdjointDAESol {N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {nodes : Fin (N + 1) → ℝ}
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} {φz : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsol : IsAdjointDAESol f g T y Y z Z ψy ψz φy φz)
    (hnodes : ∀ k : Fin N, nodes k.castSucc ≤ nodes k.succ)
    (h0 : nodes 0 = 0) (hlast : nodes (Fin.last N) = T) :
    IsPiecewiseAdjointDAESol f g T nodes y Y z Z ψy ψz φy φz := by
  have hmono : Monotone nodes := Fin.monotone_iff_le_succ.mpr hnodes
  refine ⟨hnodes, h0, hlast, fun k t ht ↦ hsol t ⟨?_, ?_⟩⟩
  · linarith [h0 ▸ hmono (Fin.zero_le k.castSucc), ht.1]
  · linarith [hlast ▸ hmono (Fin.le_last k.succ), ht.2]
private theorem continuousOn_secantBarFst {k : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k)}
    (hF : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ F p.1 p.2.1 p.2.2))
    {T : ℝ} {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : ContinuousOn y (Set.Icc 0 T)) (hY : ContinuousOn Y (Set.Icc 0 T))
    (hz : ContinuousOn z (Set.Icc 0 T)) (hZ : ContinuousOn Z (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ secantBarFst F y Y z Z t) (Set.Icc 0 T) :=
  continuousOn_secantBarFst_on isOpen_univ hF.contDiffOn hy hY hz hZ
    fun _ _ _ _ ↦ Set.mem_univ _
private theorem continuousOn_secantBarSnd {k : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k)}
    (hF : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ F p.1 p.2.1 p.2.2))
    {T : ℝ} {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : ContinuousOn y (Set.Icc 0 T)) (hY : ContinuousOn Y (Set.Icc 0 T))
    (hz : ContinuousOn z (Set.Icc 0 T)) (hZ : ContinuousOn Z (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ secantBarSnd F y Y z Z t) (Set.Icc 0 T) :=
  continuousOn_secantBarSnd_on isOpen_univ hF.contDiffOn hy hY hz hZ
    fun _ _ _ _ ↦ Set.mem_univ _
private theorem continuousOn_adjoint_apply {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {s : Set ℝ} {A : ℝ → H₁ →L[ℝ] H₂}
    {v : ℝ → H₂} (hA : ContinuousOn A s) (hv : ContinuousOn v s) :
    ContinuousOn (fun t ↦ (A t).adjoint (v t)) s :=
  ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H₁)
    (F := H₂)).toContinuousLinearEquiv.continuous.comp_continuousOn hA).clm_apply hv
/-- Extending an adjoint DAE solution from `[0, T)` to `[0, T]`
(`0 < T`) by continuity when `f, g` are `C^1`, `y, Y, z, Z, \psi^y, \psi^z, \phi^{(z)}` are
continuous on `[0, T]`, and `\phi^{(y)}` is `C^1`. -/
theorem isAdjointDAESol_of_Ico
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} (hT : 0 < T)
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} {φz : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_cont : ContinuousOn y (Set.Icc 0 T)) (hY_cont : ContinuousOn Y (Set.Icc 0 T))
    (hz_cont : ContinuousOn z (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hψy_cont : ContinuousOn ψy (Set.Icc 0 T)) (hψz_cont : ContinuousOn ψz (Set.Icc 0 T))
    (hφy : ContDiff ℝ 1 φy) (hφz_cont : ContinuousOn φz (Set.Icc 0 T))
    (hico : ∀ t ∈ Set.Ico (0 : ℝ) T,
      -deriv φy t = (secantBarFst f y Y z Z t).adjoint (φy t) +
        (secantBarFst g y Y z Z t).adjoint (φz t) + ψy t ∧
      (secantBarSnd f y Y z Z t).adjoint (φy t) +
        (secantBarSnd g y Y z Z t).adjoint (φz t) + ψz t = 0) :
    IsAdjointDAESol f g T y Y z Z ψy ψz φy φz := by
  have hφy_cont : ContinuousOn φy (Set.Icc 0 T) := hφy.continuous.continuousOn
  have hL₁ : ContinuousOn (fun t ↦ -deriv φy t) (Set.Icc 0 T) :=
    hφy.continuous_deriv_one.neg.continuousOn
  have hR₁ : ContinuousOn (fun t ↦ (secantBarFst f y Y z Z t).adjoint (φy t) +
      (secantBarFst g y Y z Z t).adjoint (φz t) + ψy t) (Set.Icc 0 T) :=
    ((continuousOn_adjoint_apply (continuousOn_secantBarFst hf hy_cont hY_cont hz_cont hZ_cont)
      hφy_cont).add (continuousOn_adjoint_apply
      (continuousOn_secantBarFst hg hy_cont hY_cont hz_cont hZ_cont) hφz_cont)).add hψy_cont
  have hL₂ : ContinuousOn (fun t ↦ (secantBarSnd f y Y z Z t).adjoint (φy t) +
      (secantBarSnd g y Y z Z t).adjoint (φz t) + ψz t) (Set.Icc 0 T) :=
    ((continuousOn_adjoint_apply (continuousOn_secantBarSnd hf hy_cont hY_cont hz_cont hZ_cont)
      hφy_cont).add (continuousOn_adjoint_apply
      (continuousOn_secantBarSnd hg hy_cont hY_cont hz_cont hZ_cont) hφz_cont)).add hψz_cont
  have hsub : Set.Icc (0 : ℝ) T ⊆ closure (Set.Ico (0 : ℝ) T) := (closure_Ico hT.ne).symm.subset
  have hEq₁ := Set.EqOn.of_subset_closure (fun t ht ↦ (hico t ht).1) hL₁ hR₁
    Set.Ico_subset_Icc_self hsub
  have hEq₂ := Set.EqOn.of_subset_closure (fun t ht ↦ (hico t ht).2) hL₂ continuousOn_const
    Set.Ico_subset_Icc_self hsub
  exact fun t ht ↦ ⟨hEq₁ ht, hEq₂ ht⟩
private theorem continuousOn_daeFDerivZ {k : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k)}
    (hF : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ F p.1 p.2.1 p.2.2))
    {T : ℝ} {Y : ℝ → EuclideanSpace ℝ (Fin n)} {Z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hY : ContinuousOn Y (Set.Icc 0 T)) (hZ : ContinuousOn Z (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ daeFDerivZ F (Y t) (Z t) t) (Set.Icc 0 T) := by
  simpa only [secantBarSnd_self] using continuousOn_secantBarSnd hF hY hY hZ hZ
private theorem continuousOn_hessenbergFDerivY
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    {T : ℝ} {Y : ℝ → EuclideanSpace ℝ (Fin n)} (hY : ContinuousOn Y (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ hessenbergFDerivY g (Y t) t) (Set.Icc 0 T) := by
  let F₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin m) :=
    fun u _ s ↦ g u s
  have hF : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) × ℝ ↦ F₀ p.1 p.2.1 p.2.2) :=
    hg.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  simpa only [F₀, secantBarFst_const_snd, secantBarHessenberg_self] using
    continuousOn_secantBarFst (F := F₀) hF hY hY
      (continuousOn_const (c := (0 : EuclideanSpace ℝ (Fin 1))))
      (continuousOn_const (c := (0 : EuclideanSpace ℝ (Fin 1))))
private theorem eq_zero_of_hasDerivAt_of_eq_zero_on_Icc_adj {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T t : ℝ} (hT : 0 < T) (ht : t ∈ Set.Icc (0 : ℝ) T)
    {φ : ℝ → E} {φ' : E} (hzero : ∀ s ∈ Set.Icc (0 : ℝ) T, φ s = 0) (hd : HasDerivAt φ φ' t) :
    φ' = 0 := by
  have hu := uniqueDiffOn_Icc hT t ht
  rw [← hd.hasDerivWithinAt.derivWithin hu, ((hasDerivWithinAt_const t (Set.Icc 0 T) (0 : E)).congr
    (fun s hs ↦ hzero s hs) (hzero t ht)).derivWithin hu]
/-- Index-1 preservation of the adjoint DAE around a continuous approximate trajectory `(Y, Z)` on
`[0, T]`: when `g_z(Y(t), Z(t), t)` is invertible, small state errors guarantee invertibility and
nonzero determinant of `\bar{g}_z(t)^T`. -/
theorem exists_pos_adjoint_index1_of_norm_sub_lt {T : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    (hg : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2))
    {Y : ℝ → EuclideanSpace ℝ (Fin n)} {Z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hY : ContinuousOn Y (Set.Icc 0 T)) (hZ : ContinuousOn Z (Set.Icc 0 T))
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) T, IsUnit (daeFDerivZ g (Y t) (Z t) t)) :
    ∃ δ > 0, ∀ (y : ℝ → EuclideanSpace ℝ (Fin n)) (z : ℝ → EuclideanSpace ℝ (Fin m)),
      (∀ t ∈ Set.Icc (0 : ℝ) T, ‖y t - Y t‖ < δ ∧ ‖z t - Z t‖ < δ) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, IsUnit ((secantBarSnd g y Y z Z t).adjoint) ∧
        LinearMap.det ((secantBarSnd g y Y z Z t).adjoint).toLinearMap ≠ 0 := by
  obtain ⟨ε, hε, hinv⟩ := exists_pos_forall_mem_Icc_isUnit_of_norm_sub_lt
    (continuousOn_daeFDerivZ hg hY hZ) hunit
  obtain ⟨δ, hδ, hsec⟩ :=
    exists_pos_forall_mem_Icc_norm_secantFDerivFst_and_secantFDerivSnd_sub_lt hg hY hZ hε
  refine ⟨δ, hδ, fun y z hyz t ht ↦ ?_⟩
  have hu : IsUnit (secantBarSnd g y Y z Z t) := hinv (fun s ↦ secantBarSnd g y Y z Z s)
    (fun s hs ↦ by simpa only [secantBarSnd_def, daeFDerivZ_def] using (hsec y z hyz s hs).2) t ht
  have hu_adj : IsUnit ((secantBarSnd g y Y z Z t).adjoint) := (isUnit_adjoint_iff _).mpr hu
  exact ⟨hu_adj, (isUnit_clm_iff_det_ne_zero _).mp hu_adj⟩
/-- Index-1 preservation of the adjoint DAE around a continuous true solution `(y, z)` on `[0, T]`:
when `g_z(y(t), z(t), t)` is invertible, small approximation errors guarantee invertibility and
nonzero determinant of `\bar{g}_z(t)^T`. -/
theorem exists_pos_adjoint_index1_of_true_sol_norm_sub_lt {T : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    (hg : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2))
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : ContinuousOn y (Set.Icc 0 T)) (hz : ContinuousOn z (Set.Icc 0 T))
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) T, IsUnit (daeFDerivZ g (y t) (z t) t)) :
    ∃ δ > 0, ∀ (Y : ℝ → EuclideanSpace ℝ (Fin n)) (Z : ℝ → EuclideanSpace ℝ (Fin m)),
      (∀ t ∈ Set.Icc (0 : ℝ) T, ‖y t - Y t‖ < δ ∧ ‖z t - Z t‖ < δ) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, IsUnit ((secantBarSnd g y Y z Z t).adjoint) ∧
        LinearMap.det ((secantBarSnd g y Y z Z t).adjoint).toLinearMap ≠ 0 := by
  obtain ⟨δ, hδ, hprop⟩ := exists_pos_adjoint_index1_of_norm_sub_lt hg hy hz hunit
  refine ⟨δ, hδ, fun Y Z hYZ t ht ↦ ?_⟩
  rw [← secantBarSnd_comm g y Y z Z t]
  exact hprop Y Z
    (fun s hs ↦ by rw [norm_sub_rev (Y s), norm_sub_rev (Z s)]; exact hYZ s hs) t ht
/-- Index-2 preservation of the adjoint DAE around a continuous approximate trajectory `(Y, Z)` on
`[0, T]` for a Hessenberg DAE: `\bar{g}_z^T = 0` and small state errors guarantee invertibility and
nonzero determinant of `\bar{f}_z(t)^T \bar{g}_y(t)^T`. -/
theorem exists_pos_adjoint_index2_of_norm_sub_lt {T : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    {Y : ℝ → EuclideanSpace ℝ (Fin n)} {Z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hY : ContinuousOn Y (Set.Icc 0 T)) (hZ : ContinuousOn Z (Set.Icc 0 T))
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) T,
      IsUnit ((hessenbergFDerivY g (Y t) t).comp (daeFDerivZ f (Y t) (Z t) t))) :
    ∃ δ > 0, ∀ (y : ℝ → EuclideanSpace ℝ (Fin n)) (z : ℝ → EuclideanSpace ℝ (Fin m)),
      (∀ t ∈ Set.Icc (0 : ℝ) T, ‖y t - Y t‖ < δ ∧ ‖z t - Z t‖ < δ) →
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        (secantBarSnd (fun u _ s ↦ g u s) y Y z Z t).adjoint = 0 ∧
        IsUnit (((secantBarSnd f y Y z Z t).adjoint).comp
          ((secantBarHessenberg g y Y t).adjoint)) ∧
        LinearMap.det (((secantBarSnd f y Y z Z t).adjoint).comp
          ((secantBarHessenberg g y Y t).adjoint)).toLinearMap ≠ 0 := by
  let G₀ := fun t ↦ hessenbergFDerivY g (Y t) t
  let F₀ := fun t ↦ daeFDerivZ f (Y t) (Z t) t
  have hG₀ : ContinuousOn G₀ (Set.Icc 0 T) := continuousOn_hessenbergFDerivY hg hY
  have hF₀ : ContinuousOn F₀ (Set.Icc 0 T) := continuousOn_daeFDerivZ hf hY hZ
  have hcomp_cont : Continuous fun p :
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
        (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) ↦ p.1.comp p.2 :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))).continuous₂
  obtain ⟨ε, hε, hinv⟩ := exists_pos_forall_mem_Icc_isUnit_of_norm_sub_lt
    (hcomp_cont.comp_continuousOn (hG₀.prodMk hF₀)) hunit
  have hK : IsCompact ((fun t ↦ (G₀ t, F₀ t)) '' Set.Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn (hG₀.prodMk hF₀)
  obtain ⟨η, hη, huc⟩ := Metric.mem_uniformity_dist.mp
    (hK.uniformContinuousAt_of_continuousAt (fun p ↦ p.1.comp p.2)
      (fun _ _ ↦ hcomp_cont.continuousAt) (Metric.dist_mem_uniformity hε))
  obtain ⟨δ₁, hδ₁, hsecF⟩ :=
    exists_pos_forall_mem_Icc_norm_secantFDerivFst_and_secantFDerivSnd_sub_lt hf hY hZ hη
  obtain ⟨δ₂, hδ₂, hsecG⟩ := exists_pos_forall_mem_Icc_norm_secantFDeriv_sub_lt hg hY hη
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y z hyz t ht ↦ ?_⟩
  have hclose : ∀ s ∈ Set.Icc (0 : ℝ) T,
      ‖(secantBarHessenberg g y Y s).comp (secantBarSnd f y Y z Z s) - (G₀ s).comp (F₀ s)‖ < ε :=
    fun s hs ↦ by
      have hyz₁ : ∀ r ∈ Set.Icc (0 : ℝ) T, ‖y r - Y r‖ < δ₁ ∧ ‖z r - Z r‖ < δ₁ := fun r hr ↦
        ⟨(hyz r hr).1.trans_le (min_le_left _ _), (hyz r hr).2.trans_le (min_le_left _ _)⟩
      have hdF : ‖secantBarSnd f y Y z Z s - F₀ s‖ < η := by
        simpa only [secantBarSnd_def, F₀, daeFDerivZ_def] using (hsecF y z hyz₁ s hs).2
      have hdG : ‖secantBarHessenberg g y Y s - G₀ s‖ < η := by
        simpa only [secantBarHessenberg_def, G₀, hessenbergFDerivY_def] using
          hsecG y (fun r hr ↦ (hyz r hr).1.trans_le (min_le_right _ _)) s hs
      have hdist : dist (G₀ s, F₀ s) (secantBarHessenberg g y Y s, secantBarSnd f y Y z Z s) < η :=
        by rw [Prod.dist_eq, max_lt_iff]
           exact ⟨by rwa [dist_comm, dist_eq_norm], by rwa [dist_comm, dist_eq_norm]⟩
      have hres := huc hdist (Set.mem_image_of_mem (fun r ↦ (G₀ r, F₀ r)) hs)
      change dist ((G₀ s).comp (F₀ s))
          ((secantBarHessenberg g y Y s).comp (secantBarSnd f y Y z Z s)) < ε at hres
      rwa [dist_comm, dist_eq_norm] at hres
  have hu_adj : IsUnit (((secantBarSnd f y Y z Z t).adjoint).comp
      ((secantBarHessenberg g y Y t).adjoint)) := by
    rw [← ContinuousLinearMap.adjoint_comp, isUnit_adjoint_iff]; exact hinv _ hclose t ht
  exact ⟨by simp [secantBarSnd_const_snd], hu_adj, (isUnit_clm_iff_det_ne_zero _).mp hu_adj⟩
/-- Index-2 preservation of the adjoint DAE around a continuous true solution `(y, z)` on `[0, T]`
for a Hessenberg DAE: `\bar{g}_z^T = 0` and small state errors guarantee invertibility and
nonzero determinant of `\bar{f}_z(t)^T \bar{g}_y(t)^T`. -/
theorem exists_pos_adjoint_index2_of_true_sol_norm_sub_lt {T : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : ContinuousOn y (Set.Icc 0 T)) (hz : ContinuousOn z (Set.Icc 0 T))
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) T,
      IsUnit ((hessenbergFDerivY g (y t) t).comp (daeFDerivZ f (y t) (z t) t))) :
    ∃ δ > 0, ∀ (Y : ℝ → EuclideanSpace ℝ (Fin n)) (Z : ℝ → EuclideanSpace ℝ (Fin m)),
      (∀ t ∈ Set.Icc (0 : ℝ) T, ‖y t - Y t‖ < δ ∧ ‖z t - Z t‖ < δ) →
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        (secantBarSnd (fun u _ s ↦ g u s) y Y z Z t).adjoint = 0 ∧
        IsUnit (((secantBarSnd f y Y z Z t).adjoint).comp
          ((secantBarHessenberg g y Y t).adjoint)) ∧
        LinearMap.det (((secantBarSnd f y Y z Z t).adjoint).comp
          ((secantBarHessenberg g y Y t).adjoint)).toLinearMap ≠ 0 := by
  obtain ⟨δ, hδ, hprop⟩ := exists_pos_adjoint_index2_of_norm_sub_lt hf hg hy hz hunit
  refine ⟨δ, hδ, fun Y Z hYZ t ht ↦ ?_⟩
  have hres := hprop Y Z
    (fun s hs ↦ by rw [norm_sub_rev (Y s), norm_sub_rev (Z s)]; exact hYZ s hs) t ht
  rw [← secantBarSnd_comm f y Y z Z t, ← secantBarHessenberg_comm g y Y t]
  exact ⟨by simp [secantBarSnd_const_snd], hres.2.1, hres.2.2⟩
/-- Open-domain index-1 preservation of the adjoint DAE around a continuous approximate
trajectory `(Y, Z)` on `[0, T]` with `(Y(t), Z(t), t) ∈ U`. -/
theorem exists_pos_adjoint_index1_of_norm_sub_lt_on {T : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2) U)
    {Y : ℝ → EuclideanSpace ℝ (Fin n)} {Z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hY : ContinuousOn Y (Set.Icc 0 T)) (hZ : ContinuousOn Z (Set.Icc 0 T))
    (hmem : ∀ t ∈ Set.Icc (0 : ℝ) T, (Y t, Z t, t) ∈ U)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) T, IsUnit (daeFDerivZ g (Y t) (Z t) t)) :
    ∃ δ > 0, ∀ (y : ℝ → EuclideanSpace ℝ (Fin n)) (z : ℝ → EuclideanSpace ℝ (Fin m)),
      (∀ t ∈ Set.Icc (0 : ℝ) T, ‖y t - Y t‖ < δ ∧ ‖z t - Z t‖ < δ) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ U) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, IsUnit ((secantBarSnd g y Y z Z t).adjoint) ∧
        LinearMap.det ((secantBarSnd g y Y z Z t).adjoint).toLinearMap ≠ 0) := by
  have hcont : ContinuousOn (fun t ↦ daeFDerivZ g (Y t) (Z t) t) (Set.Icc 0 T) :=
    (continuousOn_secantBarSnd_on hU hg hY hY hZ hZ
      fun t ht _ _ ↦ by simpa only [secantPoint_self] using hmem t ht).congr
      fun t _ ↦ (secantBarSnd_self g Y Z t).symm
  obtain ⟨ε, hε, hinv⟩ := exists_pos_forall_mem_Icc_isUnit_of_norm_sub_lt hcont hunit
  obtain ⟨δ, hδ, hsec⟩ :=
    exists_pos_forall_mem_Icc_norm_secantBar_sub_lt_on hU hg hY hZ hmem hε
  refine ⟨δ, hδ, fun y z hyz ↦ ⟨(hsec y z hyz).1, fun t ht ↦ ?_⟩⟩
  have hu : IsUnit (secantBarSnd g y Y z Z t) :=
    hinv (fun s ↦ secantBarSnd g y Y z Z s) (fun s hs ↦ ((hsec y z hyz).2 s hs).2) t ht
  have hu_adj : IsUnit ((secantBarSnd g y Y z Z t).adjoint) := (isUnit_adjoint_iff _).mpr hu
  exact ⟨hu_adj, (isUnit_clm_iff_det_ne_zero _).mp hu_adj⟩
/-- Open-domain index-1 preservation of the adjoint DAE around a continuous true solution
`(y, z)` on `[0, T]` with `(y(t), z(t), t) ∈ U`. -/
theorem exists_pos_adjoint_index1_of_true_sol_norm_sub_lt_on {T : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2) U)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : ContinuousOn y (Set.Icc 0 T)) (hz : ContinuousOn z (Set.Icc 0 T))
    (hmem : ∀ t ∈ Set.Icc (0 : ℝ) T, (y t, z t, t) ∈ U)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) T, IsUnit (daeFDerivZ g (y t) (z t) t)) :
    ∃ δ > 0, ∀ (Y : ℝ → EuclideanSpace ℝ (Fin n)) (Z : ℝ → EuclideanSpace ℝ (Fin m)),
      (∀ t ∈ Set.Icc (0 : ℝ) T, ‖y t - Y t‖ < δ ∧ ‖z t - Z t‖ < δ) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ U) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, IsUnit ((secantBarSnd g y Y z Z t).adjoint) ∧
        LinearMap.det ((secantBarSnd g y Y z Z t).adjoint).toLinearMap ≠ 0) := by
  obtain ⟨δ, hδ, hprop⟩ :=
    exists_pos_adjoint_index1_of_norm_sub_lt_on hU hg hy hz hmem hunit
  refine ⟨δ, hδ, fun Y Z hYZ ↦ ?_⟩
  have hres :=
    hprop Y Z (fun s hs ↦ by rw [norm_sub_rev (Y s), norm_sub_rev (Z s)]; exact hYZ s hs)
  refine ⟨fun t ht s hs ↦ ?_, fun t ht ↦ ?_⟩
  · have hpt := hres.1 t ht (1 - s) ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩
    simpa only [secantPoint_one_sub] using hpt
  · rw [← secantBarSnd_comm g y Y z Z t]
    exact hres.2 t ht
/-- Open-domain index-2 preservation of the adjoint DAE around a continuous approximate
trajectory `(Y, Z)` on `[0, T]` with `(Y(t), Z(t), t) ∈ Uf` and `(Y(t), t) ∈ Ug`. -/
theorem exists_pos_adjoint_index2_of_norm_sub_lt_on {T : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Uf : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    {Ug : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hUf : IsOpen Uf) (hUg : IsOpen Ug)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) Uf)
    (hg : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g p.1 p.2) Ug)
    {Y : ℝ → EuclideanSpace ℝ (Fin n)} {Z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hY : ContinuousOn Y (Set.Icc 0 T)) (hZ : ContinuousOn Z (Set.Icc 0 T))
    (hmemF : ∀ t ∈ Set.Icc (0 : ℝ) T, (Y t, Z t, t) ∈ Uf)
    (hmemG : ∀ t ∈ Set.Icc (0 : ℝ) T, (Y t, t) ∈ Ug)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) T,
      IsUnit ((hessenbergFDerivY g (Y t) t).comp (daeFDerivZ f (Y t) (Z t) t))) :
    ∃ δ > 0, ∀ (y : ℝ → EuclideanSpace ℝ (Fin n)) (z : ℝ → EuclideanSpace ℝ (Fin m)),
      (∀ t ∈ Set.Icc (0 : ℝ) T, ‖y t - Y t‖ < δ ∧ ‖z t - Z t‖ < δ) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uf ∧
          (secantPoint (y t) (Y t) s, t) ∈ Ug) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        (secantBarSnd (fun u _ s ↦ g u s) y Y z Z t).adjoint = 0 ∧
        IsUnit (((secantBarSnd f y Y z Z t).adjoint).comp
          ((secantBarHessenberg g y Y t).adjoint)) ∧
        LinearMap.det (((secantBarSnd f y Y z Z t).adjoint).comp
          ((secantBarHessenberg g y Y t).adjoint)).toLinearMap ≠ 0) := by
  let G₀ := fun t ↦ hessenbergFDerivY g (Y t) t
  let F₀ := fun t ↦ daeFDerivZ f (Y t) (Z t) t
  have hG₀ : ContinuousOn G₀ (Set.Icc 0 T) :=
    (continuousOn_secantBarHessenberg_on hUg hg hY hY
      fun t ht _ _ ↦ by simpa only [secantPoint_self] using hmemG t ht).congr
      fun t _ ↦ (secantBarHessenberg_self g Y t).symm
  have hF₀ : ContinuousOn F₀ (Set.Icc 0 T) :=
    (continuousOn_secantBarSnd_on hUf hf hY hY hZ hZ
      fun t ht _ _ ↦ by simpa only [secantPoint_self] using hmemF t ht).congr
      fun t _ ↦ (secantBarSnd_self f Y Z t).symm
  have hcomp_cont : Continuous fun p :
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
        (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) ↦ p.1.comp p.2 :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))).continuous₂
  obtain ⟨ε, hε, hinv⟩ := exists_pos_forall_mem_Icc_isUnit_of_norm_sub_lt
    (hcomp_cont.comp_continuousOn (hG₀.prodMk hF₀)) hunit
  have hK : IsCompact ((fun t ↦ (G₀ t, F₀ t)) '' Set.Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn (hG₀.prodMk hF₀)
  obtain ⟨η, hη, huc⟩ := Metric.mem_uniformity_dist.mp
    (hK.uniformContinuousAt_of_continuousAt (fun p ↦ p.1.comp p.2)
      (fun _ _ ↦ hcomp_cont.continuousAt) (Metric.dist_mem_uniformity hε))
  obtain ⟨δ₁, hδ₁, hsecF⟩ :=
    exists_pos_forall_mem_Icc_norm_secantBar_sub_lt_on hUf hf hY hZ hmemF hη
  obtain ⟨δ₂, hδ₂, hsecG⟩ :=
    exists_pos_forall_mem_Icc_norm_secantBarHessenberg_sub_lt_on hUg hg hY hmemG hη
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y z hyz ↦ ?_⟩
  have hyz₁ : ∀ r ∈ Set.Icc (0 : ℝ) T, ‖y r - Y r‖ < δ₁ ∧ ‖z r - Z r‖ < δ₁ := fun r hr ↦
    ⟨(hyz r hr).1.trans_le (min_le_left _ _), (hyz r hr).2.trans_le (min_le_left _ _)⟩
  have hy₂ : ∀ r ∈ Set.Icc (0 : ℝ) T, ‖y r - Y r‖ < δ₂ := fun r hr ↦
    (hyz r hr).1.trans_le (min_le_right _ _)
  have hF := hsecF y z hyz₁
  have hG := hsecG y hy₂
  refine ⟨fun t ht s hs ↦ ⟨hF.1 t ht s hs, hG.1 t ht s hs⟩, fun t ht ↦ ?_⟩
  have hclose : ∀ s ∈ Set.Icc (0 : ℝ) T,
      ‖(secantBarHessenberg g y Y s).comp (secantBarSnd f y Y z Z s) -
        (G₀ s).comp (F₀ s)‖ < ε :=
    fun s hs ↦ by
      have hdF : ‖secantBarSnd f y Y z Z s - F₀ s‖ < η := (hF.2 s hs).2
      have hdG : ‖secantBarHessenberg g y Y s - G₀ s‖ < η := hG.2 s hs
      have hdist :
          dist (G₀ s, F₀ s) (secantBarHessenberg g y Y s, secantBarSnd f y Y z Z s) < η := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by rwa [dist_comm, dist_eq_norm], by rwa [dist_comm, dist_eq_norm]⟩
      have hres := huc hdist (Set.mem_image_of_mem (fun r ↦ (G₀ r, F₀ r)) hs)
      change dist ((G₀ s).comp (F₀ s))
          ((secantBarHessenberg g y Y s).comp (secantBarSnd f y Y z Z s)) < ε at hres
      rwa [dist_comm, dist_eq_norm] at hres
  have hu_adj : IsUnit (((secantBarSnd f y Y z Z t).adjoint).comp
      ((secantBarHessenberg g y Y t).adjoint)) := by
    rw [← ContinuousLinearMap.adjoint_comp, isUnit_adjoint_iff]; exact hinv _ hclose t ht
  exact ⟨by simp [secantBarSnd_const_snd], hu_adj, (isUnit_clm_iff_det_ne_zero _).mp hu_adj⟩
/-- Open-domain index-2 preservation of the adjoint DAE around a continuous true solution
`(y, z)` on `[0, T]` with `(y(t), z(t), t) ∈ Uf` and `(y(t), t) ∈ Ug`. -/
theorem exists_pos_adjoint_index2_of_true_sol_norm_sub_lt_on {T : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {Uf : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)}
    {Ug : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hUf : IsOpen Uf) (hUg : IsOpen Ug)
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2) Uf)
    (hg : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g p.1 p.2) Ug)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : ContinuousOn y (Set.Icc 0 T)) (hz : ContinuousOn z (Set.Icc 0 T))
    (hmemF : ∀ t ∈ Set.Icc (0 : ℝ) T, (y t, z t, t) ∈ Uf)
    (hmemG : ∀ t ∈ Set.Icc (0 : ℝ) T, (y t, t) ∈ Ug)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) T,
      IsUnit ((hessenbergFDerivY g (y t) t).comp (daeFDerivZ f (y t) (z t) t))) :
    ∃ δ > 0, ∀ (Y : ℝ → EuclideanSpace ℝ (Fin n)) (Z : ℝ → EuclideanSpace ℝ (Fin m)),
      (∀ t ∈ Set.Icc (0 : ℝ) T, ‖y t - Y t‖ < δ ∧ ‖z t - Z t‖ < δ) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) ∈ Uf ∧
          (secantPoint (y t) (Y t) s, t) ∈ Ug) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        (secantBarSnd (fun u _ s ↦ g u s) y Y z Z t).adjoint = 0 ∧
        IsUnit (((secantBarSnd f y Y z Z t).adjoint).comp
          ((secantBarHessenberg g y Y t).adjoint)) ∧
        LinearMap.det (((secantBarSnd f y Y z Z t).adjoint).comp
          ((secantBarHessenberg g y Y t).adjoint)).toLinearMap ≠ 0) := by
  obtain ⟨δ, hδ, hprop⟩ :=
    exists_pos_adjoint_index2_of_norm_sub_lt_on hUf hUg hf hg hy hz hmemF hmemG hunit
  refine ⟨δ, hδ, fun Y Z hYZ ↦ ?_⟩
  have hres :=
    hprop Y Z (fun s hs ↦ by rw [norm_sub_rev (Y s), norm_sub_rev (Z s)]; exact hYZ s hs)
  refine ⟨fun t ht s hs ↦ ?_, fun t ht ↦ ?_⟩
  · have hpt := hres.1 t ht (1 - s) ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩
    simpa only [secantPoint_one_sub] using hpt
  · have ht2 := hres.2 t ht
    rw [← secantBarSnd_comm f y Y z Z t, ← secantBarHessenberg_comm g y Y t]
    exact ⟨by simp [secantBarSnd_const_snd], ht2.2.1, ht2.2.2⟩
section AdjointTerminal
variable (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
section Index1Terminal
variable (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m))
  (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (z Z : ℝ → EuclideanSpace ℝ (Fin m))
  (φyT : EuclideanSpace ℝ (Fin n)) (ψzT : EuclideanSpace ℝ (Fin m)) (T : ℝ)
/-- Consistent terminal condition for `\phi^{(z)}(T)` in the index-1 adjoint DAE:
`-(\bar{g}_z(T)^T)^{-1} (\bar{f}_z(T)^T \phi^{(y)}(T) + \psi^z(T))`. -/
noncomputable def adjointPhiZTerminalIndex1 : EuclideanSpace ℝ (Fin m) :=
  -Ring.inverse ((secantBarSnd g y Y z Z T).adjoint)
    ((secantBarSnd f y Y z Z T).adjoint φyT + ψzT)
/-- Definitional formula for `adjointPhiZTerminalIndex1`. -/
theorem adjointPhiZTerminalIndex1_def : adjointPhiZTerminalIndex1 f g y Y z Z φyT ψzT T =
    -Ring.inverse ((secantBarSnd g y Y z Z T).adjoint)
      ((secantBarSnd f y Y z Z T).adjoint φyT + ψzT) := rfl
end Index1Terminal
section Index2Terminal
variable (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
  (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (z Z : ℝ → EuclideanSpace ℝ (Fin m))
  (ψy : ℝ → EuclideanSpace ℝ (Fin n)) (ψz : ℝ → EuclideanSpace ℝ (Fin m))
  (φyT : EuclideanSpace ℝ (Fin n)) (T : ℝ)
/-- Repaired consistent terminal condition for `\phi^{(z)}(T)` in the Hessenberg index-2 adjoint
DAE, retaining `-\mathrm{d}(\bar{f}_z^T)/\mathrm{d}t (T) \phi^{(y)}(T)` from differentiating
`\bar{f}_z(t)^T \phi^{(y)}(t) + \psi^z(t) = 0`. -/
noncomputable def adjointPhiZTerminalIndex2Repaired : EuclideanSpace ℝ (Fin m) :=
  -Ring.inverse (((secantBarSnd f y Y z Z T).adjoint).comp ((secantBarHessenberg g y Y T).adjoint))
    (-deriv (fun t ↦ (secantBarSnd f y Y z Z t).adjoint) T φyT +
      (secantBarSnd f y Y z Z T).adjoint ((secantBarFst f y Y z Z T).adjoint φyT) +
      (secantBarSnd f y Y z Z T).adjoint (ψy T) - deriv ψz T)
/-- Definitional formula for `adjointPhiZTerminalIndex2Repaired`. -/
theorem adjointPhiZTerminalIndex2Repaired_def :
    adjointPhiZTerminalIndex2Repaired f g y Y z Z ψy ψz φyT T =
      -Ring.inverse
        (((secantBarSnd f y Y z Z T).adjoint).comp ((secantBarHessenberg g y Y T).adjoint))
        (-deriv (fun t ↦ (secantBarSnd f y Y z Z t).adjoint) T φyT +
          (secantBarSnd f y Y z Z T).adjoint ((secantBarFst f y Y z Z T).adjoint φyT) +
          (secantBarSnd f y Y z Z T).adjoint (ψy T) - deriv ψz T) := rfl
/-- Printed consistent terminal condition for `\phi^{(z)}(T)` in the Hessenberg index-2 adjoint
DAE omitting `-(\mathrm{d}\bar{f}_z^T/\mathrm{d}t)\phi^{(y)}(T)`. -/
noncomputable def adjointPhiZTerminalIndex2Printed : EuclideanSpace ℝ (Fin m) :=
  -Ring.inverse (((secantBarSnd f y Y z Z T).adjoint).comp ((secantBarHessenberg g y Y T).adjoint))
    ((secantBarSnd f y Y z Z T).adjoint ((secantBarFst f y Y z Z T).adjoint φyT) +
      (secantBarSnd f y Y z Z T).adjoint (ψy T) - deriv ψz T)
/-- Definitional formula for `adjointPhiZTerminalIndex2Printed`. -/
theorem adjointPhiZTerminalIndex2Printed_def :
    adjointPhiZTerminalIndex2Printed f g y Y z Z ψy ψz φyT T =
      -Ring.inverse
        (((secantBarSnd f y Y z Z T).adjoint).comp ((secantBarHessenberg g y Y T).adjoint))
        ((secantBarSnd f y Y z Z T).adjoint ((secantBarFst f y Y z Z T).adjoint φyT) +
          (secantBarSnd f y Y z Z T).adjoint (ψy T) - deriv ψz T) := rfl
end Index2Terminal
end AdjointTerminal
/-- Characterization of the consistent terminal value `\phi^{(z)}(T)` from the index-1 adjoint
algebraic constraint when `\bar{g}_z(T)` is invertible. -/
theorem adjointPhiZTerminalIndex1_eq_of_alg
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {φyT : EuclideanSpace ℝ (Fin n)} {φzT ψzT : EuclideanSpace ℝ (Fin m)} {T : ℝ}
    (hunit : IsUnit (secantBarSnd g y Y z Z T))
    (halg : (secantBarSnd f y Y z Z T).adjoint φyT +
      (secantBarSnd g y Y z Z T).adjoint φzT + ψzT = 0) :
    φzT = adjointPhiZTerminalIndex1 f g y Y z Z φyT ψzT T := by
  have hu : IsUnit ((secantBarSnd g y Y z Z T).adjoint) := (isUnit_adjoint_iff _).mpr hunit
  have heq : (secantBarSnd g y Y z Z T).adjoint φzT =
      -((secantBarSnd f y Y z Z T).adjoint φyT + ψzT) :=
    eq_neg_of_add_eq_zero_left (by simpa [add_assoc, add_comm, add_left_comm] using halg)
  have hinv := DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu) φzT
  change Ring.inverse ((secantBarSnd g y Y z Z T).adjoint)
      ((secantBarSnd g y Y z Z T).adjoint φzT) = φzT at hinv
  rw [← hinv, heq, map_neg, ← adjointPhiZTerminalIndex1_def]
/-- When `(deriv (fun t ↦ (secantBarSnd f y Y z Z t).adjoint) T) φyT = 0`, the repaired and
printed index-2 adjoint terminal conditions coincide. -/
theorem adjointPhiZTerminalIndex2Repaired_eq_printed_of_deriv_zero
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {φyT : EuclideanSpace ℝ (Fin n)} {T : ℝ}
    (hzero : deriv (fun t ↦ (secantBarSnd f y Y z Z t).adjoint) T φyT = 0) :
    adjointPhiZTerminalIndex2Repaired f g y Y z Z ψy ψz φyT T =
      adjointPhiZTerminalIndex2Printed f g y Y z Z ψy ψz φyT T := by
  rw [adjointPhiZTerminalIndex2Repaired_def, adjointPhiZTerminalIndex2Printed_def, hzero, neg_zero,
    zero_add]
/-- Every differentiable Hessenberg index-2 adjoint solution on `[0, T]` (`0 < T`) satisfies
`\phi^{(z)}(T) = adjointPhiZTerminalIndex2Repaired` whenever `\bar{g}_y(T) \bar{f}_z(T)` is
invertible and `t ↦ \bar{f}_z(t)` and `\psi^z` are differentiable at `T`. -/
theorem eq_adjointPhiZTerminalIndex2Repaired_of_isAdjointDAESol
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} (hT : 0 < T)
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {φy : ℝ → EuclideanSpace ℝ (Fin n)} {φz : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsol : IsAdjointDAESol f (fun u _ t ↦ g u t) T y Y z Z ψy ψz φy φz)
    (hφy : DifferentiableAt ℝ φy T)
    (hfz : DifferentiableAt ℝ (fun t ↦ secantBarSnd f y Y z Z t) T)
    (hψz : DifferentiableAt ℝ ψz T)
    (hunit : IsUnit ((secantBarHessenberg g y Y T).comp (secantBarSnd f y Y z Z T))) :
    φz T = adjointPhiZTerminalIndex2Repaired f g y Y z Z ψy ψz (φy T) T := by
  have hfz_adj : DifferentiableAt ℝ (fun t ↦ (secantBarSnd f y Y z Z t).adjoint) T := by
    let adjCLM := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin m))
      (F := EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv.toContinuousLinearMap
    exact (adjCLM.hasFDerivAt.comp T hfz.hasFDerivAt).differentiableAt
  have halg_zero : ∀ t ∈ Set.Icc (0 : ℝ) T,
      (secantBarSnd f y Y z Z t).adjoint (φy t) + ψz t = 0 := fun t ht ↦ by
    simpa only [secantBarSnd_const_snd, map_zero, zero_apply, add_zero] using (hsol t ht).2
  have hzero := eq_zero_of_hasDerivAt_of_eq_zero_on_Icc_adj hT ⟨hT.le, le_rfl⟩ halg_zero
    ((hfz_adj.hasDerivAt.clm_apply hφy.hasDerivAt).add hψz.hasDerivAt)
  have hode := (hsol T ⟨hT.le, le_rfl⟩).1
  rw [secantBarFst_const_snd] at hode
  have hderiv_φy : deriv φy T = -((secantBarFst f y Y z Z T).adjoint (φy T) +
      (secantBarHessenberg g y Y T).adjoint (φz T) + ψy T) := by rw [← hode, neg_neg]
  rw [hderiv_φy, map_neg, map_add, map_add] at hzero
  let M := ((secantBarSnd f y Y z Z T).adjoint).comp ((secantBarHessenberg g y Y T).adjoint)
  let rhs := -deriv (fun t ↦ (secantBarSnd f y Y z Z t).adjoint) T (φy T) +
    (secantBarSnd f y Y z Z T).adjoint ((secantBarFst f y Y z Z T).adjoint (φy T)) +
    (secantBarSnd f y Y z Z T).adjoint (ψy T) - deriv ψz T
  have heq : M (φz T) = -rhs := by
    refine eq_neg_of_add_eq_zero_left ?_
    change (secantBarSnd f y Y z Z T).adjoint ((secantBarHessenberg g y Y T).adjoint (φz T)) +
      rhs = 0
    have hzero' : (0 : EuclideanSpace ℝ (Fin m)) = -((deriv (fun t ↦
        (secantBarSnd f y Y z Z t).adjoint) T) (φy T) +
      -((secantBarSnd f y Y z Z T).adjoint ((secantBarFst f y Y z Z T).adjoint (φy T)) +
        (secantBarSnd f y Y z Z T).adjoint ((secantBarHessenberg g y Y T).adjoint (φz T)) +
        (secantBarSnd f y Y z Z T).adjoint (ψy T)) + deriv ψz T) := by rw [hzero, neg_zero]
    dsimp only [rhs]; rw [hzero']; abel
  have hu_adj : IsUnit M := by
    dsimp only [M]; rw [← ContinuousLinearMap.adjoint_comp, isUnit_adjoint_iff]; exact hunit
  have hinv := DFunLike.congr_fun (Ring.inverse_mul_cancel M hu_adj) (φz T)
  change Ring.inverse M (M (φz T)) = φz T at hinv
  rw [← hinv, heq, map_neg, ← adjointPhiZTerminalIndex2Repaired_def]
/-- Concrete genuine-carrier witness on `n = 1, m = 1, T = 1` satisfying every standing Hessenberg
index-2, BDF-1, and adjoint DAE assumption with `f(y, z, t) = (1 + t) • z` and `g(y, t) = y`,
where the true terminal adjoint algebraic value `φz 1 = 0` matches
`adjointPhiZTerminalIndex2Repaired` (`0`) but differs from `adjointPhiZTerminalIndex2Printed`
(`-1 / 2`). -/
theorem exists_adjointPhiZTerminalIndex2Printed_discrepancy :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (y Y z Z ψy ψz φy φz : ℝ → EuclideanSpace ℝ (Fin 1))
      (YNodes ZNodes : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
        f p.1 p.2.1 p.2.2) ∧
      ContDiff ℝ 2 (Function.uncurry g) ∧
      IsHessenbergDAESol f g 1 y z ∧ IsBDF1HessenbergChain f g 1 YNodes ZNodes ∧
      Y = bdf1Interp 1 YNodes ∧ Z = bdf1Interp 1 ZNodes ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsUnit ((hessenbergFDerivY g (y t) t).comp (daeFDerivZ f (y t) (z t) t))) ∧
      IsAdjointDAESol f (fun u _ t ↦ g u t) 1 y Y z Z ψy ψz φy φz ∧
      φz 1 = adjointPhiZTerminalIndex2Repaired f g y Y z Z ψy ψz (φy 1) 1 ∧
      φz 1 ≠ adjointPhiZTerminalIndex2Printed f g y Y z Z ψy ψz (φy 1) 1 := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun _ z t ↦ (1 + t) • z
  let g : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun y _ ↦ y
  let z0 : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let ψz : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ -(1 + t) • e0
  let φy : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e0
  let ZN : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have hf_cd : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
      f p.1 p.2.1 p.2.2) :=
    (contDiff_const.add (contDiff_snd.comp contDiff_snd)).smul (contDiff_fst.comp contDiff_snd)
  have hfz_eq : ∀ t : ℝ, secantBarSnd f z0 z0 z0 z0 t = (1 + t) • ContinuousLinearMap.id ℝ _ :=
    fun t ↦ by rw [secantBarSnd_self, daeFDerivZ_def]; exact (((1 + t) •
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).hasFDerivAt).fderiv
  have hgy_eq : ∀ t : ℝ, hessenbergFDerivY g (z0 t) t = ContinuousLinearMap.id ℝ _ := fun t ↦ by
    rw [hessenbergFDerivY_def]; exact fderiv_id
  have hfy_eq : ∀ t : ℝ, secantBarFst f z0 z0 z0 z0 t = 0 := fun t ↦ by
    rw [secantBarFst_self, daeFDerivY_def]
    change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 + t) • z0 t) (z0 t) = 0; simp
  have hsecg_eq : ∀ t : ℝ, secantBarHessenberg g z0 z0 t = ContinuousLinearMap.id ℝ _ := fun t ↦ by
    rw [secantBarHessenberg_self]; exact hgy_eq t
  have hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsUnit ((hessenbergFDerivY g (z0 t) t).comp (daeFDerivZ f (z0 t) (z0 t) t)) :=
    fun t ht ↦ by
      have hdz : daeFDerivZ f (z0 t) (z0 t) t = (1 + t) • ContinuousLinearMap.id ℝ _ := by
        simpa [secantBarSnd_self] using hfz_eq t
      rw [hgy_eq t, hdz, ContinuousLinearMap.id_comp]
      have hne : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
      exact ⟨⟨(1 + t) • ContinuousLinearMap.id ℝ _, (1 + t)⁻¹ • ContinuousLinearMap.id ℝ _,
        by ext v i; simp [hne], by ext v i; simp [hne]⟩, rfl⟩
  have hadj_fz : ∀ t : ℝ,
      (secantBarSnd f z0 z0 z0 z0 t).adjoint = (1 + t) • ContinuousLinearMap.id ℝ _ := fun t ↦ by
    rw [hfz_eq t, map_smul]; simp [ContinuousLinearMap.adjoint_id]
  have hadj : IsAdjointDAESol f (fun u _ t ↦ g u t) 1 z0 z0 z0 z0 z0 ψz φy z0 := fun t _ ↦ by
    have hfy' : (secantBarFst f z0 z0 z0 z0 t).adjoint = 0 := by rw [hfy_eq t, map_zero]
    refine ⟨?_, ?_⟩
    · simp only [φy, z0, deriv_const', neg_zero, hfy', zero_apply,
        secantBarFst_const_snd, map_zero, add_zero]
    · simp only [secantBarSnd_const_snd, map_zero, zero_apply, add_zero, hadj_fz t]
      simp [φy, ψz, add_smul]
  have hfz_diff : DifferentiableAt ℝ (fun t ↦ secantBarSnd f z0 z0 z0 z0 t) 1 := by
    rw [show (fun t ↦ secantBarSnd f z0 z0 z0 z0 t) =
      fun t : ℝ ↦ (1 + t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) from funext hfz_eq]
    exact (((differentiableAt_const (1 : ℝ)).add differentiableAt_id).smul_const
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))))
  have hrep : z0 1 = adjointPhiZTerminalIndex2Repaired f g z0 z0 z0 z0 z0 ψz (φy 1) 1 :=
    eq_adjointPhiZTerminalIndex2Repaired_of_isAdjointDAESol one_pos hadj
      (differentiableAt_const e0) hfz_diff
      (((differentiableAt_const (1 : ℝ)).add differentiableAt_id).neg.smul_const e0)
      (by
        rw [hsecg_eq 1, ContinuousLinearMap.id_comp, secantBarSnd_self]
        have hu1 := hunit 1 ⟨zero_le_one, le_rfl⟩
        rwa [hgy_eq 1, ContinuousLinearMap.id_comp] at hu1)
  have hinterp : z0 = bdf1Interp 1 ZN := by
    ext t i
    rw [bdf1Interp_def, piecewiseLinearInterp_succ]
    simp [z0, ZN]
  refine ⟨f, g, z0, z0, z0, z0, z0, ψz, φy, z0, ZN, ZN, hf_cd, contDiff_fst,
    fun _ _ ↦ by simp [z0, f, g], fun _ ↦ by simp [ZN, f, g], hinterp, hinterp, hunit, hadj, hrep,
    ?_⟩
  have hM :
      ((secantBarSnd f z0 z0 z0 z0 1).adjoint).comp ((secantBarHessenberg g z0 z0 1).adjoint) =
      (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [hadj_fz 1, hsecg_eq 1, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.comp_id]
    norm_num
  have hinv_M : Ring.inverse (((secantBarSnd f z0 z0 z0 z0 1).adjoint).comp
      ((secantBarHessenberg g z0 z0 1).adjoint)) =
      (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [hM]
    exact Ring.inverse_unit ⟨(2 : ℝ) • ContinuousLinearMap.id ℝ _,
      (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _, by ext v i; simp, by ext v i; simp⟩
  have hd_ψz : deriv ψz 1 = -e0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(1 + t)) (-1) 1 := by
      have hsub : HasDerivAt (fun t : ℝ ↦ -1 - t) (0 - 1) 1 :=
        (hasDerivAt_const (1 : ℝ) (-1 : ℝ)).sub (hasDerivAt_id (1 : ℝ))
      have heq1 : (fun t : ℝ ↦ -(1 + t)) = fun t : ℝ ↦ -1 - t := by ext t; ring
      rw [heq1]
      simpa using hsub
    have heq_f : ψz = fun t : ℝ ↦ (-(1 + t)) • e0 := by
      ext t i; simp [ψz]
    rw [heq_f]
    simpa using (h1.smul_const e0).deriv
  rw [adjointPhiZTerminalIndex2Printed_def, hinv_M, hfy_eq 1, map_zero, map_zero, zero_apply,
    map_zero, zero_add, hd_ψz, sub_neg_eq_add, zero_add]
  intro heq
  have h0 : (z0 1 : Fin 1 → ℝ) 0 =
      (-((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) e0) : Fin 1 → ℝ) 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
  simp [z0, e0] at h0

/-- Universal negation of the printed Hessenberg index-2 adjoint terminal condition
`\label{eq:phi_z_final}` (`paper_BIT.tex:420`). -/
theorem not_forall_adjointPhiZTerminalIndex2Printed :
    ¬ (∀ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
        (g : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
        (y Y z Z ψy ψz φy φz : ℝ → EuclideanSpace ℝ (Fin 1)),
        ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
          f p.1 p.2.1 p.2.2) →
        ContDiff ℝ 2 (Function.uncurry g) →
        IsHessenbergDAESol f g 1 y z →
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          IsUnit ((hessenbergFDerivY g (y t) t).comp (daeFDerivZ f (y t) (z t) t))) →
        IsAdjointDAESol f (fun u _ t ↦ g u t) 1 y Y z Z ψy ψz φy φz →
        φz 1 = adjointPhiZTerminalIndex2Printed f g y Y z Z ψy ψz (φy 1) 1) := by
  intro hforall
  obtain ⟨f, g, y, Y, z, Z, ψy, ψz, φy, φz, _, _, hf, hg, hsol, _, _, _, hunit, hadj, _, hne⟩ :=
    exists_adjointPhiZTerminalIndex2Printed_discrepancy
  exact hne (hforall f g y Y z Z ψy ψz φy φz hf hg hsol hunit hadj)

end AdjointDAE

end Papers.arxiv_2507_03712
