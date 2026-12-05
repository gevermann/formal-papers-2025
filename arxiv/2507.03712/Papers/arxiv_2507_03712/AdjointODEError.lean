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

public import Papers.arxiv_2507_03712.Calculus
public import Papers.arxiv_2507_03712.AdjointDAE

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Index-Reduced Adjoint ODE Error Representations

Global and piecewise solution predicates for the adjoint ordinary differential equation (ODE)
system associated with the index-reduced form of semi-explicit index-1 and Hessenberg index-2
differential-algebraic equations (DAEs), together with unified cumulative interval and terminal
quantity-of-interest (QoI) error representations.

## Main declarations

- `Papers.arxiv_2507_03712`:
  - `IsAdjointODESol`, `isAdjointODESol_of_Ico`, `IsPiecewiseAdjointODESol`,
    `IsAdjointODESol.toIsPiecewiseAdjointODESol`.
  - `adjoint_ode_combined_qoi_error`, `adjoint_ode_qoiInterval_error`,
    `adjoint_ode_qoiTerminal_error`, `adjoint_ode_index1_qoiInterval_error`,
    `adjoint_ode_index1_qoiTerminal_error`, `adjoint_ode_index2_qoiInterval_error`,
    `adjoint_ode_index2_qoiTerminal_error`.

## Source correspondence

- `paper_BIT.tex` (`arXiv:2507.03712`):
  - `\label{subsec:ode_adjoint}`, `\label{eq:property_odeadj_property_1}`:
    `IsAdjointODESol`, `isAdjointODESol_of_Ico`, `IsPiecewiseAdjointODESol`,
    `IsAdjointODESol.toIsPiecewiseAdjointODESol`, and
    `secantBarFst_add_secantBarSnd_apply_sub_of_contDiff`.
  - `\label{lem:err_using_ode_adj}`, `\label{eq:err_da1_both_al_diff_vari}`:
    `adjoint_ode_combined_qoi_error`.
  - `\label{thm:err_using_ode_adj_diff}`, `\label{eq:err_commulative_diff_vari}`:
    `adjoint_ode_qoiInterval_error`, `adjoint_ode_index1_qoiInterval_error`,
    `adjoint_ode_index2_qoiInterval_error`.
  - `\label{thm:terminal_error_index1_from_ode_adj}`, `\label{eq:err_terminal_diff_vari}`:
    `adjoint_ode_qoiTerminal_error`, `adjoint_ode_index1_qoiTerminal_error`,
    `adjoint_ode_index2_qoiTerminal_error`.

## Source Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_03712

open MeasureTheory NumericalAnalysis
open scoped InnerProductSpace Topology Uniformity

/-! ### 1. Index-Reduced Adjoint ODE System -/

section AdjointODE
variable {n m : ℕ}
section AdjointODEPreds
variable (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
  (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m))
  (T : ℝ)
section GlobalAdjointODEPred
variable (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (z Z : ℝ → EuclideanSpace ℝ (Fin m))
  (ψy : ℝ → EuclideanSpace ℝ (Fin n)) (ψz : ℝ → EuclideanSpace ℝ (Fin m))
  (νy : ℝ → EuclideanSpace ℝ (Fin n)) (νz : ℝ → EuclideanSpace ℝ (Fin m))
/-- Solution predicate for the index-reduced adjoint ODE system on `[0, T]`:
`-\dot{\nu}^{(y)} = \bar{f}_y^T \nu^{(y)} + \bar{h}_y^T \nu^{(z)} + \psi^y` and
`-\dot{\nu}^{(z)} = \bar{f}_z^T \nu^{(y)} + \bar{h}_z^T \nu^{(z)} + \psi^z`. -/
def IsAdjointODESol : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T,
    -deriv νy t = (secantBarFst f y Y z Z t).adjoint (νy t) +
      (secantBarFst h y Y z Z t).adjoint (νz t) + ψy t ∧
    -deriv νz t = (secantBarSnd f y Y z Z t).adjoint (νy t) +
      (secantBarSnd h y Y z Z t).adjoint (νz t) + ψz t
/-- Definitional formula for `IsAdjointODESol`. -/
theorem isAdjointODESol_def : IsAdjointODESol f h T y Y z Z ψy ψz νy νz =
    (∀ t ∈ Set.Icc (0 : ℝ) T,
      -deriv νy t = (secantBarFst f y Y z Z t).adjoint (νy t) +
        (secantBarFst h y Y z Z t).adjoint (νz t) + ψy t ∧
      -deriv νz t = (secantBarSnd f y Y z Z t).adjoint (νy t) +
        (secantBarSnd h y Y z Z t).adjoint (νz t) + ψz t) := rfl
@[simp, grind =] theorem isAdjointODESol_iff : IsAdjointODESol f h T y Y z Z ψy ψz νy νz ↔
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      -deriv νy t = (secantBarFst f y Y z Z t).adjoint (νy t) +
        (secantBarFst h y Y z Z t).adjoint (νz t) + ψy t ∧
      -deriv νz t = (secantBarSnd f y Y z Z t).adjoint (νy t) +
        (secantBarSnd h y Y z Z t).adjoint (νz t) + ψz t := Iff.rfl
end GlobalAdjointODEPred
section PiecewiseAdjointODEPred
variable {N : ℕ} (nodes : Fin (N + 1) → ℝ)
  (y Y : ℝ → EuclideanSpace ℝ (Fin n)) (z Z : ℝ → EuclideanSpace ℝ (Fin m))
  (ψy : ℝ → EuclideanSpace ℝ (Fin n)) (ψz : ℝ → EuclideanSpace ℝ (Fin m))
  (νy : ℝ → EuclideanSpace ℝ (Fin n)) (νz : ℝ → EuclideanSpace ℝ (Fin m))
/-- Piecewise index-reduced adjoint ODE solution predicate across an ordered partition
`0 = nodes 0 ≤ … ≤ nodes N = T`. -/
def IsPiecewiseAdjointODESol : Prop :=
  (∀ k : Fin N, nodes k.castSucc ≤ nodes k.succ) ∧ nodes 0 = 0 ∧ nodes (Fin.last N) = T ∧
    ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      -deriv νy t = (secantBarFst f y Y z Z t).adjoint (νy t) +
        (secantBarFst h y Y z Z t).adjoint (νz t) + ψy t ∧
      -deriv νz t = (secantBarSnd f y Y z Z t).adjoint (νy t) +
        (secantBarSnd h y Y z Z t).adjoint (νz t) + ψz t
/-- Definitional formula for `IsPiecewiseAdjointODESol`. -/
theorem isPiecewiseAdjointODESol_def :
    IsPiecewiseAdjointODESol f h T nodes y Y z Z ψy ψz νy νz =
      ((∀ k : Fin N, nodes k.castSucc ≤ nodes k.succ) ∧ nodes 0 = 0 ∧ nodes (Fin.last N) = T ∧
        ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
          -deriv νy t = (secantBarFst f y Y z Z t).adjoint (νy t) +
            (secantBarFst h y Y z Z t).adjoint (νz t) + ψy t ∧
          -deriv νz t = (secantBarSnd f y Y z Z t).adjoint (νy t) +
            (secantBarSnd h y Y z Z t).adjoint (νz t) + ψz t) := rfl
@[simp, grind =] theorem isPiecewiseAdjointODESol_iff :
    IsPiecewiseAdjointODESol f h T nodes y Y z Z ψy ψz νy νz ↔
      (∀ k : Fin N, nodes k.castSucc ≤ nodes k.succ) ∧ nodes 0 = 0 ∧ nodes (Fin.last N) = T ∧
        ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
          -deriv νy t = (secantBarFst f y Y z Z t).adjoint (νy t) +
            (secantBarFst h y Y z Z t).adjoint (νz t) + ψy t ∧
          -deriv νz t = (secantBarSnd f y Y z Z t).adjoint (νy t) +
            (secantBarSnd h y Y z Z t).adjoint (νz t) + ψz t := Iff.rfl
end PiecewiseAdjointODEPred
end AdjointODEPreds
/-- Every global solution of `IsAdjointODESol` on `[0, T]` satisfies `IsPiecewiseAdjointODESol`
across any ordered partition `0 = nodes 0 ≤ … ≤ nodes N = T`. -/
theorem IsAdjointODESol.toIsPiecewiseAdjointODESol {N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {nodes : Fin (N + 1) → ℝ}
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {νy : ℝ → EuclideanSpace ℝ (Fin n)} {νz : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsol : IsAdjointODESol f h T y Y z Z ψy ψz νy νz)
    (hnodes : ∀ k : Fin N, nodes k.castSucc ≤ nodes k.succ)
    (h0 : nodes 0 = 0) (hlast : nodes (Fin.last N) = T) :
    IsPiecewiseAdjointODESol f h T nodes y Y z Z ψy ψz νy νz := by
  have hmono : Monotone nodes := Fin.monotone_iff_le_succ.mpr hnodes
  refine ⟨hnodes, h0, hlast, fun k t ht ↦ hsol t ⟨?_, ?_⟩⟩
  · linarith [h0 ▸ hmono (Fin.zero_le k.castSucc), ht.1]
  · linarith [hlast ▸ hmono (Fin.le_last k.succ), ht.2]
end AdjointODE

/-! ### 2. Index-Reduced Adjoint ODE Error Representations -/

section AdjointODEErrorRepresentations
variable {n m : ℕ}

private theorem continuousOn_intervalIntegral_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {G : ℝ → ℝ → E}
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc 0 1)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..1, G t s) (Set.Icc 0 T) := by
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  have hint_t : IntervalIntegrable (fun s ↦ G t s) volume 0 1 :=
    (hG.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs ↦ ⟨ht, hs⟩)).intervalIntegrable_of_Icc zero_le_one
  have hint_t₀ : IntervalIntegrable (fun s ↦ G t₀ s) volume 0 1 :=
    (hG.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs ↦ ⟨ht₀, hs⟩)).intervalIntegrable_of_Icc zero_le_one
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hint_t hint_t₀]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := ε / 2)
    fun s hs ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hp : dist (t, s) (t₀, s) < δ := by
        rw [Prod.dist_eq, dist_self, max_lt_iff]; exact ⟨hdist, hδ⟩
      have hres := hδ_prop (t, s) ⟨ht, Set.Ioc_subset_Icc_self hs⟩
        (t₀, s) ⟨ht₀, Set.Ioc_subset_Icc_self hs⟩ hp
      rw [dist_eq_norm] at hres; exact hres.le
  linarith [show |(1 : ℝ) - 0| = 1 by norm_num]

private theorem continuousOn_secantBarFst {k : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k)}
    (hF : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ F p.1 p.2.1 p.2.2))
    {T : ℝ} {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : ContinuousOn y (Set.Icc 0 T)) (hY : ContinuousOn Y (Set.Icc 0 T))
    (hz : ContinuousOn z (Set.Icc 0 T)) (hZ : ContinuousOn Z (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ secantBarFst F y Y z Z t) (Set.Icc 0 T) := by
  let Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin k) :=
    fun p ↦ F p.1 p.2.1 p.2.2
  have hΦ_diff : Differentiable ℝ Φ := hF.differentiable one_ne_zero
  let ι₁ : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ :=
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0
  let c₁ := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)
    (EuclideanSpace ℝ (Fin k))).flip ι₁
  have heq : (fun t ↦ secantBarFst F y Y z Z t) = fun t ↦ ∫ s in (0 : ℝ)..1,
      c₁ (fderiv ℝ Φ (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t)) := by
    funext t; rw [secantBarFst_def, secantFDerivFst_def]; congr 1; funext s
    refine ContinuousLinearMap.ext fun u ↦ ?_
    have hin : HasFDerivAt (fun u' : EuclideanSpace ℝ (Fin n) ↦
        (u', secantPoint (z t) (Z t) s, t)) ι₁ (secantPoint (y t) (Y t) s) :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    have hcomp :=
      (hΦ_diff (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t)).hasFDerivAt.comp
        (secantPoint (y t) (Y t) s) hin
    exact DFunLike.congr_fun hcomp.fderiv u
  rw [heq]; refine continuousOn_intervalIntegral_Icc ?_
  let S := Set.Icc 0 T ×ˢ Set.Icc (0 : ℝ) 1
  have hfst : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) S := continuousOn_fst
  have hsnd : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) S := continuousOn_snd
  have hpt_y : ContinuousOn (fun p : ℝ × ℝ ↦ secantPoint (y p.1) (Y p.1) p.2) S :=
    (hsnd.smul (hy.comp hfst fun _ h ↦ h.1)).add
      (((continuousOn_const.sub hsnd)).smul (hY.comp hfst fun _ h ↦ h.1))
  have hpt_z : ContinuousOn (fun p : ℝ × ℝ ↦ secantPoint (z p.1) (Z p.1) p.2) S :=
    (hsnd.smul (hz.comp hfst fun _ h ↦ h.1)).add
      (((continuousOn_const.sub hsnd)).smul (hZ.comp hfst fun _ h ↦ h.1))
  have hfst' : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) (Set.Icc 0 T ×ˢ Set.Icc (0 : ℝ) 1) :=
    continuousOn_fst
  exact (c₁.continuous.comp (hF.continuous_fderiv one_ne_zero)).comp_continuousOn
    (hpt_y.prodMk (hpt_z.prodMk hfst'))

private theorem continuousOn_secantBarSnd {k : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k)}
    (hF : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ F p.1 p.2.1 p.2.2))
    {T : ℝ} {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : ContinuousOn y (Set.Icc 0 T)) (hY : ContinuousOn Y (Set.Icc 0 T))
    (hz : ContinuousOn z (Set.Icc 0 T)) (hZ : ContinuousOn Z (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ secantBarSnd F y Y z Z t) (Set.Icc 0 T) := by
  let Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin k) :=
    fun p ↦ F p.1 p.2.1 p.2.2
  have hΦ_diff : Differentiable ℝ Φ := hF.differentiable one_ne_zero
  let ι₂ : EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ :=
    (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)).prod
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).prod 0)
  let c₂ := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m))
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ)
    (EuclideanSpace ℝ (Fin k))).flip ι₂
  have heq : (fun t ↦ secantBarSnd F y Y z Z t) = fun t ↦ ∫ s in (0 : ℝ)..1,
      c₂ (fderiv ℝ Φ (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t)) := by
    funext t; rw [secantBarSnd_def, secantFDerivSnd_def]; congr 1; funext s
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hin : HasFDerivAt (fun v' : EuclideanSpace ℝ (Fin m) ↦
        (secantPoint (y t) (Y t) s, v', t)) ι₂ (secantPoint (z t) (Z t) s) :=
      (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
    have hcomp :=
      (hΦ_diff (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t)).hasFDerivAt.comp
        (secantPoint (z t) (Z t) s) hin
    exact DFunLike.congr_fun hcomp.fderiv v
  rw [heq]; refine continuousOn_intervalIntegral_Icc ?_
  let S := Set.Icc 0 T ×ˢ Set.Icc (0 : ℝ) 1
  have hfst : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) S := continuousOn_fst
  have hsnd : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) S := continuousOn_snd
  have hpt_y : ContinuousOn (fun p : ℝ × ℝ ↦ secantPoint (y p.1) (Y p.1) p.2) S :=
    (hsnd.smul (hy.comp hfst fun _ h ↦ h.1)).add
      (((continuousOn_const.sub hsnd)).smul (hY.comp hfst fun _ h ↦ h.1))
  have hpt_z : ContinuousOn (fun p : ℝ × ℝ ↦ secantPoint (z p.1) (Z p.1) p.2) S :=
    (hsnd.smul (hz.comp hfst fun _ h ↦ h.1)).add
      (((continuousOn_const.sub hsnd)).smul (hZ.comp hfst fun _ h ↦ h.1))
  have hfst' : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) (Set.Icc 0 T ×ˢ Set.Icc (0 : ℝ) 1) :=
    continuousOn_fst
  exact (c₂.continuous.comp (hF.continuous_fderiv one_ne_zero)).comp_continuousOn
    (hpt_y.prodMk (hpt_z.prodMk hfst'))

private theorem continuousOn_adjoint_apply {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {s : Set ℝ} {A : ℝ → H₁ →L[ℝ] H₂}
    {v : ℝ → H₂} (hA : ContinuousOn A s) (hv : ContinuousOn v s) :
    ContinuousOn (fun t ↦ (A t).adjoint (v t)) s :=
  ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H₁)
    (F := H₂)).toContinuousLinearEquiv.continuous.comp_continuousOn hA).clm_apply hv

/-- Extending an index-reduced adjoint ODE solution from `[0, T)`
to `[0, T]` (`0 < T`) by continuity when `f, h` are `C^1`, `y, Y, z, Z, \psi^y, \psi^z` are
continuous on `[0, T]`, and `\nu^{(y)}, \nu^{(z)}` are `C^1`. -/
theorem isAdjointODESol_of_Ico
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} (hT : 0 < T)
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hh : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ h p.1 p.2.1 p.2.2))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {νy : ℝ → EuclideanSpace ℝ (Fin n)} {νz : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_cont : ContinuousOn y (Set.Icc 0 T)) (hY_cont : ContinuousOn Y (Set.Icc 0 T))
    (hz_cont : ContinuousOn z (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hψy_cont : ContinuousOn ψy (Set.Icc 0 T)) (hψz_cont : ContinuousOn ψz (Set.Icc 0 T))
    (hνy : ContDiff ℝ 1 νy) (hνz : ContDiff ℝ 1 νz)
    (hico : ∀ t ∈ Set.Ico (0 : ℝ) T,
      -deriv νy t = (secantBarFst f y Y z Z t).adjoint (νy t) +
        (secantBarFst h y Y z Z t).adjoint (νz t) + ψy t ∧
      -deriv νz t = (secantBarSnd f y Y z Z t).adjoint (νy t) +
        (secantBarSnd h y Y z Z t).adjoint (νz t) + ψz t) :
    IsAdjointODESol f h T y Y z Z ψy ψz νy νz := by
  have hνy_cont : ContinuousOn νy (Set.Icc 0 T) := hνy.continuous.continuousOn
  have hνz_cont : ContinuousOn νz (Set.Icc 0 T) := hνz.continuous.continuousOn
  have hL₁ : ContinuousOn (fun t ↦ -deriv νy t) (Set.Icc 0 T) :=
    hνy.continuous_deriv_one.neg.continuousOn
  have hL₂ : ContinuousOn (fun t ↦ -deriv νz t) (Set.Icc 0 T) :=
    hνz.continuous_deriv_one.neg.continuousOn
  have hR₁ : ContinuousOn (fun t ↦ (secantBarFst f y Y z Z t).adjoint (νy t) +
      (secantBarFst h y Y z Z t).adjoint (νz t) + ψy t) (Set.Icc 0 T) :=
    ((continuousOn_adjoint_apply (continuousOn_secantBarFst hf hy_cont hY_cont hz_cont hZ_cont)
      hνy_cont).add (continuousOn_adjoint_apply
      (continuousOn_secantBarFst hh hy_cont hY_cont hz_cont hZ_cont) hνz_cont)).add hψy_cont
  have hR₂ : ContinuousOn (fun t ↦ (secantBarSnd f y Y z Z t).adjoint (νy t) +
      (secantBarSnd h y Y z Z t).adjoint (νz t) + ψz t) (Set.Icc 0 T) :=
    ((continuousOn_adjoint_apply (continuousOn_secantBarSnd hf hy_cont hY_cont hz_cont hZ_cont)
      hνy_cont).add (continuousOn_adjoint_apply
      (continuousOn_secantBarSnd hh hy_cont hY_cont hz_cont hZ_cont) hνz_cont)).add hψz_cont
  have hsub : Set.Icc (0 : ℝ) T ⊆ closure (Set.Ico (0 : ℝ) T) := (closure_Ico hT.ne).symm.subset
  have hEq₁ := Set.EqOn.of_subset_closure (fun t ht ↦ (hico t ht).1) hL₁ hR₁
    Set.Ico_subset_Icc_self hsub
  have hEq₂ := Set.EqOn.of_subset_closure (fun t ht ↦ (hico t ht).2) hL₂ hR₂
    Set.Ico_subset_Icc_self hsub
  exact fun t ht ↦ ⟨hEq₁ ht, hEq₂ ht⟩

private theorem intervalIntegrable_Icc_of_eq_on_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (heq : ∀ t ∈ Set.Ioo a b, f t = g t) :
    IntervalIntegrable f volume a b := by
  refine (hg.intervalIntegrable_of_Icc hab).congr_uIoo ?_
  rw [Set.uIoo_of_le hab]; exact fun t ht ↦ (heq t ht).symm

private theorem intervalIntegrable_nodes {N : ℕ} (nodes : Fin (N + 1) → ℝ) {g : ℝ → ℝ}
    (hg : ∀ k : Fin N, IntervalIntegrable g volume (nodes k.castSucc) (nodes k.succ)) :
    IntervalIntegrable g volume (nodes 0) (nodes (Fin.last N)) := by
  induction N with
  | zero => simp [Fin.last]
  | succ m ih =>
    refine (ih (nodes ∘ Fin.castSucc) fun j ↦ ?_).trans (hg (Fin.last m))
    dsimp only [Function.comp_apply]; rw [← Fin.succ_castSucc]; exact hg j.castSucc

private theorem intervalIntegral_eq_of_eq_on_Ioo_nodes {N : ℕ} {nodes : Fin (N + 1) → ℝ}
    (hnodes : ∀ k : Fin N, nodes k.castSucc ≤ nodes k.succ) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ∀ k : Fin N, IntervalIntegrable g₁ volume (nodes k.castSucc) (nodes k.succ))
    (hg₂ : ∀ k : Fin N, IntervalIntegrable g₂ volume (nodes k.castSucc) (nodes k.succ))
    (heq : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), g₁ t = g₂ t) :
    (∫ t in (nodes 0)..(nodes (Fin.last N)), g₁ t) =
      (∫ t in (nodes 0)..(nodes (Fin.last N)), g₂ t) := by
  induction N with
  | zero => simp [Fin.last]
  | succ m ih =>
    let nodes' : Fin (m + 1) → ℝ := nodes ∘ Fin.castSucc
    have hnodes' : ∀ j : Fin m, nodes' j.castSucc ≤ nodes' j.succ := fun j ↦ by
      dsimp only [nodes', Function.comp_apply]; rw [← Fin.succ_castSucc]; exact hnodes j.castSucc
    have hcast : ∀ {g : ℝ → ℝ},
        (∀ k : Fin (m + 1), IntervalIntegrable g volume (nodes k.castSucc) (nodes k.succ)) →
        (∀ j : Fin m, IntervalIntegrable g volume (nodes' j.castSucc) (nodes' j.succ)) :=
      fun hg j ↦ by
        dsimp only [nodes', Function.comp_apply]; rw [← Fin.succ_castSucc]; exact hg j.castSucc
    have hsplit : ∀ {g : ℝ → ℝ},
        (∀ k : Fin (m + 1), IntervalIntegrable g volume (nodes k.castSucc) (nodes k.succ)) →
        (∫ t in (nodes 0)..(nodes (Fin.last (m + 1))), g t) =
          (∫ t in (nodes' 0)..(nodes' (Fin.last m)), g t) +
            (∫ t in (nodes (Fin.last m).castSucc)..(nodes (Fin.last (m + 1))), g t) := fun hg ↦ by
      simp only [nodes', Function.comp_apply, Fin.castSucc_zero, ← Fin.succ_last m]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_nodes nodes' (hcast hg)) (hg (Fin.last m))).symm
    have heq' : ∀ j : Fin m, ∀ t ∈ Set.Ioo (nodes' j.castSucc) (nodes' j.succ), g₁ t = g₂ t :=
      fun j t ht ↦ by
        have ht' : t ∈ Set.Ioo (nodes j.castSucc.castSucc) (nodes j.castSucc.succ) := by
          change t ∈ Set.Ioo (nodes j.castSucc.castSucc) (nodes j.succ.castSucc) at ht
          rwa [← Fin.succ_castSucc] at ht
        exact heq j.castSucc t ht'
    rw [hsplit hg₁, hsplit hg₂, ih hnodes' (hcast hg₁) (hcast hg₂) heq',
      ← Fin.succ_last m,
      intervalIntegral.integral_congr_Ioo_of_le (hnodes (Fin.last m)) (heq (Fin.last m))]

private theorem l2TimeInner_secantBar_adjoint_add {k : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k)}
    (hF : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ F p.1 p.2.1 p.2.2))
    {T : ℝ} (hT : 0 ≤ T) {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {φ : ℝ → EuclideanSpace ℝ (Fin k)}
    (hy : ContinuousOn y (Set.Icc 0 T)) (hY : ContinuousOn Y (Set.Icc 0 T))
    (hz : ContinuousOn z (Set.Icc 0 T)) (hZ : ContinuousOn Z (Set.Icc 0 T))
    (hφ : ContinuousOn φ (Set.Icc 0 T)) :
    l2TimeInner 0 T (fun t ↦ (secantBarFst F y Y z Z t).adjoint (φ t)) (fun t ↦ y t - Y t) +
      l2TimeInner 0 T (fun t ↦ (secantBarSnd F y Y z Z t).adjoint (φ t)) (fun t ↦ z t - Z t) =
      l2TimeInner 0 T φ (fun t ↦ F (y t) (z t) t - F (Y t) (Z t) t) := by
  rw [l2TimeInner_adjoint_apply, l2TimeInner_adjoint_apply, l2TimeInner_def, l2TimeInner_def,
    l2TimeInner_def]
  have hi1 : IntervalIntegrable
      (fun t ↦ inner ℝ (φ t) (secantBarFst F y Y z Z t (y t - Y t))) volume 0 T :=
    (hφ.inner ((continuousOn_secantBarFst hF hy hY hz hZ).clm_apply
      (hy.sub hY))).intervalIntegrable_of_Icc hT
  have hi2 : IntervalIntegrable
      (fun t ↦ inner ℝ (φ t) (secantBarSnd F y Y z Z t (z t - Z t))) volume 0 T :=
    (hφ.inner ((continuousOn_secantBarSnd hF hy hY hz hZ).clm_apply
      (hz.sub hZ))).intervalIntegrable_of_Icc hT
  rw [← intervalIntegral.integral_add hi1 hi2]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hFt : ContDiff ℝ 1 (Function.uncurry (fun u v ↦ F u v t)) :=
    hF.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  rw [← inner_add_right, secantBarFst_add_secantBarSnd_apply_sub_of_contDiff hFt y Y z Z]

/-- Unified index-reduced adjoint ODE error representation expressing the sum of cumulative
interval and terminal QoI
errors in terms of initial errors and space-time residuals of the index-reduced ODE system. -/
theorem adjoint_ode_combined_qoi_error {N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {nodes : Fin (N + 1) → ℝ}
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hh : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ h p.1 p.2.1 p.2.2))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {νy : ℝ → EuclideanSpace ℝ (Fin n)} {νz : ℝ → EuclideanSpace ℝ (Fin m)}
    {ζy : EuclideanSpace ℝ (Fin n)} {ζz : EuclideanSpace ℝ (Fin m)}
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hz_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ z t)
    (hode : ∀ t ∈ Set.Icc (0 : ℝ) T,
      deriv y t = f (y t) (z t) t ∧ deriv z t = h (y t) (z t) t)
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hY_c1 : ∀ k : Fin N, ∃ dY : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn dY (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Y (dY t) t)
    (hZ_c1 : ∀ k : Fin N, ∃ dZ : ℝ → EuclideanSpace ℝ (Fin m),
      ContinuousOn dZ (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Z (dZ t) t)
    (hψy_cont : ContinuousOn ψy (Set.Icc 0 T)) (hψz_cont : ContinuousOn ψz (Set.Icc 0 T))
    (hνy_cont : ContinuousOn νy (Set.Icc 0 T)) (hνz_cont : ContinuousOn νz (Set.Icc 0 T))
    (hνy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νy t)
    (hνz_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νz t)
    (hadj : IsPiecewiseAdjointODESol f h T nodes y Y z Z ψy ψz νy νz)
    (hνyT : νy T = ζy) (hνzT : νz T = ζz) :
    qoiIntervalError T ψy ψz y Y z Z + qoiTerminalError T ζy ζz y Y z Z =
      inner ℝ (νy 0) (y 0 - Y 0) + inner ℝ (νz 0) (z 0 - Z 0) +
        l2TimeInner 0 T νy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T νz (fun t ↦ h (Y t) (Z t) t - deriv Z t) := by
  obtain ⟨hnodes, h0, hlast, hadj_eq⟩ := hadj
  have hmono : Monotone nodes := Fin.monotone_iff_le_succ.mpr hnodes
  have hT_nonneg : 0 ≤ T := by linarith [h0 ▸ hlast ▸ hmono (Fin.zero_le (Fin.last N))]
  have hsub_Icc : ∀ k : Fin N, Set.Icc (nodes k.castSucc) (nodes k.succ) ⊆ Set.Icc 0 T :=
    fun k t ht ↦ ⟨by linarith [h0 ▸ hmono (Fin.zero_le k.castSucc), ht.1],
      by linarith [hlast ▸ hmono (Fin.le_last k.succ), ht.2]⟩
  have hy_cont : ContinuousOn y (Set.Icc 0 T) :=
    fun t ht ↦ (DifferentiableAt.continuousAt (hy_diff t ht)).continuousWithinAt
  have hz_cont : ContinuousOn z (Set.Icc 0 T) :=
    fun t ht ↦ (DifferentiableAt.continuousAt (hz_diff t ht)).continuousWithinAt
  have hey_cont : ContinuousOn (fun t ↦ y t - Y t) (Set.Icc 0 T) := hy_cont.sub hY_cont
  have hez_cont : ContinuousOn (fun t ↦ z t - Z t) (Set.Icc 0 T) := hz_cont.sub hZ_cont
  have hfy_cont : ContinuousOn (fun t ↦ (secantBarFst f y Y z Z t).adjoint (νy t)) (Set.Icc 0 T) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
      (F := EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv.continuous.comp_continuousOn
      (continuousOn_secantBarFst hf hy_cont hY_cont hz_cont hZ_cont)).clm_apply hνy_cont
  have hhy_cont : ContinuousOn (fun t ↦ (secantBarFst h y Y z Z t).adjoint (νz t)) (Set.Icc 0 T) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
      (F := EuclideanSpace ℝ (Fin m))).toContinuousLinearEquiv.continuous.comp_continuousOn
      (continuousOn_secantBarFst hh hy_cont hY_cont hz_cont hZ_cont)).clm_apply hνz_cont
  have hfz_cont : ContinuousOn (fun t ↦ (secantBarSnd f y Y z Z t).adjoint (νy t)) (Set.Icc 0 T) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin m))
      (F := EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv.continuous.comp_continuousOn
      (continuousOn_secantBarSnd hf hy_cont hY_cont hz_cont hZ_cont)).clm_apply hνy_cont
  have hhz_cont : ContinuousOn (fun t ↦ (secantBarSnd h y Y z Z t).adjoint (νz t)) (Set.Icc 0 T) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin m))
      (F := EuclideanSpace ℝ (Fin m))).toContinuousLinearEquiv.continuous.comp_continuousOn
      (continuousOn_secantBarSnd hh hy_cont hY_cont hz_cont hZ_cont)).clm_apply hνz_cont
  have hdy_cont : ContinuousOn (fun t ↦ deriv y t) (Set.Icc 0 T) :=
    (hf.continuous.comp_continuousOn
      (hy_cont.prodMk (hz_cont.prodMk continuousOn_id))).congr (fun t ht ↦ (hode t ht).1)
  have hdz_cont : ContinuousOn (fun t ↦ deriv z t) (Set.Icc 0 T) :=
    (hh.continuous.comp_continuousOn
      (hy_cont.prodMk (hz_cont.prodMk continuousOn_id))).congr (fun t ht ↦ (hode t ht).2)
  have hint_dνy : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ inner ℝ (-deriv νy t) (y t - Y t)) volume (nodes k.castSucc) (nodes k.succ) :=
    fun k ↦ intervalIntegrable_Icc_of_eq_on_Ioo (hnodes k)
      ((((hfy_cont.add hhy_cont).add hψy_cont).mono (hsub_Icc k)).inner
        (hey_cont.mono (hsub_Icc k)))
      (fun t ht ↦ by simp only [Pi.add_apply]; rw [(hadj_eq k t ht).1])
  have hint_dνz : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ inner ℝ (-deriv νz t) (z t - Z t)) volume (nodes k.castSucc) (nodes k.succ) :=
    fun k ↦ intervalIntegrable_Icc_of_eq_on_Ioo (hnodes k)
      ((((hfz_cont.add hhz_cont).add hψz_cont).mono (hsub_Icc k)).inner
        (hez_cont.mono (hsub_Icc k)))
      (fun t ht ↦ by simp only [Pi.add_apply]; rw [(hadj_eq k t ht).2])
  have hint_dey : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ inner ℝ (νy t) (deriv (fun s ↦ y s - Y s) t)) volume
      (nodes k.castSucc) (nodes k.succ) := fun k ↦ by
    obtain ⟨dY, hdY_cont, hdY_eq⟩ := hY_c1 k
    refine intervalIntegrable_Icc_of_eq_on_Ioo (hnodes k)
      ((hνy_cont.mono (hsub_Icc k)).inner ((hdy_cont.mono (hsub_Icc k)).sub hdY_cont))
      (fun t ht ↦ ?_)
    have hsub_d : HasDerivAt (fun s ↦ y s - Y s) (deriv y t - dY t) t :=
      (hy_diff t (hsub_Icc k (Set.Ioo_subset_Icc_self ht))).hasDerivAt.sub (hdY_eq t ht)
    simp only [Pi.sub_apply]; rw [hsub_d.deriv]
  have hint_dez : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ inner ℝ (νz t) (deriv (fun s ↦ z s - Z s) t)) volume
      (nodes k.castSucc) (nodes k.succ) := fun k ↦ by
    obtain ⟨dZ, hdZ_cont, hdZ_eq⟩ := hZ_c1 k
    refine intervalIntegrable_Icc_of_eq_on_Ioo (hnodes k)
      ((hνz_cont.mono (hsub_Icc k)).inner ((hdz_cont.mono (hsub_Icc k)).sub hdZ_cont))
      (fun t ht ↦ ?_)
    have hsub_d : HasDerivAt (fun s ↦ z s - Z s) (deriv z t - dZ t) t :=
      (hz_diff t (hsub_Icc k (Set.Ioo_subset_Icc_self ht))).hasDerivAt.sub (hdZ_eq t ht)
    simp only [Pi.sub_apply]; rw [hsub_d.deriv]
  have hψy_split : l2TimeInner 0 T ψy (fun t ↦ y t - Y t) =
      l2TimeInner 0 T (fun t ↦ -deriv νy t) (fun t ↦ y t - Y t) -
        l2TimeInner 0 T (fun t ↦ (secantBarFst f y Y z Z t).adjoint (νy t)) (fun t ↦ y t - Y t) -
        l2TimeInner 0 T (fun t ↦ (secantBarFst h y Y z Z t).adjoint (νz t))
          (fun t ↦ y t - Y t) := by
    have hi_fy : ∀ k : Fin N, IntervalIntegrable
        (fun t ↦ inner ℝ ((secantBarFst f y Y z Z t).adjoint (νy t)) (y t - Y t)) volume
        (nodes k.castSucc) (nodes k.succ) := fun k ↦
      ((hfy_cont.mono (hsub_Icc k)).inner (hey_cont.mono (hsub_Icc k))).intervalIntegrable_of_Icc
        (hnodes k)
    have hi_hy : ∀ k : Fin N, IntervalIntegrable
        (fun t ↦ inner ℝ ((secantBarFst h y Y z Z t).adjoint (νz t)) (y t - Y t)) volume
        (nodes k.castSucc) (nodes k.succ) := fun k ↦
      ((hhy_cont.mono (hsub_Icc k)).inner (hey_cont.mono (hsub_Icc k))).intervalIntegrable_of_Icc
        (hnodes k)
    have hi_ψy : ∀ k : Fin N, IntervalIntegrable (fun t ↦ inner ℝ (ψy t) (y t - Y t)) volume
        (nodes k.castSucc) (nodes k.succ) := fun k ↦
      ((hψy_cont.mono (hsub_Icc k)).inner (hey_cont.mono (hsub_Icc k))).intervalIntegrable_of_Icc
        (hnodes k)
    have hfull_fy : IntervalIntegrable
        (fun t ↦ inner ℝ ((secantBarFst f y Y z Z t).adjoint (νy t)) (y t - Y t)) volume 0 T :=
      (hfy_cont.inner hey_cont).intervalIntegrable_of_Icc hT_nonneg
    have hfull_hy : IntervalIntegrable
        (fun t ↦ inner ℝ ((secantBarFst h y Y z Z t).adjoint (νz t)) (y t - Y t)) volume 0 T :=
      (hhy_cont.inner hey_cont).intervalIntegrable_of_Icc hT_nonneg
    have hfull_ψy : IntervalIntegrable (fun t ↦ inner ℝ (ψy t) (y t - Y t)) volume 0 T :=
      (hψy_cont.inner hey_cont).intervalIntegrable_of_Icc hT_nonneg
    have heq_nodes := intervalIntegral_eq_of_eq_on_Ioo_nodes hnodes hint_dνy
      (fun k ↦ ((hi_fy k).add (hi_hy k)).add (hi_ψy k))
      (fun k t ht ↦ by rw [(hadj_eq k t ht).1]; simp only [inner_add_left])
    rw [h0, hlast, intervalIntegral.integral_add (hfull_fy.add hfull_hy) hfull_ψy,
      intervalIntegral.integral_add hfull_fy hfull_hy] at heq_nodes
    simp only [l2TimeInner_def]; linarith
  have hψz_split : l2TimeInner 0 T ψz (fun t ↦ z t - Z t) =
      l2TimeInner 0 T (fun t ↦ -deriv νz t) (fun t ↦ z t - Z t) -
        l2TimeInner 0 T (fun t ↦ (secantBarSnd f y Y z Z t).adjoint (νy t)) (fun t ↦ z t - Z t) -
        l2TimeInner 0 T (fun t ↦ (secantBarSnd h y Y z Z t).adjoint (νz t))
          (fun t ↦ z t - Z t) := by
    have hi_fz : ∀ k : Fin N, IntervalIntegrable
        (fun t ↦ inner ℝ ((secantBarSnd f y Y z Z t).adjoint (νy t)) (z t - Z t)) volume
        (nodes k.castSucc) (nodes k.succ) := fun k ↦
      ((hfz_cont.mono (hsub_Icc k)).inner (hez_cont.mono (hsub_Icc k))).intervalIntegrable_of_Icc
        (hnodes k)
    have hi_hz : ∀ k : Fin N, IntervalIntegrable
        (fun t ↦ inner ℝ ((secantBarSnd h y Y z Z t).adjoint (νz t)) (z t - Z t)) volume
        (nodes k.castSucc) (nodes k.succ) := fun k ↦
      ((hhz_cont.mono (hsub_Icc k)).inner (hez_cont.mono (hsub_Icc k))).intervalIntegrable_of_Icc
        (hnodes k)
    have hi_ψz : ∀ k : Fin N, IntervalIntegrable (fun t ↦ inner ℝ (ψz t) (z t - Z t)) volume
        (nodes k.castSucc) (nodes k.succ) := fun k ↦
      ((hψz_cont.mono (hsub_Icc k)).inner (hez_cont.mono (hsub_Icc k))).intervalIntegrable_of_Icc
        (hnodes k)
    have hfull_fz : IntervalIntegrable
        (fun t ↦ inner ℝ ((secantBarSnd f y Y z Z t).adjoint (νy t)) (z t - Z t)) volume 0 T :=
      (hfz_cont.inner hez_cont).intervalIntegrable_of_Icc hT_nonneg
    have hfull_hz : IntervalIntegrable
        (fun t ↦ inner ℝ ((secantBarSnd h y Y z Z t).adjoint (νz t)) (z t - Z t)) volume 0 T :=
      (hhz_cont.inner hez_cont).intervalIntegrable_of_Icc hT_nonneg
    have hfull_ψz : IntervalIntegrable (fun t ↦ inner ℝ (ψz t) (z t - Z t)) volume 0 T :=
      (hψz_cont.inner hez_cont).intervalIntegrable_of_Icc hT_nonneg
    have heq_nodes := intervalIntegral_eq_of_eq_on_Ioo_nodes hnodes hint_dνz
      (fun k ↦ ((hi_fz k).add (hi_hz k)).add (hi_ψz k))
      (fun k t ht ↦ by rw [(hadj_eq k t ht).2]; simp only [inner_add_left])
    rw [h0, hlast, intervalIntegral.integral_add (hfull_fz.add hfull_hz) hfull_ψz,
      intervalIntegral.integral_add hfull_fz hfull_hz] at heq_nodes
    simp only [l2TimeInner_def]; linarith
  have hibp_y := l2TimeInner_neg_deriv_left_piecewise (e := fun t ↦ y t - Y t)
    hnodes (h0 ▸ hlast ▸ hνy_cont) (h0 ▸ hlast ▸ hey_cont) hνy_diff
    (fun k t ht ↦ (hy_diff t (hsub_Icc k (Set.Ioo_subset_Icc_self ht))).sub
      (let ⟨_, _, hdY_eq⟩ := hY_c1 k; (hdY_eq t ht).differentiableAt))
    hint_dνy hint_dey
  rw [h0, hlast] at hibp_y
  have hibp_z := l2TimeInner_neg_deriv_left_piecewise (e := fun t ↦ z t - Z t)
    hnodes (h0 ▸ hlast ▸ hνz_cont) (h0 ▸ hlast ▸ hez_cont) hνz_diff
    (fun k t ht ↦ (hz_diff t (hsub_Icc k (Set.Ioo_subset_Icc_self ht))).sub
      (let ⟨_, _, hdZ_eq⟩ := hZ_c1 k; (hdZ_eq t ht).differentiableAt))
    hint_dνz hint_dez
  rw [h0, hlast] at hibp_z
  have hres_y : l2TimeInner 0 T νy (deriv (fun s ↦ y s - Y s)) -
      l2TimeInner 0 T νy (fun t ↦ f (y t) (z t) t - f (Y t) (Z t) t) =
      l2TimeInner 0 T νy (fun t ↦ f (Y t) (Z t) t - deriv Y t) := by
    have hi_fy_err : IntervalIntegrable
        (fun t ↦ inner ℝ (νy t) (f (y t) (z t) t - f (Y t) (Z t) t)) volume 0 T :=
      (hνy_cont.inner ((hf.continuous.comp_continuousOn
        (hy_cont.prodMk (hz_cont.prodMk continuousOn_id))).sub
        (hf.continuous.comp_continuousOn
          (hY_cont.prodMk (hZ_cont.prodMk continuousOn_id))))).intervalIntegrable_of_Icc hT_nonneg
    have hfull_dey : IntervalIntegrable
        (fun t ↦ inner ℝ (νy t) (deriv (fun s ↦ y s - Y s) t)) volume 0 T :=
      h0 ▸ hlast ▸ intervalIntegrable_nodes nodes hint_dey
    have heq_sub := intervalIntegral_eq_of_eq_on_Ioo_nodes
      (g₂ := fun t ↦ inner ℝ (νy t) (f (Y t) (Z t) t - deriv Y t)) hnodes
      (fun k ↦ (hint_dey k).sub (hi_fy_err.mono_set
        (by rw [Set.uIcc_of_le (hnodes k), Set.uIcc_of_le hT_nonneg]; exact hsub_Icc k)))
      (fun k ↦ by
        obtain ⟨dY, hdY_cont, hdY_eq⟩ := hY_c1 k
        refine intervalIntegrable_Icc_of_eq_on_Ioo (hnodes k)
          ((hνy_cont.mono (hsub_Icc k)).inner (((hf.continuous.comp_continuousOn
            (hY_cont.prodMk (hZ_cont.prodMk continuousOn_id))).mono (hsub_Icc k)).sub hdY_cont))
          (fun t ht ↦ ?_)
        simp only [Pi.sub_apply, Function.comp_apply, id_eq]; rw [(hdY_eq t ht).deriv])
      (fun k t ht ↦ by
        obtain ⟨dY, _, hdY_eq⟩ := hY_c1 k
        have ht_Icc := hsub_Icc k (Set.Ioo_subset_Icc_self ht)
        have hsub_d : HasDerivAt (fun s ↦ y s - Y s) (deriv y t - dY t) t :=
          (hy_diff t ht_Icc).hasDerivAt.sub (hdY_eq t ht)
        rw [hsub_d.deriv, (hdY_eq t ht).deriv, (hode t ht_Icc).1, ← inner_sub_right]
        congr 1; abel)
    rw [h0, hlast, intervalIntegral.integral_sub hfull_dey hi_fy_err] at heq_sub
    rw [l2TimeInner_def, l2TimeInner_def, l2TimeInner_def]; exact heq_sub
  have hres_z : l2TimeInner 0 T νz (deriv (fun s ↦ z s - Z s)) -
      l2TimeInner 0 T νz (fun t ↦ h (y t) (z t) t - h (Y t) (Z t) t) =
      l2TimeInner 0 T νz (fun t ↦ h (Y t) (Z t) t - deriv Z t) := by
    have hi_hz_err : IntervalIntegrable
        (fun t ↦ inner ℝ (νz t) (h (y t) (z t) t - h (Y t) (Z t) t)) volume 0 T :=
      (hνz_cont.inner ((hh.continuous.comp_continuousOn
        (hy_cont.prodMk (hz_cont.prodMk continuousOn_id))).sub
        (hh.continuous.comp_continuousOn
          (hY_cont.prodMk (hZ_cont.prodMk continuousOn_id))))).intervalIntegrable_of_Icc hT_nonneg
    have hfull_dez : IntervalIntegrable
        (fun t ↦ inner ℝ (νz t) (deriv (fun s ↦ z s - Z s) t)) volume 0 T :=
      h0 ▸ hlast ▸ intervalIntegrable_nodes nodes hint_dez
    have heq_sub := intervalIntegral_eq_of_eq_on_Ioo_nodes
      (g₂ := fun t ↦ inner ℝ (νz t) (h (Y t) (Z t) t - deriv Z t)) hnodes
      (fun k ↦ (hint_dez k).sub (hi_hz_err.mono_set
        (by rw [Set.uIcc_of_le (hnodes k), Set.uIcc_of_le hT_nonneg]; exact hsub_Icc k)))
      (fun k ↦ by
        obtain ⟨dZ, hdZ_cont, hdZ_eq⟩ := hZ_c1 k
        refine intervalIntegrable_Icc_of_eq_on_Ioo (hnodes k)
          ((hνz_cont.mono (hsub_Icc k)).inner (((hh.continuous.comp_continuousOn
            (hY_cont.prodMk (hZ_cont.prodMk continuousOn_id))).mono (hsub_Icc k)).sub hdZ_cont))
          (fun t ht ↦ ?_)
        simp only [Pi.sub_apply, Function.comp_apply, id_eq]; rw [(hdZ_eq t ht).deriv])
      (fun k t ht ↦ by
        obtain ⟨dZ, _, hdZ_eq⟩ := hZ_c1 k
        have ht_Icc := hsub_Icc k (Set.Ioo_subset_Icc_self ht)
        have hsub_d : HasDerivAt (fun s ↦ z s - Z s) (deriv z t - dZ t) t :=
          (hz_diff t ht_Icc).hasDerivAt.sub (hdZ_eq t ht)
        rw [hsub_d.deriv, (hdZ_eq t ht).deriv, (hode t ht_Icc).2, ← inner_sub_right]
        congr 1; abel)
    rw [h0, hlast, intervalIntegral.integral_sub hfull_dez hi_hz_err] at heq_sub
    rw [l2TimeInner_def, l2TimeInner_def, l2TimeInner_def]; exact heq_sub
  have hsec_f := l2TimeInner_secantBar_adjoint_add
    hf hT_nonneg hy_cont hY_cont hz_cont hZ_cont hνy_cont
  have hsec_h := l2TimeInner_secantBar_adjoint_add
    hh hT_nonneg hy_cont hY_cont hz_cont hZ_cont hνz_cont
  rw [qoiIntervalError_def, qoiTerminalError_def,
    l2TimeInner_comm 0 T (fun t ↦ y t - Y t) ψy, l2TimeInner_comm 0 T (fun t ↦ z t - Z t) ψz,
    hψy_split, hψz_split, hibp_y, hibp_z, ← hνyT, ← hνzT, real_inner_comm (y T - Y T) (νy T),
    real_inner_comm (z T - Z T) (νz T)]
  linarith

/-- Cumulative interval QoI error representation via the index-reduced adjoint ODE with homogeneous
terminal conditions `\nu^{(y)}(T) = 0`, `\nu^{(z)}(T) = 0`. -/
theorem adjoint_ode_qoiInterval_error {N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {nodes : Fin (N + 1) → ℝ}
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hh : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ h p.1 p.2.1 p.2.2))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {νy : ℝ → EuclideanSpace ℝ (Fin n)} {νz : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hz_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ z t)
    (hode : ∀ t ∈ Set.Icc (0 : ℝ) T,
      deriv y t = f (y t) (z t) t ∧ deriv z t = h (y t) (z t) t)
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hY_c1 : ∀ k : Fin N, ∃ dY : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn dY (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Y (dY t) t)
    (hZ_c1 : ∀ k : Fin N, ∃ dZ : ℝ → EuclideanSpace ℝ (Fin m),
      ContinuousOn dZ (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Z (dZ t) t)
    (hψy_cont : ContinuousOn ψy (Set.Icc 0 T)) (hψz_cont : ContinuousOn ψz (Set.Icc 0 T))
    (hνy_cont : ContinuousOn νy (Set.Icc 0 T)) (hνz_cont : ContinuousOn νz (Set.Icc 0 T))
    (hνy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νy t)
    (hνz_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νz t)
    (hadj : IsPiecewiseAdjointODESol f h T nodes y Y z Z ψy ψz νy νz)
    (hνyT : νy T = 0) (hνzT : νz T = 0) :
    qoiIntervalError T ψy ψz y Y z Z =
      inner ℝ (νy 0) (y 0 - Y 0) + inner ℝ (νz 0) (z 0 - Z 0) +
        l2TimeInner 0 T νy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T νz (fun t ↦ h (Y t) (Z t) t - deriv Z t) := by
  have hcomb := adjoint_ode_combined_qoi_error hf hh hy_diff hz_diff hode hY_cont hZ_cont
    hY_c1 hZ_c1 hψy_cont hψz_cont hνy_cont hνz_cont hνy_diff hνz_diff hadj hνyT hνzT
  simpa only [qoiTerminalError_zero_ζy, inner_zero_right, add_zero] using hcomb

/-- Terminal QoI error representation via the index-reduced adjoint ODE with zero interval weights
`\psi^y = 0`, `\psi^z = 0` and terminal data `\nu^{(y)}(T) = \zeta^y`, `\nu^{(z)}(T) = \zeta^z`. -/
theorem adjoint_ode_qoiTerminal_error {N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {nodes : Fin (N + 1) → ℝ}
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hh : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ h p.1 p.2.1 p.2.2))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {νy : ℝ → EuclideanSpace ℝ (Fin n)} {νz : ℝ → EuclideanSpace ℝ (Fin m)}
    {ζy : EuclideanSpace ℝ (Fin n)} {ζz : EuclideanSpace ℝ (Fin m)}
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hz_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ z t)
    (hode : ∀ t ∈ Set.Icc (0 : ℝ) T,
      deriv y t = f (y t) (z t) t ∧ deriv z t = h (y t) (z t) t)
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hY_c1 : ∀ k : Fin N, ∃ dY : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn dY (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Y (dY t) t)
    (hZ_c1 : ∀ k : Fin N, ∃ dZ : ℝ → EuclideanSpace ℝ (Fin m),
      ContinuousOn dZ (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Z (dZ t) t)
    (hνy_cont : ContinuousOn νy (Set.Icc 0 T)) (hνz_cont : ContinuousOn νz (Set.Icc 0 T))
    (hνy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νy t)
    (hνz_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νz t)
    (hadj : IsPiecewiseAdjointODESol f h T nodes y Y z Z (fun _ ↦ 0) (fun _ ↦ 0) νy νz)
    (hνyT : νy T = ζy) (hνzT : νz T = ζz) :
    qoiTerminalError T ζy ζz y Y z Z =
      inner ℝ (νy 0) (y 0 - Y 0) + inner ℝ (νz 0) (z 0 - Z 0) +
        l2TimeInner 0 T νy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T νz (fun t ↦ h (Y t) (Z t) t - deriv Z t) := by
  have hcomb := adjoint_ode_combined_qoi_error hf hh hy_diff hz_diff hode hY_cont hZ_cont
    hY_c1 hZ_c1 continuousOn_const continuousOn_const hνy_cont hνz_cont hνy_diff hνz_diff
    hadj hνyT hνzT
  simpa only [qoiIntervalError_zero_ψy, l2TimeInner_zero_right, zero_add] using hcomb

/-- Specialization of `adjoint_ode_qoiInterval_error` to a semi-explicit index-1 DAE via
`h = index1ZDot f g`. -/
theorem adjoint_ode_index1_qoiInterval_error {N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {nodes : Fin (N + 1) → ℝ} (hT : 0 < T)
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2))
    (hh : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
        index1ZDot f g p.1 p.2.1 p.2.2))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {νy : ℝ → EuclideanSpace ℝ (Fin n)} {νz : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hz_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ z t)
    (hsol : IsSemiExplicitDAESol f g T y z)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) T, IsUnit (daeFDerivZ g (y t) (z t) t))
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hY_c1 : ∀ k : Fin N, ∃ dY : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn dY (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Y (dY t) t)
    (hZ_c1 : ∀ k : Fin N, ∃ dZ : ℝ → EuclideanSpace ℝ (Fin m),
      ContinuousOn dZ (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Z (dZ t) t)
    (hψy_cont : ContinuousOn ψy (Set.Icc 0 T)) (hψz_cont : ContinuousOn ψz (Set.Icc 0 T))
    (hνy_cont : ContinuousOn νy (Set.Icc 0 T)) (hνz_cont : ContinuousOn νz (Set.Icc 0 T))
    (hνy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νy t)
    (hνz_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νz t)
    (hadj : IsPiecewiseAdjointODESol f (index1ZDot f g) T nodes y Y z Z ψy ψz νy νz)
    (hνyT : νy T = 0) (hνzT : νz T = 0) :
    qoiIntervalError T ψy ψz y Y z Z =
      inner ℝ (νy 0) (y 0 - Y 0) + inner ℝ (νz 0) (z 0 - Z 0) +
        l2TimeInner 0 T νy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T νz (fun t ↦ index1ZDot f g (Y t) (Z t) t - deriv Z t) :=
  adjoint_ode_qoiInterval_error hf hh hy_diff hz_diff
    ((isSemiExplicitDAESol_iff_reducedODE hT hg hy_diff hz_diff hunit).mp hsol).2
    hY_cont hZ_cont hY_c1 hZ_c1 hψy_cont hψz_cont hνy_cont hνz_cont hνy_diff hνz_diff
    hadj hνyT hνzT

/-- Specialization of `adjoint_ode_qoiTerminal_error` to a semi-explicit index-1 DAE via
`h = index1ZDot f g`. -/
theorem adjoint_ode_index1_qoiTerminal_error {N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {nodes : Fin (N + 1) → ℝ} (hT : 0 < T)
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2))
    (hh : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
        index1ZDot f g p.1 p.2.1 p.2.2))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {νy : ℝ → EuclideanSpace ℝ (Fin n)} {νz : ℝ → EuclideanSpace ℝ (Fin m)}
    {ζy : EuclideanSpace ℝ (Fin n)} {ζz : EuclideanSpace ℝ (Fin m)}
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hz_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ z t)
    (hsol : IsSemiExplicitDAESol f g T y z)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) T, IsUnit (daeFDerivZ g (y t) (z t) t))
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hY_c1 : ∀ k : Fin N, ∃ dY : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn dY (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Y (dY t) t)
    (hZ_c1 : ∀ k : Fin N, ∃ dZ : ℝ → EuclideanSpace ℝ (Fin m),
      ContinuousOn dZ (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Z (dZ t) t)
    (hνy_cont : ContinuousOn νy (Set.Icc 0 T)) (hνz_cont : ContinuousOn νz (Set.Icc 0 T))
    (hνy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νy t)
    (hνz_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νz t)
    (hadj : IsPiecewiseAdjointODESol f (index1ZDot f g) T nodes y Y z Z
      (fun _ ↦ 0) (fun _ ↦ 0) νy νz)
    (hνyT : νy T = ζy) (hνzT : νz T = ζz) :
    qoiTerminalError T ζy ζz y Y z Z =
      inner ℝ (νy 0) (y 0 - Y 0) + inner ℝ (νz 0) (z 0 - Z 0) +
        l2TimeInner 0 T νy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T νz (fun t ↦ index1ZDot f g (Y t) (Z t) t - deriv Z t) :=
  adjoint_ode_qoiTerminal_error hf hh hy_diff hz_diff
    ((isSemiExplicitDAESol_iff_reducedODE hT hg hy_diff hz_diff hunit).mp hsol).2
    hY_cont hZ_cont hY_c1 hZ_c1 hνy_cont hνz_cont hνy_diff hνz_diff hadj hνyT hνzT

/-- Specialization of `adjoint_ode_qoiInterval_error` to a Hessenberg index-2 DAE via
`h = index2ZDot f g`. -/
theorem adjoint_ode_index2_qoiInterval_error {N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {nodes : Fin (N + 1) → ℝ} (hT : 0 < T)
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hh : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
        index2ZDot f g p.1 p.2.1 p.2.2))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {ψy : ℝ → EuclideanSpace ℝ (Fin n)} {ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    {νy : ℝ → EuclideanSpace ℝ (Fin n)} {νz : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hz_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ z t)
    (hsol : IsHessenbergDAESol f g T y z)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) T,
      IsUnit ((hessenbergFDerivY g (y t) t).comp (daeFDerivZ f (y t) (z t) t)))
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hY_c1 : ∀ k : Fin N, ∃ dY : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn dY (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Y (dY t) t)
    (hZ_c1 : ∀ k : Fin N, ∃ dZ : ℝ → EuclideanSpace ℝ (Fin m),
      ContinuousOn dZ (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Z (dZ t) t)
    (hψy_cont : ContinuousOn ψy (Set.Icc 0 T)) (hψz_cont : ContinuousOn ψz (Set.Icc 0 T))
    (hνy_cont : ContinuousOn νy (Set.Icc 0 T)) (hνz_cont : ContinuousOn νz (Set.Icc 0 T))
    (hνy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νy t)
    (hνz_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νz t)
    (hadj : IsPiecewiseAdjointODESol f (index2ZDot f g) T nodes y Y z Z ψy ψz νy νz)
    (hνyT : νy T = 0) (hνzT : νz T = 0) :
    qoiIntervalError T ψy ψz y Y z Z =
      inner ℝ (νy 0) (y 0 - Y 0) + inner ℝ (νz 0) (z 0 - Z 0) +
        l2TimeInner 0 T νy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T νz (fun t ↦ index2ZDot f g (Y t) (Z t) t - deriv Z t) :=
  adjoint_ode_qoiInterval_error hf hh hy_diff hz_diff
    ((isHessenbergDAESol_iff_reducedODE hT hf hg hy_diff hz_diff hunit).mp hsol).2
    hY_cont hZ_cont hY_c1 hZ_c1 hψy_cont hψz_cont hνy_cont hνz_cont hνy_diff hνz_diff
    hadj hνyT hνzT

/-- Specialization of `adjoint_ode_qoiTerminal_error` to a Hessenberg index-2 DAE via
`h = index2ZDot f g`. -/
theorem adjoint_ode_index2_qoiTerminal_error {N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {nodes : Fin (N + 1) → ℝ} (hT : 0 < T)
    (hf : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hh : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
        index2ZDot f g p.1 p.2.1 p.2.2))
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)}
    {νy : ℝ → EuclideanSpace ℝ (Fin n)} {νz : ℝ → EuclideanSpace ℝ (Fin m)}
    {ζy : EuclideanSpace ℝ (Fin n)} {ζz : EuclideanSpace ℝ (Fin m)}
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t)
    (hz_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ z t)
    (hsol : IsHessenbergDAESol f g T y z)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) T,
      IsUnit ((hessenbergFDerivY g (y t) t).comp (daeFDerivZ f (y t) (z t) t)))
    (hY_cont : ContinuousOn Y (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T))
    (hY_c1 : ∀ k : Fin N, ∃ dY : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn dY (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Y (dY t) t)
    (hZ_c1 : ∀ k : Fin N, ∃ dZ : ℝ → EuclideanSpace ℝ (Fin m),
      ContinuousOn dZ (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Z (dZ t) t)
    (hνy_cont : ContinuousOn νy (Set.Icc 0 T)) (hνz_cont : ContinuousOn νz (Set.Icc 0 T))
    (hνy_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νy t)
    (hνz_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νz t)
    (hadj : IsPiecewiseAdjointODESol f (index2ZDot f g) T nodes y Y z Z
      (fun _ ↦ 0) (fun _ ↦ 0) νy νz)
    (hνyT : νy T = ζy) (hνzT : νz T = ζz) :
    qoiTerminalError T ζy ζz y Y z Z =
      inner ℝ (νy 0) (y 0 - Y 0) + inner ℝ (νz 0) (z 0 - Z 0) +
        l2TimeInner 0 T νy (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
        l2TimeInner 0 T νz (fun t ↦ index2ZDot f g (Y t) (Z t) t - deriv Z t) :=
  adjoint_ode_qoiTerminal_error hf hh hy_diff hz_diff
    ((isHessenbergDAESol_iff_reducedODE hT hf hg hy_diff hz_diff hunit).mp hsol).2
    hY_cont hZ_cont hY_c1 hZ_c1 hνy_cont hνz_cont hνy_diff hνz_diff hadj hνyT hνzT
end AdjointODEErrorRepresentations

end Papers.arxiv_2507_03712
