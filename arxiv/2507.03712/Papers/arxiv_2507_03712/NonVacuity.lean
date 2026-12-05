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

public import Papers.arxiv_2507_03712.AdjointDAEError
public import Papers.arxiv_2507_03712.AdjointODEError

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity Instantiations for Adjoint DAE and ODE Error Representations

Concrete non-constant, non-degenerate non-vacuity witnesses under standard Lean axioms for both
adjoint DAE (`AdjointDAEError`) and index-reduced adjoint ODE (`AdjointODEError`) error identities:
- Genuine Hessenberg index-2 witness (`n = 2, m = 1, T = 1`, globally invertible `g_y f_z`) and
  semi-explicit index-1 witness (`n = 1, m = 1, T = 1`, globally invertible `g_z`), both with
  non-zero BDF-1 errors in `y` and `z` and non-zero cumulative QoI error identities.

## Main declarations

- `Papers.arxiv_2507_03712`: `exists_nondegenerate_adjoint_dae_index2_example`,
  `exists_nondegenerate_adjoint_dae_index1_example`,
  `exists_nondegenerate_adjoint_ode_index2_example`,
  `exists_nondegenerate_adjoint_ode_index1_example`.

## Source correspondence

- `paper_BIT.tex` (`arXiv:2507.03712`):
  `\label{thm:error_dae_index2_updated}`,
  `\label{thm:err_using_ode_adj_diff}`.

## Source Notes

None.
-/

public section

namespace Papers.arxiv_2507_03712

open MeasureTheory NumericalAnalysis
open scoped InnerProductSpace Topology

section Helpers

private noncomputable def e1_0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
private noncomputable def e2_0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
private noncomputable def e2_1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
private noncomputable def id1CLM := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))

private theorem ringInverse_id1CLM : Ring.inverse id1CLM = id1CLM := by
  change Ring.inverse (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) = 1
  exact Ring.inverse_one _

private theorem fderiv_clm_add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (L : E →L[ℝ] F) (c : F)
    (h : ∀ w, f w = L w + c) (x : E) : fderiv ℝ f x = L := by
  rw [show f = fun w ↦ L w + c from funext h]; exact (L.hasFDerivAt.add_const c).fderiv

private theorem unit_node_castSucc (k : Fin 1) : uniformNode 0 1 1 k.castSucc = 0 := by
  fin_cases k; simp
private theorem unit_node_succ (k : Fin 1) : uniformNode 0 1 1 k.succ = 1 := by fin_cases k; simp

private theorem bdf1Interp_unit_of_zero {n : ℕ} (v1 : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
    bdf1Interp 1 (![(0 : EuclideanSpace ℝ (Fin n)), v1]) t = t • v1 := by
  have ht0 : 0 ≤ t := (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht).1
  have h0 : uniformNode 0 1 1 0 = 0 := uniformNode_zero 0 1 1
  have h1 : uniformNode 0 1 1 1 = 1 := uniformNode_self 0 1 one_ne_zero
  rw [bdf1Interp_def, piecewiseLinearInterp_succ]
  simp only [Function.comp_apply, Fin.last_zero, Fin.castSucc_zero,
    Matrix.cons_val_zero, piecewiseLinearInterp_zero]
  change (if t ≤ uniformNode 0 1 1 0 then 0 else
    0 + ((t - uniformNode 0 1 1 0) / (uniformNode 0 1 1 1 - uniformNode 0 1 1 0)) •
      (v1 - 0)) = t • v1
  rw [h0, h1]
  split_ifs with hle
  · simp [le_antisymm hle ht0]
  · simp

private theorem ne_bdf1_of_coord {n : ℕ} (y : ℝ → EuclideanSpace ℝ (Fin n))
    (v1 : EuclideanSpace ℝ (Fin n)) (i : Fin n) (hne : y 1 i ≠ v1 i) :
    y 1 ≠ bdf1Interp 1 ![0, v1] 1 := fun heq ↦ by
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) heq
  have hT : bdf1Interp 1 (![(0 : EuclideanSpace ℝ (Fin n)), v1]) 1 = v1 := by
    simpa using bdf1Interp_terminal (T := 1) (N := 1) zero_lt_one Nat.one_pos ![0, v1]
  exact hne (h.trans (congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hT))

private theorem integral_unit_cubic (a b c d : ℝ) :
    (∫ t in (0 : ℝ)..1, a * t ^ 3 + b * t ^ 2 + c * t + d) = a / 4 + b / 3 + c / 2 + d := by
  have hprim : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ a / 4 * s ^ 4 + b / 3 * s ^ 3 + c / 2 * s ^ 2 + d * s)
        (a * t ^ 3 + b * t ^ 2 + c * t + d) t := fun t _ ↦ by
    have h4 := (hasDerivAt_pow 4 t).const_mul (a / 4)
    have h3 := (hasDerivAt_pow 3 t).const_mul (b / 3)
    have h2 := (hasDerivAt_pow 2 t).const_mul (c / 2)
    have h1 : HasDerivAt (fun s : ℝ ↦ d * s) d t := by
      simpa using (hasDerivAt_id t).const_mul d
    have hsum : HasDerivAt (fun s : ℝ ↦ a / 4 * s ^ 4 + b / 3 * s ^ 3 + c / 2 * s ^ 2 + d * s)
        (a / 4 * (↑4 * t ^ (4 - 1)) + b / 3 * (↑3 * t ^ (3 - 1)) +
          c / 2 * (↑2 * t ^ (2 - 1)) + d) t :=
      ((h4.add h3).add h2).add h1
    convert hsum using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  norm_num

private theorem deriv_sub_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (e : E) (t : ℝ) : deriv (fun s : ℝ ↦ (s - c) • e) t = e := by
  simpa using (((hasDerivAt_id t).sub_const c).smul_const e).deriv

private theorem deriv_const_sub_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (e : E) (t : ℝ) : deriv (fun s : ℝ ↦ (c - s) • e) t = -e := by
  simpa using (((hasDerivAt_id t).const_sub c).smul_const e).deriv

private theorem secantBarFst_eq_of_const {n m k : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k)}
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)} {t : ℝ}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    (h : ∀ u v, daeFDerivY F u v t = L) : secantBarFst F y Y z Z t = L := by
  rw [secantBarFst_def, secantFDerivFst_def]; simp [← daeFDerivY_def, h]

private theorem secantBarSnd_eq_of_const {n m k : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin k)}
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {z Z : ℝ → EuclideanSpace ℝ (Fin m)} {t : ℝ}
    {L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    (h : ∀ u v, daeFDerivZ F u v t = L) : secantBarSnd F y Y z Z t = L := by
  rw [secantBarSnd_def, secantFDerivSnd_def]; simp [← daeFDerivZ_def, h]

private theorem secantBarHessenberg_eq_of_const {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    {y Y : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (h : ∀ u, hessenbergFDerivY g u t = L) : secantBarHessenberg g y Y t = L := by
  rw [secantBarHessenberg_def, secantFDeriv_def]; simp [← hessenbergFDerivY_def, h]

private theorem nodes_unit_ordered (k : Fin 1) :
    uniformNode 0 1 1 k.castSucc ≤ uniformNode 0 1 1 k.succ :=
  (strictMono_uniformNode zero_lt_one Nat.one_pos).monotone (Fin.castSucc_le_succ k)

private theorem nodes_unit_last : uniformNode 0 1 1 (Fin.last 1) = 1 := by
  rw [Fin.val_last, uniformNode_self 0 1 one_ne_zero]

private theorem continuousOn_bdf1 {n : ℕ} (vals : Fin 2 → EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (bdf1Interp 1 vals) (Set.Icc 0 1) :=
  (continuous_bdf1Interp zero_lt_one Nat.one_pos vals).continuousOn

private theorem bdf1Interp_unit_diffAt {n : ℕ} (vals : Fin 2 → EuclideanSpace ℝ (Fin n))
    (k : Fin 1) {t : ℝ}
    (ht : t ∈ Set.Ioo (uniformNode 0 1 1 k.castSucc) (uniformNode 0 1 1 k.succ)) :
    DifferentiableAt ℝ (bdf1Interp 1 vals) t :=
  (hasDerivAt_bdf1Interp_of_mem_Ioo zero_lt_one Nat.one_pos vals k ht).differentiableAt

private theorem intervalIntegrable_sub_inner {n : ℕ}
    {a b c : ℝ → EuclideanSpace ℝ (Fin n)} (ha : ContinuousOn a (Set.Icc 0 1))
    (hb : ContinuousOn b (Set.Icc 0 1)) (hc : ContinuousOn c (Set.Icc 0 1)) :
    IntervalIntegrable (fun t ↦ inner ℝ (a t - b t) (c t)) volume 0 1 :=
  ((ha.sub hb).inner hc).intervalIntegrable_of_Icc zero_le_one

private theorem intervalIntegrable_inner_deriv_bdf1 {n : ℕ}
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} (hφ : ContinuousOn φ (Set.Icc 0 1))
    (vals : Fin 2 → EuclideanSpace ℝ (Fin n)) (k : Fin 1) :
    IntervalIntegrable (fun t ↦ inner ℝ (φ t) (deriv (bdf1Interp 1 vals) t)) volume
      (uniformNode 0 1 1 k.castSucc) (uniformNode 0 1 1 k.succ) := by
  have hle := nodes_unit_ordered k
  have hsub : Set.Icc (uniformNode 0 1 1 k.castSucc) (uniformNode 0 1 1 k.succ) ⊆
      Set.Icc (0 : ℝ) 1 := by rw [unit_node_castSucc, unit_node_succ]
  have hcont : ContinuousOn
      (fun t ↦ inner ℝ (φ t) ((1 / ((1 : ℕ) : ℝ))⁻¹ • (vals k.succ - vals k.castSucc)))
      (Set.Icc (uniformNode 0 1 1 k.castSucc) (uniformNode 0 1 1 k.succ)) :=
    (hφ.mono hsub).inner continuousOn_const
  refine (hcont.intervalIntegrable_of_Icc hle).congr_uIoo ?_
  rw [Set.uIoo_of_le hle]; intro t ht; dsimp only
  rw [(hasDerivAt_bdf1Interp_of_mem_Ioo zero_lt_one Nat.one_pos vals k ht).deriv]

private theorem intervalIntegrable_inner_neg_const_deriv {n : ℕ}
    {φ y Y : ℝ → EuclideanSpace ℝ (Fin n)} {c : EuclideanSpace ℝ (Fin n)}
    (hφ : ∀ t, deriv φ t = c) (hy : ContinuousOn y (Set.Icc 0 1))
    (hY : ContinuousOn Y (Set.Icc 0 1)) (k : Fin 1) :
    IntervalIntegrable (fun t ↦ inner ℝ (-deriv φ t) (y t - Y t)) volume
      (uniformNode 0 1 1 k.castSucc) (uniformNode 0 1 1 k.succ) := by
  rw [unit_node_castSucc, unit_node_succ]; simp_rw [hφ]
  exact (continuousOn_const.inner (hy.sub hY)).intervalIntegrable_of_Icc zero_le_one

private theorem qoiIntervalError_unit_bdf1_eq_cubic {n m : ℕ}
    {y ψy : ℝ → EuclideanSpace ℝ (Fin n)} {z ψz : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy : ContinuousOn y (Set.Icc 0 1)) (hz : ContinuousOn z (Set.Icc 0 1))
    (hψy : ContinuousOn ψy (Set.Icc 0 1)) (hψz : ContinuousOn ψz (Set.Icc 0 1))
    (YNodes : Fin 2 → EuclideanSpace ℝ (Fin n)) (ZNodes : Fin 2 → EuclideanSpace ℝ (Fin m))
    (a b c d : ℝ)
    (hcongr : Set.EqOn
      (fun t ↦ inner ℝ (y t - bdf1Interp 1 YNodes t) (ψy t) +
        inner ℝ (z t - bdf1Interp 1 ZNodes t) (ψz t))
      (fun t ↦ a * t ^ 3 + b * t ^ 2 + c * t + d) (Set.uIcc 0 1)) :
    qoiIntervalError 1 ψy ψz y (bdf1Interp 1 YNodes) z (bdf1Interp 1 ZNodes) =
      a / 4 + b / 3 + c / 2 + d := by
  rw [qoiIntervalError_def, l2TimeInner_def, l2TimeInner_def,
    ← intervalIntegral.integral_add
      (intervalIntegrable_sub_inner hy (continuousOn_bdf1 YNodes) hψy)
      (intervalIntegrable_sub_inner hz (continuousOn_bdf1 ZNodes) hψz),
    intervalIntegral.integral_congr hcongr, integral_unit_cubic]

end Helpers

section Index2Witness

private noncomputable def nvIdx2Lfy :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap ⟨⟨fun v ↦ WithLp.toLp 2 ![0, v 0],
    fun u v ↦ by ext i; fin_cases i <;> simp⟩, fun c v ↦ by ext i; fin_cases i <;> simp⟩

private noncomputable def nvIdx2Lfz :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap ⟨⟨fun w ↦ WithLp.toLp 2 ![w 0, 0],
    fun u v ↦ by ext i; fin_cases i <;> simp⟩, fun c w ↦ by ext i; fin_cases i <;> simp⟩

private noncomputable def nvIdx2Lgy :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearMap.toContinuousLinearMap ⟨⟨fun v ↦ WithLp.toLp 2 ![v 0],
    fun u v ↦ by ext i; fin_cases i; simp⟩, fun c v ↦ by ext i; fin_cases i; simp⟩

private noncomputable def nvIdx2F (u : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 1))
    (t : ℝ) : EuclideanSpace ℝ (Fin 2) := nvIdx2Lfy u + nvIdx2Lfz v + t • e2_0

private noncomputable def nvIdx2G (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 1) := nvIdx2Lgy u - t ^ 2 • e1_0

private noncomputable def nvIdx2Y (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  t ^ 2 • e2_0 + (t ^ 3 / 3) • e2_1
private noncomputable def nvIdx2Z (t : ℝ) : EuclideanSpace ℝ (Fin 1) := t • e1_0
private noncomputable def nvIdx2Y1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
private noncomputable def nvIdx2YNodes : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, nvIdx2Y1]
private noncomputable def nvIdx2ZNodes : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, 0]

private theorem contDiff_nvIdx2F :
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
      nvIdx2F p.1 p.2.1 p.2.2) :=
  ((nvIdx2Lfy.contDiff.comp contDiff_fst).add
    (nvIdx2Lfz.contDiff.comp (contDiff_fst.comp contDiff_snd))).add
    ((contDiff_snd.comp contDiff_snd).smul contDiff_const)

private theorem contDiff_nvIdx2G : ContDiff ℝ 2 (Function.uncurry nvIdx2G) :=
  (nvIdx2Lgy.contDiff.comp contDiff_fst).sub ((contDiff_snd.pow 2).smul contDiff_const)

private theorem daeFDerivY_nvIdx2F (u : EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 1)) (t : ℝ) : daeFDerivY nvIdx2F u v t = nvIdx2Lfy :=
  fderiv_clm_add nvIdx2Lfy (nvIdx2Lfz v + t • e2_0) (fun w ↦ by simp [nvIdx2F, add_assoc]) u

private theorem daeFDerivZ_nvIdx2F (u : EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 1)) (t : ℝ) : daeFDerivZ nvIdx2F u v t = nvIdx2Lfz :=
  fderiv_clm_add nvIdx2Lfz (nvIdx2Lfy u + t • e2_0)
    (fun w ↦ by simp [nvIdx2F, add_assoc, add_left_comm]) v

private theorem hessenbergFDerivY_nvIdx2G (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    hessenbergFDerivY nvIdx2G u t = nvIdx2Lgy :=
  fderiv_clm_add nvIdx2Lgy (-(t ^ 2 • e1_0)) (fun w ↦ by simp [nvIdx2G, sub_eq_add_neg]) u

private theorem nvIdx2_Lgy_comp_Lfz : nvIdx2Lgy.comp nvIdx2Lfz = id1CLM := by
  ext w i; fin_cases i; simp [nvIdx2Lgy, nvIdx2Lfz, id1CLM]

private theorem index2ZDot_nvIdx2_eq (u : EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 1)) (t : ℝ) : index2ZDot nvIdx2F nvIdx2G u v t = e1_0 := by
  have hft : daeFDerivT nvIdx2F u v t = e2_0 := by
    rw [daeFDerivT_def]
    simpa [nvIdx2F] using
      (((hasDerivAt_id t).smul_const e2_0).const_add (nvIdx2Lfy u + nvIdx2Lfz v)).deriv
  have hgyy : hessenbergFDerivYY nvIdx2G u t = 0 := by
    rw [hessenbergFDerivYY_def]; simp_rw [hessenbergFDerivY_nvIdx2G]; exact fderiv_const_apply _
  have hgyt : hessenbergFDerivYT nvIdx2G u t = 0 := by
    rw [hessenbergFDerivYT_def]; simp_rw [hessenbergFDerivY_nvIdx2G]; exact deriv_const t nvIdx2Lgy
  have hgt (s : ℝ) : hessenbergFDerivT nvIdx2G u s = (-2 * s) • e1_0 := by
    rw [hessenbergFDerivT_def]
    have hpow : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
      convert hasDerivAt_pow 2 s using 1; simp
    rw [show (fun s ↦ nvIdx2G u s) = fun x ↦ nvIdx2Lgy u - x ^ 2 • e1_0 from rfl]
    convert ((hpow.smul_const e1_0).const_sub (nvIdx2Lgy u)).deriv using 1
    rw [neg_mul, neg_smul]
  have hgtt : hessenbergFDerivTT nvIdx2G u t = (-2 : ℝ) • e1_0 := by
    rw [hessenbergFDerivTT_def]; simp_rw [hgt]
    simpa using (((hasDerivAt_id t).const_mul (-2 : ℝ)).smul_const e1_0).deriv
  rw [index2ZDot_def, hgyy, hessenbergFDerivY_nvIdx2G, daeFDerivY_nvIdx2F, daeFDerivZ_nvIdx2F,
    hgyt, hft, hgtt, nvIdx2_Lgy_comp_Lfz, ringInverse_id1CLM]
  ext i; fin_cases i; simp [id1CLM, nvIdx2Lgy, nvIdx2Lfy, e2_0, e1_0]; norm_num

private theorem nvIdx2Y_hasDerivAt (t : ℝ) :
    HasDerivAt nvIdx2Y (nvIdx2F (nvIdx2Y t) (nvIdx2Z t) t) t := by
  have h0 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    convert hasDerivAt_pow 2 t using 1; simp
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
    convert (hasDerivAt_pow 3 t).div_const 3 using 1; simp
  have hd : HasDerivAt nvIdx2Y ((2 * t) • e2_0 + t ^ 2 • e2_1) t :=
    (h0.smul_const e2_0).add (h1.smul_const e2_1)
  convert hd using 1
  ext i; fin_cases i
  · simp [nvIdx2F, nvIdx2Lfy, nvIdx2Lfz, nvIdx2Z, e2_0, e2_1, e1_0]; ring
  · simp [nvIdx2F, nvIdx2Lfy, nvIdx2Lfz, nvIdx2Y, e2_0, e2_1]

private theorem nvIdx2Z_hasDerivAt (t : ℝ) : HasDerivAt nvIdx2Z e1_0 t := by
  have h : HasDerivAt (fun s : ℝ ↦ s • e1_0) ((1 : ℝ) • e1_0) t :=
    (hasDerivAt_id t).smul_const e1_0
  rw [one_smul] at h
  exact h

private theorem nvIdx2Y_cont : ContinuousOn nvIdx2Y (Set.Icc 0 1) := by unfold nvIdx2Y; fun_prop
private theorem nvIdx2Z_cont : ContinuousOn nvIdx2Z (Set.Icc 0 1) := by unfold nvIdx2Z; fun_prop

private theorem nvIdx2_secant_f (t : ℝ) :
    secantBarFst nvIdx2F nvIdx2Y (bdf1Interp 1 nvIdx2YNodes) nvIdx2Z
        (bdf1Interp 1 nvIdx2ZNodes) t = nvIdx2Lfy ∧
      secantBarSnd nvIdx2F nvIdx2Y (bdf1Interp 1 nvIdx2YNodes) nvIdx2Z
        (bdf1Interp 1 nvIdx2ZNodes) t = nvIdx2Lfz :=
  ⟨secantBarFst_eq_of_const fun u v ↦ daeFDerivY_nvIdx2F u v t,
    secantBarSnd_eq_of_const fun u v ↦ daeFDerivZ_nvIdx2F u v t⟩

private theorem isHessenbergDAESol_nvIdx2 :
    IsHessenbergDAESol nvIdx2F nvIdx2G 1 nvIdx2Y nvIdx2Z := fun t _ ↦ by
  refine ⟨(nvIdx2Y_hasDerivAt t).deriv, ?_⟩
  ext i; fin_cases i; simp [nvIdx2G, nvIdx2Lgy, nvIdx2Y, e2_0, e2_1, e1_0]

private theorem isConsistentIndex2IC_nvIdx2 :
    IsConsistentIndex2IC nvIdx2F nvIdx2G (nvIdx2Y 0) (nvIdx2Z 0) :=
  isHessenbergDAESol_nvIdx2.isConsistentIndex2IC zero_lt_one (contDiff_nvIdx2G.of_le (by norm_num))
    fun t _ ↦ (nvIdx2Y_hasDerivAt t).differentiableAt

private theorem isUnit_hessenberg_nvIdx2 :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsUnit ((hessenbergFDerivY nvIdx2G (nvIdx2Y t) t).comp
        (daeFDerivZ nvIdx2F (nvIdx2Y t) (nvIdx2Z t) t)) := fun t _ ↦ by
  rw [hessenbergFDerivY_nvIdx2G, daeFDerivZ_nvIdx2F, nvIdx2_Lgy_comp_Lfz]; exact isUnit_one

private theorem isBDF1HessenbergChain_nvIdx2 :
    IsBDF1HessenbergChain nvIdx2F nvIdx2G 1 nvIdx2YNodes nvIdx2ZNodes := fun k ↦ by
  fin_cases k; refine ⟨?_, ?_⟩
  · ext i; fin_cases i
    · simp [nvIdx2YNodes, nvIdx2ZNodes, nvIdx2Y1, nvIdx2F, nvIdx2Lfy, nvIdx2Lfz, e2_0]
    · simp [nvIdx2YNodes, nvIdx2Y1, nvIdx2F, nvIdx2Lfy, nvIdx2Lfz, e2_0]
  · ext i; fin_cases i; simp [nvIdx2YNodes, nvIdx2Y1, nvIdx2G, nvIdx2Lgy, e1_0]

private theorem nvIdx2Y_ne : nvIdx2Y 1 ≠ bdf1Interp 1 nvIdx2YNodes 1 :=
  ne_bdf1_of_coord nvIdx2Y nvIdx2Y1 1 (by norm_num [nvIdx2Y, nvIdx2Y1, e2_0, e2_1])

private theorem nvIdx2Z_ne : nvIdx2Z 1 ≠ bdf1Interp 1 nvIdx2ZNodes 1 :=
  ne_bdf1_of_coord nvIdx2Z 0 0 (by norm_num [nvIdx2Z, e1_0])

end Index2Witness

section Index1Witness

private noncomputable def nvIdx1F (u v : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 1) := u + v + (2 * t - 3 * t ^ 2) • e1_0

private noncomputable def nvIdx1G (u v : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 1) := u + v - (3 * t ^ 2) • e1_0

private noncomputable def nvIdx1Y (t : ℝ) : EuclideanSpace ℝ (Fin 1) := t ^ 2 • e1_0
private noncomputable def nvIdx1Z (t : ℝ) : EuclideanSpace ℝ (Fin 1) := (2 * t ^ 2) • e1_0
private noncomputable def nvIdx1Y1 : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • e1_0
private noncomputable def nvIdx1Z1 : EuclideanSpace ℝ (Fin 1) := e1_0
private noncomputable def nvIdx1YNodes : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, nvIdx1Y1]
private noncomputable def nvIdx1ZNodes : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, nvIdx1Z1]

private theorem contDiff_nvIdx1F :
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
      nvIdx1F p.1 p.2.1 p.2.2) :=
  (contDiff_fst.add (contDiff_fst.comp contDiff_snd)).add
    (((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).sub
      (contDiff_const.mul ((contDiff_snd.comp contDiff_snd).pow 2))).smul contDiff_const)

private theorem contDiff_nvIdx1G :
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
      nvIdx1G p.1 p.2.1 p.2.2) :=
  (contDiff_fst.add (contDiff_fst.comp contDiff_snd)).sub
    ((contDiff_const.mul ((contDiff_snd.comp contDiff_snd).pow 2)).smul contDiff_const)

private theorem daeFDerivY_nvIdx1F (u v : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    daeFDerivY nvIdx1F u v t = id1CLM :=
  fderiv_clm_add id1CLM (v + (2 * t - 3 * t ^ 2) • e1_0)
    (fun w ↦ by simp [nvIdx1F, id1CLM, add_assoc]) u

private theorem daeFDerivZ_nvIdx1F (u v : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    daeFDerivZ nvIdx1F u v t = id1CLM :=
  fderiv_clm_add id1CLM (u + (2 * t - 3 * t ^ 2) • e1_0)
    (fun w ↦ by simp [nvIdx1F, id1CLM, add_assoc, add_left_comm]) v

private theorem daeFDerivY_nvIdx1G (u v : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    daeFDerivY nvIdx1G u v t = id1CLM :=
  fderiv_clm_add id1CLM (v - (3 * t ^ 2) • e1_0)
    (fun w ↦ by simp [nvIdx1G, id1CLM, add_sub_assoc]) u

private theorem daeFDerivZ_nvIdx1G (u v : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    daeFDerivZ nvIdx1G u v t = id1CLM :=
  fderiv_clm_add id1CLM (u - (3 * t ^ 2) • e1_0)
    (fun w ↦ by ext i; simp [nvIdx1G, id1CLM]; ring) v

private theorem index1ZDot_nvIdx1_eq (u v : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    index1ZDot nvIdx1F nvIdx1G u v t = -u - v + (3 * t ^ 2 + 4 * t) • e1_0 := by
  have hgt : daeFDerivT nvIdx1G u v t = (-6 * t) • e1_0 := by
    rw [daeFDerivT_def]
    have hpow : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (6 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (3 : ℝ) using 1; ring
    rw [show (fun s ↦ nvIdx1G u v s) = fun x ↦ u + v - (3 * x ^ 2) • e1_0 from rfl]
    convert ((hpow.smul_const e1_0).const_sub (u + v)).deriv using 1
    rw [neg_mul, neg_smul]
  rw [index1ZDot_def, daeFDerivZ_nvIdx1G, daeFDerivY_nvIdx1G, hgt, ringInverse_id1CLM]
  ext i; fin_cases i; simp [id1CLM, nvIdx1F, e1_0]; ring

private theorem contDiff_index1ZDot_nvIdx1 :
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
      index1ZDot nvIdx1F nvIdx1G p.1 p.2.1 p.2.2) := by
  simp_rw [index1ZDot_nvIdx1_eq]
  exact (contDiff_fst.neg.sub (contDiff_fst.comp contDiff_snd)).add
    (((contDiff_const.mul ((contDiff_snd.comp contDiff_snd).pow 2)).add
      (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).smul contDiff_const)

private theorem daeFDerivY_index1ZDot_nvIdx1 (u v : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    daeFDerivY (index1ZDot nvIdx1F nvIdx1G) u v t = -id1CLM :=
  fderiv_clm_add (-id1CLM) (-v + (3 * t ^ 2 + 4 * t) • e1_0)
    (fun w ↦ by rw [index1ZDot_nvIdx1_eq]; ext i; simp [id1CLM]; ring) u

private theorem daeFDerivZ_index1ZDot_nvIdx1 (u v : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    daeFDerivZ (index1ZDot nvIdx1F nvIdx1G) u v t = -id1CLM :=
  fderiv_clm_add (-id1CLM) (-u + (3 * t ^ 2 + 4 * t) • e1_0)
    (fun w ↦ by rw [index1ZDot_nvIdx1_eq]; ext i; simp [id1CLM]; ring) v

private theorem nvIdx1Y_hasDerivAt (t : ℝ) :
    HasDerivAt nvIdx1Y (nvIdx1F (nvIdx1Y t) (nvIdx1Z t) t) t := by
  have h0 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    convert hasDerivAt_pow 2 t using 1; simp
  have hd : HasDerivAt nvIdx1Y ((2 * t) • e1_0) t := h0.smul_const e1_0
  convert hd using 1
  ext i; fin_cases i; simp [nvIdx1F, nvIdx1Y, nvIdx1Z, e1_0]; ring

private theorem nvIdx1Z_hasDerivAt (t : ℝ) : HasDerivAt nvIdx1Z ((4 * t) • e1_0) t := by
  have h0 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2) (4 * t) t := by
    convert (hasDerivAt_pow 2 t).const_mul (2 : ℝ) using 1; ring
  rw [show nvIdx1Z = fun s : ℝ ↦ (2 * s ^ 2) • e1_0 from rfl]
  exact h0.smul_const e1_0

private theorem nvIdx1Y_cont : ContinuousOn nvIdx1Y (Set.Icc 0 1) := by unfold nvIdx1Y; fun_prop
private theorem nvIdx1Z_cont : ContinuousOn nvIdx1Z (Set.Icc 0 1) := by unfold nvIdx1Z; fun_prop

private theorem nvIdx1_secant_f (t : ℝ) :
    secantBarFst nvIdx1F nvIdx1Y (bdf1Interp 1 nvIdx1YNodes) nvIdx1Z
        (bdf1Interp 1 nvIdx1ZNodes) t = id1CLM ∧
      secantBarSnd nvIdx1F nvIdx1Y (bdf1Interp 1 nvIdx1YNodes) nvIdx1Z
        (bdf1Interp 1 nvIdx1ZNodes) t = id1CLM :=
  ⟨secantBarFst_eq_of_const fun u v ↦ daeFDerivY_nvIdx1F u v t,
    secantBarSnd_eq_of_const fun u v ↦ daeFDerivZ_nvIdx1F u v t⟩

private theorem isSemiExplicitDAESol_nvIdx1 :
    IsSemiExplicitDAESol nvIdx1F nvIdx1G 1 nvIdx1Y nvIdx1Z := fun t _ ↦ by
  refine ⟨(nvIdx1Y_hasDerivAt t).deriv, ?_⟩
  ext i; fin_cases i; simp [nvIdx1G, nvIdx1Y, nvIdx1Z, e1_0]; ring

private theorem isConsistentIndex1IC_nvIdx1 :
    IsConsistentIndex1IC nvIdx1G (nvIdx1Y 0) (nvIdx1Z 0) :=
  isSemiExplicitDAESol_nvIdx1.isConsistentIndex1IC zero_le_one

private theorem isUnit_nvIdx1 :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (daeFDerivZ nvIdx1G (nvIdx1Y t) (nvIdx1Z t) t) :=
  fun t _ ↦ by rw [daeFDerivZ_nvIdx1G]; exact isUnit_one

private theorem isBDF1Chain_nvIdx1 :
    IsBDF1Chain nvIdx1F nvIdx1G 1 nvIdx1YNodes nvIdx1ZNodes := fun k ↦ by
  fin_cases k; refine ⟨?_, ?_⟩
  · ext i; fin_cases i
    simp [nvIdx1YNodes, nvIdx1ZNodes, nvIdx1Y1, nvIdx1Z1, nvIdx1F, e1_0]; norm_num
  · ext i; fin_cases i
    simp [nvIdx1YNodes, nvIdx1ZNodes, nvIdx1Y1, nvIdx1Z1, nvIdx1G, e1_0]; norm_num

private theorem nvIdx1Y_ne : nvIdx1Y 1 ≠ bdf1Interp 1 nvIdx1YNodes 1 :=
  ne_bdf1_of_coord nvIdx1Y nvIdx1Y1 0 (by norm_num [nvIdx1Y, nvIdx1Y1, e1_0])

private theorem nvIdx1Z_ne : nvIdx1Z 1 ≠ bdf1Interp 1 nvIdx1ZNodes 1 :=
  ne_bdf1_of_coord nvIdx1Z nvIdx1Z1 0 (by norm_num [nvIdx1Z, nvIdx1Z1, e1_0])

end Index1Witness

section NonVacuityTheorems

/-- Concrete non-constant Hessenberg index-2 DAE witness (`n = 2, m = 1, T = 1`) simultaneously
instantiating `IsHessenbergDAESol`, `IsConsistentIndex2IC`, invertibility of `g_y f_z`,
`IsBDF1HessenbergChain`, `IsAdjointDAESol`, non-zero discretization errors in both `y` and `z`, and
the exact cumulative Hessenberg index-2 adjoint DAE error identity (`1 / 2 ≠ 0`). -/
theorem exists_nondegenerate_adjoint_dae_index2_example :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 1))
      (y : ℝ → EuclideanSpace ℝ (Fin 2)) (z : ℝ → EuclideanSpace ℝ (Fin 1))
      (YNodes : Fin 2 → EuclideanSpace ℝ (Fin 2)) (ZNodes : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (ψy φy : ℝ → EuclideanSpace ℝ (Fin 2)) (ψz φz : ℝ → EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
        f p.1 p.2.1 p.2.2) ∧
      ContDiff ℝ 2 (Function.uncurry g) ∧
      IsHessenbergDAESol f g 1 y z ∧
      IsConsistentIndex2IC f g (y 0) (z 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsUnit ((hessenbergFDerivY g (y t) t).comp (daeFDerivZ f (y t) (z t) t))) ∧
      IsBDF1HessenbergChain f g 1 YNodes ZNodes ∧
      IsAdjointDAESol f (fun u _ t ↦ g u t) 1 y (bdf1Interp 1 YNodes)
        z (bdf1Interp 1 ZNodes) ψy ψz φy φz ∧
      y 1 ≠ bdf1Interp 1 YNodes 1 ∧ z 1 ≠ bdf1Interp 1 ZNodes 1 ∧
      qoiIntervalError 1 ψy ψz y (bdf1Interp 1 YNodes) z (bdf1Interp 1 ZNodes) =
        inner ℝ (φy 0) (y 0 - bdf1Interp 1 YNodes 0) +
          l2TimeInner 0 1 φy (fun t ↦
            f (bdf1Interp 1 YNodes t) (bdf1Interp 1 ZNodes t) t - deriv (bdf1Interp 1 YNodes) t) +
          l2TimeInner 0 1 φz (fun t ↦ g (bdf1Interp 1 YNodes t) t) ∧
      qoiIntervalError 1 ψy ψz y (bdf1Interp 1 YNodes) z (bdf1Interp 1 ZNodes) ≠ 0 := by
  let ψy : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![-t, -1]
  let ψz : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let φy : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (t - 1) • e2_1
  let φz : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e1_0
  let Y := bdf1Interp 1 nvIdx2YNodes
  let Z := bdf1Interp 1 nvIdx2ZNodes
  have hadj : IsAdjointDAESol nvIdx2F (fun u _ t ↦ nvIdx2G u t) 1 nvIdx2Y Y
      nvIdx2Z Z ψy ψz φy φz := fun t _ ↦ by
    obtain ⟨hfy_s, hfz_s⟩ := nvIdx2_secant_f t
    have hgy_s : secantBarFst (fun u _ s ↦ nvIdx2G u s) nvIdx2Y Y nvIdx2Z Z t = nvIdx2Lgy := by
      rw [secantBarFst_const_snd]
      exact secantBarHessenberg_eq_of_const fun u ↦ hessenbergFDerivY_nvIdx2G u t
    rw [hfy_s, hfz_s, hgy_s, secantBarSnd_const_snd, map_zero, zero_apply, add_zero]
    refine ⟨?_, ?_⟩
    · apply ext_inner_right ℝ; intro v
      rw [inner_add_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_left, deriv_sub_smul 1 e2_1 t]
      simp [PiLp.inner_apply, Fin.sum_univ_two, φy, φz, ψy, nvIdx2Lfy, nvIdx2Lgy, e2_1, e1_0]
      ring
    · apply ext_inner_right ℝ; intro w
      rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left]
      simp [PiLp.inner_apply, Fin.sum_univ_two, φy, nvIdx2Lfz, e2_1]
  have herr := adjoint_dae_index2_qoiInterval_error zero_lt_one (fun k ↦ uniformNode 0 1 1 k)
    contDiff_nvIdx2F (contDiff_nvIdx2G.of_le (by norm_num)) nvIdx2Y_cont nvIdx2Z_cont
    (continuousOn_bdf1 nvIdx2YNodes) (continuousOn_bdf1 nvIdx2ZNodes)
    (by fun_prop : ContinuousOn φy (Set.Icc 0 1)) continuousOn_const
    (fun t _ ↦ (nvIdx2Y_hasDerivAt t).differentiableAt) (bdf1Interp_unit_diffAt nvIdx2YNodes)
    (fun _ _ _ ↦ by dsimp only [φy]; fun_prop)
    (intervalIntegrable_sub_inner nvIdx2Y_cont (continuousOn_bdf1 nvIdx2YNodes) (by fun_prop))
    (intervalIntegrable_sub_inner nvIdx2Z_cont (continuousOn_bdf1 nvIdx2ZNodes) continuousOn_const)
    (intervalIntegrable_inner_neg_const_deriv (deriv_sub_smul 1 e2_1) nvIdx2Y_cont
      (continuousOn_bdf1 nvIdx2YNodes))
    (intervalIntegrable_inner_deriv_bdf1 (by fun_prop) nvIdx2YNodes) isHessenbergDAESol_nvIdx2
    (hadj.toIsPiecewiseAdjointDAESol nodes_unit_ordered (uniformNode_zero 0 1 1) nodes_unit_last)
    (isBDF1HessenbergChain_nvIdx2.terminal_constraint_eq_zero zero_lt_one Nat.one_pos)
    (by simp [φy])
  have hval := qoiIntervalError_unit_bdf1_eq_cubic (ψy := ψy) (ψz := ψz) nvIdx2Y_cont
    nvIdx2Z_cont (by fun_prop) continuousOn_const nvIdx2YNodes nvIdx2ZNodes (-(4 / 3 : ℝ)) 1 1 0
    fun t ht ↦ by
      dsimp only [nvIdx2YNodes]; rw [bdf1Interp_unit_of_zero nvIdx2Y1 ht]
      simp [PiLp.inner_apply, Fin.sum_univ_two, nvIdx2Y, nvIdx2Y1, ψy, ψz, e2_0, e2_1]; ring
  exact ⟨nvIdx2F, nvIdx2G, nvIdx2Y, nvIdx2Z, nvIdx2YNodes, nvIdx2ZNodes, ψy, φy, ψz, φz,
    contDiff_nvIdx2F, contDiff_nvIdx2G, isHessenbergDAESol_nvIdx2, isConsistentIndex2IC_nvIdx2,
    isUnit_hessenberg_nvIdx2, isBDF1HessenbergChain_nvIdx2, hadj, nvIdx2Y_ne, nvIdx2Z_ne,
    herr, by rw [hval]; norm_num⟩

/-- Concrete non-constant semi-explicit index-1 DAE witness (`n = 1, m = 1, T = 1`) simultaneously
instantiating `IsSemiExplicitDAESol`, `IsConsistentIndex1IC`, invertibility of `g_z`,
`IsBDF1Chain`, `IsAdjointDAESol`, non-zero discretization errors in both `y` and `z`, and the exact
cumulative semi-explicit index-1 error identity (`-7 / 6 ≠ 0`). -/
theorem exists_nondegenerate_adjoint_dae_index1_example :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (y : ℝ → EuclideanSpace ℝ (Fin 1)) (z : ℝ → EuclideanSpace ℝ (Fin 1))
      (YNodes : Fin 2 → EuclideanSpace ℝ (Fin 1)) (ZNodes : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (ψy φy : ℝ → EuclideanSpace ℝ (Fin 1)) (ψz φz : ℝ → EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
        f p.1 p.2.1 p.2.2) ∧
      ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
        g p.1 p.2.1 p.2.2) ∧
      IsSemiExplicitDAESol f g 1 y z ∧
      IsConsistentIndex1IC g (y 0) (z 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (daeFDerivZ g (y t) (z t) t)) ∧
      IsBDF1Chain f g 1 YNodes ZNodes ∧
      IsAdjointDAESol f g 1 y (bdf1Interp 1 YNodes) z (bdf1Interp 1 ZNodes) ψy ψz φy φz ∧
      y 1 ≠ bdf1Interp 1 YNodes 1 ∧ z 1 ≠ bdf1Interp 1 ZNodes 1 ∧
      qoiIntervalError 1 ψy ψz y (bdf1Interp 1 YNodes) z (bdf1Interp 1 ZNodes) =
        inner ℝ (φy 0) (y 0 - bdf1Interp 1 YNodes 0) +
          l2TimeInner 0 1 φy (fun t ↦
            f (bdf1Interp 1 YNodes t) (bdf1Interp 1 ZNodes t) t - deriv (bdf1Interp 1 YNodes) t) +
          l2TimeInner 0 1 φz (fun t ↦ g (bdf1Interp 1 YNodes t) (bdf1Interp 1 ZNodes t) t) ∧
      qoiIntervalError 1 ψy ψz y (bdf1Interp 1 YNodes) z (bdf1Interp 1 ZNodes) ≠ 0 := by
  let ψy : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (2 : ℝ) • e1_0
  let ψz : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e1_0
  let φy : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (1 - t) • e1_0
  let φz : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (t - 2) • e1_0
  let Y := bdf1Interp 1 nvIdx1YNodes
  let Z := bdf1Interp 1 nvIdx1ZNodes
  have hadj : IsAdjointDAESol nvIdx1F nvIdx1G 1 nvIdx1Y Y nvIdx1Z Z ψy ψz φy φz := fun t _ ↦ by
    obtain ⟨hfy_s, hfz_s⟩ := nvIdx1_secant_f t
    have hgy_s := secantBarFst_eq_of_const (y := nvIdx1Y) (Y := Y) (z := nvIdx1Z) (Z := Z)
      fun u v ↦ daeFDerivY_nvIdx1G u v t
    have hgz_s := secantBarSnd_eq_of_const (y := nvIdx1Y) (Y := Y) (z := nvIdx1Z) (Z := Z)
      fun u v ↦ daeFDerivZ_nvIdx1G u v t
    rw [hfy_s, hfz_s, hgy_s, hgz_s, id1CLM, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.coe_id', id_eq]
    refine ⟨?_, ?_⟩
    · rw [deriv_const_sub_smul 1 e1_0 t]; ext i; fin_cases i; simp [e1_0, φy, φz, ψy]
    · ext i; fin_cases i; simp [e1_0, φy, φz, ψz]; ring
  have herr := adjoint_dae_index1_qoiInterval_error zero_lt_one (fun k ↦ uniformNode 0 1 1 k)
    contDiff_nvIdx1F contDiff_nvIdx1G nvIdx1Y_cont nvIdx1Z_cont
    (continuousOn_bdf1 nvIdx1YNodes) (continuousOn_bdf1 nvIdx1ZNodes)
    (by fun_prop : ContinuousOn φy (Set.Icc 0 1)) (by fun_prop : ContinuousOn φz (Set.Icc 0 1))
    (fun t _ ↦ (nvIdx1Y_hasDerivAt t).differentiableAt) (bdf1Interp_unit_diffAt nvIdx1YNodes)
    (fun _ _ _ ↦ by dsimp only [φy]; fun_prop)
    (intervalIntegrable_sub_inner nvIdx1Y_cont (continuousOn_bdf1 nvIdx1YNodes) continuousOn_const)
    (intervalIntegrable_sub_inner nvIdx1Z_cont (continuousOn_bdf1 nvIdx1ZNodes) continuousOn_const)
    (intervalIntegrable_inner_neg_const_deriv (deriv_const_sub_smul 1 e1_0) nvIdx1Y_cont
      (continuousOn_bdf1 nvIdx1YNodes))
    (intervalIntegrable_inner_deriv_bdf1 (by fun_prop) nvIdx1YNodes) isSemiExplicitDAESol_nvIdx1
    (hadj.toIsPiecewiseAdjointDAESol nodes_unit_ordered (uniformNode_zero 0 1 1) nodes_unit_last)
    (by simp [φy])
  have hval := qoiIntervalError_unit_bdf1_eq_cubic (ψy := ψy) (ψz := ψz) nvIdx1Y_cont
    nvIdx1Z_cont continuousOn_const continuousOn_const nvIdx1YNodes nvIdx1ZNodes 0 4 (-5) 0
    fun t ht ↦ by
      dsimp only [nvIdx1YNodes, nvIdx1ZNodes]
      rw [bdf1Interp_unit_of_zero nvIdx1Y1 ht, bdf1Interp_unit_of_zero nvIdx1Z1 ht]
      simp [PiLp.inner_apply, nvIdx1Y, nvIdx1Z, nvIdx1Y1, nvIdx1Z1, ψy, ψz, e1_0]; ring
  exact ⟨nvIdx1F, nvIdx1G, nvIdx1Y, nvIdx1Z, nvIdx1YNodes, nvIdx1ZNodes, ψy, φy, ψz, φz,
    contDiff_nvIdx1F, contDiff_nvIdx1G, isSemiExplicitDAESol_nvIdx1, isConsistentIndex1IC_nvIdx1,
    isUnit_nvIdx1, isBDF1Chain_nvIdx1, hadj, nvIdx1Y_ne, nvIdx1Z_ne, herr,
    by rw [hval]; norm_num⟩

/-- Concrete non-constant Hessenberg index-2 DAE witness (`n = 2, m = 1, T = 1`) simultaneously
instantiating `IsHessenbergDAESol`, `IsConsistentIndex2IC`, invertibility of `g_y f_z`, `C^1`
regularity of `index2ZDot`, `IsBDF1HessenbergChain`, `IsAdjointODESol` with zero terminal values,
non-zero discretization errors in both `y` and `z`, and the exact index-reduced adjoint ODE
cumulative QoI error identity (`7 / 6 ≠ 0`). -/
theorem exists_nondegenerate_adjoint_ode_index2_example :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 1))
      (y : ℝ → EuclideanSpace ℝ (Fin 2)) (z : ℝ → EuclideanSpace ℝ (Fin 1))
      (YNodes : Fin 2 → EuclideanSpace ℝ (Fin 2)) (ZNodes : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (ψy νy : ℝ → EuclideanSpace ℝ (Fin 2)) (ψz νz : ℝ → EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
        f p.1 p.2.1 p.2.2) ∧
      ContDiff ℝ 2 (Function.uncurry g) ∧
      ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
        index2ZDot f g p.1 p.2.1 p.2.2) ∧
      IsHessenbergDAESol f g 1 y z ∧
      IsConsistentIndex2IC f g (y 0) (z 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsUnit ((hessenbergFDerivY g (y t) t).comp (daeFDerivZ f (y t) (z t) t))) ∧
      IsBDF1HessenbergChain f g 1 YNodes ZNodes ∧
      IsAdjointODESol f (index2ZDot f g) 1 y (bdf1Interp 1 YNodes)
        z (bdf1Interp 1 ZNodes) ψy ψz νy νz ∧
      νy 1 = 0 ∧ νz 1 = 0 ∧
      y 1 ≠ bdf1Interp 1 YNodes 1 ∧ z 1 ≠ bdf1Interp 1 ZNodes 1 ∧
      qoiIntervalError 1 ψy ψz y (bdf1Interp 1 YNodes) z (bdf1Interp 1 ZNodes) =
        inner ℝ (νy 0) (y 0 - bdf1Interp 1 YNodes 0) +
          inner ℝ (νz 0) (z 0 - bdf1Interp 1 ZNodes 0) +
          l2TimeInner 0 1 νy (fun t ↦
            f (bdf1Interp 1 YNodes t) (bdf1Interp 1 ZNodes t) t - deriv (bdf1Interp 1 YNodes) t) +
          l2TimeInner 0 1 νz (fun t ↦
            index2ZDot f g (bdf1Interp 1 YNodes t) (bdf1Interp 1 ZNodes t) t -
              deriv (bdf1Interp 1 ZNodes) t) ∧
      qoiIntervalError 1 ψy ψz y (bdf1Interp 1 YNodes) z (bdf1Interp 1 ZNodes) ≠ 0 := by
  let ψy : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![-t, -1]
  let ψz : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (2 - t) • e1_0
  let νy : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (t - 1) • nvIdx2Y1
  let νz : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (1 - t) • e1_0
  let Y := bdf1Interp 1 nvIdx2YNodes
  let Z := bdf1Interp 1 nvIdx2ZNodes
  have hh_cd : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
      index2ZDot nvIdx2F nvIdx2G p.1 p.2.1 p.2.2) := by
    simp_rw [index2ZDot_nvIdx2_eq]; exact contDiff_const
  have hadj : IsAdjointODESol nvIdx2F (index2ZDot nvIdx2F nvIdx2G) 1 nvIdx2Y Y nvIdx2Z Z
      ψy ψz νy νz := fun t _ ↦ by
    obtain ⟨hfy_s, hfz_s⟩ := nvIdx2_secant_f t
    have hhy_s : secantBarFst (index2ZDot nvIdx2F nvIdx2G) nvIdx2Y Y nvIdx2Z Z t = 0 :=
      secantBarFst_eq_of_const fun _ _ ↦ by
        rw [daeFDerivY_def]; simp_rw [index2ZDot_nvIdx2_eq]; exact fderiv_const_apply _
    have hhz_s : secantBarSnd (index2ZDot nvIdx2F nvIdx2G) nvIdx2Y Y nvIdx2Z Z t = 0 :=
      secantBarSnd_eq_of_const fun _ _ ↦ by
        rw [daeFDerivZ_def]; simp_rw [index2ZDot_nvIdx2_eq]; exact fderiv_const_apply _
    rw [hfy_s, hfz_s, hhy_s, hhz_s]
    simp only [map_zero, zero_apply, add_zero]
    refine ⟨?_, ?_⟩
    · apply ext_inner_right ℝ; intro v
      rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, deriv_sub_smul 1 nvIdx2Y1 t]
      simp [PiLp.inner_apply, Fin.sum_univ_two, νy, ψy, nvIdx2Lfy, nvIdx2Y1]; ring
    · apply ext_inner_right ℝ; intro w
      rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, deriv_const_sub_smul 1 e1_0 t]
      simp [PiLp.inner_apply, Fin.sum_univ_two, νy, ψz, nvIdx2Lfz, nvIdx2Y1, e1_0]; ring
  have herr := adjoint_ode_index2_qoiInterval_error (nodes := fun k ↦ uniformNode 0 1 1 k)
    zero_lt_one contDiff_nvIdx2F contDiff_nvIdx2G hh_cd
    (fun t _ ↦ (nvIdx2Y_hasDerivAt t).differentiableAt)
    (fun t _ ↦ (nvIdx2Z_hasDerivAt t).differentiableAt) isHessenbergDAESol_nvIdx2
    isUnit_hessenberg_nvIdx2 (continuousOn_bdf1 nvIdx2YNodes) (continuousOn_bdf1 nvIdx2ZNodes)
    (bdf1Interp_piecewise_c1 zero_lt_one Nat.one_pos nvIdx2YNodes)
    (bdf1Interp_piecewise_c1 zero_lt_one Nat.one_pos nvIdx2ZNodes)
    (by fun_prop : ContinuousOn ψy (Set.Icc 0 1)) (by fun_prop : ContinuousOn ψz (Set.Icc 0 1))
    (by fun_prop : ContinuousOn νy (Set.Icc 0 1)) (by fun_prop : ContinuousOn νz (Set.Icc 0 1))
    (fun _ _ _ ↦ by dsimp only [νy]; fun_prop) (fun _ _ _ ↦ by dsimp only [νz]; fun_prop)
    (hadj.toIsPiecewiseAdjointODESol nodes_unit_ordered (uniformNode_zero 0 1 1) nodes_unit_last)
    (by simp [νy]) (by simp [νz])
  have hval := qoiIntervalError_unit_bdf1_eq_cubic (ψy := ψy) (ψz := ψz) nvIdx2Y_cont
    nvIdx2Z_cont (by fun_prop) (by fun_prop) nvIdx2YNodes nvIdx2ZNodes (-(4 / 3 : ℝ)) 0 3 0
    fun t ht ↦ by
      dsimp only [nvIdx2YNodes, nvIdx2ZNodes]
      rw [bdf1Interp_unit_of_zero nvIdx2Y1 ht,
        bdf1Interp_unit_of_zero (0 : EuclideanSpace ℝ (Fin 1)) ht]
      simp [PiLp.inner_apply, Fin.sum_univ_two, nvIdx2Y, nvIdx2Z, nvIdx2Y1, ψy, ψz,
        e2_0, e2_1, e1_0]; ring
  exact ⟨nvIdx2F, nvIdx2G, nvIdx2Y, nvIdx2Z, nvIdx2YNodes, nvIdx2ZNodes, ψy, νy, ψz, νz,
    contDiff_nvIdx2F, contDiff_nvIdx2G, hh_cd, isHessenbergDAESol_nvIdx2,
    isConsistentIndex2IC_nvIdx2, isUnit_hessenberg_nvIdx2, isBDF1HessenbergChain_nvIdx2, hadj,
    by simp [νy], by simp [νz], nvIdx2Y_ne, nvIdx2Z_ne, herr, by rw [hval]; norm_num⟩

/-- Concrete non-constant semi-explicit index-1 DAE witness (`n = 1, m = 1, T = 1`) simultaneously
instantiating `IsSemiExplicitDAESol`, `IsConsistentIndex1IC`, invertibility of `g_z`, `C^1`
regularity of `index1ZDot`, `IsBDF1Chain`, `IsAdjointODESol` with zero terminal values, non-zero
discretization errors in both `y` and `z`, and the exact index-reduced adjoint ODE cumulative QoI
error identity (`1 / 2 ≠ 0`). -/
theorem exists_nondegenerate_adjoint_ode_index1_example :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (y : ℝ → EuclideanSpace ℝ (Fin 1)) (z : ℝ → EuclideanSpace ℝ (Fin 1))
      (YNodes : Fin 2 → EuclideanSpace ℝ (Fin 1)) (ZNodes : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (ψy νy : ℝ → EuclideanSpace ℝ (Fin 1)) (ψz νz : ℝ → EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
        f p.1 p.2.1 p.2.2) ∧
      ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
        g p.1 p.2.1 p.2.2) ∧
      ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
        index1ZDot f g p.1 p.2.1 p.2.2) ∧
      IsSemiExplicitDAESol f g 1 y z ∧
      IsConsistentIndex1IC g (y 0) (z 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (daeFDerivZ g (y t) (z t) t)) ∧
      IsBDF1Chain f g 1 YNodes ZNodes ∧
      IsAdjointODESol f (index1ZDot f g) 1 y (bdf1Interp 1 YNodes)
        z (bdf1Interp 1 ZNodes) ψy ψz νy νz ∧
      νy 1 = 0 ∧ νz 1 = 0 ∧
      y 1 ≠ bdf1Interp 1 YNodes 1 ∧ z 1 ≠ bdf1Interp 1 ZNodes 1 ∧
      qoiIntervalError 1 ψy ψz y (bdf1Interp 1 YNodes) z (bdf1Interp 1 ZNodes) =
        inner ℝ (νy 0) (y 0 - bdf1Interp 1 YNodes 0) +
          inner ℝ (νz 0) (z 0 - bdf1Interp 1 ZNodes 0) +
          l2TimeInner 0 1 νy (fun t ↦
            f (bdf1Interp 1 YNodes t) (bdf1Interp 1 ZNodes t) t - deriv (bdf1Interp 1 YNodes) t) +
          l2TimeInner 0 1 νz (fun t ↦
            index1ZDot f g (bdf1Interp 1 YNodes t) (bdf1Interp 1 ZNodes t) t -
              deriv (bdf1Interp 1 ZNodes) t) ∧
      qoiIntervalError 1 ψy ψz y (bdf1Interp 1 YNodes) z (bdf1Interp 1 ZNodes) ≠ 0 := by
  let ψy : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ -e1_0
  let ψz : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ -e1_0
  let νy : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (t - 1) • e1_0
  let νz : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (t - 1) • e1_0
  let Y := bdf1Interp 1 nvIdx1YNodes
  let Z := bdf1Interp 1 nvIdx1ZNodes
  have hadj : IsAdjointODESol nvIdx1F (index1ZDot nvIdx1F nvIdx1G) 1 nvIdx1Y Y nvIdx1Z Z
      ψy ψz νy νz := fun t _ ↦ by
    obtain ⟨hfy_s, hfz_s⟩ := nvIdx1_secant_f t
    have hhy_s := secantBarFst_eq_of_const (y := nvIdx1Y) (Y := Y) (z := nvIdx1Z) (Z := Z)
      fun u v ↦ daeFDerivY_index1ZDot_nvIdx1 u v t
    have hhz_s := secantBarSnd_eq_of_const (y := nvIdx1Y) (Y := Y) (z := nvIdx1Z) (Z := Z)
      fun u v ↦ daeFDerivZ_index1ZDot_nvIdx1 u v t
    rw [hfy_s, hfz_s, hhy_s, hhz_s, id1CLM, map_neg, ContinuousLinearMap.adjoint_id, neg_apply,
      ContinuousLinearMap.coe_id', id_eq]
    refine ⟨?_, ?_⟩
    · rw [deriv_sub_smul 1 e1_0 t]; ext i; fin_cases i; simp [e1_0, νy, ψy]
    · rw [deriv_sub_smul 1 e1_0 t]; ext i; fin_cases i; simp [e1_0, νy, ψz]
  have herr := adjoint_ode_index1_qoiInterval_error (nodes := fun k ↦ uniformNode 0 1 1 k)
    zero_lt_one contDiff_nvIdx1F contDiff_nvIdx1G contDiff_index1ZDot_nvIdx1
    (fun t _ ↦ (nvIdx1Y_hasDerivAt t).differentiableAt)
    (fun t _ ↦ (nvIdx1Z_hasDerivAt t).differentiableAt) isSemiExplicitDAESol_nvIdx1
    isUnit_nvIdx1 (continuousOn_bdf1 nvIdx1YNodes) (continuousOn_bdf1 nvIdx1ZNodes)
    (bdf1Interp_piecewise_c1 zero_lt_one Nat.one_pos nvIdx1YNodes)
    (bdf1Interp_piecewise_c1 zero_lt_one Nat.one_pos nvIdx1ZNodes)
    continuousOn_const continuousOn_const
    (by fun_prop : ContinuousOn νy (Set.Icc 0 1)) (by fun_prop : ContinuousOn νz (Set.Icc 0 1))
    (fun _ _ _ ↦ by dsimp only [νy]; fun_prop) (fun _ _ _ ↦ by dsimp only [νz]; fun_prop)
    (hadj.toIsPiecewiseAdjointODESol nodes_unit_ordered (uniformNode_zero 0 1 1) nodes_unit_last)
    (by simp [νy]) (by simp [νz])
  have hval := qoiIntervalError_unit_bdf1_eq_cubic (ψy := ψy) (ψz := ψz) nvIdx1Y_cont
    nvIdx1Z_cont continuousOn_const continuousOn_const nvIdx1YNodes nvIdx1ZNodes 0 (-3) 3 0
    fun t ht ↦ by
      dsimp only [nvIdx1YNodes, nvIdx1ZNodes]
      rw [bdf1Interp_unit_of_zero nvIdx1Y1 ht, bdf1Interp_unit_of_zero nvIdx1Z1 ht]
      simp [PiLp.inner_apply, nvIdx1Y, nvIdx1Z, nvIdx1Y1, nvIdx1Z1, ψy, ψz, e1_0]; ring
  exact ⟨nvIdx1F, nvIdx1G, nvIdx1Y, nvIdx1Z, nvIdx1YNodes, nvIdx1ZNodes, ψy, νy, ψz, νz,
    contDiff_nvIdx1F, contDiff_nvIdx1G, contDiff_index1ZDot_nvIdx1, isSemiExplicitDAESol_nvIdx1,
    isConsistentIndex1IC_nvIdx1, isUnit_nvIdx1, isBDF1Chain_nvIdx1, hadj,
    by simp [νy], by simp [νz], nvIdx1Y_ne, nvIdx1Z_ne, herr, by rw [hval]; norm_num⟩

end NonVacuityTheorems

end Papers.arxiv_2507_03712
