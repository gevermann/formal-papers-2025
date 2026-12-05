module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantan Choudhury, Nicolas Loizou,
   "Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems", arXiv:2510.22421,
   https://arxiv.org/abs/2510.22421v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22421/README.md.
-/

public import PaperLib.Optimization.MonotoneEquation.DiscreteRate
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2510_22421.Defs

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2510_22421.ExamplesGames
import Papers.arxiv_2510_22421.Monotone
import Papers.arxiv_2510_22421.StronglyMonotone
import Papers.arxiv_2510_22421.StronglyMonotoneCor
import Papers.arxiv_2510_22421.WeakMinty

/-!
# Intended-Domain Joint Non-Vacuity Witnesses (`arXiv:2510.22421`)

Formalizes concrete intended-domain joint non-vacuity witnesses on `ℝ²` (`WithLp 2 (ℝ × ℝ)` and
`EuclideanSpace ℝ (Fin 2)`) for all main convergence theorems (`Theorems 3.2–3.9`,
`Corollary 3.3`) of Sayantan Choudhury and Nicolas Loizou, *Extragradient Method for
$(L_0, L_1)$-Lipschitz Root-finding Problems* (`arXiv:2510.22421`), including non-Lipschitz
monotone/strongly monotone operators (`powerCoupledSaddleOp 2 id`) and genuinely non-monotone
weak Minty operators.

## Main declarations

- `Papers.arxiv_2510_22421.thmStrongMono1_joint_witness` (Theorem 3.2)
- `Papers.arxiv_2510_22421.corStrongMono1_joint_witness` (Repaired Corollary 3.3)
- `Papers.arxiv_2510_22421.thmStrongMono01_joint_witness` (Theorem 3.4)
- `Papers.arxiv_2510_22421.thmMono1_and_noexp_joint_witness` (Theorems 3.5 & 3.6)
- `Papers.arxiv_2510_22421.thmMono01_joint_witness` (Repaired Theorem 3.7)
- `Papers.arxiv_2510_22421.thmWeakMinty1_joint_witness` (Theorem 3.8)
- `Papers.arxiv_2510_22421.thmWeakMinty01_joint_witness` (Repaired Theorem 3.9)

## Source correspondence

- Section 3 (`Theorems 3.2–3.9`, `Corollary 3.3`): intended-domain joint satisfiability witnesses
  on `ℝ²`.

## Formalization Notes

None in this module (`corStrongMono1_joint_witness`, `thmMono01_joint_witness`, and
`thmWeakMinty01_joint_witness` witness the repaired statements).
-/

@[expose] public section

namespace Papers.arxiv_2510_22421

open Set
open scoped InnerProductSpace

section JointNonVacuity

private noncomputable def skew2DOP :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Matrix.toEuclideanLin (Matrix.of ![![0, -1], ![1, 0]])).toContinuousLinearMap

private lemma skew2DOP_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (skew2DOP x).ofLp 0 = -(x.ofLp 1) := by
  simp [skew2DOP, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

private lemma skew2DOP_one (x : EuclideanSpace ℝ (Fin 2)) :
    (skew2DOP x).ofLp 1 = x.ofLp 0 := by
  simp [skew2DOP, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

private lemma skew2DOP_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖skew2DOP x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, skew2DOP_zero, skew2DOP_one]
  ring

private lemma skew2DOP_inner_self (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪skew2DOP x, x⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, skew2DOP_zero, skew2DOP_one]
  ring

private lemma clm_id_adjoint_eq :
    (ContinuousLinearMap.id ℝ ℝ).adjoint = ContinuousLinearMap.id ℝ ℝ := by
  apply ContinuousLinearMap.ext
  intro x
  have h1 : ⟪(1 : ℝ), (ContinuousLinearMap.id ℝ ℝ).adjoint x⟫_ℝ = ⟪(1 : ℝ), x⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_right]
    rfl
  simpa [RCLike.inner_apply, conj_trivial] using h1

private lemma powerCoupled2D_monotone :
    IsMonotoneOperator (powerCoupledSaddleOp (U := ℝ) (V := ℝ) 2 (ContinuousLinearMap.id ℝ ℝ)) := by
  set F := powerCoupledSaddleOp (U := ℝ) (V := ℝ) 2 (ContinuousLinearMap.id ℝ ℝ)
  have hmono_r : Monotone (fun t : ℝ ↦ ‖t‖ ^ (2 - 1 : ℝ) • t) := by
    intro a b hab
    simp only [show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one, smul_eq_mul, Real.norm_eq_abs]
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb]
      exact mul_le_mul hab hab ha hb
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      simp [ha0, hb0]
    · exact (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg a) ha).trans (mul_nonneg (abs_nonneg b) hb)
    · rw [abs_of_nonpos ha, abs_of_nonpos hb]
      nlinarith [mul_le_mul (neg_le_neg hab) (neg_le_neg hab) (neg_nonneg.mpr hb)
        (neg_nonneg.mpr ha)]
  intro z₁ z₂
  rw [WithLp.prod_inner_apply]
  have hfst : (F z₁ - F z₂).fst = (‖z₁.fst‖ ^ (2 - 1 : ℝ) • z₁.fst -
      ‖z₂.fst‖ ^ (2 - 1 : ℝ) • z₂.fst) + (z₁.snd - z₂.snd) := by
    simp [F, powerCoupledSaddleOp_def]; ring
  have hsnd : (F z₁ - F z₂).snd = (‖z₁.snd‖ ^ (2 - 1 : ℝ) • z₁.snd -
      ‖z₂.snd‖ ^ (2 - 1 : ℝ) • z₂.snd) - (z₁.fst - z₂.fst) := by
    simp [F, powerCoupledSaddleOp_def, clm_id_adjoint_eq]; ring
  have hsub_fst : (z₁ - z₂).fst = z₁.fst - z₂.fst := rfl
  have hsub_snd : (z₁ - z₂).snd = z₁.snd - z₂.snd := rfl
  change 0 ≤ ⟪(F z₁ - F z₂).fst, (z₁ - z₂).fst⟫_ℝ + ⟪(F z₁ - F z₂).snd, (z₁ - z₂).snd⟫_ℝ
  rw [hfst, hsnd, hsub_fst, hsub_snd]
  simp only [RCLike.inner_apply, conj_trivial]
  have h1 : 0 ≤ (z₁.fst - z₂.fst) *
      (‖z₁.fst‖ ^ (2 - 1 : ℝ) • z₁.fst - ‖z₂.fst‖ ^ (2 - 1 : ℝ) • z₂.fst) := by
    rcases le_total z₁.fst z₂.fst with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hmono_r h))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hmono_r h))
  have h2 : 0 ≤ (z₁.snd - z₂.snd) *
      (‖z₁.snd‖ ^ (2 - 1 : ℝ) • z₁.snd - ‖z₂.snd‖ ^ (2 - 1 : ℝ) • z₂.snd) := by
    rcases le_total z₁.snd z₂.snd with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hmono_r h))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hmono_r h))
  linarith

private noncomputable def powerIdOp :
    WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) :=
  fun z ↦ powerCoupledSaddleOp (U := ℝ) (V := ℝ) 2 (ContinuousLinearMap.id ℝ ℝ) z + z

private lemma powerIdOp_lip :
    let M := skewBlockCLM (ContinuousLinearMap.id ℝ ℝ)
    let L₀ : ℝ := 2 * ((2 - 1 : ℝ) / 1) ^ (2 - 1 : ℝ) + ‖M‖ + 1
    let L₁ : ℝ := (2 : ℝ) ^ ((2 * 2 - 1 : ℝ) / (2 * 2)) * 1
    IsAlphaSymL0L1 1 L₀ L₁ powerIdOp := by
  intro M L₀ L₁
  let P := powerCoupledSaddleOp (U := ℝ) (V := ℝ) 2 (ContinuousLinearMap.id ℝ ℝ)
  have hP := isAlphaSymL0L1_powerCoupledSaddleOp_sharp (U := ℝ) (V := ℝ)
    (by norm_num : (1 : ℝ) < 2) one_pos (ContinuousLinearMap.id ℝ ℝ)
  have hL₀ : 0 ≤ L₀ := by
    dsimp only [L₀]
    have hp : 0 ≤ ((2 - 1 : ℝ) / 1) ^ (2 - 1 : ℝ) := Real.rpow_nonneg (by norm_num) _
    positivity
  have hL₁ : 0 ≤ L₁ := by dsimp only [L₁]; positivity
  refine ⟨zero_lt_one, le_rfl, hL₀, hL₁, fun x y ↦ ?_⟩
  let e : WithLp 2 (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  have h01 : ContinuousOn (fun θ : ℝ ↦ ‖powerIdOp (θ • x + (1 - θ) • y)‖) (Icc 0 1) := by
    refine Continuous.continuousOn (continuous_norm.comp ?_)
    have hP_cont : Continuous P := by
      have hseg : Continuous (fun z : WithLp 2 (ℝ × ℝ) ↦
          e.symm (‖z.fst‖ • z.fst + z.snd, ‖z.snd‖ • z.snd - z.fst)) := by
        refine e.symm.continuous.comp (Continuous.prodMk ?_ ?_)
        · have hf : Continuous (fun z : WithLp 2 (ℝ × ℝ) ↦ z.fst) :=
            WithLp.continuous_fst 2 ℝ ℝ
          have hs : Continuous (fun z : WithLp 2 (ℝ × ℝ) ↦ z.snd) :=
            WithLp.continuous_snd 2 ℝ ℝ
          exact (hf.norm.smul hf).add hs
        · have hf : Continuous (fun z : WithLp 2 (ℝ × ℝ) ↦ z.fst) :=
            WithLp.continuous_fst 2 ℝ ℝ
          have hs : Continuous (fun z : WithLp 2 (ℝ × ℝ) ↦ z.snd) :=
            WithLp.continuous_snd 2 ℝ ℝ
          exact (hs.norm.smul hs).sub hf
      have hP_eq : P = fun z : WithLp 2 (ℝ × ℝ) ↦
          e.symm (‖z.fst‖ • z.fst + z.snd, ‖z.snd‖ • z.snd - z.fst) := by
        funext z
        apply WithLp.ofLp_injective 2
        ext <;> simp [P, powerCoupledSaddleOp_def, clm_id_adjoint_eq, e,
          show (2 - 1 : ℝ) = 1 by norm_num]
      rwa [hP_eq]
    exact (hP_cont.add continuous_id).comp ((continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const))
  obtain ⟨θ₀, hθ₀_mem, hθ₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ h01
  refine ⟨θ₀, hθ₀_mem, fun θ hθ ↦ hθ₀_max hθ, ?_⟩
  obtain ⟨θp, _, _, hp_bound⟩ := hP.2.2.2.2 x y
  have hP_max_le : ‖P (θp • x + (1 - θp) • y)‖ ≤ ‖powerIdOp (θp • x + (1 - θp) • y)‖ := by
    set w := θp • x + (1 - θp) • y
    have hinner_nn : 0 ≤ ⟪P w, w⟫_ℝ := by
      have h1 : 0 ≤ ⟪P w - P 0, w - 0⟫_ℝ := powerCoupled2D_monotone w 0
      have hP0 : P 0 = 0 := by
        apply WithLp.ofLp_injective 2
        simp [P, powerCoupledSaddleOp_def, Real.zero_rpow (by norm_num : (2 - 1 : ℝ) ≠ 0)]
      simpa [hP0] using h1
    have hsq : ‖P w‖ ^ 2 ≤ ‖P w + w‖ ^ 2 := by
      rw [norm_add_sq_real]
      linarith [sq_nonneg ‖w‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hmax_θ : ‖powerIdOp (θp • x + (1 - θp) • y)‖ ≤ ‖powerIdOp (θ₀ • x + (1 - θ₀) • y)‖ :=
    hθ₀_max ‹_›
  have hdiff : powerIdOp x - powerIdOp y = (P x - P y) + (x - y) := by
    dsimp only [powerIdOp, P]; abel
  calc ‖powerIdOp x - powerIdOp y‖
      ≤ ‖P x - P y‖ + ‖x - y‖ := by rw [hdiff]; exact norm_add_le _ _
    _ ≤ (2 * ((2 - 1 : ℝ) / 1) ^ (2 - 1 : ℝ) + ‖M‖ +
          L₁ * ‖P (θp • x + (1 - θp) • y)‖ ^ (1 : ℝ)) * ‖x - y‖ + 1 * ‖x - y‖ := by
        have hp' : ‖P x - P y‖ ≤ (2 * ((2 - 1 : ℝ) / 1) ^ (2 - 1 : ℝ) + ‖M‖ +
            L₁ * ‖P (θp • x + (1 - θp) • y)‖ ^ (1 : ℝ)) * ‖x - y‖ := hp_bound
        linarith
    _ ≤ (L₀ + L₁ * ‖powerIdOp (θ₀ • x + (1 - θ₀) • y)‖ ^ (1 : ℝ)) * ‖x - y‖ := by
        rw [Real.rpow_one, Real.rpow_one]
        have h1 : ‖P (θp • x + (1 - θp) • y)‖ ≤ ‖powerIdOp (θ₀ • x + (1 - θ₀) • y)‖ :=
          hP_max_le.trans hmax_θ
        dsimp only [L₀, M]
        let m0 : ℝ := 2 * ((2 - 1 : ℝ) / 1) ^ (2 - 1 : ℝ) +
          ‖skewBlockCLM (ContinuousLinearMap.id ℝ ℝ)‖
        have heq_lhs :
            (m0 + L₁ * ‖P (θp • x + (1 - θp) • y)‖) * ‖x - y‖ + 1 * ‖x - y‖ =
            ((m0 + 1) + L₁ * ‖P (θp • x + (1 - θp) • y)‖) * ‖x - y‖ := by ring
        change (m0 + L₁ * ‖P (θp • x + (1 - θp) • y)‖) * ‖x - y‖ + 1 * ‖x - y‖ ≤
          ((m0 + 1) + L₁ * ‖powerIdOp (θ₀ • x + (1 - θ₀) • y)‖) * ‖x - y‖
        rw [heq_lhs]
        gcongr

private lemma powerIdOp_sm : IsStronglyMonotoneOperator 1 powerIdOp := fun a b ↦ by
  have hP := powerCoupled2D_monotone a b
  have hdiff : powerIdOp a - powerIdOp b =
      (powerCoupledSaddleOp (U := ℝ) (V := ℝ) 2 (ContinuousLinearMap.id ℝ ℝ) a -
        powerCoupledSaddleOp (U := ℝ) (V := ℝ) 2 (ContinuousLinearMap.id ℝ ℝ) b) + (a - b) := by
    dsimp only [powerIdOp]; abel
  rw [hdiff, inner_add_left, real_inner_self_eq_norm_sq]
  linarith

private lemma powerIdOp_zero : powerIdOp 0 = 0 := by
  apply WithLp.ofLp_injective 2
  simp [powerIdOp, powerCoupledSaddleOp_def, Real.zero_rpow (by norm_num : (2 - 1 : ℝ) ≠ 0)]

private noncomputable def wmLin2DOp (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (-1 / 100 : ℝ) • x + skew2DOP x

private lemma wmLin2DOp_lip (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsAlphaSymL0L1 α (3 / 2) 0 wmLin2DOp :=
  isAlphaSymL0L1_of_lipschitz hα0 hα1 (by norm_num) fun x y ↦ by
    have hdiff : wmLin2DOp x - wmLin2DOp y =
        (-1 / 100 : ℝ) • (x - y) + skew2DOP (x - y) := by
      dsimp only [wmLin2DOp]
      rw [map_sub, smul_sub]
      abel
    have hsq : ‖wmLin2DOp x - wmLin2DOp y‖ ^ 2 ≤ ((3 / 2 : ℝ) * ‖x - y‖) ^ 2 := by
      rw [hdiff, norm_add_sq_real, norm_smul, Real.norm_of_nonpos (by norm_num),
        real_inner_smul_left, real_inner_comm (skew2DOP (x - y)) (x - y),
        skew2DOP_inner_self, mul_zero, mul_zero, add_zero, skew2DOP_norm_sq, mul_pow, mul_pow]
      have hnn : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg _
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma wmLin2DOp_not_mono : ¬ IsMonotoneOperator wmLin2DOp := by
  intro hmono
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have h1 := hmono e0 0
  have hF0 : wmLin2DOp 0 = 0 := by simp [wmLin2DOp]
  rw [hF0, sub_zero, sub_zero] at h1
  have he0 : ‖e0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [e0, Fin.sum_univ_two]
  have hval : ⟪wmLin2DOp e0, e0⟫_ℝ = (-1 / 100 : ℝ) := by
    dsimp only [wmLin2DOp]
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he0,
      skew2DOP_inner_self, add_zero, mul_one]
  linarith

private lemma wmLin2DOp_weakMinty : IsWeakMinty (1 / 100) 0 wmLin2DOp := by
  refine ⟨by norm_num, fun x ↦ ?_⟩
  rw [sub_zero]
  have hFx_sq : ‖wmLin2DOp x‖ ^ 2 = ((1 / 100 : ℝ) ^ 2 + 1) * ‖x‖ ^ 2 := by
    dsimp only [wmLin2DOp]
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonpos (by norm_num), real_inner_smul_left,
      real_inner_comm (skew2DOP x) x, skew2DOP_inner_self, mul_zero, mul_zero, add_zero,
      skew2DOP_norm_sq, mul_pow]
    ring
  have hin : ⟪wmLin2DOp x, x⟫_ℝ = (-1 / 100 : ℝ) * ‖x‖ ^ 2 := by
    dsimp only [wmLin2DOp]
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      skew2DOP_inner_self, add_zero]
  rw [hFx_sq, hin]
  have hnn : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
  nlinarith

/-- **Joint non-vacuity for Theorem 3.2 (`strongMono_alpha1_rate`)**: witnessed on a
non-Lipschitz `1`-strongly monotone `1`-symmetric `(L₀, L₁)`-Lipschitz operator on `ℝ²`
(`powerCoupledSaddleOp 2 id + id`) and `x₀ = (1, 0) ≠ 0`. -/
theorem thmStrongMono1_joint_witness :
    ∃ (L₀ L₁ μ ν : ℝ) (F : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ))
      (xStar x₀ : WithLp 2 (ℝ × ℝ)),
      IsAlphaSymL0L1 1 L₀ L₁ F ∧ IsStronglyMonotoneOperator μ F ∧
      F xStar = 0 ∧ 0 < μ ∧ 0 < ν ∧
      1 - 2 * ν - ν ^ 2 * Real.exp (2 * ν) = 0 ∧ x₀ ≠ xStar ∧
      ∀ k : ℕ,
        let γ : WithLp 2 (ℝ × ℝ) → ℝ := stepAlpha1 F ν L₀ L₁
        let x := extragradientIter F γ γ x₀
        let ζ := ν / (L₀ * (1 + L₁ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖))
        ‖x (k + 1) - xStar‖ ^ 2 ≤ (1 - ζ * μ) ^ (k + 1) * ‖x₀ - xStar‖ ^ 2 := by
  obtain ⟨ν, hν, _, hnu_eq⟩ := exists_root_strongMono1
  let M := skewBlockCLM (ContinuousLinearMap.id ℝ ℝ)
  let L₀ : ℝ := 2 * ((2 - 1 : ℝ) / 1) ^ (2 - 1 : ℝ) + ‖M‖ + 1
  let L₁ : ℝ := (2 : ℝ) ^ ((2 * 2 - 1 : ℝ) / (2 * 2)) * 1
  let x₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
  have hx₀ : x₀ ≠ 0 := fun h ↦ by
    have h1 := congrArg WithLp.fst h
    simp [x₀] at h1
  refine ⟨L₀, L₁, 1, ν, powerIdOp, 0, x₀, powerIdOp_lip, powerIdOp_sm, powerIdOp_zero,
    one_pos, hν, hnu_eq, hx₀, ?_⟩
  exact strongMono_alpha1_rate powerIdOp_lip powerIdOp_sm powerIdOp_zero one_pos hν hnu_eq x₀

/-- **Joint non-vacuity for repaired Corollary 3.3 (`strongMono_alpha1_iter_complexity`)**:
witnessed on the same non-Lipschitz `1`-strongly monotone operator on `ℝ²` with `ε = 1 / 10`. -/
theorem corStrongMono1_joint_witness :
    ∃ (L₀ L₁ μ ν ε : ℝ) (F : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ))
      (xStar x₀ : WithLp 2 (ℝ × ℝ)),
      IsAlphaSymL0L1 1 L₀ L₁ F ∧ IsStronglyMonotoneOperator μ F ∧
      F xStar = 0 ∧ 0 < μ ∧ 0 < ε ∧ 0 < ν ∧
      1 - 4 * ν - 2 * ν ^ 2 * Real.exp (2 * ν) = 0 ∧ x₀ ≠ xStar ∧
      let γ : WithLp 2 (ℝ × ℝ) → ℝ := stepAlpha1 F ν L₀ L₁
      let x := extragradientIter F γ γ x₀
      let ζ := ν / (L₀ * (1 + L₁ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖))
      let kPrime : ℕ :=
        if L₁ = 0 then 0
        else Nat.ceil (max 0
          (Real.log ((2 * L₁ ^ 2 * ‖x₀ - xStar‖ ^ 2) / (ζ ^ 2 * L₀ ^ 2)) / (ζ * μ)))
      let K : ℕ :=
        Nat.ceil (max 0 ((2 * L₀ / (ν * μ)) * Real.log (‖x₀ - xStar‖ ^ 2 / ε))) + kPrime
      ‖x (K + 1) - xStar‖ ^ 2 ≤ ε := by
  obtain ⟨ν, hν, _, hnu_eq⟩ := exists_root_corStrongMono1
  let M := skewBlockCLM (ContinuousLinearMap.id ℝ ℝ)
  let L₀ : ℝ := 2 * ((2 - 1 : ℝ) / 1) ^ (2 - 1 : ℝ) + ‖M‖ + 1
  let L₁ : ℝ := (2 : ℝ) ^ ((2 * 2 - 1 : ℝ) / (2 * 2)) * 1
  let x₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
  have hx₀ : x₀ ≠ 0 := fun h ↦ by
    have h1 := congrArg WithLp.fst h
    simp [x₀] at h1
  refine ⟨L₀, L₁, 1, ν, 1 / 10, powerIdOp, 0, x₀, powerIdOp_lip, powerIdOp_sm,
    powerIdOp_zero, one_pos, by norm_num, hν, hnu_eq, hx₀, ?_⟩
  exact strongMono_alpha1_iter_complexity powerIdOp_lip powerIdOp_sm powerIdOp_zero one_pos
    (by norm_num) hν hnu_eq x₀

/-- **Joint non-vacuity for Theorem 3.4 (`strongMono_alpha01_rate`)**: witnessed on `ℝ²`
(`F x = x + skew2DOP x`, `μ = 1`, `α = 1 / 2`, `L₀ = √2`, `L₁ = 1`, `x₀ = (1, 0) ≠ 0`). -/
theorem thmStrongMono01_joint_witness :
    ∃ (α L₀ L₁ μ ν : ℝ) (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xStar x₀ : EuclideanSpace ℝ (Fin 2)),
      IsAlphaSymL0L1 α L₀ L₁ F ∧ α < 1 ∧ IsStronglyMonotoneOperator μ F ∧
      F xStar = 0 ∧ 0 < μ ∧ 0 < ν ∧ ν < 1 ∧ 1 - ν - ν ^ 2 = 0 ∧ x₀ ≠ xStar ∧
      ∀ k : ℕ,
        let γ : EuclideanSpace ℝ (Fin 2) → ℝ := stepStrongMono01 F ν α L₀ L₁
        let x := extragradientIter F γ γ x₀
        let denom := 2 * propK0 α L₀ +
          (2 * propK1 α L₁ + 2 ^ (1 - α) * propK2 α L₁ ^ (1 - α)) *
            alphaNormBound α L₀ L₁ ‖x₀ - xStar‖
        ‖x (k + 1) - xStar‖ ^ 2 ≤ (1 - ν * μ / denom) ^ (k + 1) * ‖x₀ - xStar‖ ^ 2 := by
  obtain ⟨ν, hν0, hν1, hnu_eq⟩ := exists_root_strongMono01
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x + skew2DOP x
  have hF_lip : IsAlphaSymL0L1 (1 / 2) (Real.sqrt 2) 1 F := by
    have hL := isAlphaSymL0L1_of_lipschitz (E := EuclideanSpace ℝ (Fin 2))
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (Real.sqrt_nonneg 2) fun x y ↦ by
      have hdiff : F x - F y = (x - y) + skew2DOP (x - y) := by
        dsimp only [F]; rw [map_sub]; abel
      have hsq : ‖F x - F y‖ ^ 2 = (Real.sqrt 2 * ‖x - y‖) ^ 2 := by
        rw [hdiff, norm_add_sq_real, real_inner_comm (skew2DOP (x - y)) (x - y),
          skew2DOP_inner_self, mul_zero, add_zero, skew2DOP_norm_sq, mul_pow,
          Real.sq_sqrt (by norm_num)]
        ring
      exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq)
    exact hL.mono le_rfl zero_le_one
  have hsm : IsStronglyMonotoneOperator 1 F := fun x y ↦ by
    have hdiff : F x - F y = (x - y) + skew2DOP (x - y) := by
      dsimp only [F]; rw [map_sub]; abel
    rw [hdiff, inner_add_left, real_inner_self_eq_norm_sq, skew2DOP_inner_self, add_zero,
      one_mul]
  have hF0 : F 0 = 0 := by simp [F]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx₀ : x₀ ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
    simp [x₀] at h1
  refine ⟨1 / 2, Real.sqrt 2, 1, 1, ν, F, 0, x₀, hF_lip, by norm_num, hsm, hF0, one_pos,
    hν0, hν1, hnu_eq, hx₀, ?_⟩
  exact strongMono_alpha01_rate hF_lip (by norm_num) hsm hF0 one_pos hν0 hν1 hnu_eq x₀

/-- **Joint non-vacuity for Theorems 3.5 & 3.6 (`mono_alpha1_rate`, `mono_alpha1_noexp_rate`)**:
witnessed on the non-Lipschitz monotone operator `powerCoupledSaddleOp 2 id` on `ℝ²` with
`x₀ = (1, 0) ≠ 0` and large enough `K` satisfying the strict condition of Theorem 3.6. -/
theorem thmMono1_and_noexp_joint_witness :
    ∃ (L₀ L₁ ν : ℝ) (F : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ))
      (xStar x₀ : WithLp 2 (ℝ × ℝ)) (K : ℕ),
      IsAlphaSymL0L1 1 L₀ L₁ F ∧ IsMonotoneOperator F ∧ F xStar = 0 ∧
      ν * Real.exp ν = 1 / Real.sqrt 2 ∧ x₀ ≠ xStar ∧
      2 * L₁ ^ 2 * ‖x₀ - xStar‖ ^ 2 / ν ^ 2 < ((K + 1 : ℕ) : ℝ) ∧
      let γ : WithLp 2 (ℝ × ℝ) → ℝ := stepAlpha1 F ν L₀ L₁
      let x := extragradientIter F γ γ x₀
      MonotoneEquation.minPrefixVal (fun k ↦ ‖F (x k)‖ ^ 2) K ≤
        2 * L₀ ^ 2 * (1 + L₁ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖) ^ 2 *
          ‖x₀ - xStar‖ ^ 2 / (ν ^ 2 * ((K + 1 : ℕ) : ℝ)) ∧
      MonotoneEquation.minPrefixVal (fun k ↦ ‖F (x k)‖) K ≤
        Real.sqrt 2 * L₀ * ‖x₀ - xStar‖ /
          (ν * Real.sqrt ((K + 1 : ℕ) : ℝ) - Real.sqrt 2 * L₁ * ‖x₀ - xStar‖) := by
  obtain ⟨ν, hν, _, hnu_eq⟩ := exists_root_mono1
  let F := powerCoupledSaddleOp (U := ℝ) (V := ℝ) 2 (ContinuousLinearMap.id ℝ ℝ)
  let M := skewBlockCLM (ContinuousLinearMap.id ℝ ℝ)
  let L₀ : ℝ := 2 * ((2 - 1 : ℝ) / 1) ^ (2 - 1 : ℝ) + ‖M‖
  let L₁ : ℝ := (2 : ℝ) ^ ((2 * 2 - 1 : ℝ) / (2 * 2)) * 1
  have hF : IsAlphaSymL0L1 1 L₀ L₁ F :=
    isAlphaSymL0L1_powerCoupledSaddleOp_sharp (U := ℝ) (V := ℝ)
      (by norm_num : (1 : ℝ) < 2) one_pos (ContinuousLinearMap.id ℝ ℝ)
  have hF0 : F 0 = 0 := by
    apply WithLp.ofLp_injective 2
    simp [F, powerCoupledSaddleOp_def, Real.zero_rpow (by norm_num : (2 - 1 : ℝ) ≠ 0)]
  let x₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
  have hx₀ : x₀ ≠ 0 := fun h ↦ by
    have h1 := congrArg WithLp.fst h
    simp [x₀] at h1
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * L₁ ^ 2 * ‖x₀ - 0‖ ^ 2 / ν ^ 2)
  have hK_lt : 2 * L₁ ^ 2 * ‖x₀ - 0‖ ^ 2 / ν ^ 2 < ((K + 1 : ℕ) : ℝ) := by
    push_cast; linarith
  refine ⟨L₀, L₁, ν, F, 0, x₀, K, hF, powerCoupled2D_monotone, hF0, hnu_eq, hx₀, hK_lt,
    mono_alpha1_rate hF powerCoupled2D_monotone hF0 hnu_eq x₀ K,
    mono_alpha1_noexp_rate hF powerCoupled2D_monotone hF0 hnu_eq x₀ K hK_lt⟩

/-- **Joint non-vacuity for repaired Theorem 3.7 (`mono_alpha01_rate`)**: witnessed on
`F = skew2DOP` (`α = 1 / 2`, `L₀ = 1`, `L₁ = 1`, `x₀ = (1, 0) ≠ 0`) on `ℝ²`. -/
theorem thmMono01_joint_witness :
    ∃ (α L₀ L₁ : ℝ) (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xStar x₀ : EuclideanSpace ℝ (Fin 2)) (K : ℕ),
      IsAlphaSymL0L1 α L₀ L₁ F ∧ α < 1 ∧ IsMonotoneOperator F ∧
      F xStar = 0 ∧ x₀ ≠ xStar ∧
      let γ := stepMono01 F α L₀ L₁
      let x := extragradientIter F γ γ x₀
      MonotoneEquation.minPrefixVal (fun k ↦ ‖F (x k)‖ ^ 2) K ≤
        16 * (propK0 α L₀ +
          (propK1 α L₁ + (2 : ℝ) ^ (-3 * α / 2) * propK2 α L₁ ^ (1 - α)) *
            alphaNormBound α L₀ L₁ ‖x₀ - xStar‖) ^ 2 *
          ‖x₀ - xStar‖ ^ 2 / ((K + 1 : ℕ) : ℝ) := by
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ skew2DOP x
  have hF : IsAlphaSymL0L1 (1 / 2) 1 1 F := by
    have hL := isAlphaSymL0L1_of_lipschitz (E := EuclideanSpace ℝ (Fin 2))
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) zero_le_one fun x y ↦ by
      have hsq : ‖F x - F y‖ ^ 2 = (1 * ‖x - y‖) ^ 2 := by
        dsimp only [F]; rw [← map_sub, skew2DOP_norm_sq, one_mul]
      exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq)
    exact hL.mono le_rfl zero_le_one
  have hmono : IsMonotoneOperator F := fun x y ↦ by
    dsimp only [F]; rw [← map_sub, skew2DOP_inner_self]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx₀ : x₀ ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
    simp [x₀] at h1
  refine ⟨1 / 2, 1, 1, F, 0, x₀, 10, hF, by norm_num, hmono, by simp [F], hx₀, ?_⟩
  exact mono_alpha01_rate hF (by norm_num) hmono (by simp [F]) x₀ 10

/-- **Joint non-vacuity for Theorem 3.8 (`weakMinty_alpha1_rate`)**: witnessed on the genuinely
non-monotone `ρ`-weak Minty operator `F(x) = -(1 / 100) • x + skew2DOP x` on `ℝ²` (`ρ = 1 / 100`,
`α = 1`, `L₀ = 3 / 2`, `L₁ = 0`, `x₀ = (1, 0) ≠ 0`). -/
theorem thmWeakMinty1_joint_witness :
    ∃ (L₀ L₁ ν ρ : ℝ) (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xStar x₀ : EuclideanSpace ℝ (Fin 2)) (K : ℕ),
      IsAlphaSymL0L1 1 L₀ L₁ F ∧ ¬ IsMonotoneOperator F ∧ 0 < ρ ∧
      F xStar = 0 ∧ IsWeakMinty ρ xStar F ∧ ν * Real.exp ν = 1 ∧
      0 < ν / (L₀ * (1 + L₁ * ‖x₀ - xStar‖ * Real.exp (L₁ * ‖x₀ - xStar‖))) - 4 * ρ ∧
      x₀ ≠ xStar ∧
      let γ := stepAlpha1 F ν L₀ L₁
      let ω := fun y ↦ γ y / 2
      let xHat := extragradientMidIter F γ ω x₀
      let Δ₁ := ν / (L₀ * (1 + L₁ * ‖x₀ - xStar‖ * Real.exp (L₁ * ‖x₀ - xStar‖))) - 4 * ρ
      MonotoneEquation.minPrefixVal (fun k ↦ ‖F (xHat k)‖ ^ 2) K ≤
        4 * L₀ * (1 + L₁ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖) * ‖x₀ - xStar‖ ^ 2 /
          (ν * Δ₁ * ((K + 1 : ℕ) : ℝ)) := by
  obtain ⟨ν, hν, _, hnu_eq⟩ := exists_root_weakMinty1
  have hν_lb : (1 / 2 : ℝ) < ν := by
    by_contra hle
    push Not at hle
    have hexp : Real.exp ν ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hle
    have hexp2 : Real.exp (1 / 2 : ℝ) ≤ 17 / 10 := by
      have hsub := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 3) (by norm_num) (by norm_num)
      have hup := (abs_le.mp hsub).2
      norm_num [Finset.sum_range_succ, Nat.factorial] at hup
      linarith
    have h1 : ν * Real.exp ν ≤ (1 / 2 : ℝ) * (17 / 10) := by
      exact mul_le_mul hle (hexp.trans hexp2) (Real.exp_pos ν).le (by norm_num)
    linarith
  have hΔ₁ : 0 < ν / ((3 / 2 : ℝ) *
      (1 + 0 * ‖WithLp.toLp 2 ![1, 0] - (0 : EuclideanSpace ℝ (Fin 2))‖ *
        Real.exp (0 * ‖WithLp.toLp 2 ![1, 0] - (0 : EuclideanSpace ℝ (Fin 2))‖))) -
      4 * (1 / 100 : ℝ) := by
    simp only [zero_mul, Real.exp_zero, mul_one, add_zero, mul_one]
    linarith
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx₀ : x₀ ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
    simp [x₀] at h1
  have hF0 : wmLin2DOp 0 = 0 := by simp [wmLin2DOp]
  have hF_lip := wmLin2DOp_lip 1 zero_lt_one le_rfl
  refine ⟨3 / 2, 0, ν, 1 / 100, wmLin2DOp, 0, x₀, 10, hF_lip, wmLin2DOp_not_mono, by norm_num,
    hF0, wmLin2DOp_weakMinty, hnu_eq, hΔ₁, hx₀, ?_⟩
  exact weakMinty_alpha1_rate hF_lip hF0 wmLin2DOp_weakMinty hnu_eq x₀ 10 hΔ₁

/-- **Joint non-vacuity for repaired Theorem 3.9 (`weakMinty_alpha01_rate`)**: witnessed on the
genuinely non-monotone `ρ`-weak Minty operator `F(x) = -(1 / 100) • x + skew2DOP x` on `ℝ²`
(`α = 1 / 2`, `L₀ = 3 / 2`, `L₁ = 0`, `ρ = 1 / 100`, `x₀ = (1, 0) ≠ 0`). -/
theorem thmWeakMinty01_joint_witness :
    ∃ (α L₀ L₁ ρ : ℝ) (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xStar x₀ : EuclideanSpace ℝ (Fin 2)) (K : ℕ),
      IsAlphaSymL0L1 α L₀ L₁ F ∧ α < 1 ∧ ¬ IsMonotoneOperator F ∧ 0 < ρ ∧
      F xStar = 0 ∧ IsWeakMinty ρ xStar F ∧
      0 < repairedWeakMinty01Delta α L₀ L₁ ‖x₀ - xStar‖ ρ ∧ x₀ ≠ xStar ∧
      let γ := stepMono01 F α L₀ L₁
      let ω := fun y ↦ γ y / 2
      let xHat := extragradientMidIter F γ ω x₀
      let Δ := repairedWeakMinty01Delta α L₀ L₁ ‖x₀ - xStar‖ ρ
      MonotoneEquation.minPrefixVal (fun k ↦ ‖F (xHat k)‖ ^ 2) K ≤
        8 * Real.sqrt 2 * (propK0 α L₀ +
          (propK1 α L₁ + (2 : ℝ) ^ (-3 * α / 2) * propK2 α L₁ ^ (1 - α)) *
            alphaNormBound α L₀ L₁ ‖x₀ - xStar‖) * ‖x₀ - xStar‖ ^ 2 /
          (Δ * ((K + 1 : ℕ) : ℝ)) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx₀ : x₀ ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
    simp [x₀] at h1
  have hΔ : 0 < repairedWeakMinty01Delta (1 / 2) (3 / 2) 0 ‖x₀ - 0‖ (1 / 100) := by
    rw [repairedWeakMinty01Delta_def, repairedMono01Denom_def, propK0_def, propK1_zero,
      propK2_zero (by norm_num : (1 / 2 : ℝ) < 1)]
    have h0pow : (0 : ℝ) ^ (1 - 1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    have hpow2 : (2 : ℝ) ^ ((1 / 2 : ℝ) ^ 2 / (1 - 1 / 2)) = Real.sqrt 2 := by
      rw [show (1 / 2 : ℝ) ^ 2 / (1 - 1 / 2) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    rw [h0pow, hpow2]
    have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hden_pos : 0 < 2 * Real.sqrt 2 * ((3 / 2 : ℝ) * (Real.sqrt 2 + 1)) := by positivity
    have hden_le : 2 * Real.sqrt 2 * ((3 / 2 : ℝ) * (Real.sqrt 2 + 1)) ≤ 12 := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    have hdiv_ge : (1 / 12 : ℝ) ≤ 1 / (2 * Real.sqrt 2 * ((3 / 2 : ℝ) * (Real.sqrt 2 + 1))) :=
      div_le_div_of_nonneg_left zero_le_one hden_pos hden_le
    simp only [mul_zero, zero_mul, add_zero]
    linarith
  have hF0 : wmLin2DOp 0 = 0 := by simp [wmLin2DOp]
  have hF_lip := wmLin2DOp_lip (1 / 2) (by norm_num) (by norm_num)
  refine ⟨1 / 2, 3 / 2, 0, 1 / 100, wmLin2DOp, 0, x₀, 10, hF_lip, by norm_num,
    wmLin2DOp_not_mono, by norm_num, hF0, wmLin2DOp_weakMinty, hΔ, hx₀, ?_⟩
  exact weakMinty_alpha01_rate hF_lip (by norm_num) hF0 wmLin2DOp_weakMinty x₀ 10 hΔ

end JointNonVacuity

end Papers.arxiv_2510_22421
