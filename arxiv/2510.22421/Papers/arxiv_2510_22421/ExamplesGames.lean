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

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2510_22421.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Papers.arxiv_2510_22421.EquivFormulation
import Papers.arxiv_2510_22421.ExamplesPower
import Papers.arxiv_2510_22421.TechLemmas

/-!
# Examples 3, 5, and 6 of $(\alpha, L_0, L_1)$-Lipschitz Operators (`arXiv:2510.22421`)

Formalizes Examples 3, 5, and 6 from Section 2.2 and Appendix C of Sayantan Choudhury and
Nicolas Loizou, *Extragradient Method for
$(L_0, L_1)$-Lipschitz Root-finding Problems* (`arXiv:2510.22421`).

## Main declarations

- **Example 3**: `Papers.arxiv_2510_22421.skewBlockCLM`,
  `Papers.arxiv_2510_22421.powerCoupledSaddleOp`,
  `Papers.arxiv_2510_22421.isAlphaSymL0L1_powerCoupledSaddleOp_sharp`,
  `Papers.arxiv_2510_22421.isAlphaSymL0L1_powerCoupledSaddleOp`,
  `Papers.arxiv_2510_22421.not_lipschitz_powerCoupledSaddleOp`.
- **Example 5**: `Papers.arxiv_2510_22421.bilinearDomain`,
  `Papers.arxiv_2510_22421.bilinearSaddleOp`,
  `Papers.arxiv_2510_22421.bilinearSaddleOp_lip_bound`,
  `Papers.arxiv_2510_22421.isAlphaSymL0L1On_bilinearSaddleOp`.
- **Example 6**: `Papers.arxiv_2510_22421.multiplayerGradOp`,
  `Papers.arxiv_2510_22421.multiplayerGradOp_lip_bound`,
  `Papers.arxiv_2510_22421.isAlphaSymL0L1_multiplayerGradOp`.

## Source correspondence

- Section 2.2 & Appendix C, Example 3: `skewBlockCLM`, `powerCoupledSaddleOp`,
  `isAlphaSymL0L1_powerCoupledSaddleOp_sharp`, `isAlphaSymL0L1_powerCoupledSaddleOp`,
  `not_lipschitz_powerCoupledSaddleOp`.
- Appendix C, Example 5: `bilinearDomain`, `bilinearSaddleOp`, `bilinearSaddleOp_lip_bound`,
  `isAlphaSymL0L1On_bilinearSaddleOp`.
- Appendix C, Example 6: `multiplayerGradOp`, `multiplayerGradOp_lip_bound`,
  `isAlphaSymL0L1_multiplayerGradOp`.

## Formalization Notes

None in this module (`isAlphaSymL0L1_powerCoupledSaddleOp_sharp` proves the sharper exponent
`(2p - 1) / (2p)` alongside `isAlphaSymL0L1_powerCoupledSaddleOp` matching the displayed exponent
`(2p² - 1) / p²`, and minor source typos in Appendix C Example 3/5/6 lines 1145–1146, 1250–1251,
1257, 1347 do not affect the stated results).
-/

@[expose] public section

namespace Papers.arxiv_2510_22421

open Filter Set
open scoped InnerProductSpace Topology

section ExamplesGames

/-! ### Example 3: Bilinearly Coupled Power Min-Max Operator -/

/-- Skew-symmetric block continuous linear operator `(u, v) ↦ (B v, -B† u)` on
`WithLp 2 (U × V)` arising from bilinear coupling `⟪u, B v⟫_ℝ`. -/
noncomputable def skewBlockCLM {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (B : V →L[ℝ] U) : WithLp 2 (U × V) →L[ℝ] WithLp 2 (U × V) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ U V).symm.toContinuousLinearMap.comp
    ((((B.comp (ContinuousLinearMap.snd ℝ U V)).prod
      (-B.adjoint.comp (ContinuousLinearMap.fst ℝ U V)))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ U V).toContinuousLinearMap)

theorem skewBlockCLM_def {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (B : V →L[ℝ] U) (z : WithLp 2 (U × V)) :
    skewBlockCLM B z = WithLp.toLp 2 (B z.snd, -B.adjoint z.fst) := rfl

@[simp]
theorem skewBlockCLM_apply {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (B : V →L[ℝ] U) (z : WithLp 2 (U × V)) :
    skewBlockCLM B z = WithLp.toLp 2 (B z.snd, -B.adjoint z.fst) := rfl

/-- Bilinearly coupled power saddle operator
`F(w₁, w₂) = (‖w₁‖^(p-1) w₁ + B w₂, ‖w₂‖^(p-1) w₂ - B† w₁)` on `WithLp 2 (U × V)`. -/
noncomputable def powerCoupledSaddleOp {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (p : ℝ) (B : V →L[ℝ] U) : WithLp 2 (U × V) → WithLp 2 (U × V) :=
  fun z ↦
    WithLp.toLp 2 (‖z.fst‖ ^ (p - 1) • z.fst + B z.snd,
      ‖z.snd‖ ^ (p - 1) • z.snd - B.adjoint z.fst)

theorem powerCoupledSaddleOp_def {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (p : ℝ) (B : V →L[ℝ] U) (z : WithLp 2 (U × V)) :
    powerCoupledSaddleOp p B z =
      WithLp.toLp 2 (‖z.fst‖ ^ (p - 1) • z.fst + B z.snd,
        ‖z.snd‖ ^ (p - 1) • z.snd - B.adjoint z.fst) := rfl

/-- **Example 3 (sharp)**: the bilinearly coupled power saddle operator `powerCoupledSaddleOp p B`
on `WithLp 2 (U × V)` is `1`-symmetric `(2 * ((p - 1) / τ₁) ^ (p - 1) + ‖M‖, 2 ^ ((2p - 1) /
(2p)) * τ₁)`-Lipschitz for every `p > 1` and `τ₁ > 0`. -/
theorem isAlphaSymL0L1_powerCoupledSaddleOp_sharp {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {p τ₁ : ℝ} (hp : 1 < p) (hτ₁ : 0 < τ₁) (B : V →L[ℝ] U) :
    let M : WithLp 2 (U × V) →L[ℝ] WithLp 2 (U × V) := skewBlockCLM B
    IsAlphaSymL0L1 1
      (2 * ((p - 1) / τ₁) ^ (p - 1) + ‖M‖)
      ((2 : ℝ) ^ ((2 * p - 1) / (2 * p)) * τ₁)
      (powerCoupledSaddleOp p B) := by
  intro M
  let H : WithLp 2 (U × V) → WithLp 2 (U × V) := powerDecoupledSaddleOp p
  have hdecomp : powerCoupledSaddleOp p B = fun z ↦ H z + M z := by
    funext z
    apply WithLp.ofLp_injective 2
    ext <;> simp [powerCoupledSaddleOp, H, M, powerDecoupledSaddleOp_def, sub_eq_add_neg]
  let g₁ : U → U := fun u ↦ ‖u‖ ^ (p - 1) • u
  let g₂ : V → V := fun v ↦ ‖v‖ ^ (p - 1) • v
  let e : WithLp 2 (U × V) ≃L[ℝ] U × V := WithLp.prodContinuousLinearEquiv 2 ℝ U V
  have hdecH : H = e.symm ∘ Prod.map g₁ g₂ ∘ e := by
    funext z
    apply WithLp.ofLp_injective 2
    ext <;> simp [H, powerDecoupledSaddleOp_def, e, g₁, g₂]
  have hH_c1 : ContDiff ℝ 1 H := by
    rw [hdecH]
    exact e.symm.contDiff.comp (((contDiff_rpow_smul_self hp).prodMap
      (contDiff_rpow_smul_self hp)).comp e.contDiff)
  have hF_c1 : ContDiff ℝ 1 (powerCoupledSaddleOp p B) := by
    rw [hdecomp]
    exact hH_c1.add M.contDiff
  rw [isAlphaSymL0L1_iff_norm_fderiv_le hF_c1]
  have hτ₀ : 0 ≤ ((p - 1) / τ₁) ^ (p - 1) :=
    Real.rpow_nonneg (div_nonneg (by linarith) hτ₁.le) _
  refine ⟨zero_lt_one, le_rfl, by positivity, by positivity, fun z ↦ ?_⟩
  have hH_eq : fderiv ℝ (powerCoupledSaddleOp p B) z = fderiv ℝ H z + M := by
    have hdH := (hH_c1.differentiable (by norm_num) z).hasFDerivAt
    have hdM : HasFDerivAt M M z := M.hasFDerivAt
    rw [hdecomp]
    exact (hdH.add hdM).fderiv
  have hH_bound : ‖fderiv ℝ H z‖ ≤
      2 * ((p - 1) / τ₁) ^ (p - 1) + Real.sqrt 2 * τ₁ * ‖H z‖ := by
    have h1 := ((isAlphaSymL0L1_iff_norm_fderiv_le hH_c1).mp
      (isAlphaSymL0L1_powerDecoupledSaddleOp hp hτ₁)).2.2.2.2 z
    simpa [H, Real.rpow_one] using h1
  have hJ_bound : ‖fderiv ℝ (powerCoupledSaddleOp p B) z‖ ≤
      2 * ((p - 1) / τ₁) ^ (p - 1) + ‖M‖ + Real.sqrt 2 * τ₁ * ‖H z‖ := by
    rw [hH_eq]
    exact (norm_add_le _ _).trans (by linarith [hH_bound])
  have hHF : ‖H z‖ ≤ (2 : ℝ) ^ ((p - 1) / (2 * p)) * ‖powerCoupledSaddleOp p B z‖ := by
    set u := z.fst
    set v := z.snd
    have hM_skew : ⟪M z, z⟫_ℝ = 0 := by
      rw [WithLp.prod_inner_apply]
      have hfst : (M z).fst = B v := rfl
      have hsnd : (M z).snd = -B.adjoint u := rfl
      have hadj : ⟪-B.adjoint u, v⟫_ℝ = -⟪u, B v⟫_ℝ := by
        rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
      have hcomm : ⟪B v, u⟫_ℝ = ⟪u, B v⟫_ℝ := real_inner_comm _ _
      change ⟪(M z).fst, u⟫_ℝ + ⟪(M z).snd, v⟫_ℝ = 0
      rw [hfst, hsnd, hadj, hcomm, add_neg_cancel]
    have hinner_eq : ⟪powerCoupledSaddleOp p B z, z⟫_ℝ = ‖u‖ ^ (p + 1) + ‖v‖ ^ (p + 1) := by
      rw [hdecomp, inner_add_left, hM_skew, add_zero, WithLp.prod_inner_apply]
      have h1 : ⟪(H z).fst, u⟫_ℝ = ‖u‖ ^ (p + 1) := by
        have hHz1 : (H z).fst = ‖u‖ ^ (p - 1) • u := by
          simp [H, powerDecoupledSaddleOp_def, u]
        rw [hHz1, real_inner_smul_left, real_inner_self_eq_norm_sq]
        rcases eq_or_ne u 0 with hu | hu
        · simp [hu, Real.zero_rpow (by linarith : p + 1 ≠ 0)]
        · have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
          rw [← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_add hupos]
          congr 1; ring
      have h2 : ⟪(H z).snd, v⟫_ℝ = ‖v‖ ^ (p + 1) := by
        have hHz2 : (H z).snd = ‖v‖ ^ (p - 1) • v := by
          simp [H, powerDecoupledSaddleOp_def, v]
        rw [hHz2, real_inner_smul_left, real_inner_self_eq_norm_sq]
        rcases eq_or_ne v 0 with hv | hv
        · simp [hv, Real.zero_rpow (by linarith : p + 1 ≠ 0)]
        · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
          rw [← Real.rpow_natCast ‖v‖ 2, ← Real.rpow_add hvpos]
          congr 1; ring
      exact congrArg₂ (· + ·) h1 h2
    have hHz_eq : ‖H z‖ = (‖u‖ ^ (2 * p) + ‖v‖ ^ (2 * p)) ^ (1 / 2 : ℝ) := by
      have hsq : ‖H z‖ ^ 2 = ‖u‖ ^ (2 * p) + ‖v‖ ^ (2 * p) := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        have hu_pow : ‖(H z).fst‖ ^ 2 = ‖u‖ ^ (2 * p) := by
          have hHz1 : (H z).fst = ‖u‖ ^ (p - 1) • u := by
            simp [H, powerDecoupledSaddleOp_def, u]
          rw [hHz1, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg u) _)]
          rcases eq_or_ne u 0 with hu | hu
          · simp [hu, Real.zero_rpow (by linarith : 2 * p ≠ 0)]
          · have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
            rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
              ← Real.rpow_mul hupos.le, ← Real.rpow_add hupos]
            congr 1; ring
        have hv_pow : ‖(H z).snd‖ ^ 2 = ‖v‖ ^ (2 * p) := by
          have hHz2 : (H z).snd = ‖v‖ ^ (p - 1) • v := by
            simp [H, powerDecoupledSaddleOp_def, v]
          rw [hHz2, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg v) _)]
          rcases eq_or_ne v 0 with hv | hv
          · simp [hv, Real.zero_rpow (by linarith : 2 * p ≠ 0)]
          · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
            rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
              ← Real.rpow_mul hvpos.le, ← Real.rpow_add hvpos]
            congr 1; ring
        rw [hu_pow, hv_pow]
      have hsqrt : ‖H z‖ = Real.sqrt (‖u‖ ^ (2 * p) + ‖v‖ ^ (2 * p)) := by
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      exact hsqrt.trans (Real.sqrt_eq_rpow _)
    rcases eq_or_lt_of_le (norm_nonneg (H z)) with hHz0 | hHz_pos
    · rw [← hHz0]; positivity
    · have hp_pos : 0 < p := by linarith
      have hp1_pos : 0 < p + 1 := by linarith
      have hle_holder1 := rpow_add_rpow_le_of_lt (norm_nonneg u) (norm_nonneg v) hp1_pos
        (by linarith : p + 1 ≤ 2 * p)
      have hpow_p : ((‖u‖ ^ (2 * p) + ‖v‖ ^ (2 * p)) ^ (1 / (2 * p))) ^ p ≤
          ((‖u‖ ^ (p + 1) + ‖v‖ ^ (p + 1)) ^ (1 / (p + 1))) ^ p :=
        Real.rpow_le_rpow (by positivity) hle_holder1 hp_pos.le
      have hH_le_inner : ‖H z‖ ≤ (‖u‖ ^ (p + 1) + ‖v‖ ^ (p + 1)) ^ (p / (p + 1)) := by
        have hlhs_rpow : ((‖u‖ ^ (2 * p) + ‖v‖ ^ (2 * p)) ^ (1 / (2 * p))) ^ p = ‖H z‖ := by
          rw [← Real.rpow_mul (by positivity), hHz_eq]
          congr 1
          field_simp [hp_pos.ne']
        have hrhs_rpow : ((‖u‖ ^ (p + 1) + ‖v‖ ^ (p + 1)) ^ (1 / (p + 1))) ^ p =
            (‖u‖ ^ (p + 1) + ‖v‖ ^ (p + 1)) ^ (p / (p + 1)) := by
          rw [← Real.rpow_mul (by positivity)]
          congr 1; ring
        rwa [hlhs_rpow, hrhs_rpow] at hpow_p
      have hinner_cs : ‖u‖ ^ (p + 1) + ‖v‖ ^ (p + 1) ≤
          ‖powerCoupledSaddleOp p B z‖ * ‖z‖ := by
        rw [← hinner_eq]
        exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      have hz_rpow : ‖z‖ ≤ (2 : ℝ) ^ (1 / 2 - 1 / (2 * p)) *
          (‖u‖ ^ (2 * p) + ‖v‖ ^ (2 * p)) ^ (1 / (2 * p)) := by
        have hholder2 := rpow_add_rpow_le_two_mul_of_lt (norm_nonneg u) (norm_nonneg v)
          zero_lt_two (by linarith : (2 : ℝ) ≤ 2 * p)
        have hz_eq : ‖z‖ = (‖u‖ ^ (2 : ℝ) + ‖v‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          have hsq : ‖z‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 z
          have hsq' : ‖z‖ = Real.sqrt (‖u‖ ^ (2 : ℝ) + ‖v‖ ^ (2 : ℝ)) := by
            rw [Real.rpow_two, Real.rpow_two, ← hsq, Real.sqrt_sq (norm_nonneg _)]
          exact hsq'.trans (Real.sqrt_eq_rpow _)
        rwa [hz_eq]
      have hz_in_terms_H : ‖z‖ ≤ (2 : ℝ) ^ ((p - 1) / (2 * p)) * ‖H z‖ ^ (1 / p) := by
        have h2eq : (1 : ℝ) / 2 - 1 / (2 * p) = (p - 1) / (2 * p) := by
          field_simp [hp_pos.ne']
        have hH_pow : ‖H z‖ ^ (1 / p) = (‖u‖ ^ (2 * p) + ‖v‖ ^ (2 * p)) ^ (1 / (2 * p)) := by
          rw [hHz_eq, ← Real.rpow_mul (by positivity)]
          congr 1
          field_simp [hp_pos.ne']
        rwa [h2eq, ← hH_pow] at hz_rpow
      have hcomb : ‖H z‖ ≤ (2 : ℝ) ^ ((p - 1) / (2 * (p + 1))) *
          ‖powerCoupledSaddleOp p B z‖ ^ (p / (p + 1)) * ‖H z‖ ^ (1 / (p + 1)) := by
        have hpow_inner : (‖u‖ ^ (p + 1) + ‖v‖ ^ (p + 1)) ^ (p / (p + 1)) ≤
            (‖powerCoupledSaddleOp p B z‖ *
              ((2 : ℝ) ^ ((p - 1) / (2 * p)) * ‖H z‖ ^ (1 / p))) ^ (p / (p + 1)) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
          exact hinner_cs.trans (mul_le_mul_of_nonneg_left hz_in_terms_H (norm_nonneg _))
        refine hH_le_inner.trans (hpow_inner.trans_eq ?_)
        rw [Real.mul_rpow (norm_nonneg _) (by positivity),
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hHz_pos.le _),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hHz_pos.le]
        have he1 : (p - 1) / (2 * p) * (p / (p + 1)) = (p - 1) / (2 * (p + 1)) := by
          field_simp [hp_pos.ne', hp1_pos.ne']
        have he2 : 1 / p * (p / (p + 1)) = 1 / (p + 1) := by
          field_simp [hp_pos.ne', hp1_pos.ne']
        rw [he1, he2]
        ring
      have hdiv : ‖H z‖ ^ (p / (p + 1)) ≤
          (2 : ℝ) ^ ((p - 1) / (2 * (p + 1))) * ‖powerCoupledSaddleOp p B z‖ ^ (p / (p + 1)) := by
        have hcomb' : ‖H z‖ ^ (p / (p + 1)) * ‖H z‖ ^ (1 / (p + 1)) ≤
            (2 : ℝ) ^ ((p - 1) / (2 * (p + 1))) * ‖powerCoupledSaddleOp p B z‖ ^ (p / (p + 1)) *
              ‖H z‖ ^ (1 / (p + 1)) := by
          have hsplit : ‖H z‖ ^ (p / (p + 1)) * ‖H z‖ ^ (1 / (p + 1)) = ‖H z‖ := by
            rw [← Real.rpow_add hHz_pos]
            have hexp : p / (p + 1) + 1 / (p + 1) = 1 := by field_simp [hp1_pos.ne']
            rw [hexp, Real.rpow_one]
          linarith [hcomb, hsplit]
        exact le_of_mul_le_mul_right hcomb' (Real.rpow_pos_of_pos hHz_pos (1 / (p + 1)))
      have hfin := Real.rpow_le_rpow (by positivity) hdiv (show 0 ≤ (p + 1) / p by positivity)
      rw [← Real.rpow_mul hHz_pos.le,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (norm_nonneg _)] at hfin
      have he3 : p / (p + 1) * ((p + 1) / p) = 1 := by field_simp [hp_pos.ne', hp1_pos.ne']
      have he4 : (p - 1) / (2 * (p + 1)) * ((p + 1) / p) = (p - 1) / (2 * p) := by
        field_simp [hp_pos.ne', hp1_pos.ne']
      rw [he3, he4, Real.rpow_one, Real.rpow_one] at hfin
      exact hfin
  have hprod_coeff : Real.sqrt 2 * (2 : ℝ) ^ ((p - 1) / (2 * p)) =
      (2 : ℝ) ^ ((2 * p - 1) / (2 * p)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add two_pos]
    congr 1
    field_simp [(show p ≠ 0 by linarith)]
    ring
  rw [Real.rpow_one]
  calc ‖fderiv ℝ (powerCoupledSaddleOp p B) z‖
      ≤ 2 * ((p - 1) / τ₁) ^ (p - 1) + ‖M‖ + Real.sqrt 2 * τ₁ * ‖H z‖ := hJ_bound
    _ ≤ 2 * ((p - 1) / τ₁) ^ (p - 1) + ‖M‖ +
          Real.sqrt 2 * τ₁ * ((2 : ℝ) ^ ((p - 1) / (2 * p)) *
            ‖powerCoupledSaddleOp p B z‖) := by gcongr
    _ = 2 * ((p - 1) / τ₁) ^ (p - 1) + ‖M‖ +
          (2 : ℝ) ^ ((2 * p - 1) / (2 * p)) * τ₁ * ‖powerCoupledSaddleOp p B z‖ := by
        rw [← hprod_coeff]; ring

/-- Corollary matching the paper's displayed constant `2 ^ ((2p² - 1) / p²)` in Example 3. -/
theorem isAlphaSymL0L1_powerCoupledSaddleOp {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {p τ₁ : ℝ} (hp : 1 < p) (hτ₁ : 0 < τ₁) (B : V →L[ℝ] U) :
    let M : WithLp 2 (U × V) →L[ℝ] WithLp 2 (U × V) := skewBlockCLM B
    IsAlphaSymL0L1 1
      (2 * ((p - 1) / τ₁) ^ (p - 1) + ‖M‖)
      ((2 : ℝ) ^ ((2 * p ^ 2 - 1) / p ^ 2) * τ₁)
      (powerCoupledSaddleOp p B) := by
  intro M
  refine (isAlphaSymL0L1_powerCoupledSaddleOp_sharp hp hτ₁ B).mono le_rfl ?_
  have hp2 : 0 < p ^ 2 := by positivity
  have hexp_le : (2 * p - 1) / (2 * p) ≤ (2 * p ^ 2 - 1) / p ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) hp2]
    nlinarith [sq_nonneg (p - 1)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le) hτ₁.le

/-- **Example 3 (Non-Lipschitz)**: `powerCoupledSaddleOp p B` is not globally Lipschitz for any
`p > 1` and `B : V →L[ℝ] U` on any nontrivial Hilbert factor `U`. -/
theorem not_lipschitz_powerCoupledSaddleOp {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [Nontrivial U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {p : ℝ} (hp : 1 < p) (B : V →L[ℝ] U) :
    ¬ ∃ L : ℝ, ∀ x y : WithLp 2 (U × V),
      ‖powerCoupledSaddleOp p B x - powerCoupledSaddleOp p B y‖ ≤ L * ‖x - y‖ := by
  rintro ⟨L, hL⟩
  obtain ⟨w, hw⟩ := exists_ne (0 : U)
  set w₁ : U := ‖w‖⁻¹ • w
  have hw₁ : ‖w₁‖ = 1 := by simp [w₁, norm_smul, hw]
  set t : ℝ := (max (|L| + 1) 2) ^ (1 / (p - 1))
  have hm_pos : 0 < max (|L| + 1) 2 := lt_of_lt_of_le zero_lt_two (le_max_right _ _)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hm_pos _
  let x : WithLp 2 (U × V) := WithLp.toLp 2 (t • w₁, (0 : V))
  have hx_norm : ‖x - 0‖ = t := by
    have hsq : ‖x - 0‖ ^ 2 = t ^ 2 := by
      rw [sub_zero, WithLp.prod_norm_sq_eq_of_L2]
      simp [x, norm_smul, hw₁, Real.norm_of_nonneg ht_pos.le]
    exact (sq_eq_sq₀ (norm_nonneg _) ht_pos.le).mp hsq
  have h0 : powerCoupledSaddleOp p B 0 = 0 := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [powerCoupledSaddleOp, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  have hFx_ge : t ^ p ≤ ‖powerCoupledSaddleOp p B x - powerCoupledSaddleOp p B 0‖ := by
    rw [h0, sub_zero]
    have hfst : ‖(powerCoupledSaddleOp p B x).fst‖ = t ^ p := by
      have hx1 : (powerCoupledSaddleOp p B x).fst = t ^ (p - 1) • (t • w₁) := by
        simp [powerCoupledSaddleOp, x, norm_smul, hw₁, Real.norm_of_nonneg ht_pos.le]
      rw [hx1, smul_smul, norm_smul, hw₁, mul_one, Real.norm_of_nonneg (by positivity)]
      calc t ^ (p - 1) * t
          = t ^ (p - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = t ^ ((p - 1) + 1) := (Real.rpow_add ht_pos _ _).symm
        _ = t ^ p := by ring_nf
    have hsq : ‖(powerCoupledSaddleOp p B x).fst‖ ^ 2 ≤ ‖powerCoupledSaddleOp p B x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      linarith [sq_nonneg ‖(powerCoupledSaddleOp p B x).snd‖]
    rw [← hfst]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hb := hL x 0
  rw [hx_norm] at hb
  have htp_pow : t ^ (p - 1) = max (|L| + 1) 2 := by
    dsimp only [t]
    rw [← Real.rpow_mul hm_pos.le, one_div_mul_cancel (by linarith : p - 1 ≠ 0), Real.rpow_one]
  have ht_mul : t ^ p = max (|L| + 1) 2 * t := by
    calc t ^ p = t ^ (p - 1 + 1) := by ring_nf
      _ = t ^ (p - 1) * t ^ (1 : ℝ) := Real.rpow_add ht_pos (p - 1) 1
      _ = max (|L| + 1) 2 * t := by rw [Real.rpow_one, htp_pow]
  have hle : max (|L| + 1) 2 ≤ L := by
    have h1 := hFx_ge.trans hb
    rw [ht_mul] at h1
    exact (mul_le_mul_iff_of_pos_right ht_pos).mp h1
  linarith [le_max_left (|L| + 1) 2, le_abs_self L]

/-! ### Example 5: Bilinearly Coupled Min-Max Optimization -/

/-- Bounded product domain `{(w₁, w₂) | ‖w₁‖ ≤ R ∧ ‖w₂‖ ≤ R}` in Example 5. -/
def bilinearDomain {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]
    (R : ℝ) : Set (WithLp 2 (U × V)) :=
  {z | ‖z.fst‖ ≤ R ∧ ‖z.snd‖ ≤ R}

theorem bilinearDomain_def {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]
    (R : ℝ) : bilinearDomain (U := U) (V := V) R = {z | ‖z.fst‖ ≤ R ∧ ‖z.snd‖ ≤ R} := rfl

@[simp]
theorem mem_bilinearDomain_iff {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]
    {R : ℝ} {z : WithLp 2 (U × V)} :
    z ∈ bilinearDomain R ↔ ‖z.fst‖ ≤ R ∧ ‖z.snd‖ ≤ R := Iff.rfl

/-- Bilinearly coupled operator `F(w₁, w₂) = (gradF w₁ + B w₂, gradG w₂ - B† w₁)` on
`WithLp 2 (U × V)` when `gradF, gradG` are `(L₀, L₁)`-Lipschitz on `U, V`. -/
noncomputable def bilinearSaddleOp {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (gradF : U → U) (gradG : V → V) (B : V →L[ℝ] U) :
    WithLp 2 (U × V) → WithLp 2 (U × V) :=
  fun z ↦ WithLp.toLp 2 (gradF z.fst + B z.snd, gradG z.snd - B.adjoint z.fst)

theorem bilinearSaddleOp_def {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (gradF : U → U) (gradG : V → V) (B : V →L[ℝ] U) (z : WithLp 2 (U × V)) :
    bilinearSaddleOp gradF gradG B z =
      WithLp.toLp 2 (gradF z.fst + B z.snd, gradG z.snd - B.adjoint z.fst) :=
  rfl

private lemma continuous_of_l0L1_bound {W : Type*} [NormedAddCommGroup W]
    {L₀ L₁ : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) {g : W → W}
    (hg : ∀ w v : W, ‖g w - g v‖ ≤ (L₀ + L₁ * ‖g w‖) * ‖w - v‖) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  intro w
  rw [Metric.continuousAt_iff]
  intro ε hε
  set K : ℝ := L₀ + L₁ * ‖g w‖
  have hK : 0 ≤ K := add_nonneg hL₀ (mul_nonneg hL₁ (norm_nonneg _))
  refine ⟨ε / (K + 1), div_pos hε (by linarith), fun v hv ↦ ?_⟩
  have hbound : ‖g v - g w‖ ≤ K * dist v w := by
    rw [norm_sub_rev (g v), dist_eq_norm, norm_sub_rev v w]
    exact hg w v
  rw [dist_eq_norm]
  calc ‖g v - g w‖ ≤ K * dist v w := hbound
    _ ≤ (K + 1) * dist v w := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hv (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- **Example 5**: if `gradF, gradG` are `(L₀, L₁)`-Lipschitz on Hilbert spaces `U, V` and
`‖x.fst‖ ≤ R`, `‖x.snd‖ ≤ R`, then `bilinearSaddleOp gradF gradG B` satisfies
`‖F x - F y‖ ≤ (2 L₀ + (1 + 2 L₁ R) ‖M‖ + √2 L₁ ‖F x‖) ‖x - y‖`. -/
theorem bilinearSaddleOp_lip_bound {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {L₀ L₁ R : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hR : 0 ≤ R)
    {gradF : U → U} {gradG : V → V} (B : V →L[ℝ] U)
    (hgradF : ∀ w v : U, ‖gradF w - gradF v‖ ≤ (L₀ + L₁ * ‖gradF w‖) * ‖w - v‖)
    (hgradG : ∀ w v : V, ‖gradG w - gradG v‖ ≤ (L₀ + L₁ * ‖gradG w‖) * ‖w - v‖) :
    let M : WithLp 2 (U × V) →L[ℝ] WithLp 2 (U × V) := skewBlockCLM B
    ∀ x y : WithLp 2 (U × V), ‖x.fst‖ ≤ R → ‖x.snd‖ ≤ R →
      ‖bilinearSaddleOp gradF gradG B x - bilinearSaddleOp gradF gradG B y‖ ≤
        (2 * L₀ + (1 + 2 * L₁ * R) * ‖M‖ +
          Real.sqrt 2 * L₁ * ‖bilinearSaddleOp gradF gradG B x‖) * ‖x - y‖ := by
  intro M x y hx₁ hx₂
  let H : WithLp 2 (U × V) → WithLp 2 (U × V) :=
    fun z ↦ WithLp.toLp 2 (gradF z.fst, gradG z.snd)
  have hdec : ∀ z, bilinearSaddleOp gradF gradG B z = H z + M z := fun z ↦ by
    apply WithLp.ofLp_injective 2
    ext <;> simp [bilinearSaddleOp, H, M, sub_eq_add_neg]
  have hH_lip : ‖H x - H y‖ ≤ (2 * L₀ + Real.sqrt 2 * L₁ * ‖H x‖) * ‖x - y‖ := by
    have hsq : ‖H x - H y‖ ^ 2 ≤
        (2 * L₀ + Real.sqrt 2 * L₁ * ‖H x‖) ^ 2 * ‖x - y‖ ^ 2 := by
      have ha_nn : 0 ≤ L₀ + L₁ * ‖gradF x.fst‖ := add_nonneg hL₀ (mul_nonneg hL₁ (norm_nonneg _))
      have hb_nn : 0 ≤ L₀ + L₁ * ‖gradG x.snd‖ := add_nonneg hL₀ (mul_nonneg hL₁ (norm_nonneg _))
      have hH_sq : ‖H x - H y‖ ^ 2 =
          ‖gradF x.fst - gradF y.fst‖ ^ 2 + ‖gradG x.snd - gradG y.snd‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
      have h1 : ‖gradF x.fst - gradF y.fst‖ ^ 2 ≤
          (L₀ + L₁ * ‖gradF x.fst‖) ^ 2 * ‖x.fst - y.fst‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hgradF x.fst y.fst) 2 |>.trans_eq (mul_pow _ _ 2)
      have h2 : ‖gradG x.snd - gradG y.snd‖ ^ 2 ≤
          (L₀ + L₁ * ‖gradG x.snd‖) ^ 2 * ‖x.snd - y.snd‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hgradG x.snd y.snd) 2 |>.trans_eq (mul_pow _ _ 2)
      have hcs4 : (L₀ + L₁ * ‖gradF x.fst‖) ^ 2 * ‖x.fst - y.fst‖ ^ 2 +
          (L₀ + L₁ * ‖gradG x.snd‖) ^ 2 * ‖x.snd - y.snd‖ ^ 2 ≤
          ((L₀ + L₁ * ‖gradF x.fst‖) ^ 2 + (L₀ + L₁ * ‖gradG x.snd‖) ^ 2) *
            (‖x.fst - y.fst‖ ^ 2 + ‖x.snd - y.snd‖ ^ 2) := by
        have hpos1 : 0 ≤ (L₀ + L₁ * ‖gradF x.fst‖) ^ 2 * ‖x.snd - y.snd‖ ^ 2 := by positivity
        have hpos2 : 0 ≤ (L₀ + L₁ * ‖gradG x.snd‖) ^ 2 * ‖x.fst - y.fst‖ ^ 2 := by positivity
        linarith
      have hsum_sq : (L₀ + L₁ * ‖gradF x.fst‖) ^ 2 + (L₀ + L₁ * ‖gradG x.snd‖) ^ 2 ≤
          4 * L₀ ^ 2 + 2 * L₁ ^ 2 * ‖H x‖ ^ 2 := by
        have hHx_sq : ‖H x‖ ^ 2 = ‖gradF x.fst‖ ^ 2 + ‖gradG x.snd‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
        rw [hHx_sq]
        nlinarith [sq_nonneg (L₀ - L₁ * ‖gradF x.fst‖), sq_nonneg (L₀ - L₁ * ‖gradG x.snd‖)]
      have hrad : 4 * L₀ ^ 2 + 2 * L₁ ^ 2 * ‖H x‖ ^ 2 ≤
          (2 * L₀ + Real.sqrt 2 * L₁ * ‖H x‖) ^ 2 := by
        have hsq2 : (2 * L₀ + Real.sqrt 2 * L₁ * ‖H x‖) ^ 2 =
            4 * L₀ ^ 2 + 2 * L₁ ^ 2 * ‖H x‖ ^ 2 + 4 * L₀ * (Real.sqrt 2 * L₁ * ‖H x‖) := by
          ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
        rw [hsq2]
        have hcr : 0 ≤ 4 * L₀ * (Real.sqrt 2 * L₁ * ‖H x‖) := by positivity
        linarith
      have hxy_sq : ‖x - y‖ ^ 2 = ‖x.fst - y.fst‖ ^ 2 + ‖x.snd - y.snd‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
      calc ‖H x - H y‖ ^ 2
          ≤ (L₀ + L₁ * ‖gradF x.fst‖) ^ 2 * ‖x.fst - y.fst‖ ^ 2 +
              (L₀ + L₁ * ‖gradG x.snd‖) ^ 2 * ‖x.snd - y.snd‖ ^ 2 := by linarith
        _ ≤ ((L₀ + L₁ * ‖gradF x.fst‖) ^ 2 + (L₀ + L₁ * ‖gradG x.snd‖) ^ 2) * ‖x - y‖ ^ 2 := by
            rw [hxy_sq]; exact hcs4
        _ ≤ (4 * L₀ ^ 2 + 2 * L₁ ^ 2 * ‖H x‖ ^ 2) * ‖x - y‖ ^ 2 := by gcongr
        _ ≤ (2 * L₀ + Real.sqrt 2 * L₁ * ‖H x‖) ^ 2 * ‖x - y‖ ^ 2 := by gcongr
    rw [← mul_pow] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hx_norm : ‖x‖ ≤ Real.sqrt 2 * R := by
    have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 2 * R) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by norm_num)]
      have h1 : ‖x.fst‖ ^ 2 ≤ R ^ 2 := sq_le_sq₀ (norm_nonneg _) hR |>.mpr hx₁
      have h2 : ‖x.snd‖ ^ 2 ≤ R ^ 2 := sq_le_sq₀ (norm_nonneg _) hR |>.mpr hx₂
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hHx_le : ‖H x‖ ≤ ‖bilinearSaddleOp gradF gradG B x‖ + Real.sqrt 2 * R * ‖M‖ := by
    have h1 : H x = bilinearSaddleOp gradF gradG B x - M x := by rw [hdec]; abel
    calc ‖H x‖ = ‖bilinearSaddleOp gradF gradG B x - M x‖ := by rw [h1]
      _ ≤ ‖bilinearSaddleOp gradF gradG B x‖ + ‖M x‖ := norm_sub_le _ _
      _ ≤ ‖bilinearSaddleOp gradF gradG B x‖ + ‖M‖ * ‖x‖ := by
          gcongr; exact M.le_opNorm x
      _ ≤ ‖bilinearSaddleOp gradF gradG B x‖ + ‖M‖ * (Real.sqrt 2 * R) := by gcongr
      _ = ‖bilinearSaddleOp gradF gradG B x‖ + Real.sqrt 2 * R * ‖M‖ := by ring
  have hsq2 : Real.sqrt 2 * L₁ * (Real.sqrt 2 * R * ‖M‖) = 2 * L₁ * R * ‖M‖ := by
    calc Real.sqrt 2 * L₁ * (Real.sqrt 2 * R * ‖M‖)
        = (Real.sqrt 2 * Real.sqrt 2) * (L₁ * R * ‖M‖) := by ring
      _ = 2 * (L₁ * R * ‖M‖) := by rw [Real.mul_self_sqrt (by norm_num)]
      _ = 2 * L₁ * R * ‖M‖ := by ring
  calc ‖bilinearSaddleOp gradF gradG B x - bilinearSaddleOp gradF gradG B y‖
      = ‖(H x - H y) + (M x - M y)‖ := by rw [hdec x, hdec y]; abel_nf
    _ ≤ ‖H x - H y‖ + ‖M (x - y)‖ := by
        rw [← map_sub]; exact norm_add_le _ _
    _ ≤ (2 * L₀ + Real.sqrt 2 * L₁ * ‖H x‖) * ‖x - y‖ + ‖M‖ * ‖x - y‖ := by
        gcongr; exact M.le_opNorm (x - y)
    _ = (2 * L₀ + ‖M‖ + Real.sqrt 2 * L₁ * ‖H x‖) * ‖x - y‖ := by ring
    _ ≤ (2 * L₀ + ‖M‖ + Real.sqrt 2 * L₁ *
          (‖bilinearSaddleOp gradF gradG B x‖ + Real.sqrt 2 * R * ‖M‖)) * ‖x - y‖ := by
        gcongr
    _ = (2 * L₀ + (1 + 2 * L₁ * R) * ‖M‖ +
          Real.sqrt 2 * L₁ * ‖bilinearSaddleOp gradF gradG B x‖) * ‖x - y‖ := by
        rw [mul_add, ← add_assoc (2 * L₀ + ‖M‖), hsq2]
        ring

/-- **Example 5 (`IsAlphaSymL0L1On`)**: `bilinearSaddleOp gradF gradG B` is `1`-symmetric
`(2 L₀ + (1 + 2 L₁ R) ‖M‖, √2 L₁)`-Lipschitz on `bilinearDomain R`. -/
theorem isAlphaSymL0L1On_bilinearSaddleOp {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {L₀ L₁ R : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hR : 0 ≤ R)
    {gradF : U → U} {gradG : V → V} (B : V →L[ℝ] U)
    (hgradF : ∀ w v : U, ‖gradF w - gradF v‖ ≤ (L₀ + L₁ * ‖gradF w‖) * ‖w - v‖)
    (hgradG : ∀ w v : V, ‖gradG w - gradG v‖ ≤ (L₀ + L₁ * ‖gradG w‖) * ‖w - v‖) :
    let M : WithLp 2 (U × V) →L[ℝ] WithLp 2 (U × V) := skewBlockCLM B
    IsAlphaSymL0L1On 1
      (2 * L₀ + (1 + 2 * L₁ * R) * ‖M‖) (Real.sqrt 2 * L₁)
      (bilinearDomain R) (bilinearSaddleOp gradF gradG B) := by
  intro M
  have hcF : Continuous gradF := continuous_of_l0L1_bound hL₀ hL₁ hgradF
  have hcG : Continuous gradG := continuous_of_l0L1_bound hL₀ hL₁ hgradG
  let e : WithLp 2 (U × V) ≃L[ℝ] U × V := WithLp.prodContinuousLinearEquiv 2 ℝ U V
  have hF_cont : Continuous (bilinearSaddleOp gradF gradG B) := by
    have heq : bilinearSaddleOp gradF gradG B =
        e.symm ∘ (fun p : U × V ↦ (gradF p.1 + B p.2, gradG p.2 - B.adjoint p.1)) ∘ e := by
      funext z
      apply WithLp.ofLp_injective 2
      ext <;> simp [bilinearSaddleOp, e]
    rw [heq]
    exact e.symm.continuous.comp
      ((((hcF.comp continuous_fst).add (B.continuous.comp continuous_snd)).prodMk
        ((hcG.comp continuous_snd).sub (B.adjoint.continuous.comp continuous_fst))).comp
        e.continuous)
  refine ⟨zero_lt_one, le_rfl, by positivity, by positivity, fun x hx y hy ↦ ?_⟩
  have hcont_seg : ContinuousOn
      (fun θ : ℝ ↦ ‖bilinearSaddleOp gradF gradG B (θ • x + (1 - θ) • y)‖) (Icc 0 1) :=
    (hF_cont.comp ((continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const))).norm.continuousOn
  obtain ⟨θ₀, hθ₀_mem, hθ₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcont_seg
  refine ⟨θ₀, hθ₀_mem, fun θ hθ ↦ hθ₀_max hθ, ?_⟩
  rw [mem_bilinearDomain_iff] at hx
  have h1 := bilinearSaddleOp_lip_bound hL₀ hL₁ hR B hgradF hgradG x y hx.1 hx.2
  refine h1.trans ?_
  have hnorm_le : ‖bilinearSaddleOp gradF gradG B x‖ ≤
      ‖bilinearSaddleOp gradF gradG B (θ₀ • x + (1 - θ₀) • y)‖ := by
    simpa using hθ₀_max (right_mem_Icc.mpr zero_le_one)
  rw [Real.rpow_one]
  gcongr

/-! ### Example 6: $N$-Player Games -/

/-- Joint gradient operator `F(x) = (g₀ x, ..., g_{N-1} x)` of an `N`-player game on
`PiLp 2 W` where player `i` chooses `wᵢ : W i`. -/
def multiplayerGradOp {N : ℕ} {W : Fin N → Type*}
    (g : (i : Fin N) → PiLp 2 W → W i) (x : PiLp 2 W) : PiLp 2 W :=
  WithLp.toLp 2 fun i ↦ g i x

theorem multiplayerGradOp_def {N : ℕ} {W : Fin N → Type*}
    (g : (i : Fin N) → PiLp 2 W → W i) (x : PiLp 2 W) :
    multiplayerGradOp g x = WithLp.toLp 2 fun i ↦ g i x := rfl

@[simp]
theorem multiplayerGradOp_apply {N : ℕ} {W : Fin N → Type*}
    (g : (i : Fin N) → PiLp 2 W → W i) (x : PiLp 2 W) (i : Fin N) :
    (multiplayerGradOp g x).ofLp i = g i x := rfl

/-- **Example 6**: if each player's partial gradient `g i : PiLp 2 W → W i` satisfies
`‖g i x - g i y‖ ≤ (L₀ + L₁ * ‖g i x‖) * ‖x - y‖`, then the joint operator `F = multiplayerGradOp g`
satisfies `‖F x - F y‖ ≤ (√(2 N) L₀ + √2 L₁ ‖F x‖) * ‖x - y‖`. -/
theorem multiplayerGradOp_lip_bound {N : ℕ} {W : Fin N → Type*}
    [(i : Fin N) → NormedAddCommGroup (W i)]
    {L₀ L₁ : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (g : (i : Fin N) → PiLp 2 W → W i)
    (hg : ∀ i : Fin N, ∀ x y : PiLp 2 W, ‖g i x - g i y‖ ≤ (L₀ + L₁ * ‖g i x‖) * ‖x - y‖)
    (x y : PiLp 2 W) :
    ‖multiplayerGradOp g x - multiplayerGradOp g y‖ ≤
      (Real.sqrt (2 * N) * L₀ + Real.sqrt 2 * L₁ * ‖multiplayerGradOp g x‖) * ‖x - y‖ := by
  have hsq : ‖multiplayerGradOp g x - multiplayerGradOp g y‖ ^ 2 ≤
      ((Real.sqrt (2 * N) * L₀ + Real.sqrt 2 * L₁ * ‖multiplayerGradOp g x‖) * ‖x - y‖) ^ 2 := by
    have hdiff_sq : ‖multiplayerGradOp g x - multiplayerGradOp g y‖ ^ 2 =
        ∑ i : Fin N, ‖g i x - g i y‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [multiplayerGradOp_apply]
    have hFx_sq : ‖multiplayerGradOp g x‖ ^ 2 = ∑ i : Fin N, ‖g i x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [multiplayerGradOp_apply]
    have hterm : ∀ i : Fin N,
        ‖g i x - g i y‖ ^ 2 ≤ (2 * L₀ ^ 2 + 2 * L₁ ^ 2 * ‖g i x‖ ^ 2) * ‖x - y‖ ^ 2 := fun i ↦ by
      have h1 : ‖g i x - g i y‖ ^ 2 ≤ (L₀ + L₁ * ‖g i x‖) ^ 2 * ‖x - y‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) (hg i x y) 2).trans_eq (mul_pow _ _ 2)
      have h2 : (L₀ + L₁ * ‖g i x‖) ^ 2 ≤ 2 * L₀ ^ 2 + 2 * L₁ ^ 2 * ‖g i x‖ ^ 2 := by
        nlinarith [sq_nonneg (L₀ - L₁ * ‖g i x‖)]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    rw [← hdiff_sq, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← hFx_sq] at hsum
    have hrad : ((N : ℝ) * (2 * L₀ ^ 2) + 2 * L₁ ^ 2 * ‖multiplayerGradOp g x‖ ^ 2) ≤
        (Real.sqrt (2 * N) * L₀ + Real.sqrt 2 * L₁ * ‖multiplayerGradOp g x‖) ^ 2 := by
      have h1 : (Real.sqrt (2 * N) * L₀ + Real.sqrt 2 * L₁ * ‖multiplayerGradOp g x‖) ^ 2 =
          (2 * N) * L₀ ^ 2 + 2 * L₁ ^ 2 * ‖multiplayerGradOp g x‖ ^ 2 +
            2 * Real.sqrt (2 * N) * L₀ * (Real.sqrt 2 * L₁ * ‖multiplayerGradOp g x‖) := by
        ring_nf
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
        ring
      have hcross : 0 ≤
          2 * Real.sqrt (2 * N) * L₀ * (Real.sqrt 2 * L₁ * ‖multiplayerGradOp g x‖) := by
        positivity
      rw [h1]
      linarith
    calc ‖multiplayerGradOp g x - multiplayerGradOp g y‖ ^ 2
        ≤ ((N : ℝ) * (2 * L₀ ^ 2) + 2 * L₁ ^ 2 * ‖multiplayerGradOp g x‖ ^ 2) * ‖x - y‖ ^ 2 :=
          hsum
      _ ≤ (Real.sqrt (2 * N) * L₀ + Real.sqrt 2 * L₁ * ‖multiplayerGradOp g x‖) ^ 2 *
            ‖x - y‖ ^ 2 := by gcongr
      _ = ((Real.sqrt (2 * N) * L₀ + Real.sqrt 2 * L₁ * ‖multiplayerGradOp g x‖) *
            ‖x - y‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- **Example 6 (`1`-symmetric `(√(2N) L₀, √2 L₁)`-Lipschitz)**: derived directly from the
partial gradient bounds `‖g i x - g i y‖ ≤ (L₀ + L₁ ‖g i x‖) ‖x - y‖`. -/
theorem isAlphaSymL0L1_multiplayerGradOp {N : ℕ} {W : Fin N → Type*}
    [(i : Fin N) → NormedAddCommGroup (W i)] [(i : Fin N) → InnerProductSpace ℝ (W i)]
    {L₀ L₁ : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (g : (i : Fin N) → PiLp 2 W → W i)
    (hg : ∀ i : Fin N, ∀ x y : PiLp 2 W, ‖g i x - g i y‖ ≤ (L₀ + L₁ * ‖g i x‖) * ‖x - y‖) :
    IsAlphaSymL0L1 1 (Real.sqrt (2 * N) * L₀) (Real.sqrt 2 * L₁) (multiplayerGradOp g) := by
  have hcont : ∀ i : Fin N, Continuous (g i) := fun i ↦ by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff]
    intro ε hε
    set K : ℝ := L₀ + L₁ * ‖g i x‖
    have hK : 0 ≤ K := add_nonneg hL₀ (mul_nonneg hL₁ (norm_nonneg _))
    refine ⟨ε / (K + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
    have hbound : ‖g i y - g i x‖ ≤ K * dist y x := by
      rw [norm_sub_rev (g i y), dist_eq_norm, norm_sub_rev y x]
      exact hg i x y
    rw [dist_eq_norm]
    calc ‖g i y - g i x‖ ≤ K * dist y x := hbound
      _ ≤ (K + 1) * dist y x := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  refine ⟨zero_lt_one, le_rfl, by positivity, by positivity, fun x y ↦ ?_⟩
  have hcont_seg : ContinuousOn
      (fun θ : ℝ ↦ ‖multiplayerGradOp g (θ • x + (1 - θ) • y)‖) (Icc 0 1) := by
    refine ContinuousOn.norm ?_
    change ContinuousOn
      (fun θ : ℝ ↦ WithLp.toLp 2 (fun i ↦ g i (θ • x + (1 - θ) • y))) (Icc 0 1)
    exact (PiLp.continuous_toLp 2 W).continuousOn.comp
      (continuousOn_pi.mpr fun i ↦
        (hcont i).continuousOn.comp
          ((continuous_id.smul continuous_const).add
            ((continuous_const.sub continuous_id).smul continuous_const)).continuousOn
          (fun _ _ ↦ Set.mem_univ _))
      (fun _ _ ↦ Set.mem_univ _)
  obtain ⟨θ₀, hθ₀_mem, hθ₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcont_seg
  refine ⟨θ₀, hθ₀_mem, fun θ hθ ↦ hθ₀_max hθ, ?_⟩
  have h1 := multiplayerGradOp_lip_bound hL₀ hL₁ g hg x y
  refine h1.trans ?_
  have hnorm_le : ‖multiplayerGradOp g x‖ ≤
      ‖multiplayerGradOp g (θ₀ • x + (1 - θ₀) • y)‖ := by
    simpa using hθ₀_max (right_mem_Icc.mpr zero_le_one)
  rw [Real.rpow_one]
  gcongr

end ExamplesGames

end Papers.arxiv_2510_22421
