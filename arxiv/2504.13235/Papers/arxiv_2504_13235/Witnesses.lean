
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daipeng Xiao, Weijian Liu, Jun Liu, Yuntao
   Wu, Qinglei Du, Xiaoqiang Hua, "Bayesian Rao test for distributed target detection in
   interference and noise with limited training data", arXiv:2504.13235,
   https://arxiv.org/abs/2504.13235v1, DOI: https://doi.org/10.1007/s11432-024-4422-3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_13235.WaldEquivalence

import Mathlib.Tactic.NormNum

/-!
# Sample-Starved Non-Vacuity Witnesses and Source Discrepancy Counterexamples

Intended-domain non-vacuity witness in a genuinely sample-starved radar regime ($N = 3, L = 1 < N$,
rank-deficient $\mathbf{S}$, full-column-rank $[\mathbf{\Phi}, \mathbf{\Upsilon}] \in
\mathbb{C}^{3 \times (1 + 1)}$ with $K = 2$ range cells) verifying that all standing assumptions
of `arXiv:2504.13235v1` hold jointly and yield strictly positive Bayesian test statistics, together
with compiling $1 \times 1$ counterexamples documenting the two source discrepancies in `SCIS.tex`.

## Main declarations

* `Papers.arxiv_2504_13235.exists_sampleStarved_intended_domain_witness`: concrete
  $N = 3, L = 1 < N, p = 1, q = 1, K = 2$ witness satisfying $\mathbf{S} \succeq 0$ (singular,
  rank $1$), $\mathbf{\Sigma} \succ 0$, $\eta > 0$, injective $[\mathbf{\Phi}, \mathbf{\Upsilon}]$,
  $\hat{\mathbf{R}}_0 \succ 0$, $\hat{\mathbf{R}}_1 \succ 0$, $t_{\text{B-Rao-I}} > 0$,
  $t_{\text{B-2S-GLRT-I}} > 0$, and $t_{\text{B-Wald-I}} = (\eta + N + L + K) \,
  t_{\text{B-2S-GLRT-I}}$.
* `Papers.arxiv_2504_13235.exists_eq19_literal_counterexample`: $1 \times 1$ counterexample
  showing that the printed formula $\mathbf{\Phi}^H \mathbf{R}^{-1}[\mathbf{Z} - \mathbf{\Upsilon}
  (\mathbf{\Upsilon}^H \mathbf{R}^{-1}\mathbf{\Upsilon})^{-1}\mathbf{R}^{-1}\mathbf{Z}]$ in Eq. (19)
  (`SCIS.tex:569`, missing $\mathbf{\Upsilon}^H$) differs from
  $\mathbf{\Phi}^H \mathbf{R}^{-1}(\mathbf{Z} - \mathbf{\Upsilon}\hat{\mathbf{W}}(\mathbf{R}))$.
* `Papers.arxiv_2504_13235.exists_eq29_prefactor_counterexample`: $1 \times 1$ counterexample
  showing that $\mathbf{\Lambda}(\hat{\mathbf{R}}_0)$ carries prefactor $\alpha^{-1}$ rather
  than the printed $\alpha$ in Eqs. (29)–(29x) (`SCIS.tex:620–663`).

## Source correspondence

* `SCIS.tex`:
  - Section 1 & Section 2 ($L < N$ sample-starved regime, line 470):
    `exists_sampleStarved_intended_domain_witness`.
  - Section 3 Eq. (19) (line 569): `exists_eq19_literal_counterexample`.
  - Section 3 Eqs. (29) and (29x) (lines 620–663): `exists_eq29_prefactor_counterexample`.

## Formalization Notes

* Equation (19) (`SCIS.tex:569`): omits $\mathbf{\Upsilon}^H$ between
  $(\mathbf{\Upsilon}^H \mathbf{R}^{-1}\mathbf{\Upsilon})^{-1}$ and $\mathbf{R}^{-1}\mathbf{Z}$.
* Equations (29) and (29x) (`SCIS.tex:620–663`): prints prefactor $\alpha$ instead of
  $\alpha^{-1}$ on $\mathbf{\Lambda}(\hat{\mathbf{R}}_0)$.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace Papers.arxiv_2504_13235

section IntendedDomainWitness

private def witnessSampleVec : Matrix (Fin 3) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ if i = 0 then (1 : ℂ) else 0

private def witnessS : Matrix (Fin 3) (Fin 3) ℂ :=
  witnessSampleVec * witnessSampleVecᴴ

private def witnessScale : Matrix (Fin 3) (Fin 3) ℂ := 1

private def witnessΦ : Matrix (Fin 3) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ if i = 0 then (1 : ℂ) else 0

private def witnessΥ : Matrix (Fin 3) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ if i = 1 then (1 : ℂ) else 0

private def witnessZ : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun i _ ↦ if i = 0 then (1 : ℂ) else 0

private lemma witnessS_posSemidef : witnessS.PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose witnessSampleVec

private lemma witnessS_det_zero : witnessS.det = 0 := by
  have hrow : ∀ j : Fin 3, witnessS 1 j = 0 := by
    intro j
    simp [witnessS, witnessSampleVec, Matrix.mul_apply]
  exact Matrix.det_eq_zero_of_row_eq_zero (1 : Fin 3) hrow

private lemma witnessFromCols_injective :
    Function.Injective (Matrix.fromCols witnessΦ witnessΥ).mulVec := by
  intro u v huv
  have h0 := congrFun huv 0
  have h1 := congrFun huv 1
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr, witnessΦ, witnessΥ, Matrix.of_apply] at h0 h1
  norm_num at h0 h1
  ext x
  cases x with
  | inl a => fin_cases a; exact h0
  | inr b => fin_cases b; exact h1

private lemma witnessΥ_injective : Function.Injective witnessΥ.mulVec := by
  intro u v huv
  have h1 := congrFun huv 1
  simp only [witnessΥ, Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.of_apply] at h1
  norm_num at h1
  ext a; fin_cases a; exact h1

private lemma witnessM_posDef : (priorScaleMat witnessS witnessScale 4).PosDef :=
  priorScaleMat_posDef witnessS_posSemidef Matrix.PosDef.one (by norm_num)

private lemma witnessM_inv_eq :
    (priorScaleMat witnessS witnessScale 4)⁻¹ =
      Matrix.diagonal ![(5 : ℂ)⁻¹, (4 : ℂ)⁻¹, (4 : ℂ)⁻¹] := by
  apply Matrix.inv_eq_right_inv
  rw [priorScaleMat_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessS, witnessSampleVec, witnessScale, Matrix.mul_apply, Fin.sum_univ_three]
  norm_num

private lemma witness_ortho_whitened :
    let M := priorScaleMat witnessS witnessScale 4
    let Φbreve := posDefInvSqrt M * witnessΦ
    let Υbreve := posDefInvSqrt M * witnessΥ
    let Zbreve := posDefInvSqrt M * witnessZ
    Φbreveᴴ * Υbreve = 0 ∧ Υbreveᴴ * Φbreve = 0 ∧ Υbreveᴴ * Zbreve = 0 ∧
      Φbreveᴴ * Φbreve = Matrix.of (fun _ _ ↦ (5 : ℂ)⁻¹) ∧
      Φbreveᴴ * Zbreve = Matrix.of (fun _ _ ↦ (5 : ℂ)⁻¹) ∧
      Zbreveᴴ * Φbreve = Matrix.of (fun _ _ ↦ (5 : ℂ)⁻¹) ∧
      Zbreveᴴ * Zbreve = Matrix.of (fun _ _ ↦ (5 : ℂ)⁻¹) := by
  have hM := witnessM_posDef
  have hΦΥ0 : witnessΦᴴ * (priorScaleMat witnessS witnessScale 4)⁻¹ * witnessΥ = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp [witnessM_inv_eq, witnessΦ, witnessΥ, Matrix.mul_apply]
  have hΥΦ0 : witnessΥᴴ * (priorScaleMat witnessS witnessScale 4)⁻¹ * witnessΦ = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp [witnessM_inv_eq, witnessΦ, witnessΥ, Matrix.mul_apply]
  have hΥZ0 : witnessΥᴴ * (priorScaleMat witnessS witnessScale 4)⁻¹ * witnessZ = 0 := by
    ext i j; fin_cases i; fin_cases j <;>
      simp [witnessM_inv_eq, witnessΥ, witnessZ, Matrix.mul_apply]
  have hΦΦ0 : witnessΦᴴ * (priorScaleMat witnessS witnessScale 4)⁻¹ * witnessΦ =
      Matrix.of fun _ _ ↦ (5 : ℂ)⁻¹ := by
    ext i j; fin_cases i; fin_cases j
    simp [witnessM_inv_eq, witnessΦ, Matrix.mul_apply]
  have hΦZ0 : witnessΦᴴ * (priorScaleMat witnessS witnessScale 4)⁻¹ * witnessZ =
      Matrix.of fun _ _ ↦ (5 : ℂ)⁻¹ := by
    ext i j; fin_cases i; fin_cases j <;>
      simp [witnessM_inv_eq, witnessΦ, witnessZ, Matrix.mul_apply]
  have hZΦ0 : witnessZᴴ * (priorScaleMat witnessS witnessScale 4)⁻¹ * witnessΦ =
      Matrix.of fun _ _ ↦ (5 : ℂ)⁻¹ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessM_inv_eq, witnessΦ, witnessZ, Matrix.mul_apply]
  have hZZ0 : witnessZᴴ * (priorScaleMat witnessS witnessScale 4)⁻¹ * witnessZ =
      Matrix.of fun _ _ ↦ (5 : ℂ)⁻¹ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessM_inv_eq, witnessZ, Matrix.mul_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [conjTranspose_posDefInvSqrt_mul hM]
  · exact hΦΥ0
  · exact hΥΦ0
  · exact hΥZ0
  · exact hΦΦ0
  · exact hΦZ0
  · exact hZΦ0
  · exact hZZ0

private lemma witness_proj_eval :
    let M := priorScaleMat witnessS witnessScale 4
    let Φbreve := posDefInvSqrt M * witnessΦ
    let Υbreve := posDefInvSqrt M * witnessΥ
    let Zbreve := posDefInvSqrt M * witnessZ
    let Q := orthoProjPerp Υbreve
    Φbreveᴴ * Q * Φbreve = Matrix.of (fun _ _ ↦ (5 : ℂ)⁻¹) ∧
      Φbreveᴴ * Q * Zbreve = Matrix.of (fun _ _ ↦ (5 : ℂ)⁻¹) ∧
      Zbreveᴴ * Q * Φbreve = Matrix.of (fun _ _ ↦ (5 : ℂ)⁻¹) ∧
      Zbreveᴴ * Q * Zbreve = Matrix.of (fun _ _ ↦ (5 : ℂ)⁻¹) := by
  rcases witness_ortho_whitened with ⟨hΦΥ, hΥΦ, hΥZ, hΦΦ, hΦZ, hZΦ, hZZ⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      (posDefInvSqrt (priorScaleMat witnessS witnessScale 4) * witnessΦ)ᴴ *
          orthoProjPerp (posDefInvSqrt (priorScaleMat witnessS witnessScale 4) * witnessΥ) *
          (posDefInvSqrt (priorScaleMat witnessS witnessScale 4) * witnessΦ)
        = (posDefInvSqrt (priorScaleMat witnessS witnessScale 4) * witnessΦ)ᴴ *
            (posDefInvSqrt (priorScaleMat witnessS witnessScale 4) * witnessΦ) -
            ((posDefInvSqrt (priorScaleMat witnessS witnessScale 4) * witnessΦ)ᴴ *
              (posDefInvSqrt (priorScaleMat witnessS witnessScale 4) * witnessΥ)) *
            (((posDefInvSqrt (priorScaleMat witnessS witnessScale 4) * witnessΥ)ᴴ *
              (posDefInvSqrt (priorScaleMat witnessS witnessScale 4) * witnessΥ))⁻¹ *
              ((posDefInvSqrt (priorScaleMat witnessS witnessScale 4) * witnessΥ)ᴴ *
                (posDefInvSqrt (priorScaleMat witnessS witnessScale 4) * witnessΦ))) := by
          rw [orthoProjPerp_def, orthoProj_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = Matrix.of (fun _ _ ↦ (5 : ℂ)⁻¹) := by
          rw [hΦΥ, Matrix.zero_mul, sub_zero]
          exact hΦΦ
  · calc
      (posDefInvSqrt (priorScaleMat witnessS witnessScale 4) * witnessΦ)ᴴ *
          orthoProjPerp (posDefInvSqrt (priorScaleMat witnessS witnessScale 4) * witnessΥ) *
          (posDefInvSqrt (priorScaleMat witnessS witnessScale 4) * witnessZ)
        = (posDefInvSqrt (priorScaleMat witnessS witnessScale 4) * witnessΦ)ᴴ *
            (posDefInvSqrt (priorScaleMat witnessS witnessScale 4) * witnessZ) -
            ((posDefInvSqrt (priorScaleMat witnessS witnessScale 4) * witnessΦ)ᴴ *
              (posDefInvSqrt (priorScaleMat witnessS witnessScale 4) * witnessΥ)) *
            (((posDefInvSqrt (priorScaleMat witnessS witnessScale 4) * witnessΥ)ᴴ *
              (posDefInvSqrt (priorScaleMat witnessS witnessScale 4) * witnessΥ))⁻¹ *
              ((posDefInvSqrt (priorScaleMat witnessS witnessScale 4) * witnessΥ)ᴴ *
                (posDefInvSqrt (priorScaleMat witnessS witnessScale 4) * witnessZ))) := by
          rw [orthoProjPerp_def, orthoProj_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = Matrix.of (fun _ _ ↦ (5 : ℂ)⁻¹) := by
          rw [hΦΥ, Matrix.zero_mul, sub_zero]
          exact hΦZ
  · rw [orthoProjPerp_def, orthoProj_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc, hΥΦ, Matrix.mul_zero, sub_zero]
    exact hZΦ
  · rw [orthoProjPerp_def, orthoProj_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc, hΥZ, Matrix.mul_zero, sub_zero]
    exact hZZ

private lemma witness_delta_covMapH0 :
    deltaMat (covMapH0 witnessS witnessScale 4 1 witnessΥ witnessZ)
      witnessΦ witnessΥ witnessZ =
      Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (10 / 7 : ℂ) := by
  have hScale : witnessScale.PosDef := Matrix.PosDef.one
  have hΔ := deltaMat_covMapH0 witnessS_posSemidef hScale (by norm_num : (0 : ℝ) < 4) 1
    witnessΥ_injective witnessΦ witnessZ
  dsimp only at hΔ
  rcases witness_proj_eval with ⟨_, hΦQZ, _, hZQZ⟩
  have hK_eq : (1 + (posDefInvSqrt (priorScaleMat witnessS witnessScale 4) * witnessZ)ᴴ *
      orthoProjPerp (posDefInvSqrt (priorScaleMat witnessS witnessScale 4) * witnessΥ) *
      (posDefInvSqrt (priorScaleMat witnessS witnessScale 4) * witnessZ))⁻¹ =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (6 / 7 : ℂ) else (-1 / 7 : ℂ) := by
    rw [hZQZ]
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> norm_num
  rw [hΔ, hΦQZ, hK_eq]
  ext i j
  fin_cases i; fin_cases j <;> simp [Matrix.mul_apply] <;> norm_num

private lemma witness_lambda_covMapH0_pos :
    ∃ c : ℝ, 0 < c ∧
      lambdaMat (covMapH0 witnessS witnessScale 4 1 witnessΥ witnessZ)
        witnessΦ witnessΥ =
        Matrix.of fun _ _ ↦ (c : ℂ) := by
  have hScale : witnessScale.PosDef := Matrix.PosDef.one
  have hΛ := lambdaMat_covMapH0 witnessS_posSemidef hScale (by norm_num : (0 : ℝ) < 4) 1
    witnessΥ_injective witnessΦ witnessZ
  dsimp only at hΛ
  rcases witness_proj_eval with ⟨hΦQΦ, hΦQZ, hZQΦ, hZQZ⟩
  let M := priorScaleMat witnessS witnessScale 4
  let Φbreve := posDefInvSqrt M * witnessΦ
  let Υbreve := posDefInvSqrt M * witnessΥ
  let Zbreve := posDefInvSqrt M * witnessZ
  let Q := orthoProjPerp Υbreve
  have hK_eq : (1 + Zbreveᴴ * Q * Zbreve)⁻¹ =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (6 / 7 : ℂ) else (-1 / 7 : ℂ) := by
    rw [hZQZ]
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> norm_num
  have hschur : Φbreveᴴ * Q * Φbreve -
      Φbreveᴴ * Q * Zbreve * (1 + Zbreveᴴ * Q * Zbreve)⁻¹ * Zbreveᴴ * Q * Φbreve =
      Matrix.of fun _ _ ↦ (7 : ℂ)⁻¹ := by
    rw [hK_eq]
    calc
      Φbreveᴴ * Q * Φbreve -
          Φbreveᴴ * Q * Zbreve * (Matrix.of fun i j : Fin 2 ↦ if i = j then (6 / 7 : ℂ)
            else (-1 / 7 : ℂ)) * Zbreveᴴ * Q * Φbreve
        = Φbreveᴴ * Q * Φbreve -
            (Φbreveᴴ * Q * Zbreve) * (Matrix.of fun i j : Fin 2 ↦ if i = j then (6 / 7 : ℂ)
              else (-1 / 7 : ℂ)) * (Zbreveᴴ * Q * Φbreve) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.of fun _ _ ↦ (7 : ℂ)⁻¹ := by
          rw [hΦQΦ, hΦQZ, hZQΦ]
          ext i j; fin_cases i; fin_cases j
          simp [Matrix.mul_apply]
          norm_num
  have hschur_inv : (Matrix.of fun (_ _ : Fin 1) ↦ (7 : ℂ)⁻¹)⁻¹ =
      Matrix.of fun _ _ ↦ (7 : ℂ) := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  refine ⟨7 / 10, by norm_num, ?_⟩
  rw [hΛ]
  have hα : ((4 + (3 : ℕ) + (1 : ℕ) + (2 : ℕ) : ℝ) : ℂ) = (10 : ℂ) := by norm_num
  rw [hα, hschur, hschur_inv]
  ext i j; fin_cases i; fin_cases j; simp; norm_num

private lemma witness_bTwoStepGlrtI_eq :
    bTwoStepGlrtI witnessS witnessScale 4 witnessΦ witnessΥ witnessZ = (2 / 5 : ℂ) := by
  rcases witness_proj_eval with ⟨hΦQΦ, hΦQZ, hZQΦ, _⟩
  let M := priorScaleMat witnessS witnessScale 4
  let Φbreve := posDefInvSqrt M * witnessΦ
  let Υbreve := posDefInvSqrt M * witnessΥ
  let Zbreve := posDefInvSqrt M * witnessZ
  let Q := orthoProjPerp Υbreve
  have hGinv : (Φbreveᴴ * Q * Φbreve)⁻¹ = Matrix.of fun _ _ ↦ (5 : ℂ) := by
    rw [hΦQΦ]
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  rw [bTwoStepGlrtI_def, condRaoGivenR_def]
  change (Zbreveᴴ * Q * Φbreve * (Φbreveᴴ * Q * Φbreve)⁻¹ * Φbreveᴴ * Q * Zbreve).trace = 2 / 5
  have hprod : Zbreveᴴ * Q * Φbreve * (Φbreveᴴ * Q * Φbreve)⁻¹ * Φbreveᴴ * Q * Zbreve =
      (Zbreveᴴ * Q * Φbreve) * (Φbreveᴴ * Q * Φbreve)⁻¹ * (Φbreveᴴ * Q * Zbreve) := by
    simp only [Matrix.mul_assoc]
  rw [hprod]
  change ((Zbreveᴴ * Q * Φbreve) * (Φbreveᴴ * Q * Φbreve)⁻¹ * (Φbreveᴴ * Q * Zbreve)).trace =
    2 / 5
  rw [hGinv, hZQΦ, hΦQZ]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_one, Matrix.of_apply]
  norm_num

/-- **Sample-starved intended-domain non-vacuity witness** ($N = 3, L = 1 < N, p = 1, q = 1,
K = 2, \eta = 4$): the sample covariance matrix $\mathbf{S}$ is singular (`det S = 0`) because
$L < N$, yet $\mathbf{S} \succeq 0$, $\mathbf{\Sigma} = \mathbf{I}_3 \succ 0$, $\eta > 0$,
$[\mathbf{\Phi}, \mathbf{\Upsilon}]$ has full column rank, both MAP covariance estimates
$\hat{\mathbf{R}}_0$ and $\hat{\mathbf{R}}_1$ are positive definite, `bRaoI` and
`bTwoStepGlrtI` have vanishing imaginary part and strictly positive real part, and
`bayesianWaldTest = (η + N + L + K) * bTwoStepGlrtI`. -/
theorem exists_sampleStarved_intended_domain_witness :
    ∃ (S scaleMat : Matrix (Fin 3) (Fin 3) ℂ) (η : ℝ) (L : ℕ)
      (Φ : Matrix (Fin 3) (Fin 1) ℂ) (Υ : Matrix (Fin 3) (Fin 1) ℂ)
      (Z : Matrix (Fin 3) (Fin 2) ℂ),
      L < 3 ∧ S.PosSemidef ∧ S.det = 0 ∧ scaleMat.PosDef ∧ 0 < η ∧
      Function.Injective (Matrix.fromCols Φ Υ).mulVec ∧
      (covMapH0 S scaleMat η L Υ Z).PosDef ∧
      (covMapH1 S scaleMat η L Φ Υ Z).PosDef ∧
      (bRaoI S scaleMat η Φ Υ Z).im = 0 ∧
      0 < (bRaoI S scaleMat η Φ Υ Z).re ∧
      (bTwoStepGlrtI S scaleMat η Φ Υ Z).im = 0 ∧
      0 < (bTwoStepGlrtI S scaleMat η Φ Υ Z).re ∧
      bayesianWaldTest S scaleMat η L Φ Υ Z =
        ((η + (3 : ℝ) + (1 : ℝ) + (2 : ℝ) : ℝ) : ℂ) *
          bTwoStepGlrtI S scaleMat η Φ Υ Z := by
  have hScale : witnessScale.PosDef := Matrix.PosDef.one
  refine ⟨witnessS, witnessScale, 4, 1, witnessΦ, witnessΥ, witnessZ,
    by decide, witnessS_posSemidef, witnessS_det_zero, hScale, by norm_num,
    witnessFromCols_injective,
    covMapH0_posDef witnessS_posSemidef hScale (by norm_num) 1 witnessΥ witnessZ,
    covMapH1_posDef witnessS_posSemidef hScale (by norm_num) 1 witnessΦ witnessΥ witnessZ,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact (bRaoI_im_eq_zero_and_re_nonneg witnessS_posSemidef hScale (by norm_num)
      witnessFromCols_injective witnessZ).1
  · rcases witness_lambda_covMapH0_pos with ⟨c, hc, hΛ⟩
    have htr := trace_delta_lambda_covMapH0_eq witnessS_posSemidef hScale
      (by norm_num : (0 : ℝ) < 4) 1 witnessFromCols_injective witnessZ
    dsimp only at htr
    rw [witness_delta_covMapH0, hΛ] at htr
    have hval : ((Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (10 / 7 : ℂ))ᴴ *
        (Matrix.of fun _ _ ↦ (c : ℂ)) *
        (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (10 / 7 : ℂ))).trace =
        ((2 * (10 / 7) * c * (10 / 7) : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.conjTranspose_apply,
        Matrix.of_apply]
      push_cast
      norm_num
      ring
    rw [hval] at htr
    have hα : ((4 + (3 : ℕ) + (1 : ℕ) + (2 : ℕ) : ℝ) : ℂ) = (10 : ℂ) := by norm_num
    rw [hα] at htr
    have hre := congrArg Complex.re htr.symm
    have him : (bRaoI witnessS witnessScale 4 witnessΦ witnessΥ witnessZ).im = 0 :=
      (bRaoI_im_eq_zero_and_re_nonneg witnessS_posSemidef hScale (by norm_num)
        witnessFromCols_injective witnessZ).1
    simp only [Complex.mul_re, Complex.ofReal_re, him, mul_zero, sub_zero] at hre
    have hre10 : (10 : ℂ).re = 10 := by norm_num
    rw [hre10] at hre
    have hpos : 0 < (bRaoI witnessS witnessScale 4 witnessΦ witnessΥ witnessZ).re := by
      nlinarith
    exact hpos
  · rw [witness_bTwoStepGlrtI_eq]; simp
  · rw [witness_bTwoStepGlrtI_eq]; norm_num
  · have hwald := bayesianWaldTest_eq_smul_bTwoStepGlrtI witnessS_posSemidef
      hScale (by norm_num : (0 : ℝ) < 4) 1 witnessFromCols_injective witnessZ
    simpa [Nat.cast_ofNat] using hwald

end IntendedDomainWitness

section ErrataCounterexamples

/-- **Counterexample to the literal Eq. (19) formula (`SCIS.tex:569`)**:
Eq. (19) omits $\mathbf{\Upsilon}^H$ between
$(\mathbf{\Upsilon}^H \mathbf{R}^{-1}\mathbf{\Upsilon})^{-1}$ and $\mathbf{R}^{-1}\mathbf{Z}$.
The matrix product $(\mathbf{\Upsilon}^H \mathbf{R}^{-1}\mathbf{\Upsilon})^{-1}
\mathbf{R}^{-1}\mathbf{Z}$ is only dimensionally defined when $q = N$, and even in the valid
$N = p = q = K = 1$ positive-definite instance $\mathbf{R} = [2], \mathbf{\Phi} = [1],
\mathbf{\Upsilon} = [2], \mathbf{Z} = [1]$, the literal printed expression evaluates to $1/4$,
whereas $\mathbf{\Phi}^H \mathbf{R}^{-1}(\mathbf{Z} - \mathbf{\Upsilon}
\hat{\mathbf{W}}(\mathbf{R})) = 0$. -/
theorem exists_eq19_literal_counterexample :
    ∃ (R : Matrix (Fin 1) (Fin 1) ℂ) (Φ Υ Z : Matrix (Fin 1) (Fin 1) ℂ),
      R.PosDef ∧ Function.Injective Φ.mulVec ∧ Function.Injective Υ.mulVec ∧
      let deltaLiteral := Φᴴ * R⁻¹ * (Z - Υ * (Υᴴ * R⁻¹ * Υ)⁻¹ * R⁻¹ * Z)
      deltaLiteral ≠ deltaMat R Φ Υ Z := by
  let R : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (2 : ℂ)
  let Φ : Matrix (Fin 1) (Fin 1) ℂ := 1
  let Υ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (2 : ℂ)
  let Z : Matrix (Fin 1) (Fin 1) ℂ := 1
  have hR_pos : R.PosDef := by
    have hdiag : R = Matrix.diagonal ![(2 : ℂ)] := by
      ext i j; fin_cases i; fin_cases j; simp [R]
    rw [hdiag, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i; norm_num
  have hΦ_inj : Function.Injective Φ.mulVec := by
    intro u v huv
    ext i; fin_cases i
    simpa [Φ, Matrix.one_mulVec] using congrFun huv 0
  have hΥ_inj : Function.Injective Υ.mulVec := by
    intro u v huv
    have h0 := congrFun huv 0
    simp only [Υ, Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.of_apply] at h0
    ext i; fin_cases i
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h0
  have hR_inv : R⁻¹ = Matrix.of fun _ _ ↦ (2 : ℂ)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j; simp [R, Matrix.mul_apply]
  have hΥRΥ : (Υᴴ * R⁻¹ * Υ)⁻¹ = Matrix.of fun _ _ ↦ (2 : ℂ)⁻¹ := by
    have h1 : Υᴴ * R⁻¹ * Υ = Matrix.of fun _ _ ↦ (2 : ℂ) := by
      ext i j; fin_cases i; fin_cases j; simp [Υ, hR_inv, Matrix.mul_apply]
    rw [h1]
    exact hR_inv
  refine ⟨R, Φ, Υ, Z, hR_pos, hΦ_inj, hΥ_inj, ?_⟩
  dsimp only
  intro heq
  have hval := congrFun (congrFun heq 0) 0
  have hLHS : (Φᴴ * R⁻¹ * (Z - Υ * (Υᴴ * R⁻¹ * Υ)⁻¹ * R⁻¹ * Z)) 0 0 = (1 / 4 : ℂ) := by
    rw [hΥRΥ, hR_inv]
    simp [Φ, Υ, Z, Matrix.mul_apply]
    norm_num
  have hRHS : (deltaMat R Φ Υ Z) 0 0 = (0 : ℂ) := by
    rw [deltaMat_def, hΥRΥ, hR_inv]
    simp [Φ, Υ, Z, Matrix.mul_apply]
  rw [hLHS, hRHS] at hval
  norm_num at hval

/-- **Counterexample to the scalar prefactor $\alpha$ in Eqs. (29)–(29x) (`SCIS.tex:620–663`)**:
For genuine positive-definite prior parameters $N = 2, p = 1, q = 1, K = 1, L = 1, \eta = 2$
($\alpha = \eta + N + L + K = 6$) with rank-deficient sample covariance $\mathbf{S} = 0 \succeq 0$,
$\mathbf{\Sigma} = \mathbf{I}_2 \succ 0$, and full-column-rank $[\mathbf{\Phi}, \mathbf{\Upsilon}] =
\mathbf{I}_2$, $\mathbf{\Lambda}(\hat{\mathbf{R}}_0) = [\frac{1}{2}]$, matching
$\alpha^{-1} [\breve{\mathbf{\Phi}}^H \mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}
\breve{\mathbf{\Phi}} - \dots]^{-1}$ (`6⁻¹ * 3 = 1/2`) and differing from the literal
$\alpha$-prefactored expression (`6 * 3 = 18`). -/
theorem exists_eq29_prefactor_counterexample :
    ∃ (S scaleMat : Matrix (Fin 2) (Fin 2) ℂ) (η : ℝ) (L : ℕ)
      (Φ : Matrix (Fin 2) (Fin 1) ℂ) (Υ : Matrix (Fin 2) (Fin 1) ℂ)
      (Z : Matrix (Fin 2) (Fin 1) ℂ),
      S.PosSemidef ∧ scaleMat.PosDef ∧ 0 < η ∧
      Function.Injective (Matrix.fromCols Φ Υ).mulVec ∧
      let M := priorScaleMat S scaleMat η
      let Φbreve := posDefInvSqrt M * Φ
      let Υbreve := posDefInvSqrt M * Υ
      let Zbreve := posDefInvSqrt M * Z
      let Q := orthoProjPerp Υbreve
      let α : ℂ := ((η + (2 : ℝ) + (L : ℝ) + (1 : ℝ) : ℝ) : ℂ)
      let lambdaLiteral := α • (Φbreveᴴ * Q * Φbreve -
        Φbreveᴴ * Q * Zbreve * (1 + Zbreveᴴ * Q * Zbreve)⁻¹ * Zbreveᴴ * Q * Φbreve)⁻¹
      lambdaLiteral ≠ lambdaMat (covMapH0 S scaleMat η L Υ Z) Φ Υ := by
  let S : Matrix (Fin 2) (Fin 2) ℂ := 0
  let scaleMat : Matrix (Fin 2) (Fin 2) ℂ := 1
  let Φ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℂ) else 0
  let Υ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 1 then (1 : ℂ) else 0
  let Z : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℂ) else 0
  have hS : S.PosSemidef := Matrix.PosSemidef.zero
  have hScale : scaleMat.PosDef := Matrix.PosDef.one
  have hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec := by
    intro u v huv
    have h0 := congrFun huv 0
    have h1 := congrFun huv 1
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Φ, Υ, Matrix.of_apply] at h0 h1
    norm_num at h0 h1
    ext x
    cases x with
    | inl a => fin_cases a; exact h0
    | inr b => fin_cases b; exact h1
  have hΥ : Function.Injective Υ.mulVec := by
    intro u v huv
    have h1 := congrFun huv 1
    simp only [Υ, Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.of_apply] at h1
    norm_num at h1
    ext a; fin_cases a; exact h1
  refine ⟨S, scaleMat, 2, 1, Φ, Υ, Z, hS, hScale, by norm_num, hB, ?_⟩
  have hΛ := lambdaMat_covMapH0 hS hScale (by norm_num : (0 : ℝ) < 2) 1 hΥ Φ Z
  dsimp only at hΛ
  set M := priorScaleMat S scaleMat 2
  have hM : M.PosDef := priorScaleMat_posDef hS hScale (by norm_num)
  have hM_eq : M = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [show M = priorScaleMat S scaleMat 2 from rfl, priorScaleMat_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, scaleMat]
  have hM_inv : M⁻¹ = (2 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hM_eq]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
    norm_num
  let Φbreve := posDefInvSqrt M * Φ
  let Υbreve := posDefInvSqrt M * Υ
  let Zbreve := posDefInvSqrt M * Z
  let Q := orthoProjPerp Υbreve
  have hΦΥ : Φbreveᴴ * Υbreve = 0 := by
    rw [conjTranspose_posDefInvSqrt_mul hM Φ Υ, hM_inv, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one]
    ext i j; fin_cases i; fin_cases j; simp [Φ, Υ, Matrix.mul_apply]
  have hΦ_inv_Φ : Φᴴ * M⁻¹ * Φ = Matrix.of fun _ _ ↦ (2 : ℂ)⁻¹ := by
    rw [hM_inv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    ext i j; fin_cases i; fin_cases j; simp [Φ, Matrix.mul_apply]
  have hΦQΦ : Φbreveᴴ * Q * Φbreve = Matrix.of fun _ _ ↦ (2 : ℂ)⁻¹ := by
    calc
      Φbreveᴴ * Q * Φbreve
        = Φbreveᴴ * Φbreve - (Φbreveᴴ * Υbreve) * ((Υbreveᴴ * Υbreve)⁻¹ * (Υbreveᴴ * Φbreve)) := by
          dsimp only [Q]
          rw [orthoProjPerp_def, orthoProj_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = Matrix.of fun _ _ ↦ (2 : ℂ)⁻¹ := by
          rw [hΦΥ, Matrix.zero_mul, sub_zero, conjTranspose_posDefInvSqrt_mul hM Φ Φ, hΦ_inv_Φ]
  have hK : (1 + Zbreveᴴ * Q * Zbreve)⁻¹ = Matrix.of fun _ _ ↦ (2 / 3 : ℂ) := by
    change (1 + Φbreveᴴ * Q * Φbreve)⁻¹ = _
    rw [hΦQΦ]
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; norm_num
  have hschur : Φbreveᴴ * Q * Φbreve -
      Φbreveᴴ * Q * Zbreve * (1 + Zbreveᴴ * Q * Zbreve)⁻¹ * Zbreveᴴ * Q * Φbreve =
      Matrix.of fun _ _ ↦ (3 : ℂ)⁻¹ := by
    rw [hK]
    calc
      Φbreveᴴ * Q * Φbreve -
          Φbreveᴴ * Q * Zbreve * (Matrix.of fun _ _ ↦ (2 / 3 : ℂ)) * Zbreveᴴ * Q * Φbreve
        = Φbreveᴴ * Q * Φbreve -
            (Φbreveᴴ * Q * Φbreve) * (Matrix.of fun _ _ ↦ (2 / 3 : ℂ)) *
              (Φbreveᴴ * Q * Φbreve) := by
          change Φbreveᴴ * Q * Φbreve -
              Φbreveᴴ * Q * Φbreve * (Matrix.of fun _ _ ↦ (2 / 3 : ℂ)) * Φbreveᴴ * Q * Φbreve =
            Φbreveᴴ * Q * Φbreve -
              (Φbreveᴴ * Q * Φbreve) * (Matrix.of fun _ _ ↦ (2 / 3 : ℂ)) *
                (Φbreveᴴ * Q * Φbreve)
          simp only [Matrix.mul_assoc]
      _ = Matrix.of fun _ _ ↦ (3 : ℂ)⁻¹ := by
          rw [hΦQΦ]
          ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; norm_num
  have hschur_inv : (Matrix.of fun (_ _ : Fin 1) ↦ (3 : ℂ)⁻¹)⁻¹ =
      Matrix.of fun _ _ ↦ (3 : ℂ) := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  dsimp only
  intro heq
  rw [hΛ] at heq
  have h0 := congrFun (congrFun heq 0) 0
  have hα6 : ((2 + (2 : ℝ) + ((1 : ℕ) : ℝ) + (1 : ℝ) : ℝ) : ℂ) = (6 : ℂ) := by norm_num
  have hα6' : ((2 + ((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) : ℝ) : ℂ) = (6 : ℂ) := by
    norm_num
  rw [hα6, hα6'] at h0
  rw [hschur, hschur_inv] at h0
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at h0
  norm_num at h0

end ErrataCounterexamples

end Papers.arxiv_2504_13235
