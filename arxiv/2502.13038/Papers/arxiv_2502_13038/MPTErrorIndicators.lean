module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. D. Ledger, W. R. B. Lionheart, J. Elgy,
   "How far are two symmetric matrices from commuting? With an application to object
   characterisation and identification in metal detection", arXiv:2502.13038,
   https://arxiv.org/abs/2502.13038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13038.MPTRegularizationErrors
public import Papers.arxiv_2502_13038.RotationMetrics

import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Regularization Rate Estimates for MPT Tensors and Commutators

This module completes the Section 5.2 rate estimates of P. D. Ledger, W. R. B. Lionheart, and
J. Elgy, *"How far are two symmetric matrices from commuting? With an application to object
characterisation and identification in metal detection"* (`arXiv:2502.13038v1`), under standard
Lean axioms.

## Main declarations

* **Section 5.2 rate estimates (`\label{lemma:errorduetoreg}`, eqs. 28a–28c)**:
  - `Papers.arxiv_2502_13038.abs_mptN0Matrix_sub_three_term_le`,
    `Papers.arxiv_2502_13038.abs_mptRMatrix_sub_three_term_le`,
    `Papers.arxiv_2502_13038.abs_mptIMatrix_sub_five_term_le`: three-term and five-term
    Cauchy–Schwarz expansions of the MPT regularization tensor differences.
  - `Papers.arxiv_2502_13038.lemma_5_3_mptN0_rate_le`,
    `Papers.arxiv_2502_13038.lemma_5_3_mptR_rate_le`,
    `Papers.arxiv_2502_13038.lemma_5_3_mptI_rate_le`,
    `Papers.arxiv_2502_13038.lemma_5_3_mptI_reg_rate_le`: explicit $\varepsilon, \nu$ rate
    bounds matching Lemma 5.3 eqs. (28a)–(28c) for both shared and regularized magnetostatic
    background fields.
* **Section 5.2 four-term commutator bounds & eqs. (29)–(31)**:
  - `Papers.arxiv_2502_13038.frobenius_matrixCommutator_sub_four_term_le`,
    `Papers.arxiv_2502_13038.frobenius_mptCommZ_sub_four_term_le`,
    `Papers.arxiv_2502_13038.frobenius_mptCommZ0_sub_four_term_le`,
    `Papers.arxiv_2502_13038.frobenius_mptCommZtilde_sub_four_term_le`: four-term Frobenius
    commutator perturbation inequalities.
  - `Papers.arxiv_2502_13038.mptCommZ_rate_of_norm_sub_le`,
    `Papers.arxiv_2502_13038.mptCommZ0_rate_of_norm_sub_le`,
    `Papers.arxiv_2502_13038.mptCommZtilde_rate_of_norm_sub_le`,
    `Papers.arxiv_2502_13038.mptCommZ_eps_rate_le`,
    `Papers.arxiv_2502_13038.mptCommZ0_eps_rate_le`,
    `Papers.arxiv_2502_13038.mptCommZtilde_eps_rate_le`: leading-order $\varepsilon, \nu$
    Frobenius commutator perturbation bounds eqs. (29)–(31).

## Source correspondence

Corresponds to `arXiv:2502.13038v1` (`mptnumanalpaperv8.tex`):
* Section 5.2 (`\label{sect:errorscontproblem}`, lines 842–1026): Lemma 5.3
  (`\label{lemma:errorduetoreg}`, eqs. `\label{errorregno}`–`\label{errorregi}`) and commutator
  rate estimates (`\label{eqn:errestZZepsilon}`–`\label{eqn:erresttilZtilZepsilon}`). (Appendix B
  alternative tensor splitting and weak-form penalty indicators continue in
  `AposterioriIndicators`.)

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_13038

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### Section 5.2: Three- and Five-Term Expansions and Exact Lemma 5.3 Rate Bounds -/

/-- Symmetry of `l2NormOn` under argument subtraction. -/
lemma l2NormOn_sub_comm (S : Set Euclid3) (u v : Euclid3 → Vec3C) :
    l2NormOn S (u - v) = l2NormOn S (v - u) := by
  simp only [l2NormOn_def, Pi.sub_apply, norm_sub_rev]

/-- Symmetry of `hcurlNormOn` under simultaneous field and curl subtraction. -/
lemma hcurlNormOn_sub_comm (Ω : Set Euclid3) (u v curlu curlv : Euclid3 → Vec3C) :
    hcurlNormOn Ω (u - v) (curlu - curlv) = hcurlNormOn Ω (v - u) (curlv - curlu) := by
  simp only [hcurlNormOn_def, Pi.sub_apply, norm_sub_rev]

private lemma aestronglyMeasurable_inv_perm {B Ω : Set Euclid3}
    (hB : MeasurableSet B) (μr : ℝ) :
    AEStronglyMeasurable (fun ξ ↦ (piecewisePermeability B μr ξ)⁻¹) (volume.restrict Ω) :=
  ((measurable_piecewisePermeability hB μr).inv).aestronglyMeasurable

private lemma abs_inv_perm_le_max (B : Set Euclid3) {μr : ℝ} (hμr : 0 < μr) (ξ : Euclid3) :
    |(piecewisePermeability B μr ξ)⁻¹| ≤ max 1 μr⁻¹ := by
  rw [abs_of_pos (inv_piecewisePermeability_pos B hμr ξ)]
  exact inv_piecewisePermeability_le_max B μr ξ

private lemma add_fin3_le_two_mul_sum {f : Fin 3 → ℝ} (hf : ∀ n, 0 ≤ f n) (i j : Fin 3) :
    f i + f j ≤ 2 * ∑ n : Fin 3, f n := by
  have hi : f i ≤ ∑ n : Fin 3, f n := Finset.single_le_sum (fun n _ ↦ hf n) (Finset.mem_univ i)
  have hj : f j ≤ ∑ n : Fin 3, f n := Finset.single_le_sum (fun n _ ↦ hf n) (Finset.mem_univ j)
  linarith

/-- Three-term Cauchy–Schwarz bound for `mptN0Matrix - mptN0Matrix_ε`
(`mptnumanalpaperv8.tex`, Section 5.2, lines 883–893). -/
theorem abs_mptN0Matrix_sub_three_term_le {B Ω : Set Euclid3} (hB : MeasurableSet B)
    {α μr : ℝ} (hα : 0 < α) (hμr : 0 < μr)
    {curlθ0Tilde curlθ0Tildeε : Fin 3 → Euclid3 → Vec3C}
    (hc0 : ∀ k, MemLp (curlθ0Tilde k) 2 (volume.restrict Ω))
    (hc0ε : ∀ k, MemLp (curlθ0Tildeε k) 2 (volume.restrict Ω)) (i j : Fin 3) :
    |(mptN0Matrix B Ω α μr curlθ0Tilde - mptN0Matrix B Ω α μr curlθ0Tildeε) i j| ≤
      (α ^ 3 / 4) * max 1 μr⁻¹ *
        (l2NormOn Ω (curlθ0Tilde i - curlθ0Tildeε i) *
            l2NormOn Ω (curlθ0Tilde j - curlθ0Tildeε j) +
          l2NormOn Ω (curlθ0Tilde i - curlθ0Tildeε i) * l2NormOn Ω (curlθ0Tildeε j) +
          l2NormOn Ω (curlθ0Tilde j - curlθ0Tildeε j) * l2NormOn Ω (curlθ0Tildeε i)) := by
  have hm_pos : 0 < max 1 μr⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left 1 μr⁻¹)
  rw [mptN0Matrix_sub_eq_regErrorIndN0_add_quad hB α hμr hc0 hc0ε]
  simp only [Matrix.add_apply, regErrorIndN0_apply, Matrix.of_apply]
  let d : Fin 3 → Euclid3 → Vec3C := curlθ0Tilde - curlθ0Tildeε
  have hd (k : Fin 3) : MemLp (d k) 2 (volume.restrict Ω) := (hc0 k).sub (hc0ε k)
  have hint (u v : Euclid3 → Vec3C) (hu : MemLp u 2 (volume.restrict Ω))
      (hv : MemLp v 2 (volume.restrict Ω)) :
      Integrable (fun ξ ↦ (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪u ξ, v ξ⟫_ℂ)
        (volume.restrict Ω) :=
    ((RCLike.reCLM (K := ℂ)).integrable_comp (hu.integrable_inner hv)).bdd_mul
      (c := max 1 μr⁻¹) (aestronglyMeasurable_inv_perm hB μr)
      (.of_forall fun ξ ↦ by simpa [Real.norm_eq_abs] using abs_inv_perm_le_max B hμr ξ)
  have hsplit_ind : (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
      (RCLike.re ⟪d i ξ, curlθ0Tildeε j ξ⟫_ℂ + RCLike.re ⟪curlθ0Tildeε i ξ, d j ξ⟫_ℂ)) =
      (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪d i ξ, curlθ0Tildeε j ξ⟫_ℂ) +
      (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪curlθ0Tildeε i ξ, d j ξ⟫_ℂ) := by
    rw [← integral_add (hint _ _ (hd i) (hc0ε j)) (hint _ _ (hc0ε i) (hd j))]
    exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)
  rw [hsplit_ind]
  have hcs1 := abs_setIntegral_weighted_re_inner_le (S := Ω) hm_pos.le
    (abs_inv_perm_le_max B hμr) (hd i) (hc0ε j)
  have hcs2 := abs_setIntegral_weighted_re_inner_le (S := Ω) hm_pos.le
    (abs_inv_perm_le_max B hμr) (hc0ε i) (hd j)
  have hcs3 := abs_setIntegral_weighted_re_inner_le (S := Ω) hm_pos.le
    (abs_inv_perm_le_max B hμr) (hd i) (hd j)
  have hfactor : |(α ^ 3 / 4) * ((∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
        RCLike.re ⟪d i ξ, curlθ0Tildeε j ξ⟫_ℂ) +
      (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪curlθ0Tildeε i ξ, d j ξ⟫_ℂ)) +
      (α ^ 3 / 4) * ∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪d i ξ, d j ξ⟫_ℂ| ≤
      (α ^ 3 / 4) * (|∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
          RCLike.re ⟪d i ξ, curlθ0Tildeε j ξ⟫_ℂ| +
        |∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
          RCLike.re ⟪curlθ0Tildeε i ξ, d j ξ⟫_ℂ| +
        |∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪d i ξ, d j ξ⟫_ℂ|) := by
    have hpos : 0 < α ^ 3 / 4 := by positivity
    rw [← mul_add, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) hpos.le
  refine hfactor.trans ?_
  calc (α ^ 3 / 4) * _
      ≤ (α ^ 3 / 4) * (max 1 μr⁻¹ * l2NormOn Ω (d i) * l2NormOn Ω (curlθ0Tildeε j) +
          max 1 μr⁻¹ * l2NormOn Ω (curlθ0Tildeε i) * l2NormOn Ω (d j) +
          max 1 μr⁻¹ * l2NormOn Ω (d i) * l2NormOn Ω (d j)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hcs1 hcs2) hcs3) (by positivity)
    _ = _ := by dsimp [d]; ring

/-- Three-term Cauchy–Schwarz bound for `mptRMatrix - mptRMatrix_ε`
(`mptnumanalpaperv8.tex`, Section 5.2, lines 905–915). -/
theorem abs_mptRMatrix_sub_three_term_le {B Ω : Set Euclid3} (hB : MeasurableSet B)
    {α μr : ℝ} (hα : 0 < α) (hμr : 0 < μr)
    {curlθ1 curlθ1ε : Fin 3 → Euclid3 → Vec3C}
    (hc1 : ∀ k, MemLp (curlθ1 k) 2 (volume.restrict Ω))
    (hc1ε : ∀ k, MemLp (curlθ1ε k) 2 (volume.restrict Ω)) (i j : Fin 3) :
    |(mptRMatrix B Ω α μr curlθ1 - mptRMatrix B Ω α μr curlθ1ε) i j| ≤
      (α ^ 3 / 4) * max 1 μr⁻¹ *
        (l2NormOn Ω (curlθ1 i - curlθ1ε i) * l2NormOn Ω (curlθ1 j - curlθ1ε j) +
          l2NormOn Ω (curlθ1 i - curlθ1ε i) * l2NormOn Ω (curlθ1ε j) +
          l2NormOn Ω (curlθ1 j - curlθ1ε j) * l2NormOn Ω (curlθ1ε i)) := by
  have heq : |(mptRMatrix B Ω α μr curlθ1 - mptRMatrix B Ω α μr curlθ1ε) i j| =
      |(mptN0Matrix B Ω α μr curlθ1 - mptN0Matrix B Ω α μr curlθ1ε) i j| := by
    simp only [Matrix.sub_apply, mptRMatrix_apply, mptN0Matrix_apply]
    rw [← abs_neg]; congr 1; ring
  rw [heq]
  exact abs_mptN0Matrix_sub_three_term_le hB hα hμr hc1 hc1ε i j

/-- Five-term Cauchy–Schwarz bound for `mptIMatrix` with shared magnetostatic background
`θ0Tilde` (`mptnumanalpaperv8.tex`, Section 5.2, lines 944–961). -/
theorem abs_mptIMatrix_sub_five_term_le {B : Set Euclid3} (hbddB : Bornology.IsBounded B)
    {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν)
    {θ0Tilde θ1 θ1ε : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ k, MemLp (θ0Tilde k) 2 (volume.restrict B))
    (hθ1 : ∀ k, MemLp (θ1 k) 2 (volume.restrict B))
    (hθ1ε : ∀ k, MemLp (θ1ε k) 2 (volume.restrict B)) (i j : Fin 3) :
    |(mptIMatrix B α ν θ0Tilde θ1 - mptIMatrix B α ν θ0Tilde θ1ε) i j| ≤
      (α ^ 3 / 4) * ν *
        (l2NormOn B (θ1 i - θ1ε i) * l2NormOn B (θ1 j - θ1ε j) +
          l2NormOn B (θ1 i - θ1ε i) * l2NormOn B (theta0Total θ0Tilde j) +
          l2NormOn B (theta0Total θ0Tilde i) * l2NormOn B (θ1 j - θ1ε j) +
          l2NormOn B (θ1 i - θ1ε i) * l2NormOn B (θ1ε j) +
          l2NormOn B (θ1 j - θ1ε j) * l2NormOn B (θ1ε i)) := by
  let θ0 : Fin 3 → Euclid3 → Vec3C := theta0Total θ0Tilde
  let d : Fin 3 → Euclid3 → Vec3C := θ1 - θ1ε
  have h0 (k : Fin 3) : MemLp (θ0 k) 2 (volume.restrict B) :=
    (hθ0 k).add (memLp_two_of_continuous_on_bounded hbddB (contDiff_coordCrossField k).continuous)
  have hd (k : Fin 3) : MemLp (d k) 2 (volume.restrict B) := (hθ1 k).sub (hθ1ε k)
  have htot (k : Fin 3) : MemLp (fun ξ ↦ θ1 k ξ + θ0 k ξ) 2 (volume.restrict B) :=
    (hθ1 k).add (h0 k)
  have htotε (k : Fin 3) : MemLp (fun ξ ↦ θ1ε k ξ + θ0 k ξ) 2 (volume.restrict B) :=
    (hθ1ε k).add (h0 k)
  have hint (u v : Euclid3 → Vec3C) (hu : MemLp u 2 (volume.restrict B))
      (hv : MemLp v 2 (volume.restrict B)) :
      Integrable (fun ξ ↦ ν * RCLike.re ⟪u ξ, v ξ⟫_ℂ) (volume.restrict B) :=
    ((RCLike.reCLM (K := ℂ)).integrable_comp (hu.integrable_inner hv)).const_mul ν
  have h5_eq : (∫ ξ in B, ν * RCLike.re ⟪θ1 i ξ + θ0 i ξ, θ1 j ξ + θ0 j ξ⟫_ℂ) -
      (∫ ξ in B, ν * RCLike.re ⟪θ1ε i ξ + θ0 i ξ, θ1ε j ξ + θ0 j ξ⟫_ℂ) =
      (∫ ξ in B, ν * RCLike.re ⟪d i ξ, d j ξ⟫_ℂ) +
      (∫ ξ in B, ν * RCLike.re ⟪d i ξ, θ0 j ξ⟫_ℂ) +
      (∫ ξ in B, ν * RCLike.re ⟪θ0 i ξ, d j ξ⟫_ℂ) +
      (∫ ξ in B, ν * RCLike.re ⟪d i ξ, θ1ε j ξ⟫_ℂ) +
      (∫ ξ in B, ν * RCLike.re ⟪θ1ε i ξ, d j ξ⟫_ℂ) := by
    let f1 : Euclid3 → ℝ := fun x ↦ ν * RCLike.re ⟪d i x, d j x⟫_ℂ
    let f2 : Euclid3 → ℝ := fun x ↦ ν * RCLike.re ⟪d i x, θ0 j x⟫_ℂ
    let f3 : Euclid3 → ℝ := fun x ↦ ν * RCLike.re ⟪θ0 i x, d j x⟫_ℂ
    let f4 : Euclid3 → ℝ := fun x ↦ ν * RCLike.re ⟪d i x, θ1ε j x⟫_ℂ
    let f5 : Euclid3 → ℝ := fun x ↦ ν * RCLike.re ⟪θ1ε i x, d j x⟫_ℂ
    have hi1 : Integrable f1 (volume.restrict B) := hint _ _ (hd i) (hd j)
    have hi2 : Integrable f2 (volume.restrict B) := hint _ _ (hd i) (h0 j)
    have hi3 : Integrable f3 (volume.restrict B) := hint _ _ (h0 i) (hd j)
    have hi4 : Integrable f4 (volume.restrict B) := hint _ _ (hd i) (hθ1ε j)
    have hi5 : Integrable f5 (volume.restrict B) := hint _ _ (hθ1ε i) (hd j)
    have hi12 := hi1.add hi2
    have hi123 := hi12.add hi3
    have hi1234 := hi123.add hi4
    have hpt : (∫ ξ in B, (ν * RCLike.re ⟪θ1 i ξ + θ0 i ξ, θ1 j ξ + θ0 j ξ⟫_ℂ -
        ν * RCLike.re ⟪θ1ε i ξ + θ0 i ξ, θ1ε j ξ + θ0 j ξ⟫_ℂ)) =
        ∫ ξ in B, ((((f1 + f2) + f3) + f4) + f5) ξ := by
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only [f1, f2, f3, f4, f5, Pi.add_apply]
      have hsi : θ1 i ξ = d i ξ + θ1ε i ξ := by simp [d]
      have hsj : θ1 j ξ = d j ξ + θ1ε j ξ := by simp [d]
      rw [hsi, hsj]
      simp only [add_assoc, inner_add_left, inner_add_right, map_add (RCLike.re (K := ℂ))]
      ring
    exact (integral_sub (hint _ _ (htot i) (htot j)) (hint _ _ (htotε i) (htotε j))).symm.trans
      (hpt.trans ((integral_add hi1234 hi5).trans
        (congrArg (· + _) ((integral_add hi123 hi4).trans
          (congrArg (· + _) ((integral_add hi12 hi3).trans
            (congrArg (· + _) (integral_add hi1 hi2))))))))
  have hdiff : (mptIMatrix B α ν θ0Tilde θ1 - mptIMatrix B α ν θ0Tilde θ1ε) i j =
      (α ^ 3 / 4) * ((∫ ξ in B, ν * RCLike.re ⟪θ1 i ξ + θ0 i ξ, θ1 j ξ + θ0 j ξ⟫_ℂ) -
        (∫ ξ in B, ν * RCLike.re ⟪θ1ε i ξ + θ0 i ξ, θ1ε j ξ + θ0 j ξ⟫_ℂ)) := by
    simp only [Matrix.sub_apply, mptIMatrix_apply, θ0]; ring
  rw [hdiff, h5_eq, abs_mul, abs_of_pos (by positivity : 0 < α ^ 3 / 4)]
  have hw : ∀ ξ : Euclid3, |ν| ≤ ν := fun _ ↦ by rw [abs_of_pos hν]
  have hb1 := abs_setIntegral_weighted_re_inner_le (S := B) hν.le hw (hd i) (hd j)
  have hb2 := abs_setIntegral_weighted_re_inner_le (S := B) hν.le hw (hd i) (h0 j)
  have hb3 := abs_setIntegral_weighted_re_inner_le (S := B) hν.le hw (h0 i) (hd j)
  have hb4 := abs_setIntegral_weighted_re_inner_le (S := B) hν.le hw (hd i) (hθ1ε j)
  have hb5 := abs_setIntegral_weighted_re_inner_le (S := B) hν.le hw (hθ1ε i) (hd j)
  have htri : ∀ a₁ a₂ a₃ a₄ a₅ : ℝ, |a₁ + a₂ + a₃ + a₄ + a₅| ≤
      |a₁| + |a₂| + |a₃| + |a₄| + |a₅| := fun a₁ a₂ a₃ a₄ a₅ ↦ by
    linarith [abs_add_le (a₁ + a₂ + a₃ + a₄) a₅, abs_add_le (a₁ + a₂ + a₃) a₄,
      abs_add_le (a₁ + a₂) a₃, abs_add_le a₁ a₂]
  refine (mul_le_mul_of_nonneg_left ((htri _ _ _ _ _).trans
    (add_le_add (add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4) hb5))
    (by positivity)).trans_eq ?_
  dsimp [d, θ0]; ring

/-- **Lemma 5.3, eq. (28a)** (`mptnumanalpaperv8.tex`):
entrywise $\varepsilon$-rate bound for $\mathcal{N}^{(0)} - \mathcal{N}^{(0),\varepsilon}$ with
explicit constant independent of $\alpha$, $\nu$, and $\varepsilon$. -/
theorem lemma_5_3_mptN0_rate_le {B Ω : Set Euclid3} (hB : MeasurableSet B)
    {α μr ε C₀ : ℝ} (hα : 0 < α) (hμr : 0 < μr) (hε : 0 ≤ ε) (hC₀ : 0 ≤ C₀)
    {θ0Tilde curlθ0Tilde θ0Tildeε curlθ0Tildeε : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ k, MemH0CurlOn Ω (θ0Tilde k) (curlθ0Tilde k))
    (hθ0ε : ∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k))
    (herr₀ : ∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tilde k) (curlθ0Tildeε k - curlθ0Tilde k) ≤
      C₀ * ε) (i j : Fin 3) :
    |(mptN0Matrix B Ω α μr curlθ0Tilde - mptN0Matrix B Ω α μr curlθ0Tildeε) i j| ≤
      ((1 / 4) * max 1 μr⁻¹ * max (C₀ ^ 2) (2 * C₀)) * ε * α ^ 3 *
        (ε + ∑ n : Fin 3, l2NormOn Ω (curlθ0Tildeε n)) := by
  have hm_pos : 0 < max 1 μr⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left 1 μr⁻¹)
  have hd_le (k : Fin 3) : l2NormOn Ω (curlθ0Tilde k - curlθ0Tildeε k) ≤ C₀ * ε := by
    rw [l2NormOn_sub_comm]
    exact (l2NormOn_curl_le_hcurlNormOn Ω _ _).trans (herr₀ k)
  refine (abs_mptN0Matrix_sub_three_term_le hB hα hμr
    (fun k ↦ (hθ0 k).2.1) (fun k ↦ (hθ0ε k).2.1) i j).trans ?_
  let S := ∑ n : Fin 3, l2NormOn Ω (curlθ0Tildeε n)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun n _ ↦ l2NormOn_nonneg Ω _
  have hq : l2NormOn Ω (curlθ0Tilde i - curlθ0Tildeε i) *
      l2NormOn Ω (curlθ0Tilde j - curlθ0Tildeε j) ≤ C₀ ^ 2 * ε ^ 2 := by
    calc l2NormOn Ω (curlθ0Tilde i - curlθ0Tildeε i) *
          l2NormOn Ω (curlθ0Tilde j - curlθ0Tildeε j)
        ≤ (C₀ * ε) * (C₀ * ε) :=
          mul_le_mul (hd_le i) (hd_le j) (l2NormOn_nonneg _ _) (by positivity)
      _ = C₀ ^ 2 * ε ^ 2 := by ring
  have hl1 : l2NormOn Ω (curlθ0Tilde i - curlθ0Tildeε i) * l2NormOn Ω (curlθ0Tildeε j) ≤
      C₀ * ε * l2NormOn Ω (curlθ0Tildeε j) :=
    mul_le_mul_of_nonneg_right (hd_le i) (l2NormOn_nonneg _ _)
  have hl2 : l2NormOn Ω (curlθ0Tilde j - curlθ0Tildeε j) * l2NormOn Ω (curlθ0Tildeε i) ≤
      C₀ * ε * l2NormOn Ω (curlθ0Tildeε i) :=
    mul_le_mul_of_nonneg_right (hd_le j) (l2NormOn_nonneg _ _)
  have hsum2 : l2NormOn Ω (curlθ0Tildeε j) + l2NormOn Ω (curlθ0Tildeε i) ≤ 2 * S :=
    add_fin3_le_two_mul_sum (fun n ↦ l2NormOn_nonneg Ω _) j i
  let K := max (C₀ ^ 2) (2 * C₀)
  have hK1 : C₀ ^ 2 ≤ K := le_max_left _ _
  have hK2 : 2 * C₀ ≤ K := le_max_right _ _
  have hinner : l2NormOn Ω (curlθ0Tilde i - curlθ0Tildeε i) *
        l2NormOn Ω (curlθ0Tilde j - curlθ0Tildeε j) +
      l2NormOn Ω (curlθ0Tilde i - curlθ0Tildeε i) * l2NormOn Ω (curlθ0Tildeε j) +
      l2NormOn Ω (curlθ0Tilde j - curlθ0Tildeε j) * l2NormOn Ω (curlθ0Tildeε i) ≤
      K * ε * (ε + S) := by
    have hlin : C₀ * ε * l2NormOn Ω (curlθ0Tildeε j) + C₀ * ε * l2NormOn Ω (curlθ0Tildeε i) ≤
        2 * C₀ * ε * S := by
      calc C₀ * ε * l2NormOn Ω (curlθ0Tildeε j) + C₀ * ε * l2NormOn Ω (curlθ0Tildeε i)
          = C₀ * ε * (l2NormOn Ω (curlθ0Tildeε j) + l2NormOn Ω (curlθ0Tildeε i)) := by ring
        _ ≤ C₀ * ε * (2 * S) := mul_le_mul_of_nonneg_left hsum2 (by positivity)
        _ = 2 * C₀ * ε * S := by ring
    have hk1 : C₀ ^ 2 * ε ^ 2 ≤ K * ε ^ 2 := mul_le_mul_of_nonneg_right hK1 (sq_nonneg ε)
    have hk2 : 2 * C₀ * ε * S ≤ K * ε * S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK2 hε) hS_nn
    linarith [hq, hl1, hl2, hlin, hk1, hk2]
  calc (α ^ 3 / 4) * max 1 μr⁻¹ * _
      ≤ (α ^ 3 / 4) * max 1 μr⁻¹ * (K * ε * (ε + S)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = ((1 / 4) * max 1 μr⁻¹ * K) * ε * α ^ 3 * (ε + S) := by ring

/-- **Lemma 5.3, eq. (28b)** (`mptnumanalpaperv8.tex`):
entrywise $\varepsilon \nu$-rate bound for $\mathcal{R} - \mathcal{R}^\varepsilon$ with explicit
constant independent of $\alpha$, $\nu$, and $\varepsilon$. -/
theorem lemma_5_3_mptR_rate_le {B Ω : Set Euclid3} (hB : MeasurableSet B)
    {α μr ε ν C₁ : ℝ} (hα : 0 < α) (hμr : 0 < μr) (hε : 0 ≤ ε) (hν : 0 ≤ ν) (hC₁ : 0 ≤ C₁)
    {θ1 curlθ1 θ1ε curlθ1ε : Fin 3 → Euclid3 → Vec3C}
    (hθ1 : ∀ k, MemH0CurlOn Ω (θ1 k) (curlθ1 k))
    (hθ1ε : ∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k))
    (herr₁ : ∀ k, hcurlNormOn Ω (θ1ε k - θ1 k) (curlθ1ε k - curlθ1 k) ≤ C₁ * ε * ν)
    (i j : Fin 3) :
    |(mptRMatrix B Ω α μr curlθ1 - mptRMatrix B Ω α μr curlθ1ε) i j| ≤
      ((1 / 4) * max 1 μr⁻¹ * max (C₁ ^ 2) (2 * C₁)) * ε * ν * α ^ 3 *
        (ε * ν + ∑ n : Fin 3, l2NormOn Ω (curlθ1ε n)) := by
  have heq : |(mptRMatrix B Ω α μr curlθ1 - mptRMatrix B Ω α μr curlθ1ε) i j| =
      |(mptN0Matrix B Ω α μr curlθ1 - mptN0Matrix B Ω α μr curlθ1ε) i j| := by
    simp only [Matrix.sub_apply, mptRMatrix_apply, mptN0Matrix_apply]
    rw [← abs_neg]; congr 1; ring
  rw [heq]
  have h := lemma_5_3_mptN0_rate_le hB hα hμr (mul_nonneg hε hν) hC₁ hθ1 hθ1ε
    (fun k ↦ (herr₁ k).trans_eq (by ring)) i j
  exact h.trans_eq (by ring)

/-- **Lemma 5.3, eq. (28c)** for shared magnetostatic background `θ0Tilde`
(`mptnumanalpaperv8.tex`, lines 924–963): entrywise $\varepsilon \nu^2$-rate
bound for $\mathcal{I} - \mathcal{I}^\varepsilon$ with explicit constant independent of $\alpha$,
$\nu$, and $\varepsilon$. -/
theorem lemma_5_3_mptI_rate_le {B Ω : Set Euclid3} (hsub : B ⊆ Ω)
    (hbddB : Bornology.IsBounded B) {α ε ν C₁ : ℝ}
    (hα : 0 < α) (hε : 0 ≤ ε) (hν : 0 < ν) (hC₁ : 0 ≤ C₁)
    {θ0Tilde curlθ0Tilde θ1 curlθ1 θ1ε curlθ1ε : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ k, MemH0CurlOn Ω (θ0Tilde k) (curlθ0Tilde k))
    (hθ1 : ∀ k, MemH0CurlOn Ω (θ1 k) (curlθ1 k))
    (hθ1ε : ∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k))
    (herr₁ : ∀ k, hcurlNormOn Ω (θ1ε k - θ1 k) (curlθ1ε k - curlθ1 k) ≤ C₁ * ε * ν)
    (i j : Fin 3) :
    |(mptIMatrix B α ν θ0Tilde θ1 - mptIMatrix B α ν θ0Tilde θ1ε) i j| ≤
      ((1 / 4) * max (2 * C₁ * ∑ n : Fin 3, l2NormOn B (theta0Total θ0Tilde n))
        (max (C₁ ^ 2) (2 * C₁))) * ε * ν ^ 2 * α ^ 3 *
        (1 + ε * ν + ∑ n : Fin 3, l2NormOn B (θ1ε n)) := by
  have h0B (k : Fin 3) : MemLp (θ0Tilde k) 2 (volume.restrict B) :=
    (hθ0 k).1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have h1B (k : Fin 3) : MemLp (θ1 k) 2 (volume.restrict B) :=
    (hθ1 k).1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have h1εB (k : Fin 3) : MemLp (θ1ε k) 2 (volume.restrict B) :=
    (hθ1ε k).1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hd_le (k : Fin 3) : l2NormOn B (θ1 k - θ1ε k) ≤ C₁ * (ε * ν) := by
    rw [l2NormOn_sub_comm]
    exact (l2NormOn_subset_le_hcurlNormOn hsub ((hθ1ε k).1.sub (hθ1 k).1)
      (curlθ1ε k - curlθ1 k)).trans ((herr₁ k).trans_eq (by ring))
  refine (abs_mptIMatrix_sub_five_term_le hbddB hα hν h0B h1B h1εB i j).trans ?_
  let M₀ := ∑ n : Fin 3, l2NormOn B (theta0Total θ0Tilde n)
  let S₁ := ∑ n : Fin 3, l2NormOn B (θ1ε n)
  have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun n _ ↦ l2NormOn_nonneg B _
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun n _ ↦ l2NormOn_nonneg B _
  have hεν_nn : 0 ≤ ε * ν := mul_nonneg hε hν.le
  have hq : l2NormOn B (θ1 i - θ1ε i) * l2NormOn B (θ1 j - θ1ε j) ≤
      C₁ ^ 2 * (ε * ν) * (ε * ν) := by
    calc l2NormOn B (θ1 i - θ1ε i) * l2NormOn B (θ1 j - θ1ε j)
        ≤ (C₁ * (ε * ν)) * (C₁ * (ε * ν)) :=
          mul_le_mul (hd_le i) (hd_le j) (l2NormOn_nonneg _ _) (by positivity)
      _ = C₁ ^ 2 * (ε * ν) * (ε * ν) := by ring
  have h0_sum : l2NormOn B (theta0Total θ0Tilde j) + l2NormOn B (theta0Total θ0Tilde i) ≤ 2 * M₀ :=
    add_fin3_le_two_mul_sum (fun n ↦ l2NormOn_nonneg B _) j i
  have h1_sum : l2NormOn B (θ1ε j) + l2NormOn B (θ1ε i) ≤ 2 * S₁ :=
    add_fin3_le_two_mul_sum (fun n ↦ l2NormOn_nonneg B _) j i
  have h_bg : l2NormOn B (θ1 i - θ1ε i) * l2NormOn B (theta0Total θ0Tilde j) +
      l2NormOn B (theta0Total θ0Tilde i) * l2NormOn B (θ1 j - θ1ε j) ≤
      (2 * C₁ * M₀) * (ε * ν) := by
    have ha := mul_le_mul_of_nonneg_right (hd_le i) (l2NormOn_nonneg B (theta0Total θ0Tilde j))
    have hb := mul_le_mul_of_nonneg_left (hd_le j) (l2NormOn_nonneg B (theta0Total θ0Tilde i))
    have hc : C₁ * (ε * ν) * (l2NormOn B (theta0Total θ0Tilde j) +
        l2NormOn B (theta0Total θ0Tilde i)) ≤ C₁ * (ε * ν) * (2 * M₀) :=
      mul_le_mul_of_nonneg_left h0_sum (by positivity)
    linarith
  have h_eddy : l2NormOn B (θ1 i - θ1ε i) * l2NormOn B (θ1ε j) +
      l2NormOn B (θ1 j - θ1ε j) * l2NormOn B (θ1ε i) ≤ (2 * C₁) * (ε * ν) * S₁ := by
    have ha := mul_le_mul_of_nonneg_right (hd_le i) (l2NormOn_nonneg B (θ1ε j))
    have hb := mul_le_mul_of_nonneg_right (hd_le j) (l2NormOn_nonneg B (θ1ε i))
    have hc : C₁ * (ε * ν) * (l2NormOn B (θ1ε j) + l2NormOn B (θ1ε i)) ≤
        C₁ * (ε * ν) * (2 * S₁) :=
      mul_le_mul_of_nonneg_left h1_sum (by positivity)
    linarith
  let K := max (2 * C₁ * M₀) (max (C₁ ^ 2) (2 * C₁))
  have hK0 : 2 * C₁ * M₀ ≤ K := le_max_left _ _
  have hK1 : C₁ ^ 2 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK2 : 2 * C₁ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hinner : l2NormOn B (θ1 i - θ1ε i) * l2NormOn B (θ1 j - θ1ε j) +
      l2NormOn B (θ1 i - θ1ε i) * l2NormOn B (theta0Total θ0Tilde j) +
      l2NormOn B (theta0Total θ0Tilde i) * l2NormOn B (θ1 j - θ1ε j) +
      l2NormOn B (θ1 i - θ1ε i) * l2NormOn B (θ1ε j) +
      l2NormOn B (θ1 j - θ1ε j) * l2NormOn B (θ1ε i) ≤
      K * (ε * ν) * (1 + ε * ν + S₁) := by
    have hb0 : (2 * C₁ * M₀) * (ε * ν) ≤ K * (ε * ν) := mul_le_mul_of_nonneg_right hK0 hεν_nn
    have hb1 : C₁ ^ 2 * (ε * ν) * (ε * ν) ≤ K * (ε * ν) * (ε * ν) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK1 hεν_nn) hεν_nn
    have hb2 : (2 * C₁) * (ε * ν) * S₁ ≤ K * (ε * ν) * S₁ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK2 hεν_nn) hS₁_nn
    linarith [hq, h_bg, h_eddy, hb0, hb1, hb2]
  calc (α ^ 3 / 4) * ν * _
      ≤ (α ^ 3 / 4) * ν * (K * (ε * ν) * (1 + ε * ν + S₁)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = ((1 / 4) * K) * ε * ν ^ 2 * α ^ 3 * (1 + ε * ν + S₁) := by ring

/-- **Lemma 5.3, eq. (28c)** for regularized magnetostatic background `θ0Tildeε`:
entrywise perturbation bound for `mptIMatrix B α ν θ0Tilde θ1 - mptIMatrix B α ν θ0Tildeε θ1ε`
incorporating both $C_0 \varepsilon$ and $C_1 \varepsilon \nu$ error contributions. -/
theorem lemma_5_3_mptI_reg_rate_le {B Ω : Set Euclid3} (hsub : B ⊆ Ω)
    (hbddB : Bornology.IsBounded B) {α ε ν C₀ C₁ : ℝ}
    (hα : 0 < α) (hε : 0 ≤ ε) (hν : 0 < ν) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    {θ0Tilde curlθ0Tilde θ0Tildeε curlθ0Tildeε : Fin 3 → Euclid3 → Vec3C}
    {θ1 curlθ1 θ1ε curlθ1ε : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ k, MemH0CurlOn Ω (θ0Tilde k) (curlθ0Tilde k))
    (hθ0ε : ∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k))
    (hθ1 : ∀ k, MemH0CurlOn Ω (θ1 k) (curlθ1 k))
    (hθ1ε : ∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k))
    (herr₀ : ∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tilde k) (curlθ0Tildeε k - curlθ0Tilde k) ≤
      C₀ * ε)
    (herr₁ : ∀ k, hcurlNormOn Ω (θ1ε k - θ1 k) (curlθ1ε k - curlθ1 k) ≤ C₁ * ε * ν)
    (i j : Fin 3) :
    |(mptIMatrix B α ν θ0Tilde θ1 - mptIMatrix B α ν θ0Tildeε θ1ε) i j| ≤
      ((1 / 4) * max (2 * ∑ n : Fin 3, l2NormOn B (theta0Total θ0Tilde n)) 3) *
        (C₁ * ν + C₀) * ε * ν * α ^ 3 *
        (1 + (C₁ * ν + C₀) * ε + ∑ n : Fin 3, l2NormOn B (θ1ε n)) := by
  let δ : ℝ := (C₁ * ν + C₀) * ε
  have hδ_nn : 0 ≤ δ := by positivity
  have he0 (k : Fin 3) :
      hcurlNormOn Ω (θ0Tilde k - θ0Tildeε k) (curlθ0Tilde k - curlθ0Tildeε k) ≤ C₀ * ε := by
    rw [hcurlNormOn_sub_comm]; exact herr₀ k
  have he1 (k : Fin 3) :
      hcurlNormOn Ω (θ1 k - θ1ε k) (curlθ1 k - curlθ1ε k) ≤ C₁ * ε * ν := by
    rw [hcurlNormOn_sub_comm]; exact herr₁ k
  have hsum_err (k : Fin 3) :
      hcurlNormOn Ω (θ1 k - θ1ε k) (curlθ1 k - curlθ1ε k) +
        hcurlNormOn Ω (θ0Tilde k - θ0Tildeε k) (curlθ0Tilde k - curlθ0Tildeε k) ≤ δ :=
    (add_le_add (he1 k) (he0 k)).trans_eq (by dsimp [δ]; ring)
  let M₀ := ∑ n : Fin 3, l2NormOn B (theta0Total θ0Tilde n)
  let S₁ := ∑ n : Fin 3, l2NormOn B (θ1ε n)
  have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun n _ ↦ l2NormOn_nonneg B _
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun n _ ↦ l2NormOn_nonneg B _
  have h0B (k : Fin 3) : MemLp (theta0Total θ0Tilde k) 2 (volume.restrict B) :=
    ((hθ0 k).1.mono_measure (Measure.restrict_mono hsub le_rfl)).add
      (memLp_two_of_continuous_on_bounded hbddB (contDiff_coordCrossField k).continuous)
  have h0ε_sub_B (k : Fin 3) : MemLp (θ0Tildeε k - θ0Tilde k) 2 (volume.restrict B) :=
    ((hθ0ε k).1.sub (hθ0 k).1).mono_measure (Measure.restrict_mono hsub le_rfl)
  have h1εB (k : Fin 3) : MemLp (θ1ε k) 2 (volume.restrict B) :=
    (hθ1ε k).1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have huε_le (k : Fin 3) :
      l2NormOn B (fun ξ ↦ θ1ε k ξ + theta0Total θ0Tildeε k ξ) ≤
        l2NormOn B (θ1ε k) + l2NormOn B (theta0Total θ0Tilde k) + δ := by
    have heq_uε : (fun ξ ↦ θ1ε k ξ + theta0Total θ0Tildeε k ξ) =
        (θ1ε k + theta0Total θ0Tilde k) + (θ0Tildeε k - θ0Tilde k) := by
      ext ξ; simp only [Pi.add_apply, Pi.sub_apply, theta0Total_apply]; abel_nf
    rw [heq_uε]
    have ht1 := l2NormOn_add_le ((h1εB k).add (h0B k)) (h0ε_sub_B k)
    have ht2 := l2NormOn_add_le (h1εB k) (h0B k)
    have hd0 : l2NormOn B (θ0Tildeε k - θ0Tilde k) ≤ δ :=
      ((l2NormOn_subset_le_hcurlNormOn hsub ((hθ0ε k).1.sub (hθ0 k).1)
        (curlθ0Tildeε k - curlθ0Tilde k)).trans (herr₀ k)).trans
        (by dsimp [δ]; nlinarith [mul_nonneg (mul_nonneg hC₁ hν.le) hε])
    linarith
  have hu_le (k : Fin 3) :
      l2NormOn B (fun ξ ↦ θ1 k ξ + theta0Total θ0Tilde k ξ) ≤
        l2NormOn B (θ1ε k) + l2NormOn B (theta0Total θ0Tilde k) + δ := by
    have heq_u : (fun ξ ↦ θ1 k ξ + theta0Total θ0Tilde k ξ) =
        (θ1ε k + theta0Total θ0Tilde k) + (θ1 k - θ1ε k) := by
      ext ξ; simp only [Pi.add_apply, Pi.sub_apply]; abel_nf
    rw [heq_u]
    have h1_sub_B : MemLp (θ1 k - θ1ε k) 2 (volume.restrict B) :=
      ((hθ1 k).1.sub (hθ1ε k).1).mono_measure (Measure.restrict_mono hsub le_rfl)
    have ht1 := l2NormOn_add_le ((h1εB k).add (h0B k)) h1_sub_B
    have ht2 := l2NormOn_add_le (h1εB k) (h0B k)
    have hd1 : l2NormOn B (θ1 k - θ1ε k) ≤ δ :=
      ((l2NormOn_subset_le_hcurlNormOn hsub ((hθ1 k).1.sub (hθ1ε k).1)
        (curlθ1 k - curlθ1ε k)).trans (he1 k)).trans (by dsimp [δ]; nlinarith [mul_nonneg hC₀ hε])
    linarith
  refine (abs_mptIMatrix_sub_le hsub hbddB hα hν hθ0 hθ0ε hθ1 hθ1ε i j).trans ?_
  have hp1 : (hcurlNormOn Ω (θ1 i - θ1ε i) (curlθ1 i - curlθ1ε i) +
      hcurlNormOn Ω (θ0Tilde i - θ0Tildeε i) (curlθ0Tilde i - curlθ0Tildeε i)) *
      l2NormOn B (fun ξ ↦ θ1ε j ξ + theta0Total θ0Tildeε j ξ) ≤
      δ * (l2NormOn B (θ1ε j) + l2NormOn B (theta0Total θ0Tilde j) + δ) :=
    mul_le_mul (hsum_err i) (huε_le j) (l2NormOn_nonneg _ _) hδ_nn
  have hp2 : l2NormOn B (fun ξ ↦ θ1 i ξ + theta0Total θ0Tilde i ξ) *
      (hcurlNormOn Ω (θ1 j - θ1ε j) (curlθ1 j - curlθ1ε j) +
      hcurlNormOn Ω (θ0Tilde j - θ0Tildeε j) (curlθ0Tilde j - curlθ0Tildeε j)) ≤
      (l2NormOn B (θ1ε i) + l2NormOn B (theta0Total θ0Tilde i) + δ) * δ :=
    mul_le_mul (hu_le i) (hsum_err j)
      (add_nonneg (hcurlNormOn_nonneg _ _ _) (hcurlNormOn_nonneg _ _ _))
      (add_nonneg (add_nonneg (l2NormOn_nonneg _ _) (l2NormOn_nonneg _ _)) hδ_nn)
  have h0_sum := add_fin3_le_two_mul_sum (fun n ↦ l2NormOn_nonneg B (theta0Total θ0Tilde n)) j i
  have h1_sum := add_fin3_le_two_mul_sum (fun n ↦ l2NormOn_nonneg B (θ1ε n)) j i
  let K := max (2 * M₀) 3
  have hK0 : 2 * M₀ ≤ K := le_max_left _ _
  have hK3 : (3 : ℝ) ≤ K := le_max_right _ _
  have hcomb : δ * (l2NormOn B (θ1ε j) + l2NormOn B (theta0Total θ0Tilde j) + δ) +
      (l2NormOn B (θ1ε i) + l2NormOn B (theta0Total θ0Tilde i) + δ) * δ ≤
      K * δ * (1 + δ + S₁) := by
    have ha : δ * (l2NormOn B (theta0Total θ0Tilde j) + l2NormOn B (theta0Total θ0Tilde i)) ≤
        K * δ := by
      calc δ * (l2NormOn B (theta0Total θ0Tilde j) + l2NormOn B (theta0Total θ0Tilde i))
          ≤ δ * (2 * M₀) := mul_le_mul_of_nonneg_left h0_sum hδ_nn
        _ = (2 * M₀) * δ := by ring
        _ ≤ K * δ := mul_le_mul_of_nonneg_right hK0 hδ_nn
    have hb : 2 * δ ^ 2 ≤ K * δ * δ := by nlinarith [sq_nonneg δ, hK3]
    have hc : δ * (l2NormOn B (θ1ε j) + l2NormOn B (θ1ε i)) ≤ K * δ * S₁ := by
      calc δ * (l2NormOn B (θ1ε j) + l2NormOn B (θ1ε i))
          ≤ δ * (2 * S₁) := mul_le_mul_of_nonneg_left h1_sum hδ_nn
        _ ≤ K * δ * S₁ := by nlinarith [mul_nonneg hδ_nn hS₁_nn, hK3]
    nlinarith [ha, hb, hc]
  calc (α ^ 3 / 4) * ν * _
      ≤ (α ^ 3 / 4) * ν * (K * δ * (1 + δ + S₁)) :=
        mul_le_mul_of_nonneg_left ((add_le_add hp1 hp2).trans hcomb) (by positivity)
    _ = ((1 / 4) * K) * (C₁ * ν + C₀) * ε * ν * α ^ 3 * (1 + (C₁ * ν + C₀) * ε + S₁) := by
        dsimp [δ]; ring

/-! ### Section 5.2: Four-Term Commutator Perturbation & Eqs. (29)–(31) -/

/-- Identification of `mptCommZ` with `matrixCommutator`. -/
lemma mptCommZ_eq_matrixCommutator (R I : Matrix (Fin 3) (Fin 3) ℝ) :
    mptCommZ R I = matrixCommutator R I := by
  rw [mptCommZ_def, matrixCommutator_def]

/-- Identification of `mptCommZ0` with `matrixCommutator`. -/
lemma mptCommZ0_eq_matrixCommutator (N0 I : Matrix (Fin 3) (Fin 3) ℝ) :
    mptCommZ0 N0 I = matrixCommutator N0 I := by
  rw [mptCommZ0_def, matrixCommutator_def]

/-- Identification of `mptCommZtilde` with `matrixCommutator`. -/
lemma mptCommZtilde_eq_matrixCommutator (Rtilde I : Matrix (Fin 3) (Fin 3) ℝ) :
    mptCommZtilde Rtilde I = matrixCommutator Rtilde I := by
  rw [mptCommZtilde_def, matrixCommutator_def]

/-- Symmetric four-term Frobenius norm perturbation inequality for `matrixCommutator`
(`mptnumanalpaperv8.tex`, Section 5.2, lines 981–985):
$\|[A, B] - [A_\varepsilon, B_\varepsilon]\|_F \le
\|A - A_\varepsilon\|_F \|B\|_F + \|A_\varepsilon\|_F \|B - B_\varepsilon\|_F +
\|B - B_\varepsilon\|_F \|A\|_F + \|B_\varepsilon\|_F \|A - A_\varepsilon\|_F$. -/
theorem frobenius_matrixCommutator_sub_four_term_le {n : ℕ}
    (A Aε B Bε : Matrix (Fin n) (Fin n) ℝ) :
    ‖matrixCommutator A B - matrixCommutator Aε Bε‖ ≤
      ‖A - Aε‖ * ‖B‖ + ‖Aε‖ * ‖B - Bε‖ + ‖B - Bε‖ * ‖A‖ + ‖Bε‖ * ‖A - Aε‖ := by
  have hsplit : matrixCommutator A B - matrixCommutator Aε Bε =
      (A - Aε) * B + Aε * (B - Bε) - (B - Bε) * A - Bε * (A - Aε) := by
    simp only [matrixCommutator_def, sub_mul, mul_sub]; abel
  rw [hsplit]
  have htri : ‖(A - Aε) * B + Aε * (B - Bε) - (B - Bε) * A - Bε * (A - Aε)‖ ≤
      ‖(A - Aε) * B‖ + ‖Aε * (B - Bε)‖ + ‖(B - Bε) * A‖ + ‖Bε * (A - Aε)‖ := by
    have h1 := norm_sub_le ((A - Aε) * B + Aε * (B - Bε) - (B - Bε) * A) (Bε * (A - Aε))
    have h2 := norm_sub_le ((A - Aε) * B + Aε * (B - Bε)) ((B - Bε) * A)
    have h3 := norm_add_le ((A - Aε) * B) (Aε * (B - Bε))
    linarith
  exact htri.trans (add_le_add
    (add_le_add
      (add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _))
      (Matrix.frobenius_norm_mul _ _))
    (Matrix.frobenius_norm_mul _ _))

/-- Four-term Frobenius commutator perturbation bound for `mptCommZ`
(`mptnumanalpaperv8.tex`, lines 981–985). -/
theorem frobenius_mptCommZ_sub_four_term_le (R Rε I Iε : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖mptCommZ R I - mptCommZ Rε Iε‖ ≤
      ‖R - Rε‖ * ‖I‖ + ‖Rε‖ * ‖I - Iε‖ + ‖I - Iε‖ * ‖R‖ + ‖Iε‖ * ‖R - Rε‖ := by
  rw [mptCommZ_eq_matrixCommutator, mptCommZ_eq_matrixCommutator]
  exact frobenius_matrixCommutator_sub_four_term_le R Rε I Iε

/-- Four-term Frobenius commutator perturbation bound for `mptCommZ0`
(`mptnumanalpaperv8.tex`, lines 1002–1006). -/
theorem frobenius_mptCommZ0_sub_four_term_le (N0 N0ε I Iε : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖mptCommZ0 N0 I - mptCommZ0 N0ε Iε‖ ≤
      ‖N0 - N0ε‖ * ‖I‖ + ‖N0ε‖ * ‖I - Iε‖ + ‖I - Iε‖ * ‖N0‖ + ‖Iε‖ * ‖N0 - N0ε‖ := by
  rw [mptCommZ0_eq_matrixCommutator, mptCommZ0_eq_matrixCommutator]
  exact frobenius_matrixCommutator_sub_four_term_le N0 N0ε I Iε

/-- Four-term Frobenius commutator perturbation bound for `mptCommZtilde`
(`mptnumanalpaperv8.tex`, lines 1013–1018). -/
theorem frobenius_mptCommZtilde_sub_four_term_le
    (N0 N0ε R Rε I Iε : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖mptCommZtilde (N0 + R) I - mptCommZtilde (N0ε + Rε) Iε‖ ≤
      (‖N0 - N0ε‖ + ‖R - Rε‖) * ‖I‖ + ‖N0ε + Rε‖ * ‖I - Iε‖ +
        ‖I - Iε‖ * ‖N0 + R‖ + ‖Iε‖ * (‖N0 - N0ε‖ + ‖R - Rε‖) := by
  have hbase := frobenius_matrixCommutator_sub_four_term_le (N0 + R) (N0ε + Rε) I Iε
  have hsub : ‖(N0 + R) - (N0ε + Rε)‖ ≤ ‖N0 - N0ε‖ + ‖R - Rε‖ := by
    have heq : (N0 + R) - (N0ε + Rε) = (N0 - N0ε) + (R - Rε) := by abel
    rw [heq]; exact norm_add_le _ _
  rw [mptCommZtilde_eq_matrixCommutator, mptCommZtilde_eq_matrixCommutator]
  refine hbase.trans ?_
  have h1 := mul_le_mul_of_nonneg_right hsub (norm_nonneg I)
  have h2 := mul_le_mul_of_nonneg_left hsub (norm_nonneg Iε)
  linarith

/-- Entrywise-to-Frobenius bound $\|M\|_F \le 3 b$ for $3 \times 3$ real matrices with
$|M_{ij}| \le b$. -/
lemma frobenius_norm_le_three_mul_of_entry_le {M : Matrix (Fin 3) (Fin 3) ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hM : ∀ i j, |M i j| ≤ b) : ‖M‖ ≤ 3 * b := by
  rw [← sq_le_sq₀ (norm_nonneg M) (by positivity), frobenius_norm_sq_eq_sum_sq]
  have hij (i j : Fin 3) : (M i j) ^ 2 ≤ b ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM i j) 2
  calc (∑ i : Fin 3, ∑ j : Fin 3, (M i j) ^ 2)
      ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, b ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hij i j
    _ = (3 * b) ^ 2 := by simp; ring

/-- Modular Frobenius commutator rate bound from $\varepsilon, \nu$ norm bounds on
$R - R_\varepsilon$ and $I - I_\varepsilon$ (`mptnumanalpaperv8.tex`, eq. 29). -/
theorem mptCommZ_rate_of_norm_sub_le {R Rε I Iε : Matrix (Fin 3) (Fin 3) ℝ}
    {α ε ν cR cI : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε) (hν : 0 ≤ ν)
    (hR : ‖R - Rε‖ ≤ cR * α ^ 3 * ε * ν) (hI : ‖I - Iε‖ ≤ cI * α ^ 3 * ε * ν ^ 2) :
    ‖mptCommZ R I - mptCommZ Rε Iε‖ ≤
      max cR cI * α ^ 3 * ε * ν * (‖I‖ + ν * ‖Rε‖ + ν * ‖R‖ + ‖Iε‖) := by
  let C := max cR cI
  have hR' : ‖R - Rε‖ ≤ C * α ^ 3 * ε * ν :=
    hR.trans (by gcongr; exact le_max_left _ _)
  have hI' : ‖I - Iε‖ ≤ C * α ^ 3 * ε * ν ^ 2 :=
    hI.trans (by gcongr; exact le_max_right _ _)
  refine (frobenius_mptCommZ_sub_four_term_le R Rε I Iε).trans ?_
  have t1 := mul_le_mul_of_nonneg_right hR' (norm_nonneg I)
  have t2 := mul_le_mul_of_nonneg_left hI' (norm_nonneg Rε)
  have t3 := mul_le_mul_of_nonneg_right hI' (norm_nonneg R)
  have t4 := mul_le_mul_of_nonneg_left hR' (norm_nonneg Iε)
  linarith

/-- Modular Frobenius commutator rate bound for `mptCommZ0` from $\varepsilon, \nu$ norm bounds on
$N^0 - N^{0,\varepsilon}$ and $I - I_\varepsilon$ (`mptnumanalpaperv8.tex`, eq. 30). -/
theorem mptCommZ0_rate_of_norm_sub_le {N0 N0ε I Iε : Matrix (Fin 3) (Fin 3) ℝ}
    {α ε ν c0 cI : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (hN0 : ‖N0 - N0ε‖ ≤ c0 * α ^ 3 * ε) (hI : ‖I - Iε‖ ≤ cI * α ^ 3 * ε * ν ^ 2) :
    ‖mptCommZ0 N0 I - mptCommZ0 N0ε Iε‖ ≤
      max c0 cI * α ^ 3 * ε * (‖I‖ + ‖Iε‖ + ν ^ 2 * (‖N0ε‖ + ‖N0‖)) := by
  let C := max c0 cI
  have hN0' : ‖N0 - N0ε‖ ≤ C * α ^ 3 * ε :=
    hN0.trans (by gcongr; exact le_max_left _ _)
  have hI' : ‖I - Iε‖ ≤ C * α ^ 3 * ε * ν ^ 2 :=
    hI.trans (by gcongr; exact le_max_right _ _)
  refine (frobenius_mptCommZ0_sub_four_term_le N0 N0ε I Iε).trans ?_
  have t1 := mul_le_mul_of_nonneg_right hN0' (norm_nonneg I)
  have t2 := mul_le_mul_of_nonneg_left hI' (norm_nonneg N0ε)
  have t3 := mul_le_mul_of_nonneg_right hI' (norm_nonneg N0)
  have t4 := mul_le_mul_of_nonneg_left hN0' (norm_nonneg Iε)
  linarith

/-- Modular Frobenius commutator rate bound for `mptCommZtilde` from $\varepsilon, \nu$ norm
bounds on $N^0 - N^{0,\varepsilon}$, $R - R_\varepsilon$, and $I - I_\varepsilon$
(`mptnumanalpaperv8.tex`, lines 1013–1024, eq. 31). -/
theorem mptCommZtilde_rate_of_norm_sub_le {N0 N0ε R Rε I Iε : Matrix (Fin 3) (Fin 3) ℝ}
    {α ε ν c0 cR cI : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε) (hν : 0 ≤ ν)
    (hN0 : ‖N0 - N0ε‖ ≤ c0 * α ^ 3 * ε) (hR : ‖R - Rε‖ ≤ cR * α ^ 3 * ε * ν)
    (hI : ‖I - Iε‖ ≤ cI * α ^ 3 * ε * ν ^ 2) :
    ‖mptCommZtilde (N0 + R) I - mptCommZtilde (N0ε + Rε) Iε‖ ≤
      max c0 (max cR cI) * α ^ 3 * ε *
        (‖I‖ + ‖Iε‖ + ν * (‖I‖ + ν * ‖N0ε + Rε‖ + ν * ‖N0 + R‖ + ‖Iε‖)) := by
  let C := max c0 (max cR cI)
  have hN0' : ‖N0 - N0ε‖ ≤ C * α ^ 3 * ε :=
    hN0.trans (by gcongr; exact le_max_left _ _)
  have hR' : ‖R - Rε‖ ≤ C * α ^ 3 * ε * ν :=
    hR.trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  have hI' : ‖I - Iε‖ ≤ C * α ^ 3 * ε * ν ^ 2 :=
    hI.trans (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _))
  refine (frobenius_mptCommZtilde_sub_four_term_le N0 N0ε R Rε I Iε).trans ?_
  have hsum : ‖N0 - N0ε‖ + ‖R - Rε‖ ≤ C * α ^ 3 * ε * (1 + ν) := by linarith
  have t1 := mul_le_mul_of_nonneg_right hsum (norm_nonneg I)
  have t2 := mul_le_mul_of_nonneg_left hI' (norm_nonneg (N0ε + Rε))
  have t3 := mul_le_mul_of_nonneg_right hI' (norm_nonneg (N0 + R))
  have t4 := mul_le_mul_of_nonneg_left hsum (norm_nonneg Iε)
  linarith

private lemma leading_order_tensor_frobenius_bounds {B Ω : Set Euclid3}
    (hB_meas : MeasurableSet B) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hB_sub : closure B ⊆ Ω) {μr C₀ C₁ : ℝ} (hμr : 0 < μr) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    {θ0Tilde curlθ0Tilde : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ k, MemH0CurlOn Ω (θ0Tilde k) (curlθ0Tilde k)) :
    ∃ (c₀ cR cI : ℝ), 0 < c₀ ∧ 0 < cR ∧ 0 < cI ∧
      ∀ {α ε ν : ℝ}, 0 < α → 0 ≤ ε → 0 < ν → ε * ν ≤ 1 →
        ∀ {θ0Tildeε curlθ0Tildeε θ1 curlθ1 θ1ε curlθ1ε : Fin 3 → Euclid3 → Vec3C},
        IsMPTEddyWeakSol B Ω μr ν θ0Tilde θ1 curlθ1 →
        (∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k)) →
        (∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k)) →
        (∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tilde k) (curlθ0Tildeε k - curlθ0Tilde k) ≤ C₀ * ε) →
        (∀ k, hcurlNormOn Ω (θ1ε k - θ1 k) (curlθ1ε k - curlθ1 k) ≤ C₁ * ε * ν) →
        (ε ≤ 1 →
            ‖mptN0Matrix B Ω α μr curlθ0Tilde - mptN0Matrix B Ω α μr curlθ0Tildeε‖ ≤
              c₀ * α ^ 3 * ε) ∧
          ‖mptRMatrix B Ω α μr curlθ1 - mptRMatrix B Ω α μr curlθ1ε‖ ≤
            cR * α ^ 3 * ε * ν ∧
          ‖mptIMatrix B α ν θ0Tilde θ1 - mptIMatrix B α ν θ0Tilde θ1ε‖ ≤
            cI * α ^ 3 * ε * ν ^ 2 := by
  have hsub : B ⊆ Ω := subset_closure.trans hB_sub
  have hbddB : Bornology.IsBounded B := hΩ_bdd.subset hsub
  have hθ0_B (k : Fin 3) : MemLp (θ0Tilde k) 2 (volume.restrict B) :=
    (hθ0 k).1.mono_measure (Measure.restrict_mono hsub le_rfl)
  obtain ⟨C_curl, hC_curl_pos, hC_curl⟩ :=
    exists_uniform_curl_bound_of_isMPTEddyWeakSol hB_meas hΩ_open hΩ_bdd hB_sub hμr hθ0
  let S_curl0 := ∑ n : Fin 3, l2NormOn Ω (curlθ0Tilde n)
  let M₀ := ∑ n : Fin 3, l2NormOn B (theta0Total θ0Tilde n)
  have hSc0_nn : 0 ≤ S_curl0 := Finset.sum_nonneg fun n _ ↦ l2NormOn_nonneg Ω _
  have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun n _ ↦ l2NormOn_nonneg B _
  let K_N0 := (1 / 4) * max 1 μr⁻¹ * max (C₀ ^ 2) (2 * C₀)
  let K_R := (1 / 4) * max 1 μr⁻¹ * max (C₁ ^ 2) (2 * C₁)
  let K_I := (1 / 4) * max (2 * C₁ * M₀) (max (C₁ ^ 2) (2 * C₁))
  have hm_pos : 0 < max 1 μr⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left 1 μr⁻¹)
  have hKN0_nn : 0 ≤ K_N0 := mul_nonneg (by positivity) ((sq_nonneg C₀).trans (le_max_left _ _))
  have hKR_nn : 0 ≤ K_R := mul_nonneg (by positivity) ((sq_nonneg C₁).trans (le_max_left _ _))
  have hKI_nn : 0 ≤ K_I :=
    mul_nonneg (by positivity) ((sq_nonneg C₁).trans ((le_max_left _ _).trans (le_max_right _ _)))
  let c₀ := 1 + 3 * K_N0 * (1 + S_curl0 + 3 * C₀)
  let cR := 1 + 3 * K_R * (1 + 3 * C_curl + 3 * C₁)
  let cI := 1 + 3 * K_I * (2 + M₀ + 3 * C₁)
  refine ⟨c₀, cR, cI, by positivity, by positivity, by positivity, ?_⟩
  intro α ε ν hα hε hν hεν1 θ0Tildeε curlθ0Tildeε θ1 curlθ1 θ1ε curlθ1ε
    hsol hθ0ε hθ1ε herr₀ herr₁
  have hc1_le : C₁ * ε * ν ≤ C₁ := by
    simpa only [mul_assoc, mul_one] using mul_le_mul_of_nonneg_left hεν1 hC₁
  have hc1ε_sum : ∑ n : Fin 3, l2NormOn Ω (curlθ1ε n) ≤ 3 * C_curl + 3 * C₁ := by
    have hn (n : Fin 3) : l2NormOn Ω (curlθ1ε n) ≤ C_curl + C₁ := by
      have heq : curlθ1ε n = curlθ1 n + (curlθ1ε n - curlθ1 n) := by ext ξ; simp
      rw [heq]
      have ht := l2NormOn_add_le (hsol.1 n).2.1 ((hθ1ε n).2.1.sub (hsol.1 n).2.1)
      have hc := hC_curl ν θ1 curlθ1 hsol n
      have hd := (l2NormOn_curl_le_hcurlNormOn Ω _ _).trans ((herr₁ n).trans hc1_le)
      linarith
    calc (∑ n : Fin 3, l2NormOn Ω (curlθ1ε n))
        ≤ ∑ _n : Fin 3, (C_curl + C₁) := Finset.sum_le_sum fun n _ ↦ hn n
      _ = 3 * C_curl + 3 * C₁ := by simp
  have h1εB_sum : ∑ n : Fin 3, l2NormOn B (θ1ε n) ≤ M₀ + 3 * C₁ := by
    have hn (n : Fin 3) : l2NormOn B (θ1ε n) ≤ l2NormOn B (theta0Total θ0Tilde n) + C₁ := by
      have heq : θ1ε n = θ1 n + (θ1ε n - θ1 n) := by ext ξ; simp
      have h1B : MemLp (θ1 n) 2 (volume.restrict B) :=
        (hsol.1 n).1.mono_measure (Measure.restrict_mono hsub le_rfl)
      have hdB : MemLp (θ1ε n - θ1 n) 2 (volume.restrict B) :=
        ((hθ1ε n).1.sub (hsol.1 n).1).mono_measure (Measure.restrict_mono hsub le_rfl)
      rw [heq]
      have ht := l2NormOn_add_le h1B hdB
      have hc := (l2NormOn_total_le_of_isMPTEddyWeakSol hsub hbddB hν hθ0_B hsol n).2
      have hd := (l2NormOn_subset_le_hcurlNormOn hsub ((hθ1ε n).1.sub (hsol.1 n).1)
        (curlθ1ε n - curlθ1 n)).trans ((herr₁ n).trans hc1_le)
      linarith
    calc (∑ n : Fin 3, l2NormOn B (θ1ε n))
        ≤ ∑ n : Fin 3, (l2NormOn B (theta0Total θ0Tilde n) + C₁) :=
          Finset.sum_le_sum fun n _ ↦ hn n
      _ = M₀ + 3 * C₁ := by simp [M₀, Finset.sum_add_distrib]
  have bN0 (hε1 : ε ≤ 1) : ‖mptN0Matrix B Ω α μr curlθ0Tilde - mptN0Matrix B Ω α μr curlθ0Tildeε‖ ≤
      c₀ * α ^ 3 * ε := by
    have hc0_le : C₀ * ε ≤ C₀ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hε1 hC₀
    have hc0ε_sum : ∑ n : Fin 3, l2NormOn Ω (curlθ0Tildeε n) ≤ S_curl0 + 3 * C₀ := by
      have hn (n : Fin 3) : l2NormOn Ω (curlθ0Tildeε n) ≤ l2NormOn Ω (curlθ0Tilde n) + C₀ := by
        have heq : curlθ0Tildeε n = curlθ0Tilde n + (curlθ0Tildeε n - curlθ0Tilde n) := by
          ext ξ; simp
        rw [heq]
        have ht := l2NormOn_add_le (hθ0 n).2.1 ((hθ0ε n).2.1.sub (hθ0 n).2.1)
        have hd := (l2NormOn_curl_le_hcurlNormOn Ω _ _).trans ((herr₀ n).trans hc0_le)
        linarith
      calc (∑ n : Fin 3, l2NormOn Ω (curlθ0Tildeε n))
          ≤ ∑ n : Fin 3, (l2NormOn Ω (curlθ0Tilde n) + C₀) := Finset.sum_le_sum fun n _ ↦ hn n
        _ = S_curl0 + 3 * C₀ := by simp [S_curl0, Finset.sum_add_distrib]
    refine (frobenius_norm_le_three_mul_of_entry_le
      (b := K_N0 * (1 + S_curl0 + 3 * C₀) * α ^ 3 * ε) (by positivity) fun i j ↦ ?_).trans ?_
    · refine (lemma_5_3_mptN0_rate_le hB_meas hα hμr hε hC₀ hθ0 hθ0ε herr₀ i j).trans ?_
      have hbr : ε + ∑ n : Fin 3, l2NormOn Ω (curlθ0Tildeε n) ≤ 1 + S_curl0 + 3 * C₀ := by
        linarith
      calc K_N0 * ε * α ^ 3 * (ε + ∑ n : Fin 3, l2NormOn Ω (curlθ0Tildeε n))
          ≤ K_N0 * ε * α ^ 3 * (1 + S_curl0 + 3 * C₀) :=
            mul_le_mul_of_nonneg_left hbr (by positivity)
        _ = K_N0 * (1 + S_curl0 + 3 * C₀) * α ^ 3 * ε := by ring
    · dsimp [c₀]; nlinarith [mul_nonneg (by positivity : 0 ≤ α ^ 3) hε]
  have bR : ‖mptRMatrix B Ω α μr curlθ1 - mptRMatrix B Ω α μr curlθ1ε‖ ≤
      cR * α ^ 3 * ε * ν := by
    refine (frobenius_norm_le_three_mul_of_entry_le
      (b := K_R * (1 + 3 * C_curl + 3 * C₁) * α ^ 3 * ε * ν) (by positivity) fun i j ↦ ?_).trans ?_
    · refine (lemma_5_3_mptR_rate_le hB_meas hα hμr hε hν.le hC₁ hsol.1 hθ1ε herr₁ i j).trans ?_
      have hbr : ε * ν + ∑ n : Fin 3, l2NormOn Ω (curlθ1ε n) ≤ 1 + 3 * C_curl + 3 * C₁ := by
        linarith
      calc K_R * ε * ν * α ^ 3 * (ε * ν + ∑ n : Fin 3, l2NormOn Ω (curlθ1ε n))
          ≤ K_R * ε * ν * α ^ 3 * (1 + 3 * C_curl + 3 * C₁) :=
            mul_le_mul_of_nonneg_left hbr (by positivity)
        _ = K_R * (1 + 3 * C_curl + 3 * C₁) * α ^ 3 * ε * ν := by ring
    · dsimp [cR]; nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ α ^ 3) hε) hν.le]
  have bI : ‖mptIMatrix B α ν θ0Tilde θ1 - mptIMatrix B α ν θ0Tilde θ1ε‖ ≤
      cI * α ^ 3 * ε * ν ^ 2 := by
    refine (frobenius_norm_le_three_mul_of_entry_le
      (b := K_I * (2 + M₀ + 3 * C₁) * α ^ 3 * ε * ν ^ 2) (by positivity) fun i j ↦ ?_).trans ?_
    · refine (lemma_5_3_mptI_rate_le hsub hbddB hα hε hν hC₁ hθ0 hsol.1 hθ1ε herr₁ i j).trans ?_
      have hbr : 1 + ε * ν + ∑ n : Fin 3, l2NormOn B (θ1ε n) ≤ 2 + M₀ + 3 * C₁ := by linarith
      calc K_I * ε * ν ^ 2 * α ^ 3 * (1 + ε * ν + ∑ n : Fin 3, l2NormOn B (θ1ε n))
          ≤ K_I * ε * ν ^ 2 * α ^ 3 * (2 + M₀ + 3 * C₁) :=
            mul_le_mul_of_nonneg_left hbr (by positivity)
        _ = K_I * (2 + M₀ + 3 * C₁) * α ^ 3 * ε * ν ^ 2 := by ring
    · dsimp [cI]
      nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ α ^ 3) hε) (sq_nonneg ν)]
  exact ⟨bN0, bR, bI⟩

/-- **Equation (29)** (`mptnumanalpaperv8.tex`):
leading-order Frobenius perturbation bound for $\mathcal{Z} - \mathcal{Z}^\varepsilon$ under the
continuous regularization error estimates (26). -/
theorem mptCommZ_eps_rate_le {B Ω : Set Euclid3}
    (hB_meas : MeasurableSet B) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hB_sub : closure B ⊆ Ω) {μr C₁ : ℝ} (hμr : 0 < μr) (hC₁ : 0 ≤ C₁)
    {θ0Tilde curlθ0Tilde : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ k, MemH0CurlOn Ω (θ0Tilde k) (curlθ0Tilde k)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α ε ν : ℝ}, 0 < α → 0 ≤ ε → 0 < ν → ε * ν ≤ 1 →
        ∀ {θ1 curlθ1 θ1ε curlθ1ε : Fin 3 → Euclid3 → Vec3C},
        IsMPTEddyWeakSol B Ω μr ν θ0Tilde θ1 curlθ1 →
        (∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k)) →
        (∀ k, hcurlNormOn Ω (θ1ε k - θ1 k) (curlθ1ε k - curlθ1 k) ≤ C₁ * ε * ν) →
        let R := mptRMatrix B Ω α μr curlθ1
        let Rε := mptRMatrix B Ω α μr curlθ1ε
        let I := mptIMatrix B α ν θ0Tilde θ1
        let Iε := mptIMatrix B α ν θ0Tilde θ1ε
        ‖mptCommZ R I - mptCommZ Rε Iε‖ ≤
          C * α ^ 3 * ε * ν * (‖I‖ + ν * ‖Rε‖ + ν * ‖R‖ + ‖Iε‖) := by
  obtain ⟨_, cR, cI, _, hcR, _, hbounds⟩ :=
    leading_order_tensor_frobenius_bounds hB_meas hΩ_open hΩ_bdd hB_sub hμr le_rfl hC₁ hθ0
  refine ⟨max cR cI, lt_of_lt_of_le hcR (le_max_left _ _), ?_⟩
  intro α ε ν hα hε hν hεν1 θ1 curlθ1 θ1ε curlθ1ε hsol hθ1ε herr₁
  have h0_triv : ∀ k,
      hcurlNormOn Ω (θ0Tilde k - θ0Tilde k) (curlθ0Tilde k - curlθ0Tilde k) ≤ 0 * ε := fun k ↦ by
    simp [hcurlNormOn_def]
  obtain ⟨_, bR, bI⟩ := hbounds hα hε hν hεν1 hsol hθ0 hθ1ε h0_triv herr₁
  exact mptCommZ_rate_of_norm_sub_le hα.le hε hν.le bR bI

/-- **Equation (30)** (`mptnumanalpaperv8.tex`):
leading-order Frobenius perturbation bound for $\mathcal{Z}^{(0)} - \mathcal{Z}^{(0),\varepsilon}$
under the continuous regularization error estimates (26). -/
theorem mptCommZ0_eps_rate_le {B Ω : Set Euclid3}
    (hB_meas : MeasurableSet B) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hB_sub : closure B ⊆ Ω) {μr C₀ C₁ : ℝ} (hμr : 0 < μr) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    {θ0Tilde curlθ0Tilde : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ k, MemH0CurlOn Ω (θ0Tilde k) (curlθ0Tilde k)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α ε ν : ℝ}, 0 < α → 0 ≤ ε → ε ≤ 1 → 0 < ν → ε * ν ≤ 1 →
        ∀ {θ0Tildeε curlθ0Tildeε θ1 curlθ1 θ1ε curlθ1ε : Fin 3 → Euclid3 → Vec3C},
        IsMPTEddyWeakSol B Ω μr ν θ0Tilde θ1 curlθ1 →
        (∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k)) →
        (∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k)) →
        (∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tilde k) (curlθ0Tildeε k - curlθ0Tilde k) ≤ C₀ * ε) →
        (∀ k, hcurlNormOn Ω (θ1ε k - θ1 k) (curlθ1ε k - curlθ1 k) ≤ C₁ * ε * ν) →
        let N0 := mptN0Matrix B Ω α μr curlθ0Tilde
        let N0ε := mptN0Matrix B Ω α μr curlθ0Tildeε
        let I := mptIMatrix B α ν θ0Tilde θ1
        let Iε := mptIMatrix B α ν θ0Tilde θ1ε
        ‖mptCommZ0 N0 I - mptCommZ0 N0ε Iε‖ ≤
          C * α ^ 3 * ε * (‖I‖ + ‖Iε‖ + ν ^ 2 * (‖N0ε‖ + ‖N0‖)) := by
  obtain ⟨c₀, _, cI, hc₀, _, _, hbounds⟩ :=
    leading_order_tensor_frobenius_bounds hB_meas hΩ_open hΩ_bdd hB_sub hμr hC₀ hC₁ hθ0
  refine ⟨max c₀ cI, lt_of_lt_of_le hc₀ (le_max_left _ _), ?_⟩
  intro α ε ν hα hε hε1 hν hεν1 θ0Tildeε curlθ0Tildeε θ1 curlθ1 θ1ε curlθ1ε
    hsol hθ0ε hθ1ε herr₀ herr₁
  obtain ⟨bN0, _, bI⟩ := hbounds hα hε hν hεν1 hsol hθ0ε hθ1ε herr₀ herr₁
  exact mptCommZ0_rate_of_norm_sub_le hα.le hε (bN0 hε1) bI

/-- **Equation (31)** (`mptnumanalpaperv8.tex`):
leading-order Frobenius perturbation bound for
$\tilde{\mathcal{Z}} - \tilde{\mathcal{Z}}^\varepsilon$ under the continuous regularization error
estimates (26). -/
theorem mptCommZtilde_eps_rate_le {B Ω : Set Euclid3}
    (hB_meas : MeasurableSet B) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hB_sub : closure B ⊆ Ω) {μr C₀ C₁ : ℝ} (hμr : 0 < μr) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    {θ0Tilde curlθ0Tilde : Fin 3 → Euclid3 → Vec3C}
    (hθ0 : ∀ k, MemH0CurlOn Ω (θ0Tilde k) (curlθ0Tilde k)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α ε ν : ℝ}, 0 < α → 0 ≤ ε → ε ≤ 1 → 0 < ν → ε * ν ≤ 1 →
        ∀ {θ0Tildeε curlθ0Tildeε θ1 curlθ1 θ1ε curlθ1ε : Fin 3 → Euclid3 → Vec3C},
        IsMPTEddyWeakSol B Ω μr ν θ0Tilde θ1 curlθ1 →
        (∀ k, MemH0CurlOn Ω (θ0Tildeε k) (curlθ0Tildeε k)) →
        (∀ k, MemH0CurlOn Ω (θ1ε k) (curlθ1ε k)) →
        (∀ k, hcurlNormOn Ω (θ0Tildeε k - θ0Tilde k) (curlθ0Tildeε k - curlθ0Tilde k) ≤ C₀ * ε) →
        (∀ k, hcurlNormOn Ω (θ1ε k - θ1 k) (curlθ1ε k - curlθ1 k) ≤ C₁ * ε * ν) →
        let Rtilde := mptRtildeMatrix B Ω α μr curlθ0Tilde curlθ1
        let Rtildeε := mptRtildeMatrix B Ω α μr curlθ0Tildeε curlθ1ε
        let I := mptIMatrix B α ν θ0Tilde θ1
        let Iε := mptIMatrix B α ν θ0Tilde θ1ε
        ‖mptCommZtilde Rtilde I - mptCommZtilde Rtildeε Iε‖ ≤
          C * α ^ 3 * ε *
            (‖I‖ + ‖Iε‖ + ν * (‖I‖ + ν * ‖Rtildeε‖ + ν * ‖Rtilde‖ + ‖Iε‖)) := by
  obtain ⟨c₀, cR, cI, hc₀, _, _, hbounds⟩ :=
    leading_order_tensor_frobenius_bounds hB_meas hΩ_open hΩ_bdd hB_sub hμr hC₀ hC₁ hθ0
  refine ⟨max c₀ (max cR cI), lt_of_lt_of_le hc₀ (le_max_left _ _), ?_⟩
  intro α ε ν hα hε hε1 hν hεν1 θ0Tildeε curlθ0Tildeε θ1 curlθ1 θ1ε curlθ1ε
    hsol hθ0ε hθ1ε herr₀ herr₁
  obtain ⟨bN0, bR, bI⟩ := hbounds hα hε hν hεν1 hsol hθ0ε hθ1ε herr₀ herr₁
  simpa only [mptRtildeMatrix_def] using
    mptCommZtilde_rate_of_norm_sub_le hα.le hε hν.le (bN0 hε1) bR bI

end Papers.arxiv_2502_13038

