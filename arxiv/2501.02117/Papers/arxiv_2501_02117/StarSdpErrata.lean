module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarizadeh, "Fastest mixing
   reversible Markov chain on friendship graph: Trade-off between transition probabilities among
   friends and convergence rate", arXiv:2501.02117 (v1), https://arxiv.org/abs/2501.02117, DOI:
   https://doi.org/10.1016/j.sysconle.2019.07.001. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02117.StarSdpKkt
public import Mathlib.Data.Fin.VecNotation

/-!
# Section 4.1 Star SDP and KKT Errata Counterexamples

This module formalizes concrete counterexamples on $m = 2$ (and general $m$ for the unnormalized
stationary-vector lower block) to the four source discrepancies in Section 4.1 of Saber Jafarizadeh,
*"Fastest mixing reversible Markov chain on friendship graph: Trade-off between transition
probabilities among friends and convergence rate"* (arXiv:2501.02117v1) under standard Lean axioms.

## Formalization Notes

1. `eq:Eq201801262501a/b` writes unnormalized $\boldsymbol{v}_0 \boldsymbol{v}_0^T$ instead of
   $\widetilde{\boldsymbol{J}} = \boldsymbol{v}_0 \boldsymbol{v}_0^T / \|\boldsymbol{v}_0\|^2$;
   for every $m$ this forces $(\sum_i (\pi_{2i-1} + \pi_{2i})) / \pi_0 \le s$
   (`sum_div_hub_le_of_unnormalizedStarSdpLowerMat_posSemidef`), and in particular $s \ge 4$ on
   $m = 2, \pi = (1, 1, 1, 1, 1)$
   (`four_le_of_unnormalizedStarSdpLowerMat_posSemidef_m2_allOnes`,
   `not_unnormalizedStarSdpLowerMat_posSemidef_m2_allOnes_le_one`).
2. `eq:Eq201801262501` drops $\mu_i \ge 0$ (`exists_isStarSdpFeasible_neg_mu`).
3. `eq:Eq201810252968` divides by $\vartheta_i \mu_i$ instead of $\mu_i$
   (`erratum_eq201810252968_counterexample`).
4. The Remark (`ArXiv_Format.tex:6414-6424`) claims $\boldsymbol{Z}_1 \ne 0$ and
   $\boldsymbol{Z}_3 \ne 0$ individually (`exists_isStarDualFeasible_c_eq_zero`,
   `exists_isStarDualFeasible_dualZ1_eq_zero`), and the Eigenvalue Theorem
   (`ArXiv_Format.tex:6427-6471`) claims $1 - s$ and $s + 1$ are eigenvalues of
   $\widehat{\boldsymbol{P}}_0$ rather than $s$ and $-s$
   (`erratum_eigenvalue_theorem_counterexample`).
-/

public section

open Matrix Finset
open scoped ComplexOrder

namespace Papers.arxiv_2501_02117

/-! ### Shared $m = 2$ Witness Geometry -/

private lemma bl2_0 : bladeLeft (0 : Fin 2) = (1 : Fin (2 * 2 + 1)) := rfl
private lemma br2_0 : bladeRight (0 : Fin 2) = (2 : Fin (2 * 2 + 1)) := rfl
private lemma bl2_1 : bladeLeft (1 : Fin 2) = (3 : Fin (2 * 2 + 1)) := rfl
private lemma br2_1 : bladeRight (1 : Fin 2) = (4 : Fin (2 * 2 + 1)) := rfl

private lemma errEig_sqrt_half_sq : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
private lemma errEig_sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma errEig_two_mul_sqrt_half : 2 * Real.sqrt (1 / 2) = Real.sqrt 2 := by
  calc 2 * Real.sqrt (1 / 2) = Real.sqrt ((2 * Real.sqrt (1 / 2)) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
    _ = Real.sqrt 2 := by rw [mul_pow, errEig_sqrt_half_sq]; norm_num

private def errEigPi : Fin (2 * 2 + 1) → ℝ := ![4, 1, 1, 1, 1]
private def errEigQFriend : Fin 2 → ℝ := ![0, 0]
private noncomputable def errEigMu : Fin 2 → ℝ := ![2 / 3, 2 / 3]
private noncomputable def errEigS : ℝ := 1 / 3
private noncomputable def errEigR : ℝ := 1 / Real.sqrt 3
private noncomputable def errEigZ : StarDualVar 2 :=
  { a := ![errEigR, -errEigR], b := ![errEigR / 2, errEigR / 2],
    c := 0, d := 0, e := 0, f := 0, g := 0 }

private lemma errEigPi_pos : IsPositiveDist errEigPi :=
  (isPositiveDist_def errEigPi).mpr fun i ↦ by fin_cases i <;> norm_num [errEigPi]

private lemma errEig_ϑ0 : starSqrtRatio errEigPi 0 = Real.sqrt (1 / 2) := by
  rw [starSqrtRatio_def, bl2_0, br2_0]; norm_num [errEigPi]

private lemma errEig_ϑ1 : starSqrtRatio errEigPi 1 = Real.sqrt (1 / 2) := by
  rw [starSqrtRatio_def, bl2_1, br2_1]; norm_num [errEigPi]

private lemma errEig_projJ (x : Fin (2 + 1) → ℝ) :
    dotProduct x (projJ (starEquilibria errEigPi) *ᵥ x) =
      (2 * x 0 + Real.sqrt 2 * x 1 + Real.sqrt 2 * x 2) ^ 2 / 8 := by
  have h01 : (0 : Fin 2).succ = (1 : Fin (2 + 1)) := rfl
  have h02 : (1 : Fin 2).succ = (2 : Fin (2 + 1)) := rfl
  have hsumπ : (∑ k : Fin (2 + 1), starEquilibria errEigPi k) = 8 := by
    rw [Fin.sum_univ_three, starEquilibria_zero, ← h01, ← h02, starEquilibria_succ,
      starEquilibria_succ, bl2_0, br2_0, bl2_1, br2_1]
    norm_num [errEigPi]
  have h4 : Real.sqrt (starEquilibria errEigPi 0) = 2 := by
    rw [show starEquilibria errEigPi 0 = 2 ^ 2 by norm_num [errEigPi], Real.sqrt_sq (by norm_num)]
  have h2a : Real.sqrt (starEquilibria errEigPi 1) = Real.sqrt 2 := by
    rw [← h01, starEquilibria_succ, bl2_0, br2_0]; norm_num [errEigPi]
  have h2b : Real.sqrt (starEquilibria errEigPi 2) = Real.sqrt 2 := by
    rw [← h02, starEquilibria_succ, bl2_1, br2_1]; norm_num [errEigPi]
  dsimp [dotProduct, mulVec]
  rw [Fin.sum_univ_three]
  simp_rw [Fin.sum_univ_three, projJ_apply, hsumπ, h4, h2a, h2b]
  calc x 0 * (2 * 2 / 8 * x 0 + 2 * Real.sqrt 2 / 8 * x 1 + 2 * Real.sqrt 2 / 8 * x 2) +
        x 1 * (Real.sqrt 2 * 2 / 8 * x 0 + Real.sqrt 2 * Real.sqrt 2 / 8 * x 1 +
          Real.sqrt 2 * Real.sqrt 2 / 8 * x 2) +
        x 2 * (Real.sqrt 2 * 2 / 8 * x 0 + Real.sqrt 2 * Real.sqrt 2 / 8 * x 1 +
          Real.sqrt 2 * Real.sqrt 2 / 8 * x 2)
      = x 0 ^ 2 / 2 + Real.sqrt 2 * x 0 * x 1 / 2 + Real.sqrt 2 * x 0 * x 2 / 2 +
          Real.sqrt 2 ^ 2 * (x 1 + x 2) ^ 2 / 8 := by ring
    _ = (2 * x 0 + Real.sqrt 2 * x 1 + Real.sqrt 2 * x 2) ^ 2 / 8 := by
          rw [show (2 * x 0 + Real.sqrt 2 * x 1 + Real.sqrt 2 * x 2) ^ 2 / 8 =
            x 0 ^ 2 / 2 + Real.sqrt 2 * x 0 * x 1 / 2 + Real.sqrt 2 * x 0 * x 2 / 2 +
              Real.sqrt 2 ^ 2 * (x 1 + x 2) ^ 2 / 8 by ring]

private lemma errEig_v0_quad (x : Fin (2 + 1) → ℝ) :
    dotProduct x (Matrix.vecMulVec (vStar errEigPi 0) (vStar errEigPi 0) *ᵥ x) =
      (Real.sqrt (1 / 2) * x 0 - x 1) ^ 2 := by
  have h01 : (0 : Fin 2).succ = (1 : Fin (2 + 1)) := rfl
  have h0a : vStar errEigPi 0 0 = Real.sqrt (1 / 2) := by rw [vStar_apply_zero, errEig_ϑ0]
  have h0b : vStar errEigPi 0 1 = -1 := by rw [← h01, vStar_apply_succ]; simp
  have h0c : vStar errEigPi 0 2 = 0 := by
    rw [show (2 : Fin (2 + 1)) = (1 : Fin 2).succ from rfl, vStar_apply_succ]; simp
  dsimp [dotProduct, mulVec]
  rw [Fin.sum_univ_three]
  simp_rw [Fin.sum_univ_three, Matrix.vecMulVec_apply, h0a, h0b, h0c]
  ring

private lemma errEig_v1_quad (x : Fin (2 + 1) → ℝ) :
    dotProduct x (Matrix.vecMulVec (vStar errEigPi 1) (vStar errEigPi 1) *ᵥ x) =
      (Real.sqrt (1 / 2) * x 0 - x 2) ^ 2 := by
  have h01 : (0 : Fin 2).succ = (1 : Fin (2 + 1)) := rfl
  have h02 : (1 : Fin 2).succ = (2 : Fin (2 + 1)) := rfl
  have h1a : vStar errEigPi 1 0 = Real.sqrt (1 / 2) := by rw [vStar_apply_zero, errEig_ϑ1]
  have h1b : vStar errEigPi 1 1 = 0 := by rw [← h01, vStar_apply_succ]; simp
  have h1c : vStar errEigPi 1 2 = -1 := by rw [← h02, vStar_apply_succ]; simp
  dsimp [dotProduct, mulVec]
  rw [Fin.sum_univ_three]
  simp_rw [Fin.sum_univ_three, Matrix.vecMulVec_apply, h1a, h1b, h1c]
  ring

private lemma errEig_upper_psd :
    (starSdpUpperMat errEigPi errEigMu errEigS).PosSemidef := by
  have hs2 := errEig_sqrt_half_sq
  have h2eq := errEig_sqrt_two_sq
  have hrt := errEig_two_mul_sqrt_half
  have hsymm : (starSdpUpperMat errEigPi errEigMu errEigS).IsSymm := by
    rw [starSdpUpperMat_def]
    refine ((IsSymm.smul isSymm_one _).add ?_).add (isSymm_projJ _)
    ext u v; simp [Matrix.vecMulVec_apply, mul_comm]
  refine PosSemidef.of_dotProduct_mulVec_nonneg (by simpa using hsymm) fun x ↦ ?_
  change 0 ≤ dotProduct x (starSdpUpperMat errEigPi errEigMu errEigS *ᵥ x)
  rw [starSdpUpperMat_def, add_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_add, dotProduct_smul, smul_eq_mul, Fin.sum_univ_two, add_mulVec, smul_mulVec,
    smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    errEig_projJ x, errEig_v0_quad x, errEig_v1_quad x]
  have hxx : dotProduct x x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [dotProduct, Fin.sum_univ_three]; ring
  rw [hxx, show errEigMu 0 = 2 / 3 from rfl, show errEigMu 1 = 2 / 3 from rfl,
    show errEigS = 1 / 3 from rfl]
  have hsum : (1 / 3 - 1 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) +
      (2 / 3 * (Real.sqrt (1 / 2) * x 0 - x 1) ^ 2 +
        2 / 3 * (Real.sqrt (1 / 2) * x 0 - x 2) ^ 2) +
      (2 * x 0 + Real.sqrt 2 * x 1 + Real.sqrt 2 * x 2) ^ 2 / 8 =
      (1 / 3) * x 0 ^ 2 + (1 / 6) * (x 1 + x 2) ^ 2 +
        (1 / 12) * (Real.sqrt 2 * x 0 - (x 1 + x 2)) ^ 2 := by
    have hid1 : (1 / 3 - 1 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) +
        (2 / 3 * (Real.sqrt (1 / 2) * x 0 - x 1) ^ 2 +
          2 / 3 * (Real.sqrt (1 / 2) * x 0 - x 2) ^ 2) +
        (2 * x 0 + Real.sqrt 2 * x 1 + Real.sqrt 2 * x 2) ^ 2 / 8 =
        (4 / 3 * Real.sqrt (1 / 2) ^ 2 - 1 / 6) * x 0 ^ 2 +
          (Real.sqrt 2 / 2 - 4 / 3 * Real.sqrt (1 / 2)) * x 0 * (x 1 + x 2) +
          (Real.sqrt 2 ^ 2 / 8) * (x 1 + x 2) ^ 2 := by ring
    have hid2 : (1 / 3 : ℝ) * x 0 ^ 2 + (1 / 6) * (x 1 + x 2) ^ 2 +
        (1 / 12) * (Real.sqrt 2 * x 0 - (x 1 + x 2)) ^ 2 =
        (1 / 3 + 1 / 12 * Real.sqrt 2 ^ 2) * x 0 ^ 2 -
          (Real.sqrt 2 / 6) * x 0 * (x 1 + x 2) + (1 / 4) * (x 1 + x 2) ^ 2 := by ring
    rw [hs2, h2eq, show (4 / 3 : ℝ) * Real.sqrt (1 / 2) = 2 / 3 * (2 * Real.sqrt (1 / 2)) by ring,
      hrt] at hid1
    rw [h2eq] at hid2
    linarith
  rw [hsum]
  positivity

private lemma errEig_lower_psd :
    (starSdpLowerMat errEigPi errEigMu errEigS).PosSemidef := by
  have hs2 := errEig_sqrt_half_sq
  have h2eq := errEig_sqrt_two_sq
  have hrt := errEig_two_mul_sqrt_half
  have hsymm : (starSdpLowerMat errEigPi errEigMu errEigS).IsSymm := by
    rw [starSdpLowerMat_def]
    refine ((IsSymm.smul isSymm_one _).sub ?_).sub (isSymm_projJ _)
    ext u v; simp [Matrix.vecMulVec_apply, mul_comm]
  refine PosSemidef.of_dotProduct_mulVec_nonneg (by simpa using hsymm) fun x ↦ ?_
  change 0 ≤ dotProduct x (starSdpLowerMat errEigPi errEigMu errEigS *ᵥ x)
  rw [starSdpLowerMat_def, sub_mulVec, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, Fin.sum_univ_two, add_mulVec, smul_mulVec,
    smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    errEig_projJ x, errEig_v0_quad x, errEig_v1_quad x]
  have hxx : dotProduct x x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [dotProduct, Fin.sum_univ_three]; ring
  rw [hxx, show errEigMu 0 = 2 / 3 from rfl, show errEigMu 1 = 2 / 3 from rfl,
    show errEigS = 1 / 3 from rfl]
  have hsum : (1 / 3 + 1 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) -
      (2 / 3 * (Real.sqrt (1 / 2) * x 0 - x 1) ^ 2 +
        2 / 3 * (Real.sqrt (1 / 2) * x 0 - x 2) ^ 2) -
      (2 * x 0 + Real.sqrt 2 * x 1 + Real.sqrt 2 * x 2) ^ 2 / 8 =
      (1 / 12) * (Real.sqrt 2 * x 0 + x 1 + x 2) ^ 2 + (1 / 3) * (x 1 - x 2) ^ 2 := by
    have hid1 : (1 / 3 + 1 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) -
        (2 / 3 * (Real.sqrt (1 / 2) * x 0 - x 1) ^ 2 +
          2 / 3 * (Real.sqrt (1 / 2) * x 0 - x 2) ^ 2) -
        (2 * x 0 + Real.sqrt 2 * x 1 + Real.sqrt 2 * x 2) ^ 2 / 8 =
        (5 / 6 - 4 / 3 * Real.sqrt (1 / 2) ^ 2) * x 0 ^ 2 +
          (4 / 3 * Real.sqrt (1 / 2) - Real.sqrt 2 / 2) * x 0 * (x 1 + x 2) +
          (2 / 3 - Real.sqrt 2 ^ 2 / 8) * (x 1 ^ 2 + x 2 ^ 2) -
          (Real.sqrt 2 ^ 2 / 4) * x 1 * x 2 := by ring
    have hid2 : (1 / 12 : ℝ) * (Real.sqrt 2 * x 0 + x 1 + x 2) ^ 2 + (1 / 3) * (x 1 - x 2) ^ 2 =
        (1 / 12 * Real.sqrt 2 ^ 2) * x 0 ^ 2 + (Real.sqrt 2 / 6) * x 0 * (x 1 + x 2) +
          (5 / 12) * (x 1 ^ 2 + x 2 ^ 2) - (1 / 2) * x 1 * x 2 := by ring
    rw [hs2, h2eq, show (4 / 3 : ℝ) * Real.sqrt (1 / 2) = 2 / 3 * (2 * Real.sqrt (1 / 2)) by ring,
      hrt] at hid1
    rw [h2eq] at hid2
    linarith
  rw [hsum]
  positivity

private lemma errEig_prim : IsStarSdpFeasible errEigPi errEigQFriend errEigMu errEigS := by
  rw [isStarSdpFeasible_def]
  refine ⟨errEig_upper_psd, errEig_lower_psd, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [errEigPi, errEigQFriend, errEigMu, errEigS]
  · fin_cases i <;> norm_num [errEigPi, errEigQFriend, errEigMu, errEigS]
  · fin_cases i <;> norm_num [errEigPi, errEigQFriend, errEigMu]
  · fin_cases i <;> norm_num [errEigPi, errEigQFriend, errEigMu]
  · rw [Fin.sum_univ_two, starSqrtRatio_sq errEigPi_pos 0, starSqrtRatio_sq errEigPi_pos 1,
      bl2_0, br2_0, bl2_1, br2_1]
    norm_num [errEigMu, errEigPi]

/-! ### Missing $\mu_i \ge 0$ Constraint and Unnormalized $\boldsymbol{v}_0$ Erratum -/

/-- Witness showing that `eq:Eq201801262501` (`IsStarSdpFeasible`) omits the nonnegativity
constraint $\mu_i \ge 0$ present in `eq:Eq201811023654`: on $m = 2$, $\pi = (4, 1, 1, 1, 1)$,
$q_{\mathrm{friend}} = (0, 0)$, $\mu = (-1/2, -1/2)$, and $s = 2$ satisfy `IsStarSdpFeasible`
even though $\mu_0 < 0$. -/
theorem exists_isStarSdpFeasible_neg_mu :
    let π : Fin (2 * 2 + 1) → ℝ := ![4, 1, 1, 1, 1]
    let qFriend : Fin 2 → ℝ := ![0, 0]
    let μ : Fin 2 → ℝ := ![-1 / 2, -1 / 2]
    IsPositiveDist π ∧ IsStarSdpFeasible π qFriend μ 2 ∧ μ 0 < 0 := by
  intro π qFriend μ
  have hs2 := errEig_sqrt_half_sq
  have h2eq := errEig_sqrt_two_sq
  have hrt := errEig_two_mul_sqrt_half
  have hU : (starSdpUpperMat errEigPi μ 2).PosSemidef := by
    have hsymm : (starSdpUpperMat errEigPi μ 2).IsSymm := by
      rw [starSdpUpperMat_def]
      refine ((IsSymm.smul isSymm_one _).add ?_).add (isSymm_projJ _)
      ext u v; simp [Matrix.vecMulVec_apply, mul_comm]
    refine PosSemidef.of_dotProduct_mulVec_nonneg (by simpa using hsymm) fun x ↦ ?_
    change 0 ≤ dotProduct x (starSdpUpperMat errEigPi μ 2 *ᵥ x)
    rw [starSdpUpperMat_def, add_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_add, dotProduct_smul, smul_eq_mul, Fin.sum_univ_two, add_mulVec, smul_mulVec,
      smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      errEig_projJ x, errEig_v0_quad x, errEig_v1_quad x]
    have hxx : dotProduct x x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [dotProduct, Fin.sum_univ_three]; ring
    rw [hxx, show μ 0 = -1 / 2 from rfl, show μ 1 = -1 / 2 from rfl]
    have hsum : (2 - 1 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) +
        ((-1 / 2) * (Real.sqrt (1 / 2) * x 0 - x 1) ^ 2 +
          (-1 / 2) * (Real.sqrt (1 / 2) * x 0 - x 2) ^ 2) +
        (2 * x 0 + Real.sqrt 2 * x 1 + Real.sqrt 2 * x 2) ^ 2 / 8 =
        (1 / 2) * (Real.sqrt 2 * x 0 + x 1 + x 2) ^ 2 + (1 / 4) * (x 1 - x 2) ^ 2 := by
      have hid1 : (2 - 1 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) +
          ((-1 / 2) * (Real.sqrt (1 / 2) * x 0 - x 1) ^ 2 +
            (-1 / 2) * (Real.sqrt (1 / 2) * x 0 - x 2) ^ 2) +
          (2 * x 0 + Real.sqrt 2 * x 1 + Real.sqrt 2 * x 2) ^ 2 / 8 =
          (3 / 2 - Real.sqrt (1 / 2) ^ 2) * x 0 ^ 2 +
            (Real.sqrt 2 / 2 + (2 * Real.sqrt (1 / 2)) / 2) * x 0 * (x 1 + x 2) +
            (1 / 2 + Real.sqrt 2 ^ 2 / 8) * (x 1 ^ 2 + x 2 ^ 2) +
            (Real.sqrt 2 ^ 2 / 4) * x 1 * x 2 := by ring
      have hid2 : (1 / 2 : ℝ) * (Real.sqrt 2 * x 0 + x 1 + x 2) ^ 2 +
          (1 / 4) * (x 1 - x 2) ^ 2 =
          (1 / 2 * Real.sqrt 2 ^ 2) * x 0 ^ 2 + Real.sqrt 2 * x 0 * (x 1 + x 2) +
            (3 / 4) * (x 1 ^ 2 + x 2 ^ 2) + (1 / 2) * x 1 * x 2 := by ring
      rw [hs2, h2eq, hrt] at hid1
      rw [h2eq] at hid2
      linarith
    rw [hsum]
    positivity
  have hLo : (starSdpLowerMat errEigPi μ 2).PosSemidef := by
    have hsymm : (starSdpLowerMat errEigPi μ 2).IsSymm := by
      rw [starSdpLowerMat_def]
      refine ((IsSymm.smul isSymm_one _).sub ?_).sub (isSymm_projJ _)
      ext u v; simp [Matrix.vecMulVec_apply, mul_comm]
    refine PosSemidef.of_dotProduct_mulVec_nonneg (by simpa using hsymm) fun x ↦ ?_
    change 0 ≤ dotProduct x (starSdpLowerMat errEigPi μ 2 *ᵥ x)
    rw [starSdpLowerMat_def, sub_mulVec, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, Fin.sum_univ_two, add_mulVec, smul_mulVec,
      smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      errEig_projJ x, errEig_v0_quad x, errEig_v1_quad x]
    have hxx : dotProduct x x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [dotProduct, Fin.sum_univ_three]; ring
    rw [hxx, show μ 0 = -1 / 2 from rfl, show μ 1 = -1 / 2 from rfl]
    have hsum : (2 + 1 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) -
        ((-1 / 2) * (Real.sqrt (1 / 2) * x 0 - x 1) ^ 2 +
          (-1 / 2) * (Real.sqrt (1 / 2) * x 0 - x 2) ^ 2) -
        (2 * x 0 + Real.sqrt 2 * x 1 + Real.sqrt 2 * x 2) ^ 2 / 8 =
        (1 / 2) * (Real.sqrt 2 * x 0 - x 1 - x 2) ^ 2 + 2 * x 0 ^ 2 +
          2 * x 1 ^ 2 + 2 * x 2 ^ 2 + (3 / 4) * (x 1 - x 2) ^ 2 := by
      have hid1 : (2 + 1 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) -
          ((-1 / 2) * (Real.sqrt (1 / 2) * x 0 - x 1) ^ 2 +
            (-1 / 2) * (Real.sqrt (1 / 2) * x 0 - x 2) ^ 2) -
          (2 * x 0 + Real.sqrt 2 * x 1 + Real.sqrt 2 * x 2) ^ 2 / 8 =
          (5 / 2 + Real.sqrt (1 / 2) ^ 2) * x 0 ^ 2 -
            (Real.sqrt 2 / 2 + (2 * Real.sqrt (1 / 2)) / 2) * x 0 * (x 1 + x 2) +
            (7 / 2 - Real.sqrt 2 ^ 2 / 8) * (x 1 ^ 2 + x 2 ^ 2) -
            (Real.sqrt 2 ^ 2 / 4) * x 1 * x 2 := by ring
      have hid2 : (1 / 2 : ℝ) * (Real.sqrt 2 * x 0 - x 1 - x 2) ^ 2 + 2 * x 0 ^ 2 +
          2 * x 1 ^ 2 + 2 * x 2 ^ 2 + (3 / 4) * (x 1 - x 2) ^ 2 =
          (1 / 2 * Real.sqrt 2 ^ 2 + 2) * x 0 ^ 2 - Real.sqrt 2 * x 0 * (x 1 + x 2) +
            (13 / 4) * (x 1 ^ 2 + x 2 ^ 2) - (1 / 2) * x 1 * x 2 := by ring
      rw [hs2, h2eq, hrt] at hid1
      rw [h2eq] at hid2
      linarith
    rw [hsum]
    positivity
  refine ⟨errEigPi_pos, (isStarSdpFeasible_def _ _ _ _).mpr
    ⟨hU, hLo, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩, ?_⟩
  · fin_cases i <;> norm_num [π, qFriend, μ]
  · fin_cases i <;> norm_num [π, qFriend, μ]
  · fin_cases i <;> norm_num [π, qFriend, μ]
  · fin_cases i <;> norm_num [π, qFriend, μ]
  · have hπ : IsPositiveDist π := errEigPi_pos
    rw [Fin.sum_univ_two, starSqrtRatio_sq hπ 0, starSqrtRatio_sq hπ 1, bl2_0, br2_0, bl2_1, br2_1]
    norm_num [π, μ]
  · norm_num [μ]

/-- Unnormalized stationary vector $\boldsymbol{v}_0 = [1, \vartheta_1, \dots, \vartheta_m]^T$
used in `eq:Eq201801262501a/b` of the source paper. -/
noncomputable def starUnnormVec {m : ℕ} (π : Fin (2 * m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cases 1 (starSqrtRatio π)

/-- Definitional formula for `starUnnormVec`. -/
theorem starUnnormVec_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ) :
    starUnnormVec π = Fin.cases 1 (starSqrtRatio π) := by rfl

@[simp, grind =]
theorem starUnnormVec_zero {m : ℕ} (π : Fin (2 * m + 1) → ℝ) : starUnnormVec π 0 = 1 := by rfl

@[simp, grind =]
theorem starUnnormVec_succ {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (i : Fin m) :
    starUnnormVec π i.succ = starSqrtRatio π i := by rfl

/-- Unnormalized lower block $(s + 1) \boldsymbol{I} - \sum_i \mu_i \boldsymbol{v}_i^*
(\boldsymbol{v}_i^*)^T - \boldsymbol{v}_0 \boldsymbol{v}_0^T$ written verbatim in
`eq:Eq201801262501b` (without normalizing $\boldsymbol{v}_0 \boldsymbol{v}_0^T$ by
$\|\boldsymbol{v}_0\|^2 = \sum_k \pi_k / \pi_0$). -/
noncomputable def unnormalizedStarSdpLowerMat {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (μ : Fin m → ℝ)
    (s : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (s + 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
    (∑ i : Fin m, μ i • Matrix.vecMulVec (vStar π i) (vStar π i)) -
    Matrix.vecMulVec (starUnnormVec π) (starUnnormVec π)

/-- Definitional formula for `unnormalizedStarSdpLowerMat`. -/
theorem unnormalizedStarSdpLowerMat_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (μ : Fin m → ℝ)
    (s : ℝ) : unnormalizedStarSdpLowerMat π μ s =
      (s + 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
        (∑ i : Fin m, μ i • Matrix.vecMulVec (vStar π i) (vStar π i)) -
        Matrix.vecMulVec (starUnnormVec π) (starUnnormVec π) := by rfl

/-- **Erratum 2a (general $m$)**: Positive semidefiniteness of the unnormalized lower block
`eq:Eq201801262501b` forces $(\sum_i (\pi_{2i-1} + \pi_{2i})) / \pi_0 \le s$ for every choice of
$\mu$, by testing against $\boldsymbol{v}_0$ (which is orthogonal to every $\boldsymbol{v}_i^*$ and
has $\|\boldsymbol{v}_0\|^2 = 1 + (\sum_i (\pi_{2i-1} + \pi_{2i})) / \pi_0$). -/
theorem sum_div_hub_le_of_unnormalizedStarSdpLowerMat_posSemidef {m : ℕ}
    {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π) (μ : Fin m → ℝ) (s : ℝ)
    (hpsd : (unnormalizedStarSdpLowerMat π μ s).PosSemidef) :
    (∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))) / π 0 ≤ s := by
  let v0 : Fin (m + 1) → ℝ := starUnnormVec π
  have hnn : 0 ≤ dotProduct v0 (unnormalizedStarSdpLowerMat π μ s *ᵥ v0) := by
    simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg v0
  have hvec : ∀ u : Fin (m + 1) → ℝ,
      dotProduct v0 (Matrix.vecMulVec u u *ᵥ v0) = (dotProduct u v0) ^ 2 := fun u ↦ by
    simp only [dotProduct, mulVec, Matrix.vecMulVec_apply, sq, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hv0_orth : ∀ i : Fin m, dotProduct (vStar π i) v0 = 0 := fun i ↦ by
    rw [dotProduct, Fin.sum_univ_succ]
    simp only [v0, vStar_apply_zero, vStar_apply_succ, starUnnormVec_zero, starUnnormVec_succ,
      mul_one, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, add_neg_cancel]
  have hv0_norm : dotProduct v0 v0 =
      1 + (∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))) / π 0 := by
    rw [dotProduct, Fin.sum_univ_succ]
    simp only [v0, starUnnormVec_zero, starUnnormVec_succ, ← sq, one_pow, starSqrtRatio_sq hπ,
      Finset.sum_div]
  have hsum_nonneg : 0 ≤ (∑ i : Fin m, (π (bladeLeft i) + π (bladeRight i))) / π 0 :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦
      add_nonneg (hπ.pos (bladeLeft i)).le (hπ.pos (bladeRight i)).le) (hπ.pos 0).le
  have hv0_pos : 0 < dotProduct v0 v0 := by linarith
  have hsum_zero : dotProduct v0
      ((∑ i : Fin m, μ i • Matrix.vecMulVec (vStar π i) (vStar π i)) *ᵥ v0) = 0 := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, hvec (vStar π i), hv0_orth i]
    ring
  rw [unnormalizedStarSdpLowerMat_def, sub_mulVec, sub_mulVec, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul, hsum_zero, hvec v0] at hnn
  have hfac : 0 ≤ (s + 1 - dotProduct v0 v0) * dotProduct v0 v0 := by linarith
  have hle : dotProduct v0 v0 ≤ s + 1 := by
    nlinarith [nonneg_of_mul_nonneg_left hfac hv0_pos]
  linarith

/-- **Erratum 2a ($m = 2$)**: On $m = 2, \pi = (1, 1, 1, 1, 1)$ (so $\|\boldsymbol{v}_0\|^2 = 5$),
positive semidefiniteness of the unnormalized lower block `eq:Eq201801262501b` forces $4 \le s$
for every choice of $\mu$. -/
theorem four_le_of_unnormalizedStarSdpLowerMat_posSemidef_m2_allOnes (μ : Fin 2 → ℝ) (s : ℝ)
    (hpsd : (unnormalizedStarSdpLowerMat ![1, 1, 1, 1, 1] μ s).PosSemidef) : 4 ≤ s := by
  let π : Fin (2 * 2 + 1) → ℝ := ![1, 1, 1, 1, 1]
  have hπ : IsPositiveDist π := (isPositiveDist_def π).mpr fun v ↦ by fin_cases v <;> norm_num [π]
  have h := sum_div_hub_le_of_unnormalizedStarSdpLowerMat_posSemidef hπ μ s hpsd
  rw [Fin.sum_univ_two, bl2_0, br2_0, bl2_1, br2_1] at h
  norm_num [π] at h
  exact h

/-- For any $s \le 1$, the unnormalized constraint `eq:Eq201801262501b` is infeasible on
$m = 2, \pi = (1, 1, 1, 1, 1)$ regardless of $\mu$. -/
theorem not_unnormalizedStarSdpLowerMat_posSemidef_m2_allOnes_le_one (μ : Fin 2 → ℝ) {s : ℝ}
    (hs : s ≤ 1) : ¬ (unnormalizedStarSdpLowerMat ![1, 1, 1, 1, 1] μ s).PosSemidef := fun h ↦ by
  linarith [four_le_of_unnormalizedStarSdpLowerMat_posSemidef_m2_allOnes μ s h]

/-! ### Erratum 2b (`eq:Eq201810252968`) and Remark Counterexamples -/

/-- **Erratum 2b (`eq:Eq201810252968`)**: Concrete primal-dual optimal KKT witness on $m = 2$,
$\pi = (4, 1, 1, 1, 1)$ (where $\vartheta_0 = \sqrt{1/2} \ne 1$), $q_{\mathrm{friend}} = (0, 0)$,
$\mu = (2/3, 2/3)$, $s = 1/3$, showing that the paper's formula with $\vartheta_0 \mu_0$ in the
denominator fails ($-1/3 \ne 0$), whereas the repaired formula without $\vartheta_0$ vanishes. -/
theorem erratum_eq201810252968_counterexample :
    let π : Fin (2 * 2 + 1) → ℝ := ![4, 1, 1, 1, 1]
    let qFriend : Fin 2 → ℝ := ![0, 0]
    let μ : Fin 2 → ℝ := ![2 / 3, 2 / 3]
    let s : ℝ := 1 / 3
    let Z : StarDualVar 2 :=
      { a := ![0, 0], b := ![1 / Real.sqrt 12, 1 / Real.sqrt 12],
        c := ![1 / Real.sqrt 3, 1 / Real.sqrt 3],
        d := ![0, 0], e := ![0, 0], f := ![0, 0], g := 0 }
    IsPositiveDist π ∧ IsStarSdpFeasible π qFriend μ s ∧ IsStarDualFeasible π Z ∧
      SatisfiesStarKkt π qFriend μ s Z ∧
      starSqrtRatio π 0 ≠ 1 ∧
      ((s - 1) * Z.a 0 / (starSqrtRatio π 0 * μ 0)) ^ 2 -
        ((s + 1) * Z.b 0 / (starSqrtRatio π 0 * μ 0)) ^ 2 +
        Z.c 0 ^ 2 - Z.d 0 ^ 2 - Z.e 0 ^ 2 - Z.f 0 ^ 2 - (Z.g * starSqrtRatio π 0) ^ 2 ≠ 0 := by
  intro π qFriend μ s Z
  have hs2 := errEig_sqrt_half_sq
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have hhr_ne1 : starSqrtRatio errEigPi 0 ≠ 1 := by
    rw [errEig_ϑ0]; intro h; have := congrArg (· ^ 2) h; rw [hs2] at this; norm_num at this
  have h01 : (0 : Fin 2).succ = (1 : Fin (2 + 1)) := rfl
  have h02 : (1 : Fin 2).succ = (2 : Fin (2 + 1)) := rfl
  have hZ1 : dualZ1 errEigPi Z = 0 := by rw [dualZ1_def, Fin.sum_univ_two]; simp [Z]
  have hZ2_0 : dualZ2 errEigPi Z 0 = 2 * Real.sqrt (1 / 2) / Real.sqrt 12 := by
    rw [dualZ2_def, Fin.sum_univ_two]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vStar_apply_zero, errEig_ϑ0, errEig_ϑ1,
      Z, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hZ2_1 : dualZ2 errEigPi Z 1 = -(1 / Real.sqrt 12) := by
    rw [dualZ2_def, Fin.sum_univ_two, ← h01]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vStar_apply_succ, ↓reduceIte,
      Fin.zero_ne_one.symm, Z, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hZ2_2 : dualZ2 errEigPi Z 2 = -(1 / Real.sqrt 12) := by
    rw [dualZ2_def, Fin.sum_univ_two, ← h02]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vStar_apply_succ, ↓reduceIte,
      Fin.zero_ne_one, Z, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hdot2 : dotProduct (dualZ2 errEigPi Z) (dualZ2 errEigPi Z) = 1 / 3 := by
    rw [dotProduct, Fin.sum_univ_three, hZ2_0, hZ2_1, hZ2_2]
    calc (2 * Real.sqrt (1 / 2) / Real.sqrt 12) * (2 * Real.sqrt (1 / 2) / Real.sqrt 12) +
          (-(1 / Real.sqrt 12)) * (-(1 / Real.sqrt 12)) +
          (-(1 / Real.sqrt 12)) * (-(1 / Real.sqrt 12)) =
        (4 * Real.sqrt (1 / 2) ^ 2 + 2) / Real.sqrt 12 ^ 2 := by ring
      _ = 1 / 3 := by rw [hs2, hs12]; norm_num
  have hdotv2 : ∀ i : Fin 2, dotProduct (vStar errEigPi i) (dualZ2 errEigPi Z) =
      2 / Real.sqrt 12 := fun i ↦ by
    fin_cases i <;>
      · dsimp
        rw [dotProduct_vStar_dualZ2, Fin.sum_univ_two, errEig_ϑ0, errEig_ϑ1]
        simp only [Z, Matrix.cons_val_zero, Matrix.cons_val_one]
        calc 1 / Real.sqrt 12 + Real.sqrt (1 / 2) *
              (Real.sqrt (1 / 2) * (1 / Real.sqrt 12) + Real.sqrt (1 / 2) * (1 / Real.sqrt 12)) =
            (1 + 2 * Real.sqrt (1 / 2) ^ 2) / Real.sqrt 12 := by ring
          _ = 2 / Real.sqrt 12 := by rw [hs2]; norm_num
  have hdual : IsStarDualFeasible errEigPi Z := by
    rw [isStarDualFeasible_def]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [hZ1, dotProduct_zero, hdot2, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Z, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_pow (by norm_num : 2 ≠ 0), add_zero, div_pow, one_pow, hs3]
      norm_num
    · fin_cases i <;>
        · dsimp
          rw [hZ1, dotProduct_zero, hdotv2]
          simp only [Z, Matrix.cons_val_zero, Matrix.cons_val_one,
            zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero, div_pow, one_pow, hs12, hs3]
          norm_num
  have hmvec : ∀ (i : Fin 2) (z : Fin (2 + 1) → ℝ) (k : Fin (2 + 1)),
      (Matrix.vecMulVec (vStar errEigPi i) (vStar errEigPi i) *ᵥ z) k =
        vStar errEigPi i k * dotProduct (vStar errEigPi i) z := fun i z k ↦ by
    simp only [mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hkkt : SatisfiesStarKkt errEigPi errEigQFriend errEigMu errEigS Z := by
    rw [satisfiesStarKkt_def]
    refine ⟨by rw [hZ1, mulVec_zero], ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · ext k
      rw [sub_mulVec, smul_mulVec, one_mulVec, Fin.sum_univ_two, add_mulVec, smul_mulVec,
        smul_mulVec]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hmvec,
        hdotv2]
      fin_cases k <;> dsimp
      · rw [hZ2_0, vStar_apply_zero, vStar_apply_zero, errEig_ϑ0, errEig_ϑ1]
        simp [errEigMu, errEigS]; ring
      · rw [hZ2_1, ← h01, vStar_apply_succ, vStar_apply_succ]
        simp [errEigMu, errEigS]; ring
      · rw [hZ2_2, ← h02, vStar_apply_succ, vStar_apply_succ]
        simp [errEigMu, errEigS]; ring
    · fin_cases i <;> norm_num [Z, errEigPi, errEigQFriend, errEigMu, errEigS]
    · fin_cases i <;> norm_num [Z]
    · fin_cases i <;> norm_num [Z]
    · fin_cases i <;> norm_num [Z]
    · norm_num [Z]
  refine ⟨errEigPi_pos, errEig_prim, hdual, hkkt, hhr_ne1, ?_⟩
  rw [show starSqrtRatio π 0 = Real.sqrt (1 / 2) from errEig_ϑ0]
  simp only [Z, Matrix.cons_val_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), sub_zero]
  dsimp [μ, s]
  have h12 : Real.sqrt 12 ≠ 0 := by positivity
  have hh : Real.sqrt (1 / 2) ≠ 0 := by positivity
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp
  rw [hs2, hs12, hs3]
  norm_num

/-- Counterexample refuting the source Remark's claim that $\boldsymbol{Z}_1$ is always nonzero:
on $m = 2, \pi = (4, 1, 1, 1, 1)$, a dual-feasible (and KKT-optimal) point satisfies
`dualZ1 π Z = 0`. -/
theorem exists_isStarDualFeasible_dualZ1_eq_zero :
    let π : Fin (2 * 2 + 1) → ℝ := ![4, 1, 1, 1, 1]
    let Z : StarDualVar 2 :=
      { a := ![0, 0], b := ![1 / Real.sqrt 12, 1 / Real.sqrt 12],
        c := ![1 / Real.sqrt 3, 1 / Real.sqrt 3],
        d := ![0, 0], e := ![0, 0], f := ![0, 0], g := 0 }
    IsPositiveDist π ∧ IsStarDualFeasible π Z ∧ dualZ1 π Z = 0 := by
  have h := erratum_eq201810252968_counterexample
  exact ⟨h.1, h.2.2.1, by rw [dualZ1_def, Fin.sum_univ_two]; simp⟩

/-! ### Eigenvalue Theorem Counterexample (`ArXiv_Format.tex:6427-6471`) -/

private lemma errEig_no_upper :
    ¬ ∃ v : Fin (2 + 1) → ℝ, v ≠ 0 ∧
      symmTransition (starEquilibria errEigPi)
        (starWeightMatrix (starEquilibria errEigPi) errEigMu) *ᵥ v = (1 - errEigS) • v := by
  have hs2 := errEig_sqrt_half_sq
  have h2eq := errEig_sqrt_two_sq
  have hrt := errEig_two_mul_sqrt_half
  have h01 : (0 : Fin 2).succ = (1 : Fin (2 + 1)) := rfl
  have h02 : (1 : Fin 2).succ = (2 : Fin (2 + 1)) := rfl
  have h0a : vStar errEigPi 0 0 = Real.sqrt (1 / 2) := by rw [vStar_apply_zero, errEig_ϑ0]
  have h0b : vStar errEigPi 0 1 = -1 := by rw [← h01, vStar_apply_succ]; simp
  have h0c : vStar errEigPi 0 2 = 0 := by rw [← h02, vStar_apply_succ]; simp
  have h1a : vStar errEigPi 1 0 = Real.sqrt (1 / 2) := by rw [vStar_apply_zero, errEig_ϑ1]
  have h1b : vStar errEigPi 1 1 = 0 := by rw [← h01, vStar_apply_succ]; simp
  have h1c : vStar errEigPi 1 2 = -1 := by rw [← h02, vStar_apply_succ]; simp
  rintro ⟨v, hvne, hv⟩
  rw [symmTransition_star_eq_one_sub_sum errEigPi_pos errEigMu, sub_mulVec, one_mulVec] at hv
  have hsum_eq : (∑ j : Fin 2, errEigMu j • Matrix.vecMulVec (vStar errEigPi j)
      (vStar errEigPi j)) *ᵥ v = errEigS • v := by
    ext k
    have hk := congrFun hv k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
    linarith
  have hrow : ∀ k : Fin (2 + 1),
      2 / 3 * (vStar errEigPi 0 k * (Real.sqrt (1 / 2) * v 0 - v 1)) +
        2 / 3 * (vStar errEigPi 1 k * (Real.sqrt (1 / 2) * v 0 - v 2)) =
      (1 / 3 : ℝ) * v k := fun k ↦ by
    have hk := congrFun hsum_eq k
    rw [Fin.sum_univ_two, add_mulVec, smul_mulVec, smul_mulVec] at hk
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      Matrix.vecMulVec_apply] at hk
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hk
    rw [h0a, h0b, h0c, h1a, h1b, h1c] at hk
    change errEigMu 0 * _ + errEigMu 1 * _ = errEigS * v k at hk
    rw [show errEigMu 0 = 2 / 3 from rfl, show errEigMu 1 = 2 / 3 from rfl,
      show errEigS = 1 / 3 from rfl] at hk
    linarith
  have hk1 : 2 / 3 * (-1 * (Real.sqrt (1 / 2) * v 0 - v 1)) +
      2 / 3 * (0 * (Real.sqrt (1 / 2) * v 0 - v 2)) = (1 / 3 : ℝ) * v 1 := by
    have h := hrow 1; rwa [h0b, h1b] at h
  have hk2 : 2 / 3 * (0 * (Real.sqrt (1 / 2) * v 0 - v 1)) +
      2 / 3 * (-1 * (Real.sqrt (1 / 2) * v 0 - v 2)) = (1 / 3 : ℝ) * v 2 := by
    have h := hrow 2; rwa [h0c, h1c] at h
  have hk0 : 2 / 3 * (Real.sqrt (1 / 2) * (Real.sqrt (1 / 2) * v 0 - v 1)) +
      2 / 3 * (Real.sqrt (1 / 2) * (Real.sqrt (1 / 2) * v 0 - v 2)) = (1 / 3 : ℝ) * v 0 := by
    have h := hrow 0; rwa [h0a, h1a] at h
  have hv1 : v 1 = Real.sqrt 2 * v 0 := by
    have hh : v 1 = 2 * Real.sqrt (1 / 2) * v 0 := by linarith
    rw [hh, hrt]
  have hv2 : v 2 = Real.sqrt 2 * v 0 := by
    have hh : v 2 = 2 * Real.sqrt (1 / 2) * v 0 := by linarith
    rw [hh, hrt]
  have hv0 : v 0 = 0 := by
    rw [hv1, hv2] at hk0
    have hmul : 2 / 3 * (Real.sqrt (1 / 2) * (Real.sqrt (1 / 2) * v 0 - Real.sqrt 2 * v 0)) +
        2 / 3 * (Real.sqrt (1 / 2) * (Real.sqrt (1 / 2) * v 0 - Real.sqrt 2 * v 0)) =
        4 / 3 * Real.sqrt (1 / 2) ^ 2 * v 0 -
          2 / 3 * (2 * Real.sqrt (1 / 2)) * Real.sqrt 2 * v 0 := by ring
    rw [hmul, hs2, hrt, show 2 / 3 * Real.sqrt 2 * Real.sqrt 2 * v 0 =
      2 / 3 * Real.sqrt 2 ^ 2 * v 0 by ring, h2eq] at hk0
    linarith
  apply hvne
  ext k; fin_cases k <;> simp [hv0, hv1, hv2]

private lemma errEig_no_lower :
    ¬ ∃ v : Fin (2 + 1) → ℝ, v ≠ 0 ∧
      symmTransition (starEquilibria errEigPi)
        (starWeightMatrix (starEquilibria errEigPi) errEigMu) *ᵥ v = (errEigS + 1) • v := by
  rintro ⟨v, hvne, hv⟩
  have hdot_pos : 0 ≤ dotProduct v ((1 -
      symmTransition (starEquilibria errEigPi)
        (starWeightMatrix (starEquilibria errEigPi) errEigMu)) *ᵥ v) := by
    rw [symmTransition_star_eq_one_sub_sum errEigPi_pos errEigMu, sub_sub_cancel, Fin.sum_univ_two,
      add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, errEig_v0_quad v, errEig_v1_quad v]
    norm_num [errEigMu]; positivity
  have hdot_neg : dotProduct v ((1 -
      symmTransition (starEquilibria errEigPi)
        (starWeightMatrix (starEquilibria errEigPi) errEigMu)) *ᵥ v) =
      (-errEigS) * dotProduct v v := by
    rw [sub_mulVec, one_mulVec, hv, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    ring
  rw [show errEigS = 1 / 3 from rfl] at hdot_neg
  have hvsq : dotProduct v v ≤ 0 := by linarith
  have hvv : dotProduct v v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [dotProduct, Fin.sum_univ_three]; ring
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  apply hvne
  ext k; fin_cases k <;> simp [h0, h1, h2]

/-- **Erratum (Eigenvalue Theorem)**: Concrete primal-dual optimal KKT witness on $m = 2$,
$\pi = (4, 1, 1, 1, 1)$, $q_{\mathrm{friend}} = (0, 0)$, $\mu = (2/3, 2/3)$, $s = 1/3$ where BOTH
$\boldsymbol{Z}_1 \ne 0$ and $\boldsymbol{Z}_2 \ne 0$ and $\mathrm{starDualObj} = s$, yet neither
$1 - s = 2/3$ nor $s + 1 = 4/3$ is an eigenvalue of $\widehat{\boldsymbol{P}}_0$ (whereas $s = 1/3$
and $-s = -1/3$ are eigenvalues with eigenvectors $\boldsymbol{Z}_1$ and $\boldsymbol{Z}_2$). -/
theorem erratum_eigenvalue_theorem_counterexample :
    let π : Fin (2 * 2 + 1) → ℝ := ![4, 1, 1, 1, 1]
    let qFriend : Fin 2 → ℝ := ![0, 0]
    let μ : Fin 2 → ℝ := ![2 / 3, 2 / 3]
    let s : ℝ := 1 / 3
    let r : ℝ := 1 / Real.sqrt 3
    let Z : StarDualVar 2 :=
      { a := ![r, -r], b := ![r / 2, r / 2], c := 0, d := 0, e := 0, f := 0, g := 0 }
    IsPositiveDist π ∧ IsStarReducedFeasible π qFriend μ s ∧ IsStarSdpFeasible π qFriend μ s ∧
      IsStarDualFeasible π Z ∧ SatisfiesStarKkt π qFriend μ s Z ∧
      starDualObj π qFriend Z = s ∧
      dualZ1 π Z ≠ 0 ∧ dualZ2 π Z ≠ 0 ∧
      symmTransition (starEquilibria π) (starWeightMatrix (starEquilibria π) μ) *ᵥ dualZ1 π Z =
        s • dualZ1 π Z ∧
      symmTransition (starEquilibria π) (starWeightMatrix (starEquilibria π) μ) *ᵥ dualZ2 π Z =
        (-s) • dualZ2 π Z ∧
      (¬ ∃ v : Fin (2 + 1) → ℝ, v ≠ 0 ∧
        symmTransition (starEquilibria π) (starWeightMatrix (starEquilibria π) μ) *ᵥ v =
          (1 - s) • v) ∧
      (¬ ∃ v : Fin (2 + 1) → ℝ, v ≠ 0 ∧
        symmTransition (starEquilibria π) (starWeightMatrix (starEquilibria π) μ) *ᵥ v =
          (s + 1) • v) := by
  change IsPositiveDist errEigPi ∧ IsStarReducedFeasible errEigPi errEigQFriend errEigMu errEigS ∧
    IsStarSdpFeasible errEigPi errEigQFriend errEigMu errEigS ∧
    IsStarDualFeasible errEigPi errEigZ ∧
    SatisfiesStarKkt errEigPi errEigQFriend errEigMu errEigS errEigZ ∧
    starDualObj errEigPi errEigQFriend errEigZ = errEigS ∧
    dualZ1 errEigPi errEigZ ≠ 0 ∧ dualZ2 errEigPi errEigZ ≠ 0 ∧
    symmTransition (starEquilibria errEigPi)
      (starWeightMatrix (starEquilibria errEigPi) errEigMu) *ᵥ dualZ1 errEigPi errEigZ =
      errEigS • dualZ1 errEigPi errEigZ ∧
    symmTransition (starEquilibria errEigPi)
      (starWeightMatrix (starEquilibria errEigPi) errEigMu) *ᵥ dualZ2 errEigPi errEigZ =
      (-errEigS) • dualZ2 errEigPi errEigZ ∧
    (¬ ∃ v : Fin (2 + 1) → ℝ, v ≠ 0 ∧
      symmTransition (starEquilibria errEigPi)
        (starWeightMatrix (starEquilibria errEigPi) errEigMu) *ᵥ v = (1 - errEigS) • v) ∧
    (¬ ∃ v : Fin (2 + 1) → ℝ, v ≠ 0 ∧
      symmTransition (starEquilibria errEigPi)
        (starWeightMatrix (starEquilibria errEigPi) errEigMu) *ᵥ v = (errEigS + 1) • v)
  have hs2 := errEig_sqrt_half_sq
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr2 : errEigR ^ 2 = 1 / 3 := by dsimp [errEigR]; rw [div_pow, one_pow, hs3]
  have hrne : errEigR ≠ 0 := by dsimp [errEigR]; positivity
  have h01 : (0 : Fin 2).succ = (1 : Fin (2 + 1)) := rfl
  have h02 : (1 : Fin 2).succ = (2 : Fin (2 + 1)) := rfl
  have hred : IsStarReducedFeasible errEigPi errEigQFriend errEigMu errEigS :=
    (isStarSdpFeasible_iff_isStarReducedFeasible errEigPi_pos
      (fun i ↦ by fin_cases i <;> norm_num [errEigMu]) errEigS).mp errEig_prim
  have hZ1_zero : dualZ1 errEigPi errEigZ 0 = 0 := by
    rw [dualZ1_def, Fin.sum_univ_two]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vStar_apply_zero, errEig_ϑ0, errEig_ϑ1,
      errEigZ, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hZ1_one : dualZ1 errEigPi errEigZ 1 = -errEigR := by
    rw [dualZ1_def, Fin.sum_univ_two, ← h01]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vStar_apply_succ, ↓reduceIte,
      Fin.zero_ne_one.symm, errEigZ, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hZ1_two : dualZ1 errEigPi errEigZ 2 = errEigR := by
    rw [dualZ1_def, Fin.sum_univ_two, ← h02]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vStar_apply_succ, ↓reduceIte,
      Fin.zero_ne_one, errEigZ, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hZ2_zero : dualZ2 errEigPi errEigZ 0 = errEigR * Real.sqrt (1 / 2) := by
    rw [dualZ2_def, Fin.sum_univ_two]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vStar_apply_zero, errEig_ϑ0, errEig_ϑ1,
      errEigZ, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hZ2_one : dualZ2 errEigPi errEigZ 1 = -(errEigR / 2) := by
    rw [dualZ2_def, Fin.sum_univ_two, ← h01]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vStar_apply_succ, ↓reduceIte,
      Fin.zero_ne_one.symm, errEigZ, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hZ2_two : dualZ2 errEigPi errEigZ 2 = -(errEigR / 2) := by
    rw [dualZ2_def, Fin.sum_univ_two, ← h02]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vStar_apply_succ, ↓reduceIte,
      Fin.zero_ne_one, errEigZ, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hdotv1_0 : dotProduct (vStar errEigPi 0) (dualZ1 errEigPi errEigZ) = errEigR := by
    rw [dotProduct_vStar_dualZ1, Fin.sum_univ_two, errEig_ϑ0, errEig_ϑ1]
    simp only [errEigZ, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hdotv1_1 : dotProduct (vStar errEigPi 1) (dualZ1 errEigPi errEigZ) = -errEigR := by
    rw [dotProduct_vStar_dualZ1, Fin.sum_univ_two, errEig_ϑ0, errEig_ϑ1]
    simp only [errEigZ, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hdotv2_0 : dotProduct (vStar errEigPi 0) (dualZ2 errEigPi errEigZ) = errEigR := by
    rw [dotProduct_vStar_dualZ2, Fin.sum_univ_two, errEig_ϑ0, errEig_ϑ1]
    simp only [errEigZ, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc errEigR / 2 + Real.sqrt (1 / 2) * (Real.sqrt (1 / 2) * (errEigR / 2) +
          Real.sqrt (1 / 2) * (errEigR / 2)) =
        errEigR / 2 + Real.sqrt (1 / 2) ^ 2 * errEigR := by ring
      _ = errEigR := by rw [hs2]; ring
  have hdotv2_1 : dotProduct (vStar errEigPi 1) (dualZ2 errEigPi errEigZ) = errEigR := by
    rw [dotProduct_vStar_dualZ2, Fin.sum_univ_two, errEig_ϑ0, errEig_ϑ1]
    simp only [errEigZ, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc errEigR / 2 + Real.sqrt (1 / 2) * (Real.sqrt (1 / 2) * (errEigR / 2) +
          Real.sqrt (1 / 2) * (errEigR / 2)) =
        errEigR / 2 + Real.sqrt (1 / 2) ^ 2 * errEigR := by ring
      _ = errEigR := by rw [hs2]; ring
  have hdual : IsStarDualFeasible errEigPi errEigZ := by
    rw [isStarDualFeasible_def]
    refine ⟨?_, fun i ↦ ?_⟩
    · have h1 : dotProduct (dualZ1 errEigPi errEigZ) (dualZ1 errEigPi errEigZ) = 2 / 3 := by
        rw [dotProduct, Fin.sum_univ_three, hZ1_zero, hZ1_one, hZ1_two]
        nlinarith [hr2]
      have h2 : dotProduct (dualZ2 errEigPi errEigZ) (dualZ2 errEigPi errEigZ) = 1 / 3 := by
        rw [dotProduct, Fin.sum_univ_three, hZ2_zero, hZ2_one, hZ2_two]
        calc (errEigR * Real.sqrt (1 / 2)) * (errEigR * Real.sqrt (1 / 2)) +
              (-(errEigR / 2)) * (-(errEigR / 2)) + (-(errEigR / 2)) * (-(errEigR / 2)) =
            errEigR ^ 2 * (Real.sqrt (1 / 2) ^ 2 + 1 / 2) := by ring
          _ = 1 / 3 := by rw [hr2, hs2]; norm_num
      rw [h1, h2]
      simp [errEigZ]
      norm_num
    · fin_cases i <;> dsimp
      · rw [hdotv1_0, hdotv2_0]; simp [errEigZ]
      · rw [hdotv1_1, hdotv2_1]; simp [errEigZ]
  have hmvec : ∀ (i : Fin 2) (z : Fin (2 + 1) → ℝ) (k : Fin (2 + 1)),
      (Matrix.vecMulVec (vStar errEigPi i) (vStar errEigPi i) *ᵥ z) k =
        vStar errEigPi i k * dotProduct (vStar errEigPi i) z := fun i z k ↦ by
    simp only [mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hk1 : (((errEigS - 1) • (1 : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ) +
      ∑ j : Fin 2, errEigMu j • Matrix.vecMulVec (vStar errEigPi j) (vStar errEigPi j)) *ᵥ
      dualZ1 errEigPi errEigZ = 0) := by
    ext k
    rw [add_mulVec, smul_mulVec, one_mulVec, Fin.sum_univ_two, add_mulVec, smul_mulVec,
      smul_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hmvec, hdotv1_0,
      hdotv1_1]
    fin_cases k <;> dsimp
    · rw [hZ1_zero, vStar_apply_zero, vStar_apply_zero, errEig_ϑ0, errEig_ϑ1]
      simp [errEigMu]
    · rw [hZ1_one, ← h01, vStar_apply_succ, vStar_apply_succ]
      simp [errEigMu, errEigS]; ring
    · rw [hZ1_two, ← h02, vStar_apply_succ, vStar_apply_succ]
      simp [errEigMu, errEigS]; ring
  have hk2 : (((errEigS + 1) • (1 : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ) -
      ∑ j : Fin 2, errEigMu j • Matrix.vecMulVec (vStar errEigPi j) (vStar errEigPi j)) *ᵥ
      dualZ2 errEigPi errEigZ = 0) := by
    ext k
    rw [sub_mulVec, smul_mulVec, one_mulVec, Fin.sum_univ_two, add_mulVec, smul_mulVec,
      smul_mulVec]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hmvec,
      hdotv2_0, hdotv2_1]
    fin_cases k <;> dsimp
    · rw [hZ2_zero, vStar_apply_zero, vStar_apply_zero, errEig_ϑ0, errEig_ϑ1]
      simp [errEigMu, errEigS]; ring
    · rw [hZ2_one, ← h01, vStar_apply_succ, vStar_apply_succ]
      simp [errEigMu, errEigS]; ring
    · rw [hZ2_two, ← h02, vStar_apply_succ, vStar_apply_succ]
      simp [errEigMu, errEigS]; ring
  have hkkt : SatisfiesStarKkt errEigPi errEigQFriend errEigMu errEigS errEigZ :=
    (satisfiesStarKkt_def _ _ _ _ _).mpr
      ⟨hk1, hk2, fun _ ↦ by simp [errEigZ], fun _ ↦ by simp [errEigZ],
        fun _ ↦ by simp [errEigZ], fun _ ↦ by simp [errEigZ], by simp [errEigZ]⟩
  have hobj : starDualObj errEigPi errEigQFriend errEigZ = errEigS :=
    (starSdp_eq_dualObj_iff_kkt errEigPi_pos errEig_prim hdual).mpr hkkt
  have hne1 : dualZ1 errEigPi errEigZ ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1
    rw [hZ1_one, Pi.zero_apply] at h1
    exact hrne (neg_eq_zero.mp h1)
  have hne2 : dualZ2 errEigPi errEigZ ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1
    rw [hZ2_one, Pi.zero_apply] at h1
    exact hrne (by linarith)
  exact ⟨errEigPi_pos, hred, errEig_prim, hdual, hkkt, hobj, hne1, hne2,
    symmTransition_star_mulVec_dualZ1 errEigPi_pos hk1,
    symmTransition_star_mulVec_dualZ2 errEigPi_pos hk2,
    errEig_no_upper, errEig_no_lower⟩

/-- Counterexample refuting the source Remark's claim that $\boldsymbol{Z}_3$ (`Z.c`) is always
nonzero: on $m = 2, \pi = (4, 1, 1, 1, 1)$, a dual-feasible (and KKT-optimal) point satisfies
`Z.c = 0`. -/
theorem exists_isStarDualFeasible_c_eq_zero :
    let π : Fin (2 * 2 + 1) → ℝ := ![4, 1, 1, 1, 1]
    let r : ℝ := 1 / Real.sqrt 3
    let Z : StarDualVar 2 :=
      { a := ![r, -r], b := ![r / 2, r / 2], c := 0, d := 0, e := 0, f := 0, g := 0 }
    IsPositiveDist π ∧ IsStarDualFeasible π Z ∧ Z.c = 0 := by
  have h := erratum_eigenvalue_theorem_counterexample
  exact ⟨h.1, h.2.2.2.1, rfl⟩

end Papers.arxiv_2501_02117
