module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Solal Martin, Emilie Chouzenoux,
Víctor Elvira, "A novel sequential method for building upper and lower bounds of moments
of distributions", arXiv:2512.01761 (v2), https://arxiv.org/abs/2512.01761. Original paper
copyright (c) 2025-2026 Solal Martin, Emilie Chouzenoux, Víctor Elvira, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Papers.arxiv_2512_01761.Convergence

/-!
# End-to-End Importance Sampling Variance Bound Convergence and Bayesian Logistic Synthesis

End-to-end synthesis of Sections 4, 5, and 6.1–6.3 of Solal Martin, Emilie Chouzenoux, and
Víctor Elvira, *A novel sequential method for building upper and lower bounds of moments of
distributions* (`arXiv:2512.01761v2`), under standard Lean axioms.

We connect the sequential piecewise-Gaussian moment bounds of Sections 3–4 with the importance
sampling variance and mean-squared-error identities of Sections 5–6:
1. **`tendsto_isVarBounds_variance`**: for any proposal density `q`, target potential `φ_p` with
   compact-bounded majorant curvature, ratio potential `φ_J` satisfying
   `unnormLogDensity φ_J x = unnormLogDensity φ_p x ^ 2 / q x` with compact-bounded majorant
   curvature, polynomially bounded `AEStronglyMeasurable` test function `m`, sample size `0 < N`,
   and monotone dense tangency sequences `T_p, T_J`, the sequential variance enclosures
   `isVarLowerBound` and `isVarUpperBound` bracket
   `variance (isUnbiasedEst m (unnormLogDensity φ_p) q (normConst φ_p) N) (isSampleMeasure q N)`
   (and its mean squared error) at every step `n : ℕ` and converge to it as `n → ∞`.
2. **`bayesianLogistic_variance_bounds_converge_benchmark`**: concrete non-degenerate instantiation
   on the Section 6.1–6.2 Bayesian logistic regression benchmark (`A = 1`, `s = 6 / 5`, `J = 2`,
   binary labels `y = ![1, -1]`, nonzero feature weights `w = ![1, 2]`, Gaussian proposal
   `q = gaussDensity 2 (Real.sqrt (3 / 2))`, second-moment test function `m = monomialFun 2`,
   sample size `N = 20`, and `t₁ = 1` dyadic tangency sequence `dyadicTangencySeq 1`), establishing
   joint non-vacuity of all hypotheses, nonconstant curvature, step-by-step bracketing, and exact
   asymptotic convergence of the lower and upper variance bounds.

## Main declarations

- `tendsto_isVarBounds_variance`
- `bayesianLogistic_variance_bounds_converge_benchmark`

## Source correspondence

- Section 4.2, Section 5.2 (`05a_IS_numapp.tex`, lines 103–138), and
  Sections 6.1–6.3 (`06a_experimental_numapp.tex`, `\eqref{eq:pi}`–`\eqref{eq:variancebounds}`,
  `06b_description_experiments.tex`, lines 90–115 and 629–634) of `arXiv:2512.01761v2`.

## Formalization notes

Uses the scale-normalized and sign-safe variance bounds `isVarLowerBound` and `isVarUpperBound`
from `Papers.arxiv_2512_01761.ImportanceSampling` (see `Papers/arxiv_2512_01761/README.md`,
`## Formalization Notes`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2512_01761

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators NNReal ENNReal

section EndToEndSynthesis

private lemma sq_abs_bound_of_abs_bound {m : ℝ → ℝ} {C : ℝ} {k : ℕ}
    (hbound : ∀ x : ℝ, |m x| ≤ C * (1 + |x| ^ k)) (x : ℝ) :
    |m x ^ 2| ≤ (2 * max C 0 ^ 2) * (1 + |x| ^ (2 * k)) := by
  let M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right C 0
  have hm_le : |m x| ≤ M * (1 + |x| ^ k) :=
    (hbound x).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  have hsq1 : |m x ^ 2| ≤ M ^ 2 * (1 + |x| ^ k) ^ 2 := by
    rw [abs_sq, ← sq_abs (m x)]
    exact (pow_le_pow_left₀ (abs_nonneg _) hm_le 2).trans_eq (mul_pow _ _ 2)
  have hsq2 : (1 + |x| ^ k) ^ 2 ≤ 2 * (1 + |x| ^ (2 * k)) := by
    have hpow : (|x| ^ k) ^ 2 = |x| ^ (2 * k) := by rw [← pow_mul, mul_comm]
    nlinarith [sq_nonneg (1 - |x| ^ k)]
  calc |m x ^ 2| ≤ M ^ 2 * (1 + |x| ^ k) ^ 2 := hsq1
    _ ≤ M ^ 2 * (2 * (1 + |x| ^ (2 * k))) :=
        mul_le_mul_of_nonneg_left hsq2 (sq_nonneg M)
    _ = (2 * M ^ 2) * (1 + |x| ^ (2 * k)) := by ring

/-- End-to-end importance sampling variance enclosure and convergence theorem: along monotone
tangency sequences `T_p` and `T_J` with dense unions in `ℝ`, the sequential compound bounds on
`normConst φ_p`, `momentIntegral m φ_p`, and `momentIntegral (fun x ↦ m x ^ 2) φ_J` produce
variance bounds `isVarLowerBound` and `isVarUpperBound` that bracket both the estimator variance
`Var[isUnbiasedEst ...]` and its mean squared error at every iteration `n : ℕ`, and converge to the
exact variance as `n → ∞`. -/
theorem tendsto_isVarBounds_variance {φ_p β_p ν_p φ_J β_J ν_J q m : ℝ → ℝ}
    {N : ℕ} (hN : 0 < N) (hq : IsProposalDensity q)
    (hβ_p : HasMajorantCurvature φ_p β_p) (hν_p : HasMinorantCurvature φ_p ν_p)
    (hβ_p_bdd : ∀ K : Set ℝ, IsCompact K → BddAbove (β_p '' K))
    (hβ_J : HasMajorantCurvature φ_J β_J) (hν_J : HasMinorantCurvature φ_J ν_J)
    (hβ_J_bdd : ∀ K : Set ℝ, IsCompact K → BddAbove (β_J '' K))
    (hratio : ∀ x : ℝ, unnormLogDensity φ_J x = unnormLogDensity φ_p x ^ 2 / q x)
    (hm : AEStronglyMeasurable m volume) {C : ℝ} {k : ℕ}
    (hbound : ∀ x : ℝ, |m x| ≤ C * (1 + |x| ^ k))
    {T_p T_J : ℕ → Finset ℝ}
    (hT_p : ∀ n : ℕ, (T_p n).Nonempty) (hmono_p : Monotone T_p)
    (hdense_p : Dense (⋃ n : ℕ, (T_p n : Set ℝ)))
    (hT_J : ∀ n : ℕ, (T_J n).Nonempty) (hmono_J : Monotone T_J)
    (hdense_J : Dense (⋃ n : ℕ, (T_J n : Set ℝ))) :
    let p := unnormLogDensity φ_p
    let Z := normConst φ_p
    let Z_lo := fun n : ℕ ↦ compoundLowerBound (fun _ ↦ 1) φ_p β_p ν_p (T_p n) (hT_p n)
    let Z_hi := fun n : ℕ ↦ compoundUpperBound (fun _ ↦ 1) φ_p β_p ν_p (T_p n) (hT_p n)
    let I_lo := fun n : ℕ ↦ compoundLowerBound m φ_p β_p ν_p (T_p n) (hT_p n)
    let I_hi := fun n : ℕ ↦ compoundUpperBound m φ_p β_p ν_p (T_p n) (hT_p n)
    let J_lo := fun n : ℕ ↦ compoundLowerBound (fun x ↦ m x ^ 2) φ_J β_J ν_J (T_J n) (hT_J n)
    let J_hi := fun n : ℕ ↦ compoundUpperBound (fun x ↦ m x ^ 2) φ_J β_J ν_J (T_J n) (hT_J n)
    0 < Z ∧ (∀ n : ℕ, 0 < Z_lo n) ∧
      (∀ n : ℕ,
        isVarLowerBound N (Z_lo n) (Z_hi n) (I_lo n) (I_hi n) (J_lo n) ≤
            variance (isUnbiasedEst m p q Z N) (isSampleMeasure q N) ∧
          variance (isUnbiasedEst m p q Z N) (isSampleMeasure q N) ≤
            isVarUpperBound N (Z_lo n) (Z_hi n) (I_lo n) (I_hi n) (J_hi n)) ∧
      Tendsto (fun n : ℕ ↦ isVarLowerBound N (Z_lo n) (Z_hi n) (I_lo n) (I_hi n) (J_lo n))
        atTop (𝓝 (variance (isUnbiasedEst m p q Z N) (isSampleMeasure q N))) ∧
      Tendsto (fun n : ℕ ↦ isVarUpperBound N (Z_lo n) (Z_hi n) (I_lo n) (I_hi n) (J_hi n))
        atTop (𝓝 (variance (isUnbiasedEst m p q Z N) (isSampleMeasure q N))) := by
  intro p Z Z_lo Z_hi I_lo I_hi J_lo J_hi
  have hZ_pos : 0 < Z := normConst_pos_of_curvatures hβ_p hν_p
  have hZ_lo_pos : ∀ n : ℕ, 0 < Z_lo n := fun n ↦
    compoundLowerBound_const_one_pos hβ_p hν_p (hT_p n)
  have hm2 : AEStronglyMeasurable (fun x : ℝ ↦ m x ^ 2) volume :=
    (continuous_pow 2).comp_aestronglyMeasurable hm
  have hbound2 : ∀ x : ℝ, |m x ^ 2| ≤ (2 * max C 0 ^ 2) * (1 + |x| ^ (2 * k)) :=
    sq_abs_bound_of_abs_bound hbound
  have hp_meas : AEStronglyMeasurable p volume :=
    (Real.continuous_exp.comp hβ_p.1.continuous.neg).aestronglyMeasurable
  have hJ_eq_fn : (fun x : ℝ ↦ m x ^ 2 * p x ^ 2 / q x) =
      fun x : ℝ ↦ m x ^ 2 * unnormLogDensity φ_J x := by
    ext x; dsimp only [p]; rw [hratio x, mul_div_assoc]
  have hJ_int : Integrable (fun x : ℝ ↦ m x ^ 2 * p x ^ 2 / q x) := by
    rw [hJ_eq_fn]; exact integrable_mul_unnormLogDensity hν_J hm2 hbound2
  have hJ_val : (∫ x : ℝ, m x ^ 2 * p x ^ 2 / q x) = momentIntegral (fun x ↦ m x ^ 2) φ_J := by
    rw [hJ_eq_fn, ← momentIntegral_def]
  have hbracket : ∀ n : ℕ,
      isVarLowerBound N (Z_lo n) (Z_hi n) (I_lo n) (I_hi n) (J_lo n) ≤
          variance (isUnbiasedEst m p q Z N) (isSampleMeasure q N) ∧
        variance (isUnbiasedEst m p q Z N) (isSampleMeasure q N) ≤
          isVarUpperBound N (Z_lo n) (Z_hi n) (I_lo n) (I_hi n) (J_hi n) := fun n ↦ by
    have hZ_bd := compoundLowerBound_le_momentIntegral_le_compoundUpperBound hβ_p hν_p (hT_p n)
      (f := fun _ : ℝ ↦ 1) continuous_const.aestronglyMeasurable
      (C := 1) (k := 0) (fun _ ↦ by norm_num)
    rw [momentIntegral_const_one] at hZ_bd
    have hI_bd := compoundLowerBound_le_momentIntegral_le_compoundUpperBound hβ_p hν_p (hT_p n)
      hm hbound
    have hJ_bd := compoundLowerBound_le_momentIntegral_le_compoundUpperBound hβ_J hν_J (hT_J n)
      hm2 hbound2
    rw [← hJ_val] at hJ_bd
    exact isVarLowerBound_le_variance_and_variance_le_isVarUpperBound hN hq hm hp_meas hJ_int
      (hZ_lo_pos n) hZ_bd.1 hZ_bd.2 hI_bd.1 hI_bd.2 hJ_bd.1 hJ_bd.2
  obtain ⟨hZ_lo_t, hZ_hi_t⟩ := tendsto_compoundBounds_const_one hβ_p hν_p hβ_p_bdd
    hT_p hmono_p hdense_p
  obtain ⟨hI_lo_t, hI_hi_t⟩ := tendsto_compoundBounds_of_abs_le hβ_p hν_p hβ_p_bdd
    hT_p hmono_p hdense_p hm hbound
  obtain ⟨hJ_lo_t, hJ_hi_t⟩ := tendsto_compoundBounds_of_abs_le hβ_J hν_J hβ_J_bdd
    hT_J hmono_J hdense_J hm2 hbound2
  set I := momentIntegral m φ_p
  set J := momentIntegral (fun x ↦ m x ^ 2) φ_J
  have hJ_nn : 0 ≤ J := by
    rw [← hJ_val]
    exact integral_nonneg fun x ↦ div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hq.nonneg x)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNZ_ne : (N : ℝ) * Z ^ 2 ≠ 0 := (mul_pos hN_pos (sq_pos_of_pos hZ_pos)).ne'
  have hvar_eq : variance (isUnbiasedEst m p q Z N) (isSampleMeasure q N) =
      ((N : ℝ) * Z ^ 2)⁻¹ * J - I ^ 2 / ((N : ℝ) * Z ^ 2) := by
    rw [variance_isUnbiasedEst hN hq hZ_pos hm hp_meas hJ_int, hJ_val,
      show (∫ u : ℝ, m u * p u) = I from rfl]
    field_simp [hN_pos.ne', hZ_pos.ne']
  have hlo_t : Tendsto (fun n : ℕ ↦ isVarLowerBound N (Z_lo n) (Z_hi n) (I_lo n) (I_hi n) (J_lo n))
      atTop (𝓝 (variance (isUnbiasedEst m p q Z N) (isSampleMeasure q N))) := by
    rw [hvar_eq]
    have h1 : Tendsto (fun n : ℕ ↦ ((N : ℝ) * Z_hi n ^ 2)⁻¹ * max (J_lo n) 0) atTop
        (𝓝 (((N : ℝ) * Z ^ 2)⁻¹ * max J 0)) :=
      (((tendsto_const_nhds.mul (hZ_hi_t.pow 2)).inv₀ hNZ_ne).mul
        (hJ_lo_t.max tendsto_const_nhds))
    have h2 : Tendsto (fun n : ℕ ↦ max (|I_lo n|) (|I_hi n|) ^ 2 / ((N : ℝ) * Z_lo n ^ 2)) atTop
        (𝓝 (max (|I|) (|I|) ^ 2 / ((N : ℝ) * Z ^ 2))) :=
      ((hI_lo_t.abs.max hI_hi_t.abs).pow 2).div
        (tendsto_const_nhds.mul (hZ_lo_t.pow 2)) hNZ_ne
    have hlim_eq : ((N : ℝ) * Z ^ 2)⁻¹ * max J 0 - max (|I|) (|I|) ^ 2 / ((N : ℝ) * Z ^ 2) =
        ((N : ℝ) * Z ^ 2)⁻¹ * J - I ^ 2 / ((N : ℝ) * Z ^ 2) := by
      rw [max_eq_left hJ_nn, max_self, sq_abs]
    simpa only [isVarLowerBound_apply, hlim_eq] using h1.sub h2
  have hhi_t : Tendsto (fun n : ℕ ↦ isVarUpperBound N (Z_lo n) (Z_hi n) (I_lo n) (I_hi n) (J_hi n))
      atTop (𝓝 (variance (isUnbiasedEst m p q Z N) (isSampleMeasure q N))) := by
    rw [hvar_eq]
    have h1 : Tendsto (fun n : ℕ ↦ ((N : ℝ) * Z_lo n ^ 2)⁻¹ * J_hi n) atTop
        (𝓝 (((N : ℝ) * Z ^ 2)⁻¹ * J)) :=
      ((tendsto_const_nhds.mul (hZ_lo_t.pow 2)).inv₀ hNZ_ne).mul hJ_hi_t
    have h2 : Tendsto
        (fun n : ℕ ↦ max 0 (max (I_lo n) (-I_hi n)) ^ 2 / ((N : ℝ) * Z_hi n ^ 2)) atTop
        (𝓝 (max 0 (max I (-I)) ^ 2 / ((N : ℝ) * Z ^ 2))) :=
      ((tendsto_const_nhds.max (hI_lo_t.max hI_hi_t.neg)).pow 2).div
        (tendsto_const_nhds.mul (hZ_hi_t.pow 2)) hNZ_ne
    have hlim_eq : ((N : ℝ) * Z ^ 2)⁻¹ * J - max 0 (max I (-I)) ^ 2 / ((N : ℝ) * Z ^ 2) =
        ((N : ℝ) * Z ^ 2)⁻¹ * J - I ^ 2 / ((N : ℝ) * Z ^ 2) := by
      rw [← abs_eq_max_neg, max_eq_right (abs_nonneg I), sq_abs]
    simpa only [isVarUpperBound_apply, hlim_eq] using h1.sub h2
  exact ⟨hZ_pos, hZ_lo_pos, hbracket, hlo_t, hhi_t⟩

/-- Concrete non-degenerate synthesis on the two-observation Bayesian logistic regression
benchmark (`A = 1`, `s = 6 / 5`, `J = 2`, binary labels `y = ![1, -1]`, nonzero feature weights
`w = ![1, 2]`, Gaussian proposal `q = gaussDensity 2 (Real.sqrt (3 / 2))`, second-moment test
function `m = monomialFun 2`, sample size `N = 20`, and `t₁ = 1` dyadic tangency sequence
`dyadicTangencySeq 1`), verifying joint non-vacuity of all standing hypotheses, nonconstant
majorant curvature, step-by-step variance and MSE bracketing, and convergence of both bounds to
`Var[isUnbiasedEst (monomialFun 2) p q Z 20; isSampleMeasure q 20]`. -/
theorem bayesianLogistic_variance_bounds_converge_benchmark :
    let y : Fin 2 → ℝ := ![1, -1]
    let w : Fin 2 → ℝ := ![1, 2]
    let φ_p := bayesianLogisticPotential 1 (6 / 5) y w
    let β_p := bayesianLogisticBeta (6 / 5) y w
    let ν_p := bayesianLogisticNu (6 / 5)
    let φ_J := bayesianLogisticRatioPotential 1 (6 / 5) 2 (3 / 2) y w
    let β_J := bayesianLogisticRatioBeta (6 / 5) (3 / 2) y w
    let ν_J := bayesianLogisticRatioNu (6 / 5) (3 / 2)
    let p := bayesianLogisticDensity 1 (6 / 5) y w
    let q := gaussDensity 2 (Real.sqrt (3 / 2))
    let m := monomialFun 2
    let Z := ∫ x : ℝ, p x
    let T := dyadicTangencySeq 1
    ∃ hT : ∀ n : ℕ, (T n).Nonempty,
      (∀ j : Fin 2, y j = 1 ∨ y j = -1) ∧ (∀ j : Fin 2, w j ≠ 0) ∧
      β_p 0 ≠ β_p 3 ∧ IsProposalDensity q ∧ 0 < Z ∧ T 0 = {1} ∧ Monotone T ∧
      Dense (⋃ n : ℕ, (T n : Set ℝ)) ∧
      (∀ n : ℕ,
        let Z_lo := compoundLowerBound (fun _ ↦ 1) φ_p β_p ν_p (T n) (hT n)
        let Z_hi := compoundUpperBound (fun _ ↦ 1) φ_p β_p ν_p (T n) (hT n)
        let I_lo := compoundLowerBound m φ_p β_p ν_p (T n) (hT n)
        let I_hi := compoundUpperBound m φ_p β_p ν_p (T n) (hT n)
        let J_lo := compoundLowerBound (fun x ↦ m x ^ 2) φ_J β_J ν_J (T n) (hT n)
        let J_hi := compoundUpperBound (fun x ↦ m x ^ 2) φ_J β_J ν_J (T n) (hT n)
        isVarLowerBound 20 Z_lo Z_hi I_lo I_hi J_lo ≤
            variance (isUnbiasedEst m p q Z 20) (isSampleMeasure q 20) ∧
          variance (isUnbiasedEst m p q Z 20) (isSampleMeasure q 20) ≤
            isVarUpperBound 20 Z_lo Z_hi I_lo I_hi J_hi) ∧
      Tendsto (fun n : ℕ ↦
          isVarLowerBound 20
            (compoundLowerBound (fun _ ↦ 1) φ_p β_p ν_p (T n) (hT n))
            (compoundUpperBound (fun _ ↦ 1) φ_p β_p ν_p (T n) (hT n))
            (compoundLowerBound m φ_p β_p ν_p (T n) (hT n))
            (compoundUpperBound m φ_p β_p ν_p (T n) (hT n))
            (compoundLowerBound (fun x ↦ m x ^ 2) φ_J β_J ν_J (T n) (hT n)))
        atTop (𝓝 (variance (isUnbiasedEst m p q Z 20) (isSampleMeasure q 20))) ∧
      Tendsto (fun n : ℕ ↦
          isVarUpperBound 20
            (compoundLowerBound (fun _ ↦ 1) φ_p β_p ν_p (T n) (hT n))
            (compoundUpperBound (fun _ ↦ 1) φ_p β_p ν_p (T n) (hT n))
            (compoundLowerBound m φ_p β_p ν_p (T n) (hT n))
            (compoundUpperBound m φ_p β_p ν_p (T n) (hT n))
            (compoundUpperBound (fun x ↦ m x ^ 2) φ_J β_J ν_J (T n) (hT n)))
        atTop (𝓝 (variance (isUnbiasedEst m p q Z 20) (isSampleMeasure q 20))) := by
  intro y w φ_p β_p ν_p φ_J β_J ν_J p q m Z T
  obtain ⟨hT0, hT, hmono, hdense⟩ := dyadicTangencySeq_spec 1
  have hs : (0 : ℝ) < 6 / 5 := by norm_num
  have hθ : (6 / 5 : ℝ) ^ 2 / 2 < 3 / 2 := by norm_num
  have hθ_pos : (0 : ℝ) < 3 / 2 := by norm_num
  have hq : IsProposalDensity q :=
    isProposalDensity_gaussDensity (Real.sqrt_pos.mpr hθ_pos) 2
  have hp_eq : unnormLogDensity φ_p = p :=
    funext fun x ↦ unnormLogDensity_bayesianLogisticPotential one_pos (6 / 5) y w x
  have hZ_eq : normConst φ_p = Z := by
    dsimp only [Z]; rw [normConst_def, hp_eq]
  have hratio : ∀ x : ℝ, unnormLogDensity φ_J x = unnormLogDensity φ_p x ^ 2 / q x := fun x ↦ by
    rw [hp_eq]
    exact unnormLogDensity_bayesianLogisticRatioPotential one_pos hθ_pos (6 / 5) 2 y w x
  have hβ_p : HasMajorantCurvature φ_p β_p :=
    hasMajorantCurvature_bayesianLogisticPotential 1 hs y w
  have hν_p : HasMinorantCurvature φ_p ν_p :=
    hasMinorantCurvature_bayesianLogisticPotential 1 hs y w
  have hβ_J : HasMajorantCurvature φ_J β_J :=
    hasMajorantCurvature_bayesianLogisticRatioPotential 1 hs hθ 2 y w
  have hν_J : HasMinorantCurvature φ_J ν_J :=
    hasMinorantCurvature_bayesianLogisticRatioPotential 1 hs hθ 2 y w
  have hm : AEStronglyMeasurable m volume := by
    dsimp only [m]; rw [monomialFun_def]; exact (continuous_pow 2).aestronglyMeasurable
  have hmain := tendsto_isVarBounds_variance (by decide : 0 < 20) hq hβ_p hν_p
    (fun _ hK ↦ hK.bddAbove_image (continuous_bayesianLogisticBeta (6 / 5) y w).continuousOn)
    hβ_J hν_J
    (fun _ hK ↦
      hK.bddAbove_image (continuous_bayesianLogisticRatioBeta (6 / 5) (3 / 2) y w).continuousOn)
    hratio hm (abs_monomialFun_le 2) hT hmono hdense hT hmono hdense
  dsimp only at hmain
  rw [hp_eq, hZ_eq] at hmain
  have hy_bin : ∀ j : Fin 2, y j = 1 ∨ y j = -1 := fun j ↦ by
    fin_cases j <;> simp [y]
  have hw_nz : ∀ j : Fin 2, w j ≠ 0 := fun j ↦ by
    fin_cases j <;> simp [w]
  have hβ_nonconst : β_p 0 ≠ β_p 3 := by
    dsimp only [β_p, y, w]
    rw [bayesianLogisticBeta_apply, bayesianLogisticBeta_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, one_mul, neg_mul]
    rw [logisticPsi_zero]
    have hlt3 : logisticPsi 3 < 1 / 4 := by
      rw [logisticPsi_of_ne_zero (by norm_num : (3 : ℝ) ≠ 0)]
      have hinv_lt : (1 + Real.exp (-3 : ℝ))⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-3 : ℝ)])
      linarith
    have hle6 : logisticPsi (-(2 * 3)) ≤ 1 / 4 := logisticPsi_le _
    norm_num at hlt3 hle6 ⊢
    linarith
  exact ⟨hT, hy_bin, hw_nz, hβ_nonconst, hq, hmain.1, hT0, hmono, hdense,
    hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2⟩

end EndToEndSynthesis

end Papers.arxiv_2512_01761
