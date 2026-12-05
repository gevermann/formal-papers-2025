module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eleanor Jones and Yuji Nakatsukasa, "SubApSnap: Solving parameter-dependent linear systems with a
snapshot and subsampling", arXiv:2510.04825v1 (submitted 2025-10-06, announced 2025-10-07),
https://arxiv.org/abs/2510.04825v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_04825.GeneralBounds

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Parameter-Perturbation Quasi-Optimality Bounds for SubApSnap

Formalization of Section 5.2 (`\label{sec:ptheory}`) and Footnote 6 (Section 5.3) of Jones and
Nakatsukasa (`arXiv:2510.04825`, published `2025-10-06`):

1. **Weyl singular-value stability (`abs_minSingularValue_sub_le`)**: the minimum singular value
   `Matrix.minSingularValue` is `1`-Lipschitz in the Euclidean spectral operator norm `‖·‖₂`.
2. **Polar perturbation stability for `S * U(p)`**: combining Ren-Cang Li's thin polar factor
   perturbation theorem (`Matrix.l2_opNorm_thinPolarFactor_sub_le_three_div`) with `‖Q_X‖₂ ≤ 1`
   gives `‖S U(p₀) - S U(p_*)‖₂ ≤ (3 / σ_min(A(p₀) Q_X)) * ‖S‖₂ * ‖A(p₀) - A(p_*)‖₂`.
3. **Local parameter-perturbation theorem (`thm:First_bound` and Footnote 6)**:
   - Weighted / general `S` (`subApSnap_perturbation_bound_weighted`): under
     `σ_min(S U(p₀)) > C ‖S‖₂ δ` (`C = 3 / σ_min(A(p₀) Q_X)` and `‖A(p_*) - A(p₀)‖₂ ≤ δ`),
     `‖B(p_*) c_hat - b_*‖₂ ≤ (‖S‖₂ / (σ_min(S U(p₀)) - C ‖S‖₂ δ)) * ‖B(p_*) c_opt - b_*‖₂`.
   - Subsampling `S` (`thm_first_bound`, `thm_first_bound_ratio`): under
     `σ_min(S U(p₀)) > C δ` and `IsSubsamplingMatrix S`,
     `‖B(p_*) c_hat - b_*‖₂ / ‖B(p_*) c_opt - b_*‖₂ ≤ 1 / (σ_min(S U(p₀)) - C δ)`.
     Full column rank of `B(p_*) = A(p_*) Q_X` is deduced automatically from
     `σ_min(S U(p₀)) ≤ ‖S‖₂` and `C δ < 1`.
4. **Global Lipschitz bounds (`cor:maincor`)**:
   - Closest-snapshot bound (`eqn:boundclosest`, eq. `(5.5)`):
     `cor_maincor_closest`, `cor_maincor_closest_ratio`.
   - Repaired global constant bound (`eq:bound1`, eq. `(5.6)`):
     `cor_maincor_global`, `cor_maincor_global_ratio`, and Footnote 6 weighted versions
     `cor_maincor_global_weighted`, `cor_maincor_global_weighted_ratio`.

Non-vacuity witnesses and the compiling `Fin 2 × Fin 2` counterexample to the literal line-933
`p_{i\star}` hypothesis in `cor:maincor` live in
`Papers.arxiv_2510_04825.PerturbationWitnesses`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_04825`:

- `abs_minSingularValue_sub_le`, `minSingularValue_sub_le_minSingularValue`,
  `l2_opNorm_sub_subsampled_thinPolarFactor_le`.
- `subApSnap_perturbation_bound_weighted`, `subApSnap_ratio_perturbation_bound_weighted`,
  `thm_first_bound`, `thm_first_bound_ratio`.
- `cor_maincor_closest`, `cor_maincor_closest_ratio`, `cor_maincor_global_weighted`,
  `cor_maincor_global_weighted_ratio`, `cor_maincor_global`, `cor_maincor_global_ratio`.

## Source correspondence

- `main.tex` (`arXiv:2510.04825`, published `2025-10-06`):
  - Theorem `\label{thm:First_bound}` (lines 857–906): `thm_first_bound`, `thm_first_bound_ratio`,
    `l2_opNorm_sub_subsampled_thinPolarFactor_le`.
  - Corollary `\label{cor:maincor}` eq. `(5.5)` (`\label{eqn:boundclosest}`, lines 915–921):
    `cor_maincor_closest`, `cor_maincor_closest_ratio`.
  - Corollary `\label{cor:maincor}` eq. `(5.6)` (`\label{eq:bound1}`, lines 925–935, with
    repaired condition from line 951): `cor_maincor_global`, `cor_maincor_global_ratio`.
  - Footnote 6 (lines 1014–1021, weighted `S`): `subApSnap_perturbation_bound_weighted`,
    `subApSnap_ratio_perturbation_bound_weighted`, `cor_maincor_global_weighted`,
    `cor_maincor_global_weighted_ratio`.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2510_04825

/-! ### 1. Weyl Minimum-Singular-Value Stability and Polar Perturbation Step -/

section WeylAndPolar

variable {𝕜 m n r s : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype r] [Fintype s]

/-- **Weyl's perturbation bound for `Matrix.minSingularValue`**: for any `A, B : Matrix m n 𝕜`,
`|σ_min(A) - σ_min(B)| ≤ ‖A - B‖₂`. -/
theorem abs_minSingularValue_sub_le [DecidableEq n] (A B : Matrix m n 𝕜) :
    |A.minSingularValue - B.minSingularValue| ≤ ‖A - B‖ := by
  rw [Matrix.minSingularValue_def, Matrix.minSingularValue_def]
  have h := LinearMap.abs_singularValues_sub_singularValues_le A.toEuclideanLin B.toEuclideanLin
    (Fintype.card n - 1)
  exact h.trans_eq (by rw [← map_sub]; rfl)

/-- Lower Weyl stability inequality: `σ_min(B) - ‖A - B‖₂ ≤ σ_min(A)`. -/
theorem minSingularValue_sub_le_minSingularValue [DecidableEq n] (A B : Matrix m n 𝕜) :
    B.minSingularValue - ‖A - B‖ ≤ A.minSingularValue := by
  have h := (abs_le.mp (abs_minSingularValue_sub_le A B)).1
  linarith

/-- **Subsampled thin-polar factor perturbation bound**: for `Q_X` with unitary columns
(`Q_Xᴴ * Q_X = 1`) and full-column-rank `A₀ * Q_X` and `A_* * Q_X`,
`‖S * (A₀ * Q_X).thinPolarFactor - S * (A_* * Q_X).thinPolarFactor‖₂ ≤
  (3 / σ_min(A₀ * Q_X)) * ‖S‖₂ * ‖A₀ - A_*‖₂`. -/
theorem l2_opNorm_sub_subsampled_thinPolarFactor_le [DecidableEq n] [DecidableEq r]
    {Q_X : Matrix n r 𝕜} (hQ : Q_X.IsUnitaryCols) (S : Matrix s n 𝕜) (A₀ AStar : Matrix n n 𝕜)
    (hσ₀ : 0 < (A₀ * Q_X).minSingularValue) (hσStar : 0 < (AStar * Q_X).minSingularValue) :
    ‖S * (A₀ * Q_X).thinPolarFactor - S * (AStar * Q_X).thinPolarFactor‖ ≤
      (3 / (A₀ * Q_X).minSingularValue) * ‖S‖ * ‖A₀ - AStar‖ := by
  let U₀ := (A₀ * Q_X).thinPolarFactor
  let UStar := (AStar * Q_X).thinPolarFactor
  have hfac : S * U₀ - S * UStar = S * (U₀ - UStar) := by rw [Matrix.mul_sub]
  have hQ_le : ‖Q_X‖ ≤ 1 := isUnitaryCols_l2_opNorm_le_one hQ
  have hBdiff : ‖A₀ * Q_X - AStar * Q_X‖ ≤ ‖A₀ - AStar‖ := by
    calc ‖A₀ * Q_X - AStar * Q_X‖ = ‖(A₀ - AStar) * Q_X‖ := by rw [Matrix.sub_mul]
      _ ≤ ‖A₀ - AStar‖ * ‖Q_X‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖A₀ - AStar‖ * 1 := mul_le_mul_of_nonneg_left hQ_le (norm_nonneg _)
      _ = ‖A₀ - AStar‖ := mul_one _
  have hpolar : ‖U₀ - UStar‖ ≤ (3 / (A₀ * Q_X).minSingularValue) * ‖A₀ * Q_X - AStar * Q_X‖ :=
    Matrix.l2_opNorm_thinPolarFactor_sub_le_three_div hσ₀ hσStar
  calc ‖S * U₀ - S * UStar‖ = ‖S * (U₀ - UStar)‖ := by rw [hfac]
    _ ≤ ‖S‖ * ‖U₀ - UStar‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖S‖ * ((3 / (A₀ * Q_X).minSingularValue) * ‖A₀ - AStar‖) :=
        mul_le_mul_of_nonneg_left
          (hpolar.trans (mul_le_mul_of_nonneg_left hBdiff (by positivity))) (norm_nonneg S)
    _ = (3 / (A₀ * Q_X).minSingularValue) * ‖S‖ * ‖A₀ - AStar‖ := by ring

end WeylAndPolar

/-! ### 2. `thm:First_bound` and Weighted Footnote 6 Bound -/

section FirstBound

variable {𝕜 s n r : Type*} [RCLike 𝕜] [Fintype s] [Fintype n] [Fintype r]
variable [DecidableEq n] [DecidableEq r]

private lemma minSingularValue_perturbation_pos {Q_X : Matrix n r 𝕜} (hQ : Q_X.IsUnitaryCols)
    (S : Matrix s n 𝕜) {A₀ AStar : Matrix n n 𝕜} {δ : ℝ} (hA : ‖AStar - A₀‖ ≤ δ)
    (hσ₀ : 0 < (A₀ * Q_X).minSingularValue)
    (hcond : (3 / (A₀ * Q_X).minSingularValue) * ‖S‖ * δ <
      (S * (A₀ * Q_X).thinPolarFactor).minSingularValue) :
    0 < (AStar * Q_X).minSingularValue ∧
      (S * (A₀ * Q_X).thinPolarFactor).minSingularValue -
        (3 / (A₀ * Q_X).minSingularValue) * ‖S‖ * δ ≤
      (S * (AStar * Q_X).thinPolarFactor).minSingularValue := by
  let B₀ := A₀ * Q_X
  let BStar := AStar * Q_X
  let U₀ := B₀.thinPolarFactor
  let UStar := BStar.thinPolarFactor
  have hinj₀ : Function.Injective B₀.mulVec :=
    (Matrix.mulVec_injective_of_minSingularValue_pos hσ₀).2
  have hU₀ : U₀.IsUnitaryCols := B₀.isUnitaryCols_thinPolarFactor_of_mulVec_injective hinj₀
  have hδ_nn : 0 ≤ δ := (norm_nonneg (AStar - A₀)).trans hA
  have hC_pos : 0 < 3 / B₀.minSingularValue := div_pos (by norm_num) hσ₀
  have hSU₀_le : (S * U₀).minSingularValue ≤ ‖S‖ := by
    calc (S * U₀).minSingularValue ≤ ‖S * U₀‖ := (S * U₀).minSingularValue_le_opNorm
      _ ≤ ‖S‖ * ‖U₀‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖S‖ * 1 := mul_le_mul_of_nonneg_left (isUnitaryCols_l2_opNorm_le_one hU₀) (norm_nonneg S)
      _ = ‖S‖ := mul_one _
  have hS_pos : 0 < ‖S‖ := by
    have hnn : 0 ≤ (3 / B₀.minSingularValue) * ‖S‖ * δ :=
      mul_nonneg (mul_nonneg hC_pos.le (norm_nonneg S)) hδ_nn
    exact (hnn.trans_lt hcond).trans_le hSU₀_le
  have hCδ_lt : (3 / B₀.minSingularValue) * δ < 1 := by
    have hmul : ((3 / B₀.minSingularValue) * δ) * ‖S‖ < 1 * ‖S‖ := by
      simpa only [one_mul, mul_assoc, mul_comm ‖S‖ δ] using hcond.trans_le hSU₀_le
    exact lt_of_mul_lt_mul_right hmul (norm_nonneg S)
  have hδ_lt : δ < B₀.minSingularValue := by
    have h3 : 3 * δ < B₀.minSingularValue := by
      have hmul := mul_lt_mul_of_pos_left hCδ_lt hσ₀
      rw [mul_one, ← mul_assoc, mul_div_cancel₀ _ hσ₀.ne'] at hmul
      exact hmul
    linarith
  have hBdiff : ‖BStar - B₀‖ ≤ δ := by
    calc ‖BStar - B₀‖ = ‖(AStar - A₀) * Q_X‖ := by simp only [BStar, B₀, Matrix.sub_mul]
      _ ≤ ‖AStar - A₀‖ * ‖Q_X‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ δ * 1 := mul_le_mul hA (isUnitaryCols_l2_opNorm_le_one hQ) (norm_nonneg Q_X) hδ_nn
      _ = δ := mul_one _
  have hσStar : 0 < BStar.minSingularValue := by
    have hweyl := minSingularValue_sub_le_minSingularValue BStar B₀
    linarith
  have hUdiff : ‖S * U₀ - S * UStar‖ ≤ (3 / B₀.minSingularValue) * ‖S‖ * δ := by
    calc ‖S * U₀ - S * UStar‖
        ≤ (3 / B₀.minSingularValue) * ‖S‖ * ‖A₀ - AStar‖ :=
          l2_opNorm_sub_subsampled_thinPolarFactor_le hQ S A₀ AStar hσ₀ hσStar
      _ = (3 / B₀.minSingularValue) * ‖S‖ * ‖AStar - A₀‖ := by rw [norm_sub_rev]
      _ ≤ (3 / B₀.minSingularValue) * ‖S‖ * δ :=
          mul_le_mul_of_nonneg_left hA (mul_nonneg hC_pos.le (norm_nonneg S))
  have hSU_weyl : (S * U₀).minSingularValue - ‖S * UStar - S * U₀‖ ≤
      (S * UStar).minSingularValue :=
    minSingularValue_sub_le_minSingularValue (S * UStar) (S * U₀)
  rw [norm_sub_rev] at hSU_weyl
  exact ⟨hσStar, by linarith⟩

/-- **Weighted parameter-perturbation theorem**: for arbitrary `S : Matrix s n 𝕜` (such as
leverage-score weighted subsampling), if `‖A_* - A₀‖₂ ≤ δ`, `0 < σ_min(A₀ Q_X)`, and
`(3 / σ_min(A₀ Q_X)) * ‖S‖₂ * δ < σ_min(S U(p₀))`, then
`‖B(p_*) c_hat - b_*‖₂ ≤ (‖S‖₂ / (σ_min(S U(p₀)) - C ‖S‖₂ δ)) * ‖B(p_*) c_opt - b_*‖₂`. -/
theorem subApSnap_perturbation_bound_weighted {Q_X : Matrix n r 𝕜} (hQ : Q_X.IsUnitaryCols)
    (S : Matrix s n 𝕜) {A₀ AStar : Matrix n n 𝕜} (bStar : EuclideanSpace 𝕜 n) {δ : ℝ}
    (hA : ‖AStar - A₀‖ ≤ δ) (hσ₀ : 0 < (A₀ * Q_X).minSingularValue)
    (hcond : (3 / (A₀ * Q_X).minSingularValue) * ‖S‖ * δ <
      (S * (A₀ * Q_X).thinPolarFactor).minSingularValue)
    {cOpt cHat : EuclideanSpace 𝕜 r}
    (hcOpt : (AStar * Q_X).IsLeastSquaresSol bStar cOpt)
    (hcHat : (S * (AStar * Q_X)).IsLeastSquaresSol (S.toEuclideanLin bStar) cHat) :
    let C := 3 / (A₀ * Q_X).minSingularValue
    ‖(AStar * Q_X).toEuclideanLin cHat - bStar‖ ≤
      (‖S‖ / ((S * (A₀ * Q_X).thinPolarFactor).minSingularValue - C * ‖S‖ * δ)) *
        ‖(AStar * Q_X).toEuclideanLin cOpt - bStar‖ := by
  intro C
  obtain ⟨hσStar, hSU_lo⟩ := minSingularValue_perturbation_pos hQ S hA hσ₀ hcond
  have hdenom_pos : 0 < (S * (A₀ * Q_X).thinPolarFactor).minSingularValue - C * ‖S‖ * δ :=
    sub_pos.mpr hcond
  have hSUStar_pos : 0 < (S * (AStar * Q_X).thinPolarFactor).minSingularValue :=
    hdenom_pos.trans_le hSU_lo
  have hbound := subApSnap_bound_via_thinPolarFactor hσStar S bStar hSUStar_pos hcOpt hcHat
  have hdiv : ‖S‖ / (S * (AStar * Q_X).thinPolarFactor).minSingularValue ≤
      ‖S‖ / ((S * (A₀ * Q_X).thinPolarFactor).minSingularValue - C * ‖S‖ * δ) :=
    div_le_div_of_nonneg_left (norm_nonneg S) hdenom_pos hSU_lo
  exact hbound.trans (mul_le_mul_of_nonneg_right hdiv (norm_nonneg _))

/-- Quotient form of the weighted parameter-perturbation theorem when
`0 < ‖B(p_*) c_opt - b_*‖₂`. -/
theorem subApSnap_ratio_perturbation_bound_weighted {Q_X : Matrix n r 𝕜} (hQ : Q_X.IsUnitaryCols)
    (S : Matrix s n 𝕜) {A₀ AStar : Matrix n n 𝕜} (bStar : EuclideanSpace 𝕜 n) {δ : ℝ}
    (hA : ‖AStar - A₀‖ ≤ δ) (hσ₀ : 0 < (A₀ * Q_X).minSingularValue)
    (hcond : (3 / (A₀ * Q_X).minSingularValue) * ‖S‖ * δ <
      (S * (A₀ * Q_X).thinPolarFactor).minSingularValue)
    {cOpt cHat : EuclideanSpace 𝕜 r}
    (hcOpt : (AStar * Q_X).IsLeastSquaresSol bStar cOpt)
    (hcHat : (S * (AStar * Q_X)).IsLeastSquaresSol (S.toEuclideanLin bStar) cHat)
    (hbPos : 0 < ‖(AStar * Q_X).toEuclideanLin cOpt - bStar‖) :
    let C := 3 / (A₀ * Q_X).minSingularValue
    ‖(AStar * Q_X).toEuclideanLin cHat - bStar‖ / ‖(AStar * Q_X).toEuclideanLin cOpt - bStar‖ ≤
      ‖S‖ / ((S * (A₀ * Q_X).thinPolarFactor).minSingularValue - C * ‖S‖ * δ) :=
  (div_le_iff₀ hbPos).mpr
    (subApSnap_perturbation_bound_weighted hQ S bStar hA hσ₀ hcond hcOpt hcHat)

/-- **Local parameter-perturbation theorem**: if `S` is a subsampling matrix (`‖S‖₂ ≤ 1`),
`‖A(p_*) - A(p₀)‖₂ ≤ δ`, `0 < σ_min(A(p₀) Q_X)`, and `C * δ < σ_min(S U(p₀))` where
`C = 3 / σ_min(A(p₀) Q_X)`, then
`‖B(p_*) c_hat - b_*‖₂ ≤ (1 / (σ_min(S U(p₀)) - C * δ)) * ‖B(p_*) c_opt - b_*‖₂`. -/
theorem thm_first_bound {Q_X : Matrix n r 𝕜} (hQ : Q_X.IsUnitaryCols) {S : Matrix s n 𝕜}
    (hS : IsSubsamplingMatrix S) {A₀ AStar : Matrix n n 𝕜} (bStar : EuclideanSpace 𝕜 n) {δ : ℝ}
    (hA : ‖AStar - A₀‖ ≤ δ) (hσ₀ : 0 < (A₀ * Q_X).minSingularValue)
    (hcond : (3 / (A₀ * Q_X).minSingularValue) * δ <
      (S * (A₀ * Q_X).thinPolarFactor).minSingularValue)
    {cOpt cHat : EuclideanSpace 𝕜 r}
    (hcOpt : (AStar * Q_X).IsLeastSquaresSol bStar cOpt)
    (hcHat : (S * (AStar * Q_X)).IsLeastSquaresSol (S.toEuclideanLin bStar) cHat) :
    let C := 3 / (A₀ * Q_X).minSingularValue
    ‖(AStar * Q_X).toEuclideanLin cHat - bStar‖ ≤
      (1 / ((S * (A₀ * Q_X).thinPolarFactor).minSingularValue - C * δ)) *
        ‖(AStar * Q_X).toEuclideanLin cOpt - bStar‖ := by
  intro C
  have hδ_nn : 0 ≤ δ := (norm_nonneg (AStar - A₀)).trans hA
  have hC_nn : 0 ≤ C := by positivity
  have hS_le : ‖S‖ ≤ 1 := hS.l2_opNorm_le_one
  have hCS_le : C * ‖S‖ * δ ≤ C * δ := by
    calc C * ‖S‖ * δ ≤ C * 1 * δ := by gcongr
      _ = C * δ := by ring
  have hcond_w : C * ‖S‖ * δ < (S * (A₀ * Q_X).thinPolarFactor).minSingularValue :=
    hCS_le.trans_lt hcond
  have hbound := subApSnap_perturbation_bound_weighted hQ S bStar hA hσ₀ hcond_w hcOpt hcHat
  have hdenom_pos : 0 < (S * (A₀ * Q_X).thinPolarFactor).minSingularValue - C * δ :=
    sub_pos.mpr hcond
  have hfrac : ‖S‖ / ((S * (A₀ * Q_X).thinPolarFactor).minSingularValue - C * ‖S‖ * δ) ≤
      1 / ((S * (A₀ * Q_X).thinPolarFactor).minSingularValue - C * δ) :=
    div_le_div₀ zero_le_one hS_le hdenom_pos (by linarith)
  exact hbound.trans (mul_le_mul_of_nonneg_right hfrac (norm_nonneg _))

/-- Quotient form of the local parameter-perturbation theorem when
`0 < ‖(A(p_*) * Q_X) c_opt - b_*‖₂`. -/
theorem thm_first_bound_ratio {Q_X : Matrix n r 𝕜} (hQ : Q_X.IsUnitaryCols) {S : Matrix s n 𝕜}
    (hS : IsSubsamplingMatrix S) {A₀ AStar : Matrix n n 𝕜} (bStar : EuclideanSpace 𝕜 n) {δ : ℝ}
    (hA : ‖AStar - A₀‖ ≤ δ) (hσ₀ : 0 < (A₀ * Q_X).minSingularValue)
    (hcond : (3 / (A₀ * Q_X).minSingularValue) * δ <
      (S * (A₀ * Q_X).thinPolarFactor).minSingularValue)
    {cOpt cHat : EuclideanSpace 𝕜 r}
    (hcOpt : (AStar * Q_X).IsLeastSquaresSol bStar cOpt)
    (hcHat : (S * (AStar * Q_X)).IsLeastSquaresSol (S.toEuclideanLin bStar) cHat)
    (hbPos : 0 < ‖(AStar * Q_X).toEuclideanLin cOpt - bStar‖) :
    let C := 3 / (A₀ * Q_X).minSingularValue
    ‖(AStar * Q_X).toEuclideanLin cHat - bStar‖ / ‖(AStar * Q_X).toEuclideanLin cOpt - bStar‖ ≤
      1 / ((S * (A₀ * Q_X).thinPolarFactor).minSingularValue - C * δ) :=
  (div_le_iff₀ hbPos).mpr (thm_first_bound hQ hS bStar hA hσ₀ hcond hcOpt hcHat)

end FirstBound

/-! ### 3. `cor:maincor`: Global Lipschitz Bounds (Eqs. `(5.5)` and `(5.6)`) -/

section MainCor

variable {𝕜 P s n r ι : Type*} [RCLike 𝕜] [PseudoMetricSpace P]
variable [Fintype s] [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]

/-- **Pointwise Lipschitz residual bound**: under `L`-Lipschitz dependence of `A` on `Ω`, for
any `p_* ∈ Ω` and any snapshot parameter `snap iStar ∈ Ω` with `0 < σ_min(A(snap iStar) Q_X)`,
provided `Ctilde * δtilde < σ_min(S U(snap iStar))` where `Ctilde = 3 / σ_min(A(snap iStar) Q_X)`
and `δtilde = L * dist p_* (snap iStar)`,
`‖B(p_*) c_hat - b_*‖₂ ≤
  (1 / (σ_min(S U(snap iStar)) - Ctilde * δtilde)) * ‖B(p_*) c_opt - b_*‖₂`. -/
theorem cor_maincor_closest {Q_X : Matrix n r 𝕜} (hQ : Q_X.IsUnitaryCols) {S : Matrix s n 𝕜}
    (hS : IsSubsamplingMatrix S) {Ω : Set P} {A : P → Matrix n n 𝕜} {L : ℝ}
    (hLip : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖A x - A y‖ ≤ L * dist x y)
    (snap : ι → P) (hsnap : ∀ i : ι, snap i ∈ Ω) {pStar : P} (hpStar : pStar ∈ Ω) (iStar : ι)
    (bStar : EuclideanSpace 𝕜 n) (hσ₀ : 0 < (A (snap iStar) * Q_X).minSingularValue)
    (hcond : (3 / (A (snap iStar) * Q_X).minSingularValue) * (L * dist pStar (snap iStar)) <
      (S * (A (snap iStar) * Q_X).thinPolarFactor).minSingularValue)
    {cOpt cHat : EuclideanSpace 𝕜 r}
    (hcOpt : (A pStar * Q_X).IsLeastSquaresSol bStar cOpt)
    (hcHat : (S * (A pStar * Q_X)).IsLeastSquaresSol (S.toEuclideanLin bStar) cHat) :
    let δTilde := L * dist pStar (snap iStar)
    let CTilde := 3 / (A (snap iStar) * Q_X).minSingularValue
    ‖(A pStar * Q_X).toEuclideanLin cHat - bStar‖ ≤
      (1 / ((S * (A (snap iStar) * Q_X).thinPolarFactor).minSingularValue - CTilde * δTilde)) *
        ‖(A pStar * Q_X).toEuclideanLin cOpt - bStar‖ :=
  thm_first_bound hQ hS bStar (hLip pStar hpStar (snap iStar) (hsnap iStar)) hσ₀ hcond hcOpt hcHat

/-- Quotient form of the pointwise Lipschitz residual bound when
`0 < ‖(A(p_*) * Q_X) c_opt - b_*‖₂`. -/
theorem cor_maincor_closest_ratio {Q_X : Matrix n r 𝕜} (hQ : Q_X.IsUnitaryCols) {S : Matrix s n 𝕜}
    (hS : IsSubsamplingMatrix S) {Ω : Set P} {A : P → Matrix n n 𝕜} {L : ℝ}
    (hLip : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖A x - A y‖ ≤ L * dist x y)
    (snap : ι → P) (hsnap : ∀ i : ι, snap i ∈ Ω) {pStar : P} (hpStar : pStar ∈ Ω) (iStar : ι)
    (bStar : EuclideanSpace 𝕜 n) (hσ₀ : 0 < (A (snap iStar) * Q_X).minSingularValue)
    (hcond : (3 / (A (snap iStar) * Q_X).minSingularValue) * (L * dist pStar (snap iStar)) <
      (S * (A (snap iStar) * Q_X).thinPolarFactor).minSingularValue)
    {cOpt cHat : EuclideanSpace 𝕜 r}
    (hcOpt : (A pStar * Q_X).IsLeastSquaresSol bStar cOpt)
    (hcHat : (S * (A pStar * Q_X)).IsLeastSquaresSol (S.toEuclideanLin bStar) cHat)
    (hbPos : 0 < ‖(A pStar * Q_X).toEuclideanLin cOpt - bStar‖) :
    let δTilde := L * dist pStar (snap iStar)
    let CTilde := 3 / (A (snap iStar) * Q_X).minSingularValue
    ‖(A pStar * Q_X).toEuclideanLin cHat - bStar‖ /
        ‖(A pStar * Q_X).toEuclideanLin cOpt - bStar‖ ≤
      1 / ((S * (A (snap iStar) * Q_X).thinPolarFactor).minSingularValue - CTilde * δTilde) :=
  (div_le_iff₀ hbPos).mpr
    (cor_maincor_closest hQ hS hLip snap hsnap hpStar iStar bStar hσ₀ hcond hcOpt hcHat)

/-- **Weighted global Lipschitz bound**: for a nonempty finite snapshot grid covering `Ω` within
radius `h` with `L ≥ 0`, setting `σ_B_min = min_i σ_min(A(p_i) Q_X) > 0`,
`σ_SU_min = min_i σ_min(S U(p_i))`, `C_hat = 3 / σ_B_min`, `δ_hat = L * h`, whenever
`C_hat * ‖S‖₂ * δ_hat < σ_SU_min`, for every `p_* ∈ Ω`,
`‖B(p_*) c_hat - b_*‖₂ ≤ (‖S‖₂ / (σ_SU_min - C_hat * ‖S‖₂ * δ_hat)) * ‖B(p_*) c_opt - b_*‖₂`. -/
theorem cor_maincor_global_weighted [Fintype ι] [Nonempty ι] {Q_X : Matrix n r 𝕜}
    (hQ : Q_X.IsUnitaryCols) (S : Matrix s n 𝕜) {Ω : Set P} {A : P → Matrix n n 𝕜} {L h : ℝ}
    (hL : 0 ≤ L) (hLip : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖A x - A y‖ ≤ L * dist x y)
    (snap : ι → P) (hsnap : ∀ i : ι, snap i ∈ Ω)
    (hcover : ∀ p ∈ Ω, ∃ i : ι, dist p (snap i) ≤ h)
    (hσ_all : ∀ i : ι, 0 < (A (snap i) * Q_X).minSingularValue)
    (hcond :
      (3 / Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (A (snap i) * Q_X).minSingularValue)) *
        ‖S‖ * (L * h) <
      Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ (S * (A (snap i) * Q_X).thinPolarFactor).minSingularValue))
    {pStar : P} (hpStar : pStar ∈ Ω) (bStar : EuclideanSpace 𝕜 n)
    {cOpt cHat : EuclideanSpace 𝕜 r}
    (hcOpt : (A pStar * Q_X).IsLeastSquaresSol bStar cOpt)
    (hcHat : (S * (A pStar * Q_X)).IsLeastSquaresSol (S.toEuclideanLin bStar) cHat) :
    ‖(A pStar * Q_X).toEuclideanLin cHat - bStar‖ ≤
      (‖S‖ / (Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ (S * (A (snap i) * Q_X).thinPolarFactor).minSingularValue) -
        (3 / Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ (A (snap i) * Q_X).minSingularValue)) * ‖S‖ * (L * h))) *
        ‖(A pStar * Q_X).toEuclideanLin cOpt - bStar‖ := by
  let σBMin := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (A (snap i) * Q_X).minSingularValue)
  let σSUMin := Finset.univ.inf' Finset.univ_nonempty
    (fun i ↦ (S * (A (snap i) * Q_X).thinPolarFactor).minSingularValue)
  let CHat := 3 / σBMin
  let δHat := L * h
  obtain ⟨iStar, hiStar⟩ := hcover pStar hpStar
  have hσB_le : σBMin ≤ (A (snap iStar) * Q_X).minSingularValue :=
    Finset.inf'_le _ (Finset.mem_univ iStar)
  have hσB_pos : 0 < σBMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hσ_all i
  have hσSU_le : σSUMin ≤ (S * (A (snap iStar) * Q_X).thinPolarFactor).minSingularValue :=
    Finset.inf'_le _ (Finset.mem_univ iStar)
  have hCi_le : 3 / (A (snap iStar) * Q_X).minSingularValue ≤ CHat :=
    div_le_div_of_nonneg_left (by norm_num) hσB_pos hσB_le
  have hh_nn : 0 ≤ h := (dist_nonneg).trans hiStar
  have hδHat_nn : 0 ≤ δHat := mul_nonneg hL hh_nn
  have hA_diff : ‖A pStar - A (snap iStar)‖ ≤ δHat :=
    (hLip pStar hpStar (snap iStar) (hsnap iStar)).trans (mul_le_mul_of_nonneg_left hiStar hL)
  have hcond_i : (3 / (A (snap iStar) * Q_X).minSingularValue) * ‖S‖ * δHat <
      (S * (A (snap iStar) * Q_X).thinPolarFactor).minSingularValue := by
    have hmul : (3 / (A (snap iStar) * Q_X).minSingularValue) * ‖S‖ * δHat ≤
        CHat * ‖S‖ * δHat :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCi_le (norm_nonneg S)) hδHat_nn
    exact hmul.trans_lt (hcond.trans_le hσSU_le)
  have hbound := subApSnap_perturbation_bound_weighted hQ S bStar hA_diff (hσ_all iStar)
    hcond_i hcOpt hcHat
  have hdenom_pos : 0 < σSUMin - CHat * ‖S‖ * δHat := sub_pos.mpr hcond
  have hdenom_le : σSUMin - CHat * ‖S‖ * δHat ≤
      (S * (A (snap iStar) * Q_X).thinPolarFactor).minSingularValue -
        (3 / (A (snap iStar) * Q_X).minSingularValue) * ‖S‖ * δHat := by
    have hmul : (3 / (A (snap iStar) * Q_X).minSingularValue) * ‖S‖ * δHat ≤
        CHat * ‖S‖ * δHat :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCi_le (norm_nonneg S)) hδHat_nn
    linarith
  have hdiv :
      ‖S‖ / ((S * (A (snap iStar) * Q_X).thinPolarFactor).minSingularValue -
        (3 / (A (snap iStar) * Q_X).minSingularValue) * ‖S‖ * δHat) ≤
      ‖S‖ / (σSUMin - CHat * ‖S‖ * δHat) :=
    div_le_div_of_nonneg_left (norm_nonneg S) hdenom_pos hdenom_le
  exact hbound.trans (mul_le_mul_of_nonneg_right hdiv (norm_nonneg _))

/-- Quotient form of the weighted global Lipschitz bound when
`0 < ‖(A(p_*) * Q_X) c_opt - b_*‖₂`. -/
theorem cor_maincor_global_weighted_ratio [Fintype ι] [Nonempty ι] {Q_X : Matrix n r 𝕜}
    (hQ : Q_X.IsUnitaryCols) (S : Matrix s n 𝕜) {Ω : Set P} {A : P → Matrix n n 𝕜} {L h : ℝ}
    (hL : 0 ≤ L) (hLip : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖A x - A y‖ ≤ L * dist x y)
    (snap : ι → P) (hsnap : ∀ i : ι, snap i ∈ Ω)
    (hcover : ∀ p ∈ Ω, ∃ i : ι, dist p (snap i) ≤ h)
    (hσ_all : ∀ i : ι, 0 < (A (snap i) * Q_X).minSingularValue)
    (hcond :
      (3 / Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (A (snap i) * Q_X).minSingularValue)) *
        ‖S‖ * (L * h) <
      Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ (S * (A (snap i) * Q_X).thinPolarFactor).minSingularValue))
    {pStar : P} (hpStar : pStar ∈ Ω) (bStar : EuclideanSpace 𝕜 n)
    {cOpt cHat : EuclideanSpace 𝕜 r}
    (hcOpt : (A pStar * Q_X).IsLeastSquaresSol bStar cOpt)
    (hcHat : (S * (A pStar * Q_X)).IsLeastSquaresSol (S.toEuclideanLin bStar) cHat)
    (hbPos : 0 < ‖(A pStar * Q_X).toEuclideanLin cOpt - bStar‖) :
    ‖(A pStar * Q_X).toEuclideanLin cHat - bStar‖ /
        ‖(A pStar * Q_X).toEuclideanLin cOpt - bStar‖ ≤
      ‖S‖ / (Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ (S * (A (snap i) * Q_X).thinPolarFactor).minSingularValue) -
        (3 / Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ (A (snap i) * Q_X).minSingularValue)) * ‖S‖ * (L * h)) :=
  (div_le_iff₀ hbPos).mpr
    (cor_maincor_global_weighted hQ S hL hLip snap hsnap hcover hσ_all hcond hpStar bStar
      hcOpt hcHat)

/-- **Global constant Lipschitz bound**: for a subsampling matrix `S`, nonempty finite snapshot
grid `snap : ι → P` in `Ω` covering `Ω` within radius `h` (`L ≥ 0`), assuming
`0 < σ_min(A(p_i) Q_X)` for every `i` and `C_hat * δ_hat < min_i σ_min(S U(p_i))`
(`C_hat = 3 / min_i σ_min(A(p_i) Q_X)`, `δ_hat = L * h`), for every `p_* ∈ Ω`,
`‖B(p_*) c_hat - b_*‖₂ ≤ (1 / (min_i σ_min(S U(p_i)) - C_hat * δ_hat)) * ‖B(p_*) c_opt - b_*‖₂`. -/
theorem cor_maincor_global [Fintype ι] [Nonempty ι] {Q_X : Matrix n r 𝕜} (hQ : Q_X.IsUnitaryCols)
    {S : Matrix s n 𝕜} (hS : IsSubsamplingMatrix S) {Ω : Set P} {A : P → Matrix n n 𝕜} {L h : ℝ}
    (hL : 0 ≤ L) (hLip : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖A x - A y‖ ≤ L * dist x y)
    (snap : ι → P) (hsnap : ∀ i : ι, snap i ∈ Ω)
    (hcover : ∀ p ∈ Ω, ∃ i : ι, dist p (snap i) ≤ h)
    (hσ_all : ∀ i : ι, 0 < (A (snap i) * Q_X).minSingularValue)
    (hcond :
      (3 / Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (A (snap i) * Q_X).minSingularValue)) *
        (L * h) <
      Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ (S * (A (snap i) * Q_X).thinPolarFactor).minSingularValue))
    {pStar : P} (hpStar : pStar ∈ Ω) (bStar : EuclideanSpace 𝕜 n)
    {cOpt cHat : EuclideanSpace 𝕜 r}
    (hcOpt : (A pStar * Q_X).IsLeastSquaresSol bStar cOpt)
    (hcHat : (S * (A pStar * Q_X)).IsLeastSquaresSol (S.toEuclideanLin bStar) cHat) :
    ‖(A pStar * Q_X).toEuclideanLin cHat - bStar‖ ≤
      (1 / (Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ (S * (A (snap i) * Q_X).thinPolarFactor).minSingularValue) -
        (3 / Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ (A (snap i) * Q_X).minSingularValue)) * (L * h))) *
        ‖(A pStar * Q_X).toEuclideanLin cOpt - bStar‖ := by
  obtain ⟨iStar, hiStar⟩ := hcover pStar hpStar
  have hS_le : ‖S‖ ≤ 1 := hS.l2_opNorm_le_one
  have hσB_pos : 0 < Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ (A (snap i) * Q_X).minSingularValue) :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hσ_all i
  have hCHat_nn : 0 ≤ 3 / Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ (A (snap i) * Q_X).minSingularValue) := by positivity
  have hδHat_nn : 0 ≤ L * h := mul_nonneg hL (dist_nonneg.trans hiStar)
  have hmul_le : (3 / Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ (A (snap i) * Q_X).minSingularValue)) * ‖S‖ * (L * h) ≤
      (3 / Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ (A (snap i) * Q_X).minSingularValue)) * (L * h) := by
    calc (3 / Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ (A (snap i) * Q_X).minSingularValue)) * ‖S‖ * (L * h)
        ≤ (3 / Finset.univ.inf' Finset.univ_nonempty
            (fun i ↦ (A (snap i) * Q_X).minSingularValue)) * 1 * (L * h) := by gcongr
      _ = (3 / Finset.univ.inf' Finset.univ_nonempty
            (fun i ↦ (A (snap i) * Q_X).minSingularValue)) * (L * h) := by ring
  have hcond_w : (3 / Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ (A (snap i) * Q_X).minSingularValue)) * ‖S‖ * (L * h) <
      Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ (S * (A (snap i) * Q_X).thinPolarFactor).minSingularValue) :=
    hmul_le.trans_lt hcond
  have hbound := cor_maincor_global_weighted hQ S hL hLip snap hsnap hcover hσ_all hcond_w hpStar
    bStar hcOpt hcHat
  have hdenom_pos : 0 < Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ (S * (A (snap i) * Q_X).thinPolarFactor).minSingularValue) -
      (3 / Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ (A (snap i) * Q_X).minSingularValue)) * (L * h) :=
    sub_pos.mpr hcond
  have hfrac :
      ‖S‖ / (Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ (S * (A (snap i) * Q_X).thinPolarFactor).minSingularValue) -
        (3 / Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ (A (snap i) * Q_X).minSingularValue)) * ‖S‖ * (L * h)) ≤
      1 / (Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ (S * (A (snap i) * Q_X).thinPolarFactor).minSingularValue) -
        (3 / Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ (A (snap i) * Q_X).minSingularValue)) * (L * h)) :=
    div_le_div₀ zero_le_one hS_le hdenom_pos (by linarith)
  exact hbound.trans (mul_le_mul_of_nonneg_right hfrac (norm_nonneg _))

/-- Quotient form of the global constant Lipschitz bound when
`0 < ‖(A(p_*) * Q_X) c_opt - b_*‖₂`. -/
theorem cor_maincor_global_ratio [Fintype ι] [Nonempty ι] {Q_X : Matrix n r 𝕜}
    (hQ : Q_X.IsUnitaryCols) {S : Matrix s n 𝕜} (hS : IsSubsamplingMatrix S) {Ω : Set P}
    {A : P → Matrix n n 𝕜} {L h : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖A x - A y‖ ≤ L * dist x y)
    (snap : ι → P) (hsnap : ∀ i : ι, snap i ∈ Ω)
    (hcover : ∀ p ∈ Ω, ∃ i : ι, dist p (snap i) ≤ h)
    (hσ_all : ∀ i : ι, 0 < (A (snap i) * Q_X).minSingularValue)
    (hcond :
      (3 / Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (A (snap i) * Q_X).minSingularValue)) *
        (L * h) <
      Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ (S * (A (snap i) * Q_X).thinPolarFactor).minSingularValue))
    {pStar : P} (hpStar : pStar ∈ Ω) (bStar : EuclideanSpace 𝕜 n)
    {cOpt cHat : EuclideanSpace 𝕜 r}
    (hcOpt : (A pStar * Q_X).IsLeastSquaresSol bStar cOpt)
    (hcHat : (S * (A pStar * Q_X)).IsLeastSquaresSol (S.toEuclideanLin bStar) cHat)
    (hbPos : 0 < ‖(A pStar * Q_X).toEuclideanLin cOpt - bStar‖) :
    ‖(A pStar * Q_X).toEuclideanLin cHat - bStar‖ /
        ‖(A pStar * Q_X).toEuclideanLin cOpt - bStar‖ ≤
      1 / (Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ (S * (A (snap i) * Q_X).thinPolarFactor).minSingularValue) -
        (3 / Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ (A (snap i) * Q_X).minSingularValue)) * (L * h)) :=
  (div_le_iff₀ hbPos).mpr
    (cor_maincor_global hQ hS hL hLip snap hsnap hcover hσ_all hcond hpStar bStar hcOpt hcHat)

end MainCor

end Papers.arxiv_2510_04825
