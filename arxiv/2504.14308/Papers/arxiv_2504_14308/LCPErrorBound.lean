module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Hu, Jianzhou Liu, Wenlong Zeng, "The
   Schur complements for $SDD_{1}$ matrices and their application to linear complementarity
   problems", arXiv:2504.14308, https://arxiv.org/abs/2504.14308. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_14308.ConvexDiagScale

/-!
# Error Bounds for Linear Complementarity Problems with $B_1$-Matrices

This module formalizes Theorem 5.2 (`\label{Theorem 6.2}`), Remark 6, the linear complementarity
problem (LCP) error-bound application, and the $8 \times 8$ numerical $B_1$-matrix example
(Example 4) from Section 1 (`\label{sec1}`) and Section 5 (`\label{section.5}`, lines 1373–1513) of
Yang Hu, Jianzhou Liu, and Wenlong Zeng, *The Schur complements for $SDD_1$ matrices and their
application to linear complementarity problems* (`arXiv:2504.14308v1`).

## Main declarations

* `b1TildePhi`, `b1TildePsi`, `linfty_opNorm_inv_convexDiagScale_le_of_isB1Matrix`,
  `linfty_opNorm_inv_convexDiagScale_le_of_isB1Matrix_of_isZMatrix`.
* `b1SingletonTildePhi`, `b1SingletonTildePsi`,
  `linfty_opNorm_inv_convexDiagScale_le_of_isB1Matrix_card_domRowSet_eq_one`,
  `linfty_opNorm_inv_convexDiagScale_le_of_isB1Matrix_of_isZMatrix_card_domRowSet_eq_one`.
* `lcpResidual`, `lcpResidual_eq_zero_iff_isLCPSolution`,
  `exists_convexDiagScale_mulVec_sub_eq_lcpResidual`,
  `norm_sub_le_of_isB1Matrix_isLCPSolution`,
  `norm_sub_le_of_isB1Matrix_of_isZMatrix_isLCPSolution`,
  `norm_sub_le_of_isB1Matrix_card_domRowSet_eq_one_isLCPSolution`,
  `norm_sub_le_of_isB1Matrix_of_isZMatrix_card_domRowSet_eq_one_isLCPSolution`.
* `section5ExampleMatrix`, `section5Example_bound`,
  `exists_isB1Matrix_not_isZMatrix_threeByThree`, `erratum_theorem5_2_zmatrix_counterexample`.

## Source correspondence

* Natural LCP residual and Chen–Xiang linearization (`lcpResidual`,
  `lcpResidual_eq_zero_iff_isLCPSolution`, `exists_convexDiagScale_mulVec_sub_eq_lcpResidual`):
  Section 1 (`\label{sec1}`, lines 168–180) of
  `SDD1_matrices_and_prior_construction_of_Schur_complements.tex` (`arXiv:2504.14308v1`).
* Diagonal-scaling inverse norm bounds and LCP error bounds for $|N_2(A)| \ge 2$ (`b1TildePhi`,
  `b1TildePsi`, `linfty_opNorm_inv_convexDiagScale_le_of_isB1Matrix`,
  `linfty_opNorm_inv_convexDiagScale_le_of_isB1Matrix_of_isZMatrix`,
  `norm_sub_le_of_isB1Matrix_isLCPSolution`,
  `norm_sub_le_of_isB1Matrix_of_isZMatrix_isLCPSolution`): Section 5 (`\label{section.5}`),
  Theorem 5.2 (`\label{Theorem 6.2}`, `\label{Formula 9.1}`, `\label{Formula 9.2}`,
  lines 1373–1481); see `README.md#formalization-notes` and
  `erratum_theorem5_2_zmatrix_counterexample` for the `M.IsZMatrix` hypothesis in the unscaled
  $Z$-matrix case.
* Singleton-$N_2$ diagonal-scaling inverse norm and LCP error bounds (`b1SingletonTildePhi`,
  `b1SingletonTildePsi`,
  `linfty_opNorm_inv_convexDiagScale_le_of_isB1Matrix_card_domRowSet_eq_one`,
  `linfty_opNorm_inv_convexDiagScale_le_of_isB1Matrix_of_isZMatrix_card_domRowSet_eq_one`,
  `norm_sub_le_of_isB1Matrix_card_domRowSet_eq_one_isLCPSolution`,
  `norm_sub_le_of_isB1Matrix_of_isZMatrix_card_domRowSet_eq_one_isLCPSolution`): Section 5
  (`\label{section.5}`), Remark 6 (lines 1482–1484).
* Concrete $8 \times 8$ $B_1$-matrix bound $2622 / 625 = 4.1952$ (`section5ExampleMatrix`,
  `section5Example_bound`): Section 5 (`\label{section.5}`), Example 4 (lines 1487–1513).
-/

@[expose] public section

open Matrix
open scoped Matrix NNReal

namespace Papers.arxiv_2504_14308

section InverseNormBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pairwise dominant-block upper-bound parameter $\widetilde{\phi}(M)$ for a real square matrix
`M` whose main part `A = b1MainMatrix M` satisfies `2 ≤ (domRowSet A).card`. -/
noncomputable def b1TildePhi (M : Matrix ι ι ℝ)
    (hN2 : 2 ≤ (domRowSet (b1MainMatrix M)).card) : ℝ :=
  let A := b1MainMatrix M
  (domRowSet A).offDiag.sup' (offDiag_nonempty_of_two_le_card hN2) fun p ↦
    (max 1 (A p.2 p.2) + subsetOffDiagRowSum A (domRowSet A) p.1) /
      min (min 1 (min (A p.1 p.1) (A p.2 p.2)))
        (A p.1 p.1 * A p.2 p.2 -
          subsetOffDiagRowSum A (domRowSet A) p.1 * subsetOffDiagRowSum A (domRowSet A) p.2)

/-- Definitional expansion of `b1TildePhi`. -/
theorem b1TildePhi_def (M : Matrix ι ι ℝ) (hN2 : 2 ≤ (domRowSet (b1MainMatrix M)).card) :
    b1TildePhi M hN2 =
      let A := b1MainMatrix M
      (domRowSet A).offDiag.sup' (offDiag_nonempty_of_two_le_card hN2) fun p ↦
        (max 1 (A p.2 p.2) + subsetOffDiagRowSum A (domRowSet A) p.1) /
          min (min 1 (min (A p.1 p.1) (A p.2 p.2)))
            (A p.1 p.1 * A p.2 p.2 -
              subsetOffDiagRowSum A (domRowSet A) p.1 * subsetOffDiagRowSum A (domRowSet A) p.2) :=
  rfl

/-- Non-dominant Schur-complement upper-bound parameter $\widetilde{\psi}(M)$ for a real square
matrix `M` whose main part `A = b1MainMatrix M` satisfies `2 ≤ (domRowSet A).card`. -/
noncomputable def b1TildePsi (M : Matrix ι ι ℝ)
    (hN2 : 2 ≤ (domRowSet (b1MainMatrix M)).card) : ℝ :=
  let A := b1MainMatrix M
  if hc : (nondomRowSet A).Nonempty then
    (nondomRowSet A).sup' hc fun i ↦
      (1 + b1TildePhi M hN2 * subsetOffDiagRowSum A (domRowSet A) i) /
        min 1 (A i i - subsetOffDiagRowSum A (nondomRowSet A) i -
          ∑ j ∈ domRowSet A, (|A i j| / A j j) * sdd1RowSum A j)
  else 0

/-- Definitional expansion of `b1TildePsi`. -/
theorem b1TildePsi_def (M : Matrix ι ι ℝ) (hN2 : 2 ≤ (domRowSet (b1MainMatrix M)).card) :
    b1TildePsi M hN2 =
      let A := b1MainMatrix M
      if hc : (nondomRowSet A).Nonempty then
        (nondomRowSet A).sup' hc fun i ↦
          (1 + b1TildePhi M hN2 * subsetOffDiagRowSum A (domRowSet A) i) /
            min 1 (A i i - subsetOffDiagRowSum A (nondomRowSet A) i -
              ∑ j ∈ domRowSet A, (|A i j| / A j j) * sdd1RowSum A j)
      else 0 := rfl

private lemma b1_main_convexDiagScale_bound {M : Matrix ι ι ℝ} (hM : IsB1Matrix M)
    (hN2 : 2 ≤ (domRowSet (b1MainMatrix M)).card) {d : ι → ℝ}
    (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) :
    open scoped Matrix.Norms.Operator in
    ‖(convexDiagScale (b1MainMatrix M) d)⁻¹‖ ≤
      (1 + (domRowSet (b1MainMatrix M)).sup'
          (Finset.card_pos.mp (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hN2)))
          (fun i ↦ sdd1RowSum (b1MainMatrix M) i / b1MainMatrix M i i)) *
        max (b1TildePhi M hN2) (b1TildePsi M hN2) := by
  open scoped Matrix.Norms.Operator in
  let A := b1MainMatrix M
  let B := convexDiagScale A d
  have hN2_ne : (domRowSet A).Nonempty :=
    Finset.card_pos.mp (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hN2))
  obtain ⟨i₀⟩ := hN2_ne.coe_sort
  let _instNonempty : Nonempty ι := ⟨i₀.1⟩
  have hB_ssdd1 : IsSSDD1 B (domRowSet A) :=
    isSSDD1_convexDiagScale_domRowSet hM.1 (fun i ↦ by simpa using hM.2 i)
      (fun _ ↦ by simp) hd
  have hA_norm_diag : ∀ i, ‖A i i‖ = A i i := fun i ↦ Real.norm_of_nonneg (hM.2 i).le
  have hB_diag : ∀ i, B i i = 1 - d i + d i * A i i := fun i ↦ by
    simp [B, convexDiagScale_apply_same]
  have hB_norm_diag : ∀ i, ‖B i i‖ = B i i := fun i ↦ by
    have hAi : 0 < A i i := hM.2 i
    have hpos : 0 < B i i := by
      rw [hB_diag i, mul_comm (d i)]
      exact one_sub_add_mul_pos hAi (hd i)
    exact Real.norm_of_nonneg hpos.le
  have hB_diag_ge : ∀ i, min 1 (A i i) ≤ B i i := fun i ↦ by
    rw [hB_diag i, min_comm, mul_comm (d i)]
    exact min_le_one_sub_add_mul (γ := A i i) (hd i)
  have hB_diag_le : ∀ i, B i i ≤ max 1 (A i i) := fun i ↦ by
    rw [hB_diag i, max_comm, mul_comm (d i)]
    exact one_sub_add_mul_le_max (γ := A i i) (hd i)
  have hphi_nn : 0 ≤ b1TildePhi M hN2 := by
    obtain ⟨p, hp⟩ := offDiag_nonempty_of_two_le_card hN2
    have hp1 : p.1 ∈ domRowSet A := (Finset.mem_offDiag.mp hp).1
    have hp2 : p.2 ∈ domRowSet A := (Finset.mem_offDiag.mp hp).2.1
    have hnum : 0 ≤ max 1 (A p.2 p.2) + subsetOffDiagRowSum A (domRowSet A) p.1 :=
      add_nonneg (le_max_of_le_left zero_le_one) (subsetOffDiagRowSum_nonneg A _ p.1)
    have hr1 : subsetOffDiagRowSum A (domRowSet A) p.1 < A p.1 p.1 :=
      (subsetOffDiagRowSum_le_offDiagRowSum A _ p.1).trans_lt
        (hA_norm_diag p.1 ▸ mem_domRowSet.mp hp1)
    have hr2 : subsetOffDiagRowSum A (domRowSet A) p.2 < A p.2 p.2 :=
      (subsetOffDiagRowSum_le_offDiagRowSum A _ p.2).trans_lt
        (hA_norm_diag p.2 ▸ mem_domRowSet.mp hp2)
    have hdet_pos : 0 < A p.1 p.1 * A p.2 p.2 -
        subsetOffDiagRowSum A (domRowSet A) p.1 * subsetOffDiagRowSum A (domRowSet A) p.2 := by
      have hm := mul_lt_mul'' hr1 hr2 (subsetOffDiagRowSum_nonneg A _ p.1)
        (subsetOffDiagRowSum_nonneg A _ p.2)
      linarith
    have hden_pos : 0 < min (min 1 (min (A p.1 p.1) (A p.2 p.2)))
        (A p.1 p.1 * A p.2 p.2 -
          subsetOffDiagRowSum A (domRowSet A) p.1 * subsetOffDiagRowSum A (domRowSet A) p.2) :=
      lt_min (lt_min zero_lt_one (lt_min (hM.2 p.1) (hM.2 p.2))) hdet_pos
    exact (div_nonneg hnum hden_pos.le).trans
      (Finset.le_sup' (f := fun q : ι × ι ↦
        (max 1 (A q.2 q.2) + subsetOffDiagRowSum A (domRowSet A) q.1) /
          min (min 1 (min (A q.1 q.1) (A q.2 q.2)))
            (A q.1 q.1 * A q.2 q.2 -
              subsetOffDiagRowSum A (domRowSet A) q.1 *
                subsetOffDiagRowSum A (domRowSet A) q.2)) hp)
  have hphi_ge : ssdd1Phi B (domRowSet A) hN2 ≤ b1TildePhi M hN2 := by
    rw [ssdd1Phi_def, b1TildePhi_def]
    refine (Finset.sup'_le_iff _ _).mpr fun p hp ↦ ?_
    have hp1 : p.1 ∈ domRowSet A := (Finset.mem_offDiag.mp hp).1
    have hp2 : p.2 ∈ domRowSet A := (Finset.mem_offDiag.mp hp).2.1
    have hnum_le : ‖B p.2 p.2‖ + subsetOffDiagRowSum B (domRowSet A) p.1 ≤
        max 1 (A p.2 p.2) + subsetOffDiagRowSum A (domRowSet A) p.1 := by
      rw [hB_norm_diag p.2, subsetOffDiagRowSum_convexDiagScale A hd]
      have h1 : B p.2 p.2 ≤ max 1 (A p.2 p.2) := hB_diag_le p.2
      have h2 : d p.1 * subsetOffDiagRowSum A (domRowSet A) p.1 ≤
          subsetOffDiagRowSum A (domRowSet A) p.1 :=
        mul_le_of_le_one_left (subsetOffDiagRowSum_nonneg A _ p.1) (hd p.1).2
      linarith
    have hr1 : subsetOffDiagRowSum A (domRowSet A) p.1 < A p.1 p.1 :=
      (subsetOffDiagRowSum_le_offDiagRowSum A _ p.1).trans_lt
        (hA_norm_diag p.1 ▸ mem_domRowSet.mp hp1)
    have hr2 : subsetOffDiagRowSum A (domRowSet A) p.2 < A p.2 p.2 :=
      (subsetOffDiagRowSum_le_offDiagRowSum A _ p.2).trans_lt
        (hA_norm_diag p.2 ▸ mem_domRowSet.mp hp2)
    have hdetA_pos : 0 < A p.1 p.1 * A p.2 p.2 -
        subsetOffDiagRowSum A (domRowSet A) p.1 * subsetOffDiagRowSum A (domRowSet A) p.2 := by
      have hm := mul_lt_mul'' hr1 hr2 (subsetOffDiagRowSum_nonneg A _ p.1)
        (subsetOffDiagRowSum_nonneg A _ p.2)
      linarith
    set Γ := B p.1 p.1 * B p.2 p.2 -
      subsetOffDiagRowSum B (domRowSet A) p.1 * subsetOffDiagRowSum B (domRowSet A) p.2
    have hΓ_ge : min (min 1 (min (A p.1 p.1) (A p.2 p.2)))
        (A p.1 p.1 * A p.2 p.2 -
          subsetOffDiagRowSum A (domRowSet A) p.1 *
            subsetOffDiagRowSum A (domRowSet A) p.2) ≤ Γ := by
      have hR_B1 : subsetOffDiagRowSum B (domRowSet A) p.1 =
          d p.1 * subsetOffDiagRowSum A (domRowSet A) p.1 :=
        subsetOffDiagRowSum_convexDiagScale A hd (domRowSet A) p.1
      have hR_B2 : subsetOffDiagRowSum B (domRowSet A) p.2 =
          d p.2 * subsetOffDiagRowSum A (domRowSet A) p.2 :=
        subsetOffDiagRowSum_convexDiagScale A hd (domRowSet A) p.2
      have hB2_pos : 0 < B p.2 p.2 := (lt_min zero_lt_one (hM.2 p.2)).trans_le (hB_diag_ge p.2)
      have hB1_pos : 0 < B p.1 p.1 := (lt_min zero_lt_one (hM.2 p.1)).trans_le (hB_diag_ge p.1)
      have hΓ_eq : Γ = B p.1 p.1 * B p.2 p.2 -
          d p.1 * subsetOffDiagRowSum A (domRowSet A) p.1 *
            (d p.2 * subsetOffDiagRowSum A (domRowSet A) p.2) := by
        simp [Γ, hR_B1, hR_B2]
      have hAp2 : 0 < A p.2 p.2 := hM.2 p.2
      have hratio_B2 : subsetOffDiagRowSum B (domRowSet A) p.2 / B p.2 p.2 ≤
          subsetOffDiagRowSum A (domRowSet A) p.2 / A p.2 p.2 := by
        rw [hR_B2, hB_diag p.2,
          mul_comm (d p.2) (subsetOffDiagRowSum A (domRowSet A) p.2),
          mul_comm (d p.2) (A p.2 p.2)]
        exact mul_div_one_sub_add_mul_le hAp2 (subsetOffDiagRowSum_nonneg A _ p.2) (hd p.2)
      have hΓ_div_B2 : Γ / B p.2 p.2 =
          1 - d p.1 + d p.1 * (A p.1 p.1 -
            subsetOffDiagRowSum A (domRowSet A) p.1 *
              (subsetOffDiagRowSum B (domRowSet A) p.2 / B p.2 p.2)) := by
        rw [hΓ_eq, hB_diag p.1, hR_B2]
        field_simp [hB2_pos.ne']
        ring
      set θ₁ := A p.1 p.1 - subsetOffDiagRowSum A (domRowSet A) p.1 *
        (subsetOffDiagRowSum B (domRowSet A) p.2 / B p.2 p.2)
      have hθ₁_ge : A p.1 p.1 - subsetOffDiagRowSum A (domRowSet A) p.1 *
          (subsetOffDiagRowSum A (domRowSet A) p.2 / A p.2 p.2) ≤ θ₁ := by
        dsimp only [θ₁]
        have hm := mul_le_mul_of_nonneg_left hratio_B2
          (subsetOffDiagRowSum_nonneg A (domRowSet A) p.1)
        linarith
      have hΓ_div_B2_ge : min 1 θ₁ ≤ Γ / B p.2 p.2 := by
        rw [hΓ_div_B2, min_comm, mul_comm (d p.1)]
        exact min_le_one_sub_add_mul (γ := θ₁) (hd p.1)
      rcases lt_or_ge θ₁ 1 with hθ_lt | hθ_ge
      · rw [min_eq_right hθ_lt.le] at hΓ_div_B2_ge
        have hΓ_ge1 : θ₁ * B p.2 p.2 ≤ Γ := (le_div_iff₀ hB2_pos).mp hΓ_div_B2_ge
        have hΓ_eq2 : θ₁ * B p.2 p.2 = A p.1 p.1 * B p.2 p.2 -
            subsetOffDiagRowSum A (domRowSet A) p.1 * subsetOffDiagRowSum B (domRowSet A) p.2 := by
          dsimp only [θ₁]
          field_simp [hB2_pos.ne']
        have hAp1 : 0 < A p.1 p.1 := hM.2 p.1
        have hAp1_ne : A p.1 p.1 ≠ 0 := hAp1.ne'
        have hΓ_div_A1 :
            1 - d p.2 + d p.2 * (A p.2 p.2 -
              (subsetOffDiagRowSum A (domRowSet A) p.1 / A p.1 p.1) *
                subsetOffDiagRowSum A (domRowSet A) p.2) ≤ Γ / A p.1 p.1 := by
          have h1 : (θ₁ * B p.2 p.2) / A p.1 p.1 ≤ Γ / A p.1 p.1 :=
            div_le_div_of_nonneg_right hΓ_ge1 hAp1.le
          have h2 : (θ₁ * B p.2 p.2) / A p.1 p.1 =
              1 - d p.2 + d p.2 * (A p.2 p.2 -
                (subsetOffDiagRowSum A (domRowSet A) p.1 / A p.1 p.1) *
                  subsetOffDiagRowSum A (domRowSet A) p.2) := by
            rw [hΓ_eq2, hB_diag p.2, hR_B2]
            field_simp [hAp1_ne]
            ring
          linarith
        have hmin2 := min_le_one_sub_add_mul
          (γ := A p.2 p.2 - (subsetOffDiagRowSum A (domRowSet A) p.1 / A p.1 p.1) *
            subsetOffDiagRowSum A (domRowSet A) p.2) (hd p.2)
        rw [min_comm, mul_comm _ (d p.2)] at hmin2
        have hΓ_ge2 : min 1 (A p.2 p.2 - (subsetOffDiagRowSum A (domRowSet A) p.1 / A p.1 p.1) *
            subsetOffDiagRowSum A (domRowSet A) p.2) * A p.1 p.1 ≤ Γ :=
          (le_div_iff₀ hAp1).mp (hmin2.trans hΓ_div_A1)
        have hmul_min : min (A p.1 p.1)
            (A p.1 p.1 * A p.2 p.2 -
              subsetOffDiagRowSum A (domRowSet A) p.1 * subsetOffDiagRowSum A (domRowSet A) p.2) ≤
            min 1 (A p.2 p.2 - (subsetOffDiagRowSum A (domRowSet A) p.1 / A p.1 p.1) *
              subsetOffDiagRowSum A (domRowSet A) p.2) * A p.1 p.1 := by
          rcases le_total 1 (A p.2 p.2 - (subsetOffDiagRowSum A (domRowSet A) p.1 / A p.1 p.1) *
              subsetOffDiagRowSum A (domRowSet A) p.2) with hle | hge
          · rw [min_eq_left hle, one_mul]
            exact min_le_left _ _
          · rw [min_eq_right hge]
            have heq : (A p.2 p.2 - (subsetOffDiagRowSum A (domRowSet A) p.1 / A p.1 p.1) *
                subsetOffDiagRowSum A (domRowSet A) p.2) * A p.1 p.1 =
                A p.1 p.1 * A p.2 p.2 -
                  subsetOffDiagRowSum A (domRowSet A) p.1 *
                    subsetOffDiagRowSum A (domRowSet A) p.2 := by
              field_simp [hAp1_ne]
            rw [heq]
            exact min_le_right _ _
        exact ((min_le_min (min_le_right 1 (min (A p.1 p.1) (A p.2 p.2))) le_rfl).trans
          ((min_le_min (min_le_left (A p.1 p.1) (A p.2 p.2)) le_rfl).trans
            (hmul_min.trans hΓ_ge2)))
      · rw [min_eq_left hθ_ge] at hΓ_div_B2_ge
        have hΓ_ge1 : B p.2 p.2 ≤ Γ := by
          have h := (le_div_iff₀ hB2_pos).mp hΓ_div_B2_ge
          linarith
        exact ((min_le_left (min 1 (min (A p.1 p.1) (A p.2 p.2)))
          (A p.1 p.1 * A p.2 p.2 -
            subsetOffDiagRowSum A (domRowSet A) p.1 *
              subsetOffDiagRowSum A (domRowSet A) p.2)).trans
          ((min_le_min le_rfl (min_le_right (A p.1 p.1) (A p.2 p.2))).trans
            (hB_diag_ge p.2))).trans hΓ_ge1
    have hmin_pos : 0 < min (min 1 (min (A p.1 p.1) (A p.2 p.2)))
        (A p.1 p.1 * A p.2 p.2 -
          subsetOffDiagRowSum A (domRowSet A) p.1 * subsetOffDiagRowSum A (domRowSet A) p.2) :=
      lt_min (lt_min zero_lt_one (lt_min (hM.2 p.1) (hM.2 p.2))) hdetA_pos
    rw [hB_norm_diag p.1, hB_norm_diag p.2]
    rw [hB_norm_diag p.2] at hnum_le
    have hnum_nn : 0 ≤ B p.2 p.2 + subsetOffDiagRowSum B (domRowSet A) p.1 :=
      add_nonneg ((lt_min zero_lt_one (hM.2 p.2)).trans_le (hB_diag_ge p.2)).le
        (subsetOffDiagRowSum_nonneg B _ p.1)
    calc (B p.2 p.2 + subsetOffDiagRowSum B (domRowSet A) p.1) / Γ
        ≤ (B p.2 p.2 + subsetOffDiagRowSum B (domRowSet A) p.1) /
            min (min 1 (min (A p.1 p.1) (A p.2 p.2)))
              (A p.1 p.1 * A p.2 p.2 -
                subsetOffDiagRowSum A (domRowSet A) p.1 *
                  subsetOffDiagRowSum A (domRowSet A) p.2) :=
          div_le_div_of_nonneg_left hnum_nn hmin_pos hΓ_ge
      _ ≤ (max 1 (A p.2 p.2) + subsetOffDiagRowSum A (domRowSet A) p.1) /
            min (min 1 (min (A p.1 p.1) (A p.2 p.2)))
              (A p.1 p.1 * A p.2 p.2 -
                subsetOffDiagRowSum A (domRowSet A) p.1 *
                  subsetOffDiagRowSum A (domRowSet A) p.2) :=
          div_le_div_of_nonneg_right hnum_le hmin_pos.le
      _ ≤ b1TildePhi M hN2 :=
          Finset.le_sup' (f := fun q : ι × ι ↦
            (max 1 (A q.2 q.2) + subsetOffDiagRowSum A (domRowSet A) q.1) /
              min (min 1 (min (A q.1 q.1) (A q.2 q.2)))
                (A q.1 q.1 * A q.2 q.2 -
                  subsetOffDiagRowSum A (domRowSet A) q.1 *
                    subsetOffDiagRowSum A (domRowSet A) q.2)) hp
  have hP_le_dP : ∀ j, ssdd1RowSum B (domRowSet A) j ≤ d j * sdd1RowSum A j := fun j ↦ by
    have hR1 : subsetOffDiagRowSum B (domRowSet A)ᶜ j =
        d j * subsetOffDiagRowSum A (nondomRowSet A) j := by
      rw [compl_domRowSet]
      exact subsetOffDiagRowSum_convexDiagScale A hd (nondomRowSet A) j
    have hQ2_le : subsetScaledRowSum B (domRowSet A) j ≤
        d j * subsetScaledRowSum A (domRowSet A) j := by
      rw [subsetScaledRowSum_def, subsetScaledRowSum_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_dom : k ∈ domRowSet A := (Finset.mem_erase.mp hk).2
      have hA_kk_pos : 0 < ‖A k k‖ := norm_diag_pos_of_mem_domRowSet hk_dom
      have hAk : 0 < A k k := hM.2 k
      have hB_jk : ‖B j k‖ = d j * ‖A j k‖ :=
        norm_convexDiagScale_apply_ne A hd (Finset.mem_erase.mp hk).1.symm
      have hB_Rk : B.offDiagRowSum k = d k * A.offDiagRowSum k :=
        offDiagRowSum_convexDiagScale A hd k
      have hfrac : B.offDiagRowSum k / ‖B k k‖ ≤ A.offDiagRowSum k / ‖A k k‖ := by
        rw [hB_Rk, hB_norm_diag k, hB_diag k, hA_norm_diag k,
          mul_comm (d k) (A.offDiagRowSum k), mul_comm (d k) (A k k)]
        exact mul_div_one_sub_add_mul_le hAk (A.offDiagRowSum_nonneg k) (hd k)
      rw [hB_jk]
      calc (d j * ‖A j k‖) * (B.offDiagRowSum k / ‖B k k‖)
          ≤ (d j * ‖A j k‖) * (A.offDiagRowSum k / ‖A k k‖) :=
            mul_le_mul_of_nonneg_left hfrac (mul_nonneg (hd j).1 (norm_nonneg _))
        _ = d j * (‖A j k‖ * (A.offDiagRowSum k / ‖A k k‖)) := by ring
    rw [ssdd1RowSum_def, sdd1RowSum_def]
    linarith
  have hpsi_ge : ssdd1Psi B (domRowSet A) hN2 ≤ b1TildePsi M hN2 := by
    rw [ssdd1Psi_def, b1TildePsi_def, compl_domRowSet]
    split_ifs with hc
    · refine (Finset.sup'_le_iff _ _).mpr fun i hi ↦ ?_
      have hnum_le : 1 + ssdd1Phi B (domRowSet A) hN2 * subsetOffDiagRowSum B (domRowSet A) i ≤
          1 + b1TildePhi M hN2 * subsetOffDiagRowSum A (domRowSet A) i := by
        rw [subsetOffDiagRowSum_convexDiagScale A hd]
        have hR_le : d i * subsetOffDiagRowSum A (domRowSet A) i ≤
            subsetOffDiagRowSum A (domRowSet A) i :=
          mul_le_of_le_one_left (subsetOffDiagRowSum_nonneg A _ i) (hd i).2
        have hR_nn : 0 ≤ d i * subsetOffDiagRowSum A (domRowSet A) i :=
          mul_nonneg (hd i).1 (subsetOffDiagRowSum_nonneg A _ i)
        nlinarith [hphi_ge, hphi_nn]
      have hdenom_A_pos : 0 < A i i - subsetOffDiagRowSum A (nondomRowSet A) i -
          ∑ j ∈ domRowSet A, (|A i j| / A j j) * sdd1RowSum A j := by
        have hsum_le_Q : (∑ j ∈ domRowSet A, (|A i j| / A j j) * sdd1RowSum A j) ≤
            subsetScaledRowSum A (domRowSet A) i := by
          rw [subsetScaledRowSum_def]
          have her : (domRowSet A).erase i = domRowSet A :=
            Finset.erase_eq_of_notMem fun hi_dom ↦
              Finset.disjoint_left.mp (disjoint_nondomRowSet_domRowSet A) hi hi_dom
          rw [her]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Real.norm_eq_abs, hA_norm_diag j]
          calc (|A i j| / A j j) * sdd1RowSum A j
              ≤ (|A i j| / A j j) * A.offDiagRowSum j :=
                mul_le_mul_of_nonneg_left (sdd1RowSum_le_offDiagRowSum A j)
                  (div_nonneg (abs_nonneg _) (hM.2 j).le)
            _ = |A i j| * (A.offDiagRowSum j / A j j) := by ring
        have hmargin := sdd1DomMargin_pos_of_isSDD1 hM.1 i
        rw [sdd1DomMargin_def, sdd1RowSum_def, hA_norm_diag i] at hmargin
        linarith
      have hmin_pos : 0 < min 1 (A i i - subsetOffDiagRowSum A (nondomRowSet A) i -
          ∑ j ∈ domRowSet A, (|A i j| / A j j) * sdd1RowSum A j) :=
        lt_min zero_lt_one hdenom_A_pos
      have hdenom_B_ge : min 1 (A i i - subsetOffDiagRowSum A (nondomRowSet A) i -
          ∑ j ∈ domRowSet A, (|A i j| / A j j) * sdd1RowSum A j) ≤
          ‖B i i‖ - subsetOffDiagRowSum B ((domRowSet A)ᶜ) i -
            ∑ j ∈ domRowSet A, (‖B i j‖ / ‖B j j‖) * ssdd1RowSum B (domRowSet A) j := by
        rw [hB_norm_diag i, hB_diag i, compl_domRowSet,
          subsetOffDiagRowSum_convexDiagScale A hd (nondomRowSet A) i]
        have hsum_B_le :
            (∑ j ∈ domRowSet A, (‖B i j‖ / ‖B j j‖) * ssdd1RowSum B (domRowSet A) j) ≤
            d i * ∑ j ∈ domRowSet A, (|A i j| / A j j) * sdd1RowSum A j := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hij : i ≠ j := fun h ↦
            Finset.disjoint_left.mp (disjoint_nondomRowSet_domRowSet A) hi (h ▸ hj)
          have hAj : 0 < A j j := hM.2 j
          have hBj_pos : 0 < 1 - d j + d j * A j j := by
            rw [mul_comm (d j)]
            exact one_sub_add_mul_pos hAj (hd j)
          have hBij : ‖B i j‖ = d i * |A i j| := by
            simpa [Real.norm_eq_abs] using norm_convexDiagScale_apply_ne A hd hij
          rw [hBij, hB_norm_diag j, hB_diag j]
          have hP_j := hP_le_dP j
          have hfrac_j : ssdd1RowSum B (domRowSet A) j / (1 - d j + d j * A j j) ≤
              sdd1RowSum A j / A j j := by
            have h1 : ssdd1RowSum B (domRowSet A) j / (1 - d j + d j * A j j) ≤
                (d j * sdd1RowSum A j) / (1 - d j + d j * A j j) :=
              div_le_div_of_nonneg_right hP_j hBj_pos.le
            have h2 : (d j * sdd1RowSum A j) / (1 - d j + d j * A j j) ≤
                sdd1RowSum A j / A j j := by
              rw [mul_comm (d j) (sdd1RowSum A j), mul_comm (d j) (A j j)]
              exact mul_div_one_sub_add_mul_le hAj (sdd1RowSum_nonneg A j) (hd j)
            exact h1.trans h2
          calc (d i * |A i j| / (1 - d j + d j * A j j)) * ssdd1RowSum B (domRowSet A) j
              = (d i * |A i j|) * (ssdd1RowSum B (domRowSet A) j / (1 - d j + d j * A j j)) := by
                  ring
            _ ≤ (d i * |A i j|) * (sdd1RowSum A j / A j j) :=
                mul_le_mul_of_nonneg_left hfrac_j (mul_nonneg (hd i).1 (abs_nonneg _))
            _ = d i * ((|A i j| / A j j) * sdd1RowSum A j) := by ring
        have hinterp := min_le_one_sub_add_mul
          (γ := A i i - subsetOffDiagRowSum A (nondomRowSet A) i -
            ∑ j ∈ domRowSet A, (|A i j| / A j j) * sdd1RowSum A j) (hd i)
        rw [min_comm] at hinterp
        linarith
      have hnum_B_nn :
          0 ≤ 1 + ssdd1Phi B (domRowSet A) hN2 * subsetOffDiagRowSum B (domRowSet A) i := by
        have hphiB_nn : 0 ≤ ssdd1Phi B (domRowSet A) hN2 := by
          obtain ⟨p, hp⟩ := offDiag_nonempty_of_two_le_card hN2
          have hp1 : p.1 ∈ domRowSet B :=
            domRowSet_subset_domRowSet_convexDiagScale
              (fun j ↦ hM.2 j) (fun _ ↦ by simp) hd
              (Finset.mem_offDiag.mp hp).1
          have hp2 : p.2 ∈ domRowSet B :=
            domRowSet_subset_domRowSet_convexDiagScale
              (fun j ↦ hM.2 j) (fun _ ↦ by simp) hd
              (Finset.mem_offDiag.mp hp).2.1
          have hr1 : subsetOffDiagRowSum B (domRowSet A) p.1 < ‖B p.1 p.1‖ :=
            (subsetOffDiagRowSum_le_offDiagRowSum B _ p.1).trans_lt (mem_domRowSet.mp hp1)
          have hr2 : subsetOffDiagRowSum B (domRowSet A) p.2 < ‖B p.2 p.2‖ :=
            (subsetOffDiagRowSum_le_offDiagRowSum B _ p.2).trans_lt (mem_domRowSet.mp hp2)
          have hden : 0 < ‖B p.1 p.1‖ * ‖B p.2 p.2‖ -
              subsetOffDiagRowSum B (domRowSet A) p.1 *
                subsetOffDiagRowSum B (domRowSet A) p.2 := by
            have hm := mul_lt_mul'' hr1 hr2 (subsetOffDiagRowSum_nonneg B _ p.1)
              (subsetOffDiagRowSum_nonneg B _ p.2)
            linarith
          rw [ssdd1Phi_def]; dsimp only [A]
          exact (div_nonneg (add_nonneg (norm_nonneg (B p.2 p.2))
              (subsetOffDiagRowSum_nonneg B (domRowSet (b1MainMatrix M)) p.1)) hden.le).trans
            (Finset.le_sup' (f := fun q : ι × ι ↦
              (‖B q.2 q.2‖ + subsetOffDiagRowSum B (domRowSet (b1MainMatrix M)) q.1) /
                (‖B q.1 q.1‖ * ‖B q.2 q.2‖ -
                  subsetOffDiagRowSum B (domRowSet (b1MainMatrix M)) q.1 *
                    subsetOffDiagRowSum B (domRowSet (b1MainMatrix M)) q.2)) hp)
        exact add_nonneg zero_le_one (mul_nonneg hphiB_nn (subsetOffDiagRowSum_nonneg B _ i))
      rw [← compl_domRowSet]
      calc (1 + ssdd1Phi B (domRowSet A) hN2 * subsetOffDiagRowSum B (domRowSet A) i) /
            (‖B i i‖ - subsetOffDiagRowSum B ((domRowSet A)ᶜ) i -
              ∑ j ∈ domRowSet A, (‖B i j‖ / ‖B j j‖) * ssdd1RowSum B (domRowSet A) j)
          ≤ (1 + ssdd1Phi B (domRowSet A) hN2 * subsetOffDiagRowSum B (domRowSet A) i) /
              min 1 (A i i - subsetOffDiagRowSum A (nondomRowSet A) i -
                ∑ j ∈ domRowSet A, (|A i j| / A j j) * sdd1RowSum A j) :=
            div_le_div_of_nonneg_left hnum_B_nn hmin_pos hdenom_B_ge
        _ ≤ (1 + b1TildePhi M hN2 * subsetOffDiagRowSum A (domRowSet A) i) /
              min 1 (A i i - subsetOffDiagRowSum A (nondomRowSet A) i -
                ∑ j ∈ domRowSet A, (|A i j| / A j j) * sdd1RowSum A j) :=
            div_le_div_of_nonneg_right hnum_le hmin_pos.le
        _ ≤ b1TildePsi M hN2 := by
            rw [b1TildePsi_def, dite_eq_left hc]
            exact Finset.le_sup' (f := fun k ↦
              (1 + b1TildePhi M hN2 * subsetOffDiagRowSum A (domRowSet A) k) /
                min 1 (A k k - subsetOffDiagRowSum A (nondomRowSet A) k -
                  ∑ j ∈ domRowSet A, (|A k j| / A j j) * sdd1RowSum A j)) hi
    · dsimp only [b1TildePsi, A]
      rw [dite_eq_right hc]
  have hpref_le :
      1 + (domRowSet A).sup' hB_ssdd1.1 (fun i ↦ ssdd1RowSum B (domRowSet A) i / ‖B i i‖) ≤
      1 + (domRowSet A).sup' hN2_ne (fun i ↦ sdd1RowSum A i / A i i) := by
    refine add_le_add_right ((Finset.sup'_le_iff _ _).mpr fun i hi ↦ ?_) 1
    have hAi : 0 < A i i := hM.2 i
    have hBi_pos : 0 < 1 - d i + d i * A i i := by
      rw [mul_comm (d i)]
      exact one_sub_add_mul_pos hAi (hd i)
    have h1 : ssdd1RowSum B (domRowSet A) i / ‖B i i‖ ≤
        (d i * sdd1RowSum A i) / (1 - d i + d i * A i i) := by
      rw [hB_norm_diag i, hB_diag i]
      exact div_le_div_of_nonneg_right (hP_le_dP i) hBi_pos.le
    have h2 : (d i * sdd1RowSum A i) / (1 - d i + d i * A i i) ≤ sdd1RowSum A i / A i i := by
      rw [mul_comm (d i) (sdd1RowSum A i), mul_comm (d i) (A i i)]
      exact mul_div_one_sub_add_mul_le hAi (sdd1RowSum_nonneg A i) (hd i)
    exact (h1.trans h2).trans (Finset.le_sup' (fun j ↦ sdd1RowSum A j / A j j) hi)
  have hB_bound := linfty_opNorm_inv_le_of_isSSDD1 hB_ssdd1 hN2
  have hpref_nn : 0 ≤ 1 + (domRowSet A).sup' hB_ssdd1.1
      (fun i ↦ ssdd1RowSum B (domRowSet A) i / ‖B i i‖) := by
    have hle := Finset.le_sup' (f := fun i ↦ ssdd1RowSum B (domRowSet A) i / ‖B i i‖) i₀.2
    have hnn : 0 ≤ ssdd1RowSum B (domRowSet A) i₀ / ‖B i₀ i₀‖ :=
      div_nonneg (add_nonneg (subsetOffDiagRowSum_nonneg B _ i₀)
        (subsetScaledRowSum_nonneg B _ i₀)) (norm_nonneg _)
    linarith
  have hmax_nn : 0 ≤ max (ssdd1Phi B (domRowSet A) hN2) (ssdd1Psi B (domRowSet A) hN2) :=
    le_max_of_le_right (by
      rw [ssdd1Psi_def]
      split_ifs with hc
      · obtain ⟨k, hk⟩ := hc
        obtain ⟨_, hm⟩ := rowDomMargin_subsetSchur_of_isSSDD1_ge hB_ssdd1 ⟨k, hk⟩
        have hdp : 0 < ‖B k k‖ - subsetOffDiagRowSum B ((domRowSet A)ᶜ) k -
            ∑ j ∈ domRowSet A, (‖B k j‖ / ‖B j j‖) * ssdd1RowSum B (domRowSet A) j :=
          (sub_pos.mpr (hB_ssdd1.2.2 k)).trans_le hm
        have hnp :
            0 ≤ 1 + ssdd1Phi B (domRowSet A) hN2 * subsetOffDiagRowSum B (domRowSet A) k := by
          have : 0 ≤ ssdd1Phi B (domRowSet A) hN2 := by
            obtain ⟨p, hp⟩ := offDiag_nonempty_of_two_le_card hN2
            have hp1 : p.1 ∈ domRowSet B := hB_ssdd1.2.1 (Finset.mem_offDiag.mp hp).1
            have hp2 : p.2 ∈ domRowSet B := hB_ssdd1.2.1 (Finset.mem_offDiag.mp hp).2.1
            have hr1 : subsetOffDiagRowSum B (domRowSet A) p.1 < ‖B p.1 p.1‖ :=
              (subsetOffDiagRowSum_le_offDiagRowSum B _ p.1).trans_lt (mem_domRowSet.mp hp1)
            have hr2 : subsetOffDiagRowSum B (domRowSet A) p.2 < ‖B p.2 p.2‖ :=
              (subsetOffDiagRowSum_le_offDiagRowSum B _ p.2).trans_lt (mem_domRowSet.mp hp2)
            have hden : 0 < ‖B p.1 p.1‖ * ‖B p.2 p.2‖ -
                subsetOffDiagRowSum B (domRowSet A) p.1 *
                  subsetOffDiagRowSum B (domRowSet A) p.2 := by
              have hm := mul_lt_mul'' hr1 hr2 (subsetOffDiagRowSum_nonneg B _ p.1)
                (subsetOffDiagRowSum_nonneg B _ p.2)
              linarith
            rw [ssdd1Phi_def]; dsimp only [A]
            exact (div_nonneg (add_nonneg (norm_nonneg (B p.2 p.2))
                (subsetOffDiagRowSum_nonneg B (domRowSet (b1MainMatrix M)) p.1)) hden.le).trans
              (Finset.le_sup' (f := fun q : ι × ι ↦
                (‖B q.2 q.2‖ + subsetOffDiagRowSum B (domRowSet (b1MainMatrix M)) q.1) /
                  (‖B q.1 q.1‖ * ‖B q.2 q.2‖ -
                    subsetOffDiagRowSum B (domRowSet (b1MainMatrix M)) q.1 *
                      subsetOffDiagRowSum B (domRowSet (b1MainMatrix M)) q.2)) hp)
          exact add_nonneg zero_le_one (mul_nonneg this (subsetOffDiagRowSum_nonneg B _ k))
        exact (div_nonneg hnp hdp.le).trans (Finset.le_sup' (f := fun i ↦
          (1 + ssdd1Phi B (domRowSet A) hN2 * subsetOffDiagRowSum B (domRowSet A) i) /
            (‖B i i‖ - subsetOffDiagRowSum B ((domRowSet A)ᶜ) i -
              ∑ j ∈ domRowSet A, (‖B i j‖ / ‖B j j‖) * ssdd1RowSum B (domRowSet A) j)) hk)
      · exact le_rfl)
  exact hB_bound.trans (mul_le_mul hpref_le (max_le_max hphi_ge hpsi_ge) hmax_nn
    (hpref_nn.trans hpref_le))

/-- For any $B_1$-matrix `M` with `2 ≤ (domRowSet (b1MainMatrix M)).card` and any `d : ι → ℝ`
with `d i ∈ [0, 1]`, the infinity operator norm `‖(convexDiagScale M d)⁻¹‖` is bounded above by
`(|ι| - 1) * (1 + max_{i ∈ N₂(A)} P_i(A) / A_{ii}) * max (b1TildePhi M hN2) (b1TildePsi M hN2)`. -/
theorem linfty_opNorm_inv_convexDiagScale_le_of_isB1Matrix {M : Matrix ι ι ℝ} (hM : IsB1Matrix M)
    (hN2 : 2 ≤ (domRowSet (b1MainMatrix M)).card) {d : ι → ℝ}
    (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) :
    open scoped Matrix.Norms.Operator in
    ‖(convexDiagScale M d)⁻¹‖ ≤
      ((Fintype.card ι : ℝ) - 1) *
        (1 + (domRowSet (b1MainMatrix M)).sup'
          (Finset.card_pos.mp (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hN2)))
          (fun i ↦ sdd1RowSum (b1MainMatrix M) i / b1MainMatrix M i i)) *
        max (b1TildePhi M hN2) (b1TildePsi M hN2) := by
  open scoped Matrix.Norms.Operator in
  have hcard : 2 ≤ Fintype.card ι :=
    hN2.trans (Finset.card_le_univ (domRowSet (b1MainMatrix M)))
  have h1 := linfty_opNorm_inv_convexDiagScale_le_card_sub_one_mul hM hcard hd
  have h2 := b1_main_convexDiagScale_bound hM hN2 hd
  have hn1_nn : 0 ≤ (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_le.mpr hcard
    linarith
  rw [mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hn1_nn)

/-- When a $B_1$-matrix `M` with `2 ≤ (domRowSet (b1MainMatrix M)).card` is also a $Z$-matrix,
the factor `|ι| - 1` is omitted from the upper bound on `‖(convexDiagScale M d)⁻¹‖` for
`d i ∈ [0, 1]`. -/
theorem linfty_opNorm_inv_convexDiagScale_le_of_isB1Matrix_of_isZMatrix {M : Matrix ι ι ℝ}
    (hM : IsB1Matrix M) (hZ : M.IsZMatrix)
    (hN2 : 2 ≤ (domRowSet (b1MainMatrix M)).card) {d : ι → ℝ}
    (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) :
    open scoped Matrix.Norms.Operator in
    ‖(convexDiagScale M d)⁻¹‖ ≤
      (1 + (domRowSet (b1MainMatrix M)).sup'
          (Finset.card_pos.mp (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hN2)))
          (fun i ↦ sdd1RowSum (b1MainMatrix M) i / b1MainMatrix M i i)) *
        max (b1TildePhi M hN2) (b1TildePsi M hN2) := by
  open scoped Matrix.Norms.Operator in
  have hconv_eq : convexDiagScale M d = convexDiagScale (b1MainMatrix M) d := by
    rw [b1MainMatrix_eq_self_of_isZMatrix hZ]
  rw [hconv_eq]
  exact b1_main_convexDiagScale_bound hM hN2 hd

/-- Singleton dominant-block parameter $\widetilde{\phi}(M, i_0) = \max\{1, |A_{i_0 i_0}|^{-1}\}$
associated with `A = b1MainMatrix M` and a row index `i₀`. -/
noncomputable def b1SingletonTildePhi (M : Matrix ι ι ℝ) (i₀ : ι) : ℝ :=
  max 1 (|b1MainMatrix M i₀ i₀|⁻¹)

/-- Singleton dominant-block Schur-complement parameter $\widetilde{\psi}(M, i_0)$ associated with
`A = b1MainMatrix M` and a row index `i₀`. -/
noncomputable def b1SingletonTildePsi (M : Matrix ι ι ℝ) (i₀ : ι) : ℝ :=
  let A := b1MainMatrix M
  if hc : (nondomRowSet A).Nonempty then
    (nondomRowSet A).sup' hc fun i ↦
      (1 + b1SingletonTildePhi M i₀ * subsetOffDiagRowSum A {i₀} i) /
        min 1 (A i i - subsetOffDiagRowSum A (nondomRowSet A) i -
          (|A i i₀| / A i₀ i₀) * sdd1RowSum A i₀)
  else 0

private lemma b1_singleton_main_convexDiagScale_bound {M : Matrix ι ι ℝ} (hM : IsB1Matrix M)
    {i₀ : ι} (hN2 : domRowSet (b1MainMatrix M) = {i₀}) {d : ι → ℝ}
    (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) :
    open scoped Matrix.Norms.Operator in
    ‖(convexDiagScale (b1MainMatrix M) d)⁻¹‖ ≤
      (1 + sdd1RowSum (b1MainMatrix M) i₀ / b1MainMatrix M i₀ i₀) *
        max (b1SingletonTildePhi M i₀) (b1SingletonTildePsi M i₀) := by
  open scoped Matrix.Norms.Operator in
  let A := b1MainMatrix M
  let B := convexDiagScale A d
  let _instNonempty : Nonempty ι := ⟨i₀⟩
  have hSSDD1 : IsSSDD1 B {i₀} := by
    rw [← hN2]
    exact isSSDD1_convexDiagScale_domRowSet (ι := ι) (𝕜 := ℝ) hM.1
      (fun i ↦ by simpa using hM.2 i) (fun _ ↦ by simp) hd
  have hB_diag : ∀ i, B i i = 1 - d i + d i * A i i := fun i ↦ by
    simp [B, convexDiagScale_apply_same]
  have hB_norm_diag : ∀ i, ‖B i i‖ = B i i := fun i ↦ by
    have hAi : 0 < A i i := hM.2 i
    have hpos_i : 0 < B i i := by
      rw [hB_diag i]
      simpa [mul_comm (d i)] using one_sub_add_mul_pos hAi (hd i)
    exact Real.norm_of_nonneg hpos_i.le
  have hA0_pos : 0 < A i₀ i₀ := hM.2 i₀
  have hB0_pos : 0 < B i₀ i₀ := by
    rw [hB_diag i₀]
    simpa [mul_comm (d i₀)] using one_sub_add_mul_pos hA0_pos (hd i₀)
  have hcomp_le : ‖((submatrixBlock B {i₀} {i₀}).comparisonMatrix)⁻¹‖ ≤
      b1SingletonTildePhi M i₀ := by
    have hsing : ‖((submatrixBlock B {i₀} {i₀}).comparisonMatrix)⁻¹‖ ≤ ‖B i₀ i₀‖⁻¹ := by
      let C : Matrix ↥({i₀} : Finset ι) ↥({i₀} : Finset ι) ℝ :=
        (submatrixBlock B {i₀} {i₀}).comparisonMatrix
      let Cinv : Matrix ↥({i₀} : Finset ι) ↥({i₀} : Finset ι) ℝ := Matrix.of fun _ _ ↦ ‖B i₀ i₀‖⁻¹
      have hsub : Subsingleton ↥({i₀} : Finset ι) :=
        ⟨fun x y ↦ Subtype.ext
          ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)⟩
      let u₀ : ↥({i₀} : Finset ι) := ⟨i₀, Finset.mem_singleton_self i₀⟩
      have hmul : C * Cinv = 1 := by
        ext x y
        rw [Subsingleton.elim x u₀, Subsingleton.elim y u₀, Matrix.mul_apply,
          Finset.sum_eq_single u₀ (fun z _ hz ↦ absurd (Subsingleton.elim z u₀) hz)
            (fun h ↦ absurd (Finset.mem_univ u₀) h), one_apply_eq]
        dsimp only [C, Cinv, u₀]
        simp only [comparisonMatrix_apply_self, submatrixBlock_apply, of_apply]
        exact mul_inv_cancel₀ (by rw [hB_norm_diag]; exact hB0_pos.ne')
      rw [inv_eq_right_inv hmul, linfty_opNorm_def]
      have hsup : (Finset.univ : Finset ↥({i₀} : Finset ι)).sup (fun x ↦ ∑ y, ‖Cinv x y‖₊) ≤
          ⟨‖B i₀ i₀‖⁻¹, inv_nonneg.mpr (norm_nonneg _)⟩ := by
        refine Finset.sup_le fun x _ ↦ Subtype.coe_le_coe.mp ?_
        have hsum_eq : ((∑ y, ‖Cinv x y‖₊ : ℝ≥0) : ℝ) = ∑ y, ‖Cinv x y‖ := by
          simp
        refine hsum_eq.trans_le ?_
        rw [Finset.sum_eq_single u₀ (fun z _ hz ↦ absurd (Subsingleton.elim z u₀) hz)
          (fun h ↦ absurd (Finset.mem_univ u₀) h)]
        change ‖‖B i₀ i₀‖⁻¹‖ ≤ ‖B i₀ i₀‖⁻¹
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact_mod_cast hsup
    refine hsing.trans ?_
    rw [hB_norm_diag i₀, b1SingletonTildePhi]
    have hmin_pos : 0 < min 1 (A i₀ i₀) := lt_min zero_lt_one hA0_pos
    have hB0_ge : min 1 (A i₀ i₀) ≤ B i₀ i₀ := by
      rw [hB_diag i₀, min_comm, mul_comm (d i₀)]
      exact min_le_one_sub_add_mul (γ := A i₀ i₀) (hd i₀)
    have hinv_le : (B i₀ i₀)⁻¹ ≤ (min 1 (A i₀ i₀))⁻¹ :=
      (inv_le_inv₀ hB0_pos hmin_pos).mpr hB0_ge
    change (B i₀ i₀)⁻¹ ≤ max 1 (|A i₀ i₀|⁻¹)
    rw [abs_of_pos hA0_pos]
    rcases le_total 1 (A i₀ i₀) with h1A | hA1
    · rw [min_eq_left h1A, inv_one] at hinv_le
      exact hinv_le.trans (le_max_left _ _)
    · rw [min_eq_right hA1] at hinv_le
      exact hinv_le.trans (le_max_right _ _)
  have hphi0 : 0 ≤ b1SingletonTildePhi M i₀ :=
    zero_le_one.trans (le_max_left _ _)
  have hb := linfty_opNorm_inv_le_of_isSSDD1_of_bound hSSDD1 hphi0 hcomp_le
  have hcompl_eq : (({i₀} : Finset ι)ᶜ) = nondomRowSet A := by
    rw [← hN2, compl_domRowSet]
  have hsup_eq : (({i₀} : Finset ι).sup' (Finset.singleton_nonempty i₀)
      fun i ↦ ssdd1RowSum B {i₀} i / ‖B i i‖) ≤ sdd1RowSum A i₀ / A i₀ i₀ := by
    rw [Finset.sup'_singleton, hB_norm_diag i₀, hB_diag i₀]
    have hP0 : ssdd1RowSum B {i₀} i₀ ≤ d i₀ * sdd1RowSum A i₀ := by
      rw [ssdd1RowSum_def, hcompl_eq,
        subsetOffDiagRowSum_convexDiagScale A hd (nondomRowSet A) i₀,
        subsetScaledRowSum_singleton_self, add_zero, sdd1RowSum_def, hN2,
        subsetScaledRowSum_singleton_self, add_zero]
    calc ssdd1RowSum B {i₀} i₀ / (1 - d i₀ + d i₀ * A i₀ i₀)
        ≤ (d i₀ * sdd1RowSum A i₀) / (1 - d i₀ + d i₀ * A i₀ i₀) :=
          div_le_div_of_nonneg_right hP0 (hB_diag i₀ ▸ hB0_pos).le
      _ ≤ sdd1RowSum A i₀ / A i₀ i₀ := by
          simpa [mul_comm (d i₀)] using
            mul_div_one_sub_add_mul_le hA0_pos (sdd1RowSum_nonneg A i₀) (hd i₀)
  have hpsi_le :
      (if hc : (({i₀} : Finset ι)ᶜ).Nonempty then
        (({i₀} : Finset ι)ᶜ).sup' hc fun i ↦
          (1 + b1SingletonTildePhi M i₀ * subsetOffDiagRowSum B {i₀} i) /
            (‖B i i‖ - subsetOffDiagRowSum B (({i₀} : Finset ι)ᶜ) i -
              ∑ j ∈ ({i₀} : Finset ι), (‖B i j‖ / ‖B j j‖) * ssdd1RowSum B {i₀} j)
      else 0) ≤ b1SingletonTildePsi M i₀ := by
    have hrhs_eq : b1SingletonTildePsi M i₀ =
        if hc : (({i₀} : Finset ι)ᶜ).Nonempty then
          (({i₀} : Finset ι)ᶜ).sup' hc fun i ↦
            (1 + b1SingletonTildePhi M i₀ * subsetOffDiagRowSum A {i₀} i) /
              min 1 (A i i - subsetOffDiagRowSum A (({i₀} : Finset ι)ᶜ) i -
                (|A i i₀| / A i₀ i₀) * sdd1RowSum A i₀)
        else 0 := by
      dsimp only [b1SingletonTildePsi]
      rw [← hcompl_eq]
    rw [hrhs_eq]
    split_ifs with hc
    · refine (Finset.sup'_le_iff _ _).mpr fun i hi ↦ ?_
      have hii0 : i ≠ i₀ := fun h ↦ by simp [h] at hi
      have hnum_le : 1 + b1SingletonTildePhi M i₀ * subsetOffDiagRowSum B {i₀} i ≤
          1 + b1SingletonTildePhi M i₀ * subsetOffDiagRowSum A {i₀} i := by
        rw [subsetOffDiagRowSum_convexDiagScale A hd {i₀} i]
        have hR_le : d i * subsetOffDiagRowSum A {i₀} i ≤ subsetOffDiagRowSum A {i₀} i :=
          mul_le_of_le_one_left (subsetOffDiagRowSum_nonneg A _ i) (hd i).2
        nlinarith [hphi0]
      have hdenom_A_pos : 0 < A i i - subsetOffDiagRowSum A (nondomRowSet A) i -
          (|A i i₀| / A i₀ i₀) * sdd1RowSum A i₀ := by
        have hmargin := sdd1DomMargin_pos_of_isSDD1 hM.1 i
        rw [sdd1DomMargin_def, sdd1RowSum_def, hN2,
          subsetScaledRowSum_singleton_of_ne A hii0, Real.norm_of_nonneg hA0_pos.le,
          Real.norm_of_nonneg (hM.2 i).le, Real.norm_eq_abs] at hmargin
        change 0 < A i i -
          (subsetOffDiagRowSum A (nondomRowSet A) i + |A i i₀| * (A.offDiagRowSum i₀ / A i₀ i₀))
          at hmargin
        have hP0_le : (|A i i₀| / A i₀ i₀) * sdd1RowSum A i₀ ≤
            |A i i₀| * (A.offDiagRowSum i₀ / A i₀ i₀) := by
          calc (|A i i₀| / A i₀ i₀) * sdd1RowSum A i₀
              ≤ (|A i i₀| / A i₀ i₀) * A.offDiagRowSum i₀ :=
                mul_le_mul_of_nonneg_left (sdd1RowSum_le_offDiagRowSum A i₀)
                  (div_nonneg (abs_nonneg _) hA0_pos.le)
            _ = |A i i₀| * (A.offDiagRowSum i₀ / A i₀ i₀) := by ring
        linarith
      have hmin_pos : 0 < min 1 (A i i - subsetOffDiagRowSum A (nondomRowSet A) i -
          (|A i i₀| / A i₀ i₀) * sdd1RowSum A i₀) := lt_min zero_lt_one hdenom_A_pos
      have hBij : ‖B i i₀‖ = d i * |A i i₀| := by
        simpa [Real.norm_eq_abs] using norm_convexDiagScale_apply_ne A hd hii0
      have hP0_B : ssdd1RowSum B {i₀} i₀ ≤ d i₀ * sdd1RowSum A i₀ := by
        rw [ssdd1RowSum_def, hcompl_eq,
          subsetOffDiagRowSum_convexDiagScale A hd (nondomRowSet A) i₀,
          subsetScaledRowSum_singleton_self, add_zero, sdd1RowSum_def, hN2,
          subsetScaledRowSum_singleton_self, add_zero]
      have hdenom_B_ge : min 1 (A i i - subsetOffDiagRowSum A (nondomRowSet A) i -
          (|A i i₀| / A i₀ i₀) * sdd1RowSum A i₀) ≤
          ‖B i i‖ - subsetOffDiagRowSum B (({i₀} : Finset ι)ᶜ) i -
            ∑ j ∈ ({i₀} : Finset ι), (‖B i j‖ / ‖B j j‖) * ssdd1RowSum B {i₀} j := by
        rw [Finset.sum_singleton, hB_norm_diag i, hB_diag i, hB_norm_diag i₀, hB_diag i₀,
          hcompl_eq, subsetOffDiagRowSum_convexDiagScale A hd (nondomRowSet A) i, hBij]
        have hfrac : ssdd1RowSum B {i₀} i₀ / (1 - d i₀ + d i₀ * A i₀ i₀) ≤
            sdd1RowSum A i₀ / A i₀ i₀ := by
          have h1 : ssdd1RowSum B {i₀} i₀ / (1 - d i₀ + d i₀ * A i₀ i₀) ≤
              (d i₀ * sdd1RowSum A i₀) / (1 - d i₀ + d i₀ * A i₀ i₀) :=
            div_le_div_of_nonneg_right hP0_B (hB_diag i₀ ▸ hB0_pos).le
          have h2 : (d i₀ * sdd1RowSum A i₀) / (1 - d i₀ + d i₀ * A i₀ i₀) ≤
              sdd1RowSum A i₀ / A i₀ i₀ := by
            simpa [mul_comm (d i₀)] using
              mul_div_one_sub_add_mul_le hA0_pos (sdd1RowSum_nonneg A i₀) (hd i₀)
          exact h1.trans h2
        have hm : (d i * |A i i₀| / (1 - d i₀ + d i₀ * A i₀ i₀)) * ssdd1RowSum B {i₀} i₀ ≤
            d i * ((|A i i₀| / A i₀ i₀) * sdd1RowSum A i₀) := by
          calc (d i * |A i i₀| / (1 - d i₀ + d i₀ * A i₀ i₀)) * ssdd1RowSum B {i₀} i₀
              = (d i * |A i i₀|) * (ssdd1RowSum B {i₀} i₀ / (1 - d i₀ + d i₀ * A i₀ i₀)) := by
                  ring
            _ ≤ (d i * |A i i₀|) * (sdd1RowSum A i₀ / A i₀ i₀) :=
                mul_le_mul_of_nonneg_left hfrac (mul_nonneg (hd i).1 (abs_nonneg _))
            _ = d i * ((|A i i₀| / A i₀ i₀) * sdd1RowSum A i₀) := by ring
        have hinterp := min_le_one_sub_add_mul
          (γ := A i i - subsetOffDiagRowSum A (nondomRowSet A) i -
            (|A i i₀| / A i₀ i₀) * sdd1RowSum A i₀) (hd i)
        rw [min_comm] at hinterp
        linarith
      have hnum_B_nn : 0 ≤ 1 + b1SingletonTildePhi M i₀ * subsetOffDiagRowSum B {i₀} i :=
        add_nonneg zero_le_one (mul_nonneg hphi0 (subsetOffDiagRowSum_nonneg B _ i))
      calc (1 + b1SingletonTildePhi M i₀ * subsetOffDiagRowSum B {i₀} i) /
            (‖B i i‖ - subsetOffDiagRowSum B (({i₀} : Finset ι)ᶜ) i -
              ∑ j ∈ ({i₀} : Finset ι), (‖B i j‖ / ‖B j j‖) * ssdd1RowSum B {i₀} j)
          ≤ (1 + b1SingletonTildePhi M i₀ * subsetOffDiagRowSum B {i₀} i) /
              min 1 (A i i - subsetOffDiagRowSum A (nondomRowSet A) i -
                (|A i i₀| / A i₀ i₀) * sdd1RowSum A i₀) :=
            div_le_div_of_nonneg_left hnum_B_nn hmin_pos hdenom_B_ge
        _ ≤ (1 + b1SingletonTildePhi M i₀ * subsetOffDiagRowSum A {i₀} i) /
              min 1 (A i i - subsetOffDiagRowSum A (nondomRowSet A) i -
                (|A i i₀| / A i₀ i₀) * sdd1RowSum A i₀) :=
            div_le_div_of_nonneg_right hnum_le hmin_pos.le
        _ ≤ (({i₀} : Finset ι)ᶜ).sup' hc fun k ↦
              (1 + b1SingletonTildePhi M i₀ * subsetOffDiagRowSum A {i₀} k) /
                min 1 (A k k - subsetOffDiagRowSum A (({i₀} : Finset ι)ᶜ) k -
                  (|A k i₀| / A i₀ i₀) * sdd1RowSum A i₀) := by
            have heq_f :
                (fun k ↦ (1 + b1SingletonTildePhi M i₀ * subsetOffDiagRowSum A {i₀} k) /
                  min 1 (A k k - subsetOffDiagRowSum A (({i₀} : Finset ι)ᶜ) k -
                    (|A k i₀| / A i₀ i₀) * sdd1RowSum A i₀)) =
                (fun k ↦ (1 + b1SingletonTildePhi M i₀ * subsetOffDiagRowSum A {i₀} k) /
                  min 1 (A k k - subsetOffDiagRowSum A (nondomRowSet A) k -
                    (|A k i₀| / A i₀ i₀) * sdd1RowSum A i₀)) := by
              funext k
              rw [hcompl_eq]
            rw [heq_f]
            exact Finset.le_sup' (f := fun k ↦
              (1 + b1SingletonTildePhi M i₀ * subsetOffDiagRowSum A {i₀} k) /
                min 1 (A k k - subsetOffDiagRowSum A (nondomRowSet A) k -
                  (|A k i₀| / A i₀ i₀) * sdd1RowSum A i₀)) hi
    · exact le_rfl
  have hpref_nn : 0 ≤ 1 + ({i₀} : Finset ι).sup' (Finset.singleton_nonempty i₀)
      (fun i ↦ ssdd1RowSum B {i₀} i / ‖B i i‖) := by
    rw [Finset.sup'_singleton]
    have : 0 ≤ ssdd1RowSum B {i₀} i₀ / ‖B i₀ i₀‖ :=
      div_nonneg (add_nonneg (subsetOffDiagRowSum_nonneg B _ i₀)
        (subsetScaledRowSum_nonneg B _ i₀)) (norm_nonneg _)
    linarith
  exact hb.trans (mul_le_mul (add_le_add_right hsup_eq 1) (max_le_max le_rfl hpsi_le)
    (le_max_of_le_left hphi0) (by linarith))

/-- Upper bound on `‖(convexDiagScale M d)⁻¹‖` for a $B_1$-matrix `M` with singleton dominant row
set `domRowSet (b1MainMatrix M) = {i₀}`, `2 ≤ Fintype.card ι`, and `d i ∈ [0, 1]`. -/
theorem linfty_opNorm_inv_convexDiagScale_le_of_isB1Matrix_card_domRowSet_eq_one
    {M : Matrix ι ι ℝ} (hM : IsB1Matrix M) (hcard : 2 ≤ Fintype.card ι) {i₀ : ι}
    (hN2 : domRowSet (b1MainMatrix M) = {i₀}) {d : ι → ℝ}
    (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) :
    open scoped Matrix.Norms.Operator in
    ‖(convexDiagScale M d)⁻¹‖ ≤
      ((Fintype.card ι : ℝ) - 1) *
        (1 + sdd1RowSum (b1MainMatrix M) i₀ / b1MainMatrix M i₀ i₀) *
        max (b1SingletonTildePhi M i₀) (b1SingletonTildePsi M i₀) := by
  open scoped Matrix.Norms.Operator in
  have hn1_nn : 0 ≤ (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_le.mpr hcard
    linarith
  rw [mul_assoc]
  exact (linfty_opNorm_inv_convexDiagScale_le_card_sub_one_mul hM hcard hd).trans
    (mul_le_mul_of_nonneg_left (b1_singleton_main_convexDiagScale_bound hM hN2 hd) hn1_nn)

/-- Upper bound on `‖(convexDiagScale M d)⁻¹‖` without the factor `|ι| - 1` when `M` is both a
$B_1$-matrix and a $Z$-matrix with singleton dominant row set `domRowSet (b1MainMatrix M) = {i₀}`
and `d i ∈ [0, 1]`. -/
theorem linfty_opNorm_inv_convexDiagScale_le_of_isB1Matrix_of_isZMatrix_card_domRowSet_eq_one
    {M : Matrix ι ι ℝ} (hM : IsB1Matrix M) (hZ : M.IsZMatrix) {i₀ : ι}
    (hN2 : domRowSet (b1MainMatrix M) = {i₀}) {d : ι → ℝ}
    (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) :
    open scoped Matrix.Norms.Operator in
    ‖(convexDiagScale M d)⁻¹‖ ≤
      (1 + sdd1RowSum (b1MainMatrix M) i₀ / b1MainMatrix M i₀ i₀) *
        max (b1SingletonTildePhi M i₀) (b1SingletonTildePsi M i₀) := by
  open scoped Matrix.Norms.Operator in
  have hconv_eq : convexDiagScale M d = convexDiagScale (b1MainMatrix M) d := by
    rw [b1MainMatrix_eq_self_of_isZMatrix hZ]
  rw [hconv_eq]
  exact b1_singleton_main_convexDiagScale_bound hM hN2 hd

end InverseNormBound

/-! ### Application to the Chen–Xiang LCP error bound -/

section LCPErrorBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Componentwise minimum residual vector $r(x)_i = \min\{x_i, (M x + q)_i\}$ of the linear
complementarity problem $\mathrm{LCP}(M, q)$. -/
def lcpResidual (M : Matrix ι ι ℝ) (q x : ι → ℝ) (i : ι) : ℝ :=
  min (x i) ((M *ᵥ x + q) i)

omit [DecidableEq ι] in
/-- Definitional expansion of `lcpResidual`. -/
theorem lcpResidual_def (M : Matrix ι ι ℝ) (q x : ι → ℝ) (i : ι) :
    lcpResidual M q x i = min (x i) ((M *ᵥ x + q) i) := rfl

omit [DecidableEq ι] in
/-- `x` solves `LCP(M, q)` if and only if `lcpResidual M q x = 0`. -/
theorem lcpResidual_eq_zero_iff_isLCPSolution (M : Matrix ι ι ℝ) (q x : ι → ℝ) :
    lcpResidual M q x = 0 ↔ Complementarity.IsLCPSolution M q x := by
  rw [Complementarity.isLCPSolution_iff, funext_iff]
  constructor
  · intro h0
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · have hi := h0 i
      rw [Pi.zero_apply, lcpResidual_def, min_eq_iff] at hi
      rcases hi with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1.ge
      · exact h1 ▸ h2
    · have hi := h0 i
      rw [Pi.zero_apply, lcpResidual_def, min_eq_iff] at hi
      rcases hi with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact h1 ▸ h2
      · exact h1.ge
    · have hi := h0 i
      rw [Pi.zero_apply, lcpResidual_def, min_eq_iff] at hi
      rcases hi with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1, zero_mul]
      · rw [h1, mul_zero]
  · rintro ⟨hx, hMx, hmul⟩ i
    rw [Pi.zero_apply, lcpResidual_def, min_eq_iff]
    rcases mul_eq_zero.mp (hmul i) with h1 | h2
    · exact Or.inl ⟨h1, h1 ▸ hMx i⟩
    · exact Or.inr ⟨h2, h2 ▸ hx i⟩

private lemma exists_convex_comb_sub_min (u v uStar vStar : ℝ) :
    ∃ d ∈ Set.Icc (0 : ℝ) 1,
      (1 - d) * (u - uStar) + d * (v - vStar) = min u v - min uStar vStar := by
  by_cases huv : u - uStar = v - vStar
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    have hdiff : u - v = uStar - vStar := by linarith
    rcases le_total u v with h1 | h2
    · have h1' : uStar ≤ vStar := by linarith
      rw [min_eq_left h1, min_eq_left h1']
      ring
    · have h2' : vStar ≤ uStar := by linarith
      rw [min_eq_right h2, min_eq_right h2', huv]
      ring
  · set Δu := u - uStar
    set Δv := v - vStar
    set Δm := min u v - min uStar vStar
    have hmin_ge : min Δu Δv ≤ Δm := by
      dsimp only [Δu, Δv, Δm]
      rcases le_total u v with h1 | h2
      · rw [min_eq_left h1]
        exact (min_le_left Δu Δv).trans (by dsimp [Δu]; linarith [min_le_left uStar vStar])
      · rw [min_eq_right h2]
        exact (min_le_right Δu Δv).trans (by dsimp [Δv]; linarith [min_le_right uStar vStar])
    have hmin_le : Δm ≤ max Δu Δv := by
      rcases le_total uStar vStar with h1 | h2
      · have h1m : min uStar vStar = uStar := min_eq_left h1
        have hle1 : Δm ≤ Δu := by
          dsimp only [Δu, Δm]
          rw [h1m]
          linarith [min_le_left u v]
        exact hle1.trans (le_max_left Δu Δv)
      · have h2m : min uStar vStar = vStar := min_eq_right h2
        have hle2 : Δm ≤ Δv := by
          dsimp only [Δv, Δm]
          rw [h2m]
          linarith [min_le_right u v]
        exact hle2.trans (le_max_right Δu Δv)
    let d : ℝ := (Δm - Δu) / (Δv - Δu)
    have hden : Δv - Δu ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
    have hd_mem : d ∈ Set.Icc (0 : ℝ) 1 := by
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · have hpos : 0 < Δv - Δu := sub_pos.mpr hlt
        rw [min_eq_left hlt.le] at hmin_ge
        rw [max_eq_right hlt.le] at hmin_le
        refine ⟨div_nonneg (sub_nonneg.mpr hmin_ge) hpos.le,
          (div_le_one hpos).mpr (sub_le_sub_right hmin_le Δu)⟩
      · have hneg : Δv - Δu < 0 := sub_neg.mpr hgt
        have hpos : 0 < Δu - Δv := sub_pos.mpr hgt
        rw [min_eq_right hgt.le] at hmin_ge
        rw [max_eq_left hgt.le] at hmin_le
        have hd_eq : d = (Δu - Δm) / (Δu - Δv) := by
          dsimp only [d]
          field_simp [hden]
          ring
        rw [hd_eq]
        refine ⟨div_nonneg (sub_nonneg.mpr hmin_le) hpos.le,
          (div_le_one hpos).mpr (sub_le_sub_left hmin_ge Δu)⟩
    refine ⟨d, hd_mem, ?_⟩
    have hden' : (v - vStar) - (u - uStar) ≠ 0 := hden
    dsimp only [d, Δu, Δv, Δm]
    field_simp [hden']
    ring

/-- Chen–Xiang linearization identity: for any solution `xStar` of `LCP(M, q)` and any vector
`x : ι → ℝ`, there exists `d : ι → ℝ` with `d i ∈ [0, 1]` such that
`convexDiagScale M d *ᵥ (x - xStar) = lcpResidual M q x`. -/
theorem exists_convexDiagScale_mulVec_sub_eq_lcpResidual (M : Matrix ι ι ℝ) (q xStar x : ι → ℝ)
    (hxStar : Complementarity.IsLCPSolution M q xStar) :
    ∃ d : ι → ℝ, (∀ i, d i ∈ Set.Icc (0 : ℝ) 1) ∧
      convexDiagScale M d *ᵥ (x - xStar) = lcpResidual M q x := by
  have hcoord : ∀ i : ι, ∃ di ∈ Set.Icc (0 : ℝ) 1,
      (1 - di) * (x i - xStar i) + di * ((M *ᵥ x + q) i - (M *ᵥ xStar + q) i) =
        lcpResidual M q x i := fun i ↦ by
    obtain ⟨di, hdi, heq⟩ :=
      exists_convex_comb_sub_min (x i) ((M *ᵥ x + q) i) (xStar i) ((M *ᵥ xStar + q) i)
    have h0 : lcpResidual M q xStar i = 0 :=
      congrFun ((lcpResidual_eq_zero_iff_isLCPSolution M q xStar).mpr hxStar) i
    rw [lcpResidual_def] at h0
    refine ⟨di, hdi, ?_⟩
    rw [lcpResidual_def]
    linarith
  choose d hd hlin using hcoord
  refine ⟨d, hd, funext fun i ↦ ?_⟩
  have hrow : (convexDiagScale M d *ᵥ (x - xStar)) i =
      (1 - d i) * (x i - xStar i) + d i * ((M *ᵥ (x - xStar)) i) := by
    simp only [convexDiagScale_def, RCLike.ofReal_real_eq_id, id_eq, sub_mulVec, add_mulVec,
      one_mulVec, ← mulVec_mulVec, mulVec_diagonal, Pi.sub_apply, Pi.add_apply]
    ring
  have hMx : (M *ᵥ (x - xStar)) i = (M *ᵥ x + q) i - (M *ᵥ xStar + q) i := by
    rw [mulVec_sub, Pi.sub_apply, Pi.add_apply, Pi.add_apply]
    ring
  rw [hrow, hMx, hlin i]

private lemma norm_sub_le_mul_lcpResidual_of_opNorm_le {M : Matrix ι ι ℝ} (hM : IsB1Matrix M)
    {q xStar : ι → ℝ} (hxStar : Complementarity.IsLCPSolution M q xStar) (x : ι → ℝ) {C : ℝ}
    (hC : open scoped Matrix.Norms.Operator in
      ∀ d : ι → ℝ, (∀ i, d i ∈ Set.Icc (0 : ℝ) 1) → ‖(convexDiagScale M d)⁻¹‖ ≤ C) :
    ‖x - xStar‖ ≤ C * ‖lcpResidual M q x‖ := by
  open scoped Matrix.Norms.Operator in
  obtain ⟨d, hd, heq⟩ := exists_convexDiagScale_mulVec_sub_eq_lcpResidual M q xStar x hxStar
  obtain ⟨u, hu⟩ := isUnit_convexDiagScale_of_isB1Matrix hM hd
  have hinv_u : (convexDiagScale M d)⁻¹ = ↑(u⁻¹) := by
    rw [← hu]
    exact inv_eq_left_inv (Units.inv_mul u)
  have hdiff : x - xStar = (convexDiagScale M d)⁻¹ *ᵥ lcpResidual M q x := by
    rw [hinv_u, ← heq, ← hu, mulVec_mulVec, Units.inv_mul, one_mulVec]
  calc ‖x - xStar‖
      = ‖(convexDiagScale M d)⁻¹ *ᵥ lcpResidual M q x‖ := by rw [hdiff]
    _ ≤ ‖(convexDiagScale M d)⁻¹‖ * ‖lcpResidual M q x‖ :=
        Matrix.linfty_opNorm_mulVec _ _
    _ ≤ C * ‖lcpResidual M q x‖ := mul_le_mul_of_nonneg_right (hC d hd) (norm_nonneg _)

/-- Error bound for $\mathrm{LCP}(M, q)$ with a $B_1$-matrix `M` satisfying
`2 ≤ (domRowSet (b1MainMatrix M)).card`: if `xStar` solves `LCP(M, q)`, then for every `x : ι → ℝ`,
`‖x - xStar‖` is bounded above by
`(|ι| - 1) * (1 + max_{i ∈ N₂(A)} P_i(A) / A_{ii}) * max (b1TildePhi M hN2) (b1TildePsi M hN2)`
multiplied by `‖lcpResidual M q x‖`. -/
theorem norm_sub_le_of_isB1Matrix_isLCPSolution {M : Matrix ι ι ℝ} (hM : IsB1Matrix M)
    (hN2 : 2 ≤ (domRowSet (b1MainMatrix M)).card) {q xStar : ι → ℝ}
    (hxStar : Complementarity.IsLCPSolution M q xStar) (x : ι → ℝ) :
    ‖x - xStar‖ ≤
      ((Fintype.card ι : ℝ) - 1) *
        (1 + (domRowSet (b1MainMatrix M)).sup'
          (Finset.card_pos.mp (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hN2)))
          (fun i ↦ sdd1RowSum (b1MainMatrix M) i / b1MainMatrix M i i)) *
        max (b1TildePhi M hN2) (b1TildePsi M hN2) *
        ‖lcpResidual M q x‖ :=
  norm_sub_le_mul_lcpResidual_of_opNorm_le hM hxStar x fun _ hd ↦
    linfty_opNorm_inv_convexDiagScale_le_of_isB1Matrix hM hN2 hd

/-- Error bound for $\mathrm{LCP}(M, q)$ when `M` is both a $B_1$-matrix and a $Z$-matrix with
`2 ≤ (domRowSet (b1MainMatrix M)).card`, omitting the factor `|ι| - 1`. -/
theorem norm_sub_le_of_isB1Matrix_of_isZMatrix_isLCPSolution {M : Matrix ι ι ℝ} (hM : IsB1Matrix M)
    (hZ : M.IsZMatrix) (hN2 : 2 ≤ (domRowSet (b1MainMatrix M)).card) {q xStar : ι → ℝ}
    (hxStar : Complementarity.IsLCPSolution M q xStar) (x : ι → ℝ) :
    ‖x - xStar‖ ≤
      (1 + (domRowSet (b1MainMatrix M)).sup'
          (Finset.card_pos.mp (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hN2)))
          (fun i ↦ sdd1RowSum (b1MainMatrix M) i / b1MainMatrix M i i)) *
        max (b1TildePhi M hN2) (b1TildePsi M hN2) *
        ‖lcpResidual M q x‖ :=
  norm_sub_le_mul_lcpResidual_of_opNorm_le hM hxStar x fun _ hd ↦
    linfty_opNorm_inv_convexDiagScale_le_of_isB1Matrix_of_isZMatrix hM hZ hN2 hd

/-- Error bound for $\mathrm{LCP}(M, q)$ with a $B_1$-matrix `M` having singleton dominant row set
`domRowSet (b1MainMatrix M) = {i₀}` and `2 ≤ Fintype.card ι`: if `xStar` solves `LCP(M, q)`, then
for every `x : ι → ℝ`, `‖x - xStar‖` is bounded above by the singleton bound multiplied by
`‖lcpResidual M q x‖`. -/
theorem norm_sub_le_of_isB1Matrix_card_domRowSet_eq_one_isLCPSolution {M : Matrix ι ι ℝ}
    (hM : IsB1Matrix M) (hcard : 2 ≤ Fintype.card ι) {i₀ : ι}
    (hN2 : domRowSet (b1MainMatrix M) = {i₀}) {q xStar : ι → ℝ}
    (hxStar : Complementarity.IsLCPSolution M q xStar) (x : ι → ℝ) :
    ‖x - xStar‖ ≤
      ((Fintype.card ι : ℝ) - 1) *
        (1 + sdd1RowSum (b1MainMatrix M) i₀ / b1MainMatrix M i₀ i₀) *
        max (b1SingletonTildePhi M i₀) (b1SingletonTildePsi M i₀) *
        ‖lcpResidual M q x‖ :=
  norm_sub_le_mul_lcpResidual_of_opNorm_le hM hxStar x fun _ hd ↦
    linfty_opNorm_inv_convexDiagScale_le_of_isB1Matrix_card_domRowSet_eq_one hM hcard hN2 hd

/-- Error bound for $\mathrm{LCP}(M, q)$ without the factor `|ι| - 1` when `M` is both a
$B_1$-matrix and a $Z$-matrix with singleton dominant row set
`domRowSet (b1MainMatrix M) = {i₀}`. -/
theorem norm_sub_le_of_isB1Matrix_of_isZMatrix_card_domRowSet_eq_one_isLCPSolution
    {M : Matrix ι ι ℝ} (hM : IsB1Matrix M) (hZ : M.IsZMatrix) {i₀ : ι}
    (hN2 : domRowSet (b1MainMatrix M) = {i₀}) {q xStar : ι → ℝ}
    (hxStar : Complementarity.IsLCPSolution M q xStar) (x : ι → ℝ) :
    ‖x - xStar‖ ≤
      (1 + sdd1RowSum (b1MainMatrix M) i₀ / b1MainMatrix M i₀ i₀) *
        max (b1SingletonTildePhi M i₀) (b1SingletonTildePsi M i₀) *
        ‖lcpResidual M q x‖ :=
  norm_sub_le_mul_lcpResidual_of_opNorm_le hM hxStar x fun _ hd ↦
    linfty_opNorm_inv_convexDiagScale_le_of_isB1Matrix_of_isZMatrix_card_domRowSet_eq_one
      hM hZ hN2 hd

/-- Concrete $3 \times 3$ non-Z-matrix $B_1$-matrix witness
`![![2, -1, -1], ![1, 4, 1], ![1, 1, 4]]` verifying joint satisfiability of `IsB1Matrix`,
non-Z-matrix status, `IsPMatrix`, `2 ≤ (domRowSet (b1MainMatrix M)).card`, and nonemptiness of
`nondomRowSet (b1MainMatrix M)`. -/
theorem exists_isB1Matrix_not_isZMatrix_threeByThree :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      IsB1Matrix M ∧ ¬ M.IsZMatrix ∧ M.IsPMatrix ∧
      (nondomRowSet (b1MainMatrix M)).Nonempty ∧
      2 ≤ (domRowSet (b1MainMatrix M)).card := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j : Fin 3 ↦
      if i = j then (if i = 0 then 2 else 4) else if i = 0 then -1 else 1
  have hr : ∀ i : Fin 3, b1RowMax M i = if i = 0 then 0 else 1 := fun i ↦ by
    fin_cases i
    · refine b1RowMax_eq_zero_iff.mpr fun j hji ↦ ?_
      fin_cases j <;> simp_all [M]
    · refine le_antisymm (b1RowMax_le_of_forall zero_le_one fun j hji ↦ ?_) ?_
      · fin_cases j <;> simp_all [M]
      · simpa [M] using le_b1RowMax_of_ne M (i := (1 : Fin 3)) (j := (0 : Fin 3)) (by decide)
    · refine le_antisymm (b1RowMax_le_of_forall zero_le_one fun j hji ↦ ?_) ?_
      · fin_cases j <;> simp_all [M]
      · simpa [M] using le_b1RowMax_of_ne M (i := (2 : Fin 3)) (j := (0 : Fin 3)) (by decide)
  have hA_off : ∀ i : Fin 3, (b1MainMatrix M).offDiagRowSum i = if i = 0 then 2 else 0 := fun i ↦ by
    fin_cases i
    · simp [offDiagRowSum_def, Fin.sum_univ_three, Finset.sum_erase_eq_sub, b1MainMatrix_apply,
        hr, M]
      norm_num
    · simp [offDiagRowSum_def, Fin.sum_univ_three, Finset.sum_erase_eq_sub, b1MainMatrix_apply,
        hr, M]
    · simp [offDiagRowSum_def, Fin.sum_univ_three, Finset.sum_erase_eq_sub, b1MainMatrix_apply,
        hr, M]
  have hA_nondom : nondomRowSet (b1MainMatrix M) = {0} := by
    ext i
    rw [mem_nondomRowSet, hA_off]
    fin_cases i <;> simp [b1MainMatrix_apply, hr, M] <;> norm_num
  have hA_dom : domRowSet (b1MainMatrix M) = {1, 2} := by
    ext i
    rw [mem_domRowSet, hA_off]
    fin_cases i <;> simp [b1MainMatrix_apply, hr, M] <;> norm_num
  have hA_sdd1 : IsSDD1 (b1MainMatrix M) := fun i ↦ by
    rw [sdd1RowSum_def, hA_nondom, hA_dom, subsetOffDiagRowSum_def, subsetScaledRowSum_def]
    fin_cases i <;>
      simp [hA_off, b1MainMatrix_apply, hr, M] <;>
      norm_num
  have hA_diag : ∀ i : Fin 3, 0 < b1MainMatrix M i i := fun i ↦ by
    simp only [b1MainMatrix_apply, hr, M, Matrix.of_apply]
    split_ifs <;> norm_num
  have hB1 : IsB1Matrix M := ⟨hA_sdd1, hA_diag⟩
  have hnZ : ¬ M.IsZMatrix := fun hZ ↦ by
    have h10 := (isZMatrix_iff.mp hZ) (by decide : (1 : Fin 3) ≠ 0)
    simp [M] at h10
    linarith
  exact ⟨M, hB1, hnZ, hB1.isPMatrix, ⟨0, by simp [hA_nondom]⟩, by simp [hA_dom]⟩

/-- A $6 \times 6$ non-$Z$-matrix $B_1$-matrix $M$ ($M_{ii} = 2$, $M_{01} = 0$, and $M_{ij} = 1$
otherwise) with $A = I_6 - E_{01}$, $N_1(A) = \{0\} \neq \emptyset$, and $|N_2(A)| = 5 \ge 2$ for
which $B = I_6 - D + D A$ is a $Z$-matrix for every $d \in [0, 1]^6$ and the unscaled product bound
`(1 + max_{i ∈ N₂(A)} P_i(A) / A_{ii}) * max (b1TildePhi M hN2) (b1TildePsi M hN2)` equals `2`,
whereas at $d = (1, \dots, 1)$ row `0` of $M^{-1}$ is `(3/4, 1/2, -1/4, -1/4, -1/4, -1/4)` so
`‖(convexDiagScale M d)⁻¹‖ = 9/4 > 2`. -/
theorem erratum_theorem5_2_zmatrix_counterexample :
    open scoped Matrix.Norms.Operator in
    ∃ M : Matrix (Fin 6) (Fin 6) ℝ,
      IsB1Matrix M ∧
      (nondomRowSet (b1MainMatrix M)).Nonempty ∧
      2 ≤ (domRowSet (b1MainMatrix M)).card ∧
      (∀ d : Fin 6 → ℝ, (∀ i, d i ∈ Set.Icc (0 : ℝ) 1) →
        (convexDiagScale (b1MainMatrix M) d).IsZMatrix) ∧
      (∀ hN2 : 2 ≤ (domRowSet (b1MainMatrix M)).card,
        (1 + (domRowSet (b1MainMatrix M)).sup'
            (Finset.card_pos.mp (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hN2)))
            (fun i ↦ sdd1RowSum (b1MainMatrix M) i / b1MainMatrix M i i)) *
          max (b1TildePhi M hN2) (b1TildePsi M hN2) = 2) ∧
      (∃ d : Fin 6 → ℝ, (∀ i, d i ∈ Set.Icc (0 : ℝ) 1) ∧
        2 < ‖(convexDiagScale M d)⁻¹‖) := by
  open scoped Matrix.Norms.Operator in
  obtain ⟨M, hM_eq⟩ : ∃ M : Matrix (Fin 6) (Fin 6) ℝ,
      ∀ i j : Fin 6, M i j = if i = j then 2 else if i = 0 ∧ j = 1 then 0 else 1 :=
    ⟨Matrix.of fun i j : Fin 6 ↦ if i = j then 2 else if i = 0 ∧ j = 1 then 0 else 1,
      fun _ _ ↦ rfl⟩
  have hr : ∀ i : Fin 6, b1RowMax M i = 1 := fun i ↦ by
    refine le_antisymm (b1RowMax_le_of_forall zero_le_one fun j hji ↦ by
      rw [hM_eq, ite_eq_right hji.symm]
      split_ifs <;> norm_num) ?_
    fin_cases i
    · simpa [hM_eq] using le_b1RowMax_of_ne M (i := (0 : Fin 6)) (j := (2 : Fin 6)) (by decide)
    · simpa [hM_eq] using le_b1RowMax_of_ne M (i := (1 : Fin 6)) (j := (0 : Fin 6)) (by decide)
    · simpa [hM_eq] using le_b1RowMax_of_ne M (i := (2 : Fin 6)) (j := (0 : Fin 6)) (by decide)
    · simpa [hM_eq] using le_b1RowMax_of_ne M (i := (3 : Fin 6)) (j := (0 : Fin 6)) (by decide)
    · simpa [hM_eq] using le_b1RowMax_of_ne M (i := (4 : Fin 6)) (j := (0 : Fin 6)) (by decide)
    · simpa [hM_eq] using le_b1RowMax_of_ne M (i := (5 : Fin 6)) (j := (0 : Fin 6)) (by decide)
  set A := b1MainMatrix M
  have hA_apply : ∀ i j : Fin 6,
      A i j = if i = j then 1 else if i = 0 ∧ j = 1 then -1 else 0 := fun i j ↦ by
    dsimp only [A]
    rw [b1MainMatrix_apply, hr, hM_eq]
    split_ifs <;> norm_num
  have hA_off0 : A.offDiagRowSum 0 = 1 := by
    rw [offDiagRowSum_def]
    simp [Fin.sum_univ_succ, hA_apply]
  have hA_off_pos : ∀ i : Fin 6, i ≠ 0 → A.offDiagRowSum i = 0 := fun i hi ↦ by
    rw [offDiagRowSum_def]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [hA_apply, ite_eq_right hji.symm, ite_eq_right (fun h ↦ hi h.1), norm_zero]
  have hA_dom : domRowSet A = Finset.univ.erase 0 := by
    ext i
    rw [mem_domRowSet, Finset.mem_erase]
    rcases eq_or_ne i 0 with rfl | hi
    · simp [hA_off0, hA_apply]
    · simp [hi, hA_off_pos i hi, hA_apply]
  have hA_nondom : nondomRowSet A = {0} := by
    rw [← compl_domRowSet, hA_dom]
    ext i
    simp
  have hA_sdd1 : IsSDD1 A := fun i ↦ by
    rw [sdd1RowSum_def, hA_nondom, hA_dom, subsetOffDiagRowSum_def, subsetScaledRowSum_def]
    fin_cases i <;>
      simp [Fin.sum_univ_succ, hA_off_pos, hA_apply]
  have hA_diag : ∀ i : Fin 6, 0 < A i i := fun i ↦ by
    rw [hA_apply]
    simp
  have hne0 : (nondomRowSet A).Nonempty := ⟨0, by simp [hA_nondom]⟩
  have hcard : 2 ≤ (domRowSet A).card := by simp [hA_dom]
  refine ⟨M, ⟨hA_sdd1, hA_diag⟩, hne0, hcard, ?_, ?_, ?_⟩
  · intro d hd
    rw [isZMatrix_iff]
    intro i j hij
    rw [convexDiagScale_apply_ne A d hij, RCLike.ofReal_real_eq_id, id_eq,
      hA_apply, ite_eq_right hij]
    split_ifs
    · linarith [(hd i).1]
    · simp
  · intro hN2
    have hP_dom0 : ∀ i ∈ domRowSet A, sdd1RowSum A i = 0 := fun i hi ↦ by
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp (hA_dom ▸ hi)).1
      rw [sdd1RowSum_def, hA_nondom, hA_dom, subsetOffDiagRowSum_def, subsetScaledRowSum_def]
      simp [Fin.sum_univ_succ, hi0, hA_off_pos, hA_apply]
    have hsup0 :
        (domRowSet A).sup'
            (Finset.card_pos.mp (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hN2)))
            (fun i ↦ sdd1RowSum A i / A i i) = 0 := by
      refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ ?_) ?_
      · simp [hP_dom0 i hi]
      · refine Finset.le_sup'_of_le
            (f := fun i ↦ sdd1RowSum A i / A i i) (b := (1 : Fin 6)) (by simp [hA_dom]) ?_
        simp [hP_dom0 1 (by simp [hA_dom])]
    have hphi1 : b1TildePhi M hN2 = 1 := by
      rw [b1TildePhi_def]
      dsimp only
      refine le_antisymm (Finset.sup'_le _ _ fun p hp ↦ ?_) ?_
      · have hp1 : p.1 ≠ 0 := (Finset.mem_erase.mp (hA_dom ▸ (Finset.mem_offDiag.mp hp).1)).1
        have hp2 : p.2 ≠ 0 := (Finset.mem_erase.mp (hA_dom ▸ (Finset.mem_offDiag.mp hp).2.1)).1
        have hR1 : subsetOffDiagRowSum A (domRowSet A) p.1 = 0 :=
          le_antisymm ((subsetOffDiagRowSum_le_offDiagRowSum _ _ _).trans_eq (hA_off_pos p.1 hp1))
            (subsetOffDiagRowSum_nonneg _ _ _)
        have hR2 : subsetOffDiagRowSum A (domRowSet A) p.2 = 0 :=
          le_antisymm ((subsetOffDiagRowSum_le_offDiagRowSum _ _ _).trans_eq (hA_off_pos p.2 hp2))
            (subsetOffDiagRowSum_nonneg _ _ _)
        change (max 1 (A p.2 p.2) + subsetOffDiagRowSum A (domRowSet A) p.1) /
          min (min 1 (min (A p.1 p.1) (A p.2 p.2)))
            (A p.1 p.1 * A p.2 p.2 -
              subsetOffDiagRowSum A (domRowSet A) p.1 *
                subsetOffDiagRowSum A (domRowSet A) p.2) ≤ 1
        simp [hR1, hR2, hA_apply]
      · have hp : ((1 : Fin 6), (2 : Fin 6)) ∈ (domRowSet A).offDiag := by
          simp [hA_dom]
        refine Finset.le_sup'_of_le
            (f := fun q : Fin 6 × Fin 6 ↦
              (max 1 (A q.2 q.2) + subsetOffDiagRowSum A (domRowSet A) q.1) /
              min (min 1 (min (A q.1 q.1) (A q.2 q.2)))
                (A q.1 q.1 * A q.2 q.2 -
                  subsetOffDiagRowSum A (domRowSet A) q.1 *
                    subsetOffDiagRowSum A (domRowSet A) q.2))
            hp ?_
        have hR1 : subsetOffDiagRowSum A (domRowSet A) 1 = 0 :=
          le_antisymm ((subsetOffDiagRowSum_le_offDiagRowSum _ _ _).trans_eq
            (hA_off_pos 1 (by decide))) (subsetOffDiagRowSum_nonneg _ _ _)
        have hR2 : subsetOffDiagRowSum A (domRowSet A) 2 = 0 :=
          le_antisymm ((subsetOffDiagRowSum_le_offDiagRowSum _ _ _).trans_eq
            (hA_off_pos 2 (by decide))) (subsetOffDiagRowSum_nonneg _ _ _)
        simp [hR1, hR2, hA_apply]
    have hpsi2 : b1TildePsi M hN2 = 2 := by
      rw [b1TildePsi_def]
      dsimp only
      rw [dite_eq_left hne0, hphi1]
      have h0_mem : (0 : Fin 6) ∈ nondomRowSet A := by simp [hA_nondom]
      have h0_val :
          (1 + 1 * subsetOffDiagRowSum A (domRowSet A) 0) /
            min 1 (A 0 0 - subsetOffDiagRowSum A (nondomRowSet A) 0 -
              ∑ j ∈ domRowSet A, (|A 0 j| / A j j) * sdd1RowSum A j) = 2 := by
        have hsum0 : (∑ j ∈ domRowSet A, (|A 0 j| / A j j) * sdd1RowSum A j) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [hP_dom0 j hj]
        rw [hsum0, hA_dom, subsetOffDiagRowSum_def, hA_nondom, subsetOffDiagRowSum_def]
        simp [Fin.sum_univ_succ, hA_apply]
        norm_num
      refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ ?_) ?_
      · have hi0 : i = 0 := Finset.mem_singleton.mp (hA_nondom ▸ hi)
        subst hi0
        exact h0_val.le
      · exact Finset.le_sup'_of_le
            (f := fun k : Fin 6 ↦
              (1 + 1 * subsetOffDiagRowSum A (domRowSet A) k) /
                min 1 (A k k - subsetOffDiagRowSum A (nondomRowSet A) k -
                  ∑ j ∈ domRowSet A, (|A k j| / A j j) * sdd1RowSum A j))
            (b := (0 : Fin 6)) h0_mem h0_val.ge
    rw [hsup0, hphi1, hpsi2]
    norm_num
  · refine ⟨fun _ ↦ 1, fun _ ↦ ⟨zero_le_one, le_rfl⟩, ?_⟩
    have hconv1 : convexDiagScale M (fun _ : Fin 6 ↦ (1 : ℝ)) = M := by
      ext i j
      simp [convexDiagScale_def]
    rw [hconv1]
    let V : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j : Fin 6 ↦
      if i = 0 then
        if j = 0 then (3 / 4 : ℝ) else if j = 1 then (1 / 2 : ℝ) else (-1 / 4 : ℝ)
      else if i = j then
        if i = 1 then (3 / 4 : ℝ) else (7 / 8 : ℝ)
      else if j = 1 then (-1 / 4 : ℝ)
      else (-1 / 8 : ℝ)
    have hMV : M * V = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hM_eq, V, Matrix.mul_apply, Fin.sum_univ_succ] <;>
        norm_num
    have hinv : M⁻¹ = V := inv_eq_right_inv hMV
    rw [hinv, linfty_opNorm_def]
    have hrow0_le : (∑ j : Fin 6, ‖V 0 j‖₊) ≤
        Finset.univ.sup fun i : Fin 6 ↦ ∑ j : Fin 6, ‖V i j‖₊ :=
      Finset.le_sup (f := fun i : Fin 6 ↦ ∑ j : Fin 6, ‖V i j‖₊) (Finset.mem_univ (0 : Fin 6))
    have hrow0_coe : ((∑ j : Fin 6, ‖V 0 j‖₊ : ℝ≥0) : ℝ) ≤
        ((Finset.univ.sup fun i : Fin 6 ↦ ∑ j : Fin 6, ‖V i j‖₊ : ℝ≥0) : ℝ) :=
      NNReal.coe_le_coe.mpr hrow0_le
    have hrow0_val : ((∑ j : Fin 6, ‖V 0 j‖₊ : ℝ≥0) : ℝ) = 9 / 4 := by
      simp only [Fin.sum_univ_succ, V, Matrix.of_apply]
      norm_num
    linarith

/-- Concrete $8 \times 8$ real $Z$-matrix and $B_1$-matrix whose diagonal-scaling inverse norm
`‖(convexDiagScale section5ExampleMatrix d)⁻¹‖` is bounded above by `2622 / 625 = 4.1952` for all
`d : Fin 8 → ℝ` with `d i ∈ [0, 1]`. -/
noncomputable def section5ExampleMatrix : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of ![![15 / 2, -2, -2, -2, -9 / 10, 0, -1 / 2, -1 / 10],
    ![-12, 103 / 5, -7, 0, -9 / 10, -3 / 5, -1 / 10, 0],
    ![-7 / 2, -11 / 5, 7, 0, -7 / 5, 0, 0, -1 / 10],
    ![-62 / 5, -35, -7, 56, -8 / 5, 0, -1 / 10, 0],
    ![-3 / 25, 0, 0, 0, 6 / 5, -4 / 25, 0, 0],
    ![0, 0, -1 / 5, -3 / 25, 0, 6 / 5, 0, 0],
    ![0, 0, -4 / 25, 0, -1 / 10, 0, 6 / 5, 0],
    ![-1 / 10, 0, -3 / 25, 0, 0, 0, 0, 6 / 5]]

private lemma section5Example_isZMatrix : section5ExampleMatrix.IsZMatrix := by
  rw [isZMatrix_iff]; intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | norm_num [section5ExampleMatrix, Matrix.of_apply]

private lemma section5Example_offDiagRowSum (i : Fin 8) :
    section5ExampleMatrix.offDiagRowSum i =
      ![15 / 2, 103 / 5, 36 / 5, 561 / 10, 7 / 25, 8 / 25, 13 / 50, 11 / 50] i := by
  fin_cases i <;> simp [offDiagRowSum_def, Fin.sum_univ_eight, Finset.sum_erase_eq_sub,
    section5ExampleMatrix] <;> norm_num

private lemma section5Example_nondomRowSet :
    nondomRowSet section5ExampleMatrix = {0, 1, 2, 3} := by
  ext i; rw [mem_nondomRowSet, section5Example_offDiagRowSum]
  fin_cases i <;> norm_num [section5ExampleMatrix, Matrix.of_apply]

private lemma section5Example_domRowSet : domRowSet section5ExampleMatrix = {4, 5, 6, 7} := by
  ext i; rw [mem_domRowSet, section5Example_offDiagRowSum]
  fin_cases i <;> norm_num [section5ExampleMatrix, Matrix.of_apply]

private lemma section5Example_subsetOffDiagRowSum_nondom (i : Fin 8) :
    subsetOffDiagRowSum section5ExampleMatrix (nondomRowSet section5ExampleMatrix) i =
      ![6, 19, 57 / 10, 272 / 5, 3 / 25, 8 / 25, 4 / 25, 11 / 50] i := by
  rw [subsetOffDiagRowSum_def, section5Example_nondomRowSet]
  fin_cases i <;> simp [section5ExampleMatrix] <;> norm_num

private lemma section5Example_subsetOffDiagRowSum_dom (i : Fin 8) :
    subsetOffDiagRowSum section5ExampleMatrix (domRowSet section5ExampleMatrix) i =
      ![3 / 2, 8 / 5, 3 / 2, 17 / 10, 4 / 25, 0, 1 / 10, 0] i := by
  rw [subsetOffDiagRowSum_def, section5Example_domRowSet]
  fin_cases i <;> simp [section5ExampleMatrix] <;> norm_num

private lemma section5Example_sdd1RowSum (i : Fin 8) :
    sdd1RowSum section5ExampleMatrix i =
      ![1901 / 300, 2327 / 120, 1209 / 200, 10959 / 200, 61 / 375, 8 / 25, 11 / 60, 11 / 50] i := by
  rw [sdd1RowSum_def, section5Example_subsetOffDiagRowSum_nondom, subsetScaledRowSum_def,
    section5Example_domRowSet]
  simp_rw [section5Example_offDiagRowSum, section5ExampleMatrix, Matrix.of_apply]
  fin_cases i <;> simp <;> norm_num

/-- Verification that `section5ExampleMatrix` is both a $B_1$-matrix and a $Z$-matrix with row
partition `nondomRowSet = {0, 1, 2, 3}` and `domRowSet = {4, 5, 6, 7}`, exact error-bound constant
`2622 / 625`, and `‖(convexDiagScale section5ExampleMatrix d)⁻¹‖ ≤ 2622 / 625` for all
`d : Fin 8 → ℝ` with `d i ∈ [0, 1]`. -/
theorem section5Example_bound :
    open scoped Matrix.Norms.Operator in
    IsB1Matrix section5ExampleMatrix ∧
    section5ExampleMatrix.IsZMatrix ∧
    nondomRowSet (b1MainMatrix section5ExampleMatrix) = {0, 1, 2, 3} ∧
    domRowSet (b1MainMatrix section5ExampleMatrix) = {4, 5, 6, 7} ∧
    (∀ hN2 : 2 ≤ (domRowSet (b1MainMatrix section5ExampleMatrix)).card,
      (1 + (domRowSet (b1MainMatrix section5ExampleMatrix)).sup'
          (Finset.card_pos.mp (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hN2)))
          (fun i ↦ sdd1RowSum (b1MainMatrix section5ExampleMatrix) i /
            b1MainMatrix section5ExampleMatrix i i)) *
        max (b1TildePhi section5ExampleMatrix hN2) (b1TildePsi section5ExampleMatrix hN2) =
        2622 / 625) ∧
    (∀ d : Fin 8 → ℝ, (∀ i, d i ∈ Set.Icc (0 : ℝ) 1) →
      ‖(convexDiagScale section5ExampleMatrix d)⁻¹‖ ≤ 2622 / 625) := by
  open scoped Matrix.Norms.Operator in
  have hZ := section5Example_isZMatrix
  have hA : b1MainMatrix section5ExampleMatrix = section5ExampleMatrix :=
    b1MainMatrix_eq_self_of_isZMatrix hZ
  have hB1 : IsB1Matrix section5ExampleMatrix := by
    rw [isB1Matrix_iff, hA]; refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [section5Example_sdd1RowSum]
      fin_cases i <;> norm_num [section5ExampleMatrix, Matrix.of_apply]
    · fin_cases i <;> norm_num [section5ExampleMatrix, Matrix.of_apply]
  have hconst : ∀ hN2 : 2 ≤ (domRowSet (b1MainMatrix section5ExampleMatrix)).card,
      (1 + (domRowSet (b1MainMatrix section5ExampleMatrix)).sup'
          (Finset.card_pos.mp (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hN2)))
          (fun i ↦ sdd1RowSum (b1MainMatrix section5ExampleMatrix) i /
            b1MainMatrix section5ExampleMatrix i i)) *
        max (b1TildePhi section5ExampleMatrix hN2) (b1TildePsi section5ExampleMatrix hN2) =
        2622 / 625 := fun hN2 ↦ by
    have hsup : (domRowSet (b1MainMatrix section5ExampleMatrix)).sup'
        (Finset.card_pos.mp (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hN2)))
        (fun i ↦ sdd1RowSum (b1MainMatrix section5ExampleMatrix) i /
          b1MainMatrix section5ExampleMatrix i i) = 4 / 15 := by
      refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun i hi ↦ ?_) ?_
      · simp only [hA, section5Example_domRowSet, Finset.mem_insert, Finset.mem_singleton] at hi
        rw [hA, section5Example_sdd1RowSum]
        rcases hi with rfl | rfl | rfl | rfl <;> norm_num [section5ExampleMatrix, Matrix.of_apply]
      · have h5 : (5 : Fin 8) ∈ domRowSet (b1MainMatrix section5ExampleMatrix) := by
          simp [hA, section5Example_domRowSet]
        refine le_trans ?_ (Finset.le_sup' (fun i ↦ sdd1RowSum (b1MainMatrix section5ExampleMatrix)
          i / b1MainMatrix section5ExampleMatrix i i) h5)
        rw [hA, section5Example_sdd1RowSum]
        norm_num [section5ExampleMatrix, Matrix.of_apply]
    have hphi : b1TildePhi section5ExampleMatrix hN2 = 34 / 25 := by
      rw [b1TildePhi_def]; dsimp only
      refine le_antisymm ((Finset.sup'_le_iff _ _).mpr ?_) ?_
      · rintro ⟨i, j⟩ hp
        simp only [Finset.mem_offDiag, hA, section5Example_domRowSet, Finset.mem_insert,
          Finset.mem_singleton] at hp
        rw [hA]
        simp only [section5Example_subsetOffDiagRowSum_dom]
        rcases hp with ⟨rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl, hij⟩
        all_goals first | exact absurd rfl hij | norm_num [section5ExampleMatrix, Matrix.of_apply]
      · have hp45 : ((4 : Fin 8), (5 : Fin 8)) ∈
            (domRowSet (b1MainMatrix section5ExampleMatrix)).offDiag := by
          simp [hA, section5Example_domRowSet]
        refine le_trans ?_ (Finset.le_sup' _ hp45)
        rw [hA]
        simp only [section5Example_subsetOffDiagRowSum_dom]
        norm_num [section5ExampleMatrix, Matrix.of_apply]
    have hpsi : b1TildePsi section5ExampleMatrix hN2 = 414 / 125 := by
      have hne1 : (nondomRowSet (b1MainMatrix section5ExampleMatrix)).Nonempty :=
        ⟨0, by simp [hA, section5Example_nondomRowSet]⟩
      rw [b1TildePsi_def]; dsimp only; rw [dite_eq_left hne1, hphi]
      refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun i hi ↦ ?_) ?_
      · simp only [hA, section5Example_nondomRowSet, Finset.mem_insert, Finset.mem_singleton] at hi
        rw [hA, section5Example_subsetOffDiagRowSum_dom,
          section5Example_subsetOffDiagRowSum_nondom, section5Example_domRowSet]
        simp only [section5Example_sdd1RowSum]
        rcases hi with rfl | rfl | rfl | rfl <;> norm_num [section5ExampleMatrix, Matrix.of_apply]
      · have h3 : (3 : Fin 8) ∈ nondomRowSet (b1MainMatrix section5ExampleMatrix) := by
          simp [hA, section5Example_nondomRowSet]
        refine le_trans ?_ (Finset.le_sup' _ h3)
        rw [hA, section5Example_subsetOffDiagRowSum_dom,
          section5Example_subsetOffDiagRowSum_nondom, section5Example_domRowSet]
        simp only [section5Example_sdd1RowSum]
        norm_num [section5ExampleMatrix, Matrix.of_apply]
    rw [hsup, hphi, hpsi]; norm_num
  refine ⟨hB1, hZ, hA.symm ▸ section5Example_nondomRowSet,
    hA.symm ▸ section5Example_domRowSet, hconst, fun d hd ↦ ?_⟩
  have hN2 : 2 ≤ (domRowSet (b1MainMatrix section5ExampleMatrix)).card := by
    simp [hA, section5Example_domRowSet]
  exact (linfty_opNorm_inv_convexDiagScale_le_of_isB1Matrix_of_isZMatrix hB1 hZ hN2 hd).trans_eq
    (hconst hN2)

end LCPErrorBound

end Papers.arxiv_2504_14308
