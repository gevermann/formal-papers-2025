module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Kumar, Hemangi Madhusudan Shah,
   Bankteshwar Tiwari, "The Funk-Finsler Structure in the Constant Curvature Spaces",
   arXiv:2502.16149, https://arxiv.org/abs/2502.16149. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_16149/README.md.
-/

public import Papers.arxiv_2502_16149.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-!
# Zermelo Navigation for the Constant-Curvature Funk–Finsler Metric

Formalization of Section 5 of Kumar–Shah–Tiwari (`arXiv:2502.16149v1`) on `diskE r` for
`IsAdmissibleRadius ε r`: the Zermelo navigation factor `c = 1 - ‖β_ε‖²_α`, the navigation
Riemannian metric `h(x)` (`zermeloHMat`, symmetric and positive definite), the repaired wind
vector field `W(x) = -b_ε^♯ / c` (`zermeloWVec`), the norm identity `‖W‖_h = ‖β_ε‖_α < 1`,
reconstruction of `(alphaMat r x, betaVec ε r x, funkFinsler ε r)` from
`(zermeloHMat ε r x, -zermeloWVec ε r x)`, the navigation defining equation
`h(ξ / F_ε - W) = 1`, and an explicit rational counterexample refuting the sign-omitted
formula `(4.101A)` (`zermeloWErrataVec`).

## Main declarations

- **Zermelo navigation data**: `zermeloC_eq`, `zermeloC_pos`, `zermeloHMat_eq`,
  `zermeloHMat_isSymm`, `zermeloHMat_posDef`, `zermeloWVec_eq`, `zermeloWVec_norm_sq`,
  `zermeloWVec_norm_lt_one`.
- **Randers reconstruction & navigation equation**: `zermeloAlphaMatrix_zermelo_eq`,
  `zermeloBetaVec_zermelo_eq`, `zermeloNorm_zermelo_eq_funkFinsler`,
  `zermeloMetric_zermelo_eq_funkFinsler`, `zermelo_navigation_eq`,
  `zermelo_navigation_eq_iff`.
- **Errata sign witness**: `eq_4_101A_errata_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2502.16149v1`):
  - Display `c = 1 - ‖β_F‖²_{α_F}` (line 670): `zermeloC_eq`, `zermeloC_pos`.
  - Equation `(4.100A)` (`\label{eqn 4.100A}`, line 674): `zermeloHMat_eq`, `zermeloHMat_isSymm`,
    `zermeloHMat_posDef`.
  - Equation `(4.101A)` (`\label{eqn 4.101A}`, line 678, sign repaired): `zermeloWVec_eq`,
    `eq_4_101A_errata_counterexample`.
  - Identity `‖W‖²_h = ‖β_F‖²_{α_F}` (line 681): `zermeloWVec_norm_sq`, `zermeloWVec_norm_lt_one`.
  - Proposition 5.1 (lines 683–685): `zermeloAlphaMatrix_zermelo_eq`,
    `zermeloBetaVec_zermelo_eq`, `zermeloNorm_zermelo_eq_funkFinsler`,
    `zermeloMetric_zermelo_eq_funkFinsler`, `zermelo_navigation_eq`,
    `zermelo_navigation_eq_iff`.

## Formalization Notes

- In `\label{eqn 4.101A}` (`main.tex:678`), the printed formula for `W` omits the minus sign
  from `W^i = -b^i / c` on line 656 (`zermeloWErrataVec` vs `zermeloWVec`). We repair the sign
  in `zermeloWVec_eq` and prove the rational witness `eq_4_101A_errata_counterexample` at
  `ε = 0`, `r = 1`, `x = (1/2, 0)`, `ξ = (1, 0)`.
-/

public section

namespace Papers.arxiv_2502_16149

open Matrix
open scoped RealInnerProductSpace

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma r_pos_of_mem_diskE {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) :
    0 < r := lt_of_le_of_lt (norm_nonneg x) (mem_diskE_iff.mp hx)

/-! ### 1. Zermelo Navigation Factor, Metric Matrix, and Wind Field -/

/-- Exact navigation factor identity `1 - ‖β_ε‖²_α = zermeloC ε r x` on `diskE r`. -/
theorem zermeloC_eq {ε r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hεr : IsAdmissibleRadius ε r) (hx : x ∈ diskE r) :
    1 - FinslerGeometry.covectorNormSq (alphaMat r x) (betaVec ε r x) = zermeloC ε r x :=
  one_sub_covectorNormSq_alphaMat_betaVec hεr hx

/-- Strict positivity `0 < zermeloC ε r x` on `diskE r` under `IsAdmissibleRadius ε r`. -/
theorem zermeloC_pos {ε r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hεr : IsAdmissibleRadius ε r) (hx : x ∈ diskE r) : 0 < zermeloC ε r x := by
  linarith [zermeloC_eq hεr hx, covectorNormSq_alphaMat_betaVec_lt_one hεr hx]

/-- Explicit Zermelo Riemannian metric matrix identity
`zermeloHMat ε r x = zermeloC ε r x • (alphaMat r x - b_ε b_εᵀ)` on `diskE r`. -/
theorem zermeloHMat_eq {ε r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hεr : IsAdmissibleRadius ε r) (hx : x ∈ diskE r) :
    zermeloHMat ε r x =
      zermeloC ε r x •
        (alphaMat r x - vecMulVec (betaVec ε r x).ofLp (betaVec ε r x).ofLp) := by
  have hr : 0 < r := r_pos_of_mem_diskE hx
  have hd : 0 < r ^ 2 - ‖x‖ ^ 2 := sub_norm_sq_pos hx
  have h1 : 0 < 1 + ε * ‖x‖ ^ 2 := one_add_eps_norm_sq_pos hεr hx
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, smul_eq_mul,
    zermeloHMat_apply, zermeloC_apply, alphaMat_apply, betaVec_apply]
  by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;>
    (field_simp [hr.ne', hd.ne', h1.ne']; ring)

/-- Symmetry of `zermeloHMat ε r x`. -/
theorem zermeloHMat_isSymm (ε r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (zermeloHMat ε r x).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, zermeloHMat_apply, zermeloHMat_apply]
  by_cases hij : i = j
  · subst hij; ring
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    ring

/-- Positive definiteness of `zermeloHMat ε r x` on `diskE r` under `IsAdmissibleRadius ε r`. -/
theorem zermeloHMat_posDef {ε r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hεr : IsAdmissibleRadius ε r) (hx : x ∈ diskE r) : (zermeloHMat ε r x).PosDef := by
  have hHerm : (zermeloHMat ε r x).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact (zermeloHMat_isSymm ε r x).eq
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun w hw ↦ ?_⟩
  let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 w
  have ha : 0 < w ⬝ᵥ (alphaMat r x *ᵥ w) := by
    simpa only [star_trivial] using (alphaMat_posDef hx).dotProduct_mulVec_pos hw
  have hcs : ⟪betaVec ε r x, ξ⟫ ^ 2 ≤
      FinslerGeometry.covectorNormSq (alphaMat r x) (betaVec ε r x) *
        (w ⬝ᵥ (alphaMat r x *ᵥ w)) := by
    simpa only [ξ, WithLp.ofLp_toLp] using
      FinslerGeometry.sq_inner_le_covectorNormSq_mul_quad (alphaMat_posDef hx) (betaVec ε r x) ξ
  have hlt : FinslerGeometry.covectorNormSq (alphaMat r x) (betaVec ε r x) < 1 :=
    covectorNormSq_alphaMat_betaVec_lt_one hεr hx
  have hdiff : 0 < w ⬝ᵥ (alphaMat r x *ᵥ w) - ⟪betaVec ε r x, ξ⟫ ^ 2 := by nlinarith
  have hvec : vecMulVec (betaVec ε r x).ofLp (betaVec ε r x).ofLp *ᵥ w =
      ⟪betaVec ε r x, ξ⟫ • (betaVec ε r x).ofLp := by
    ext i
    simp only [mulVec, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two, ξ]
    ring
  have hdot : w ⬝ᵥ (betaVec ε r x).ofLp = ⟪betaVec ε r x, ξ⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hquad : w ⬝ᵥ (zermeloHMat ε r x *ᵥ w) =
      zermeloC ε r x * (w ⬝ᵥ (alphaMat r x *ᵥ w) - ⟪betaVec ε r x, ξ⟫ ^ 2) := by
    rw [zermeloHMat_eq hεr hx, smul_mulVec, sub_mulVec, hvec, dotProduct_smul, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, hdot]
    ring
  rw [star_trivial, hquad]
  exact mul_pos (zermeloC_pos hεr hx) hdiff

/-- Repaired Zermelo wind vector field `W = -c⁻¹ a⁻¹ b_ε` on `diskE r` under
`IsAdmissibleRadius ε r`. -/
theorem zermeloWVec_eq {ε r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hεr : IsAdmissibleRadius ε r) (hx : x ∈ diskE r) :
    zermeloWVec ε r x =
      -((zermeloC ε r x)⁻¹ • WithLp.toLp 2 (alphaInvMat r x *ᵥ (betaVec ε r x).ofLp)) := by
  have hr : 0 < r := r_pos_of_mem_diskE hx
  have hd : 0 < r ^ 2 - ‖x‖ ^ 2 := sub_norm_sq_pos hx
  have h1 : 0 < 1 + ε * ‖x‖ ^ 2 := one_add_eps_norm_sq_pos hεr hx
  have h2 : 0 < 1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2 := one_sub_eps_sq_r_sq_norm_sq_pos hεr hx
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := norm_sq_fin2 x
  ext i
  simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, zermeloWVec_apply, zermeloC_apply,
    mulVec, dotProduct, Fin.sum_univ_two, alphaInvMat_apply, betaVec_apply, hnorm]
  fin_cases i <;>
    (simp only [Fin.isValue]; norm_num;
     field_simp [hr.ne', (hnorm ▸ hd).ne', (hnorm ▸ h1).ne', (hnorm ▸ h2).ne']; ring)

/-- Norm identity `‖W‖²_h = ‖β_ε‖²_α` on `diskE r` under `IsAdmissibleRadius ε r`. -/
theorem zermeloWVec_norm_sq {ε r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hεr : IsAdmissibleRadius ε r) (hx : x ∈ diskE r) :
    FinslerGeometry.riemannianNorm (zermeloHMat ε r x) (zermeloWVec ε r x) ^ 2 =
      FinslerGeometry.covectorNormSq (alphaMat r x) (betaVec ε r x) := by
  have hr : 0 < r := r_pos_of_mem_diskE hx
  have h1 : 0 < 1 + ε * ‖x‖ ^ 2 := one_add_eps_norm_sq_pos hεr hx
  have h2 : 0 < 1 - ε ^ 2 * r ^ 2 * ‖x‖ ^ 2 := one_sub_eps_sq_r_sq_norm_sq_pos hεr hx
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := norm_sq_fin2 x
  rw [FinslerGeometry.sq_riemannianNorm (zermeloHMat_posDef hεr hx).posSemidef,
    covectorNormSq_alphaMat_betaVec hεr hx]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, zermeloWVec_apply, zermeloHMat_apply, hnorm]
  norm_num
  field_simp [hr.ne', (hnorm ▸ h1).ne', (hnorm ▸ h2).ne']
  ring

/-- Strict sub-unit wind bound `‖W‖_h < 1` on `diskE r` under `IsAdmissibleRadius ε r`. -/
theorem zermeloWVec_norm_lt_one {ε r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hεr : IsAdmissibleRadius ε r) (hx : x ∈ diskE r) :
    FinslerGeometry.riemannianNorm (zermeloHMat ε r x) (zermeloWVec ε r x) < 1 := by
  have hsq : FinslerGeometry.riemannianNorm (zermeloHMat ε r x) (zermeloWVec ε r x) ^ 2 < 1 := by
    rw [zermeloWVec_norm_sq hεr hx]
    exact covectorNormSq_alphaMat_betaVec_lt_one hεr hx
  nlinarith [FinslerGeometry.riemannianNorm_nonneg (zermeloHMat ε r x) (zermeloWVec ε r x)]

/-! ### 2. Reconstruction of the Funk–Finsler Randers Metric and Navigation Equation -/

private lemma zermeloLambda_zermelo_eq {ε r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hεr : IsAdmissibleRadius ε r) (hx : x ∈ diskE r) :
    FinslerGeometry.zermeloLambda (zermeloHMat ε r x) (-zermeloWVec ε r x) = zermeloC ε r x := by
  rw [FinslerGeometry.zermeloLambda_eq_one_sub_sq_riemannianNorm _ _
      (zermeloHMat_posDef hεr hx).posSemidef,
    FinslerGeometry.riemannianNorm_neg, zermeloWVec_norm_sq hεr hx, zermeloC_eq hεr hx]

private lemma zermeloHMat_mulVec_neg_zermeloWVec {ε r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hεr : IsAdmissibleRadius ε r) (hx : x ∈ diskE r) :
    zermeloHMat ε r x *ᵥ (-zermeloWVec ε r x).ofLp = zermeloC ε r x • (betaVec ε r x).ofLp := by
  have hc : zermeloC ε r x ≠ 0 := (zermeloC_pos hεr hx).ne'
  have hnegW : (-zermeloWVec ε r x).ofLp =
      (zermeloC ε r x)⁻¹ • (alphaInvMat r x *ᵥ (betaVec ε r x).ofLp) := by
    rw [WithLp.ofLp_neg, zermeloWVec_eq hεr hx, WithLp.ofLp_neg, neg_neg, WithLp.ofLp_smul,
      WithLp.ofLp_toLp]
  have hvec : vecMulVec (betaVec ε r x).ofLp (betaVec ε r x).ofLp *ᵥ
      (alphaInvMat r x *ᵥ (betaVec ε r x).ofLp) =
      FinslerGeometry.covectorNormSq (alphaMat r x) (betaVec ε r x) • (betaVec ε r x).ofLp := by
    ext i
    have hcov : (betaVec ε r x).ofLp ⬝ᵥ (alphaInvMat r x *ᵥ (betaVec ε r x).ofLp) =
        FinslerGeometry.covectorNormSq (alphaMat r x) (betaVec ε r x) := by
      rw [FinslerGeometry.covectorNormSq_apply, alphaMat_inv hx]
    simp only [mulVec, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hcov]
    simp only [dotProduct, Fin.sum_univ_two]
    ring
  rw [zermeloHMat_eq hεr hx, hnegW, smul_mulVec, mulVec_smul, smul_smul, mul_inv_cancel₀ hc,
    one_smul, sub_mulVec, mulVec_mulVec, alphaMat_mul_alphaInvMat hx, one_mulVec, hvec]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← zermeloC_eq hεr hx]
  ring

/-- Recovering `alphaMat r x` as `zermeloAlphaMatrix (zermeloHMat ε r x) (-zermeloWVec ε r x)` on
`diskE r`. -/
theorem zermeloAlphaMatrix_zermelo_eq {ε r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hεr : IsAdmissibleRadius ε r) (hx : x ∈ diskE r) :
    FinslerGeometry.zermeloAlphaMatrix (zermeloHMat ε r x) (-zermeloWVec ε r x) =
      alphaMat r x := by
  have hc : zermeloC ε r x ≠ 0 := (zermeloC_pos hεr hx).ne'
  have hvv : vecMulVec (zermeloC ε r x • (betaVec ε r x).ofLp)
      (zermeloC ε r x • (betaVec ε r x).ofLp) =
      (zermeloC ε r x * zermeloC ε r x) •
        vecMulVec (betaVec ε r x).ofLp (betaVec ε r x).ofLp := by
    ext i j
    simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [FinslerGeometry.zermeloAlphaMatrix_def, zermeloLambda_zermelo_eq hεr hx,
    zermeloHMat_mulVec_neg_zermeloWVec hεr hx, hvv, zermeloHMat_eq hεr hx, smul_smul, smul_smul,
    inv_mul_cancel₀ hc, one_smul,
    show (zermeloC ε r x)⁻¹ ^ 2 * (zermeloC ε r x * zermeloC ε r x) = 1 by field_simp [hc],
    one_smul, sub_add_cancel]

/-- Recovering `betaVec ε r x` as `zermeloBetaVec (zermeloHMat ε r x) (-zermeloWVec ε r x)` on
`diskE r`. -/
theorem zermeloBetaVec_zermelo_eq {ε r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hεr : IsAdmissibleRadius ε r) (hx : x ∈ diskE r) :
    FinslerGeometry.zermeloBetaVec (zermeloHMat ε r x) (-zermeloWVec ε r x) = betaVec ε r x := by
  have hc : zermeloC ε r x ≠ 0 := (zermeloC_pos hεr hx).ne'
  rw [FinslerGeometry.zermeloBetaVec_def, zermeloLambda_zermelo_eq hεr hx,
    zermeloHMat_mulVec_neg_zermeloWVec hεr hx, WithLp.toLp_smul, smul_smul,
    inv_mul_cancel₀ hc, one_smul, WithLp.toLp_ofLp]

/-- Recovering `funkFinsler ε r x ξ` from the Zermelo navigation Randers norm
`zermeloNorm (zermeloHMat ε r x) (-zermeloWVec ε r x) ξ` on `diskE r`. -/
theorem zermeloNorm_zermelo_eq_funkFinsler {ε r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hεr : IsAdmissibleRadius ε r) (hx : x ∈ diskE r) (ξ : EuclideanSpace ℝ (Fin 2)) :
    FinslerGeometry.zermeloNorm (zermeloHMat ε r x) (-zermeloWVec ε r x) ξ =
      funkFinsler ε r x ξ := by
  rw [FinslerGeometry.zermeloNorm_apply, zermeloAlphaMatrix_zermelo_eq hεr hx,
    zermeloBetaVec_zermelo_eq hεr hx, funkFinsler_eq hx, alphaNorm_def, betaForm_def]

/-- Recovering `funkFinsler ε r` from the Zermelo navigation metric family
`zermeloMetric (zermeloHMat ε r) (-zermeloWVec ε r)` on `diskE r`. -/
theorem zermeloMetric_zermelo_eq_funkFinsler {ε r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hεr : IsAdmissibleRadius ε r) (hx : x ∈ diskE r) (ξ : EuclideanSpace ℝ (Fin 2)) :
    FinslerGeometry.zermeloMetric (zermeloHMat ε r) (-zermeloWVec ε r) x ξ =
      funkFinsler ε r x ξ := by
  rw [FinslerGeometry.zermeloMetric_apply]
  exact zermeloNorm_zermelo_eq_funkFinsler hεr hx ξ

/-- Zermelo navigation defining identity `h(ξ / F_ε(x, ξ) - W(x)) = 1` for nonzero tangent
vectors `ξ` on `diskE r` under `IsAdmissibleRadius ε r`. -/
theorem zermelo_navigation_eq {ε r : ℝ} {x ξ : EuclideanSpace ℝ (Fin 2)}
    (hεr : IsAdmissibleRadius ε r) (hx : x ∈ diskE r) (hξ : ξ ≠ 0) :
    FinslerGeometry.riemannianNorm (zermeloHMat ε r x)
      ((funkFinsler ε r x ξ)⁻¹ • ξ - zermeloWVec ε r x) = 1 := by
  have hv : FinslerGeometry.riemannianNorm (zermeloHMat ε r x) (-zermeloWVec ε r x) < 1 := by
    rw [FinslerGeometry.riemannianNorm_neg]
    exact zermeloWVec_norm_lt_one hεr hx
  rw [← zermeloNorm_zermelo_eq_funkFinsler hεr hx ξ, sub_eq_add_neg]
  exact FinslerGeometry.zermeloNorm_navigation_eq (zermeloHMat_posDef hεr hx) hv hξ

/-- Positive uniqueness characterization of `funkFinsler ε r x ξ` via Zermelo navigation. -/
theorem zermelo_navigation_eq_iff {ε r : ℝ} {x ξ : EuclideanSpace ℝ (Fin 2)}
    (hεr : IsAdmissibleRadius ε r) (hx : x ∈ diskE r) (hξ : ξ ≠ 0) {t : ℝ} (ht : 0 < t) :
    funkFinsler ε r x ξ = t ↔
      FinslerGeometry.riemannianNorm (zermeloHMat ε r x) (t⁻¹ • ξ - zermeloWVec ε r x) = 1 := by
  have hv : FinslerGeometry.riemannianNorm (zermeloHMat ε r x) (-zermeloWVec ε r x) < 1 := by
    rw [FinslerGeometry.riemannianNorm_neg]
    exact zermeloWVec_norm_lt_one hεr hx
  rw [← zermeloNorm_zermelo_eq_funkFinsler hεr hx ξ, sub_eq_add_neg]
  exact FinslerGeometry.zermeloNorm_navigation_eq_iff (zermeloHMat_posDef hεr hx) hv hξ ht

/-! ### 3. Rational Counterexample to the Sign-Omitted Wind Formula -/

/-- Explicit rational witness at `ε = 0`, `r = 1`, `x = (1/2, 0)`, and `ξ = (1, 0)` showing that
the sign-omitted wind vector `zermeloWErrataVec` violates the Zermelo navigation identity. -/
theorem eq_4_101A_errata_counterexample :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    IsAdmissibleRadius 0 1 ∧ x ∈ diskE 1 ∧ ξ ≠ 0 ∧
      FinslerGeometry.riemannianNorm (zermeloHMat 0 1 x)
        ((funkFinsler 0 1 x ξ)⁻¹ • ξ - zermeloWErrataVec 0 1 x) ≠ 1 := by
  intro x ξ
  have hx_norm_sq : ‖x‖ ^ 2 = (1 / 4 : ℝ) := by
    rw [norm_sq_fin2]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hx_mem : x ∈ diskE 1 := by
    rw [mem_diskE_sq_iff zero_le_one, hx_norm_sq]
    norm_num
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    have h := congrFun (congrArg WithLp.ofLp h0) 0
    simp [ξ] at h
  have hξ_norm_sq : ‖ξ‖ ^ 2 = (1 : ℝ) := by
    rw [norm_sq_fin2]
    simp only [ξ, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hinner : ⟪x, ξ⟫ = (1 / 2 : ℝ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp only [x, ξ, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hF : funkFinsler 0 1 x ξ = 2 := by
    rw [funkFinsler_eq hx_mem ξ, alphaNorm_eq hx_mem ξ, betaForm_apply,
      hx_norm_sq, hξ_norm_sq, hinner, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, betaVec_apply, betaVec_apply, hx_norm_sq]
    simp only [x, ξ, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hdiff : (funkFinsler 0 1 x ξ)⁻¹ • ξ - zermeloWErrataVec 0 1 x = 0 := by
    ext i
    rw [hF]
    fin_cases i <;>
      (simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        zermeloWErrataVec_apply, x, ξ]; norm_num)
  have hrad : IsAdmissibleRadius 0 1 := by
    rw [isAdmissibleRadius_iff]
    norm_num
  refine ⟨hrad, hx_mem, hξ_ne, ?_⟩
  rw [hdiff, FinslerGeometry.riemannianNorm_zero]
  norm_num

end Papers.arxiv_2502_16149
end
