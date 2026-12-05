module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Alternating Weighted Residual
   Flows and the Non-Commutative Gap", arXiv:2512.06968, https://arxiv.org/abs/2512.06968v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveOperator.SqrtLimit

/-!
# The Weighted Residual Transformation

This module formalizes the nonlinear weighted residual map `Φ_P(R) := R^{1/2} (I - P) R^{1/2}` for
bounded operators on a Hilbert space `H` over `RCLike 𝕜`:

1. **Basic operator and order properties**: `weightedResidual P R`, its factorization as
   `((1 - P) ∘L R.posSqrt)† ∘L ((1 - P) ∘L R.posSqrt)` when `P` is an orthogonal projection,
   positivity `0 ≤ weightedResidual P R`, self-adjointness, the quadratic form identity
   `re ⟪weightedResidual P R x, x⟫_𝕜 = ‖(1 - P) (R.posSqrt x)‖ ^ 2`, Loewner dominance
   `weightedResidual P R ≤ R` when `0 ≤ R`, boundary values at `0`, and positive homogeneity.
2. **Range and fixed-point characterizations**: `range_le_posSqrt`,
   `posSqrt_range_le_of_range_le`, `range_posSqrt_le_ker_iff`, and the fixed-point
   characterizations `weightedResidual_eq_self_iff_comp_posSqrt` and `weightedResidual_eq_self_iff`:
   `weightedResidual P R = R ↔ R.range ≤ P.ker`.
3. **Commuting regime**: `weightedResidual_eq_comp_one_sub_of_commute`
   (`weightedResidual P R = R ∘L (1 - P)` whenever `0 ≤ R` and `Commute R P`) and the exact
   equivalence `weightedResidual_eq_compression_iff_commute`
   (`weightedResidual P R = (1 - P) ∘L R ∘L (1 - P) ↔ Commute R P`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2512_06968.weightedResidual`
* `Papers.arxiv_2512_06968.weightedResidual_nonneg`
* `Papers.arxiv_2512_06968.weightedResidual_le_self`
* `Papers.arxiv_2512_06968.weightedResidual_smul_of_nonneg`
* `Papers.arxiv_2512_06968.weightedResidual_eq_self_iff`
* `Papers.arxiv_2512_06968.weightedResidual_eq_comp_one_sub_of_commute`
* `Papers.arxiv_2512_06968.weightedResidual_eq_compression_iff_commute`

## Source correspondence

`iwr.tex` (arXiv:2512.06968v1):
* Section 2 (`thm:it`, Corollary): `weightedResidual`, `weightedResidual_nonneg`,
  `re_inner_weightedResidual_eq_norm_sq`, `weightedResidual_le_self`, `range_le_posSqrt`,
  `posSqrt_range_le_of_range_le`, `range_posSqrt_le_ker_iff`,
  `weightedResidual_eq_self_iff_comp_posSqrt`, `weightedResidual_eq_self_iff`.
* Section 4 (Discussion item 2): `weightedResidual_eq_compression_iff_commute`.
* Section 5 (`prop:5-9`): `weightedResidual_eq_comp_one_sub_of_commute`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06968

open scoped InnerProductSpace InnerProduct

section WeightedResidual

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The **weighted residual transformation** `Φ_P(R) := R^{1/2} (I - P) R^{1/2}` associated to
an operator `P` and an operator `R`. -/
noncomputable def weightedResidual (P R : H →L[𝕜] H) : H →L[𝕜] H :=
  R.posSqrt ∘L (1 - P) ∘L R.posSqrt

/-- Definitional unfolding of `weightedResidual`. -/
theorem weightedResidual_def (P R : H →L[𝕜] H) :
    weightedResidual P R = R.posSqrt ∘L (1 - P) ∘L R.posSqrt := by
  rfl

/-- Pointwise evaluation of `weightedResidual`. -/
@[simp, grind =]
theorem weightedResidual_apply (P R : H →L[𝕜] H) (x : H) :
    weightedResidual P R x = R.posSqrt ((1 - P) (R.posSqrt x)) := by
  rfl

private lemma posSqrt_comp_starProj_comp_posSqrt {Q : H →L[𝕜] H} (hQ : IsStarProjection Q)
    (R : H →L[𝕜] H) :
    R.posSqrt ∘L Q ∘L R.posSqrt = (Q ∘L R.posSqrt)† ∘L (Q ∘L R.posSqrt) := by
  have hsq : Q ∘L Q = Q := hQ.isIdempotentElem.eq
  rw [ContinuousLinearMap.adjoint_comp, hQ.isSelfAdjoint.adjoint_eq,
    ContinuousLinearMap.adjoint_posSqrt]
  calc R.posSqrt ∘L Q ∘L R.posSqrt
      = R.posSqrt ∘L (Q ∘L Q) ∘L R.posSqrt := by rw [hsq]
    _ = (R.posSqrt ∘L Q) ∘L (Q ∘L R.posSqrt) := by
        simp only [ContinuousLinearMap.comp_assoc]

/-- When `P` is an orthogonal projection, `weightedResidual P R` factors as `A† ∘L A` for
`A = (1 - P) ∘L R.posSqrt`. -/
theorem weightedResidual_eq_adjoint_comp {P : H →L[𝕜] H} (hP : IsStarProjection P)
    (R : H →L[𝕜] H) :
    weightedResidual P R = ((1 - P) ∘L R.posSqrt)† ∘L ((1 - P) ∘L R.posSqrt) := by
  rw [weightedResidual_def]
  exact posSqrt_comp_starProj_comp_posSqrt hP.one_sub R

/-- For an orthogonal projection `P`, `weightedResidual P R` is positive. -/
theorem isPositive_weightedResidual {P : H →L[𝕜] H} (hP : IsStarProjection P) (R : H →L[𝕜] H) :
    (weightedResidual P R).IsPositive := by
  rw [weightedResidual_eq_adjoint_comp hP]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self _

/-- For an orthogonal projection `P`, `weightedResidual P R` is nonnegative in the Loewner
order. -/
theorem weightedResidual_nonneg {P : H →L[𝕜] H} (hP : IsStarProjection P) (R : H →L[𝕜] H) :
    0 ≤ weightedResidual P R :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_weightedResidual hP R)

/-- For an orthogonal projection `P`, `weightedResidual P R` is self-adjoint. -/
theorem isSelfAdjoint_weightedResidual {P : H →L[𝕜] H} (hP : IsStarProjection P) (R : H →L[𝕜] H) :
    IsSelfAdjoint (weightedResidual P R) :=
  (isPositive_weightedResidual hP R).isSelfAdjoint

/-- Quadratic form identity for `weightedResidual P R` when `P` is an orthogonal projection. -/
theorem inner_weightedResidual_self {P : H →L[𝕜] H} (hP : IsStarProjection P) (R : H →L[𝕜] H)
    (x : H) :
    ⟪weightedResidual P R x, x⟫_𝕜 = ⟪(1 - P) (R.posSqrt x), (1 - P) (R.posSqrt x)⟫_𝕜 := by
  rw [weightedResidual_eq_adjoint_comp hP, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply]

/-- Real quadratic form identity `re ⟪Φ_P(R) x, x⟫ = ‖(I - P) R^{1/2} x‖²` for an orthogonal
projection `P`. -/
theorem re_inner_weightedResidual_eq_norm_sq {P : H →L[𝕜] H} (hP : IsStarProjection P)
    (R : H →L[𝕜] H) (x : H) :
    RCLike.re ⟪weightedResidual P R x, x⟫_𝕜 = ‖(1 - P) (R.posSqrt x)‖ ^ 2 := by
  rw [inner_weightedResidual_self hP, inner_self_eq_norm_sq]

/-- For an orthogonal projection `P`, the dissipated piece `R.posSqrt ∘L P ∘L R.posSqrt` is
nonnegative in the Loewner order. -/
theorem posSqrt_comp_proj_comp_posSqrt_nonneg {P : H →L[𝕜] H} (hP : IsStarProjection P)
    (R : H →L[𝕜] H) :
    0 ≤ R.posSqrt ∘L P ∘L R.posSqrt := by
  rw [posSqrt_comp_starProj_comp_posSqrt hP R, ContinuousLinearMap.nonneg_iff_isPositive]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self _

/-- For `0 ≤ R`, `weightedResidual P R = R - R.posSqrt ∘L P ∘L R.posSqrt`. -/
theorem weightedResidual_eq_sub (P : H →L[𝕜] H) {R : H →L[𝕜] H} (hR : 0 ≤ R) :
    weightedResidual P R = R - R.posSqrt ∘L P ∘L R.posSqrt := by
  ext x
  simp [weightedResidual_apply, sub_apply, one_apply_eq_self, map_sub,
    ContinuousLinearMap.posSqrt_posSqrt_apply hR]

/-- For an orthogonal projection `P` and `0 ≤ R`, `weightedResidual P R ≤ R` in the Loewner
order. -/
theorem weightedResidual_le_self {P : H →L[𝕜] H} (hP : IsStarProjection P) {R : H →L[𝕜] H}
    (hR : 0 ≤ R) :
    weightedResidual P R ≤ R := by
  rw [weightedResidual_eq_sub P hR]
  exact sub_le_self R (posSqrt_comp_proj_comp_posSqrt_nonneg hP R)

/-- `weightedResidual P 0 = 0`. -/
@[simp]
theorem weightedResidual_zero (P : H →L[𝕜] H) : weightedResidual P (0 : H →L[𝕜] H) = 0 := by
  simp [weightedResidual_def]

/-- For `0 ≤ R`, `weightedResidual 0 R = R`. -/
@[simp]
theorem weightedResidual_zero_proj {R : H →L[𝕜] H} (hR : 0 ≤ R) :
    weightedResidual (0 : H →L[𝕜] H) R = R := by
  simp [weightedResidual_eq_sub 0 hR]

/-- `weightedResidual 1 R = 0`. -/
@[simp]
theorem weightedResidual_one_proj (R : H →L[𝕜] H) :
    weightedResidual (1 : H →L[𝕜] H) R = 0 := by
  simp [weightedResidual_def]

/-- `weightedResidual P 1 = 1 - P`. -/
@[simp]
theorem weightedResidual_one (P : H →L[𝕜] H) :
    weightedResidual P (1 : H →L[𝕜] H) = 1 - P := by
  ext x
  simp [weightedResidual_apply, ContinuousLinearMap.posSqrt_one]

/-- For `0 ≤ c` in `ℝ` and `0 ≤ R`, `(c • R).posSqrt = (√c : 𝕜) • R.posSqrt`. -/
theorem posSqrt_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) {R : H →L[𝕜] H} (hR : 0 ≤ R) :
    ((c : 𝕜) • R).posSqrt = (Real.sqrt c : 𝕜) • R.posSqrt := by
  have hcR : 0 ≤ (c : 𝕜) • R :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hR).smul_of_nonneg
        ((RCLike.ofReal_nonneg (K := 𝕜)).mpr hc))
  have hsqrt_nn : 0 ≤ (Real.sqrt c : 𝕜) • R.posSqrt :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      ((ContinuousLinearMap.isPositive_posSqrt R).smul_of_nonneg
        ((RCLike.ofReal_nonneg (K := 𝕜)).mpr (Real.sqrt_nonneg c)))
  refine ((ContinuousLinearMap.eq_posSqrt_iff hcR).mpr ⟨hsqrt_nn, ?_⟩).symm
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, smul_smul,
    ← RCLike.ofReal_mul, Real.mul_self_sqrt hc, ContinuousLinearMap.posSqrt_comp_posSqrt hR]

/-- Positive homogeneity of `weightedResidual`: for `0 ≤ c` in `ℝ` and `0 ≤ R`,
`weightedResidual P (c • R) = c • weightedResidual P R`. -/
theorem weightedResidual_smul_of_nonneg (P : H →L[𝕜] H) {c : ℝ} (hc : 0 ≤ c)
    {R : H →L[𝕜] H} (hR : 0 ≤ R) :
    weightedResidual P ((c : 𝕜) • R) = (c : 𝕜) • weightedResidual P R := by
  ext x
  simp only [weightedResidual_apply, posSqrt_smul_of_nonneg hc hR, smul_apply, map_smul,
    smul_smul, ← RCLike.ofReal_mul, Real.mul_self_sqrt hc]

/-- For `0 ≤ R`, `R.range ≤ R.posSqrt.range`. -/
theorem range_le_posSqrt {R : H →L[𝕜] H} (hR : 0 ≤ R) : R.range ≤ R.posSqrt.range := by
  rintro _ ⟨x, rfl⟩
  exact ⟨R.posSqrt x, ContinuousLinearMap.posSqrt_posSqrt_apply hR x⟩

/-- For `0 ≤ T` and a closed submodule `K`, `T.range ≤ K` implies `T.posSqrt.range ≤ K`. -/
theorem posSqrt_range_le_of_range_le {T : H →L[𝕜] H} (hT : 0 ≤ T) {K : Submodule 𝕜 H}
    (hK : IsClosed (K : Set H)) (hTK : T.range ≤ K) : T.posSqrt.range ≤ K := by
  have hsa : IsSelfAdjoint T := (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).isSelfAdjoint
  have hcl : T.posSqrt.range.topologicalClosure = T.range.topologicalClosure := by
    rw [ContinuousLinearMap.topologicalClosure_range_posSqrt hT, T.orthogonal_ker,
      hsa.adjoint_eq]
  exact (Submodule.le_topologicalClosure _).trans <|
    hcl ▸ T.range.topologicalClosure_minimal hTK hK

/-- For `0 ≤ T` and an operator `P`, `T.posSqrt.range ≤ P.ker ↔ T.range ≤ P.ker`. -/
theorem range_posSqrt_le_ker_iff (P : H →L[𝕜] H) {T : H →L[𝕜] H} (hT : 0 ≤ T) :
    T.posSqrt.range ≤ P.ker ↔ T.range ≤ P.ker :=
  ⟨fun h ↦ (range_le_posSqrt hT).trans h,
    fun h ↦ posSqrt_range_le_of_range_le hT P.isClosed_ker h⟩

/-- Fixed-point characterization in square-root form: for an orthogonal projection `P` and
`0 ≤ R`, `weightedResidual P R = R ↔ P ∘L R.posSqrt = 0`. -/
theorem weightedResidual_eq_self_iff_comp_posSqrt {P R : H →L[𝕜] H} (hP : IsStarProjection P)
    (hR : 0 ≤ R) :
    weightedResidual P R = R ↔ P ∘L R.posSqrt = 0 := by
  rw [weightedResidual_eq_sub P hR, sub_eq_self, posSqrt_comp_starProj_comp_posSqrt hP R,
    ContinuousLinearMap.adjoint_comp_self_eq_zero_iff]

/-- Fixed-point characterization in range/kernel form: for an orthogonal projection `P` and
`0 ≤ R`, `weightedResidual P R = R ↔ R.range ≤ P.ker`. -/
theorem weightedResidual_eq_self_iff {P R : H →L[𝕜] H} (hP : IsStarProjection P) (hR : 0 ≤ R) :
    weightedResidual P R = R ↔ R.range ≤ P.ker := by
  rw [weightedResidual_eq_self_iff_comp_posSqrt hP hR, ← range_posSqrt_le_ker_iff P hR]
  constructor
  · intro h0
    rintro _ ⟨x, rfl⟩
    exact congr($h0 x)
  · intro hle
    ext x
    exact hle ⟨x, rfl⟩

/-- When `0 ≤ R` and `Commute R P`, the weighted residual simplifies to `R ∘L (1 - P)`. -/
theorem weightedResidual_eq_comp_one_sub_of_commute {P R : H →L[𝕜] H} (hR : 0 ≤ R)
    (hcomm : Commute R P) :
    weightedResidual P R = R ∘L (1 - P) := by
  have hcomm_sqrt : R.posSqrt ∘L (1 - P) = (1 - P) ∘L R.posSqrt :=
    ((Commute.one_right R).sub_right hcomm).posSqrt_left.eq
  rw [weightedResidual_def, ← hcomm_sqrt, ← ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.posSqrt_comp_posSqrt hR]

/-- The weighted residual `weightedResidual P R` coincides with the linear compression
`(1 - P) ∘L R ∘L (1 - P)` if and only if `R` commutes with `P`. -/
theorem weightedResidual_eq_compression_iff_commute {P R : H →L[𝕜] H} (hP : IsStarProjection P)
    (hR : 0 ≤ R) :
    weightedResidual P R = (1 - P) ∘L R ∘L (1 - P) ↔ Commute R P := by
  constructor
  · intro heq
    have hP_one_sub : P ∘L (1 - P) = 0 := hP.mul_one_sub_self
    have hone_sub_P : (1 - P) ∘L P = 0 := hP.one_sub_mul_self
    have hzero : P ∘L weightedResidual P R ∘L P = 0 := by
      rw [heq]
      calc P ∘L ((1 - P) ∘L R ∘L (1 - P)) ∘L P
          = (P ∘L (1 - P)) ∘L R ∘L ((1 - P) ∘L P) := by
            simp only [ContinuousLinearMap.comp_assoc]
        _ = 0 := by rw [hP_one_sub, ContinuousLinearMap.zero_comp]
    have hfac : P ∘L weightedResidual P R ∘L P =
        ((1 - P) ∘L R.posSqrt ∘L P)† ∘L ((1 - P) ∘L R.posSqrt ∘L P) := by
      rw [weightedResidual_eq_adjoint_comp hP]
      simp only [ContinuousLinearMap.adjoint_comp, hP.isSelfAdjoint.adjoint_eq,
        hP.one_sub.isSelfAdjoint.adjoint_eq, ContinuousLinearMap.adjoint_posSqrt,
        ContinuousLinearMap.comp_assoc]
    rw [hfac, ContinuousLinearMap.adjoint_comp_self_eq_zero_iff] at hzero
    have hRP : R.posSqrt ∘L P = P ∘L R.posSqrt ∘L P := by
      have hsub : R.posSqrt ∘L P - P ∘L R.posSqrt ∘L P = 0 := by
        calc R.posSqrt ∘L P - P ∘L R.posSqrt ∘L P
            = (1 - P) ∘L (R.posSqrt ∘L P) := by ext x; simp [sub_apply, one_apply_eq_self]
          _ = 0 := by simpa only [ContinuousLinearMap.comp_assoc] using hzero
      exact sub_eq_zero.mp hsub
    have hPR : P ∘L R.posSqrt = P ∘L R.posSqrt ∘L P := by
      have hadj := congrArg ContinuousLinearMap.adjoint hRP
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_comp, hP.isSelfAdjoint.adjoint_eq,
        ContinuousLinearMap.adjoint_posSqrt] at hadj
      simpa only [ContinuousLinearMap.comp_assoc] using hadj
    have hcomm_sqrt : Commute R.posSqrt P := hRP.trans hPR.symm
    have hcomm_sq : Commute (R.posSqrt ∘L R.posSqrt) P := hcomm_sqrt.mul_left hcomm_sqrt
    simpa only [ContinuousLinearMap.posSqrt_comp_posSqrt hR] using hcomm_sq
  · intro hcomm
    have hsq : (1 - P) ∘L (1 - P) = 1 - P := hP.one_sub.isIdempotentElem.eq
    have hcomm_eq : R ∘L (1 - P) = (1 - P) ∘L R := ((Commute.one_right R).sub_right hcomm).eq
    calc weightedResidual P R
        = R ∘L (1 - P) := weightedResidual_eq_comp_one_sub_of_commute hR hcomm
      _ = R ∘L ((1 - P) ∘L (1 - P)) := by rw [hsq]
      _ = (R ∘L (1 - P)) ∘L (1 - P) := by rw [ContinuousLinearMap.comp_assoc]
      _ = ((1 - P) ∘L R) ∘L (1 - P) := by rw [hcomm_eq]
      _ = (1 - P) ∘L R ∘L (1 - P) := by rw [ContinuousLinearMap.comp_assoc]

end WeightedResidual

end Papers.arxiv_2512_06968
