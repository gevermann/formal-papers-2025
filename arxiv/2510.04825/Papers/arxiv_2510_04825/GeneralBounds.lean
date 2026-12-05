module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eleanor Jones and Yuji Nakatsukasa, "SubApSnap: Solving parameter-dependent linear systems with a
snapshot and subsampling", arXiv:2510.04825v1 (submitted 2025-10-06, announced 2025-10-07),
https://arxiv.org/abs/2510.04825v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.PolarPerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceEmbedding
public import Papers.arxiv_2510_04825.Defs

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# General Least-Squares Subsampling Bounds and Residual Estimation

Formalization of Section 5.1 (`\label{sec:theory}`) and Section 5.3.1 (`\label{sec:levresest}`) of
Jones and Nakatsukasa (`arXiv:2510.04825`, published `2025-10-06`):

1. **Augmented system `[B b]` and rectangular spectral condition number**: `augmentCol`, its
   column-space inclusion properties, and `l2CondNum A = ‖A‖₂ / σ_min(A)`.
2. **General sketched least-squares bounds (`lem:SLSbasics`, eqs. `(5.1)`–`(5.3)`)**:
   - Optimality lower bound `‖B c - b‖₂ ≤ ‖B c_hat - b‖₂` (`apSnap_residual_le`).
   - Polar-factor bound `(5.2)`: `‖B c_hat - b‖₂ / ‖B c - b‖₂ ≤ ‖S‖₂ / σ_min(S U)` for both
     explicit `B = U * H` and canonical `U = B.thinPolarFactor`.
   - Augmented polar-factor bound `(5.3)`: `‖B c_hat - b‖₂ / ‖B c - b‖₂ ≤ κ_2(S Utilde)` where
     `Utilde = [B b].thinPolarFactor`, plus the subspace-embedding specialization
     `κ_2(S Utilde) ≤ (1 + ε) / (1 - ε)`.
   - Combined snapshot-subsampling bounds (`(5.1)`): `subApSnap_bound_via_delta`,
     `subApSnap_bound_via_thinPolarFactor_delta`, `subApSnap_bound_via_augmented_polar_delta`.
   - Full-sampling limit `s = n`: both bounds collapse to `1` and residuals agree identically.
3. **Comparison remarks (`main.tex:813–815`)**: `‖S Utilde‖₂ ≤ ‖S‖₂` (`≤ 1` for subsampling)
   and the minimum-singular-value monotonicity `σ_min(S Utilde) ≤ σ_min(S U)` (`r ≠ ∅`),
   together with `σ_min(Utilde) ≤ σ_min(U)`.
4. **Leverage-score residual estimation (`\label{sec:levresest}`, `main.tex:1035–1044`)**: two-sided
   residual sandwich `‖S(B c - b)‖₂ / (1 + ε) ≤ ‖B c - b‖₂ ≤ ‖S(B c - b)‖₂ / (1 - ε)` from an
   `ε`-embedding on `span [B, b]` or `(1 ± ε)` bounds, and vanishing of `S(B c_hat - b)` in the
   `s = r` interpolation regime.

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_04825`:

- `augmentCol`, `l2CondNum`, `le_minSingularValue_of_forall_mul_norm_le`.
- `apSnap_residual_le`, `sketched_residual_eq_zero_of_opt_zero`, `subApSnap_bound_via_polar`,
  `subApSnap_ratio_bound_via_polar`, `subApSnap_bound_via_thinPolarFactor`,
  `subApSnap_ratio_bound_via_thinPolarFactor`, `subApSnap_bound_via_range_le`,
  `subApSnap_bound_via_augmented_polar`, `subApSnap_ratio_bound_via_augmented_polar`,
  `subApSnap_bound_via_delta`, `subApSnap_bound_via_thinPolarFactor_delta`,
  `subApSnap_bound_via_augmented_polar_delta`.
- `subApSnap_fullSampling_eq`, `l2CondNum_le_of_singularValues_Icc`,
  `l2CondNum_le_of_isSubspaceEmbedding`, `subApSnap_bound_of_isSubspaceEmbedding`,
  `l2_opNorm_mul_augmented_polar_le`, `minSingularValue_mul_augmented_polar_le`.
- `residual_sandwich_of_isSubspaceEmbedding`, `residual_sandwich_of_two_sided_bound`,
  `subsampled_residual_zero_of_card_eq`, `generalBounds_witness_fin_three`.

## Source correspondence

- `main.tex` (`arXiv:2510.04825`, published `2025-10-06`):
  - Eq. `(5.1)` (`\label{eq:defC}`): `subApSnap_bound_via_delta`,
    `subApSnap_bound_via_thinPolarFactor_delta`, `subApSnap_bound_via_augmented_polar_delta`.
  - Lemma `\label{lem:SLSbasics}` (lines 652–676) & eqs. `(5.2)` (`\label{eq:boundviaA}`),
    `(5.3)` (`\label{eq:boundviaAb}`): `apSnap_residual_le`, `subApSnap_bound_via_polar`,
    `subApSnap_bound_via_thinPolarFactor`, `subApSnap_bound_via_augmented_polar`,
    `subApSnap_ratio_bound_via_augmented_polar`.
  - Full-sampling remark (line 678): `subApSnap_fullSampling_eq`.
  - Subspace embedding remark (lines 801–802): `l2CondNum_le_of_singularValues_Icc`,
    `l2CondNum_le_of_isSubspaceEmbedding`, `subApSnap_bound_of_isSubspaceEmbedding`.
  - Comparison remark (lines 813–815): `l2_opNorm_mul_augmented_polar_le`,
    `minSingularValue_mul_augmented_polar_le`.
  - Section 5.3.1 (`\label{sec:levresest}`, lines 1035–1044):
    `residual_sandwich_of_isSubspaceEmbedding`, `residual_sandwich_of_two_sided_bound`,
    `subsampled_residual_zero_of_card_eq`.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2510_04825

private lemma toEuclideanLin_mul_apply {𝕜 m p q : Type*} [RCLike 𝕜] [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (M : Matrix m p 𝕜) (N : Matrix p q 𝕜)
    (x : EuclideanSpace 𝕜 q) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (by simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec])

/-! ### 1. Augmented Matrix `[B b]`, Rectangular `κ_2`, and Coercivity Helper -/

section BasicDefs

/-- Augmented $n \times (r + 1)$ matrix `[B b]` formed by appending `b` as the right column
(`Sum.inr ()`) of `B : Matrix n r 𝕜`. -/
def augmentCol {𝕜 n r : Type*} (B : Matrix n r 𝕜) (b : EuclideanSpace 𝕜 n) :
    Matrix n (r ⊕ Unit) 𝕜 :=
  Matrix.of fun i j ↦ Sum.elim (B i) (fun _ ↦ b.ofLp i) j

/-- Definitional unfolding of `augmentCol`. -/
theorem augmentCol_def {𝕜 n r : Type*} (B : Matrix n r 𝕜) (b : EuclideanSpace 𝕜 n) :
    augmentCol B b = Matrix.of fun i j ↦ Sum.elim (B i) (fun _ ↦ b.ofLp i) j := by rfl

/-- Left-block entry formula for `augmentCol`. -/
@[simp, grind =]
theorem augmentCol_apply_inl {𝕜 n r : Type*} (B : Matrix n r 𝕜) (b : EuclideanSpace 𝕜 n)
    (i : n) (j : r) : augmentCol B b i (Sum.inl j) = B i j := by rfl

/-- Right-column entry formula for `augmentCol`. -/
@[simp, grind =]
theorem augmentCol_apply_inr {𝕜 n r : Type*} (B : Matrix n r 𝕜) (b : EuclideanSpace 𝕜 n)
    (i : n) (u : Unit) : augmentCol B b i (Sum.inr u) = b.ofLp i := by rfl

/-- Action of `augmentCol B b` on the embedded vector `(v, 0)` recovers `B v`. -/
theorem augmentCol_toEuclideanLin_inl {𝕜 n r : Type*} [RCLike 𝕜] [Fintype r] [DecidableEq r]
    (B : Matrix n r 𝕜) (b : EuclideanSpace 𝕜 n) (v : EuclideanSpace 𝕜 r) :
    (augmentCol B b).toEuclideanLin (WithLp.toLp 2 (Sum.elim v.ofLp 0)) = B.toEuclideanLin v := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, augmentCol_apply_inl,
    augmentCol_apply_inr]

/-- Action of `augmentCol B b` on `(0, 1)` recovers `b`. -/
theorem augmentCol_toEuclideanLin_inr {𝕜 n r : Type*} [RCLike 𝕜] [Fintype r] [DecidableEq r]
    (B : Matrix n r 𝕜) (b : EuclideanSpace 𝕜 n) :
    (augmentCol B b).toEuclideanLin (WithLp.toLp 2 (Sum.elim 0 (fun _ ↦ (1 : 𝕜)))) = b := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, augmentCol_apply_inl,
    augmentCol_apply_inr]

/-- Every vector in `range B` lies in `range (augmentCol B b)`. -/
theorem range_le_range_augmentCol {𝕜 n r : Type*} [RCLike 𝕜] [Fintype r] [DecidableEq r]
    (B : Matrix n r 𝕜) (b : EuclideanSpace 𝕜 n) :
    LinearMap.range B.toEuclideanLin ≤ LinearMap.range (augmentCol B b).toEuclideanLin := by
  rintro _ ⟨v, rfl⟩
  exact ⟨WithLp.toLp 2 (Sum.elim v.ofLp 0), augmentCol_toEuclideanLin_inl B b v⟩

/-- The vector `b` lies in `range (augmentCol B b)`. -/
theorem mem_range_augmentCol {𝕜 n r : Type*} [RCLike 𝕜] [Fintype r] [DecidableEq r]
    (B : Matrix n r 𝕜) (b : EuclideanSpace 𝕜 n) :
    b ∈ LinearMap.range (augmentCol B b).toEuclideanLin :=
  ⟨WithLp.toLp 2 (Sum.elim 0 (fun _ ↦ (1 : 𝕜))), augmentCol_toEuclideanLin_inr B b⟩

/-- Rectangular Euclidean spectral condition number `κ_2(A) = σ_max(A) / σ_min(A) =
‖A‖₂ / σ_min(A)` (evaluating to `0` if `σ_min(A) = 0`). -/
noncomputable def l2CondNum {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) : ℝ :=
  ‖A‖ / A.minSingularValue

/-- Definitional unfolding of `l2CondNum`. -/
theorem l2CondNum_def {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) : l2CondNum A = ‖A‖ / A.minSingularValue := by rfl

/-- `l2CondNum A` is always nonnegative. -/
theorem l2CondNum_nonneg {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) : 0 ≤ l2CondNum A :=
  div_nonneg (norm_nonneg _) A.minSingularValue_nonneg

/-- Coercivity characterization of `Matrix.minSingularValue`: if `Nonempty r` and
`c * ‖x‖ ≤ ‖A x‖` for all `x`, then `c ≤ A.minSingularValue`. -/
theorem le_minSingularValue_of_forall_mul_norm_le {𝕜 n r : Type*} [RCLike 𝕜] [Fintype n]
    [Fintype r] [DecidableEq r] [Nonempty r] (A : Matrix n r 𝕜) {c : ℝ}
    (hc : ∀ x : EuclideanSpace 𝕜 r, c * ‖x‖ ≤ ‖A.toEuclideanLin x‖) :
    c ≤ A.minSingularValue := by
  let k : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 r)) :=
    ⟨Fintype.card r - 1, by rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos one_pos⟩
  let v := A.toEuclideanLin.rightSingularBasis k
  have hv : ‖v‖ = 1 := OrthonormalBasis.norm_eq_one _ k
  have hcoerc := hc v
  rw [hv, mul_one, LinearMap.norm_apply_rightSingularBasis] at hcoerc
  rw [Matrix.minSingularValue_def]
  exact hcoerc

end BasicDefs

/-! ### 2. `lem:SLSbasics`: General Sketched Least-Squares Bounds -/

section GeneralLeastSquaresBounds

variable {𝕜 s n r : Type*} [RCLike 𝕜] [Fintype s] [Fintype n] [Fintype r]
variable [DecidableEq r]

/-- **Lower optimality bound**: any vector `cHat` (in particular the subsampled minimizer)
satisfies `‖B c_opt - b‖₂ ≤ ‖B cHat - b‖₂`. -/
theorem apSnap_residual_le {B : Matrix n r 𝕜} {b : EuclideanSpace 𝕜 n}
    {cOpt : EuclideanSpace 𝕜 r} (hcOpt : B.IsLeastSquaresSol b cOpt)
    (cHat : EuclideanSpace 𝕜 r) :
    ‖B.toEuclideanLin cOpt - b‖ ≤ ‖B.toEuclideanLin cHat - b‖ :=
  hcOpt cHat

private lemma range_augmentCol_le_thinPolarFactor {B : Matrix n r 𝕜} {b : EuclideanSpace 𝕜 n}
    (hσ : 0 < (augmentCol B b).minSingularValue) :
    LinearMap.range (augmentCol B b).toEuclideanLin ≤
      LinearMap.range (augmentCol B b).thinPolarFactor.toEuclideanLin := by
  have hinj : Function.Injective (augmentCol B b).mulVec :=
    (Matrix.mulVec_injective_of_minSingularValue_pos hσ).2
  have hfac : augmentCol B b =
      (augmentCol B b).thinPolarFactor * (augmentCol B b).thinPolarModulus :=
    ((augmentCol B b).thinPolarFactor_mul_thinPolarModulus_of_mulVec_injective hinj).symm
  rintro _ ⟨v, rfl⟩
  refine ⟨(augmentCol B b).thinPolarModulus.toEuclideanLin v, ?_⟩
  rw [← toEuclideanLin_mul_apply, ← hfac]

variable [DecidableEq n]

/-- If `‖B c_opt - b‖₂ = 0` and `(S * B)` has positive `minSingularValue`, then the subsampled
minimizer also achieves `‖B c_hat - b‖₂ = 0`. -/
theorem sketched_residual_eq_zero_of_opt_zero {B : Matrix n r 𝕜} {b : EuclideanSpace 𝕜 n}
    (S : Matrix s n 𝕜) (hσ : 0 < (S * B).minSingularValue)
    {cOpt cHat : EuclideanSpace 𝕜 r} (hcOpt : ‖B.toEuclideanLin cOpt - b‖ = 0)
    (hcHat : (S * B).IsLeastSquaresSol (S.toEuclideanLin b) cHat) :
    ‖B.toEuclideanLin cHat - b‖ = 0 := by
  have hBc : B.toEuclideanLin cOpt = b := sub_eq_zero.mp (norm_eq_zero.mp hcOpt)
  have hSBc : (S * B).toEuclideanLin cOpt = S.toEuclideanLin b := by
    rw [← hBc, toEuclideanLin_mul_apply]
  have heq : (S * B).toEuclideanLin cHat = S.toEuclideanLin b := by
    have hle : ‖(S * B).toEuclideanLin cHat - S.toEuclideanLin b‖ ≤
        ‖(S * B).toEuclideanLin cOpt - S.toEuclideanLin b‖ := hcHat cOpt
    rw [hSBc, sub_self, norm_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  have hinj : Function.Injective (S * B).toEuclideanLin :=
    (S * B).minSingularValue_pos_iff.mp hσ |>.2
  have hc : cHat = cOpt := hinj (heq.trans hSBc.symm)
  rw [hc, hcOpt]

/-- **Sketched least-squares polar-factor bound for an explicit factorization**: if `B = U * H`
with `U.IsUnitaryCols`, `IsUnit H`, and `0 < σ_min(S U)`, then
`‖B c_hat - b‖₂ ≤ (‖S‖₂ / σ_min(S U)) * ‖B c_opt - b‖₂`. -/
theorem subApSnap_bound_via_polar {B U : Matrix n r 𝕜} {H : Matrix r r 𝕜}
    (hU : U.IsUnitaryCols) (hH : IsUnit H) (hBUH : B = U * H) (S : Matrix s n 𝕜)
    (b : EuclideanSpace 𝕜 n) (hσ : 0 < (S * U).minSingularValue)
    {cOpt cHat : EuclideanSpace 𝕜 r} (hcOpt : B.IsLeastSquaresSol b cOpt)
    (hcHat : (S * B).IsLeastSquaresSol (S.toEuclideanLin b) cHat) :
    ‖B.toEuclideanLin cHat - b‖ ≤
      (‖S‖ / (S * U).minSingularValue) * ‖B.toEuclideanLin cOpt - b‖ :=
  Matrix.norm_sketchedLeastSquares_sub_le_div_minSingularValue hU hH hBUH S b hσ hcOpt hcHat

/-- Quotient form of the sketched least-squares polar-factor bound when `0 < ‖B c_opt - b‖₂`. -/
theorem subApSnap_ratio_bound_via_polar {B U : Matrix n r 𝕜} {H : Matrix r r 𝕜}
    (hU : U.IsUnitaryCols) (hH : IsUnit H) (hBUH : B = U * H) (S : Matrix s n 𝕜)
    (b : EuclideanSpace 𝕜 n) (hσ : 0 < (S * U).minSingularValue)
    {cOpt cHat : EuclideanSpace 𝕜 r} (hcOpt : B.IsLeastSquaresSol b cOpt)
    (hcHat : (S * B).IsLeastSquaresSol (S.toEuclideanLin b) cHat)
    (hbPos : 0 < ‖B.toEuclideanLin cOpt - b‖) :
    ‖B.toEuclideanLin cHat - b‖ / ‖B.toEuclideanLin cOpt - b‖ ≤
      ‖S‖ / (S * U).minSingularValue :=
  (div_le_iff₀ hbPos).mpr (subApSnap_bound_via_polar hU hH hBUH S b hσ hcOpt hcHat)

/-- **Sketched least-squares bound via canonical `B.thinPolarFactor`**: assuming
`0 < B.minSingularValue` and `0 < σ_min(S * B.thinPolarFactor)`,
`‖B c_hat - b‖₂ ≤ (‖S‖₂ / σ_min(S * B.thinPolarFactor)) * ‖B c_opt - b‖₂`. -/
theorem subApSnap_bound_via_thinPolarFactor {B : Matrix n r 𝕜} (hBσ : 0 < B.minSingularValue)
    (S : Matrix s n 𝕜) (b : EuclideanSpace 𝕜 n)
    (hSσ : 0 < (S * B.thinPolarFactor).minSingularValue) {cOpt cHat : EuclideanSpace 𝕜 r}
    (hcOpt : B.IsLeastSquaresSol b cOpt)
    (hcHat : (S * B).IsLeastSquaresSol (S.toEuclideanLin b) cHat) :
    ‖B.toEuclideanLin cHat - b‖ ≤
      (‖S‖ / (S * B.thinPolarFactor).minSingularValue) * ‖B.toEuclideanLin cOpt - b‖ := by
  have hinj : Function.Injective B.mulVec := (Matrix.mulVec_injective_of_minSingularValue_pos hBσ).2
  exact subApSnap_bound_via_polar
    (B.isUnitaryCols_thinPolarFactor_of_mulVec_injective hinj)
    (B.isUnit_thinPolarModulus_of_mulVec_injective hinj)
    (B.thinPolarFactor_mul_thinPolarModulus_of_mulVec_injective hinj).symm
    S b hSσ hcOpt hcHat

/-- Quotient form of the sketched least-squares bound via canonical `B.thinPolarFactor` when
`0 < ‖B c_opt - b‖₂`. -/
theorem subApSnap_ratio_bound_via_thinPolarFactor {B : Matrix n r 𝕜} (hBσ : 0 < B.minSingularValue)
    (S : Matrix s n 𝕜) (b : EuclideanSpace 𝕜 n)
    (hSσ : 0 < (S * B.thinPolarFactor).minSingularValue) {cOpt cHat : EuclideanSpace 𝕜 r}
    (hcOpt : B.IsLeastSquaresSol b cOpt)
    (hcHat : (S * B).IsLeastSquaresSol (S.toEuclideanLin b) cHat)
    (hbPos : 0 < ‖B.toEuclideanLin cOpt - b‖) :
    ‖B.toEuclideanLin cHat - b‖ / ‖B.toEuclideanLin cOpt - b‖ ≤
      ‖S‖ / (S * B.thinPolarFactor).minSingularValue :=
  (div_le_iff₀ hbPos).mpr (subApSnap_bound_via_thinPolarFactor hBσ S b hSσ hcOpt hcHat)

/-- **Sketched least-squares condition-number bound for any unitary-column basis spanning
`[B b]`**: if `Utilde.IsUnitaryCols` spans `range B` and `b`, and `0 < σ_min(S * Utilde)`, then
`‖B c_hat - b‖₂ ≤ κ_2(S * Utilde) * ‖B c_opt - b‖₂`. -/
theorem subApSnap_bound_via_range_le {q : Type*} [Fintype q] [DecidableEq q] {B : Matrix n r 𝕜}
    {Utilde : Matrix n q 𝕜} (hUtilde : Utilde.IsUnitaryCols) (S : Matrix s n 𝕜)
    (b : EuclideanSpace 𝕜 n)
    (hBrange : LinearMap.range B.toEuclideanLin ≤ LinearMap.range Utilde.toEuclideanLin)
    (hbMem : b ∈ LinearMap.range Utilde.toEuclideanLin)
    (hσ : 0 < (S * Utilde).minSingularValue) {cOpt cHat : EuclideanSpace 𝕜 r}
    (hcHat : (S * B).IsLeastSquaresSol (S.toEuclideanLin b) cHat) :
    ‖B.toEuclideanLin cHat - b‖ ≤
      l2CondNum (S * Utilde) * ‖B.toEuclideanLin cOpt - b‖ := by
  rw [l2CondNum_def]
  exact Matrix.norm_sketchedLeastSquares_sub_le_of_range_le hUtilde S b hBrange hbMem hσ hcHat

/-- **Augmented polar-factor condition-number bound**: setting
`Utilde := (augmentCol B b).thinPolarFactor`, whenever `0 < (augmentCol B b).minSingularValue`
and `0 < σ_min(S * Utilde)`, `‖B c_hat - b‖₂ ≤ κ_2(S * Utilde) * ‖B c_opt - b‖₂`. -/
theorem subApSnap_bound_via_augmented_polar {B : Matrix n r 𝕜} {b : EuclideanSpace 𝕜 n}
    (hAug : 0 < (augmentCol B b).minSingularValue) (S : Matrix s n 𝕜)
    (hSσ : 0 < (S * (augmentCol B b).thinPolarFactor).minSingularValue)
    {cOpt cHat : EuclideanSpace 𝕜 r}
    (hcHat : (S * B).IsLeastSquaresSol (S.toEuclideanLin b) cHat) :
    ‖B.toEuclideanLin cHat - b‖ ≤
      l2CondNum (S * (augmentCol B b).thinPolarFactor) * ‖B.toEuclideanLin cOpt - b‖ := by
  have hinj : Function.Injective (augmentCol B b).mulVec :=
    (Matrix.mulVec_injective_of_minSingularValue_pos hAug).2
  have hUtilde : (augmentCol B b).thinPolarFactor.IsUnitaryCols :=
    (augmentCol B b).isUnitaryCols_thinPolarFactor_of_mulVec_injective hinj
  have hrange := range_augmentCol_le_thinPolarFactor hAug
  exact subApSnap_bound_via_range_le hUtilde S b
    ((range_le_range_augmentCol B b).trans hrange)
    (hrange (mem_range_augmentCol B b)) hSσ hcHat

/-- Quotient form of the augmented polar-factor bound via `(augmentCol B b).thinPolarFactor`
when `0 < ‖B c_opt - b‖₂`. -/
theorem subApSnap_ratio_bound_via_augmented_polar {B : Matrix n r 𝕜} {b : EuclideanSpace 𝕜 n}
    (hAug : 0 < (augmentCol B b).minSingularValue) (S : Matrix s n 𝕜)
    (hSσ : 0 < (S * (augmentCol B b).thinPolarFactor).minSingularValue)
    {cOpt cHat : EuclideanSpace 𝕜 r}
    (hcHat : (S * B).IsLeastSquaresSol (S.toEuclideanLin b) cHat)
    (hbPos : 0 < ‖B.toEuclideanLin cOpt - b‖) :
    ‖B.toEuclideanLin cHat - b‖ / ‖B.toEuclideanLin cOpt - b‖ ≤
      l2CondNum (S * (augmentCol B b).thinPolarFactor) :=
  (div_le_iff₀ hbPos).mpr (subApSnap_bound_via_augmented_polar hAug S hSσ hcHat)

/-- **Combined snapshot-subsampling residual bound**: combining a snapshot residual bound
`‖A X c_opt - b‖₂ ≤ δ` with a quasi-optimality constant `C ≥ 0`
(`‖(A X) c_hat - b‖₂ ≤ C ‖(A X) c_opt - b‖₂`) gives `‖A (X c_hat) - b‖₂ ≤ C * δ`. -/
theorem subApSnap_bound_via_delta {A : Matrix n n 𝕜} {X : Matrix n r 𝕜} {b : EuclideanSpace 𝕜 n}
    {cOpt cHat : EuclideanSpace 𝕜 r} {C δ : ℝ} (hC : 0 ≤ C)
    (hquasi : ‖(A * X).toEuclideanLin cHat - b‖ ≤ C * ‖(A * X).toEuclideanLin cOpt - b‖)
    (hsnap : ‖(A * X).toEuclideanLin cOpt - b‖ ≤ δ) :
    ‖A.toEuclideanLin (X.toEuclideanLin cHat) - b‖ ≤ C * δ := by
  rw [← toEuclideanLin_mul_apply]
  exact hquasi.trans (mul_le_mul_of_nonneg_left hsnap hC)

/-- **Combined snapshot-subsampling bound with the polar-factor constant**: combining
`‖(A X) c_opt - b‖₂ ≤ δ` with `subApSnap_bound_via_thinPolarFactor` yields
`‖A (X c_hat) - b‖₂ ≤ (‖S‖₂ / σ_min(S U)) * δ`. -/
theorem subApSnap_bound_via_thinPolarFactor_delta {S : Matrix s n 𝕜} {A : Matrix n n 𝕜}
    {X : Matrix n r 𝕜} {b : EuclideanSpace 𝕜 n}
    (hBσ : 0 < (A * X).minSingularValue)
    (hSσ : 0 < (S * (A * X).thinPolarFactor).minSingularValue)
    {cOpt cHat : EuclideanSpace 𝕜 r}
    (hcOpt : (A * X).IsLeastSquaresSol b cOpt)
    (hcHat : (S * (A * X)).IsLeastSquaresSol (S.toEuclideanLin b) cHat)
    {δ : ℝ} (hsnap : ‖(A * X).toEuclideanLin cOpt - b‖ ≤ δ) :
    ‖A.toEuclideanLin (X.toEuclideanLin cHat) - b‖ ≤
      (‖S‖ / (S * (A * X).thinPolarFactor).minSingularValue) * δ :=
  subApSnap_bound_via_delta
    (div_nonneg (norm_nonneg S) (S * (A * X).thinPolarFactor).minSingularValue_nonneg)
    (subApSnap_bound_via_thinPolarFactor hBσ S b hSσ hcOpt hcHat) hsnap

/-- **Combined snapshot-subsampling bound with the augmented polar-factor condition number**:
combining `‖(A X) c_opt - b‖₂ ≤ δ` with `subApSnap_bound_via_augmented_polar` yields
`‖A (X c_hat) - b‖₂ ≤ κ_2(S Utilde) * δ`. -/
theorem subApSnap_bound_via_augmented_polar_delta {S : Matrix s n 𝕜} {A : Matrix n n 𝕜}
    {X : Matrix n r 𝕜} {b : EuclideanSpace 𝕜 n}
    (hAug : 0 < (augmentCol (A * X) b).minSingularValue)
    (hSσ : 0 < (S * (augmentCol (A * X) b).thinPolarFactor).minSingularValue)
    {cOpt cHat : EuclideanSpace 𝕜 r}
    (hcHat : (S * (A * X)).IsLeastSquaresSol (S.toEuclideanLin b) cHat)
    {δ : ℝ} (hsnap : ‖(A * X).toEuclideanLin cOpt - b‖ ≤ δ) :
    ‖A.toEuclideanLin (X.toEuclideanLin cHat) - b‖ ≤
      l2CondNum (S * (augmentCol (A * X) b).thinPolarFactor) * δ :=
  subApSnap_bound_via_delta (l2CondNum_nonneg _)
    (subApSnap_bound_via_augmented_polar hAug S hSσ hcHat) hsnap

end GeneralLeastSquaresBounds

/-! ### 3. Full Sampling (`s = n`), Subspace Embeddings, and Comparison Remarks -/

section Remarks

variable {𝕜 s : Type*} [RCLike 𝕜] [Fintype s]

/-- **Singular-value condition number bound**: if every singular value `σ_i(M)` for `i < |q|`
lies in `[1 - ε, 1 + ε]` with `0 ≤ ε < 1` and `Nonempty q`, then `κ_2(M) ≤ (1 + ε) / (1 - ε)`. -/
theorem l2CondNum_le_of_singularValues_Icc {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    (M : Matrix s q 𝕜) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hσ : ∀ i < Fintype.card q,
      1 - ε ≤ M.toEuclideanLin.singularValues i ∧ M.toEuclideanLin.singularValues i ≤ 1 + ε) :
    l2CondNum M ≤ (1 + ε) / (1 - ε) := by
  have hcard : 0 < Fintype.card q := Fintype.card_pos
  have htop := (hσ 0 hcard).2
  have hbot := (hσ (Fintype.card q - 1) (Nat.sub_lt hcard one_pos)).1
  have hnorm : ‖M‖ ≤ 1 + ε := by rwa [Matrix.l2_opNorm_eq_singularValues_zero]
  have hmin : 1 - ε ≤ M.minSingularValue := by rwa [Matrix.minSingularValue_def]
  have h1sub : 0 < 1 - ε := sub_pos.mpr hε1
  rw [l2CondNum_def]
  exact div_le_div₀ (by linarith) hnorm h1sub hmin

variable {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]

/-- **Minimum-singular-value monotonicity under column augmentation**: for `Nonempty r`,
`0 < σ_min(B)`, and `0 < σ_min([B b])`, the augmented polar factor
`Utilde := (augmentCol B b).thinPolarFactor` satisfies `σ_min(S Utilde) ≤ σ_min(S U)` (as well as
`σ_min(Utilde) ≤ σ_min(U)`). -/
theorem minSingularValue_mul_augmented_polar_le [Nonempty r] {B : Matrix n r 𝕜}
    (hBσ : 0 < B.minSingularValue) {b : EuclideanSpace 𝕜 n}
    (hAug : 0 < (augmentCol B b).minSingularValue) (S : Matrix s n 𝕜) :
    (S * (augmentCol B b).thinPolarFactor).minSingularValue ≤
        (S * B.thinPolarFactor).minSingularValue ∧
      (augmentCol B b).thinPolarFactor.minSingularValue ≤ B.thinPolarFactor.minSingularValue := by
  classical
  have hinjB : Function.Injective B.mulVec :=
    (Matrix.mulVec_injective_of_minSingularValue_pos hBσ).2
  have hinjA : Function.Injective (augmentCol B b).mulVec :=
    (Matrix.mulVec_injective_of_minSingularValue_pos hAug).2
  have hU : B.thinPolarFactor.IsUnitaryCols :=
    B.isUnitaryCols_thinPolarFactor_of_mulVec_injective hinjB
  have hUt : (augmentCol B b).thinPolarFactor.IsUnitaryCols :=
    (augmentCol B b).isUnitaryCols_thinPolarFactor_of_mulVec_injective hinjA
  have hUrange : LinearMap.range B.thinPolarFactor.toEuclideanLin ≤
      LinearMap.range (augmentCol B b).thinPolarFactor.toEuclideanLin := by
    rintro _ ⟨x, rfl⟩
    have hUx : B.thinPolarFactor.toEuclideanLin x =
        B.toEuclideanLin (B.thinPolarModulus⁻¹.toEuclideanLin x) := by
      rw [← toEuclideanLin_mul_apply, Matrix.thinPolarFactor_def]
    rw [hUx]
    exact range_augmentCol_le_thinPolarFactor hAug (range_le_range_augmentCol B b ⟨_, rfl⟩)
  have hS_le : (S * (augmentCol B b).thinPolarFactor).minSingularValue ≤
      (S * B.thinPolarFactor).minSingularValue := by
    refine le_minSingularValue_of_forall_mul_norm_le (S * B.thinPolarFactor) fun x ↦ ?_
    obtain ⟨y, hy⟩ := hUrange ⟨x, rfl⟩
    have hnorm : ‖y‖ = ‖x‖ := by rw [← hUt.norm_toEuclideanLin y, hy, hU.norm_toEuclideanLin]
    have hact : (S * B.thinPolarFactor).toEuclideanLin x =
        (S * (augmentCol B b).thinPolarFactor).toEuclideanLin y := by
      rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hy]
    rw [hact, ← hnorm]
    exact (S * (augmentCol B b).thinPolarFactor).minSingularValue_mul_norm_le y
  have h_raw : (augmentCol B b).thinPolarFactor.minSingularValue ≤
      B.thinPolarFactor.minSingularValue := by
    rw [isUnitaryCols_minSingularValue_eq_one hU, isUnitaryCols_minSingularValue_eq_one hUt]
  exact ⟨hS_le, h_raw⟩

variable [DecidableEq n]

/-- **Subspace embedding condition-number bound**: if `S` is an `ε`-subspace embedding
(`0 ≤ ε < 1`) for `LinearMap.range Utilde.toEuclideanLin` where `Utilde.IsUnitaryCols` and
`[Nonempty q]`, then `√(1 - ε) ≤ σ_min(S Utilde)`, `‖S Utilde‖₂ ≤ √(1 + ε)`, and
`κ_2(S Utilde) ≤ √((1 + ε) / (1 - ε)) ≤ (1 + ε) / (1 - ε)`. -/
theorem l2CondNum_le_of_isSubspaceEmbedding {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    {S : Matrix s n 𝕜} {Utilde : Matrix n q 𝕜} {ε : ℝ}
    (hEmb : S.IsSubspaceEmbedding (LinearMap.range Utilde.toEuclideanLin) ε)
    (hUt : Utilde.IsUnitaryCols) :
    Real.sqrt (1 - ε) ≤ (S * Utilde).minSingularValue ∧
      ‖S * Utilde‖ ≤ Real.sqrt (1 + ε) ∧
      l2CondNum (S * Utilde) ≤ Real.sqrt ((1 + ε) / (1 - ε)) ∧
      Real.sqrt ((1 + ε) / (1 - ε)) ≤ (1 + ε) / (1 - ε) := by
  have hlo : Real.sqrt (1 - ε) ≤ (S * Utilde).minSingularValue := by
    refine le_minSingularValue_of_forall_mul_norm_le (S * Utilde) fun x ↦ ?_
    have hx := hEmb.sqrt_mul_norm_le (LinearMap.mem_range_self Utilde.toEuclideanLin x)
    rwa [hUt.norm_toEuclideanLin, ← toEuclideanLin_mul_apply] at hx
  have hhi : ‖S * Utilde‖ ≤ Real.sqrt (1 + ε) := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    change ‖(S * Utilde).toEuclideanLin x‖ ≤ Real.sqrt (1 + ε) * ‖x‖
    have hx := hEmb.norm_le_sqrt_mul (LinearMap.mem_range_self Utilde.toEuclideanLin x)
    rwa [hUt.norm_toEuclideanLin, ← toEuclideanLin_mul_apply] at hx
  have h1sub : 0 < 1 - ε := hEmb.one_sub_pos
  have h1add : 0 ≤ 1 + ε := by linarith [hEmb.nonneg]
  have hsqrt_lo : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr h1sub
  have hdiv : l2CondNum (S * Utilde) ≤ Real.sqrt (1 + ε) / Real.sqrt (1 - ε) := by
    rw [l2CondNum_def]
    exact div_le_div₀ (Real.sqrt_nonneg _) hhi hsqrt_lo hlo
  have hsqrt_eq : Real.sqrt (1 + ε) / Real.sqrt (1 - ε) = Real.sqrt ((1 + ε) / (1 - ε)) :=
    (Real.sqrt_div h1add (1 - ε)).symm
  have h1le : 1 ≤ (1 + ε) / (1 - ε) := (one_le_div h1sub).mpr (by linarith [hEmb.nonneg])
  have hsqrt_le : Real.sqrt ((1 + ε) / (1 - ε)) ≤ (1 + ε) / (1 - ε) :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  exact ⟨hlo, hhi, hsqrt_eq ▸ hdiv, hsqrt_le⟩

/-- **Full-sampling limit `s = n`**: when `IsSubsamplingMatrix S` with
`Fintype.card s = Fintype.card n` (`s ≠ ∅`, `r ≠ ∅`), both `‖S‖₂ / σ_min(S U)` and
`κ_2(S Utilde)` equal `1`, and `‖B c_hat - b‖₂ = ‖B c_opt - b‖₂`. -/
theorem subApSnap_fullSampling_eq [Nonempty s] [Nonempty r] {S : Matrix s n 𝕜}
    (hS : IsSubsamplingMatrix S) (hcard : Fintype.card s = Fintype.card n)
    {B : Matrix n r 𝕜} (hBσ : 0 < B.minSingularValue) (b : EuclideanSpace 𝕜 n)
    (hAug : 0 < (augmentCol B b).minSingularValue) {cOpt cHat : EuclideanSpace 𝕜 r}
    (hcOpt : B.IsLeastSquaresSol b cOpt)
    (hcHat : (S * B).IsLeastSquaresSol (S.toEuclideanLin b) cHat) :
    ‖S‖ / (S * B.thinPolarFactor).minSingularValue = 1 ∧
      l2CondNum (S * (augmentCol B b).thinPolarFactor) = 1 ∧
      ‖B.toEuclideanLin cHat - b‖ = ‖B.toEuclideanLin cOpt - b‖ := by
  have hS_orth : S.IsUnitaryCols := hS.isUnitaryCols_of_card_eq hcard
  have hinjB : Function.Injective B.mulVec :=
    (Matrix.mulVec_injective_of_minSingularValue_pos hBσ).2
  have hU_orth : B.thinPolarFactor.IsUnitaryCols :=
    B.isUnitaryCols_thinPolarFactor_of_mulVec_injective hinjB
  have hSU_orth : (S * B.thinPolarFactor).IsUnitaryCols := hS_orth.mul hU_orth
  have hσSU : (S * B.thinPolarFactor).minSingularValue = 1 :=
    isUnitaryCols_minSingularValue_eq_one hSU_orth
  have hinjAug : Function.Injective (augmentCol B b).mulVec :=
    (Matrix.mulVec_injective_of_minSingularValue_pos hAug).2
  have hUt_orth : (augmentCol B b).thinPolarFactor.IsUnitaryCols :=
    (augmentCol B b).isUnitaryCols_thinPolarFactor_of_mulVec_injective hinjAug
  have hSUt_orth : (S * (augmentCol B b).thinPolarFactor).IsUnitaryCols := hS_orth.mul hUt_orth
  have hnormSUt : ‖S * (augmentCol B b).thinPolarFactor‖ = 1 :=
    isUnitaryCols_l2_opNorm_eq_one hSUt_orth
  have hσSUt : (S * (augmentCol B b).thinPolarFactor).minSingularValue = 1 :=
    isUnitaryCols_minSingularValue_eq_one hSUt_orth
  have hnormS : ‖S‖ = 1 := hS.l2_opNorm_eq_one
  refine ⟨by rw [hnormS, hσSU, div_one], by rw [l2CondNum_def, hnormSUt, hσSUt, div_one], ?_⟩
  refine le_antisymm ?_ (apSnap_residual_le hcOpt cHat)
  have hbound := subApSnap_bound_via_thinPolarFactor hBσ S b (by rw [hσSU]; exact zero_lt_one)
    hcOpt hcHat
  rwa [hnormS, hσSU, div_one, one_mul] at hbound

/-- **SubApSnap residual bound under `Matrix.IsSubspaceEmbedding`**: if `S` is an
`ε`-subspace embedding for `range (augmentCol B b).thinPolarFactor`, then
`‖B c_hat - b‖₂ ≤ ((1 + ε) / (1 - ε)) * ‖B c_opt - b‖₂`. -/
theorem subApSnap_bound_of_isSubspaceEmbedding {B : Matrix n r 𝕜} {b : EuclideanSpace 𝕜 n}
    (hAug : 0 < (augmentCol B b).minSingularValue) {S : Matrix s n 𝕜} {ε : ℝ}
    (hEmb : S.IsSubspaceEmbedding
      (LinearMap.range (augmentCol B b).thinPolarFactor.toEuclideanLin) ε)
    {cOpt cHat : EuclideanSpace 𝕜 r}
    (hcHat : (S * B).IsLeastSquaresSol (S.toEuclideanLin b) cHat) :
    ‖B.toEuclideanLin cHat - b‖ ≤ ((1 + ε) / (1 - ε)) * ‖B.toEuclideanLin cOpt - b‖ := by
  have hinj : Function.Injective (augmentCol B b).mulVec :=
    (Matrix.mulVec_injective_of_minSingularValue_pos hAug).2
  have hUt : (augmentCol B b).thinPolarFactor.IsUnitaryCols :=
    (augmentCol B b).isUnitaryCols_thinPolarFactor_of_mulVec_injective hinj
  have ⟨hlo, _, hcond1, hcond2⟩ := l2CondNum_le_of_isSubspaceEmbedding hEmb hUt
  have hSσ : 0 < (S * (augmentCol B b).thinPolarFactor).minSingularValue :=
    (Real.sqrt_pos.mpr hEmb.one_sub_pos).trans_le hlo
  have hbound := subApSnap_bound_via_augmented_polar hAug S hSσ (cOpt := cOpt) hcHat
  exact hbound.trans (mul_le_mul_of_nonneg_right (hcond1.trans hcond2) (norm_nonneg _))

/-- **Augmented polar operator-norm bound**: `σ_max(S Utilde) = ‖S Utilde‖₂ ≤ ‖S‖₂ * ‖Utilde‖₂ ≤
‖S‖₂`, and when `IsSubsamplingMatrix S`, `‖S Utilde‖₂ ≤ 1`. -/
theorem l2_opNorm_mul_augmented_polar_le {B : Matrix n r 𝕜} {b : EuclideanSpace 𝕜 n}
    (hAug : 0 < (augmentCol B b).minSingularValue) (S : Matrix s n 𝕜) :
    ‖S * (augmentCol B b).thinPolarFactor‖ ≤ ‖S‖ ∧
      (IsSubsamplingMatrix S → ‖S * (augmentCol B b).thinPolarFactor‖ ≤ 1) := by
  have hinj : Function.Injective (augmentCol B b).mulVec :=
    (Matrix.mulVec_injective_of_minSingularValue_pos hAug).2
  have hUt : (augmentCol B b).thinPolarFactor.IsUnitaryCols :=
    (augmentCol B b).isUnitaryCols_thinPolarFactor_of_mulVec_injective hinj
  have hle : ‖S * (augmentCol B b).thinPolarFactor‖ ≤ ‖S‖ := by
    calc ‖S * (augmentCol B b).thinPolarFactor‖
        ≤ ‖S‖ * ‖(augmentCol B b).thinPolarFactor‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖S‖ * 1 := mul_le_mul_of_nonneg_left (isUnitaryCols_l2_opNorm_le_one hUt) (norm_nonneg _)
      _ = ‖S‖ := mul_one _
  exact ⟨hle, fun hS ↦ hle.trans hS.l2_opNorm_le_one⟩

end Remarks

/-! ### 4. Section 5.3.1: Residual Estimation via Leverage-Score Embeddings -/

section ResidualEstimation

variable {𝕜 s n r : Type*} [RCLike 𝕜] [Fintype s] [Fintype n] [Fintype r]
variable [DecidableEq n] [DecidableEq r]

/-- **Subspace-embedding residual estimation**: if `S` is an `ε`-subspace embedding (`0 ≤ ε < 1`)
for `range (augmentCol B b)`, then for every `c : EuclideanSpace 𝕜 r`,
`√(1 - ε) * ‖B c - b‖₂ ≤ ‖S(B c - b)‖₂ ≤ √(1 + ε) * ‖B c - b‖₂`,
`‖S(B c - b)‖₂ / √(1 + ε) ≤ ‖B c - b‖₂ ≤ ‖S(B c - b)‖₂ / √(1 - ε)`, and the linear `(1 ± ε)`
sandwich `(1 - ε) * ‖B c - b‖₂ ≤ ‖S(B c - b)‖₂ ≤ (1 + ε) * ‖B c - b‖₂`. -/
theorem residual_sandwich_of_isSubspaceEmbedding {B : Matrix n r 𝕜} {b : EuclideanSpace 𝕜 n}
    {S : Matrix s n 𝕜} {ε : ℝ}
    (hEmb : S.IsSubspaceEmbedding (LinearMap.range (augmentCol B b).toEuclideanLin) ε)
    (c : EuclideanSpace 𝕜 r) :
    Real.sqrt (1 - ε) * ‖B.toEuclideanLin c - b‖ ≤
        ‖S.toEuclideanLin (B.toEuclideanLin c - b)‖ ∧
      ‖S.toEuclideanLin (B.toEuclideanLin c - b)‖ ≤
        Real.sqrt (1 + ε) * ‖B.toEuclideanLin c - b‖ ∧
      ‖S.toEuclideanLin (B.toEuclideanLin c - b)‖ / Real.sqrt (1 + ε) ≤
        ‖B.toEuclideanLin c - b‖ ∧
      ‖B.toEuclideanLin c - b‖ ≤
        ‖S.toEuclideanLin (B.toEuclideanLin c - b)‖ / Real.sqrt (1 - ε) ∧
      (1 - ε) * ‖B.toEuclideanLin c - b‖ ≤
        ‖S.toEuclideanLin (B.toEuclideanLin c - b)‖ ∧
      ‖S.toEuclideanLin (B.toEuclideanLin c - b)‖ ≤
        (1 + ε) * ‖B.toEuclideanLin c - b‖ := by
  have hmem : B.toEuclideanLin c - b ∈ LinearMap.range (augmentCol B b).toEuclideanLin :=
    Submodule.sub_mem _ (range_le_range_augmentCol B b ⟨c, rfl⟩) (mem_range_augmentCol B b)
  have hlo := hEmb.sqrt_mul_norm_le hmem
  have hhi := hEmb.norm_le_sqrt_mul hmem
  have hpos_add : 0 < Real.sqrt (1 + ε) := Real.sqrt_pos.mpr (by linarith [hEmb.nonneg])
  have hpos_sub : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr hEmb.one_sub_pos
  have h1sub_le_sqrt : 1 - ε ≤ Real.sqrt (1 - ε) := by
    have h1 : 0 ≤ 1 - ε := hEmb.one_sub_pos.le
    exact Real.le_sqrt_of_sq_le (by nlinarith [hEmb.nonneg])
  have hsqrt_le_add : Real.sqrt (1 + ε) ≤ 1 + ε :=
    Real.sqrt_le_iff.mpr ⟨by linarith [hEmb.nonneg], by nlinarith [hEmb.nonneg]⟩
  exact ⟨hlo, hhi, (div_le_iff₀ hpos_add).mpr (by linarith),
    (le_div_iff₀ hpos_sub).mpr (by linarith),
    (mul_le_mul_of_nonneg_right h1sub_le_sqrt (norm_nonneg _)).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right hsqrt_le_add (norm_nonneg _))⟩

/-- **Two-sided residual estimate**: whenever
`(1 - ε) * ‖B c - b‖₂ ≤ ‖S(B c - b)‖₂ ≤ (1 + ε) * ‖B c - b‖₂` with `0 ≤ ε < 1`, we obtain
`‖S(B c - b)‖₂ / (1 + ε) ≤ ‖B c - b‖₂ ≤ ‖S(B c - b)‖₂ / (1 - ε)` as well as
`(1 - ε) * ‖S(B c - b)‖₂ ≤ ‖B c - b‖₂`. -/
theorem residual_sandwich_of_two_sided_bound {B : Matrix n r 𝕜} {b : EuclideanSpace 𝕜 n}
    {S : Matrix s n 𝕜} (c : EuclideanSpace 𝕜 r) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hlo : (1 - ε) * ‖B.toEuclideanLin c - b‖ ≤ ‖S.toEuclideanLin (B.toEuclideanLin c - b)‖)
    (hhi : ‖S.toEuclideanLin (B.toEuclideanLin c - b)‖ ≤ (1 + ε) * ‖B.toEuclideanLin c - b‖) :
    ‖S.toEuclideanLin (B.toEuclideanLin c - b)‖ / (1 + ε) ≤ ‖B.toEuclideanLin c - b‖ ∧
      ‖B.toEuclideanLin c - b‖ ≤ ‖S.toEuclideanLin (B.toEuclideanLin c - b)‖ / (1 - ε) ∧
      (1 - ε) * ‖S.toEuclideanLin (B.toEuclideanLin c - b)‖ ≤ ‖B.toEuclideanLin c - b‖ := by
  have h1sub : 0 < 1 - ε := sub_pos.mpr hε1
  have h1add : 0 < 1 + ε := by linarith
  refine ⟨(div_le_iff₀ h1add).mpr (by linarith), (le_div_iff₀ h1sub).mpr (by linarith), ?_⟩
  have hsq : (1 - ε) * (1 + ε) ≤ 1 := by nlinarith
  calc (1 - ε) * ‖S.toEuclideanLin (B.toEuclideanLin c - b)‖
      ≤ (1 - ε) * ((1 + ε) * ‖B.toEuclideanLin c - b‖) :=
        mul_le_mul_of_nonneg_left hhi h1sub.le
    _ = ((1 - ε) * (1 + ε)) * ‖B.toEuclideanLin c - b‖ := by ring
    _ ≤ 1 * ‖B.toEuclideanLin c - b‖ := mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
    _ = ‖B.toEuclideanLin c - b‖ := one_mul _

/-- **Non-identifiability of the residual in the `s = r` interpolation case**: when
`Fintype.card s = Fintype.card r` and `Function.Injective (S * (A * X)).mulVec`, the sketched
residual of `subApSnapSol` vanishes identically: `‖S(A (subApSnapSol S A X b) - b)‖₂ = 0`. -/
theorem subsampled_residual_zero_of_card_eq [DecidableEq s]
    (hcard : Fintype.card s = Fintype.card r) {S : Matrix s n 𝕜} {A : Matrix n n 𝕜}
    {X : Matrix n r 𝕜} (hinj : Function.Injective (S * (A * X)).mulVec)
    (b : EuclideanSpace 𝕜 n) :
    ‖S.toEuclideanLin (A.toEuclideanLin (subApSnapSol S A X b) - b)‖ = 0 := by
  rw [subApSnap_interp_of_card_eq hcard hinj b, norm_zero]

end ResidualEstimation

/-! ### 5. Concrete `Fin 3 × Fin 2` Non-Vacuity Witness -/

section Witness

/-- Concrete `3 × 2` (`n = 3, r = 2, s = 2`) non-vacuity witness jointly satisfying both
polar-factor and augmented-polar sketched least-squares bounds, `‖S Utilde‖₂ ≤ 1`, and
`σ_min(S Utilde) ≤ σ_min(S U)` with nonzero optimal residual `‖B c_opt - b‖₂ > 0`. -/
theorem generalBounds_witness_fin_three :
    let idx : Fin 2 → Fin 3 := Fin.castSucc
    let S : Matrix (Fin 2) (Fin 3) ℝ := rowSelectionMatrix idx
    let B : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
    let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    0 < B.minSingularValue ∧ 0 < (augmentCol B b).minSingularValue ∧
      0 < (S * B.thinPolarFactor).minSingularValue ∧
      ‖S * (augmentCol B b).thinPolarFactor‖ ≤ 1 ∧
      (S * (augmentCol B b).thinPolarFactor).minSingularValue ≤
        (S * B.thinPolarFactor).minSingularValue := by
  let idx : Fin 2 → Fin 3 := Fin.castSucc
  let S : Matrix (Fin 2) (Fin 3) ℝ := rowSelectionMatrix idx
  let B : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
  let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hS : IsSubsamplingMatrix S :=
    isSubsamplingMatrix_rowSelectionMatrix (Fin.castSucc_injective 2)
  have hB_orth : B.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_three]
  have hBσ : 0 < B.minSingularValue := by
    rw [isUnitaryCols_minSingularValue_eq_one hB_orth]
    exact zero_lt_one
  have hAug_orth : (augmentCol B b).IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]
    ext i j
    rcases i with i | _ <;> rcases j with j | _
    · fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_three,
        augmentCol_apply_inl]
    · fin_cases i <;> simp [B, b, Matrix.mul_apply, Fin.sum_univ_three,
        augmentCol_apply_inl, augmentCol_apply_inr]
    · fin_cases j <;> simp [B, b, Matrix.mul_apply, Fin.sum_univ_three,
        augmentCol_apply_inl, augmentCol_apply_inr]
    · simp [B, b, Matrix.mul_apply, Fin.sum_univ_three, augmentCol_apply_inr]
  have hAugσ : 0 < (augmentCol B b).minSingularValue := by
    rw [isUnitaryCols_minSingularValue_eq_one hAug_orth]
    exact zero_lt_one
  have hBU : B.thinPolarFactor = B :=
    (Matrix.eq_thinPolarFactor_of_eq_mul hB_orth Matrix.PosDef.one (Matrix.mul_one B).symm).symm
  have hSB_orth : (S * B).IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, idx, B, Matrix.mul_apply]
  have hSσ : 0 < (S * B.thinPolarFactor).minSingularValue := by
    rw [hBU, isUnitaryCols_minSingularValue_eq_one hSB_orth]
    exact zero_lt_one
  have hle1 := (l2_opNorm_mul_augmented_polar_le hAugσ S).2 hS
  have hcmp := (minSingularValue_mul_augmented_polar_le hBσ hAugσ S).1
  exact ⟨hBσ, hAugσ, hSσ, hle1, hcmp⟩

end Witness

end Papers.arxiv_2510_04825
