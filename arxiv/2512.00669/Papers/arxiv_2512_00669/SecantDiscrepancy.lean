module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chelsea Drum, James. G. Nagy, Lucas Onisk,
   "Projected iterated Tikhonov regularization in low precision", arXiv:2512.00669,
   https://arxiv.org/abs/2512.00669v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00669.GolubKahanPIT

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Discrepancy Principle, Secant Parameter Update, and Orthogonality Sensitivity

Formalization of Section 4.1 (`\label{sec:regPar}`, Algorithm 1 `\label{alg_secantMethod}`)
and the Section 5.3 orthogonality-loss residual sensitivity analysis
of C. Drum, J. G. Nagy, and L. Onisk, *Projected iterated Tikhonov regularization in low
precision* (`arXiv:2512.00669`, `LowPrecPIT_paper.tex`), over
`EuclideanSpace ℝ (Fin m)`, `EuclideanSpace ℝ (Fin n)`, `EuclideanSpace ℝ (Fin q)`, and
`EuclideanSpace ℝ (Fin p)`.

## Main declarations

- **Discrepancy functional & principle**:
  `pitDiscrepancy`, `SatisfiesDiscrepancy`, `IsGKBDecomp.pitDiscrepancy_eq_full`,
  `IsGKBDecomp.satisfiesDiscrepancy_iff_full`, `discrepancy_true_residual_le`.
- **Secant linear approximation & update**:
  `secantRatio`, `secant_linear_approx_root`, `secantRatio_nonneg`, `secantRatio_pos`,
  `secantRatio_eq_signed_of_lt`, `secant_linear_approx_root_of_lt`,
  `secantRatio_eq_neg_signed_of_gt_lt`.
- **Algorithm 1**:
  `unregProjStep`, `secantAlgTriple`, `secantUnregIterate`, `secantRegIterate`,
  `secantAlphaSeq`, `secantGamma`, `secantPhi`, `unregProjStep_eq_pinv`,
  `secantUnregIterate_succ_eq_pinv`, `secantUnregIterate_succ_isLeastSquaresSol`,
  `secantGamma_succ_le`, `secantPhi_sq_eq_secantGamma_sq_add`, `secantGamma_le_secantPhi`,
  `secantGamma_lt_secantPhi_of_ne`, `pinv_sub_iteratedTikhonovStep`,
  `secantGamma_lt_secantPhi_of_isGKBDecomp`, `secantAlphaSeq_pos_of_isGKBDecomp`,
  `exists_isGKBDecomp_secantGamma_lt_secantPhi`.
- **Orthogonality-loss sensitivity bound**:
  `abs_norm_sub_toEuclideanLin_sub_norm_projected_le`,
  `abs_norm_toEuclideanLin_sq_sub_norm_sq_le`, `abs_norm_toEuclideanLin_sub_norm_le`,
  `abs_norm_sub_toEuclideanLin_sub_norm_projected_le_gram`,
  `abs_norm_sub_toEuclideanLin_sub_norm_projected_le_l2OpNorm`.

## Source correspondence

- `\label{DP}`, `\label{eq:secantDP}` (`\label{sec:regPar}`, lines 285–304):
  `pitDiscrepancy`, `SatisfiesDiscrepancy`, `IsGKBDecomp.pitDiscrepancy_eq_full`,
  `IsGKBDecomp.satisfiesDiscrepancy_iff_full`, `discrepancy_true_residual_le`.
- `\label{eq:secantlinear}`, `\label{eq:secantupdate}` (`\label{sec:regPar}`, lines 310–341):
  `secantRatio`, `secant_linear_approx_root`, `secantRatio_nonneg`, `secantRatio_pos`,
  `secantRatio_eq_signed_of_lt`, `secant_linear_approx_root_of_lt`,
  `secantRatio_eq_neg_signed_of_gt_lt`.
- Algorithm 1 (`\label{alg_secantMethod}`, lines 344–369):
  `unregProjStep`, `secantAlgTriple`, `secantUnregIterate`, `secantRegIterate`,
  `secantAlphaSeq`, `secantGamma`, `secantPhi`, `unregProjStep_eq_pinv`,
  `secantUnregIterate_succ_eq_pinv`, `secantGamma_succ_le`, `secantPhi_sq_eq_secantGamma_sq_add`,
  `secantGamma_le_secantPhi`, `secantGamma_lt_secantPhi_of_ne`,
  `secantGamma_lt_secantPhi_of_isGKBDecomp`.
- Section 5.3 orthogonality-loss sensitivity (`\label{sec:experiments}`, second half lines
  177–211): `abs_norm_sub_toEuclideanLin_sub_norm_projected_le`,
  `abs_norm_toEuclideanLin_sq_sub_norm_sq_le`, `abs_norm_toEuclideanLin_sub_norm_le`,
  `abs_norm_sub_toEuclideanLin_sub_norm_projected_le_gram`.

## Formalization notes

None.
-/

public section

open scoped InnerProductSpace Matrix ComplexOrder

namespace Papers.arxiv_2512_00669

/-! ### Helper identities for Euclidean matrix actions -/

section Helpers

private lemma toEuclideanLin_mul_apply {l m n : ℕ} (X : Matrix (Fin l) (Fin m) ℝ)
    (Y : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (X * Y).toEuclideanLin x = X.toEuclideanLin (Y.toEuclideanLin x) :=
  (WithLp.ofLp_injective 2) <| by
    change (X * Y) *ᵥ x.ofLp = X *ᵥ (Y *ᵥ x.ofLp); rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x :=
  (WithLp.ofLp_injective 2) <| by
    change (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp = x.ofLp; rw [Matrix.one_mulVec]

private lemma toEuclideanLin_single_one {m q : ℕ} (Q : Matrix (Fin m) (Fin q) ℝ) (j : Fin q) :
    Q.toEuclideanLin (EuclideanSpace.single j 1) = WithLp.toLp 2 (Q.col j) := by
  ext i; change (Q *ᵥ Pi.single j (1 : ℝ)) i = Q i j
  rw [Matrix.mulVec_single_one, Matrix.col_apply]

private lemma toEuclideanLin_injective_of_mulVec_injective {q p : ℕ}
    {B : Matrix (Fin q) (Fin p) ℝ} (hB : Function.Injective B.mulVec) :
    Function.Injective B.toEuclideanLin := fun x y hxy ↦ by
  apply WithLp.ofLp_injective 2
  exact hB (congrArg WithLp.ofLp hxy)

private lemma inv_toEuclideanLin_injective {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M) : Function.Injective M⁻¹.toEuclideanLin := fun x y hxy ↦ by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have h := congrArg M.toEuclideanLin hxy
  rwa [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
    Matrix.mul_nonsing_inv M hdet, toEuclideanLin_one_apply, toEuclideanLin_one_apply] at h

end Helpers

/-! ### 1. Discrepancy Functional and Discrepancy Principle -/

section DiscrepancyPrinciple

/-- Projected discrepancy functional `ϕ^{(k)}(α) = ‖b_tilde - B_p y^{(k)}(α)‖` for the `k`-th
stationary PIT projected iterate. -/
noncomputable def pitDiscrepancy {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin p))
    (k : ℕ) : ℝ :=
  ‖b_tilde - B_p.toEuclideanLin (stationaryPitProjIterate B_p b_tilde α y₀ k)‖

/-- Definitional expansion of `pitDiscrepancy`. -/
theorem pitDiscrepancy_def {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin p))
    (k : ℕ) :
    pitDiscrepancy B_p b_tilde α y₀ k =
      ‖b_tilde - B_p.toEuclideanLin (stationaryPitProjIterate B_p b_tilde α y₀ k)‖ := by rfl

/-- `pitDiscrepancy` is nonnegative. -/
theorem pitDiscrepancy_nonneg {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin p))
    (k : ℕ) : 0 ≤ pitDiscrepancy B_p b_tilde α y₀ k := by
  rw [pitDiscrepancy_def]; exact norm_nonneg _

/-- Base case `k = 0` of `pitDiscrepancy`. -/
@[simp, grind =] theorem pitDiscrepancy_zero {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin p)) :
    pitDiscrepancy B_p b_tilde α y₀ 0 = ‖b_tilde - B_p.toEuclideanLin y₀‖ := by
  rw [pitDiscrepancy_def, stationaryPitProjIterate_zero]

private lemma stationaryPitProjIterate_zero_zero {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (α : ℝ) (k : ℕ) : stationaryPitProjIterate B_p 0 α 0 k = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [stationaryPitProjIterate_succ, ih, iteratedTikhonovStep_def, map_zero, sub_self,
      map_zero, add_zero]

/-- For zero right-hand side and zero initial vector, `pitDiscrepancy` vanishes for every `k`. -/
@[simp, grind =] theorem pitDiscrepancy_zero_rhs_zero {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (α : ℝ) (k : ℕ) : pitDiscrepancy B_p 0 α 0 k = 0 := by
  rw [pitDiscrepancy_def, stationaryPitProjIterate_zero_zero, map_zero, sub_self, norm_zero]

/-- Discrepancy principle predicate: a projected vector `y`
satisfies the discrepancy principle for `(B_p, b_tilde)` with parameters `(η, ε)` if
`‖b_tilde - B_p y‖ ≤ η * ε`. -/
def SatisfiesDiscrepancy {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y : EuclideanSpace ℝ (Fin p)) (η ε : ℝ) : Prop :=
  ‖b_tilde - B_p.toEuclideanLin y‖ ≤ η * ε

/-- Definitional expansion of `SatisfiesDiscrepancy`. -/
theorem satisfiesDiscrepancy_def {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y : EuclideanSpace ℝ (Fin p)) (η ε : ℝ) :
    SatisfiesDiscrepancy B_p b_tilde y η ε ↔ ‖b_tilde - B_p.toEuclideanLin y‖ ≤ η * ε := by rfl

/-- Simplification characterization of `SatisfiesDiscrepancy`. -/
@[simp, grind =] theorem satisfiesDiscrepancy_iff {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y : EuclideanSpace ℝ (Fin p)) (η ε : ℝ) :
    SatisfiesDiscrepancy B_p b_tilde y η ε ↔ ‖b_tilde - B_p.toEuclideanLin y‖ ≤ η * ε := by rfl

/-- Characterization of `SatisfiesDiscrepancy` on `stationaryPitProjIterate` in terms of
`pitDiscrepancy`. -/
theorem satisfiesDiscrepancy_stationaryPitProjIterate_iff {q p : ℕ}
    (B_p : Matrix (Fin q) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q)) (α : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin p)) (k : ℕ) (η ε : ℝ) :
    SatisfiesDiscrepancy B_p b_tilde (stationaryPitProjIterate B_p b_tilde α y₀ k) η ε ↔
      pitDiscrepancy B_p b_tilde α y₀ k ≤ η * ε := by
  rw [satisfiesDiscrepancy_def, pitDiscrepancy_def]

/-- Under `IsGKBDecomp A b U_p V_p B_p`, the projected discrepancy `pitDiscrepancy` equals the
full-space residual norm `‖b - A x^{(k)}‖` (`\label{eq:secantDP}`, line 298–299). -/
theorem IsGKBDecomp.pitDiscrepancy_eq_full {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ}
    {V_p : Matrix (Fin n) (Fin p) ℝ} {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ}
    (hGKB : IsGKBDecomp A b U_p V_p B_p) (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    pitDiscrepancy B_p (projectedRhs U_p b) α y₀ k =
      ‖b - A.toEuclideanLin (stationaryPitIterate V_p B_p (projectedRhs U_p b) α y₀ k)‖ := by
  rw [pitDiscrepancy_def, stationaryPitIterate_def, hGKB.norm_sub_toEuclideanLin_V_eq]

/-- Under `IsGKBDecomp A b U_p V_p B_p`, the projected discrepancy principle
`SatisfiesDiscrepancy B_p (projectedRhs U_p b) y η ε` is equivalent to the full-space
discrepancy principle `‖b - A (V_p y)‖ ≤ η * ε`. -/
theorem IsGKBDecomp.satisfiesDiscrepancy_iff_full {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ}
    {V_p : Matrix (Fin n) (Fin p) ℝ} {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ}
    (hGKB : IsGKBDecomp A b U_p V_p B_p) (y : EuclideanSpace ℝ (Fin p)) (η ε : ℝ) :
    SatisfiesDiscrepancy B_p (projectedRhs U_p b) y η ε ↔
      ‖b - A.toEuclideanLin (V_p.toEuclideanLin y)‖ ≤ η * ε := by
  rw [satisfiesDiscrepancy_def, hGKB.norm_sub_toEuclideanLin_V_eq]

/-- **Noise-free residual bound under the discrepancy principle**: if `‖b - b_true‖ ≤ ε`, `y`
satisfies the projected discrepancy principle
with `(η, ε)`, and `IsGKBDecomp A b U_p V_p B_p`, then
`‖A (V_p y) - b_true‖ ≤ (η + 1) * ε`. -/
theorem discrepancy_true_residual_le {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b b_true : EuclideanSpace ℝ (Fin m)} {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ}
    {V_p : Matrix (Fin n) (Fin p) ℝ} {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ}
    (hGKB : IsGKBDecomp A b U_p V_p B_p) {y : EuclideanSpace ℝ (Fin p)} {η ε : ℝ}
    (hnoise : ‖b - b_true‖ ≤ ε)
    (hdp : SatisfiesDiscrepancy B_p (projectedRhs U_p b) y η ε) :
    ‖A.toEuclideanLin (V_p.toEuclideanLin y) - b_true‖ ≤ (η + 1) * ε := by
  have hfull : ‖A.toEuclideanLin (V_p.toEuclideanLin y) - b‖ ≤ η * ε := by
    rw [norm_sub_rev]
    exact (hGKB.satisfiesDiscrepancy_iff_full y η ε).mp hdp
  have hsplit : A.toEuclideanLin (V_p.toEuclideanLin y) - b_true =
      (A.toEuclideanLin (V_p.toEuclideanLin y) - b) + (b - b_true) := by abel
  calc ‖A.toEuclideanLin (V_p.toEuclideanLin y) - b_true‖
      ≤ ‖A.toEuclideanLin (V_p.toEuclideanLin y) - b‖ + ‖b - b_true‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ η * ε + ε := add_le_add hfull hnoise
    _ = (η + 1) * ε := by ring

end DiscrepancyPrinciple

/-! ### 2. Secant Linear Approximation and Update -/

section SecantRatio

/-- Stabilized secant-update ratio:
`secantRatio η ε γ φ α_prev = |(η * ε - γ) / (φ - γ)| * α_prev`. -/
noncomputable def secantRatio (η ε γ φ α_prev : ℝ) : ℝ :=
  |(η * ε - γ) / (φ - γ)| * α_prev

/-- Definitional expansion of `secantRatio`. -/
theorem secantRatio_def (η ε γ φ α_prev : ℝ) :
    secantRatio η ε γ φ α_prev = |(η * ε - γ) / (φ - γ)| * α_prev := by rfl

/-- When the previous regularization parameter is `0`, `secantRatio` evaluates to `0`. -/
@[simp, grind =] theorem secantRatio_zero_right (η ε γ φ : ℝ) :
    secantRatio η ε γ φ 0 = 0 := by simp [secantRatio_def]

/-- When `φ = γ`, the totalized quotient `(η * ε - γ) / 0` yields `secantRatio η ε γ γ α_prev = 0`.
-/
@[simp, grind =] theorem secantRatio_self (η ε γ α_prev : ℝ) :
    secantRatio η ε γ γ α_prev = 0 := by simp [secantRatio_def]

/-- **Secant linear approximation root identity**: when `γ ≠ φ` and
`α_prev ≠ 0`, the signed secant step `((η * ε - γ) / (φ - γ)) * α_prev` solves the linear model
`γ + α * ((φ - γ) / α_prev) = η * ε`. -/
theorem secant_linear_approx_root {η ε γ φ α_prev : ℝ} (hγφ : γ ≠ φ) (hα : α_prev ≠ 0) :
    γ + ((η * ε - γ) / (φ - γ) * α_prev) * ((φ - γ) / α_prev) = η * ε := by
  have hsub : φ - γ ≠ 0 := sub_ne_zero.mpr hγφ.symm
  field_simp [hsub, hα]
  ring

/-- Nonnegativity of `secantRatio` whenever `0 ≤ α_prev`. -/
theorem secantRatio_nonneg (η ε γ φ : ℝ) {α_prev : ℝ} (hα : 0 ≤ α_prev) :
    0 ≤ secantRatio η ε γ φ α_prev := by
  rw [secantRatio_def]
  exact mul_nonneg (abs_nonneg _) hα

/-- Strict positivity of `secantRatio` when `0 < α_prev`, `φ ≠ γ`, and `γ ≠ η * ε`. -/
theorem secantRatio_pos {η ε γ φ α_prev : ℝ} (hα : 0 < α_prev) (hφγ : φ ≠ γ)
    (hγε : γ ≠ η * ε) : 0 < secantRatio η ε γ φ α_prev := by
  rw [secantRatio_def]
  exact mul_pos (abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr hγε.symm) (sub_ne_zero.mpr hφγ))) hα

/-- When `γ < η * ε` and `γ < φ`, the absolute value in `secantRatio` drops, matching the signed
secant update `((η * ε - γ) / (φ - γ)) * α_prev`. -/
theorem secantRatio_eq_signed_of_lt {η ε γ φ : ℝ} (hγε : γ < η * ε) (hγφ : γ < φ)
    (α_prev : ℝ) :
    secantRatio η ε γ φ α_prev = ((η * ε - γ) / (φ - γ)) * α_prev := by
  rw [secantRatio_def, abs_of_pos (div_pos (sub_pos.mpr hγε) (sub_pos.mpr hγφ))]

/-- When `γ < η * ε`, `γ < φ`, and `α_prev ≠ 0`, `secantRatio η ε γ φ α_prev` is the exact root of
the secant linear model. -/
theorem secant_linear_approx_root_of_lt {η ε γ φ α_prev : ℝ} (hγε : γ < η * ε)
    (hγφ : γ < φ) (hα : α_prev ≠ 0) :
    γ + secantRatio η ε γ φ α_prev * ((φ - γ) / α_prev) = η * ε := by
  rw [secantRatio_eq_signed_of_lt hγε hγφ]
  exact secant_linear_approx_root hγφ.ne hα

/-- When `η * ε < γ` (overshot discrepancy due to a small Krylov subspace) and `γ < φ`,
`secantRatio` reflects the sign to `((γ - η * ε) / (φ - γ)) * α_prev`, preserving positivity. -/
theorem secantRatio_eq_neg_signed_of_gt_lt {η ε γ φ : ℝ} (hεγ : η * ε < γ) (hγφ : γ < φ)
    (α_prev : ℝ) :
    secantRatio η ε γ φ α_prev = ((γ - η * ε) / (φ - γ)) * α_prev := by
  rw [secantRatio_def, show (η * ε - γ) / (φ - γ) = -((γ - η * ε) / (φ - γ)) by ring,
    abs_neg, abs_of_pos (div_pos (sub_pos.mpr hεγ) (sub_pos.mpr hγφ))]

end SecantRatio

/-! ### 3. Algorithm 1: Secant-Update Iteration -/

section SecantAlgorithm

/-- One unregularized projected Gauss–Newton / least-squares correction step
(Algorithm 1, line 6): `y ↦ y + (B_pᵀ * B_p)⁻¹ * B_pᵀ * (b_tilde - B_p y)`. -/
noncomputable def unregProjStep {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  y + ((B_pᵀ * B_p)⁻¹ * B_pᵀ).toEuclideanLin (b_tilde - B_p.toEuclideanLin y)

/-- Definitional expansion of `unregProjStep`. -/
theorem unregProjStep_def {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y : EuclideanSpace ℝ (Fin p)) :
    unregProjStep B_p b_tilde y =
      y + ((B_pᵀ * B_p)⁻¹ * B_pᵀ).toEuclideanLin (b_tilde - B_p.toEuclideanLin y) := by rfl

/-- When `B_pᵀ * B_p` is invertible, a single `unregProjStep` jumps directly from any `y` to the
Moore–Penrose pseudoinverse solution `B_p.pinv.toEuclideanLin b_tilde`. -/
theorem unregProjStep_eq_pinv {q p : ℕ} {B_p : Matrix (Fin q) (Fin p) ℝ}
    (hunit : IsUnit (B_pᵀ * B_p)) (b_tilde : EuclideanSpace ℝ (Fin q))
    (y : EuclideanSpace ℝ (Fin p)) :
    unregProjStep B_p b_tilde y = B_p.pinv.toEuclideanLin b_tilde := by
  have hgram : IsUnit (B_pᴴ * B_p) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hunit
  have hinj : Function.Injective B_p.mulVec :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective B_p).mp hgram
  have hpinv : B_p.pinv = (B_pᵀ * B_p)⁻¹ * B_pᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_mulVec_injective hinj
  have hdet : IsUnit (B_pᵀ * B_p).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hleft : B_p.pinv * B_p = 1 := by
    rw [hpinv, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]
  rw [unregProjStep_def, ← hpinv, map_sub, ← toEuclideanLin_mul_apply, hleft,
    toEuclideanLin_one_apply]
  abel

/-- State sequence `(y_0^{(k)}, y_α^{(k)}, α^{(k)})` of Algorithm 1
in `EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) × ℝ`. -/
noncomputable def secantAlgTriple {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) × ℝ
  | 0 => (y₀, y₀, α₀)
  | k + 1 =>
    let s := secantAlgTriple B_p b_tilde y₀ α₀ η ε k
    let y_unreg' := unregProjStep B_p b_tilde s.1
    let y_reg' := iteratedTikhonovStep B_p b_tilde s.2.2 s.2.1
    let γ' := ‖b_tilde - B_p.toEuclideanLin y_unreg'‖
    let φ' := ‖b_tilde - B_p.toEuclideanLin y_reg'‖
    (y_unreg', y_reg', secantRatio η ε γ' φ' s.2.2)

/-- Base case `k = 0` of `secantAlgTriple`. -/
@[simp, grind =] theorem secantAlgTriple_zero {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ) :
    secantAlgTriple B_p b_tilde y₀ α₀ η ε 0 = (y₀, y₀, α₀) := by rfl

/-- Recursive step `k + 1` of `secantAlgTriple`. -/
theorem secantAlgTriple_succ {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ)
    (k : ℕ) :
    secantAlgTriple B_p b_tilde y₀ α₀ η ε (k + 1) =
      let s := secantAlgTriple B_p b_tilde y₀ α₀ η ε k
      let y_unreg' := unregProjStep B_p b_tilde s.1
      let y_reg' := iteratedTikhonovStep B_p b_tilde s.2.2 s.2.1
      let γ' := ‖b_tilde - B_p.toEuclideanLin y_unreg'‖
      let φ' := ‖b_tilde - B_p.toEuclideanLin y_reg'‖
      (y_unreg', y_reg', secantRatio η ε γ' φ' s.2.2) := by rfl

/-- Unregularized iterate sequence `y_0^{(k)}` of Algorithm 1. -/
noncomputable def secantUnregIterate {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ)
    (k : ℕ) : EuclideanSpace ℝ (Fin p) :=
  (secantAlgTriple B_p b_tilde y₀ α₀ η ε k).1

/-- Definitional expansion of `secantUnregIterate`. -/
theorem secantUnregIterate_def {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ)
    (k : ℕ) :
    secantUnregIterate B_p b_tilde y₀ α₀ η ε k =
      (secantAlgTriple B_p b_tilde y₀ α₀ η ε k).1 := by rfl

/-- Base case `k = 0` of `secantUnregIterate`. -/
@[simp, grind =] theorem secantUnregIterate_zero {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ) :
    secantUnregIterate B_p b_tilde y₀ α₀ η ε 0 = y₀ := by rfl

/-- Recursive step `k + 1` of `secantUnregIterate`. -/
@[simp, grind =] theorem secantUnregIterate_succ {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ)
    (k : ℕ) :
    secantUnregIterate B_p b_tilde y₀ α₀ η ε (k + 1) =
      unregProjStep B_p b_tilde (secantUnregIterate B_p b_tilde y₀ α₀ η ε k) := by rfl

/-- Regularized iterate sequence `y_α^{(k)}` of Algorithm 1. -/
noncomputable def secantRegIterate {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ)
    (k : ℕ) : EuclideanSpace ℝ (Fin p) :=
  (secantAlgTriple B_p b_tilde y₀ α₀ η ε k).2.1

/-- Definitional expansion of `secantRegIterate`. -/
theorem secantRegIterate_def {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ)
    (k : ℕ) :
    secantRegIterate B_p b_tilde y₀ α₀ η ε k =
      (secantAlgTriple B_p b_tilde y₀ α₀ η ε k).2.1 := by rfl

/-- Base case `k = 0` of `secantRegIterate`. -/
@[simp, grind =] theorem secantRegIterate_zero {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ) :
    secantRegIterate B_p b_tilde y₀ α₀ η ε 0 = y₀ := by rfl

/-- Regularization parameter sequence `α^{(k)}` of Algorithm 1. -/
noncomputable def secantAlphaSeq {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ)
    (k : ℕ) : ℝ :=
  (secantAlgTriple B_p b_tilde y₀ α₀ η ε k).2.2

/-- Definitional expansion of `secantAlphaSeq`. -/
theorem secantAlphaSeq_def {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ)
    (k : ℕ) :
    secantAlphaSeq B_p b_tilde y₀ α₀ η ε k =
      (secantAlgTriple B_p b_tilde y₀ α₀ η ε k).2.2 := by rfl

/-- Base case `k = 0` of `secantAlphaSeq`. -/
@[simp, grind =] theorem secantAlphaSeq_zero {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ) :
    secantAlphaSeq B_p b_tilde y₀ α₀ η ε 0 = α₀ := by rfl

/-- Recursive step `k + 1` of `secantRegIterate`. -/
@[simp, grind =] theorem secantRegIterate_succ {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ)
    (k : ℕ) :
    secantRegIterate B_p b_tilde y₀ α₀ η ε (k + 1) =
      iteratedTikhonovStep B_p b_tilde (secantAlphaSeq B_p b_tilde y₀ α₀ η ε k)
        (secantRegIterate B_p b_tilde y₀ α₀ η ε k) := by rfl

/-- First-step agreement between `secantRegIterate` and `stationaryPitProjIterate` at `α₀`. -/
theorem secantRegIterate_one {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ) :
    secantRegIterate B_p b_tilde y₀ α₀ η ε 1 =
      stationaryPitProjIterate B_p b_tilde α₀ y₀ 1 := by
  simp

/-- Unregularized residual norm sequence `γ^{(k)} = ‖b_tilde - B_p y_0^{(k)}‖` of Algorithm 1. -/
noncomputable def secantGamma {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ)
    (k : ℕ) : ℝ :=
  ‖b_tilde - B_p.toEuclideanLin (secantUnregIterate B_p b_tilde y₀ α₀ η ε k)‖

/-- Definitional expansion of `secantGamma`. -/
theorem secantGamma_def {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ)
    (k : ℕ) :
    secantGamma B_p b_tilde y₀ α₀ η ε k =
      ‖b_tilde - B_p.toEuclideanLin (secantUnregIterate B_p b_tilde y₀ α₀ η ε k)‖ := by rfl

/-- `secantGamma` is nonnegative. -/
theorem secantGamma_nonneg {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ)
    (k : ℕ) : 0 ≤ secantGamma B_p b_tilde y₀ α₀ η ε k := by
  rw [secantGamma_def]; exact norm_nonneg _

/-- Base case `k = 0` of `secantGamma`. -/
@[simp, grind =] theorem secantGamma_zero {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ) :
    secantGamma B_p b_tilde y₀ α₀ η ε 0 = ‖b_tilde - B_p.toEuclideanLin y₀‖ := by rfl

/-- Step relation `k + 1` of `secantGamma`. -/
theorem secantGamma_succ {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ)
    (k : ℕ) :
    secantGamma B_p b_tilde y₀ α₀ η ε (k + 1) =
      ‖b_tilde - B_p.toEuclideanLin
        (unregProjStep B_p b_tilde (secantUnregIterate B_p b_tilde y₀ α₀ η ε k))‖ := by rfl

/-- Regularized residual norm sequence `φ^{(k)} = ‖b_tilde - B_p y_α^{(k)}‖` of Algorithm 1. -/
noncomputable def secantPhi {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ)
    (k : ℕ) : ℝ :=
  ‖b_tilde - B_p.toEuclideanLin (secantRegIterate B_p b_tilde y₀ α₀ η ε k)‖

/-- Definitional expansion of `secantPhi`. -/
theorem secantPhi_def {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ)
    (k : ℕ) :
    secantPhi B_p b_tilde y₀ α₀ η ε k =
      ‖b_tilde - B_p.toEuclideanLin (secantRegIterate B_p b_tilde y₀ α₀ η ε k)‖ := by rfl

/-- `secantPhi` is nonnegative. -/
theorem secantPhi_nonneg {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ)
    (k : ℕ) : 0 ≤ secantPhi B_p b_tilde y₀ α₀ η ε k := by
  rw [secantPhi_def]; exact norm_nonneg _

/-- Base case `k = 0` of `secantPhi`. -/
@[simp, grind =] theorem secantPhi_zero {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ) :
    secantPhi B_p b_tilde y₀ α₀ η ε 0 = ‖b_tilde - B_p.toEuclideanLin y₀‖ := by rfl

/-- Step relation `k + 1` of `secantPhi`. -/
theorem secantPhi_succ {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ)
    (k : ℕ) :
    secantPhi B_p b_tilde y₀ α₀ η ε (k + 1) =
      ‖b_tilde - B_p.toEuclideanLin (iteratedTikhonovStep B_p b_tilde
        (secantAlphaSeq B_p b_tilde y₀ α₀ η ε k)
        (secantRegIterate B_p b_tilde y₀ α₀ η ε k))‖ := by rfl

/-- Recursive step `k + 1` of `secantAlphaSeq`, expressed via `secantRatio`, `secantGamma`, and
`secantPhi`. -/
theorem secantAlphaSeq_succ {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ)
    (k : ℕ) :
    secantAlphaSeq B_p b_tilde y₀ α₀ η ε (k + 1) =
      secantRatio η ε (secantGamma B_p b_tilde y₀ α₀ η ε (k + 1))
        (secantPhi B_p b_tilde y₀ α₀ η ε (k + 1)) (secantAlphaSeq B_p b_tilde y₀ α₀ η ε k) := by
  rfl

/-- When `B_pᵀ * B_p` is invertible, every positive-index unregularized iterate
`secantUnregIterate ... (k + 1)` equals the Moore–Penrose pseudoinverse solution
`B_p.pinv.toEuclideanLin b_tilde`. -/
theorem secantUnregIterate_succ_eq_pinv {q p : ℕ} {B_p : Matrix (Fin q) (Fin p) ℝ}
    (hunit : IsUnit (B_pᵀ * B_p)) (b_tilde : EuclideanSpace ℝ (Fin q))
    (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ) (k : ℕ) :
    secantUnregIterate B_p b_tilde y₀ α₀ η ε (k + 1) = B_p.pinv.toEuclideanLin b_tilde := by
  rw [secantUnregIterate_succ, unregProjStep_eq_pinv hunit]

/-- When `B_pᵀ * B_p` is invertible, every positive-index unregularized iterate
`secantUnregIterate ... (k + 1)` is a Euclidean least-squares solution for `(B_p, b_tilde)`. -/
theorem secantUnregIterate_succ_isLeastSquaresSol {q p : ℕ} {B_p : Matrix (Fin q) (Fin p) ℝ}
    (hunit : IsUnit (B_pᵀ * B_p)) (b_tilde : EuclideanSpace ℝ (Fin q))
    (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ) (k : ℕ) :
    B_p.IsLeastSquaresSol b_tilde (secantUnregIterate B_p b_tilde y₀ α₀ η ε (k + 1)) := by
  rw [secantUnregIterate_succ_eq_pinv hunit]
  exact Matrix.isLeastSquaresSol_pinv B_p b_tilde

/-- **Least-squares residual optimality of `γ^{(k+1)}`**: when `B_pᵀ * B_p` is invertible,
`secantGamma ... (k + 1) ≤ ‖b_tilde - B_p z‖` for every `z : EuclideanSpace ℝ (Fin p)`. -/
theorem secantGamma_succ_le {q p : ℕ} {B_p : Matrix (Fin q) (Fin p) ℝ}
    (hunit : IsUnit (B_pᵀ * B_p)) (b_tilde : EuclideanSpace ℝ (Fin q))
    (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ) (k : ℕ)
    (z : EuclideanSpace ℝ (Fin p)) :
    secantGamma B_p b_tilde y₀ α₀ η ε (k + 1) ≤ ‖b_tilde - B_p.toEuclideanLin z‖ := by
  rw [secantGamma_def, norm_sub_rev b_tilde, norm_sub_rev b_tilde]
  exact (Matrix.isLeastSquaresSol_iff.mp
    (secantUnregIterate_succ_isLeastSquaresSol hunit b_tilde y₀ α₀ η ε k)) z

/-- **Pythagorean residual identity between `φ^{(k+1)}` and `γ^{(k+1)}`**: when `B_pᵀ * B_p` is
invertible, `φ^{(k+1)} ^ 2 = γ^{(k+1)} ^ 2 + ‖B_p (y_0^{(k+1)} - y_α^{(k+1)})‖ ^ 2`. -/
theorem secantPhi_sq_eq_secantGamma_sq_add {q p : ℕ} {B_p : Matrix (Fin q) (Fin p) ℝ}
    (hunit : IsUnit (B_pᵀ * B_p)) (b_tilde : EuclideanSpace ℝ (Fin q))
    (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ) (k : ℕ) :
    secantPhi B_p b_tilde y₀ α₀ η ε (k + 1) ^ 2 =
      secantGamma B_p b_tilde y₀ α₀ η ε (k + 1) ^ 2 +
        ‖B_p.toEuclideanLin
          (secantUnregIterate B_p b_tilde y₀ α₀ η ε (k + 1) -
            secantRegIterate B_p b_tilde y₀ α₀ η ε (k + 1))‖ ^ 2 := by
  let y_reg := secantRegIterate B_p b_tilde y₀ α₀ η ε (k + 1)
  have hpyth := Matrix.norm_toEuclideanLin_sub_sq_eq_pinv B_p b_tilde y_reg
  have hproj : (1 - B_p * B_p.pinv).toEuclideanLin b_tilde =
      b_tilde - B_p.toEuclideanLin (secantUnregIterate B_p b_tilde y₀ α₀ η ε (k + 1)) := by
    rw [secantUnregIterate_succ_eq_pinv hunit, map_sub, LinearMap.sub_apply,
      toEuclideanLin_one_apply, toEuclideanLin_mul_apply]
  have hdiff : ‖B_p.toEuclideanLin (y_reg - B_p.pinv.toEuclideanLin b_tilde)‖ =
      ‖B_p.toEuclideanLin
        (secantUnregIterate B_p b_tilde y₀ α₀ η ε (k + 1) - y_reg)‖ := by
    rw [secantUnregIterate_succ_eq_pinv hunit, map_sub, map_sub, norm_sub_rev]
  rw [secantPhi_def, secantGamma_def, norm_sub_rev b_tilde]
  change ‖B_p.toEuclideanLin y_reg - b_tilde‖ ^ 2 = _
  rw [hpyth, hproj, hdiff, add_comm]

/-- When `B_pᵀ * B_p` is invertible, `secantGamma ... k ≤ secantPhi ... k` for every `k : ℕ`. -/
theorem secantGamma_le_secantPhi {q p : ℕ} {B_p : Matrix (Fin q) (Fin p) ℝ}
    (hunit : IsUnit (B_pᵀ * B_p)) (b_tilde : EuclideanSpace ℝ (Fin q))
    (y₀ : EuclideanSpace ℝ (Fin p)) (α₀ η ε : ℝ) (k : ℕ) :
    secantGamma B_p b_tilde y₀ α₀ η ε k ≤ secantPhi B_p b_tilde y₀ α₀ η ε k := by
  rcases k with _ | k
  · simp
  · exact secantGamma_succ_le hunit b_tilde y₀ α₀ η ε k _

/-- When `B_pᵀ * B_p` is invertible and `y_α^{(k+1)} ≠ B_p.pinv b_tilde`, we have the strict
inequality `secantGamma ... (k + 1) < secantPhi ... (k + 1)`. -/
theorem secantGamma_lt_secantPhi_of_ne {q p : ℕ} {B_p : Matrix (Fin q) (Fin p) ℝ}
    (hunit : IsUnit (B_pᵀ * B_p)) {b_tilde : EuclideanSpace ℝ (Fin q)}
    {y₀ : EuclideanSpace ℝ (Fin p)} {α₀ η ε : ℝ} {k : ℕ}
    (hne : secantRegIterate B_p b_tilde y₀ α₀ η ε (k + 1) ≠ B_p.pinv.toEuclideanLin b_tilde) :
    secantGamma B_p b_tilde y₀ α₀ η ε (k + 1) < secantPhi B_p b_tilde y₀ α₀ η ε (k + 1) := by
  have hgram : IsUnit (B_pᴴ * B_p) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hunit
  have hinj_lin : Function.Injective B_p.toEuclideanLin :=
    toEuclideanLin_injective_of_mulVec_injective
      ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective B_p).mp hgram)
  have hdiff_ne : secantUnregIterate B_p b_tilde y₀ α₀ η ε (k + 1) -
      secantRegIterate B_p b_tilde y₀ α₀ η ε (k + 1) ≠ 0 := by
    rw [secantUnregIterate_succ_eq_pinv hunit]
    exact sub_ne_zero.mpr hne.symm
  have hBdiff_ne : B_p.toEuclideanLin
      (secantUnregIterate B_p b_tilde y₀ α₀ η ε (k + 1) -
        secantRegIterate B_p b_tilde y₀ α₀ η ε (k + 1)) ≠ 0 := fun h0 ↦
    hdiff_ne (hinj_lin (h0.trans (map_zero B_p.toEuclideanLin).symm))
  have hsq_pos : 0 < ‖B_p.toEuclideanLin
      (secantUnregIterate B_p b_tilde y₀ α₀ η ε (k + 1) -
        secantRegIterate B_p b_tilde y₀ α₀ η ε (k + 1))‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hBdiff_ne)
  have hpyth := secantPhi_sq_eq_secantGamma_sq_add hunit b_tilde y₀ α₀ η ε k
  exact (sq_lt_sq₀ (secantGamma_nonneg _ _ _ _ _ _ _)
    (secantPhi_nonneg _ _ _ _ _ _ _)).mp (by linarith)

/-- **Exact error contraction identity for an iterated Tikhonov step**: for any matrix `B_p` and
nonzero parameter `α ≠ 0`, letting `y_* = B_p.pinv.toEuclideanLin b_tilde`,
`y_* - iteratedTikhonovStep B_p b_tilde α y = α ^ 2 • (B_pᵀ * B_p + α ^ 2 • 1)⁻¹ (y_* - y)`. -/
theorem pinv_sub_iteratedTikhonovStep {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) {α : ℝ} (hα : α ≠ 0) (y : EuclideanSpace ℝ (Fin p)) :
    B_p.pinv.toEuclideanLin b_tilde - iteratedTikhonovStep B_p b_tilde α y =
      (α ^ 2) • (B_pᵀ * B_p + (α ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin
        (B_p.pinv.toEuclideanLin b_tilde - y) := by
  let y_star : EuclideanSpace ℝ (Fin p) := B_p.pinv.toEuclideanLin b_tilde
  let M : Matrix (Fin p) (Fin p) ℝ := B_pᵀ * B_p + (α ^ 2) • 1
  have hM : IsUnit M := by
    simpa only [M, Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq]
      using Matrix.isUnit_conjTranspose_mul_self_add_smul_one B_p (sq_pos_of_ne_zero hα)
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hnormal : (B_pᵀ * B_p).toEuclideanLin y_star = B_pᵀ.toEuclideanLin b_tilde := by
    change (B_pᵀ * B_p).toEuclideanLin (B_p.pinv.toEuclideanLin b_tilde) = _
    rw [← toEuclideanLin_mul_apply]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      congrArg (fun M' : Matrix (Fin p) (Fin q) ℝ ↦ M'.toEuclideanLin b_tilde)
        (Matrix.conjTranspose_mul_self_mul_pinv B_p)
  have hstep : iteratedTikhonovStep B_p b_tilde α y =
      y + M⁻¹.toEuclideanLin ((B_pᵀ * B_p).toEuclideanLin (y_star - y)) := by
    rw [iteratedTikhonovStep_def, Matrix.tikhonovMatrix_def,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq]
    change y + (M⁻¹ * B_pᵀ).toEuclideanLin (b_tilde - B_p.toEuclideanLin y) = _
    rw [toEuclideanLin_mul_apply, map_sub, ← toEuclideanLin_mul_apply, ← hnormal, ← map_sub]
  have hMy : M⁻¹.toEuclideanLin (M.toEuclideanLin (y_star - y)) = y_star - y := by
    rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul M hdet, toEuclideanLin_one_apply]
  have hdiff_mat : M - B_pᵀ * B_p = (α ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    simp [M]
  change y_star - iteratedTikhonovStep B_p b_tilde α y = (α ^ 2) • M⁻¹.toEuclideanLin (y_star - y)
  rw [hstep, show y_star - (y + M⁻¹.toEuclideanLin ((B_pᵀ * B_p).toEuclideanLin (y_star - y))) =
      (y_star - y) - M⁻¹.toEuclideanLin ((B_pᵀ * B_p).toEuclideanLin (y_star - y)) by abel]
  nth_rw 1 [← hMy]
  rw [← map_sub, ← LinearMap.sub_apply, ← map_sub, hdiff_mat,
    show ((α ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin (y_star - y) =
      (α ^ 2) • (y_star - y) by ext i; simp [Matrix.toEuclideanLin],
    map_smul]

/-- When `B_pᵀ * B_p` is invertible, the initial vector satisfies
`y₀ ≠ B_p.pinv.toEuclideanLin b_tilde`, and `∀ j ≤ k, secantAlphaSeq B_p b_tilde y₀ α₀ η ε j ≠ 0`,
we have `secantGamma ... (k + 1) < secantPhi ... (k + 1)`. -/
theorem secantGamma_lt_secantPhi_of_ne_pinv {q p : ℕ} {B_p : Matrix (Fin q) (Fin p) ℝ}
    (hunit : IsUnit (B_pᵀ * B_p)) {b_tilde : EuclideanSpace ℝ (Fin q)}
    {y₀ : EuclideanSpace ℝ (Fin p)} (hy₀ : y₀ ≠ B_p.pinv.toEuclideanLin b_tilde)
    {α₀ η ε : ℝ} {k : ℕ}
    (hα : ∀ j ≤ k, secantAlphaSeq B_p b_tilde y₀ α₀ η ε j ≠ 0) :
    secantGamma B_p b_tilde y₀ α₀ η ε (k + 1) < secantPhi B_p b_tilde y₀ α₀ η ε (k + 1) := by
  have hne_rec : ∀ m ≤ k + 1,
      secantRegIterate B_p b_tilde y₀ α₀ η ε m ≠ B_p.pinv.toEuclideanLin b_tilde := by
    intro m hm
    induction m with
    | zero => simpa using hy₀
    | succ m ih =>
      have hm_le : m ≤ k := Nat.lt_succ_iff.mp hm
      have hαm : secantAlphaSeq B_p b_tilde y₀ α₀ η ε m ≠ 0 := hα m hm_le
      have hprev : B_p.pinv.toEuclideanLin b_tilde -
          secantRegIterate B_p b_tilde y₀ α₀ η ε m ≠ 0 :=
        sub_ne_zero.mpr (ih (Nat.le_of_lt hm)).symm
      let M : Matrix (Fin p) (Fin p) ℝ :=
        B_pᵀ * B_p + (secantAlphaSeq B_p b_tilde y₀ α₀ η ε m ^ 2) • 1
      have hM : IsUnit M := by
        simpa only [M, Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
          id_eq] using Matrix.isUnit_conjTranspose_mul_self_add_smul_one B_p (sq_pos_of_ne_zero hαm)
      have hcontr := pinv_sub_iteratedTikhonovStep B_p b_tilde hαm
        (secantRegIterate B_p b_tilde y₀ α₀ η ε m)
      have hnext_sub : B_p.pinv.toEuclideanLin b_tilde -
          secantRegIterate B_p b_tilde y₀ α₀ η ε (m + 1) ≠ 0 := by
        rw [secantRegIterate_succ, hcontr]
        refine smul_ne_zero (pow_ne_zero 2 hαm) ?_
        intro h0
        exact hprev ((inv_toEuclideanLin_injective hM)
          (h0.trans (map_zero M⁻¹.toEuclideanLin).symm))
      exact (sub_ne_zero.mp hnext_sub).symm
  exact secantGamma_lt_secantPhi_of_ne hunit (hne_rec (k + 1) le_rfl)

/-- **Strict positivity of the secant denominator `φ^{(k+1)} - γ^{(k+1)}` under GKB**:
given `IsGKBDecomp A b U_p V_p B_p` with `B_p 0 ⟨0, hGKB.pos⟩ ≠ 0`, `y₀ = 0`, and
`∀ j ≤ k, secantAlphaSeq ... j ≠ 0`, we have `secantGamma ... (k + 1) < secantPhi ... (k + 1)`. -/
theorem secantGamma_lt_secantPhi_of_isGKBDecomp {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ}
    {V_p : Matrix (Fin n) (Fin p) ℝ} {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ}
    (hGKB : IsGKBDecomp A b U_p V_p B_p) (hB00 : B_p 0 ⟨0, hGKB.pos⟩ ≠ 0)
    {α₀ η ε : ℝ} {k : ℕ}
    (hα : ∀ j ≤ k, secantAlphaSeq B_p (projectedRhs U_p b) 0 α₀ η ε j ≠ 0) :
    secantGamma B_p (projectedRhs U_p b) 0 α₀ η ε (k + 1) <
      secantPhi B_p (projectedRhs U_p b) 0 α₀ η ε (k + 1) := by
  have hunit : IsUnit (B_pᵀ * B_p) := hGKB.posDef_transpose_B_mul_self.isUnit
  have hpinv_ne : (0 : EuclideanSpace ℝ (Fin p)) ≠
      B_p.pinv.toEuclideanLin (projectedRhs U_p b) := by
    intro h0
    have hBt_eq : B_pᵀ.toEuclideanLin (projectedRhs U_p b) = 0 := by
      have hmat : (B_pᵀ * B_p).toEuclideanLin (B_p.pinv.toEuclideanLin (projectedRhs U_p b)) =
          B_pᵀ.toEuclideanLin (projectedRhs U_p b) := by
        rw [← toEuclideanLin_mul_apply]
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          congrArg (fun M' : Matrix (Fin p) (Fin (p + 1)) ℝ ↦
            M'.toEuclideanLin (projectedRhs U_p b)) (Matrix.conjTranspose_mul_self_mul_pinv B_p)
      rw [← hmat, ← h0, map_zero]
    have hcoord : (B_pᵀ.toEuclideanLin (projectedRhs U_p b)) ⟨0, hGKB.pos⟩ =
        ‖b‖ * B_p 0 ⟨0, hGKB.pos⟩ := by
      rw [hGKB.projectedRhs_eq_smul_single, map_smul, toEuclideanLin_single_one]
      simp
    have hzero := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v ⟨0, hGKB.pos⟩) hBt_eq
    rw [hcoord, PiLp.zero_apply] at hzero
    exact mul_ne_zero (norm_ne_zero_iff.mpr hGKB.rhs_ne_zero) hB00 hzero
  exact secantGamma_lt_secantPhi_of_ne_pinv hunit hpinv_ne hα

/-- Nonnegativity of all Algorithm 1 regularization parameters `secantAlphaSeq` when `0 ≤ α₀`. -/
theorem secantAlphaSeq_nonneg {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (y₀ : EuclideanSpace ℝ (Fin p))
    {α₀ : ℝ} (hα₀ : 0 ≤ α₀) (η ε : ℝ) (k : ℕ) :
    0 ≤ secantAlphaSeq B_p b_tilde y₀ α₀ η ε k := by
  induction k with
  | zero => exact hα₀
  | succ k ih => rw [secantAlphaSeq_succ]; exact secantRatio_nonneg _ _ _ _ ih

/-- **Positivity bootstrap for Algorithm 1 under GKB**: if `0 < α₀`, `IsGKBDecomp A b U_p V_p B_p`,
`B_p 0 ⟨0, hGKB.pos⟩ ≠ 0`, and `secantGamma ... (j + 1) ≠ η * ε` for all `j < k`, then
`0 < secantAlphaSeq ... j` for every `j ≤ k` and `secantGamma ... (k + 1) < secantPhi ... (k + 1)`.
-/
theorem secantAlphaSeq_pos_of_isGKBDecomp {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ}
    {V_p : Matrix (Fin n) (Fin p) ℝ} {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ}
    (hGKB : IsGKBDecomp A b U_p V_p B_p) (hB00 : B_p 0 ⟨0, hGKB.pos⟩ ≠ 0)
    {α₀ η ε : ℝ} (hα₀ : 0 < α₀) (k : ℕ)
    (hγ : ∀ j < k, secantGamma B_p (projectedRhs U_p b) 0 α₀ η ε (j + 1) ≠ η * ε) :
    (∀ j ≤ k, 0 < secantAlphaSeq B_p (projectedRhs U_p b) 0 α₀ η ε j) ∧
      secantGamma B_p (projectedRhs U_p b) 0 α₀ η ε (k + 1) <
        secantPhi B_p (projectedRhs U_p b) 0 α₀ η ε (k + 1) := by
  have hpos : ∀ t ≤ k, 0 < secantAlphaSeq B_p (projectedRhs U_p b) 0 α₀ η ε t := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      rcases t with _ | t
      · intro _; exact hα₀
      · intro ht
        have hprev : ∀ j ≤ t, secantAlphaSeq B_p (projectedRhs U_p b) 0 α₀ η ε j ≠ 0 :=
          fun j hj ↦ (ih j (Nat.lt_succ_of_le hj) (hj.trans (Nat.le_of_lt ht))).ne'
        have hlt := secantGamma_lt_secantPhi_of_isGKBDecomp hGKB hB00 hprev
        rw [secantAlphaSeq_succ]
        exact secantRatio_pos (ih t (Nat.lt_succ_self t) (Nat.le_of_lt ht)) hlt.ne' (hγ t ht)
  exact ⟨hpos, secantGamma_lt_secantPhi_of_isGKBDecomp hGKB hB00 fun j hj ↦ (hpos j hj).ne'⟩

/-- **Non-vacuity witness on a genuine `2 × 2` Golub–Kahan decomposition (`p = 1`)**: exhibits
`(A, b, U_p, V_p, B_p)` with `IsGKBDecomp`, `B_p 0 0 ≠ 0`, `α₀ = 1`, `η = 2`, `ε = 1 / 10`, where
`secantAlphaSeq` remains strictly positive and `secantGamma < secantPhi` at step `k = 1`. -/
theorem exists_isGKBDecomp_secantGamma_lt_secantPhi :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (U_p : Matrix (Fin 2) (Fin 2) ℝ) (V_p : Matrix (Fin 2) (Fin 1) ℝ)
      (B_p : Matrix (Fin 2) (Fin 1) ℝ) (α₀ η ε : ℝ),
      IsGKBDecomp A b U_p V_p B_p ∧ B_p 0 0 ≠ 0 ∧ 0 < α₀ ∧ 1 < η ∧ 0 < ε ∧
        0 < secantAlphaSeq B_p (projectedRhs U_p b) 0 α₀ η ε 1 ∧
        secantGamma B_p (projectedRhs U_p b) 0 α₀ η ε 1 <
          secantPhi B_p (projectedRhs U_p b) 0 α₀ η ε 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 0], ![4, 1]]
  let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let U_p : Matrix (Fin 2) (Fin 2) ℝ := 1
  let V_p : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let B_p : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![3], ![4]]
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [b] at this
  have hbnorm : ‖b‖ = 1 := by simp [b, PiLp.norm_single]
  have hGKB : IsGKBDecomp A b U_p V_p B_p := by
    rw [isGKBDecomp_iff]
    refine ⟨by decide, hb_ne, by simp [U_p],
      by ext i j; fin_cases i; fin_cases j; simp [V_p, Matrix.mul_apply],
      by ext i; fin_cases i <;> simp [U_p, b, hbnorm],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij,
      fun j ↦ by fin_cases j; simp [B_p], ?_, ?_⟩
    · ext i j; fin_cases j; fin_cases i <;>
        simp [A, U_p, V_p, B_p, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases j; fin_cases i <;>
        simp [A, U_p, V_p, B_p, Matrix.mul_apply, Fin.castSucc_zero, id_eq, Matrix.one_apply]
  have hB00 : B_p 0 0 ≠ 0 := by norm_num [B_p]
  have hlt := secantGamma_lt_secantPhi_of_isGKBDecomp hGKB hB00 (α₀ := 1) (η := 2) (ε := 1 / 10)
    (k := 0) (fun j hj ↦ by rw [Nat.le_zero.mp hj, secantAlphaSeq_zero]; exact one_ne_zero)
  have hBtB : B_pᵀ * B_p = Matrix.of ![![(25 : ℝ)]] := by
    ext i j; fin_cases i; fin_cases j
    simp [B_p, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hinv : (B_pᵀ * B_p)⁻¹ = Matrix.of ![![(1 / 25 : ℝ)]] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hBtB]
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hgam_eq : secantGamma B_p (projectedRhs U_p b) 0 1 2 (1 / 10) 1 = 4 / 5 := by
    have hbt : projectedRhs U_p b = b := by
      rw [hGKB.projectedRhs_eq_smul_single, hbnorm, one_smul]
    rw [secantGamma_succ, secantUnregIterate_zero, unregProjStep_def, map_zero, sub_zero,
      zero_add, hinv, hbt]
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, b, PiLp.single_apply, B_p]
    norm_num
  have hgam_ne : secantGamma B_p (projectedRhs U_p b) 0 1 2 (1 / 10) 1 ≠ 2 * (1 / 10) := by
    rw [hgam_eq]; norm_num
  refine ⟨A, b, U_p, V_p, B_p, 1, 2, 1 / 10, hGKB, hB00, one_pos, one_lt_two, by norm_num, ?_, hlt⟩
  rw [secantAlphaSeq_succ, secantAlphaSeq_zero]
  exact secantRatio_pos one_pos hlt.ne' hgam_ne

end SecantAlgorithm

/-! ### 4. Orthogonality-Loss Residual Sensitivity Bound (Section 5.3 *Gauss* analysis) -/

section OrthogonalitySensitivity

/-- **Residual-norm sensitivity to loss of basis orthogonality and GKB residual defects
(Section 5.3 *Gauss* analysis)**: for arbitrary matrices `A`, `U_p`, `V_p`, `B_p` and vectors
`b`, `b_tilde`, `y`, letting `r_proj = b_tilde - B_p y`, `e_b = U_p b_tilde - b`, and
`e_A = (A * V_p - U_p * B_p) y`, the discrepancy between the full residual norm `‖b - A (V_p y)‖`
and the projected residual norm `‖r_proj‖` satisfies
`|‖b - A (V_p y)‖ - ‖r_proj‖| ≤ ‖e_b‖ + ‖e_A‖ + |‖U_p r_proj‖ - ‖r_proj‖|`. -/
theorem abs_norm_sub_toEuclideanLin_sub_norm_projected_le {m n q p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (U_p : Matrix (Fin m) (Fin q) ℝ) (V_p : Matrix (Fin n) (Fin p) ℝ)
    (B_p : Matrix (Fin q) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q))
    (y : EuclideanSpace ℝ (Fin p)) :
    let r_proj := b_tilde - B_p.toEuclideanLin y
    let e_b := U_p.toEuclideanLin b_tilde - b
    let e_A := (A * V_p - U_p * B_p).toEuclideanLin y
    |‖b - A.toEuclideanLin (V_p.toEuclideanLin y)‖ - ‖r_proj‖| ≤
      ‖e_b‖ + ‖e_A‖ + |‖U_p.toEuclideanLin r_proj‖ - ‖r_proj‖| := by
  intro r_proj e_b e_A
  have hdiff : U_p.toEuclideanLin r_proj - (b - A.toEuclideanLin (V_p.toEuclideanLin y)) =
      e_b + e_A := by
    dsimp only [r_proj, e_b, e_A]
    rw [map_sub, map_sub, LinearMap.sub_apply, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
    abel
  have h1 : |‖b - A.toEuclideanLin (V_p.toEuclideanLin y)‖ - ‖U_p.toEuclideanLin r_proj‖| ≤
      ‖e_b‖ + ‖e_A‖ := by
    calc |‖b - A.toEuclideanLin (V_p.toEuclideanLin y)‖ - ‖U_p.toEuclideanLin r_proj‖|
        ≤ ‖(b - A.toEuclideanLin (V_p.toEuclideanLin y)) - U_p.toEuclideanLin r_proj‖ :=
          abs_norm_sub_norm_le _ _
      _ = ‖U_p.toEuclideanLin r_proj - (b - A.toEuclideanLin (V_p.toEuclideanLin y))‖ :=
          norm_sub_rev _ _
      _ = ‖e_b + e_A‖ := by rw [hdiff]
      _ ≤ ‖e_b‖ + ‖e_A‖ := norm_add_le _ _
  calc |‖b - A.toEuclideanLin (V_p.toEuclideanLin y)‖ - ‖r_proj‖|
      ≤ |‖b - A.toEuclideanLin (V_p.toEuclideanLin y)‖ - ‖U_p.toEuclideanLin r_proj‖| +
          |‖U_p.toEuclideanLin r_proj‖ - ‖r_proj‖| :=
        abs_sub_le _ _ _
    _ ≤ (‖e_b‖ + ‖e_A‖) + |‖U_p.toEuclideanLin r_proj‖ - ‖r_proj‖| := add_le_add h1 le_rfl

/-- **Gram-defect squared-norm bound**: for any matrix `U_p : Matrix (Fin m) (Fin q) ℝ` and vector
`r : EuclideanSpace ℝ (Fin q)`,
`|‖U_p r‖ ^ 2 - ‖r‖ ^ 2| ≤ ‖(U_pᵀ * U_p - 1) r‖ * ‖r‖`. -/
theorem abs_norm_toEuclideanLin_sq_sub_norm_sq_le {m q : ℕ}
    (U_p : Matrix (Fin m) (Fin q) ℝ) (r : EuclideanSpace ℝ (Fin q)) :
    |‖U_p.toEuclideanLin r‖ ^ 2 - ‖r‖ ^ 2| ≤ ‖(U_pᵀ * U_p - 1).toEuclideanLin r‖ * ‖r‖ := by
  have hquad : ‖U_p.toEuclideanLin r‖ ^ 2 = ⟪r, (U_pᵀ * U_p).toEuclideanLin r⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    simpa only [toEuclideanLin_one_apply, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_one] using Matrix.inner_toEuclideanLin_toEuclideanLin U_p 1 r
  have hid : ‖U_p.toEuclideanLin r‖ ^ 2 - ‖r‖ ^ 2 =
      ⟪r, (U_pᵀ * U_p - 1).toEuclideanLin r⟫_ℝ := by
    rw [hquad, ← real_inner_self_eq_norm_sq, map_sub, LinearMap.sub_apply,
      toEuclideanLin_one_apply, inner_sub_right]
  rw [hid]
  exact (abs_real_inner_le_norm r _).trans_eq (mul_comm _ _)

/-- **Gram-defect linear-norm bound**: for any `U_p : Matrix (Fin m) (Fin q) ℝ` and
`r : EuclideanSpace ℝ (Fin q)`, `|‖U_p r‖ - ‖r‖| ≤ ‖(U_pᵀ * U_p - 1) r‖`. -/
theorem abs_norm_toEuclideanLin_sub_norm_le {m q : ℕ}
    (U_p : Matrix (Fin m) (Fin q) ℝ) (r : EuclideanSpace ℝ (Fin q)) :
    |‖U_p.toEuclideanLin r‖ - ‖r‖| ≤ ‖(U_pᵀ * U_p - 1).toEuclideanLin r‖ := by
  by_cases hr : r = 0
  · simp [hr]
  · have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
    have hsum_pos : 0 < ‖U_p.toEuclideanLin r‖ + ‖r‖ :=
      add_pos_of_nonneg_of_pos (norm_nonneg _) hr_pos
    have hsq := abs_norm_toEuclideanLin_sq_sub_norm_sq_le U_p r
    have hfac : |‖U_p.toEuclideanLin r‖ ^ 2 - ‖r‖ ^ 2| =
        |‖U_p.toEuclideanLin r‖ - ‖r‖| * (‖U_p.toEuclideanLin r‖ + ‖r‖) := by
      rw [sq_sub_sq, abs_mul, abs_of_pos hsum_pos, mul_comm]
    rw [hfac] at hsq
    have hle : |‖U_p.toEuclideanLin r‖ - ‖r‖| * (‖U_p.toEuclideanLin r‖ + ‖r‖) ≤
        ‖(U_pᵀ * U_p - 1).toEuclideanLin r‖ * (‖U_p.toEuclideanLin r‖ + ‖r‖) :=
      hsq.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _))
    exact le_of_mul_le_mul_right hle hsum_pos

/-- **Combined residual sensitivity bound in terms of the Gram orthogonality defect
`U_pᵀ * U_p - 1`**:
`|‖b - A (V_p y)‖ - ‖r_proj‖| ≤ ‖e_b‖ + ‖e_A‖ + ‖(U_pᵀ * U_p - 1) r_proj‖`. -/
theorem abs_norm_sub_toEuclideanLin_sub_norm_projected_le_gram {m n q p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (U_p : Matrix (Fin m) (Fin q) ℝ) (V_p : Matrix (Fin n) (Fin p) ℝ)
    (B_p : Matrix (Fin q) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q))
    (y : EuclideanSpace ℝ (Fin p)) :
    let r_proj := b_tilde - B_p.toEuclideanLin y
    let e_b := U_p.toEuclideanLin b_tilde - b
    let e_A := (A * V_p - U_p * B_p).toEuclideanLin y
    |‖b - A.toEuclideanLin (V_p.toEuclideanLin y)‖ - ‖r_proj‖| ≤
      ‖e_b‖ + ‖e_A‖ + ‖(U_pᵀ * U_p - 1).toEuclideanLin r_proj‖ := by
  intro r_proj e_b e_A
  exact (abs_norm_sub_toEuclideanLin_sub_norm_projected_le A b U_p V_p B_p b_tilde y).trans
    (add_le_add le_rfl (abs_norm_toEuclideanLin_sub_norm_le U_p r_proj))

open scoped Matrix.Norms.L2Operator in
/-- **Spectral-norm orthogonality-loss sensitivity bound**:
`|‖b - A (V_p y)‖ - ‖r_proj‖| ≤ ‖e_b‖ + ‖e_A‖ + ‖U_pᵀ * U_p - 1‖ * ‖r_proj‖` in the
Euclidean operator norm (`Matrix.Norms.L2Operator`). -/
theorem abs_norm_sub_toEuclideanLin_sub_norm_projected_le_l2OpNorm {m n q p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (U_p : Matrix (Fin m) (Fin q) ℝ) (V_p : Matrix (Fin n) (Fin p) ℝ)
    (B_p : Matrix (Fin q) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q))
    (y : EuclideanSpace ℝ (Fin p)) :
    let r_proj := b_tilde - B_p.toEuclideanLin y
    let e_b := U_p.toEuclideanLin b_tilde - b
    let e_A := (A * V_p - U_p * B_p).toEuclideanLin y
    |‖b - A.toEuclideanLin (V_p.toEuclideanLin y)‖ - ‖r_proj‖| ≤
      ‖e_b‖ + ‖e_A‖ + ‖U_pᵀ * U_p - 1‖ * ‖r_proj‖ := by
  intro r_proj e_b e_A
  exact (abs_norm_sub_toEuclideanLin_sub_norm_projected_le_gram A b U_p V_p B_p b_tilde y).trans
    (add_le_add le_rfl ((U_pᵀ * U_p - 1).l2_opNorm_mulVec r_proj))

end OrthogonalitySensitivity

end Papers.arxiv_2512_00669
