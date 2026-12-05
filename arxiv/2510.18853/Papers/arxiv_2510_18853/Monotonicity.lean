module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Malena Sabaté Landman, "Flexible inner-product free Krylov methods for inverse problems",
arXiv:2510.18853 (v1), https://arxiv.org/abs/2510.18853v1. Original paper copyright (c) 2025 the
author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2510_18853.FlexibleGeneralizedHessenberg
public import Papers.arxiv_2510_18853.FlexibleHessenberg
public import Papers.arxiv_2510_18853.SpectralConditioning
public import Papers.arxiv_2510_18853.VariationalMajorant

/-!
# Sufficient Conditions for Objective Monotonicity in Flexible and Sketched Krylov Methods

Formalization of Section 4 of Malena Sabaté Landman,
*"Flexible inner-product free Krylov methods for inverse problems"* (`arXiv:2510.18853v1`),
establishing sufficient relative-decrease conditions guaranteeing objective monotonicity for
FCMRH, FLSLU, H-FCMRH, H-FLSLU, IRW-FCMRH, IRW-FLSLU, and their sketch-and-solve counterparts.

## Main declarations

- **General ratio-decrease monotonicity (`\label{lemma1}`, Lemma 1)**:
  `monotone_of_two_sided_bound`, `monotone_of_two_sided_bound_zero`,
  `monotone_of_isLeast_subspace_two_sided_bound`.
- **Projected QMR and IRW equivalences (`\eqref{eq:H_projection_approx}`,
  `\eqref{eq:IRW_H_projection_approx}`)**: `pinv_toEuclideanLin_mul_sub_eq_of_factorization`,
  `pinv_toEuclideanLin_lu_mul_eq_of_factorization`.
- **FCMRH and FLSLU residual monotonicity (`\label{prop1}`, Proposition 1)**:
  `qmr_residual_two_sided_bound`, `residual_monotone_of_factorization`,
  `fcmrh_residual_monotone`, `flslu_residual_monotone`.
- **Sketched S&S-FCMRH and S&S-FLSLU residual monotonicity (Corollary 1)**:
  `sketched_residual_monotone`, `sketched_residual_monotone_subspace`.
- **Hybrid H-FCMRH and H-FLSLU Tikhonov monotonicity (`\label{prop2}`, Proposition 2)**:
  `hybrid_tikhonov_two_sided_bound`, `hybrid_tikhonov_monotone_of_factorization`,
  `hfcmrh_tikhonov_monotone`, `hflslu_tikhonov_monotone`.
- **Sketched hybrid S&S-H-FCMRH and S&S-H-FLSLU monotonicity (Corollary 2, repaired)**:
  `sketched_hybrid_tikhonov_monotone`, `sketched_hybrid_tikhonov_monotone_subspace`.
- **Iteratively-reweighted IRW-FCMRH and IRW-FLSLU monotonicity (`\label{prop3}`, Proposition 3,
  repaired)**: `irw_two_sided_bound`, `irw_variational_monotone_of_factorization`,
  `irw_fcmrh_variational_monotone`, `irw_flslu_variational_monotone`,
  `irw_variational_monotone_shifted`.
- **Sketched IRW S&S-IRW-FCMRH and S&S-IRW-FLSLU monotonicity (Corollary 3, repaired)**:
  `sketched_irw_variational_monotone`, `sketched_irw_variational_monotone_subspace`.
- **End-to-end concrete monotonicity witness**: `exists_irw_fcmrh_descent_witness_fin_two`.

## Source correspondence

- `main.tex`:
  - Section 4, Lemma 1: `monotone_of_two_sided_bound`,
    `monotone_of_isLeast_subspace_two_sided_bound`.
  - Section 4, Proposition 1: `residual_monotone_of_factorization`,
    `fcmrh_residual_monotone`, `flslu_residual_monotone`.
  - Section 4, Corollary 1 (lines 353–358): `sketched_residual_monotone`,
    `sketched_residual_monotone_subspace`.
  - Section 4, Proposition 2: `hybrid_tikhonov_monotone_of_factorization`,
    `hfcmrh_tikhonov_monotone`, `hflslu_tikhonov_monotone`.
  - Section 4, Corollary 2 (lines 382–387, repaired): `sketched_hybrid_tikhonov_monotone`,
    `sketched_hybrid_tikhonov_monotone_subspace`.
  - Section 4, Proposition 3 (`\label{prop3}`, lines 392–397, repaired):
    `irw_variational_monotone_of_factorization`, `irw_fcmrh_variational_monotone`,
    `irw_flslu_variational_monotone`, `irw_variational_monotone_shifted`.
  - Section 4, Corollary 3 (lines 421–426, repaired): `sketched_irw_variational_monotone`,
    `sketched_irw_variational_monotone_subspace`.

## Formalization notes

- For Corollary 2, Proposition 3, and Corollary 3, this module formalizes the mathematically sharp
  repaired bounds (using scale-aware thresholds `max(σ₁², 1) / min(σ_min⁺², 1) - 1` when the
  regularization term is unsketched, left LU factor `(L_k^{LU})^†`, unshifted surrogate `qHat_k⁰`,
  and `√λ`-weighted coupled subspace range `[[A Z_k, b]; [√λ W_k L Z_k, 0]]`); see
  `Papers/arxiv_2510_18853/README.md` (`## Formalization Notes`) and
  `Papers/arxiv_2510_18853/Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_2510_18853

open Matrix
open scoped Matrix InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Lemma 1: Ratio-decrease monotonicity under two-sided functional sandwich -/

section Lemma1

/-- **Lemma 1 (`\label{lemma1}`, lines 309–317)**: if `h` and `hHat` satisfy the two-sided bound
`k₂ * h x ≤ hHat x ≤ k₁ * h x` with `0 < k₂` and `0 < k₁`, `0 < hHat xCurr`, and the relative
decrease `(hHat xPrev - hHat xCurr) / hHat xCurr` is at least `(k₁ - k₂) / k₂`, then
`h xCurr ≤ h xPrev`. -/
theorem monotone_of_two_sided_bound {α : Type*} (h hHat : α → ℝ) {k₁ k₂ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) {xPrev xCurr : α}
    (hlo_curr : k₂ * h xCurr ≤ hHat xCurr) (hhi_prev : hHat xPrev ≤ k₁ * h xPrev)
    (hHat_pos : 0 < hHat xCurr)
    (hrel : (k₁ - k₂) / k₂ ≤ (hHat xPrev - hHat xCurr) / hHat xCurr) :
    h xCurr ≤ h xPrev := by
  have hcross : (k₁ - k₂) * hHat xCurr ≤ (hHat xPrev - hHat xCurr) * k₂ := by
    have hmul := mul_le_mul_of_nonneg_right hrel (mul_pos hk₂ hHat_pos).le
    have hne_k₂ : k₂ ≠ 0 := hk₂.ne'
    have hne_h : hHat xCurr ≠ 0 := hHat_pos.ne'
    calc (k₁ - k₂) * hHat xCurr
        = ((k₁ - k₂) / k₂) * (k₂ * hHat xCurr) := by field_simp [hne_k₂]
      _ ≤ ((hHat xPrev - hHat xCurr) / hHat xCurr) * (k₂ * hHat xCurr) := hmul
      _ = (hHat xPrev - hHat xCurr) * k₂ := by field_simp [hne_h]
  have hmid : k₁ * hHat xCurr ≤ k₂ * hHat xPrev := by linarith
  have hscaled : (k₁ * k₂) * h xCurr ≤ (k₁ * k₂) * h xPrev := by
    calc (k₁ * k₂) * h xCurr = k₁ * (k₂ * h xCurr) := by ring
      _ ≤ k₁ * hHat xCurr := mul_le_mul_of_nonneg_left hlo_curr hk₁.le
      _ ≤ k₂ * hHat xPrev := hmid
      _ ≤ k₂ * (k₁ * h xPrev) := mul_le_mul_of_nonneg_left hhi_prev hk₂.le
      _ = (k₁ * k₂) * h xPrev := by ring
  exact le_of_mul_le_mul_left hscaled (mul_pos hk₁ hk₂)

/-- Zero-surrogate boundary case of Lemma 1: if `hHat xCurr = 0` and `hHat xCurr ≤ hHat xPrev`,
then `h xCurr ≤ 0 ≤ h xPrev`. -/
theorem monotone_of_two_sided_bound_zero {α : Type*} (h hHat : α → ℝ) {k₁ k₂ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) {xPrev xCurr : α}
    (hlo_curr : k₂ * h xCurr ≤ hHat xCurr) (hhi_prev : hHat xPrev ≤ k₁ * h xPrev)
    (hHat_zero : hHat xCurr = 0) (hdec : hHat xCurr ≤ hHat xPrev) :
    h xCurr ≤ h xPrev := by
  have hc : h xCurr ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hk₂
  have hp : 0 ≤ h xPrev := nonneg_of_mul_nonneg_right (by linarith) hk₁
  linarith

/-- Nested subspace minimization form of Lemma 1: when `xPrev ∈ SPrev`,
`SPrev ⊆ SCurr`, and `xCurr` minimizes `hHat` on `SCurr` (`IsLeast (hHat '' SCurr) (hHat xCurr)`),
the surrogate decrease `hHat xCurr ≤ hHat xPrev` holds automatically, and the relative-decrease
criterion implies `h xCurr ≤ h xPrev`. -/
theorem monotone_of_isLeast_subspace_two_sided_bound {α : Type*} (h hHat : α → ℝ)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) {SPrev SCurr : Set α}
    (hsub : SPrev ⊆ SCurr) {xPrev xCurr : α} (hxPrev : xPrev ∈ SPrev)
    (hmin : IsLeast (hHat '' SCurr) (hHat xCurr))
    (hlo_curr : k₂ * h xCurr ≤ hHat xCurr) (hhi_prev : hHat xPrev ≤ k₁ * h xPrev)
    (hHat_pos : 0 < hHat xCurr)
    (hrel : (k₁ - k₂) / k₂ ≤ (hHat xPrev - hHat xCurr) / hHat xCurr) :
    hHat xCurr ≤ hHat xPrev ∧ h xCurr ≤ h xPrev :=
  ⟨hmin.2 ⟨xPrev, hsub hxPrev, rfl⟩,
    monotone_of_two_sided_bound h hHat hk₁ hk₂ hlo_curr hhi_prev hHat_pos hrel⟩

end Lemma1

/-! ### 2. Projected QMR and IRW equivalences (`\eqref{eq:H_projection_approx}`,
`\eqref{eq:IRW_H_projection_approx}`) -/

section ProjectedEquivalence

private lemma toEuclideanLin_mul_apply' {m k n : Type*} [Fintype k] [Fintype n]
    [DecidableEq k] [DecidableEq n] (A : Matrix m k ℝ) (B : Matrix k n ℝ)
    (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [toEuclideanLin, toLpLin_mul_same]

/-- **Projected QMR residual identity (`\eqref{eq:H_projection_approx}`)**: whenever
`A * Z = U * H`, `b = β • U e₀`, and `U.mulVec` is injective, evaluating the pseudoinverse QMR
objective on `x = Z y` recovers the small `(k + 1) × k` Hessenberg residual
`U.pinv (A (Z y) - b) = H y - β e₀`. -/
theorem pinv_toEuclideanLin_mul_sub_eq_of_factorization {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ)
    (U : Matrix (Fin m) (Fin (k + 1)) ℝ) (H : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β : ℝ)
    (hAZ : A * Z = U * H)
    (hb : b = β • U.toEuclideanLin (WithLp.toLp 2 (Pi.single 0 1)))
    (hUinj : Function.Injective U.mulVec) (y : EuclideanSpace ℝ (Fin k)) :
    U.pinv.toEuclideanLin (A.toEuclideanLin (Z.toEuclideanLin y) - b) =
      H.toEuclideanLin y - β • WithLp.toLp 2 (Pi.single 0 1) := by
  have hres : A.toEuclideanLin (Z.toEuclideanLin y) - b =
      U.toEuclideanLin (H.toEuclideanLin y - β • WithLp.toLp 2 (Pi.single 0 1)) := by
    rw [← toEuclideanLin_mul_apply', hAZ, toEuclideanLin_mul_apply', hb, map_sub, map_smul]
  rw [hres, pinv_toEuclideanLin_self_of_mulVec_injective hUinj]

/-- **Projected IRW LU identity (`\eqref{eq:IRW_H_projection_approx}`)**: whenever
`L_lu * U_lu = M * Z` and `L_lu.mulVec` is injective, evaluating `(L_lu)^†` on `M (Z y)` recovers
`U_lu y`. -/
theorem pinv_toEuclideanLin_lu_mul_eq_of_factorization {d n k : ℕ}
    (M : Matrix (Fin d) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ)
    (L_lu : Matrix (Fin d) (Fin k) ℝ) (U_lu : Matrix (Fin k) (Fin k) ℝ)
    (hLU : L_lu * U_lu = M * Z) (hLinj : Function.Injective L_lu.mulVec)
    (y : EuclideanSpace ℝ (Fin k)) :
    L_lu.pinv.toEuclideanLin (M.toEuclideanLin (Z.toEuclideanLin y)) = U_lu.toEuclideanLin y := by
  rw [← toEuclideanLin_mul_apply', ← toEuclideanLin_mul_apply', Matrix.mul_assoc, ← hLU,
    ← Matrix.mul_assoc, toEuclideanLin_mul_apply', toEuclideanLin_mul_apply',
    pinv_toEuclideanLin_self_of_mulVec_injective hLinj]

end ProjectedEquivalence

/-! ### 3. Proposition 1: FCMRH and FLSLU residual monotonicity -/

section Proposition1

private lemma ne_zero_of_mulVec_injective {m r : ℕ} {M : Matrix (Fin m) (Fin (r + 1)) ℝ}
    (hMinj : Function.Injective M.mulVec) : M ≠ 0 := by
  intro h0
  have h : M *ᵥ (0 : Fin (r + 1) → ℝ) = M *ᵥ Pi.single 0 1 := by
    rw [h0, Matrix.zero_mulVec, Matrix.zero_mulVec]
  have h1 : (0 : Fin (r + 1) → ℝ) = Pi.single 0 1 := hMinj h
  exact absurd (congr_fun h1 0) (by simp)

private lemma residual_mem_range_of_factorization {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ)
    (U : Matrix (Fin m) (Fin (k + 1)) ℝ) (H : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β : ℝ)
    (hAZ : A * Z = U * H)
    (hb : b = β • U.toEuclideanLin (WithLp.toLp 2 (Pi.single 0 1)))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ LinearMap.range Z.toEuclideanLin) :
    A.toEuclideanLin x - b ∈ LinearMap.range U.toEuclideanLin := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨H.toEuclideanLin y - β • WithLp.toLp 2 (Pi.single 0 1), ?_⟩
  rw [map_sub, map_smul, ← toEuclideanLin_mul_apply', ← hAZ, toEuclideanLin_mul_apply', hb]

private lemma flexHessRun_factorization_data {n j k : ℕ} (hjk : j ≤ k) (hkn : k + 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (P : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hstop : (flexHessRun A b.ofLp 0 P k).stopped = false)
    {xPrev : EuclideanSpace ℝ (Fin n)}
    (hxPrev : xPrev ∈ LinearMap.range (flexHessRun A b.ofLp 0 P j).Z.toEuclideanLin) :
    let st := flexHessRun A b.ofLp 0 P k
    A * st.Z = st.V * st.H ∧
      b = st.beta • st.V.toEuclideanLin (WithLp.toLp 2 (Pi.single 0 1)) ∧
      Function.Injective st.V.mulVec ∧
      xPrev ∈ LinearMap.range st.Z.toEuclideanLin := by
  intro st
  obtain ⟨hAZ, _, _, _, hVinj, _, hres, _, _, _, _⟩ :=
    flexHessRun_spec hkn A b.ofLp 0 P hstop
  refine ⟨hAZ, ?_, hVinj, ?_⟩
  · apply WithLp.ofLp_injective 2
    simpa [st, toEuclideanLin, toLpLin_apply] using hres
  · obtain ⟨y, rfl⟩ := hxPrev
    obtain ⟨z, hz⟩ := flexHessRun_range_Z_mono hjk A b.ofLp 0 P ⟨y.ofLp, rfl⟩
    exact ⟨WithLp.toLp 2 z, WithLp.ofLp_injective 2 hz⟩

private lemma flexGenHessRun_factorization_data {m n j k : ℕ} (hjk : j ≤ k)
    (hkm : k + 1 ≤ m) (hkn : k + 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (P : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hstop : (flexGenHessRun A b.ofLp 0 P k).stopped = false)
    {xPrev : EuclideanSpace ℝ (Fin n)}
    (hxPrev : xPrev ∈ LinearMap.range (flexGenHessRun A b.ofLp 0 P j).Z.toEuclideanLin) :
    let st := flexGenHessRun A b.ofLp 0 P k
    A * st.Z = st.U * st.H ∧
      b = st.beta • st.U.toEuclideanLin (WithLp.toLp 2 (Pi.single 0 1)) ∧
      Function.Injective st.U.mulVec ∧
      xPrev ∈ LinearMap.range st.Z.toEuclideanLin := by
  intro st
  obtain ⟨hAZ, _, _, _, _, _, _, hUinj, _, _, _, hres, _, _, _, _, _, _, _⟩ :=
    flexGenHessRun_spec hkm hkn A b.ofLp 0 P hstop
  refine ⟨hAZ, ?_, hUinj, ?_⟩
  · apply WithLp.ofLp_injective 2
    simpa [st, toEuclideanLin, toLpLin_apply] using hres
  · obtain ⟨y, rfl⟩ := hxPrev
    obtain ⟨z, hz⟩ := flexGenHessRun_range_Z_mono hjk A b.ofLp 0 P ⟨y.ofLp, rfl⟩
    exact ⟨WithLp.toLp 2 z, WithLp.ofLp_injective 2 hz⟩

/-- Two-sided residual sandwich for any vector `x` with `A x - b ∈ range U`:
`σ_{k+1}(U^†)² * ‖A x - b‖² ≤ ‖U^† (A x - b)‖² ≤ σ₁(U^†)² * ‖A x - b‖²`. -/
theorem qmr_residual_two_sided_bound {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (U : Matrix (Fin m) (Fin (k + 1)) ℝ) (hUinj : Function.Injective U.mulVec)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : A.toEuclideanLin x - b ∈ LinearMap.range U.toEuclideanLin) :
    (toEuclideanLin U.pinv).singularValues k ^ 2 * ‖A.toEuclideanLin x - b‖ ^ 2 ≤
        ‖U.pinv.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 ∧
      ‖U.pinv.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 ≤
        (toEuclideanLin U.pinv).singularValues 0 ^ 2 * ‖A.toEuclideanLin x - b‖ ^ 2 := by
  rw [singularValues_last_pinv_eq_minPosSingularValue hUinj,
    singularValues_zero_pinv_eq_l2_opNorm]
  exact ⟨sq_minPosSingularValue_pinv_mul_norm_sq_le hx, norm_pinv_toEuclideanLin_sq_le U _⟩

/-- **Proposition 1 (`\label{prop1}`, general factorization form)**: given `A * Z = U * H`,
`b = β • U e₀`, and injective `U.mulVec`, let `qHat x = ‖U^† (A x - b)‖²`. For any
`xPrev, xCurr ∈ range Z` with `0 < qHat xCurr`, if
`(qHat xPrev - qHat xCurr) / qHat xCurr ≥ σ₁(U^†)² / σ_{k+1}(U^†)² - 1`
(equivalently `posCondNumber U.pinv ^ 2 - 1`), then `‖A xCurr - b‖² ≤ ‖A xPrev - b‖²`. -/
theorem residual_monotone_of_factorization {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ)
    (U : Matrix (Fin m) (Fin (k + 1)) ℝ) (H : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β : ℝ)
    (hAZ : A * Z = U * H)
    (hb : b = β • U.toEuclideanLin (WithLp.toLp 2 (Pi.single 0 1)))
    (hUinj : Function.Injective U.mulVec)
    {xPrev xCurr : EuclideanSpace ℝ (Fin n)}
    (hxPrev : xPrev ∈ LinearMap.range Z.toEuclideanLin)
    (hxCurr : xCurr ∈ LinearMap.range Z.toEuclideanLin)
    (hq_pos : 0 < ‖U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2)
    (hrel :
      (toEuclideanLin U.pinv).singularValues 0 ^ 2 /
          (toEuclideanLin U.pinv).singularValues k ^ 2 - 1 ≤
        (‖U.pinv.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 -
            ‖U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2) /
          ‖U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2) :
    ‖A.toEuclideanLin xCurr - b‖ ^ 2 ≤ ‖A.toEuclideanLin xPrev - b‖ ^ 2 := by
  have hU_ne : U ≠ 0 := ne_zero_of_mulVec_injective hUinj
  have hUpinv_ne : U.pinv ≠ 0 := by
    intro h0; have h := mul_pinv_mul_self U; rw [h0, Matrix.mul_zero, Matrix.zero_mul] at h
    exact hU_ne h.symm
  have hk₁ : 0 < (toEuclideanLin U.pinv).singularValues 0 ^ 2 := by
    rw [singularValues_zero_pinv_eq_l2_opNorm]; exact sq_pos_of_pos (norm_pos_iff.mpr hUpinv_ne)
  have hk₂ : 0 < (toEuclideanLin U.pinv).singularValues k ^ 2 := by
    rw [singularValues_last_pinv_eq_minPosSingularValue hUinj]
    exact sq_pos_of_pos (minPosSingularValue_pos_iff.mpr hUpinv_ne)
  have hlo := (qmr_residual_two_sided_bound A b U hUinj
    (residual_mem_range_of_factorization A Z U H b β hAZ hb hxCurr)).1
  have hhi := (qmr_residual_two_sided_bound A b U hUinj
    (residual_mem_range_of_factorization A Z U H b β hAZ hb hxPrev)).2
  have hratio : ((toEuclideanLin U.pinv).singularValues 0 ^ 2 -
      (toEuclideanLin U.pinv).singularValues k ^ 2) /
      (toEuclideanLin U.pinv).singularValues k ^ 2 ≤
      (‖U.pinv.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 -
        ‖U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2) /
        ‖U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 := by
    rwa [div_sub_one hk₂.ne'] at hrel
  exact monotone_of_two_sided_bound (fun x ↦ ‖A.toEuclideanLin x - b‖ ^ 2)
    (fun x ↦ ‖U.pinv.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2) hk₁ hk₂ hlo hhi hq_pos hratio

/-- **Proposition 1 (`\label{prop1}`, FCMRH specialization to Algorithm 1)**: for a sequence of
iterates from `flexHessRun A b.ofLp 0 P` (`k + 1 ≤ n`, `stopped = false`) with
`xPrev ∈ range Z_j` (`j ≤ k`) and `xCurr ∈ range Z_k`, if the relative decrease in
`qHat_k x = ‖V_{k+1}^† (A x - b)‖²` is at least `σ₁(V_{k+1}^†)² / σ_{k+1}(V_{k+1}^†)² - 1`
(equivalently `posCondNumber st.V.pinv ^ 2 - 1`), then `‖A xCurr - b‖² ≤ ‖A xPrev - b‖²`. -/
theorem fcmrh_residual_monotone {n j k : ℕ} (hjk : j ≤ k) (hkn : k + 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (P : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hstop : (flexHessRun A b.ofLp 0 P k).stopped = false)
    {xPrev xCurr : EuclideanSpace ℝ (Fin n)}
    (hxPrev : xPrev ∈ LinearMap.range (flexHessRun A b.ofLp 0 P j).Z.toEuclideanLin)
    (hxCurr : xCurr ∈ LinearMap.range (flexHessRun A b.ofLp 0 P k).Z.toEuclideanLin) :
    let st := flexHessRun A b.ofLp 0 P k
    0 < ‖st.V.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 →
      (toEuclideanLin st.V.pinv).singularValues 0 ^ 2 /
          (toEuclideanLin st.V.pinv).singularValues k ^ 2 - 1 ≤
        (‖st.V.pinv.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 -
            ‖st.V.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2) /
          ‖st.V.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 →
      ‖A.toEuclideanLin xCurr - b‖ ^ 2 ≤ ‖A.toEuclideanLin xPrev - b‖ ^ 2 := by
  intro st hq_pos hrel
  obtain ⟨hAZ, hb, hVinj, hxPrev_k⟩ :=
    flexHessRun_factorization_data hjk hkn A b P hstop hxPrev
  exact residual_monotone_of_factorization A st.Z st.V st.H b st.beta
    hAZ hb hVinj hxPrev_k hxCurr hq_pos hrel

/-- **Proposition 1 (`\label{prop1}`, FLSLU specialization to Algorithm 2)**: for a sequence of
iterates from `flexGenHessRun A b.ofLp 0 P` (`k + 1 ≤ m`, `k + 1 ≤ n`, `stopped = false`) with
`xPrev ∈ range Z_j` (`j ≤ k`) and `xCurr ∈ range Z_k`, if the relative decrease in
`qHat_k x = ‖U_{k+1}^† (A x - b)‖²` is at least `σ₁(U_{k+1}^†)² / σ_{k+1}(U_{k+1}^†)² - 1`
(equivalently `posCondNumber st.U.pinv ^ 2 - 1`), then `‖A xCurr - b‖² ≤ ‖A xPrev - b‖²`. -/
theorem flslu_residual_monotone {m n j k : ℕ} (hjk : j ≤ k) (hkm : k + 1 ≤ m) (hkn : k + 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (P : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hstop : (flexGenHessRun A b.ofLp 0 P k).stopped = false)
    {xPrev xCurr : EuclideanSpace ℝ (Fin n)}
    (hxPrev : xPrev ∈ LinearMap.range (flexGenHessRun A b.ofLp 0 P j).Z.toEuclideanLin)
    (hxCurr : xCurr ∈ LinearMap.range (flexGenHessRun A b.ofLp 0 P k).Z.toEuclideanLin) :
    let st := flexGenHessRun A b.ofLp 0 P k
    0 < ‖st.U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 →
      (toEuclideanLin st.U.pinv).singularValues 0 ^ 2 /
          (toEuclideanLin st.U.pinv).singularValues k ^ 2 - 1 ≤
        (‖st.U.pinv.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 -
            ‖st.U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2) /
          ‖st.U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 →
      ‖A.toEuclideanLin xCurr - b‖ ^ 2 ≤ ‖A.toEuclideanLin xPrev - b‖ ^ 2 := by
  intro st hq_pos hrel
  obtain ⟨hAZ, hb, hUinj, hxPrev_k⟩ :=
    flexGenHessRun_factorization_data hjk hkm hkn A b P hstop hxPrev
  exact residual_monotone_of_factorization A st.Z st.U st.H b st.beta
    hAZ hb hUinj hxPrev_k hxCurr hq_pos hrel

end Proposition1

/-! ### 4. Corollary 1 (lines 353–361): Sketched S&S-FCMRH and S&S-FLSLU residual monotonicity -/

section Corollary1

/-- **Corollary 1 (lines 353–358, subspace-restricted form)**: for S&S-FCMRH or S&S-FLSLU with
sketching matrix `S₁ : Matrix (Fin s) (Fin m) ℝ` and orthonormal basis
`Q : Matrix (Fin m) (Fin r) ℝ` (`0 < r`, `Q.IsUnitaryCols`) spanning a subspace containing both
`A xPrev - b` and `A xCurr - b` (e.g. `range [A Z_k, b]`), if `(S₁ * Q).mulVec` is injective,
`0 < ‖S₁ (A xCurr - b)‖²`, and
`posCondNumber (S₁ * Q) ^ 2 - 1 ≤ (qHat xPrev - qHat xCurr) / qHat xCurr`, then
`‖A xCurr - b‖² ≤ ‖A xPrev - b‖²`. -/
theorem sketched_residual_monotone_subspace {m n r s : ℕ} (hr : 0 < r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (S₁ : Matrix (Fin s) (Fin m) ℝ) {Q : Matrix (Fin m) (Fin r) ℝ} (hQ : Q.IsUnitaryCols)
    (hSQ : Function.Injective (S₁ * Q).mulVec)
    {xPrev xCurr : EuclideanSpace ℝ (Fin n)}
    (hxPrev : A.toEuclideanLin xPrev - b ∈ LinearMap.range Q.toEuclideanLin)
    (hxCurr : A.toEuclideanLin xCurr - b ∈ LinearMap.range Q.toEuclideanLin)
    (hq_pos : 0 < ‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2)
    (hrel : posCondNumber (S₁ * Q) ^ 2 - 1 ≤
      (‖S₁.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 -
          ‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2) /
        ‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2) :
    ‖A.toEuclideanLin xCurr - b‖ ^ 2 ≤ ‖A.toEuclideanLin xPrev - b‖ ^ 2 := by
  have hk₂_pos : 0 < (S₁ * Q).minPosSingularValue ^ 2 :=
    sq_pos_of_pos (minPosSingularValue_mul_pos_of_mulVec_injective hr S₁ hSQ)
  have hSQ_ne : S₁ * Q ≠ 0 := by
    intro h0; rw [h0, minPosSingularValue_zero] at hk₂_pos; norm_num at hk₂_pos
  have hk₁_pos : 0 < ‖S₁ * Q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hSQ_ne)
  have hlo := (sq_minPosSingularValue_mul_norm_sq_le_of_isUnitaryCols hQ S₁ hSQ hxCurr).1
  have hhi := (sq_minPosSingularValue_mul_norm_sq_le_of_isUnitaryCols hQ S₁ hSQ hxPrev).2
  have hratio : (‖S₁ * Q‖ ^ 2 - (S₁ * Q).minPosSingularValue ^ 2) /
      (S₁ * Q).minPosSingularValue ^ 2 ≤
      (‖S₁.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 -
          ‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2) /
        ‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 := by
    rwa [posCondNumber_def, div_pow, div_sub_one hk₂_pos.ne'] at hrel
  exact monotone_of_two_sided_bound (fun x ↦ ‖A.toEuclideanLin x - b‖ ^ 2)
    (fun x ↦ ‖S₁.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2)
    hk₁_pos hk₂_pos hlo hhi hq_pos hratio

/-- **Corollary 1 (lines 353–356, global sketching bound)**: taking `Q = 1` on `Fin m`
(`0 < m`) recovers the global sketching condition
`posCondNumber S₁ ^ 2 - 1 ≤ (qHat xPrev - qHat xCurr) / qHat xCurr` implying
`‖A xCurr - b‖² ≤ ‖A xPrev - b‖²`. -/
theorem sketched_residual_monotone {m n s : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (S₁ : Matrix (Fin s) (Fin m) ℝ) (hS₁ : Function.Injective S₁.mulVec)
    {xPrev xCurr : EuclideanSpace ℝ (Fin n)}
    (hq_pos : 0 < ‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2)
    (hrel : posCondNumber S₁ ^ 2 - 1 ≤
      (‖S₁.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 -
          ‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2) /
        ‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2) :
    ‖A.toEuclideanLin xCurr - b‖ ^ 2 ≤ ‖A.toEuclideanLin xPrev - b‖ ^ 2 := by
  have hQ1 : (1 : Matrix (Fin m) (Fin m) ℝ).IsUnitaryCols := by
    rw [isUnitaryCols_iff, conjTranspose_one, Matrix.mul_one]
  have hSQ1 : S₁ * (1 : Matrix (Fin m) (Fin m) ℝ) = S₁ := Matrix.mul_one S₁
  have hmem (x : EuclideanSpace ℝ (Fin n)) :
      A.toEuclideanLin x - b ∈
        LinearMap.range (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin :=
    ⟨A.toEuclideanLin x - b, by simp [toEuclideanLin]⟩
  exact sketched_residual_monotone_subspace hm A b S₁ hQ1 (by rwa [hSQ1])
    (hmem xPrev) (hmem xCurr) hq_pos (by rwa [hSQ1])

end Corollary1

/-! ### 5. Proposition 2: Hybrid H-FCMRH and H-FLSLU monotonicity -/

section Proposition2

/-- Two-sided Tikhonov sandwich for Proposition 2: for `0 ≤ lam` and
`A x - b ∈ range U`,
`min(σ_{k+1}(U^†)², 1) * t(x) ≤ ‖U^†(A x - b)‖² + lam * ‖x‖² ≤ max(σ₁(U^†)², 1) * t(x)`. -/
theorem hybrid_tikhonov_two_sided_bound {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam)
    (U : Matrix (Fin m) (Fin (k + 1)) ℝ) (hUinj : Function.Injective U.mulVec)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : A.toEuclideanLin x - b ∈ LinearMap.range U.toEuclideanLin) :
    min ((toEuclideanLin U.pinv).singularValues k ^ 2) 1 * A.tikhonovObjective b lam x ≤
        ‖U.pinv.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 + lam * ‖x‖ ^ 2 ∧
      ‖U.pinv.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 + lam * ‖x‖ ^ 2 ≤
        max ((toEuclideanLin U.pinv).singularValues 0 ^ 2) 1 * A.tikhonovObjective b lam x := by
  obtain ⟨hlo_r, hhi_r⟩ := qmr_residual_two_sided_bound A b U hUinj hx
  rw [tikhonovObjective_def]
  have hr_nn : 0 ≤ ‖A.toEuclideanLin x - b‖ ^ 2 := sq_nonneg _
  have hx_nn : 0 ≤ lam * ‖x‖ ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · calc min ((toEuclideanLin U.pinv).singularValues k ^ 2) 1 *
            (‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖x‖ ^ 2)
        = min ((toEuclideanLin U.pinv).singularValues k ^ 2) 1 * ‖A.toEuclideanLin x - b‖ ^ 2 +
            min ((toEuclideanLin U.pinv).singularValues k ^ 2) 1 * (lam * ‖x‖ ^ 2) := by ring
      _ ≤ (toEuclideanLin U.pinv).singularValues k ^ 2 * ‖A.toEuclideanLin x - b‖ ^ 2 +
            1 * (lam * ‖x‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hr_nn)
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hx_nn)
      _ ≤ ‖U.pinv.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 + lam * ‖x‖ ^ 2 := by linarith
  · calc ‖U.pinv.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 + lam * ‖x‖ ^ 2
        ≤ (toEuclideanLin U.pinv).singularValues 0 ^ 2 * ‖A.toEuclideanLin x - b‖ ^ 2 +
            1 * (lam * ‖x‖ ^ 2) := by linarith
      _ ≤ max ((toEuclideanLin U.pinv).singularValues 0 ^ 2) 1 * ‖A.toEuclideanLin x - b‖ ^ 2 +
            max ((toEuclideanLin U.pinv).singularValues 0 ^ 2) 1 * (lam * ‖x‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hr_nn)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hx_nn)
      _ = max ((toEuclideanLin U.pinv).singularValues 0 ^ 2) 1 *
            (‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖x‖ ^ 2) := by ring

/-- **Proposition 2 (`\label{prop2}`, lines 363–370)**: for H-FCMRH or H-FLSLU with fixed `lam ≥ 0`
and `qHat_k x = ‖U_{k+1}^†(A x - b)‖² + lam * ‖x‖²`, if
`max(σ₁(U_{k+1}^†)², 1) / min(σ_{k+1}(U_{k+1}^†)², 1) - 1` is at most
`(qHat_k xPrev - qHat_k xCurr) / qHat_k xCurr`, then
`A.tikhonovObjective b lam xCurr ≤ A.tikhonovObjective b lam xPrev`. -/
theorem hybrid_tikhonov_monotone_of_factorization {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ)
    (U : Matrix (Fin m) (Fin (k + 1)) ℝ) (H : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hAZ : A * Z = U * H)
    (hb : b = β • U.toEuclideanLin (WithLp.toLp 2 (Pi.single 0 1)))
    (hUinj : Function.Injective U.mulVec)
    {xPrev xCurr : EuclideanSpace ℝ (Fin n)}
    (hxPrev : xPrev ∈ LinearMap.range Z.toEuclideanLin)
    (hxCurr : xCurr ∈ LinearMap.range Z.toEuclideanLin)
    (hq_pos : 0 < ‖U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 + lam * ‖xCurr‖ ^ 2)
    (hrel :
      max ((toEuclideanLin U.pinv).singularValues 0 ^ 2) 1 /
          min ((toEuclideanLin U.pinv).singularValues k ^ 2) 1 - 1 ≤
        ((‖U.pinv.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 + lam * ‖xPrev‖ ^ 2) -
            (‖U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 + lam * ‖xCurr‖ ^ 2)) /
          (‖U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 + lam * ‖xCurr‖ ^ 2)) :
    A.tikhonovObjective b lam xCurr ≤ A.tikhonovObjective b lam xPrev := by
  have hU_ne : U ≠ 0 := ne_zero_of_mulVec_injective hUinj
  have hUpinv_ne : U.pinv ≠ 0 := by
    intro h0; have h := mul_pinv_mul_self U; rw [h0, Matrix.mul_zero, Matrix.zero_mul] at h
    exact hU_ne h.symm
  have hs0_pos : 0 < (toEuclideanLin U.pinv).singularValues 0 ^ 2 := by
    rw [singularValues_zero_pinv_eq_l2_opNorm]; exact sq_pos_of_pos (norm_pos_iff.mpr hUpinv_ne)
  have hsk_pos : 0 < (toEuclideanLin U.pinv).singularValues k ^ 2 := by
    rw [singularValues_last_pinv_eq_minPosSingularValue hUinj]
    exact sq_pos_of_pos (minPosSingularValue_pos_iff.mpr hUpinv_ne)
  have hk₁ : 0 < max ((toEuclideanLin U.pinv).singularValues 0 ^ 2) 1 :=
    lt_max_of_lt_left hs0_pos
  have hk₂ : 0 < min ((toEuclideanLin U.pinv).singularValues k ^ 2) 1 :=
    lt_min hsk_pos zero_lt_one
  have hlo := (hybrid_tikhonov_two_sided_bound A b hlam U hUinj
    (residual_mem_range_of_factorization A Z U H b β hAZ hb hxCurr)).1
  have hhi := (hybrid_tikhonov_two_sided_bound A b hlam U hUinj
    (residual_mem_range_of_factorization A Z U H b β hAZ hb hxPrev)).2
  have hratio : (max ((toEuclideanLin U.pinv).singularValues 0 ^ 2) 1 -
      min ((toEuclideanLin U.pinv).singularValues k ^ 2) 1) /
      min ((toEuclideanLin U.pinv).singularValues k ^ 2) 1 ≤
      ((‖U.pinv.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 + lam * ‖xPrev‖ ^ 2) -
          (‖U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 + lam * ‖xCurr‖ ^ 2)) /
        (‖U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 + lam * ‖xCurr‖ ^ 2) := by
    rwa [div_sub_one hk₂.ne'] at hrel
  exact monotone_of_two_sided_bound (A.tikhonovObjective b lam)
    (fun x ↦ ‖U.pinv.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 + lam * ‖x‖ ^ 2)
    hk₁ hk₂ hlo hhi hq_pos hratio

/-- **Proposition 2 (`\label{prop2}`, H-FCMRH specialization to Algorithm 1)**. -/
theorem hfcmrh_tikhonov_monotone {n j k : ℕ} (hjk : j ≤ k) (hkn : k + 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (P : ℕ → Matrix (Fin n) (Fin n) ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hstop : (flexHessRun A b.ofLp 0 P k).stopped = false)
    {xPrev xCurr : EuclideanSpace ℝ (Fin n)}
    (hxPrev : xPrev ∈ LinearMap.range (flexHessRun A b.ofLp 0 P j).Z.toEuclideanLin)
    (hxCurr : xCurr ∈ LinearMap.range (flexHessRun A b.ofLp 0 P k).Z.toEuclideanLin) :
    let st := flexHessRun A b.ofLp 0 P k
    0 < ‖st.V.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 + lam * ‖xCurr‖ ^ 2 →
      max ((toEuclideanLin st.V.pinv).singularValues 0 ^ 2) 1 /
          min ((toEuclideanLin st.V.pinv).singularValues k ^ 2) 1 - 1 ≤
        ((‖st.V.pinv.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 + lam * ‖xPrev‖ ^ 2) -
            (‖st.V.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
              lam * ‖xCurr‖ ^ 2)) /
          (‖st.V.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
            lam * ‖xCurr‖ ^ 2) →
      A.tikhonovObjective b lam xCurr ≤ A.tikhonovObjective b lam xPrev := by
  intro st hq_pos hrel
  obtain ⟨hAZ, hb, hVinj, hxPrev_k⟩ :=
    flexHessRun_factorization_data hjk hkn A b P hstop hxPrev
  exact hybrid_tikhonov_monotone_of_factorization A st.Z st.V st.H b st.beta
    hlam hAZ hb hVinj hxPrev_k hxCurr hq_pos hrel

/-- **Proposition 2 (`\label{prop2}`, H-FLSLU specialization to Algorithm 2)**. -/
theorem hflslu_tikhonov_monotone {m n j k : ℕ} (hjk : j ≤ k) (hkm : k + 1 ≤ m) (hkn : k + 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (P : ℕ → Matrix (Fin n) (Fin n) ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hstop : (flexGenHessRun A b.ofLp 0 P k).stopped = false)
    {xPrev xCurr : EuclideanSpace ℝ (Fin n)}
    (hxPrev : xPrev ∈ LinearMap.range (flexGenHessRun A b.ofLp 0 P j).Z.toEuclideanLin)
    (hxCurr : xCurr ∈ LinearMap.range (flexGenHessRun A b.ofLp 0 P k).Z.toEuclideanLin) :
    let st := flexGenHessRun A b.ofLp 0 P k
    0 < ‖st.U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 + lam * ‖xCurr‖ ^ 2 →
      max ((toEuclideanLin st.U.pinv).singularValues 0 ^ 2) 1 /
          min ((toEuclideanLin st.U.pinv).singularValues k ^ 2) 1 - 1 ≤
        ((‖st.U.pinv.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 + lam * ‖xPrev‖ ^ 2) -
            (‖st.U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
              lam * ‖xCurr‖ ^ 2)) /
          (‖st.U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
            lam * ‖xCurr‖ ^ 2) →
      A.tikhonovObjective b lam xCurr ≤ A.tikhonovObjective b lam xPrev := by
  intro st hq_pos hrel
  obtain ⟨hAZ, hb, hUinj, hxPrev_k⟩ :=
    flexGenHessRun_factorization_data hjk hkm hkn A b P hstop hxPrev
  exact hybrid_tikhonov_monotone_of_factorization A st.Z st.U st.H b st.beta
    hlam hAZ hb hUinj hxPrev_k hxCurr hq_pos hrel

end Proposition2

/-! ### 6. Corollary 2 (repaired): Sketched hybrid S&S-H-FCMRH / S&S-H-FLSLU monotonicity -/

section Corollary2

/-- **Corollary 2 (lines 382–390, repaired subspace-restricted bound)**: for S&S-H-FCMRH or
S&S-H-FLSLU with fixed `lam ≥ 0`, sketching matrix `S₁`, and orthonormal basis `Q` (`0 < r`,
`Q.IsUnitaryCols`) spanning a subspace containing `A xPrev - b` and `A xCurr - b`, the sharp
monotonicity threshold compares the squared singular values of `S₁ * Q` against `1` (the weight
of the unsketched `lam * ‖x‖²` penalty):
`max(‖S₁ * Q‖², 1) / min((S₁ * Q).minPosSingularValue², 1) - 1 ≤`
`(qHat xPrev - qHat xCurr) / qHat xCurr`,
which implies `A.tikhonovObjective b lam xCurr ≤ A.tikhonovObjective b lam xPrev`. -/
theorem sketched_hybrid_tikhonov_monotone_subspace {m n r s : ℕ} (hr : 0 < r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam)
    (S₁ : Matrix (Fin s) (Fin m) ℝ) {Q : Matrix (Fin m) (Fin r) ℝ} (hQ : Q.IsUnitaryCols)
    (hSQ : Function.Injective (S₁ * Q).mulVec)
    {xPrev xCurr : EuclideanSpace ℝ (Fin n)}
    (hxPrev : A.toEuclideanLin xPrev - b ∈ LinearMap.range Q.toEuclideanLin)
    (hxCurr : A.toEuclideanLin xCurr - b ∈ LinearMap.range Q.toEuclideanLin)
    (hq_pos : 0 < ‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 + lam * ‖xCurr‖ ^ 2)
    (hrel :
      max (‖S₁ * Q‖ ^ 2) 1 / min ((S₁ * Q).minPosSingularValue ^ 2) 1 - 1 ≤
        ((‖S₁.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 + lam * ‖xPrev‖ ^ 2) -
            (‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 + lam * ‖xCurr‖ ^ 2)) /
          (‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 + lam * ‖xCurr‖ ^ 2)) :
    A.tikhonovObjective b lam xCurr ≤ A.tikhonovObjective b lam xPrev := by
  have hmin_pos : 0 < (S₁ * Q).minPosSingularValue ^ 2 :=
    sq_pos_of_pos (minPosSingularValue_mul_pos_of_mulVec_injective hr S₁ hSQ)
  have hSQ_ne : S₁ * Q ≠ 0 := by
    intro h0; rw [h0, minPosSingularValue_zero] at hmin_pos; norm_num at hmin_pos
  have hk₁ : 0 < max (‖S₁ * Q‖ ^ 2) 1 := lt_max_of_lt_left (sq_pos_of_pos (norm_pos_iff.mpr hSQ_ne))
  have hk₂ : 0 < min ((S₁ * Q).minPosSingularValue ^ 2) 1 := lt_min hmin_pos zero_lt_one
  have hlo_r := (sq_minPosSingularValue_mul_norm_sq_le_of_isUnitaryCols hQ S₁ hSQ hxCurr).1
  have hhi_r := (sq_minPosSingularValue_mul_norm_sq_le_of_isUnitaryCols hQ S₁ hSQ hxPrev).2
  have hlo : min ((S₁ * Q).minPosSingularValue ^ 2) 1 * A.tikhonovObjective b lam xCurr ≤
      ‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 + lam * ‖xCurr‖ ^ 2 := by
    rw [tikhonovObjective_def]
    have hr_nn : 0 ≤ ‖A.toEuclideanLin xCurr - b‖ ^ 2 := sq_nonneg _
    have hx_nn : 0 ≤ lam * ‖xCurr‖ ^ 2 := by positivity
    calc min ((S₁ * Q).minPosSingularValue ^ 2) 1 *
            (‖A.toEuclideanLin xCurr - b‖ ^ 2 + lam * ‖xCurr‖ ^ 2)
        = min ((S₁ * Q).minPosSingularValue ^ 2) 1 * ‖A.toEuclideanLin xCurr - b‖ ^ 2 +
            min ((S₁ * Q).minPosSingularValue ^ 2) 1 * (lam * ‖xCurr‖ ^ 2) := by ring
      _ ≤ (S₁ * Q).minPosSingularValue ^ 2 * ‖A.toEuclideanLin xCurr - b‖ ^ 2 +
            1 * (lam * ‖xCurr‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hr_nn)
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hx_nn)
      _ ≤ ‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 + lam * ‖xCurr‖ ^ 2 := by linarith
  have hhi : ‖S₁.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 + lam * ‖xPrev‖ ^ 2 ≤
      max (‖S₁ * Q‖ ^ 2) 1 * A.tikhonovObjective b lam xPrev := by
    rw [tikhonovObjective_def]
    have hr_nn : 0 ≤ ‖A.toEuclideanLin xPrev - b‖ ^ 2 := sq_nonneg _
    have hx_nn : 0 ≤ lam * ‖xPrev‖ ^ 2 := by positivity
    calc ‖S₁.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 + lam * ‖xPrev‖ ^ 2
        ≤ ‖S₁ * Q‖ ^ 2 * ‖A.toEuclideanLin xPrev - b‖ ^ 2 + 1 * (lam * ‖xPrev‖ ^ 2) := by
          linarith
      _ ≤ max (‖S₁ * Q‖ ^ 2) 1 * ‖A.toEuclideanLin xPrev - b‖ ^ 2 +
            max (‖S₁ * Q‖ ^ 2) 1 * (lam * ‖xPrev‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hr_nn)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hx_nn)
      _ = max (‖S₁ * Q‖ ^ 2) 1 *
            (‖A.toEuclideanLin xPrev - b‖ ^ 2 + lam * ‖xPrev‖ ^ 2) := by ring
  have hratio : (max (‖S₁ * Q‖ ^ 2) 1 - min ((S₁ * Q).minPosSingularValue ^ 2) 1) /
      min ((S₁ * Q).minPosSingularValue ^ 2) 1 ≤
      ((‖S₁.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 + lam * ‖xPrev‖ ^ 2) -
          (‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 + lam * ‖xCurr‖ ^ 2)) /
        (‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 + lam * ‖xCurr‖ ^ 2) := by
    rwa [div_sub_one hk₂.ne'] at hrel
  exact monotone_of_two_sided_bound (A.tikhonovObjective b lam)
    (fun x ↦ ‖S₁.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 + lam * ‖x‖ ^ 2)
    hk₁ hk₂ hlo hhi hq_pos hratio

/-- **Corollary 2 (lines 382–386, repaired global sketching bound)**. -/
theorem sketched_hybrid_tikhonov_monotone {m n s : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam)
    (S₁ : Matrix (Fin s) (Fin m) ℝ) (hS₁ : Function.Injective S₁.mulVec)
    {xPrev xCurr : EuclideanSpace ℝ (Fin n)}
    (hq_pos : 0 < ‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 + lam * ‖xCurr‖ ^ 2)
    (hrel :
      max (‖S₁‖ ^ 2) 1 / min (S₁.minPosSingularValue ^ 2) 1 - 1 ≤
        ((‖S₁.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 + lam * ‖xPrev‖ ^ 2) -
            (‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 + lam * ‖xCurr‖ ^ 2)) /
          (‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 + lam * ‖xCurr‖ ^ 2)) :
    A.tikhonovObjective b lam xCurr ≤ A.tikhonovObjective b lam xPrev := by
  have hQ1 : (1 : Matrix (Fin m) (Fin m) ℝ).IsUnitaryCols := by
    rw [isUnitaryCols_iff, conjTranspose_one, Matrix.mul_one]
  have hSQ1 : S₁ * (1 : Matrix (Fin m) (Fin m) ℝ) = S₁ := Matrix.mul_one S₁
  have hmem (x : EuclideanSpace ℝ (Fin n)) :
      A.toEuclideanLin x - b ∈
        LinearMap.range (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin :=
    ⟨A.toEuclideanLin x - b, by simp [toEuclideanLin]⟩
  exact sketched_hybrid_tikhonov_monotone_subspace hm A b hlam S₁ hQ1 (by rwa [hSQ1])
    (hmem xPrev) (hmem xCurr) hq_pos (by rwa [hSQ1])

end Corollary2

/-! ### 7. Proposition 3 (`\label{prop3}`, repaired): IRW-FCMRH and IRW-FLSLU monotonicity -/

section Proposition3

private lemma weighted_mem_range_of_lu {d n k : ℕ}
    (M : Matrix (Fin d) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ)
    (L_lu : Matrix (Fin d) (Fin k) ℝ) (U_lu : Matrix (Fin k) (Fin k) ℝ)
    (hLU : L_lu * U_lu = M * Z)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ LinearMap.range Z.toEuclideanLin) :
    M.toEuclideanLin x ∈ LinearMap.range L_lu.toEuclideanLin := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨U_lu.toEuclideanLin y, ?_⟩
  rw [← toEuclideanLin_mul_apply', hLU, toEuclideanLin_mul_apply']

/-- Two-sided sandwich for the unshifted IRW surrogate
`qHat₀ x = ‖U^†(A x - b)‖² + lam * ‖(L_lu)^†(W_k L x)‖²` against
`q₀ x = ‖A x - b‖² + lam * ‖W_k L x‖²`, matching `posCondNumber (fromBlocks U.pinv 0 0 L_lu.pinv)²`.
-/
theorem irw_two_sided_bound {m d n k : ℕ} (hk : 0 < k)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam)
    (L : Matrix (Fin d) (Fin n) ℝ) (W_k : Matrix (Fin d) (Fin d) ℝ)
    (U : Matrix (Fin m) (Fin (k + 1)) ℝ) (L_lu : Matrix (Fin d) (Fin k) ℝ)
    (hUinj : Function.Injective U.mulVec) (hLinj : Function.Injective L_lu.mulVec)
    {x : EuclideanSpace ℝ (Fin n)}
    (hxA : A.toEuclideanLin x - b ∈ LinearMap.range U.toEuclideanLin)
    (hxL : (W_k * L).toEuclideanLin x ∈ LinearMap.range L_lu.toEuclideanLin) :
    let q₀ := ‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖(W_k * L).toEuclideanLin x‖ ^ 2
    let qHat₀ := ‖U.pinv.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 +
      lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin x)‖ ^ 2
    min ((toEuclideanLin U.pinv).singularValues k ^ 2)
        ((toEuclideanLin L_lu.pinv).singularValues (k - 1) ^ 2) * q₀ ≤ qHat₀ ∧
      qHat₀ ≤ max ((toEuclideanLin U.pinv).singularValues 0 ^ 2)
        ((toEuclideanLin L_lu.pinv).singularValues 0 ^ 2) * q₀ := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.succ_sub_one, singularValues_last_pinv_eq_minPosSingularValue hUinj,
    singularValues_last_pinv_eq_minPosSingularValue hLinj,
    singularValues_zero_pinv_eq_l2_opNorm, singularValues_zero_pinv_eq_l2_opNorm]
  have hlo1 := sq_minPosSingularValue_pinv_mul_norm_sq_le hxA
  have hhi1 := norm_pinv_toEuclideanLin_sq_le U (A.toEuclideanLin x - b)
  have hlo2 := sq_minPosSingularValue_pinv_mul_norm_sq_le hxL
  have hhi2 := norm_pinv_toEuclideanLin_sq_le L_lu ((W_k * L).toEuclideanLin x)
  have hr_nn : 0 ≤ ‖A.toEuclideanLin x - b‖ ^ 2 := sq_nonneg _
  have hw_nn : 0 ≤ lam * ‖(W_k * L).toEuclideanLin x‖ ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · calc min (U.pinv.minPosSingularValue ^ 2) (L_lu.pinv.minPosSingularValue ^ 2) *
            (‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖(W_k * L).toEuclideanLin x‖ ^ 2)
        = min (U.pinv.minPosSingularValue ^ 2) (L_lu.pinv.minPosSingularValue ^ 2) *
              ‖A.toEuclideanLin x - b‖ ^ 2 +
            min (U.pinv.minPosSingularValue ^ 2) (L_lu.pinv.minPosSingularValue ^ 2) *
              (lam * ‖(W_k * L).toEuclideanLin x‖ ^ 2) := by ring
      _ ≤ U.pinv.minPosSingularValue ^ 2 * ‖A.toEuclideanLin x - b‖ ^ 2 +
            L_lu.pinv.minPosSingularValue ^ 2 * (lam * ‖(W_k * L).toEuclideanLin x‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hr_nn)
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hw_nn)
      _ ≤ ‖U.pinv.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 +
            lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin x)‖ ^ 2 := by
          nlinarith
  · calc ‖U.pinv.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 +
            lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin x)‖ ^ 2
        ≤ ‖U.pinv‖ ^ 2 * ‖A.toEuclideanLin x - b‖ ^ 2 +
            ‖L_lu.pinv‖ ^ 2 * (lam * ‖(W_k * L).toEuclideanLin x‖ ^ 2) := by nlinarith
      _ ≤ max (‖U.pinv‖ ^ 2) (‖L_lu.pinv‖ ^ 2) * ‖A.toEuclideanLin x - b‖ ^ 2 +
            max (‖U.pinv‖ ^ 2) (‖L_lu.pinv‖ ^ 2) *
              (lam * ‖(W_k * L).toEuclideanLin x‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hr_nn)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hw_nn)
      _ = max (‖U.pinv‖ ^ 2) (‖L_lu.pinv‖ ^ 2) *
            (‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖(W_k * L).toEuclideanLin x‖ ^ 2) := by ring

/-- **Proposition 3 (`\label{prop3}`, repaired, general factorization form)**: let `q_k =
irwMajorantQuad A b lam L W_k c_k` be a quadratic tangent majorant of `f` at `xPrev` (`lam ≥ 0`),
let `L_lu * U_lu = W_k * L * Z` with `L_lu.mulVec` injective (`0 < k`), let
`C = Matrix.fromBlocks U.pinv 0 0 L_lu.pinv`, and let
`qHat₀ x = ‖U^†(A x - b)‖² + lam * ‖(L_lu)^†(W_k L x)‖²` be the unshifted IRW surrogate. Then
`max(σ₁(U^†)², σ₁((L_lu)^†)²) / min(σ_{k+1}(U^†)², σ_k((L_lu)^†)²) - 1 = posCondNumber C ^ 2 - 1`,
and whenever `(qHat₀ xPrev - qHat₀ xCurr) / qHat₀ xCurr ≥ posCondNumber C ^ 2 - 1`, we have
`f xCurr ≤ q_k xCurr ≤ q_k xPrev = f xPrev`. -/
theorem irw_variational_monotone_of_factorization {m d n k : ℕ} (hk : 0 < k)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ)
    (U : Matrix (Fin m) (Fin (k + 1)) ℝ) (H : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (L : Matrix (Fin d) (Fin n) ℝ) (W_k : Matrix (Fin d) (Fin d) ℝ) (c_k : ℝ)
    (L_lu : Matrix (Fin d) (Fin k) ℝ) (U_lu : Matrix (Fin k) (Fin k) ℝ)
    {xPrev xCurr : EuclideanSpace ℝ (Fin n)}
    (hmaj : IsQuadTangentMajorant f (irwMajorantQuad A b lam L W_k c_k) xPrev)
    (hAZ : A * Z = U * H)
    (hb : b = β • U.toEuclideanLin (WithLp.toLp 2 (Pi.single 0 1)))
    (hLU : L_lu * U_lu = W_k * L * Z)
    (hUinj : Function.Injective U.mulVec) (hLinj : Function.Injective L_lu.mulVec)
    (hxPrev : xPrev ∈ LinearMap.range Z.toEuclideanLin)
    (hxCurr : xCurr ∈ LinearMap.range Z.toEuclideanLin) :
    let C := Matrix.fromBlocks U.pinv 0 0 L_lu.pinv
    0 < ‖U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
        lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2 →
      posCondNumber C ^ 2 - 1 ≤
        ((‖U.pinv.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 +
            lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin xPrev)‖ ^ 2) -
          (‖U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
            lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2)) /
          (‖U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
            lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2) →
      max ((toEuclideanLin U.pinv).singularValues 0 ^ 2)
            ((toEuclideanLin L_lu.pinv).singularValues 0 ^ 2) /
          min ((toEuclideanLin U.pinv).singularValues k ^ 2)
            ((toEuclideanLin L_lu.pinv).singularValues (k - 1) ^ 2) - 1 =
        posCondNumber C ^ 2 - 1 ∧ f xCurr ≤ f xPrev := by
  intro C hq_pos hrel
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [Nat.succ_sub_one] at hrel ⊢
  have hU_ne : U ≠ 0 := ne_zero_of_mulVec_injective hUinj
  have hL_ne : L_lu ≠ 0 := ne_zero_of_mulVec_injective hLinj
  have hUpinv_ne : U.pinv ≠ 0 := by
    intro h0; have h := mul_pinv_mul_self U; rw [h0, Matrix.mul_zero, Matrix.zero_mul] at h
    exact hU_ne h.symm
  have hLpinv_ne : L_lu.pinv ≠ 0 := by
    intro h0; have h := mul_pinv_mul_self L_lu; rw [h0, Matrix.mul_zero, Matrix.zero_mul] at h
    exact hL_ne h.symm
  have hC_cond : posCondNumber C ^ 2 - 1 =
      max ((toEuclideanLin U.pinv).singularValues 0 ^ 2)
          ((toEuclideanLin L_lu.pinv).singularValues 0 ^ 2) /
        min ((toEuclideanLin U.pinv).singularValues (k' + 1) ^ 2)
          ((toEuclideanLin L_lu.pinv).singularValues k' ^ 2) - 1 := by
    dsimp only [C]
    rw [posCondNumber_fromBlocks_zero_sq hUpinv_ne hLpinv_ne,
      singularValues_zero_pinv_eq_l2_opNorm, singularValues_zero_pinv_eq_l2_opNorm,
      singularValues_last_pinv_eq_minPosSingularValue hUinj,
      singularValues_last_pinv_eq_minPosSingularValue hLinj]
  have hk₁ : 0 < max ((toEuclideanLin U.pinv).singularValues 0 ^ 2)
      ((toEuclideanLin L_lu.pinv).singularValues 0 ^ 2) := by
    rw [singularValues_zero_pinv_eq_l2_opNorm]
    exact lt_max_of_lt_left (sq_pos_of_pos (norm_pos_iff.mpr hUpinv_ne))
  have hk₂ : 0 < min ((toEuclideanLin U.pinv).singularValues (k' + 1) ^ 2)
      ((toEuclideanLin L_lu.pinv).singularValues k' ^ 2) := by
    rw [singularValues_last_pinv_eq_minPosSingularValue hUinj,
      singularValues_last_pinv_eq_minPosSingularValue hLinj]
    exact lt_min (sq_pos_of_pos (minPosSingularValue_pos_iff.mpr hUpinv_ne))
      (sq_pos_of_pos (minPosSingularValue_pos_iff.mpr hLpinv_ne))
  have hlo := (irw_two_sided_bound (Nat.zero_lt_succ k') A b hlam L W_k U L_lu hUinj hLinj
    (residual_mem_range_of_factorization A Z U H b β hAZ hb hxCurr)
    (weighted_mem_range_of_lu (W_k * L) Z L_lu U_lu hLU hxCurr)).1
  have hhi := (irw_two_sided_bound (Nat.zero_lt_succ k') A b hlam L W_k U L_lu hUinj hLinj
    (residual_mem_range_of_factorization A Z U H b β hAZ hb hxPrev)
    (weighted_mem_range_of_lu (W_k * L) Z L_lu U_lu hLU hxPrev)).2
  simp only [Nat.succ_sub_one] at hlo hhi
  have hratio :
      (max ((toEuclideanLin U.pinv).singularValues 0 ^ 2)
          ((toEuclideanLin L_lu.pinv).singularValues 0 ^ 2) -
        min ((toEuclideanLin U.pinv).singularValues (k' + 1) ^ 2)
          ((toEuclideanLin L_lu.pinv).singularValues k' ^ 2)) /
        min ((toEuclideanLin U.pinv).singularValues (k' + 1) ^ 2)
          ((toEuclideanLin L_lu.pinv).singularValues k' ^ 2) ≤
      ((‖U.pinv.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 +
          lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin xPrev)‖ ^ 2) -
        (‖U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
          lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2)) /
        (‖U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
          lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2) := by
    rw [← div_sub_one hk₂.ne', ← hC_cond]; exact hrel
  have hq0_dec := monotone_of_two_sided_bound
    (fun x ↦ ‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖(W_k * L).toEuclideanLin x‖ ^ 2)
    (fun x ↦ ‖U.pinv.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 +
      lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin x)‖ ^ 2)
    hk₁ hk₂ hlo hhi hq_pos hratio
  have hdom : f xCurr ≤ irwMajorantQuad A b lam L W_k c_k xCurr := hmaj.2.1 xCurr
  have htan : irwMajorantQuad A b lam L W_k c_k xPrev = f xPrev := hmaj.2.2.1
  rw [irwMajorantQuad_def] at hdom htan
  exact ⟨hC_cond.symm, by linarith⟩

/-- **Proposition 3 (`\label{prop3}`, repaired, IRW-FCMRH specialization to Algorithm 1)**:
when `0 < k`, `k + 1 ≤ n`, `k ≤ d`, `(flexHessRun A b.ofLp 0 P k).stopped = false`, and
`L_lu * U_lu = W_k * L * st.Z` with pivoted unit lower trapezoidal `π.permMatrix ℝ * L_lu`,
the relative-decrease bound with `C = Matrix.fromBlocks st.V.pinv 0 0 L_lu.pinv` guarantees
`f xCurr ≤ f xPrev`. -/
theorem irw_fcmrh_variational_monotone {d n j k : ℕ} (hk : 0 < k) (hjk : j ≤ k)
    (hkn : k + 1 ≤ n) (hkd : k ≤ d)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (P : ℕ → Matrix (Fin n) (Fin n) ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (L : Matrix (Fin d) (Fin n) ℝ) (W_k : Matrix (Fin d) (Fin d) ℝ) (c_k : ℝ)
    (π : Equiv.Perm (Fin d)) (L_lu : Matrix (Fin d) (Fin k) ℝ)
    (U_lu : Matrix (Fin k) (Fin k) ℝ)
    (hstop : (flexHessRun A b.ofLp 0 P k).stopped = false)
    {xPrev xCurr : EuclideanSpace ℝ (Fin n)}
    (hmaj : IsQuadTangentMajorant f (irwMajorantQuad A b lam L W_k c_k) xPrev)
    (hLU : L_lu * U_lu = W_k * L * (flexHessRun A b.ofLp 0 P k).Z)
    (hLtrap : IsUnitLowerTrap (π.permMatrix ℝ * L_lu))
    (hxPrev : xPrev ∈ LinearMap.range (flexHessRun A b.ofLp 0 P j).Z.toEuclideanLin)
    (hxCurr : xCurr ∈ LinearMap.range (flexHessRun A b.ofLp 0 P k).Z.toEuclideanLin) :
    let st := flexHessRun A b.ofLp 0 P k
    let C := Matrix.fromBlocks st.V.pinv 0 0 L_lu.pinv
    0 < ‖st.V.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
        lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2 →
      posCondNumber C ^ 2 - 1 ≤
        ((‖st.V.pinv.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 +
            lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin xPrev)‖ ^ 2) -
          (‖st.V.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
            lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2)) /
          (‖st.V.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
            lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2) →
      f xCurr ≤ f xPrev := by
  intro st C hq_pos hrel
  obtain ⟨hAZ, hb, hVinj, hxPrev_k⟩ :=
    flexHessRun_factorization_data hjk hkn A b P hstop hxPrev
  exact (irw_variational_monotone_of_factorization hk f A st.Z st.V st.H b
    st.beta hlam L W_k c_k L_lu U_lu hmaj hAZ hb hLU hVinj
    (mulVec_injective_of_permMatrix_mul_isUnitLowerTrap hkd hLtrap) hxPrev_k hxCurr hq_pos hrel).2

/-- **Proposition 3 (`\label{prop3}`, repaired, IRW-FLSLU specialization to Algorithm 2)**:
when `0 < k`, `k + 1 ≤ m`, `k + 1 ≤ n`, `k ≤ d`, `(flexGenHessRun A b.ofLp 0 P k).stopped = false`,
and `L_lu * U_lu = W_k * L * st.Z` with pivoted unit lower trapezoidal `π.permMatrix ℝ * L_lu`,
the relative-decrease bound with `C = Matrix.fromBlocks st.U.pinv 0 0 L_lu.pinv` guarantees
`f xCurr ≤ f xPrev`. -/
theorem irw_flslu_variational_monotone {m d n j k : ℕ} (hk : 0 < k) (hjk : j ≤ k)
    (hkm : k + 1 ≤ m) (hkn : k + 1 ≤ n) (hkd : k ≤ d)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (P : ℕ → Matrix (Fin n) (Fin n) ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (L : Matrix (Fin d) (Fin n) ℝ) (W_k : Matrix (Fin d) (Fin d) ℝ) (c_k : ℝ)
    (π : Equiv.Perm (Fin d)) (L_lu : Matrix (Fin d) (Fin k) ℝ)
    (U_lu : Matrix (Fin k) (Fin k) ℝ)
    (hstop : (flexGenHessRun A b.ofLp 0 P k).stopped = false)
    {xPrev xCurr : EuclideanSpace ℝ (Fin n)}
    (hmaj : IsQuadTangentMajorant f (irwMajorantQuad A b lam L W_k c_k) xPrev)
    (hLU : L_lu * U_lu = W_k * L * (flexGenHessRun A b.ofLp 0 P k).Z)
    (hLtrap : IsUnitLowerTrap (π.permMatrix ℝ * L_lu))
    (hxPrev : xPrev ∈ LinearMap.range (flexGenHessRun A b.ofLp 0 P j).Z.toEuclideanLin)
    (hxCurr : xCurr ∈ LinearMap.range (flexGenHessRun A b.ofLp 0 P k).Z.toEuclideanLin) :
    let st := flexGenHessRun A b.ofLp 0 P k
    let C := Matrix.fromBlocks st.U.pinv 0 0 L_lu.pinv
    0 < ‖st.U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
        lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2 →
      posCondNumber C ^ 2 - 1 ≤
        ((‖st.U.pinv.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 +
            lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin xPrev)‖ ^ 2) -
          (‖st.U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
            lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2)) /
          (‖st.U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
            lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2) →
      f xCurr ≤ f xPrev := by
  intro st C hq_pos hrel
  obtain ⟨hAZ, hb, hUinj, hxPrev_k⟩ :=
    flexGenHessRun_factorization_data hjk hkm hkn A b P hstop hxPrev
  exact (irw_variational_monotone_of_factorization hk f A st.Z st.U st.H b
    st.beta hlam L W_k c_k L_lu U_lu hmaj hAZ hb hLU hUinj
    (mulVec_injective_of_permMatrix_mul_isUnitLowerTrap hkd hLtrap) hxPrev_k hxCurr hq_pos hrel).2

/-- **Shifted majorant variant of Proposition 3**: when `0 ≤ c_k` and `c_k` is retained inside
`qHat_k x = ‖U^†(A x - b)‖² + lam * ‖(L_lu)^†(W_k L x)‖² + c_k`, adjoining `1` in
`max(k₁, 1) / min(k₂, 1) - 1` (since `c_k` carries weight `1`) guarantees `f xCurr ≤ f xPrev`. -/
theorem irw_variational_monotone_shifted {m d n k : ℕ} (hk : 0 < k)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ)
    (U : Matrix (Fin m) (Fin (k + 1)) ℝ) (H : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (L : Matrix (Fin d) (Fin n) ℝ) (W_k : Matrix (Fin d) (Fin d) ℝ) {c_k : ℝ} (hc : 0 ≤ c_k)
    (L_lu : Matrix (Fin d) (Fin k) ℝ) (U_lu : Matrix (Fin k) (Fin k) ℝ)
    {xPrev xCurr : EuclideanSpace ℝ (Fin n)}
    (hmaj : IsQuadTangentMajorant f (irwMajorantQuad A b lam L W_k c_k) xPrev)
    (hAZ : A * Z = U * H)
    (hb : b = β • U.toEuclideanLin (WithLp.toLp 2 (Pi.single 0 1)))
    (hLU : L_lu * U_lu = W_k * L * Z)
    (hUinj : Function.Injective U.mulVec) (hLinj : Function.Injective L_lu.mulVec)
    (hxPrev : xPrev ∈ LinearMap.range Z.toEuclideanLin)
    (hxCurr : xCurr ∈ LinearMap.range Z.toEuclideanLin) :
    let k₁ := max ((toEuclideanLin U.pinv).singularValues 0 ^ 2)
      ((toEuclideanLin L_lu.pinv).singularValues 0 ^ 2)
    let k₂ := min ((toEuclideanLin U.pinv).singularValues k ^ 2)
      ((toEuclideanLin L_lu.pinv).singularValues (k - 1) ^ 2)
    let qHat := fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖U.pinv.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 +
        lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin x)‖ ^ 2 + c_k
    0 < qHat xCurr →
      max k₁ 1 / min k₂ 1 - 1 ≤ (qHat xPrev - qHat xCurr) / qHat xCurr →
      f xCurr ≤ f xPrev := by
  intro k₁ k₂ qHat hq_pos hrel
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  dsimp only [k₁, k₂, qHat] at hq_pos hrel
  set k₁' := max ((toEuclideanLin U.pinv).singularValues 0 ^ 2)
    ((toEuclideanLin L_lu.pinv).singularValues 0 ^ 2)
  set k₂' := min ((toEuclideanLin U.pinv).singularValues (k' + 1) ^ 2)
    ((toEuclideanLin L_lu.pinv).singularValues k' ^ 2)
  have hU_ne : U ≠ 0 := ne_zero_of_mulVec_injective hUinj
  have hL_ne : L_lu ≠ 0 := ne_zero_of_mulVec_injective hLinj
  have hUpinv_ne : U.pinv ≠ 0 := by
    intro h0; have h := mul_pinv_mul_self U; rw [h0, Matrix.mul_zero, Matrix.zero_mul] at h
    exact hU_ne h.symm
  have hLpinv_ne : L_lu.pinv ≠ 0 := by
    intro h0; have h := mul_pinv_mul_self L_lu; rw [h0, Matrix.mul_zero, Matrix.zero_mul] at h
    exact hL_ne h.symm
  have hk₁_pos : 0 < max k₁' 1 := lt_max_of_lt_right zero_lt_one
  have hk₂_pos : 0 < min k₂' 1 := by
    refine lt_min ?_ zero_lt_one
    dsimp only [k₂']
    rw [singularValues_last_pinv_eq_minPosSingularValue hUinj,
      singularValues_last_pinv_eq_minPosSingularValue hLinj]
    exact lt_min (sq_pos_of_pos (minPosSingularValue_pos_iff.mpr hUpinv_ne))
      (sq_pos_of_pos (minPosSingularValue_pos_iff.mpr hLpinv_ne))
  have hlo0 := (irw_two_sided_bound (Nat.zero_lt_succ k') A b hlam L W_k U L_lu hUinj hLinj
    (residual_mem_range_of_factorization A Z U H b β hAZ hb hxCurr)
    (weighted_mem_range_of_lu (W_k * L) Z L_lu U_lu hLU hxCurr)).1
  have hhi0 := (irw_two_sided_bound (Nat.zero_lt_succ k') A b hlam L W_k U L_lu hUinj hLinj
    (residual_mem_range_of_factorization A Z U H b β hAZ hb hxPrev)
    (weighted_mem_range_of_lu (W_k * L) Z L_lu U_lu hLU hxPrev)).2
  simp only [Nat.succ_sub_one] at hlo0 hhi0
  have hq0_nn (x : EuclideanSpace ℝ (Fin n)) :
      0 ≤ ‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖(W_k * L).toEuclideanLin x‖ ^ 2 := by positivity
  have hlo : min k₂' 1 * irwMajorantQuad A b lam L W_k c_k xCurr ≤
      ‖U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
        lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2 + c_k := by
    rw [irwMajorantQuad_def]
    calc min k₂' 1 * (‖A.toEuclideanLin xCurr - b‖ ^ 2 +
            lam * ‖(W_k * L).toEuclideanLin xCurr‖ ^ 2 + c_k)
        = min k₂' 1 * (‖A.toEuclideanLin xCurr - b‖ ^ 2 +
              lam * ‖(W_k * L).toEuclideanLin xCurr‖ ^ 2) + min k₂' 1 * c_k := by ring
      _ ≤ k₂' * (‖A.toEuclideanLin xCurr - b‖ ^ 2 +
              lam * ‖(W_k * L).toEuclideanLin xCurr‖ ^ 2) + 1 * c_k :=
          add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (hq0_nn xCurr))
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hc)
      _ ≤ ‖U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
            lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2 + c_k := by
          linarith
  have hhi : ‖U.pinv.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 +
      lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin xPrev)‖ ^ 2 + c_k ≤
      max k₁' 1 * irwMajorantQuad A b lam L W_k c_k xPrev := by
    rw [irwMajorantQuad_def]
    calc ‖U.pinv.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 +
            lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin xPrev)‖ ^ 2 + c_k
        ≤ k₁' * (‖A.toEuclideanLin xPrev - b‖ ^ 2 +
              lam * ‖(W_k * L).toEuclideanLin xPrev‖ ^ 2) + 1 * c_k := by linarith
      _ ≤ max k₁' 1 * (‖A.toEuclideanLin xPrev - b‖ ^ 2 +
              lam * ‖(W_k * L).toEuclideanLin xPrev‖ ^ 2) + max k₁' 1 * c_k :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (hq0_nn xPrev))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hc)
      _ = max k₁' 1 * (‖A.toEuclideanLin xPrev - b‖ ^ 2 +
            lam * ‖(W_k * L).toEuclideanLin xPrev‖ ^ 2 + c_k) := by ring
  have hratio : (max k₁' 1 - min k₂' 1) / min k₂' 1 ≤
      ((‖U.pinv.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 +
          lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin xPrev)‖ ^ 2 + c_k) -
        (‖U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
          lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2 + c_k)) /
        (‖U.pinv.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
          lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2 + c_k) := by
    rw [← div_sub_one hk₂_pos.ne']; exact hrel
  have hq_dec := monotone_of_two_sided_bound (irwMajorantQuad A b lam L W_k c_k)
    (fun x ↦ ‖U.pinv.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 +
      lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin x)‖ ^ 2 + c_k)
    hk₁_pos hk₂_pos hlo hhi hq_pos hratio
  exact (hmaj.2.1 xCurr).trans (hq_dec.trans_eq hmaj.2.2.1)

end Proposition3

/-! ### 8. Corollary 3 (repaired): Sketched IRW S&S-IRW-FCMRH / S&S-IRW-FLSLU monotonicity -/

section Corollary3

private lemma sq_minPosSingularValue_mul_norm_sq_le_of_isUnitaryCols_fintype
    {ι κ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype σ]
    {Q : Matrix ι κ ℝ} (hQ : Q.IsUnitaryCols) (S : Matrix σ ι ℝ)
    (hSQ : Function.Injective (S * Q).mulVec) {v : EuclideanSpace ℝ ι}
    (hv : v ∈ LinearMap.range Q.toEuclideanLin) :
    (S * Q).minPosSingularValue ^ 2 * ‖v‖ ^ 2 ≤ ‖S.toEuclideanLin v‖ ^ 2 ∧
      ‖S.toEuclideanLin v‖ ^ 2 ≤ ‖S * Q‖ ^ 2 * ‖v‖ ^ 2 := by
  obtain ⟨x, rfl⟩ := hv
  have hv_norm : ‖Q.toEuclideanLin x‖ = ‖x‖ := hQ.norm_toEuclideanLin x
  have hSQ_act : S.toEuclideanLin (Q.toEuclideanLin x) = (S * Q).toEuclideanLin x := by
    apply WithLp.ofLp_injective 2
    change S *ᵥ (Q *ᵥ x.ofLp) = (S * Q) *ᵥ x.ofLp
    rw [mulVec_mulVec]
  have hinj_lin : Function.Injective (S * Q).toEuclideanLin := by
    intro a b hab
    apply WithLp.ofLp_injective 2
    exact hSQ (congrArg WithLp.ofLp hab)
  refine ⟨?_, ?_⟩
  · rw [hv_norm, hSQ_act, minPosSingularValue_eq_minSingularValue_of_injective hinj_lin]
    exact sq_minSingularValue_mul_norm_sq_le (S * Q) x
  · rw [hv_norm, hSQ_act, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((S * Q).l2_opNorm_mulVec x) 2

/-- **Corollary 3 (lines 421–429, repaired `√λ`-weighted coupled subspace-restricted bound)**:
let `C = Matrix.fromBlocks S₁ 0 0 S₂` and `qHat₀ x = ‖S₁(A x - b)‖² + lam * ‖S₂(W_k L x)‖²`
(`lam ≥ 0`). If `Q : Matrix (Fin m ⊕ Fin d) (Fin r) ℝ` (`0 < r`, `Q.IsUnitaryCols`) spans a
subspace containing the `√lam`-weighted coupled vectors
`Sum.elim (A x - b) (Real.sqrt lam • ((W_k * L) x))` for `x ∈ {xPrev, xCurr}` (for instance,
`range [[A Z_k, b]; [√lam • (W_k L Z_k), 0]]`), `(C * Q).mulVec` is injective, and
`(qHat₀ xPrev - qHat₀ xCurr) / qHat₀ xCurr ≥ posCondNumber (C * Q) ^ 2 - 1`, then
`f xCurr ≤ f xPrev`. -/
theorem sketched_irw_variational_monotone_subspace {m d n r s₁ s₂ : ℕ} (hr : 0 < r)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam)
    (L : Matrix (Fin d) (Fin n) ℝ) (W_k : Matrix (Fin d) (Fin d) ℝ) (c_k : ℝ)
    (S₁ : Matrix (Fin s₁) (Fin m) ℝ) (S₂ : Matrix (Fin s₂) (Fin d) ℝ)
    {Q : Matrix (Fin m ⊕ Fin d) (Fin r) ℝ} (hQ : Q.IsUnitaryCols)
    {xPrev xCurr : EuclideanSpace ℝ (Fin n)}
    (hmaj : IsQuadTangentMajorant f (irwMajorantQuad A b lam L W_k c_k) xPrev) :
    let C := Matrix.fromBlocks S₁ 0 0 S₂
    let vec := fun x : EuclideanSpace ℝ (Fin n) ↦
      (WithLp.toLp 2 (Sum.elim (A.toEuclideanLin x - b).ofLp
        (Real.sqrt lam • (W_k * L).toEuclideanLin x).ofLp) :
        EuclideanSpace ℝ (Fin m ⊕ Fin d))
    Function.Injective (C * Q).mulVec →
      vec xPrev ∈ LinearMap.range Q.toEuclideanLin →
      vec xCurr ∈ LinearMap.range Q.toEuclideanLin →
      0 < ‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
        lam * ‖S₂.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2 →
      posCondNumber (C * Q) ^ 2 - 1 ≤
        ((‖S₁.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 +
            lam * ‖S₂.toEuclideanLin ((W_k * L).toEuclideanLin xPrev)‖ ^ 2) -
          (‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
            lam * ‖S₂.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2)) /
          (‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
            lam * ‖S₂.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2) →
      f xCurr ≤ f xPrev := by
  intro C vec hCQ hxPrev hxCurr hq_pos hrel
  have hvec_norm (x : EuclideanSpace ℝ (Fin n)) :
      ‖vec x‖ ^ 2 = ‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖(W_k * L).toEuclideanLin x‖ ^ 2 := by
    dsimp only [vec]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hlam, Finset.mul_sum]
  have hCvec_norm (x : EuclideanSpace ℝ (Fin n)) :
      ‖C.toEuclideanLin (vec x)‖ ^ 2 =
        ‖S₁.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 +
          lam * ‖S₂.toEuclideanLin ((W_k * L).toEuclideanLin x)‖ ^ 2 := by
    dsimp only [C, vec]
    rw [norm_fromBlocks_zero_toEuclideanLin_sq, map_smul, norm_smul, Real.norm_of_nonneg
      (Real.sqrt_nonneg lam), mul_pow, Real.sq_sqrt hlam]
  generalize hC_eq : C = C'
  generalize hvec_eq : vec = vec'
  rw [hC_eq] at hCvec_norm hCQ hrel
  rw [hvec_eq] at hvec_norm hCvec_norm hxPrev hxCurr
  have hCQ_ne : C' * Q ≠ 0 := by
    intro h0
    have h : (C' * Q) *ᵥ (0 : Fin r → ℝ) = (C' * Q) *ᵥ Pi.single ⟨0, hr⟩ 1 := by
      rw [h0, Matrix.zero_mulVec, Matrix.zero_mulVec]
    have h1 : (0 : Fin r → ℝ) = Pi.single ⟨0, hr⟩ 1 := hCQ h
    exact absurd (congr_fun h1 ⟨0, hr⟩) (by simp)
  have hk₂_pos : 0 < (C' * Q).minPosSingularValue ^ 2 :=
    sq_pos_of_pos (minPosSingularValue_pos_iff.mpr hCQ_ne)
  have hk₁_pos : 0 < ‖C' * Q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hCQ_ne)
  have hlo : (C' * Q).minPosSingularValue ^ 2 *
      (‖A.toEuclideanLin xCurr - b‖ ^ 2 + lam * ‖(W_k * L).toEuclideanLin xCurr‖ ^ 2) ≤
      ‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
        lam * ‖S₂.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2 := by
    have h := (sq_minPosSingularValue_mul_norm_sq_le_of_isUnitaryCols_fintype hQ C' hCQ hxCurr).1
    rwa [hvec_norm, hCvec_norm] at h
  have hhi : ‖S₁.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 +
      lam * ‖S₂.toEuclideanLin ((W_k * L).toEuclideanLin xPrev)‖ ^ 2 ≤
      ‖C' * Q‖ ^ 2 *
        (‖A.toEuclideanLin xPrev - b‖ ^ 2 + lam * ‖(W_k * L).toEuclideanLin xPrev‖ ^ 2) := by
    have h := (sq_minPosSingularValue_mul_norm_sq_le_of_isUnitaryCols_fintype hQ C' hCQ hxPrev).2
    rwa [hvec_norm, hCvec_norm] at h
  have hratio : (‖C' * Q‖ ^ 2 - (C' * Q).minPosSingularValue ^ 2) /
      (C' * Q).minPosSingularValue ^ 2 ≤
      ((‖S₁.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 +
          lam * ‖S₂.toEuclideanLin ((W_k * L).toEuclideanLin xPrev)‖ ^ 2) -
        (‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
          lam * ‖S₂.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2)) /
        (‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
          lam * ‖S₂.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2) := by
    rwa [posCondNumber_def, div_pow, div_sub_one hk₂_pos.ne'] at hrel
  have hq0_dec : ‖A.toEuclideanLin xCurr - b‖ ^ 2 + lam * ‖(W_k * L).toEuclideanLin xCurr‖ ^ 2 ≤
      ‖A.toEuclideanLin xPrev - b‖ ^ 2 + lam * ‖(W_k * L).toEuclideanLin xPrev‖ ^ 2 :=
    monotone_of_two_sided_bound
      (fun x ↦ ‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖(W_k * L).toEuclideanLin x‖ ^ 2)
      (fun x ↦ ‖S₁.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 +
        lam * ‖S₂.toEuclideanLin ((W_k * L).toEuclideanLin x)‖ ^ 2)
      hk₁_pos hk₂_pos hlo hhi hq_pos hratio
  have hdom : f xCurr ≤ irwMajorantQuad A b lam L W_k c_k xCurr := hmaj.2.1 xCurr
  have htan : irwMajorantQuad A b lam L W_k c_k xPrev = f xPrev := hmaj.2.2.1
  rw [irwMajorantQuad_def] at hdom htan
  linarith

/-- **Corollary 3 (lines 421–425, repaired global sketching bound)**: taking `Q = 1` on
`Fin m ⊕ Fin d` (`0 < m + d`) gives the global S&S-IRW-FCMRH / S&S-IRW-FLSLU descent bound
with `C = Matrix.fromBlocks S₁ 0 0 S₂`. -/
theorem sketched_irw_variational_monotone {m d n s₁ s₂ : ℕ} (hmd : 0 < m + d)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam)
    (L : Matrix (Fin d) (Fin n) ℝ) (W_k : Matrix (Fin d) (Fin d) ℝ) (c_k : ℝ)
    (S₁ : Matrix (Fin s₁) (Fin m) ℝ) (S₂ : Matrix (Fin s₂) (Fin d) ℝ)
    {xPrev xCurr : EuclideanSpace ℝ (Fin n)}
    (hmaj : IsQuadTangentMajorant f (irwMajorantQuad A b lam L W_k c_k) xPrev) :
    let C := Matrix.fromBlocks S₁ 0 0 S₂
    Function.Injective C.mulVec →
      0 < ‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
        lam * ‖S₂.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2 →
      posCondNumber C ^ 2 - 1 ≤
        ((‖S₁.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 +
            lam * ‖S₂.toEuclideanLin ((W_k * L).toEuclideanLin xPrev)‖ ^ 2) -
          (‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
            lam * ‖S₂.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2)) /
          (‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
            lam * ‖S₂.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2) →
      f xCurr ≤ f xPrev := by
  intro C hC hq_pos hrel
  let vec := fun x : EuclideanSpace ℝ (Fin n) ↦
    (WithLp.toLp 2 (Sum.elim (A.toEuclideanLin x - b).ofLp
      (Real.sqrt lam • (W_k * L).toEuclideanLin x).ofLp) :
      EuclideanSpace ℝ (Fin m ⊕ Fin d))
  have hvec_norm (x : EuclideanSpace ℝ (Fin n)) :
      ‖vec x‖ ^ 2 = ‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖(W_k * L).toEuclideanLin x‖ ^ 2 := by
    dsimp only [vec]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hlam, Finset.mul_sum]
  have hCvec_norm (x : EuclideanSpace ℝ (Fin n)) :
      ‖C.toEuclideanLin (vec x)‖ ^ 2 =
        ‖S₁.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 +
          lam * ‖S₂.toEuclideanLin ((W_k * L).toEuclideanLin x)‖ ^ 2 := by
    dsimp only [C, vec]
    rw [norm_fromBlocks_zero_toEuclideanLin_sq, map_smul, norm_smul, Real.norm_of_nonneg
      (Real.sqrt_nonneg lam), mul_pow, Real.sq_sqrt hlam]
  generalize hC_eq : C = C'
  generalize hvec_eq : vec = vec'
  rw [hC_eq] at hCvec_norm hC hrel
  rw [hvec_eq] at hvec_norm hCvec_norm
  have hne_idx : Nonempty (Fin m ⊕ Fin d) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨Sum.inr ⟨0, by omega⟩⟩
    · exact ⟨Sum.inl ⟨0, hm⟩⟩
  obtain ⟨i₀⟩ := hne_idx
  have hC_ne : C' ≠ 0 := by
    intro h0
    have h : C' *ᵥ (0 : Fin m ⊕ Fin d → ℝ) = C' *ᵥ Pi.single i₀ 1 := by
      rw [h0, Matrix.zero_mulVec, Matrix.zero_mulVec]
    have h1 : (0 : Fin m ⊕ Fin d → ℝ) = Pi.single i₀ 1 := hC h
    exact absurd (congr_fun h1 i₀) (by simp)
  have hinj_lin : Function.Injective C'.toEuclideanLin := by
    intro a b hab
    apply WithLp.ofLp_injective 2
    exact hC (congrArg WithLp.ofLp hab)
  have hk₂_pos : 0 < C'.minPosSingularValue ^ 2 :=
    sq_pos_of_pos (minPosSingularValue_pos_iff.mpr hC_ne)
  have hk₁_pos : 0 < ‖C'‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hC_ne)
  have hlo : C'.minPosSingularValue ^ 2 *
      (‖A.toEuclideanLin xCurr - b‖ ^ 2 + lam * ‖(W_k * L).toEuclideanLin xCurr‖ ^ 2) ≤
      ‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
        lam * ‖S₂.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2 := by
    rw [← hvec_norm, ← hCvec_norm,
      minPosSingularValue_eq_minSingularValue_of_injective hinj_lin]
    exact sq_minSingularValue_mul_norm_sq_le C' (vec' xCurr)
  have hhi : ‖S₁.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 +
      lam * ‖S₂.toEuclideanLin ((W_k * L).toEuclideanLin xPrev)‖ ^ 2 ≤
      ‖C'‖ ^ 2 *
        (‖A.toEuclideanLin xPrev - b‖ ^ 2 + lam * ‖(W_k * L).toEuclideanLin xPrev‖ ^ 2) := by
    rw [← hvec_norm, ← hCvec_norm, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (C'.l2_opNorm_mulVec (vec' xPrev)) 2
  have hratio : (‖C'‖ ^ 2 - C'.minPosSingularValue ^ 2) / C'.minPosSingularValue ^ 2 ≤
      ((‖S₁.toEuclideanLin (A.toEuclideanLin xPrev - b)‖ ^ 2 +
          lam * ‖S₂.toEuclideanLin ((W_k * L).toEuclideanLin xPrev)‖ ^ 2) -
        (‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
          lam * ‖S₂.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2)) /
        (‖S₁.toEuclideanLin (A.toEuclideanLin xCurr - b)‖ ^ 2 +
          lam * ‖S₂.toEuclideanLin ((W_k * L).toEuclideanLin xCurr)‖ ^ 2) := by
    rwa [posCondNumber_def, div_pow, div_sub_one hk₂_pos.ne'] at hrel
  have hq0_dec : ‖A.toEuclideanLin xCurr - b‖ ^ 2 + lam * ‖(W_k * L).toEuclideanLin xCurr‖ ^ 2 ≤
      ‖A.toEuclideanLin xPrev - b‖ ^ 2 + lam * ‖(W_k * L).toEuclideanLin xPrev‖ ^ 2 :=
    monotone_of_two_sided_bound
      (fun x ↦ ‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖(W_k * L).toEuclideanLin x‖ ^ 2)
      (fun x ↦ ‖S₁.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 +
        lam * ‖S₂.toEuclideanLin ((W_k * L).toEuclideanLin x)‖ ^ 2)
      hk₁_pos hk₂_pos hlo hhi hq_pos hratio
  have hdom : f xCurr ≤ irwMajorantQuad A b lam L W_k c_k xCurr := hmaj.2.1 xCurr
  have htan : irwMajorantQuad A b lam L W_k c_k xPrev = f xPrev := hmaj.2.2.1
  rw [irwMajorantQuad_def] at hdom htan
  linarith

end Corollary3

/-! ### 9. Concrete end-to-end IRW-FCMRH monotonicity witness -/

section ConcreteDescentWitness

/-- **Concrete end-to-end witness for `irw_fcmrh_variational_monotone`**: on a smoothed `ℓ₁`
regularization problem (`p = 1`, `tau = 1`, `lam = 1`, `A = 1`, `L = 1`, `b = (5, 0)`, `x₀ = 0`)
with non-identity preconditioning `P 0 = [[1, 0], [3 / 4, 1]]`, `flexHessRun` at `k = 1` runs
without breakdown (`stopped = false`), produces `st.V = 1` and `L_lu * U_lu = W_k * L * st.Z`,
satisfies all hypotheses of `irw_fcmrh_variational_monotone` with
`posCondNumber C ^ 2 - 1 = 9 / 16 ≤ 16 / 25 = (qHat₀ x₀ - qHat₀ x₁) / qHat₀ x₁`, derives
`f x₁ ≤ f x₀` via `irw_fcmrh_variational_monotone`, and achieves strict descent `f x₁ < f x₀`. -/
theorem exists_irw_fcmrh_descent_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 0]
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let lam : ℝ := 1
    let W_k : Matrix (Fin 2) (Fin 2) ℝ := lpWeightDiag 1 1 (L.toEuclideanLin x₀)
    let c_k : ℝ := lam * (lpSmoothReg 1 1 L x₀ - ‖(W_k * L).toEuclideanLin x₀‖ ^ 2)
    let P : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun k ↦ if k = 0 then Matrix.of ![![1, 0], ![3 / 4, 1]] else 1
    let st₀ := flexHessRun A b.ofLp 0 P 0
    let st := flexHessRun A b.ofLp x₀.ofLp P 1
    let L_lu : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![3 / 4]]
    let U_lu : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let C := Matrix.fromBlocks st.V.pinv 0 0 L_lu.pinv
    let qHat₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      ‖st.V.pinv.toEuclideanLin (A.toEuclideanLin x - b)‖ ^ 2 +
        lam * ‖L_lu.pinv.toEuclideanLin ((W_k * L).toEuclideanLin x)‖ ^ 2
    let x₁ : EuclideanSpace ℝ (Fin 2) := st.Z.toEuclideanLin (WithLp.toLp 2 ![80 / 41])
    let f := variationalObj A b lam (lpSmoothReg 1 1 L)
    st.stopped = false ∧
      IsQuadTangentMajorant f (irwMajorantQuad A b lam L W_k c_k) x₀ ∧
      L_lu * U_lu = W_k * L * st.Z ∧
      IsUnitLowerTrap ((1 : Equiv.Perm (Fin 2)).permMatrix ℝ * L_lu) ∧
      x₀ ∈ LinearMap.range st₀.Z.toEuclideanLin ∧
      x₁ ∈ LinearMap.range st.Z.toEuclideanLin ∧
      posCondNumber C ^ 2 - 1 = 9 / 16 ∧
      0 < qHat₀ x₁ ∧
      posCondNumber C ^ 2 - 1 ≤ (qHat₀ x₀ - qHat₀ x₁) / qHat₀ x₁ ∧
      f x₁ ≤ f x₀ ∧ f x₁ < f x₀ := by
  intro A L b x₀ lam W_k c_k P st₀ st L_lu U_lu C qHat₀ x₁ f
  have hmaj := (isQuadTangentMajorant_lpSmoothReg A b (by norm_num : (0 : ℝ) ≤ lam)
    one_pos (by norm_num) one_ne_zero L x₀).2
  have hWk_eq : W_k = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W_k, L, x₀, lpWeightDiag_def]
  have hr₀ : b.ofLp - A *ᵥ x₀.ofLp = ![5, 0] := by
    ext i; fin_cases i <;> simp [A, b, x₀]
  have hr₀_ne : b.ofLp - A *ᵥ x₀.ofLp ≠ 0 := by
    rw [hr₀]; intro h; have h0 := congr_fun h 0; simp at h0
  have hp0 : ∀ h : 0 < 2, (1 : Equiv.Perm (Fin 2)) *
      Equiv.swap ⟨0, h⟩ (pivotArgmax (b.ofLp - A *ᵥ x₀.ofLp) 1 ⟨0, h⟩) = 1 := fun h ↦ by
    rw [show (⟨0, h⟩ : Fin 2) = 0 from rfl,
      show pivotArgmax (b.ofLp - A *ᵥ x₀.ofLp) 1 0 = 0 from
        pivotArgmax_eq_of_unique_max (Fin.zero_le 0) fun j _ hle ↦ by
          rw [hr₀] at hle; fin_cases j <;> [rfl; (simp at hle; norm_num at hle)],
      Equiv.swap_self, show Equiv.refl (Fin 2) = 1 from rfl, mul_one]
  have hv₀ : (5 : ℝ)⁻¹ • (![5, 0] : Fin 2 → ℝ) = ![1, 0] := by
    ext i; fin_cases i <;> simp
  have hPz : P 0 *ᵥ ![1, 0] = ![1, 3 / 4] := by
    ext i; fin_cases i <;> simp [P, mulVec, dotProduct, Fin.sum_univ_two]
  have hst0 : flexHessRun A b.ofLp x₀.ofLp P 0 =
      { p := 1, beta := 5, V := appendCol 0 ![1, 0], Z := 0, H := 0,
        zNext := ![1, 3 / 4], stopped := false } := by
    rw [flexHessRun_zero]
    change (let r₀ := b.ofLp - A *ᵥ x₀.ofLp
      if hr : 0 < 2 ∧ r₀ ≠ 0 then
        let p₀ := (1 : Equiv.Perm (Fin 2)) * Equiv.swap ⟨0, hr.1⟩ (pivotArgmax r₀ 1 ⟨0, hr.1⟩)
        let β := r₀ (p₀ ⟨0, hr.1⟩); let v₀ := β⁻¹ • r₀
        ({ p := p₀, beta := β, V := appendCol 0 v₀, Z := 0, H := 0,
           zNext := P 0 *ᵥ v₀, stopped := false } : FlexHessState 2 0)
      else _) = _
    rw [dite_eq_left_of_eq_true (eq_true ⟨by decide, hr₀_ne⟩)]
    dsimp only
    rw [hp0 (by decide), show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hr₀]
    simp [hv₀, hPz]
  have hwStart : A *ᵥ (![1, 3 / 4] : Fin 2 → ℝ) = ![1, 3 / 4] := by simp [A]
  have hwFinal : elimVec 1 (appendCol (0 : Matrix (Fin 2) (Fin 0) ℝ) ![1, 0])
      (A *ᵥ (![1, 3 / 4] : Fin 2 → ℝ)) 1 = ![0, 3 / 4] := by
    rw [elimVec_succ, elimVec_zero]
    change ((if hsr : 0 < 1 then if hsm : 0 < 2 then _ else _ else _) : ℝ × (Fin 2 → ℝ)).2 = _
    rw [dite_eq_left_of_eq_true (eq_true Nat.zero_lt_one),
      dite_eq_left_of_eq_true (eq_true (by decide)),
      show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = Fin.last 0 from rfl,
      show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, col_appendCol_last, hwStart]
    ext i; fin_cases i <;> simp
  have hwFinal_ne : (![0, 3 / 4] : Fin 2 → ℝ) ≠ 0 := by
    intro h; have h1 := congr_fun h 1; simp at h1
  have hw_cond : 1 < 2 ∧
      elimVec 1 (appendCol (0 : Matrix (Fin 2) (Fin 0) ℝ) ![1, 0])
        (A *ᵥ (![1, 3 / 4] : Fin 2 → ℝ)) 1 ≠ 0 := by
    rw [hwFinal]; exact ⟨by decide, hwFinal_ne⟩
  have hp1 : pivotArgmax (![0, 3 / 4] : Fin 2 → ℝ) 1 1 = 1 := by
    refine pivotArgmax_eq_of_unique_max le_rfl fun j hj _ ↦ ?_
    fin_cases j <;> [simp at hj; rfl]
  have hv1 : ((3 / 4 : ℝ)⁻¹ • (![0, 3 / 4] : Fin 2 → ℝ)) = ![0, 1] := by
    ext i; fin_cases i <;> simp
  have hst_stop_and_VZ : st.stopped = false ∧ st.V = 1 ∧ st.Z = L_lu := by
    dsimp only [st]
    rw [flexHessRun_succ, hst0]
    change (let s := if false = true then _ else
      let w₀ := A *ᵥ (![1, 3 / 4] : Fin 2 → ℝ)
      let c : Fin 1 → ℝ := _
      let wF := elimVec 1 (appendCol 0 ![1, 0]) w₀ 1
      if h : 1 < 2 ∧ wF ≠ 0 then
        let p' := (1 : Equiv.Perm (Fin 2)) * Equiv.swap ⟨1, h.1⟩ (pivotArgmax wF 1 ⟨1, h.1⟩)
        let hSub := wF (p' ⟨1, h.1⟩); let vNext := hSub⁻¹ • wF
        ({ p := p', beta := 5, V := appendCol (appendCol 0 ![1, 0]) vNext,
           Z := appendCol 0 ![1, 3 / 4], H := extendHessenberg 0 c hSub,
           zNext := P 1 *ᵥ vNext, stopped := false } : FlexHessState 2 1)
      else _
      s.stopped = false ∧ s.V = 1 ∧ s.Z = L_lu)
    rw [ite_eq_right_iff.mpr fun h ↦ Bool.noConfusion h]
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hw_cond)]
    dsimp only
    simp only [hwFinal]
    rw [show (⟨1, hw_cond.1⟩ : Fin 2) = 1 from rfl, hp1, Equiv.swap_self,
      show Equiv.refl (Fin 2) = 1 from rfl, mul_one,
      show ((![0, 3 / 4] : Fin 2 → ℝ) ((1 : Equiv.Perm (Fin 2)) 1)) = 3 / 4 from rfl, hv1]
    exact ⟨trivial, by ext i j; fin_cases i <;> fin_cases j <;> rfl,
      by ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
  obtain ⟨hst_stop, hV_eq, hZ_eq⟩ := hst_stop_and_VZ
  have hL_trap : IsUnitLowerTrap ((1 : Equiv.Perm (Fin 2)).permMatrix ℝ * L_lu) := by
    have hone : (1 : Equiv.Perm (Fin 2)).permMatrix ℝ * L_lu = L_lu := by
      ext i j; rw [permMatrix_mul_apply]; rfl
    rw [hone, isUnitLowerTrap_iff]
    refine ⟨fun i j hij ↦ ?_, fun j _ ↦ ?_⟩
    · fin_cases j; simp at hij
    · fin_cases j; rfl
  have hL_inj : Function.Injective L_lu.mulVec :=
    mulVec_injective_of_permMatrix_mul_isUnitLowerTrap (by decide) hL_trap
  have hLU : L_lu * U_lu = W_k * L * st.Z := by
    rw [hWk_eq, hZ_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [L_lu, U_lu, L, Matrix.mul_apply]
  have hx₀_mem : x₀ ∈ LinearMap.range st₀.Z.toEuclideanLin := ⟨0, by simp [x₀]⟩
  have hx₁_mem : x₁ ∈ LinearMap.range st.Z.toEuclideanLin := ⟨WithLp.toLp 2 ![80 / 41], rfl⟩
  have hVpinv_eq : st.V.pinv = 1 := by rw [hV_eq, pinv_one]
  have hVpinv_ne : st.V.pinv ≠ 0 := by rw [hVpinv_eq]; exact one_ne_zero
  have hL_ne : L_lu ≠ 0 := by
    intro h0; have h00 := congr_fun (congr_fun h0 0) 0; simp [L_lu] at h00
  have hLpinv_ne : L_lu.pinv ≠ 0 := by
    intro h0; have h := mul_pinv_mul_self L_lu; rw [h0, Matrix.mul_zero, Matrix.zero_mul] at h
    exact hL_ne h.symm
  have h1_norm : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]; simp
  have h1_min : (1 : Matrix (Fin 2) (Fin 2) ℝ).minPosSingularValue = 1 := by
    have h1_cond : posCondNumber (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      rw [posCondNumber_eq_l2CondNumber_of_isUnit isUnit_one, l2CondNumber_one]
    have h1_min_ne : (1 : Matrix (Fin 2) (Fin 2) ℝ).minPosSingularValue ≠ 0 :=
      (minPosSingularValue_pos_iff.mpr one_ne_zero).ne'
    rw [posCondNumber_def, h1_norm, div_eq_one_iff_eq h1_min_ne] at h1_cond
    exact h1_cond.symm
  have hL_apply_norm (v : EuclideanSpace ℝ (Fin 1)) :
      ‖L_lu.toEuclideanLin v‖ = (5 / 4 : ℝ) * ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_one]
    simp only [L_lu, toEuclideanLin, toLpLin_apply, mulVec, dotProduct,
      Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    ring
  have hL_norm : ‖L_lu‖ = 5 / 4 := by
    rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_eq_of_bounds (by norm_num)
      (fun v ↦ (hL_apply_norm v).le) fun N _ hbound ↦ ?_
    have h1 := hbound (WithLp.toLp 2 ![1])
    change ‖L_lu.toEuclideanLin (WithLp.toLp 2 ![1])‖ ≤
      N * ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))‖ at h1
    have hv1 : ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp
    rwa [hL_apply_norm, hv1, mul_one, mul_one] at h1
  have hLpinv_min : L_lu.pinv.minPosSingularValue = 4 / 5 := by
    rw [Matrix.minPosSingularValue_pinv L_lu, hL_norm]; norm_num
  have hLpinv_norm : ‖L_lu.pinv‖ = 4 / 5 := by
    rw [← singularValues_zero_pinv_eq_l2_opNorm L_lu,
      singularValues_last_pinv_eq_minPosSingularValue (k := 0) hL_inj, hLpinv_min]
  have hC_cond : posCondNumber C ^ 2 - 1 = 9 / 16 := by
    dsimp only [C]
    rw [posCondNumber_fromBlocks_zero_sq hVpinv_ne hLpinv_ne, hVpinv_eq, h1_norm, h1_min,
      hLpinv_norm, hLpinv_min]
    norm_num
  have hq0 : qHat₀ x₀ = 25 := by
    dsimp only [qHat₀, x₀, lam, b, A]
    rw [hVpinv_eq, map_zero, zero_sub, map_zero, map_zero, norm_zero,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [toEuclideanLin]; norm_num
  have hWLx₁ : (W_k * L).toEuclideanLin x₁ = L_lu.toEuclideanLin (WithLp.toLp 2 ![80 / 41]) := by
    dsimp only [x₁]; rw [hWk_eq, hZ_eq]; simp [L, toEuclideanLin]
  have hq1 : qHat₀ x₁ = 625 / 41 := by
    dsimp only [qHat₀]
    rw [hVpinv_eq, hWLx₁, pinv_toEuclideanLin_self_of_mulVec_injective hL_inj]
    dsimp only [x₁, A, b, lam]
    rw [hZ_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_one]
    simp [L_lu, toEuclideanLin, toLpLin_apply]
    norm_num
  have hq1_pos : 0 < qHat₀ x₁ := by rw [hq1]; norm_num
  have hrel_eq : (qHat₀ x₀ - qHat₀ x₁) / qHat₀ x₁ = 16 / 25 := by
    rw [hq0, hq1]; norm_num
  have hrel : posCondNumber C ^ 2 - 1 ≤ (qHat₀ x₀ - qHat₀ x₁) / qHat₀ x₁ := by
    rw [hC_cond, hrel_eq]; norm_num
  have hf_le : f x₁ ≤ f x₀ :=
    irw_fcmrh_variational_monotone (d := 2) (n := 2) (j := 0) (k := 1)
      one_pos (by decide) le_rfl (by decide) f A b P (by norm_num) L W_k c_k
      (1 : Equiv.Perm (Fin 2)) L_lu U_lu hst_stop hmaj hLU hL_trap hx₀_mem hx₁_mem
      hq1_pos hrel
  have hf_lt : f x₁ < f x₀ := by
    have hf0 : f x₀ = 29 := by
      dsimp only [f, A, b, lam, L, x₀]
      rw [variationalObj_def, lpSmoothReg_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp [toEuclideanLin]; norm_num
    have hx₁_coords : x₁ = WithLp.toLp 2 ![80 / 41, 60 / 41] := by
      apply WithLp.ofLp_injective 2; ext i
      fin_cases i <;> (dsimp only [x₁]; rw [hZ_eq]; simp [L_lu, toEuclideanLin, toLpLin_apply])
      norm_num
    have hr0 : ((80 / 41 : ℝ) ^ 2 + 1 ^ 2) ^ ((1 : ℝ) / 2) ≤ 3 := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hr1 : ((60 / 41 : ℝ) ^ 2 + 1 ^ 2) ^ ((1 : ℝ) / 2) ≤ 3 := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hf1 : f x₁ ≤ 39397 / 1681 := by
      dsimp only [f, A, b, lam, L]
      rw [hx₁_coords, variationalObj_def, lpSmoothReg_def, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, WithLp.ofLp_sub,
        WithLp.ofLp_toLp, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      linarith
    linarith
  exact ⟨hst_stop, hmaj, hLU, hL_trap, hx₀_mem, hx₁_mem, hC_cond, hq1_pos, hrel, hf_le, hf_lt⟩

end ConcreteDescentWitness

end Papers.arxiv_2510_18853
