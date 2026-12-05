module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Wang, Lei-Hong Zhang, Ren-Cang Li, "An
   NEPv Approach for Feature Selection via Orthogonal OCCA with the (2,1)-norm Regularization",
   arXiv:2502.18633v1, https://arxiv.org/abs/2502.18633v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18633.Defs
public import PaperLib.Analysis.Matrix.StiefelTraceOptimization
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Model Equivalence, PEB-FS Non-Monotonicity, and Convex Composition Structure

Formalization of Sections 1, 2, and 3.1 (together with Remark 3.2) of Wang, Zhang, and Li,
*An NEPv Approach for Feature Selection via Orthogonal OCCA with the `(2,1)`-norm Regularization*
(`arXiv:2502.18633`):

1. **Centering and scatter positive semidefiniteness**: symmetry, idempotence, and positive
   semidefiniteness of `centeringMatrix p`, and positive semidefiniteness of `scatterA X`.
2. **OLSR intercept elimination and trace reformulation**: exact quadratic decomposition in the
   intercept vector `b`, optimality of the centered intercept, and equivalence between
   `olsrCenteredObj` and `olsrTraceObj`.
3. **OLSR-OS optimal scaling and equivalence with OCCA**: intercept elimination for OLSR-OS,
   exact minimization over the scaling parameter `γ`, attainment at `optimalScaling A D P`, and
   scale invariance of `occaObj` under nonzero rescalings `c • X`.
4. **OLSR-OS21 vs. OCCA21 and Remark 3.2**: equivalence of `(2,1)`-regularized OLSR-OS and OCCA21
   via `optimalScaling`, and convexity of the negated objective composition kernel.
5. **PEB-FS augmented trace rewrite and non-monotonicity counterexample**: diagonal inverse-norm
   trace identity for `Matrix.rowL2L1Norm`, augmented orthogonal trace identity for `olsrOS21Obj`,
   and an explicit `2 × 1` witness where the SVD update of `R(P⁽⁰⁾)` strictly increases
   `olsrOS21Obj`.
6. **Trace representation of `‖P‖_{2,1}`, convexity, and subgradient/gradient bounds**:
   rank-one projector trace identities, composition representation of `occa21Obj` and
   `occa21EpsObj`, convexity of `convexPhi` and `convexPhiEps` on `ℝ_{++} × ℝ × ℝ_+^n`, and
   exact supporting affine lower bounds.

## Source correspondence

- `OLSRL21V2.tex` (`arXiv:2502.18633`), Sections 1, 2.1, 2.2, 3.1,
  and Remark 3.2.
-/

public section

namespace Papers.arxiv_2502_18633

open Matrix
open scoped Matrix.Norms.L2Operator

/-! ### 1. Centering and scatter PSD properties -/

/-- The `p × p` centering matrix `C_p` is symmetric. -/
theorem centeringMatrix_isSymm (p : ℕ) : (centeringMatrix p).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, centeringMatrix_apply, eq_comm]

/-- For `p > 0`, the centering matrix `C_p` is idempotent: `C_p * C_p = C_p`. -/
theorem centeringMatrix_mul_self {p : ℕ} (hp : 0 < p) :
    centeringMatrix p * centeringMatrix p = centeringMatrix p := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  ext i j
  simp only [Matrix.mul_apply, centeringMatrix_apply]
  have hsum :
      ∑ k : Fin p,
        ((if i = k then (1 : ℝ) else 0) - (p : ℝ)⁻¹) *
          ((if k = j then (1 : ℝ) else 0) - (p : ℝ)⁻¹) =
      (∑ k : Fin p, (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)) -
        (∑ k : Fin p, (if i = k then (1 : ℝ) else 0) * (p : ℝ)⁻¹) -
        (∑ k : Fin p, (p : ℝ)⁻¹ * (if k = j then (1 : ℝ) else 0)) +
        ∑ _k : Fin p, (p : ℝ)⁻¹ * (p : ℝ)⁻¹ := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hsum]
  have h1 :
      (∑ k : Fin p, (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)) =
        if i = j then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h2 : (∑ k : Fin p, (if i = k then (1 : ℝ) else 0) * (p : ℝ)⁻¹) = (p : ℝ)⁻¹ := by
    simp
  have h3 : (∑ k : Fin p, (p : ℝ)⁻¹ * (if k = j then (1 : ℝ) else 0)) = (p : ℝ)⁻¹ := by
    simp
  have h4 : (∑ _k : Fin p, (p : ℝ)⁻¹ * (p : ℝ)⁻¹) = (p : ℝ)⁻¹ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [h1, h2, h3, h4]
  ring

/-- For `p > 0`, the centering matrix `C_p` is symmetric positive semidefinite. -/
theorem centeringMatrix_posSemidef {p : ℕ} (hp : 0 < p) : (centeringMatrix p).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (centeringMatrix p)
  rwa [conjTranspose_eq_transpose_of_trivial, (centeringMatrix_isSymm p).eq,
    centeringMatrix_mul_self hp] at h

/-- For `p > 0`, the sample scatter matrix `A = X * C_p * Xᵀ` is positive semidefinite. -/
theorem scatterA_posSemidef {n p : ℕ} (hp : 0 < p) (X : Matrix (Fin n) (Fin p) ℝ) :
    (scatterA X).PosSemidef := by
  rw [scatterA_def]
  simpa [conjTranspose_eq_transpose_of_trivial] using
    (centeringMatrix_posSemidef hp).mul_mul_conjTranspose_same X

/-! ### 2. OLSR intercept elimination and trace reformulation -/

/-- Exact quadratic decomposition of `olsrObj` around the centered residual `olsrCenteredObj`. -/
theorem olsrObj_eq_olsrCenteredObj_add {n p k : ℕ} (hp : 0 < p)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin k) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin k) ℝ) (b : Fin k → ℝ) :
    olsrObj X Y P b =
      olsrCenteredObj X Y P +
        (p : ℝ) * ∑ r : Fin k, (b r + (p : ℝ)⁻¹ * ∑ c : Fin p, (Pᵀ * X - Y) r c) ^ 2 := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [olsrObj_def, olsrCenteredObj_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let m : ℝ := (p : ℝ)⁻¹ * ∑ j : Fin p, (Pᵀ * X - Y) r j
  let d : ℝ := b r + m
  have hcent (c : Fin p) :
      (Pᵀ * X * centeringMatrix p - Y * centeringMatrix p) r c = (Pᵀ * X - Y) r c - m := by
    have hmul :
        (Pᵀ * X * centeringMatrix p - Y * centeringMatrix p) r c =
          ((Pᵀ * X - Y) * centeringMatrix p) r c := by
      rw [Matrix.sub_mul]
    rw [hmul, Matrix.mul_apply]
    simp only [centeringMatrix_apply, mul_sub, mul_ite, mul_one, mul_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
    simp only [m]
    ring
  have hsum_cent :
      ∑ c : Fin p, (Pᵀ * X * centeringMatrix p - Y * centeringMatrix p) r c = 0 := by
    simp only [hcent, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, m]
    field_simp
    ring
  have hterm (c : Fin p) :
      ((Pᵀ * X) r c + b r - Y r c) ^ 2 =
        (Pᵀ * X * centeringMatrix p - Y * centeringMatrix p) r c ^ 2 +
          2 * d * (Pᵀ * X * centeringMatrix p - Y * centeringMatrix p) r c + d ^ 2 := by
    have hlin :
        (Pᵀ * X) r c + b r - Y r c =
          (Pᵀ * X * centeringMatrix p - Y * centeringMatrix p) r c + d := by
      rw [hcent]
      simp only [d, Matrix.sub_apply]
      ring
    rw [hlin]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_cent]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, d, m]
  ring

/-- Eliminating the intercept vector `b` lower-bounds `olsrObj` by `olsrCenteredObj`. -/
theorem olsrObj_ge_olsrCenteredObj {n p k : ℕ} (hp : 0 < p)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin k) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin k) ℝ) (b : Fin k → ℝ) :
    olsrCenteredObj X Y P ≤ olsrObj X Y P b := by
  rw [olsrObj_eq_olsrCenteredObj_add hp]
  have hnonneg :
      0 ≤ (p : ℝ) * ∑ r : Fin k, (b r + (p : ℝ)⁻¹ * ∑ c : Fin p, (Pᵀ * X - Y) r c) ^ 2 := by
    positivity
  linarith

/-- Equality `olsrObj X Y P b = olsrCenteredObj X Y P` holds at the optimal intercept
`b r = -(p : ℝ)⁻¹ * ∑ c, (Pᵀ * X - Y) r c` (correcting the sign of `b` in `(1.1)` prose). -/
theorem olsrObj_eq_olsrCenteredObj_at_optIntercept {n p k : ℕ} (hp : 0 < p)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin k) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin k) ℝ) :
    olsrObj X Y P (fun r ↦ -(p : ℝ)⁻¹ * ∑ c : Fin p, (Pᵀ * X - Y) r c) =
      olsrCenteredObj X Y P := by
  rw [olsrObj_eq_olsrCenteredObj_add hp]
  simp

/-- Trace expansion `‖Pᵀ X C_p - Y C_p‖_F^2 = tr(Pᵀ A P) - 2 tr(Pᵀ D) + tr(Y C_p Yᵀ)`. -/
theorem olsrCenteredObj_eq_olsrTraceObj_add_const {n p k : ℕ} (hp : 0 < p)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin k) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin k) ℝ) :
    olsrCenteredObj X Y P =
      olsrTraceObj (scatterA X) (crossCovD X Y) P + (Y * centeringMatrix p * Yᵀ).trace := by
  let C : Matrix (Fin p) (Fin p) ℝ := centeringMatrix p
  let M : Matrix (Fin k) (Fin p) ℝ := Pᵀ * X * C - Y * C
  have hCt : Cᵀ = C := (centeringMatrix_isSymm p).eq
  have hCC : C * C = C := centeringMatrix_mul_self hp
  have hfrob : olsrCenteredObj X Y P = (M * Mᵀ).trace := by
    rw [olsrCenteredObj_def]
    simp only [M, C, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have hMMt :
      M * Mᵀ =
        Pᵀ * scatterA X * P - Pᵀ * crossCovD X Y - (crossCovD X Y)ᵀ * P + Y * C * Yᵀ := by
    have hMt : Mᵀ = C * Xᵀ * P - C * Yᵀ := by
      simp only [M, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hCt,
        Matrix.mul_assoc]
    dsimp only [M]
    rw [hMt, scatterA_def, crossCovD_def]
    have hCC' : centeringMatrix p * centeringMatrix p = centeringMatrix p := hCC
    have hCt' : (centeringMatrix p)ᵀ = centeringMatrix p := hCt
    simp only [C, Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (centeringMatrix p) (centeringMatrix p), hCC', hCt']
    abel_nf
  have htr_symm : ((crossCovD X Y)ᵀ * P).trace = (Pᵀ * crossCovD X Y).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hfrob, hMMt, olsrTraceObj_def]
  simp only [Matrix.trace_add, Matrix.trace_sub, htr_symm]
  ring

/-! ### 3. OLSR-OS optimal scaling and equivalence with OCCA -/

/-- Exact intercept elimination for OLSR-OS (`eq:opt-OLSR-OS` to `eq:opt-OLSR-OS'`). -/
theorem olsrOS_intercept_elim {n p k : ℕ} (hp : 0 < p)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin k) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin k) ℝ) (b : Fin k → ℝ) (γ : ℝ) :
    olsrObj (γ • X) Y P (γ • b) =
      olsrOSObj (scatterA X) (crossCovD X Y) P γ + (Y * centeringMatrix p * Yᵀ).trace +
        (p : ℝ) * ∑ r : Fin k,
          (γ * b r + (p : ℝ)⁻¹ * ∑ c : Fin p, (Pᵀ * (γ • X) - Y) r c) ^ 2 := by
  rw [olsrObj_eq_olsrCenteredObj_add hp, olsrCenteredObj_eq_olsrTraceObj_add_const hp]
  have htrace :
      olsrTraceObj (scatterA (γ • X)) (crossCovD (γ • X) Y) P =
        olsrOSObj (scatterA X) (crossCovD X Y) P γ := by
    rw [olsrTraceObj_def, olsrOSObj_def, scatterA_def, scatterA_def, crossCovD_def, crossCovD_def]
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul]
    ring
  rw [htrace]
  simp only [Pi.smul_apply, smul_eq_mul]

/-- For `A ⪰ 0` with `rank(A) > n - k` (`k > 0`) and `P ∈ 𝕆^{n × k}`, the OLSR-OS objective is
bounded below by `-occaObj A D P`. -/
theorem olsrOSObj_ge_neg_occaObj {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {D : Matrix (Fin n) (Fin k) ℝ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) (hk : 0 < k) (hrank : n - k < A.rank)
    (γ : ℝ) :
    -occaObj A D P ≤ olsrOSObj A D P γ := by
  have ha_pos : 0 < (Pᵀ * A * P).trace :=
    Matrix.trace_transpose_mul_posSemidef_pos_of_rank_gt hA hP hk (by simpa using hrank)
  have ha_ne : (Pᵀ * A * P).trace ≠ 0 := ha_pos.ne'
  have hdiff :
      olsrOSObj A D P γ - (-occaObj A D P) =
        (Pᵀ * A * P).trace * (γ - (Pᵀ * D).trace / (Pᵀ * A * P).trace) ^ 2 := by
    rw [olsrOSObj_def, occaObj_def]
    field_simp
    ring
  have hnonneg :
      0 ≤ (Pᵀ * A * P).trace * (γ - (Pᵀ * D).trace / (Pᵀ * A * P).trace) ^ 2 := by
    positivity
  linarith

/-- At `γ = optimalScaling A D P`, `olsrOSObj A D P γ` equals `-occaObj A D P`. -/
theorem olsrOSObj_at_optimalScaling {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin k) ℝ)
    (P : Matrix (Fin n) (Fin k) ℝ) :
    olsrOSObj A D P (optimalScaling A D P) = -occaObj A D P := by
  rw [olsrOSObj_def, optimalScaling_def, occaObj_def]
  by_cases ha : (Pᵀ * A * P).trace = 0
  · simp [ha]
  · field_simp
    ring

/-- The OCCA objective is invariant under nonzero scaling `X ↦ c • X` of the data matrix. -/
theorem occaObj_scale_invariant {n p k : ℕ} {c : ℝ} (hc : c ≠ 0)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin k) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin k) ℝ) :
    occaObj (scatterA (c • X)) (crossCovD (c • X) Y) P =
      occaObj (scatterA X) (crossCovD X Y) P := by
  have hA : scatterA (c • X) = (c ^ 2) • scatterA X := by
    rw [scatterA_def, scatterA_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul]
    ring_nf
  have hD : crossCovD (c • X) Y = c • crossCovD X Y := by
    rw [crossCovD_def, crossCovD_def, Matrix.smul_mul, Matrix.smul_mul]
  rw [occaObj_def, occaObj_def, hA, hD]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  by_cases ha : (Pᵀ * scatterA X * P).trace = 0
  · simp [ha]
  · field_simp

/-! ### 4. OLSR-OS21 vs. OCCA21 and Remark 3.2 -/

/-- Lower bound `-occa21Obj A D α P ≤ olsrOS21Obj A D α P γ` over `γ ∈ ℝ`. -/
theorem olsrOS21Obj_ge_neg_occa21Obj {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {D : Matrix (Fin n) (Fin k) ℝ} (α : ℝ) {P : Matrix (Fin n) (Fin k) ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) (hk : 0 < k) (hrank : n - k < A.rank)
    (γ : ℝ) :
    -occa21Obj A D α P ≤ olsrOS21Obj A D α P γ := by
  have h := olsrOSObj_ge_neg_occaObj (D := D) hA hP hk hrank γ
  rw [olsrOSObj_def, occaObj_def] at h
  rw [olsrOS21Obj_def, occa21Obj_def]
  linarith

/-- At `γ = optimalScaling A D P`, `olsrOS21Obj A D α P γ = -occa21Obj A D α P`. -/
theorem olsrOS21Obj_at_optimalScaling {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin k) ℝ)
    (α : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) :
    olsrOS21Obj A D α P (optimalScaling A D P) = -occa21Obj A D α P := by
  have h := olsrOSObj_at_optimalScaling A D P
  rw [olsrOSObj_def, occaObj_def] at h
  rw [olsrOS21Obj_def, occa21Obj_def]
  linarith

/-- Negated OLSR-OS21 objective `f̃(P, γ) = -g(P, γ)` from Remark 3.2. -/
theorem neg_olsrOS21Obj_eq_tildef {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin k) ℝ)
    (α : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) (γ : ℝ) :
    -olsrOS21Obj A D α P γ =
      -γ ^ 2 * (Pᵀ * A * P).trace + 2 * γ * (Pᵀ * D).trace - α * P.rowL2L1Norm := by
  rw [olsrOS21Obj_def]
  ring

private lemma convexOn_neg_alpha_sum_sqrt {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (ε₀ : ℝ) :
    ConvexOn ℝ {x : ℝ × ℝ × (Fin n → ℝ) | ∀ i : Fin n, 0 ≤ x.2.2 i}
      (fun x ↦ -α * ∑ i : Fin n, Real.sqrt (x.2.2 i + ε₀ ^ 2)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x1, x2, x3⟩ hx ⟨y1, y2, y3⟩ hy a b ha hb _ i
    have hxi := hx i
    have hyi := hy i
    simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    positivity
  · rintro ⟨x1, x2, x3⟩ hx ⟨y1, y2, y3⟩ hy a b ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, neg_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hxi : 0 ≤ x3 i + ε₀ ^ 2 := by have := hx i; positivity
    have hyi : 0 ≤ y3 i + ε₀ ^ 2 := by have := hy i; positivity
    have hcomb :
        a * x3 i + b * y3 i + ε₀ ^ 2 =
          a * (x3 i + ε₀ ^ 2) + b * (y3 i + ε₀ ^ 2) := by
      calc a * x3 i + b * y3 i + ε₀ ^ 2
          = a * x3 i + b * y3 i + (a + b) * ε₀ ^ 2 := by rw [hab, one_mul]
        _ = a * (x3 i + ε₀ ^ 2) + b * (y3 i + ε₀ ^ 2) := by ring
    have hsqrt := Real.strictConcaveOn_sqrt.concaveOn.2 hxi hyi ha hb hab
    simp only [smul_eq_mul] at hsqrt
    rw [hcomb]
    nlinarith

/-- Remark 3.2: for `α ≥ 0` and fixed `γ`, `x ↦ -γ^2 x_1 + 2 γ x_2 - α ∑_i √(x_{i+2})` is
convex on `ℝ^2 × ℝ_+^n`. -/
theorem convexOn_tildefPhi {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (γ : ℝ) :
    ConvexOn ℝ {x : ℝ × ℝ × (Fin n → ℝ) | ∀ i : Fin n, 0 ≤ x.2.2 i}
      (fun x ↦ -γ ^ 2 * x.1 + 2 * γ * x.2.1 - α * ∑ i : Fin n, Real.sqrt (x.2.2 i)) := by
  have hbase := convexOn_neg_alpha_sum_sqrt (n := n) hα 0
  refine ⟨hbase.1, ?_⟩
  rintro ⟨x1, x2, x3⟩ hx ⟨y1, y2, y3⟩ hy a b ha hb hab
  have hsq := hbase.2 hx hy ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, sq, mul_zero, add_zero] at hsq ⊢
  linarith

/-! ### 5. Section 2.2 PEB-FS trace rewrite and non-monotonicity counterexample -/

/-- When every row of `P` is nonzero, `‖P‖_{2,1} = tr(Pᵀ Γ(P) P)` where
`Γ(P) = diag(‖P_{(i,:)}‖_2⁻¹)`. -/
theorem l21Norm_eq_trace_diagonal_inv {n k : ℕ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hP : HasNoZeroRows P) :
    P.rowL2L1Norm = (Pᵀ * Matrix.diagonal (fun i ↦ (P.rowL2Norm i)⁻¹) * P).trace := by
  rw [hasNoZeroRows_iff] at hP
  rw [Matrix.rowL2L1Norm_def]
  have htr :
      (Pᵀ * Matrix.diagonal (fun i ↦ (P.rowL2Norm i)⁻¹) * P).trace =
        ∑ i : Fin n, (P.rowL2Norm i)⁻¹ * ∑ j : Fin k, P i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [htr]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Matrix.rowL2Norm_sq]
  have hne : P.rowL2Norm i ≠ 0 := hP i
  field_simp

/-- Section 2.2 augmented trace identity `eq:g(P,gamma)-rewrite:3` for `Q = [P, P_⊥]`. -/
theorem olsrOS21Obj_eq_augmented_trace {n k m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {D : Matrix (Fin n) (Fin k) ℝ}
    {α γ : ℝ} (hγ : γ ≠ 0) {P : Matrix (Fin n) (Fin k) ℝ} (hP : HasNoZeroRows P)
    (P_perp : Matrix (Fin n) (Fin m) ℝ) :
    let Γ := Matrix.diagonal (fun i ↦ (P.rowL2Norm i)⁻¹)
    let Q : Matrix (Fin n) (Fin k ⊕ Fin m) ℝ :=
      Matrix.of fun i j ↦ Sum.elim (P i) (P_perp i) j
    let R₂ := (γ / 2) • (A * P_perp) + (α / (2 * γ)) • (Γ * P_perp)
    let R : Matrix (Fin n) (Fin k ⊕ Fin m) ℝ :=
      Matrix.of fun i j ↦ Sum.elim (D i) (R₂ i) j
    olsrOS21Obj A D α P γ =
      (Qᵀ * (γ ^ 2 • A + α • Γ) * Q).trace - 2 * γ * (Qᵀ * R).trace := by
  intro Γ Q R₂ R
  let M : Matrix (Fin n) (Fin n) ℝ := γ ^ 2 • A + α • Γ
  have hQMQ :
      (Qᵀ * M * Q).trace = (Pᵀ * M * P).trace + (P_perpᵀ * M * P_perp).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Matrix.mul_apply,
      Matrix.transpose_apply, Q, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  have hQR :
      (Qᵀ * R).trace = (Pᵀ * D).trace + (P_perpᵀ * R₂).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Matrix.mul_apply,
      Matrix.transpose_apply, Q, R, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  have hPMP :
      (Pᵀ * M * P).trace = γ ^ 2 * (Pᵀ * A * P).trace + α * P.rowL2L1Norm := by
    simp only [M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, l21Norm_eq_trace_diagonal_inv hP, Γ]
  have hPpR₂ :
      2 * γ * (P_perpᵀ * R₂).trace = (P_perpᵀ * M * P_perp).trace := by
    simp only [M, R₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
    field_simp
  rw [olsrOS21Obj_def, hQMQ, hQR, hPMP, ← hPpR₂]
  ring

/-- Explicit `n = 2, k = 1, γ = 1, α = 2` witness demonstrating that the PEB-FS SVD update of
`R(P⁽⁰⁾)` can strictly increase `olsrOS21Obj` (`eq:g(P,gamma)-rewrite`). -/
theorem pebfs_nonmonotone_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![10, 0; 0, 1]
    let D : Matrix (Fin 2) (Fin 1) ℝ := !![5; 0]
    let P₀ : Matrix (Fin 2) (Fin 1) ℝ := !![3 / 5; 4 / 5]
    let P₀_perp : Matrix (Fin 2) (Fin 1) ℝ := !![4 / 5; -(3 / 5)]
    let Γ₀ := Matrix.diagonal (fun i ↦ (P₀.rowL2Norm i)⁻¹)
    let R₂ := ((1 : ℝ) / 2) • (A * P₀_perp) + ((2 : ℝ) / 2) • (Γ₀ * P₀_perp)
    let R₀ : Matrix (Fin 2) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.of fun i j ↦ Sum.elim (D i) (R₂ i) j
    let s : ℝ := Real.sqrt (363 ^ 2 + 320 ^ 2)
    let P₁ : Matrix (Fin 2) (Fin 1) ℝ := !![363 / s; 320 / s]
    let P₁_perp : Matrix (Fin 2) (Fin 1) ℝ := !![320 / s; -(363 / s)]
    let Q₀ : Matrix (Fin 2) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.of fun i j ↦ Sum.elim (P₀ i) (P₀_perp i) j
    let Q₁ : Matrix (Fin 2) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.of fun i j ↦ Sum.elim (P₁ i) (P₁_perp i) j
    A.PosSemidef ∧
      P₀ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
      Q₀ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1 ⊕ Fin 1) ∧
      HasNoZeroRows P₀ ∧
      P₁ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
      Q₁ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1 ⊕ Fin 1) ∧
      (Q₁ᵀ * R₀).PosSemidef ∧
      (∀ Q ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1 ⊕ Fin 1),
        (Qᵀ * R₀).trace ≤ (Q₁ᵀ * R₀).trace) ∧
      olsrOS21Obj A D 2 P₀ 1 < olsrOS21Obj A D 2 P₁ 1 := by
  intro A D P₀ P₀_perp Γ₀ R₂ R₀ s P₁ P₁_perp Q₀ Q₁
  have hs_sq : s ^ 2 = 234169 := by
    dsimp only [s]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hs_pos : 0 < s := by
    dsimp only [s]
    positivity
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_gt : (483 : ℝ) < s := by
    have h1 : (483 : ℝ) ^ 2 < s ^ 2 := by rw [hs_sq]; norm_num
    nlinarith
  have hA_psd : A.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    · simp only [A, star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hP₀_mem : P₀ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j
    simp [P₀, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hQ₀_mem : Q₀ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1 ⊕ Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q₀, P₀, P₀_perp, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;> norm_num
  have hrow0 : P₀.rowL2Norm 0 = 3 / 5 := by
    rw [Matrix.rowL2Norm_def, Fin.sum_univ_one]
    simpa [P₀] using Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 5)
  have hrow1 : P₀.rowL2Norm 1 = 4 / 5 := by
    rw [Matrix.rowL2Norm_def, Fin.sum_univ_one]
    simpa [P₀] using Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)
  have hP₀_rows : HasNoZeroRows P₀ := by
    rw [hasNoZeroRows_iff]
    intro i; fin_cases i
    · simp [hrow0]
    · simp [hrow1]
  have hP₁_mem : P₁ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j
    simp only [P₁, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply,
      ↓reduceIte]
    field_simp
    linarith
  have hQ₁_orth : Q₁ᵀ * Q₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      { simp only [Q₁, P₁, P₁_perp, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
          Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Matrix.one_apply, reduceCtorEq, ↓reduceIte]
        field_simp
        linarith }
  have hQ₁_mem : Q₁ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1 ⊕ Fin 1) :=
    Matrix.mem_stiefelMatrixSet_iff.mpr (Matrix.isOrthonormalCols_iff.mpr hQ₁_orth)
  have hQ₁R₀_psd : (Q₁ᵀ * R₀).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Q₁, R₀, R₂, P₁, P₁_perp, D, A, P₀_perp, Γ₀, hrow0, hrow1,
          conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.add_apply,
          Matrix.smul_apply, Matrix.diagonal, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero]
      · field_simp
        ring
      · field_simp
        ring
    · simp only [Q₁, R₀, R₂, P₁, P₁_perp, D, A, P₀_perp, Γ₀, hrow0, hrow1, star_trivial,
        dotProduct, mulVec, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, ↓reduceIte, zero_ne_one,
        one_ne_zero]
      have hquad :
          x (Sum.inl 0) *
              ((363 / s * 5 + 320 / s * 0) * x (Sum.inl 0) +
                (363 / s *
                    (1 / 2 * (10 * (4 / 5) + 0 * -(3 / 5)) +
                      2 / 2 * ((3 / 5)⁻¹ * (4 / 5) + 0 * -(3 / 5))) +
                  320 / s *
                    (1 / 2 * (0 * (4 / 5) + 1 * -(3 / 5)) +
                      2 / 2 * (0 * (4 / 5) + (4 / 5)⁻¹ * -(3 / 5)))) *
                  x (Sum.inr 0)) +
            x (Sum.inr 0) *
              ((320 / s * 5 + -(363 / s) * 0) * x (Sum.inl 0) +
                (320 / s *
                    (1 / 2 * (10 * (4 / 5) + 0 * -(3 / 5)) +
                      2 / 2 * ((3 / 5)⁻¹ * (4 / 5) + 0 * -(3 / 5))) +
                  -(363 / s) *
                    (1 / 2 * (0 * (4 / 5) + 1 * -(3 / 5)) +
                      2 / 2 * (0 * (4 / 5) + (4 / 5)⁻¹ * -(3 / 5)))) *
                  x (Sum.inr 0)) =
            (1815 * x (Sum.inl 0) + 1600 * x (Sum.inr 0)) ^ 2 / (1815 * s) +
              (1639183 / 2420) * x (Sum.inr 0) ^ 2 / s := by
        field_simp
        ring
      rw [hquad]
      positivity
  have hQ₁_max :
      ∀ Q ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1 ⊕ Fin 1),
        (Qᵀ * R₀).trace ≤ (Q₁ᵀ * R₀).trace := by
    intro Q hQ
    have hQ_orth : Qᵀ * Q = 1 :=
      Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hQ)
    have hmul_comm : ∀ M : Matrix (Fin 2) (Fin 1 ⊕ Fin 1) ℝ, Mᵀ * M = 1 → M * Mᵀ = 1 := by
      intro M hM
      let e : Fin 2 ≃ Fin 1 ⊕ Fin 1 :=
        (finCongr (by decide : 2 = Fintype.card (Fin 1 ⊕ Fin 1))).trans
          (Fintype.equivFin (Fin 1 ⊕ Fin 1)).symm
      let M' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ M i (e j)
      have hM'_orth : M'ᵀ * M' = 1 := by
        ext i j
        have hij := congrFun (congrFun hM (e i)) (e j)
        simpa [M', Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, e.injective.eq_iff]
          using hij
      have hM'M't : M' * M'ᵀ = 1 := mul_eq_one_comm.mp hM'_orth
      ext i j
      have hij := congrFun (congrFun hM'M't i) j
      have hsum :
          ∑ k : Fin 1 ⊕ Fin 1, M i k * M j k = ∑ k : Fin 2, M i (e k) * M j (e k) :=
        (Fintype.sum_equiv e (fun k ↦ M i (e k) * M j (e k)) (fun k ↦ M i k * M j k)
          fun _ ↦ rfl).symm
      simpa [M', Matrix.mul_apply, Matrix.transpose_apply, hsum] using hij
    have hQ₁Q₁t : Q₁ * Q₁ᵀ = 1 := hmul_comm Q₁ hQ₁_orth
    have hM_orth : (Qᵀ * Q₁)ᵀ * (Qᵀ * Q₁) = 1 := by
      calc (Qᵀ * Q₁)ᵀ * (Qᵀ * Q₁)
          = Q₁ᵀ * (Q * Qᵀ) * Q₁ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = Q₁ᵀ * Q₁ := by rw [hmul_comm Q hQ_orth, Matrix.mul_one]
        _ = 1 := hQ₁_orth
    have hM_norm : ‖Qᵀ * Q₁‖ ≤ 1 := by
      rw [← Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one]
      have hzero : 1 - (Qᵀ * Q₁)ᴴ * (Qᵀ * Q₁) = 0 := by
        rw [conjTranspose_eq_transpose_of_trivial, hM_orth, sub_self]
      rw [hzero]
      exact Matrix.PosSemidef.zero
    calc (Qᵀ * R₀).trace
        = (Qᵀ * (Q₁ * Q₁ᵀ) * R₀).trace := by rw [hQ₁Q₁t, Matrix.mul_one]
      _ = ((Qᵀ * Q₁) * (Q₁ᵀ * R₀)).trace := by simp only [Matrix.mul_assoc]
      _ ≤ (Q₁ᵀ * R₀).trace :=
          Matrix.trace_mul_le_trace_of_opNorm_le_one_of_posSemidef hM_norm hQ₁R₀_psd
  have hval₀ : olsrOS21Obj A D 2 P₀ 1 = 26 / 25 := by
    rw [olsrOS21Obj_def, Matrix.rowL2L1Norm_def, Fin.sum_univ_two, hrow0, hrow1]
    simp only [A, D, P₀, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hrow₁0 : P₁.rowL2Norm 0 = 363 / s := by
    rw [Matrix.rowL2Norm_def, Fin.sum_univ_one]
    simpa [P₁] using Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 363 / s)
  have hrow₁1 : P₁.rowL2Norm 1 = 320 / s := by
    rw [Matrix.rowL2Norm_def, Fin.sum_univ_one]
    simpa [P₁] using Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 320 / s)
  have hval₁ : olsrOS21Obj A D 2 P₁ 1 = 1420090 / 234169 - 2264 / s := by
    rw [olsrOS21Obj_def, Matrix.rowL2L1Norm_def, Fin.sum_univ_two, hrow₁0, hrow₁1]
    simp only [A, D, P₁, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hquad :
        1 ^ 2 * ((363 / s * 10 + 320 / s * 0) * (363 / s) +
            (363 / s * 0 + 320 / s * 1) * (320 / s)) = 1420090 / 234169 := by
      have h1 :
          1 ^ 2 * ((363 / s * 10 + 320 / s * 0) * (363 / s) +
              (363 / s * 0 + 320 / s * 1) * (320 / s)) = 1420090 / s ^ 2 := by
        field_simp
        ring
      rw [h1, hs_sq]
    rw [hquad]
    ring
  have hinc : olsrOS21Obj A D 2 P₀ 1 < olsrOS21Obj A D 2 P₁ 1 := by
    rw [hval₀, hval₁]
    have hbound : (2264 : ℝ) / s < 2264 / 483 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hs_gt
    linarith
  exact ⟨hA_psd, hP₀_mem, hQ₀_mem, hP₀_rows, hP₁_mem, hQ₁_mem, hQ₁R₀_psd, hQ₁_max, hinc⟩

/-! ### 6. Trace representation of `‖P‖_{2,1}`, convexity, and subgradient bounds -/

/-- Squared Euclidean norm of the `i`-th row of `P` equals `tr(Pᵀ e_i e_iᵀ P)`. -/
theorem trace_transpose_rankOneBasis_mul {n k : ℕ} (P : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) :
    (Pᵀ * rankOneBasis n i * P).trace = ∑ j : Fin k, P i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    rankOneBasis_apply, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [sq]
  · intro r _ hri
    simp [hri]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Row `2`-norm identity `‖P_{(i,:)}‖_2 = √(tr(Pᵀ e_i e_iᵀ P))` (`eq:L21->trace`). -/
theorem rowL2Norm_eq_sqrt_trace {n k : ℕ} (P : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) :
    P.rowL2Norm i = Real.sqrt (Pᵀ * rankOneBasis n i * P).trace := by
  rw [Matrix.rowL2Norm_def, trace_transpose_rankOneBasis_mul]

/-- `(2,1)`-norm trace formula `‖P‖_{2,1} = ∑_{i=1}^n √(tr(Pᵀ e_i e_iᵀ P))` (`eq:L21->trace`). -/
theorem l21Norm_eq_sum_sqrt_trace {n k : ℕ} (P : Matrix (Fin n) (Fin k) ℝ) :
    P.rowL2L1Norm = ∑ i : Fin n, Real.sqrt (Pᵀ * rankOneBasis n i * P).trace := by
  rw [Matrix.rowL2L1Norm_def]
  exact Finset.sum_congr rfl fun i _ ↦ rowL2Norm_eq_sqrt_trace P i

/-- Composition representation `f(P) = ϕ(T(P))` for OCCA21 (`eq:opt-OLSR+L21:-obj`). -/
theorem occa21Obj_eq_convexPhi_comp_traceMapT {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin k) ℝ)
    (α : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) :
    occa21Obj A D α P = convexPhi α (traceMapT A D P) := by
  rw [occa21Obj_def, convexPhi_def, traceMapT_def, l21Norm_eq_sum_sqrt_trace]

/-- Composition representation `f_{ε₀}(P) = ϕ_{ε₀}(T(P))` for perturbed OCCA21
(`eq:opt-OLSR+L21:work-eps`). -/
theorem occa21EpsObj_eq_convexPhiEps_comp_traceMapT {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin k) ℝ)
    (α ε₀ : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) :
    occa21EpsObj A D α ε₀ P = convexPhiEps α ε₀ (traceMapT A D P) := by
  rw [occa21EpsObj_def, convexPhiEps_def, traceMapT_def]

/-- Convexity of the perturbed composition function `ϕ_{ε₀}` on `ℝ_{++} × ℝ × ℝ_+^n` for `α ≥ 0`. -/
theorem convexOn_convexPhiEps {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (ε₀ : ℝ) :
    ConvexOn ℝ {x : ℝ × ℝ × (Fin n → ℝ) | 0 < x.1 ∧ ∀ i : Fin n, 0 ≤ x.2.2 i}
      (convexPhiEps α ε₀) := by
  have hsqrt := convexOn_neg_alpha_sum_sqrt (n := n) hα ε₀
  refine ⟨?_, ?_⟩
  · rintro ⟨x1, x2, x3⟩ hx ⟨y1, y2, y3⟩ hy a b ha hb hab
    refine ⟨?_, hsqrt.1 hx.2 hy.2 ha hb hab⟩
    have hx1 : 0 < x1 := hx.1
    have hy1 : 0 < y1 := hy.1
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]
      linarith
    · positivity
  · rintro ⟨x1, x2, x3⟩ hx ⟨y1, y2, y3⟩ hy a b ha hb hab
    have hx1 : 0 < x1 := hx.1
    have hy1 : 0 < y1 := hy.1
    have hcomb1 : 0 < a * x1 + b * y1 := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]
        linarith
      · positivity
    have hx1_ne : x1 ≠ 0 := hx1.ne'
    have hy1_ne : y1 ≠ 0 := hy1.ne'
    have hcomb1_ne : a * x1 + b * y1 ≠ 0 := hcomb1.ne'
    have hquad_id :
        a * (x2 ^ 2 / x1) + b * (y2 ^ 2 / y1) -
            (a * x2 + b * y2) ^ 2 / (a * x1 + b * y1) =
          a * b * (x2 * y1 - y2 * x1) ^ 2 / (x1 * y1 * (a * x1 + b * y1)) := by
      field_simp
      ring
    have hquad_nonneg :
        0 ≤ a * b * (x2 * y1 - y2 * x1) ^ 2 / (x1 * y1 * (a * x1 + b * y1)) := by
      positivity
    have hsqrt_le := hsqrt.2 hx.2 hy.2 ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hsqrt_le ⊢
    rw [convexPhiEps_def, convexPhiEps_def, convexPhiEps_def]
    linarith

/-- Convexity of the unperturbed composition function `ϕ` on `ℝ_{++} × ℝ × ℝ_+^n` for `α ≥ 0`. -/
theorem convexOn_convexPhi {n : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    ConvexOn ℝ {x : ℝ × ℝ × (Fin n → ℝ) | 0 < x.1 ∧ ∀ i : Fin n, 0 ≤ x.2.2 i}
      (convexPhi α) := by
  have h := convexOn_convexPhiEps (n := n) hα 0
  have hfun : (convexPhi α : ℝ × ℝ × (Fin n → ℝ) → ℝ) = convexPhiEps α 0 := by
    ext x
    rw [convexPhi_def, convexPhiEps_def]
    simp
  rwa [hfun]

private lemma quad_over_lin_subgrad_nonneg {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) :
    0 ≤ (y₂ ^ 2 / y₁ - x₂ ^ 2 / x₁) -
      (-(x₂ / x₁) ^ 2 * (y₁ - x₁) + 2 * (x₂ / x₁) * (y₂ - x₂)) := by
  have hx₁_ne : x₁ ≠ 0 := hx₁.ne'
  have hy₁_ne : y₁ ≠ 0 := hy₁.ne'
  have hid :
      (y₂ ^ 2 / y₁ - x₂ ^ 2 / x₁) -
          (-(x₂ / x₁) ^ 2 * (y₁ - x₁) + 2 * (x₂ / x₁) * (y₂ - x₂)) =
        (y₂ * x₁ - x₂ * y₁) ^ 2 / (y₁ * x₁ ^ 2) := by
    field_simp
    ring
  rw [hid]
  positivity

private lemma sqrt_subgrad_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    0 ≤ (u - v) / (2 * Real.sqrt v) - (Real.sqrt u - Real.sqrt v) := by
  have hrv_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hrv_ne : Real.sqrt v ≠ 0 := hrv_pos.ne'
  have hnum :
      u - v - 2 * Real.sqrt v * (Real.sqrt u - Real.sqrt v) =
        (Real.sqrt u - Real.sqrt v) ^ 2 := by
    have hsu : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
    have hsv : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
    nlinarith
  have hid :
      (u - v) / (2 * Real.sqrt v) - (Real.sqrt u - Real.sqrt v) =
        (Real.sqrt u - Real.sqrt v) ^ 2 / (2 * Real.sqrt v) := by
    rw [← hnum]
    field_simp
  rw [hid]
  positivity

/-- Supporting gradient inequality for `convexPhiEps` (`ε₀ ≠ 0`, `α ≥ 0`) on
`ℝ_{++} × ℝ × ℝ_+^n`. -/
theorem convexPhiEps_grad_ineq {n : ℕ} {α ε₀ : ℝ} (hα : 0 ≤ α) (hε : ε₀ ≠ 0)
    {x y : ℝ × ℝ × (Fin n → ℝ)}
    (hx1 : 0 < x.1) (hy1 : 0 < y.1)
    (hx2 : ∀ i : Fin n, 0 ≤ x.2.2 i) (hy2 : ∀ i : Fin n, 0 ≤ y.2.2 i) :
    convexPhiEps α ε₀ y - convexPhiEps α ε₀ x ≥
      -(x.2.1 / x.1) ^ 2 * (y.1 - x.1) + 2 * (x.2.1 / x.1) * (y.2.1 - x.2.1) -
        (α / 2) * ∑ i : Fin n, (Real.sqrt (x.2.2 i + ε₀ ^ 2))⁻¹ * (y.2.2 i - x.2.2 i) := by
  rw [ge_iff_le, convexPhiEps_def, convexPhiEps_def]
  have hquad := quad_over_lin_subgrad_nonneg (x₂ := x.2.1) (y₂ := y.2.1) hx1 hy1
  have hsum :
      0 ≤ (α / 2) * ∑ i : Fin n, (Real.sqrt (x.2.2 i + ε₀ ^ 2))⁻¹ * (y.2.2 i - x.2.2 i) -
        α * (∑ i : Fin n, Real.sqrt (y.2.2 i + ε₀ ^ 2) -
          ∑ i : Fin n, Real.sqrt (x.2.2 i + ε₀ ^ 2)) := by
    have hrew :
        (α / 2) * ∑ i : Fin n, (Real.sqrt (x.2.2 i + ε₀ ^ 2))⁻¹ * (y.2.2 i - x.2.2 i) -
            α * (∑ i : Fin n, Real.sqrt (y.2.2 i + ε₀ ^ 2) -
              ∑ i : Fin n, Real.sqrt (x.2.2 i + ε₀ ^ 2)) =
          α * ∑ i : Fin n,
            (((y.2.2 i + ε₀ ^ 2) - (x.2.2 i + ε₀ ^ 2)) / (2 * Real.sqrt (x.2.2 i + ε₀ ^ 2)) -
              (Real.sqrt (y.2.2 i + ε₀ ^ 2) - Real.sqrt (x.2.2 i + ε₀ ^ 2))) := by
      calc (α / 2) * ∑ i : Fin n, (Real.sqrt (x.2.2 i + ε₀ ^ 2))⁻¹ * (y.2.2 i - x.2.2 i) -
              α * (∑ i : Fin n, Real.sqrt (y.2.2 i + ε₀ ^ 2) -
                ∑ i : Fin n, Real.sqrt (x.2.2 i + ε₀ ^ 2))
          = (α / 2) * ∑ i : Fin n, (Real.sqrt (x.2.2 i + ε₀ ^ 2))⁻¹ * (y.2.2 i - x.2.2 i) -
              α * ∑ i : Fin n,
                (Real.sqrt (y.2.2 i + ε₀ ^ 2) - Real.sqrt (x.2.2 i + ε₀ ^ 2)) := by
            rw [Finset.sum_sub_distrib]
        _ = α * ∑ i : Fin n,
              (((y.2.2 i + ε₀ ^ 2) - (x.2.2 i + ε₀ ^ 2)) / (2 * Real.sqrt (x.2.2 i + ε₀ ^ 2)) -
                (Real.sqrt (y.2.2 i + ε₀ ^ 2) - Real.sqrt (x.2.2 i + ε₀ ^ 2))) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
    rw [hrew]
    refine mul_nonneg hα (Finset.sum_nonneg fun i _ ↦ ?_)
    have hu : 0 ≤ y.2.2 i + ε₀ ^ 2 := by have := hy2 i; positivity
    have hv : 0 < x.2.2 i + ε₀ ^ 2 := by have := hx2 i; positivity
    exact sqrt_subgrad_nonneg hu hv
  linarith

/-- Supporting subgradient inequality for `convexPhi` (`α ≥ 0`) when `x_{i+2} > 0` and
`y_{i+2} ≥ 0`. -/
theorem convexPhi_subgrad_ineq {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {x y : ℝ × ℝ × (Fin n → ℝ)}
    (hx1 : 0 < x.1) (hy1 : 0 < y.1)
    (hx2 : ∀ i : Fin n, 0 < x.2.2 i) (hy2 : ∀ i : Fin n, 0 ≤ y.2.2 i) :
    convexPhi α y - convexPhi α x ≥
      -(x.2.1 / x.1) ^ 2 * (y.1 - x.1) + 2 * (x.2.1 / x.1) * (y.2.1 - x.2.1) -
        (α / 2) * ∑ i : Fin n, (Real.sqrt (x.2.2 i))⁻¹ * (y.2.2 i - x.2.2 i) := by
  rw [ge_iff_le, convexPhi_def, convexPhi_def]
  have hquad := quad_over_lin_subgrad_nonneg (x₂ := x.2.1) (y₂ := y.2.1) hx1 hy1
  have hsum :
      0 ≤ (α / 2) * ∑ i : Fin n, (Real.sqrt (x.2.2 i))⁻¹ * (y.2.2 i - x.2.2 i) -
        α * (∑ i : Fin n, Real.sqrt (y.2.2 i) - ∑ i : Fin n, Real.sqrt (x.2.2 i)) := by
    have hrew :
        (α / 2) * ∑ i : Fin n, (Real.sqrt (x.2.2 i))⁻¹ * (y.2.2 i - x.2.2 i) -
            α * (∑ i : Fin n, Real.sqrt (y.2.2 i) - ∑ i : Fin n, Real.sqrt (x.2.2 i)) =
          α * ∑ i : Fin n,
            ((y.2.2 i - x.2.2 i) / (2 * Real.sqrt (x.2.2 i)) -
              (Real.sqrt (y.2.2 i) - Real.sqrt (x.2.2 i))) := by
      calc (α / 2) * ∑ i : Fin n, (Real.sqrt (x.2.2 i))⁻¹ * (y.2.2 i - x.2.2 i) -
              α * (∑ i : Fin n, Real.sqrt (y.2.2 i) - ∑ i : Fin n, Real.sqrt (x.2.2 i))
          = (α / 2) * ∑ i : Fin n, (Real.sqrt (x.2.2 i))⁻¹ * (y.2.2 i - x.2.2 i) -
              α * ∑ i : Fin n, (Real.sqrt (y.2.2 i) - Real.sqrt (x.2.2 i)) := by
            rw [Finset.sum_sub_distrib]
        _ = α * ∑ i : Fin n,
              ((y.2.2 i - x.2.2 i) / (2 * Real.sqrt (x.2.2 i)) -
                (Real.sqrt (y.2.2 i) - Real.sqrt (x.2.2 i))) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
    rw [hrew]
    exact mul_nonneg hα (Finset.sum_nonneg fun i _ ↦ sqrt_subgrad_nonneg (hy2 i) (hx2 i))
  linarith

end Papers.arxiv_2502_18633
