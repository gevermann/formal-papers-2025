module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nian Shao, "A structural bound for cluster
   robustness of randomized small-block Lanczos", arXiv:2507.10144 (v2),
   https://arxiv.org/abs/2507.10144. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10144.LowRankKrylovBounds

/-!
# Chebyshev Polynomial Lifts and Sylvester-Equation Top-Ritz Bound

This module establishes the Chebyshev polynomial subspace lift (`cheb_poly_lift`) and the
Sylvester-equation bound on the top-singular-vector component orthogonal to top-`k` Ritz vectors
(`sylvester_orth_top_bound`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `cheb_poly_lift`: Given a `d`-step Krylov tangent bound `≤ γ`, constructs an `ℓ`-step Krylov
  lift `X` satisfying exact biorthogonality against selected top singular vectors and Chebyshev
  suppression against tail singular vectors below `lam_bd`.
- `mul_subCols_of_diagonal`: Eigenmatrix action `A * subCols E f = subCols E f * diag(lam ∘ f)`.
- `sylvester_orth_top_bound`: Bounds `‖D_{√lam_top} * Q₁ᵀ * P_Z y‖` for any
  `y ∈ (range V)ᗮ` by `(ε₀ / 4) * √lam_k * ‖P_Z y‖` via the Sylvester residual identity on
  `W_syl = A₁₁^{1/2} X_syl`.

## Source correspondence

- `arXiv_new.tex`, Section 3.2.3 (`\label{cor:lr}`, lines
  1134–1154, citing `[Meyer2023, Thm. 2]`): `cheb_poly_lift`, `mul_subCols_of_diagonal`,
  `sylvester_orth_top_bound`.
-/

public section

namespace Papers.arxiv_2507_10144

open Polynomial
open scoped InnerProductSpace Matrix

/-- Given `directedProjectionGap (range Q) (K_d(A, Ω)) < 1` with `tan θ₀ ≤ γ` and an index
subset `f : Fin m' ↪ Fin k` whose eigenvalues satisfy `lam(f a) ≥ lam_bd > 0`, constructs a
matrix `X` with columns in `K_ℓ(A, Ω)` satisfying `(E_{f})ᵀ * X = 1`, orthogonality against
disjoint top columns `g`, and Chebyshev-suppressed tail norms on any `h` with `lam(h c) ≤ lam_bd`.
-/
theorem cheb_poly_lift {n b d ℓ k m' : ℕ} (hd : 1 ≤ d) (hdℓ : d + 1 ≤ ℓ) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} {Ω : Matrix (Fin n) (Fin b) ℝ}
    {Q : Matrix (Fin n) (Fin k) ℝ} (hQ : Qᵀ * Q = 1)
    {E : Matrix (Fin n) (Fin n) ℝ} (hEtE : Eᵀ * E = 1) (hEEt : E * Eᵀ = 1)
    (hEQ : ∀ i : Fin k, E.col (Fin.castLE hkn i) = Q.col i)
    {lam : Fin n → ℝ} (hlam0 : ∀ j, 0 ≤ lam j) (hEtAE : Eᵀ * A * E = Matrix.diagonal lam)
    (hgap : (LinearMap.range Q.toEuclideanLin).directedProjectionGap
      (blockKrylovSubspace A Ω d) < 1)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (htan : Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
      (blockKrylovSubspace A Ω d) 0) ≤ γ)
    {lam_bd : ℝ} (hlam_bd : 0 < lam_bd) (f : Fin m' ↪ Fin k)
    (hf_ge : ∀ a : Fin m', lam_bd ≤ lam (Fin.castLE hkn (f a))) :
    ∃ X : Matrix (Fin n) (Fin m') ℝ,
      (∀ a : Fin m', WithLp.toLp 2 (X.col a) ∈ blockKrylovSubspace A Ω ℓ) ∧
      (subCols E (f.trans (castLEEmb hkn)))ᵀ * X = 1 ∧
      (∀ {m'' : ℕ} (g : Fin m'' ↪ Fin k), (∀ b a, g b ≠ f a) →
        (subCols E (g.trans (castLEEmb hkn)))ᵀ * X = 0) ∧
      ∀ {m'' : ℕ} (h : Fin m'' ↪ Fin n), (∀ c, k ≤ (h c).1) → (∀ c, lam (h c) ≤ lam_bd) →
        ∀ {x_cheb : ℝ}, 1 ≤ x_cheb →
          (∀ a, x_cheb ≤ 2 * lam (Fin.castLE hkn (f a)) / lam_bd - 1) →
          ∃ S_h : Matrix (Fin m'') (Fin m') ℝ,
            (subCols E h)ᵀ * X = Matrix.diagonal (fun c ↦ Real.sqrt (lam (h c))) * S_h ∧
            ∀ (v : Fin m' → ℝ) (β : ℝ), 0 ≤ β →
              (∀ a, |v a| / lam (Fin.castLE hkn (f a)) ≤ β) →
              Matrix.l2OpNorm (S_h * Matrix.diagonal v) ≤
                Real.sqrt lam_bd * (γ / chebReal (ℓ - d - 1) x_cheb) * β := by
  let U := LinearMap.range Q.toEuclideanLin; let Wd := blockKrylovSubspace A Ω d
  obtain ⟨L, hLWd, hLproj, hLorth⟩ :=
    exists_linear_lift_of_directedProjectionGap_lt_one U Wd hgap htan
  let m_deg := ℓ - d - 1
  let p : ℝ[X] := X * (Polynomial.Chebyshev.T ℝ (m_deg : ℤ)).comp (C (2 / lam_bd) * X - 1)
  have hp_deg : p.natDegree ≤ ℓ - d := by
    have hL : (C (2 / lam_bd) * X - 1 : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp))
    have hT : (Polynomial.Chebyshev.T ℝ (m_deg : ℤ)).natDegree ≤ m_deg := by
      rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
    have hcomp :=
      natDegree_comp_le.trans ((Nat.mul_le_mul hT hL).trans (by simp : m_deg * 1 ≤ m_deg))
    have hmul := natDegree_mul_le (p := X)
      (q := (Polynomial.Chebyshev.T ℝ (m_deg : ℤ)).comp (C (2 / lam_bd) * X - 1))
    rw [natDegree_X] at hmul; dsimp only [p]; omega
  have hp_eval (t : ℝ) :
      p.eval t = t * (Polynomial.Chebyshev.T ℝ (m_deg : ℤ)).eval (2 * t / lam_bd - 1) := by
    simp only [p, eval_mul, eval_X, eval_comp, eval_sub, eval_C, eval_one]; ring_nf
  have hp_f_ge (a : Fin m') :
      lam (Fin.castLE hkn (f a)) ≤ p.eval (lam (Fin.castLE hkn (f a))) := by
    have hx : 1 ≤ 2 * lam (Fin.castLE hkn (f a)) / lam_bd - 1 := by
      have hdiv := (one_le_div hlam_bd).mpr (hf_ge a)
      linarith [show 2 * lam (Fin.castLE hkn (f a)) / lam_bd =
        2 * (lam (Fin.castLE hkn (f a)) / lam_bd) by ring]
    rw [hp_eval]; exact le_mul_of_one_le_right (hlam_bd.le.trans (hf_ge a))
      ((chebReal_eq_eval_T m_deg hx).symm ▸ one_le_chebReal m_deg hx)
  have hp_f_pos (a : Fin m') : 0 < p.eval (lam (Fin.castLE hkn (f a))) :=
    (hlam_bd.trans_le (hf_ge a)).trans_le (hp_f_ge a)
  have hQmem (i : Fin k) : WithLp.toLp 2 (Q.col i) ∈ U :=
    toEuclideanLin_single_eq_toLp_col Q i ▸ ⟨EuclideanSpace.single i 1, rfl⟩
  let w : Fin m' → EuclideanSpace ℝ (Fin n) :=
    fun a ↦ aeval A.toEuclideanLin p (L ⟨WithLp.toLp 2 (Q.col (f a)), hQmem (f a)⟩)
  let Xm : Matrix (Fin n) (Fin m') ℝ :=
    Matrix.of fun r a ↦ (p.eval (lam (Fin.castLE hkn (f a))))⁻¹ * (w a).ofLp r
  have hXm_col (a : Fin m') :
      WithLp.toLp 2 (Xm.col a) = (p.eval (lam (Fin.castLE hkn (f a))))⁻¹ • w a := by ext r; rfl
  have haeval_E (j : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
      (Eᵀ.toEuclideanLin (aeval A.toEuclideanLin p v)).ofLp j =
        p.eval (lam j) * (Eᵀ.toEuclideanLin v).ofLp j := by
    rw [Matrix.aeval_toEuclideanLin_eq, ← toEuclideanLin_mul_apply Eᵀ (aeval A p),
      aeval_eq_mul_diagonal_mul_transpose hEtE hEEt hEtAE p]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Eᵀ E, hEtE, Matrix.one_mul]
    rw [toEuclideanLin_mul_apply (Matrix.diagonal _)]
    change ((Matrix.diagonal fun j ↦ p.eval (lam j)) *ᵥ (Eᵀ.toEuclideanLin v).ofLp) j = _
    rw [Matrix.mulVec_diagonal]
  have hE_L_top (i : Fin k) (a : Fin m') :
      (Eᵀ.toEuclideanLin (L ⟨WithLp.toLp 2 (Q.col (f a)), hQmem (f a)⟩)).ofLp
        (Fin.castLE hkn i) = if i = f a then 1 else 0 := by
    let u := L ⟨WithLp.toLp 2 (Q.col (f a)), hQmem (f a)⟩
    have hsplit : u = WithLp.toLp 2 (Q.col (f a)) + Uᗮ.starProjection u := by
      have h := U.starProjection_add_starProjection_orthogonal u
      rw [hLproj ⟨WithLp.toLp 2 (Q.col (f a)), hQmem (f a)⟩] at h; exact h.symm
    have hdot : (Eᵀ.toEuclideanLin u).ofLp (Fin.castLE hkn i) =
        ⟪WithLp.toLp 2 (Q.col i), u⟫_ℝ := by
      change ∑ r, E r (Fin.castLE hkn i) * u.ofLp r = _; rw [inner_toLp_col]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [show E r (Fin.castLE hkn i) = Q r i from congrFun (hEQ i) r]
    rw [hdot, hsplit, inner_add_right,
      Submodule.inner_right_of_mem_orthogonal (hQmem i)
        (Uᗮ.starProjection_apply_mem u),
      add_zero, inner_toLp_col]
    change (Qᵀ * Q) i (f a) = _; rw [hQ, Matrix.one_apply]
  have hEt_Xm (j : Fin n) (a : Fin m') :
      (Eᵀ * Xm) j a = (p.eval (lam (Fin.castLE hkn (f a))))⁻¹ * p.eval (lam j) *
        (Eᵀ.toEuclideanLin (L ⟨WithLp.toLp 2 (Q.col (f a)), hQmem (f a)⟩)).ofLp j := by
    rw [show (Eᵀ * Xm) j a = (Eᵀ.toEuclideanLin (WithLp.toLp 2 (Xm.col a))).ofLp j from rfl,
      hXm_col, map_smul, PiLp.smul_apply, smul_eq_mul, haeval_E]; ring
  refine ⟨Xm, fun a ↦ ?_, ?_, ?_, fun {m''} h hh_k hh_le {x_cheb} hx1 hxf ↦ ?_⟩
  · rw [hXm_col]
    exact Submodule.smul_mem _ _ (aeval_mem_blockKrylovSubspace (hLWd _) hd (by omega) hp_deg)
  · ext b a
    rw [show ((subCols E (f.trans (castLEEmb hkn)))ᵀ * Xm) b a =
        (Eᵀ * Xm) (Fin.castLE hkn (f b)) a by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, subCols_apply,
        Function.Embedding.trans_apply, castLEEmb_apply]]
    rw [hEt_Xm, hE_L_top (f b) a, Matrix.one_apply]
    by_cases hba : b = a
    · subst hba; simp [(hp_f_pos b).ne']
    · simp [f.injective.ne hba, hba]
  · intro m'' g hgf; ext b a
    rw [show ((subCols E (g.trans (castLEEmb hkn)))ᵀ * Xm) b a =
        (Eᵀ * Xm) (Fin.castLE hkn (g b)) a by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, subCols_apply,
        Function.Embedding.trans_apply, castLEEmb_apply]]
    change (Eᵀ * Xm) (Fin.castLE hkn (g b)) a = 0
    rw [hEt_Xm, hE_L_top (g b) a, ite_eq_right_iff.mpr fun h ↦ absurd h (hgf b a), mul_zero]
  · let L_perp : Matrix (Fin n) (Fin m') ℝ := Matrix.of fun r a ↦
      (Uᗮ.starProjection (L ⟨WithLp.toLp 2 (Q.col (f a)), hQmem (f a)⟩)).ofLp r
    let Q_f := subCols E (f.trans (castLEEmb hkn))
    have hQf_one : Q_fᵀ * Q_f = 1 := subCols_transpose_mul_self hEtE _
    have hQf_eq (r : Fin n) (a : Fin m') : Q_f r a = Q r (f a) := by
      rw [show Q_f r a = E r (Fin.castLE hkn (f a)) by
        simp only [Q_f, subCols_apply, Function.Embedding.trans_apply, castLEEmb_apply]]
      exact congrFun (hEQ (f a)) r
    have hLperp_norm : Matrix.l2OpNorm L_perp ≤ γ := by
      refine l2OpNorm_le_of_forall_norm_toEuclideanLin L_perp hγ fun y ↦ ?_
      have hmemQ : Q_f.toEuclideanLin y ∈ U := by
        refine ⟨WithLp.toLp 2 fun j ↦ ∑ a, (if j = f a then y.ofLp a else 0), ?_⟩
        ext r; symm; change ∑ a : Fin m', Q_f r a * y.ofLp a =
          ∑ j : Fin k, Q r j * ∑ a : Fin m', (if j = f a then y.ofLp a else 0)
        simp_rw [Finset.mul_sum, mul_ite, mul_zero]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ by simp [hQf_eq]
      have hlin : L_perp.toEuclideanLin y =
          Uᗮ.starProjection (L ⟨Q_f.toEuclideanLin y, hmemQ⟩) := by
        ext r
        have hy_sum : Q_f.toEuclideanLin y =
            ∑ a : Fin m', y.ofLp a • WithLp.toLp 2 (Q.col (f a)) := by
          ext s; change ∑ a, Q_f s a * y.ofLp a = _; simp [hQf_eq, mul_comm]
        have hsub : (⟨Q_f.toEuclideanLin y, hmemQ⟩ : U) =
            ∑ a : Fin m', y.ofLp a • ⟨WithLp.toLp 2 (Q.col (f a)), hQmem (f a)⟩ := by
          ext s; simp [hy_sum]
        rw [hsub, map_sum, map_sum]; simp_rw [map_smul]; dsimp only [L_perp]
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
      rw [hlin]
      exact (hLorth _).trans_eq (by rw [show ‖(⟨Q_f.toEuclideanLin y, hmemQ⟩ : U)‖ =
        ‖Q_f.toEuclideanLin y‖ from rfl, isometry_toEuclideanLin hQf_one])
    let D_rest := Matrix.diagonal fun c : Fin m'' ↦ Real.sqrt (lam (h c)) *
      (Polynomial.Chebyshev.T ℝ (m_deg : ℤ)).eval (2 * lam (h c) / lam_bd - 1)
    let D_inner := Matrix.diagonal fun a : Fin m' ↦ (p.eval (lam (Fin.castLE hkn (f a))))⁻¹
    refine ⟨D_rest * ((subCols E h)ᵀ * L_perp) * D_inner, ?_, fun v β hβ hv ↦ ?_⟩
    · ext c a
      have hperp_col :
          (Eᵀ.toEuclideanLin (L ⟨WithLp.toLp 2 (Q.col (f a)), hQmem (f a)⟩)).ofLp (h c) =
            ((subCols E h)ᵀ * L_perp) c a := by
        let u := L ⟨WithLp.toLp 2 (Q.col (f a)), hQmem (f a)⟩
        have hE_orth : WithLp.toLp 2 (E.col (h c)) ∈ Uᗮ := by
          rintro _ ⟨z, rfl⟩; rw [real_inner_comm, inner_toLp_col]
          change ∑ r, E r (h c) * (Q *ᵥ z.ofLp) r = 0
          simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hEQj (r : Fin n) : E r (Fin.castLE hkn j) = Q r j := congrFun (hEQ j) r
          have hcol : ∑ r, E r (h c) * (Q r j * z.ofLp j) =
              z.ofLp j * (Eᵀ * E) (h c) (Fin.castLE hkn j) := by
            rw [Matrix.mul_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ by rw [Matrix.transpose_apply, hEQj r]; ring
          rw [hcol, hEtE, Matrix.one_apply_ne (fun heq ↦ by
            have := hh_k c; have := congrArg Fin.val heq; simp at this; omega), mul_zero]
        have hproj_in : ⟪WithLp.toLp 2 (E.col (h c)), u⟫_ℝ =
            ⟪WithLp.toLp 2 (E.col (h c)), Uᗮ.starProjection u⟫_ℝ := by
          have hs := U.starProjection_add_starProjection_orthogonal u
          conv_lhs => rw [← hs, inner_add_right,
            Submodule.inner_left_of_mem_orthogonal (U.starProjection_apply_mem u) hE_orth,
            zero_add]
        rw [show ((subCols E h)ᵀ * L_perp) c a =
            ∑ r, E r (h c) * (Uᗮ.starProjection u).ofLp r by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, subCols_apply, L_perp,
            Matrix.of_apply]; rfl]
        change (Eᵀ *ᵥ u.ofLp) (h c) = ∑ r, E r (h c) * (Uᗮ.starProjection u).ofLp r
        rw [show (Eᵀ *ᵥ u.ofLp) (h c) = ⟪WithLp.toLp 2 (E.col (h c)), u⟫_ℝ from
          (inner_toLp_col E (h c) u).symm, hproj_in, inner_toLp_col]
      rw [show ((subCols E h)ᵀ * Xm) c a = (Eᵀ * Xm) (h c) a by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, subCols_apply]]
      rw [hEt_Xm, hperp_col, hp_eval (lam (h c))]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, D_rest, D_inner]
      ring_nf; rw [Real.sq_sqrt (hlam0 (h c))]; ring
    · have hDrest_norm : Matrix.l2OpNorm D_rest ≤ Real.sqrt lam_bd := by
        refine l2OpNorm_diagonal_le _ (Real.sqrt_nonneg _) fun c ↦ ?_
        have h1 : lam (h c) / lam_bd ≤ 1 := (div_le_one hlam_bd).mpr (hh_le c)
        have hIcc : 2 * lam (h c) / lam_bd - 1 ∈ Set.Icc (-1 : ℝ) 1 :=
          ⟨by have : 0 ≤ 2 * lam (h c) / lam_bd :=
                div_nonneg (mul_nonneg zero_le_two (hlam0 _)) hlam_bd.le
              linarith only [this],
            by linarith only [h1, show 2 * lam (h c) / lam_bd = 2 * (lam (h c) / lam_bd) by ring]⟩
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact (mul_le_mul_of_nonneg_left (abs_eval_T_le_one_of_mem_Icc m_deg hIcc)
          (Real.sqrt_nonneg _)).trans (by rw [mul_one]; exact Real.sqrt_le_sqrt (hh_le c))
      have hMpos := lt_of_lt_of_le zero_lt_one (one_le_chebReal m_deg hx1)
      have hDr_norm :
          Matrix.l2OpNorm (D_inner * Matrix.diagonal v) ≤ β / chebReal m_deg x_cheb := by
        rw [Matrix.diagonal_mul_diagonal]
        refine l2OpNorm_diagonal_le _ (div_nonneg hβ hMpos.le) fun a ↦ ?_
        have hT_ge : chebReal m_deg x_cheb ≤ (Polynomial.Chebyshev.T ℝ (m_deg : ℤ)).eval
            (2 * lam (Fin.castLE hkn (f a)) / lam_bd - 1) :=
          (chebReal_eq_eval_T m_deg (hx1.trans (hxf a))).symm ▸
            chebReal_mono_local m_deg hx1 (hxf a)
        have hp_lb : lam (Fin.castLE hkn (f a)) * chebReal m_deg x_cheb ≤
            p.eval (lam (Fin.castLE hkn (f a))) :=
          hp_eval _ ▸ mul_le_mul_of_nonneg_left hT_ge (hlam0 _)
        rw [abs_mul, abs_inv, abs_of_pos (hp_f_pos a)]
        calc (p.eval (lam (Fin.castLE hkn (f a))))⁻¹ * |v a|
            ≤ (lam (Fin.castLE hkn (f a)) * chebReal m_deg x_cheb)⁻¹ * |v a| :=
              mul_le_mul_of_nonneg_right
                (inv_anti₀ (mul_pos (hlam_bd.trans_le (hf_ge a)) hMpos) hp_lb) (abs_nonneg _)
          _ = (|v a| / lam (Fin.castLE hkn (f a))) / chebReal m_deg x_cheb := by ring
          _ ≤ β / chebReal m_deg x_cheb := div_le_div_of_nonneg_right (hv a) hMpos.le
      have hEh_norm := l2OpNorm_transpose_le_one (subCols_transpose_mul_self hEtE h)
      have hProd := l2OpNorm_mul4_le hDrest_norm hLperp_norm hDr_norm hEh_norm
        (Real.sqrt_nonneg _) hγ
      rw [show D_rest * ((subCols E h)ᵀ * L_perp) * D_inner * Matrix.diagonal v =
        D_rest * ((subCols E h)ᵀ * (L_perp * (D_inner * Matrix.diagonal v))) by
        simp only [Matrix.mul_assoc]]
      exact hProd.trans_eq (by
        have hne : chebReal m_deg x_cheb ≠ 0 := hMpos.ne'
        dsimp only [m_deg] at hne ⊢; field_simp [hne])

/-- Action of a diagonalizable symmetric matrix `A` on an eigenmatrix subcolumn selection
`subCols E f`. -/
theorem mul_subCols_of_diagonal {n m : ℕ} {A E : Matrix (Fin n) (Fin n) ℝ}
    (hEEt : E * Eᵀ = 1) {lam : Fin n → ℝ} (hEtAE : Eᵀ * A * E = Matrix.diagonal lam)
    (f : Fin m ↪ Fin n) :
    A * subCols E f = subCols E f * Matrix.diagonal (fun c ↦ lam (f c)) := by
  have hAE : A * E = E * Matrix.diagonal lam := by
    calc A * E = (E * Eᵀ) * A * E := by rw [hEEt, Matrix.one_mul]
      _ = E * (Eᵀ * A * E) := by simp only [Matrix.mul_assoc]
      _ = E * Matrix.diagonal lam := by rw [hEtAE]
  ext i c; rw [Matrix.mul_diagonal, subCols_apply]
  rw [show (A * subCols E f) i c = (A * E) i (f c) by
    simp only [Matrix.mul_apply, subCols_apply]]
  rw [hAE, Matrix.mul_diagonal]

/-- Sylvester-equation residual bound on the Krylov-projected component of any vector orthogonal
to the top-`k` Ritz vectors: `‖D_{√lam_top} * Q₁ᵀ * P_Z y‖ ≤ (ε₀ / 4) * √lam_k * ‖P_Z y‖`. -/
theorem sylvester_orth_top_bound {N n p k r : ℕ} (hrk : r ≤ k) (hkn : k ≤ n) (hkp : k ≤ p)
    {A_hat : Matrix (Fin N) (Fin n) ℝ} {Z : Matrix (Fin n) (Fin p) ℝ} (hZ : Zᵀ * Z = 1)
    {E : Matrix (Fin n) (Fin n) ℝ} (hEtE : Eᵀ * E = 1) (hEEt : E * Eᵀ = 1)
    {lam : Fin n → ℝ} (hlam0 : ∀ j, 0 ≤ lam j)
    (hlam_eq : ∀ j : Fin n, (A_hat.toEuclideanLin.singularValues j.1) ^ 2 = lam j)
    (hEtAE : Eᵀ * (A_hatᵀ * A_hat) * E = Matrix.diagonal lam)
    {lam_k ε₀ δ₁ : ℝ} (hlam_k : 0 < lam_k) (hε0 : 0 < ε₀) (hε_le : ε₀ ≤ 1 / 2)
    (hδ1 : δ₁ ≤ ε₀ ^ 2 / 64) (hδ1_nn : 0 ≤ δ₁)
    (hlam_top : ∀ a : Fin r, (1 + ε₀ / 2) * lam_k < lam (Fin.castLE (hrk.trans hkn) a))
    (hlam_tail : ∀ j : Fin n, k ≤ j.1 → lam j ≤ lam_k)
    (X₁ : Matrix (Fin n) (Fin r) ℝ)
    (hX1_mem : ∀ a : Fin r, WithLp.toLp 2 (X₁.col a) ∈ LinearMap.range Z.toEuclideanLin)
    (hX1_top : (subCols E (segEmb 0 r (by omega)))ᵀ * X₁ = 1)
    (hX1_mid : (subCols E (segEmb r (k - r) (by omega)))ᵀ * X₁ = 0)
    (hX1_tail_D1 : Matrix.l2OpNorm (((subCols E (segEmb k (n - k) (by omega)))ᵀ * X₁) *
      Matrix.diagonal (fun a ↦ Real.sqrt (lam (Fin.castLE (hrk.trans hkn) a)))) ≤
      δ₁ * Real.sqrt lam_k)
    (hX1_tail_lam : Matrix.l2OpNorm
      (Matrix.diagonal (fun c ↦ lam (segEmb k (n - k) (by omega) c)) *
        ((subCols E (segEmb k (n - k) (by omega)))ᵀ * X₁)) ≤ δ₁ * lam_k)
    (hX1_tail_lam1 : Matrix.l2OpNorm
      (((subCols E (segEmb k (n - k) (by omega)))ᵀ * X₁) *
        Matrix.diagonal (fun a ↦ lam (Fin.castLE (hrk.trans hkn) a))) ≤ δ₁ * lam_k)
    (hX1_tail : Matrix.l2OpNorm ((subCols E (segEmb k (n - k) (by omega)))ᵀ * X₁) ≤ δ₁) :
    let A := A_hatᵀ * A_hat
    let hA : A.IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_self A_hat
    let Q₁ := subCols E (segEmb 0 r (by omega))
    ∀ y : EuclideanSpace ℝ (Fin n),
      y ∈ (LinearMap.range (topRitzVectors A hA Z hkp).toEuclideanLin)ᗮ →
      ‖(Matrix.diagonal fun a : Fin r ↦
          Real.sqrt (lam (Fin.castLE (hrk.trans hkn) a))).toEuclideanLin
          (Q₁ᵀ.toEuclideanLin ((LinearMap.range Z.toEuclideanLin).starProjection y))‖ ≤
        (ε₀ / 4) * Real.sqrt lam_k * ‖(LinearMap.range Z.toEuclideanLin).starProjection y‖ := by
  intro A hA Q₁ y hy
  let D_sqrt1 := Matrix.diagonal fun a : Fin r ↦ Real.sqrt (lam (Fin.castLE (hrk.trans hkn) a))
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hz : D_sqrt1.toEuclideanLin
        (Q₁ᵀ.toEuclideanLin ((LinearMap.range Z.toEuclideanLin).starProjection y)) = 0 := by
      ext a; exact Fin.elim0 a
    rw [hz, norm_zero]; positivity
  obtain ⟨U_H, hUHtUH, hUHUHt, hUH_diag, hμ0, hμ_anti, hUH_V⟩ := ritzGram_desc_eigenbasis A_hat hA Z
  let hH := ritzGram_isHermitian hA Z
  let μ : Fin p → ℝ := fun s ↦ hH.eigenvalues₀ (finCongr (Fintype.card_fin p).symm s)
  let U_H_top := subCols U_H (segEmb 0 k (by omega))
  let U_H_bot := subCols U_H (segEmb k (p - k) (by omega))
  let V := topRitzVectors A hA Z hkp; let V_bot := Z * U_H_bot
  have hZU_top : Z * U_H_top = V := by
    have hseg (i : Fin k) : segEmb 0 k (by omega) i = Fin.castLE hkp i :=
      Fin.ext (by rw [segEmb_apply, Fin.val_castLE, zero_add])
    ext row i; have h := congrFun (hUH_V hkp i) row
    simpa [V, Matrix.col_apply, Matrix.mul_apply, U_H_top, subCols_apply, hseg] using h.symm
  have hVbot_orth : V_botᵀ * V_bot = 1 := by
    rw [show V_bot = Z * U_H_bot from rfl, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Zᵀ Z, hZ, Matrix.one_mul]; exact subCols_transpose_mul_self hUHtUH _
  have hZZt_V : V * Vᵀ + V_bot * V_botᵀ = Z * Zᵀ := by
    have h1 := subCols_seg_two_mul_transpose U_H hkp (by omega) (by omega)
    calc V * Vᵀ + V_bot * V_botᵀ = Z * (U_H_top * U_H_topᵀ + U_H_bot * U_H_botᵀ) * Zᵀ := by
          rw [← hZU_top]; simp only [V_bot, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_assoc]
      _ = Z * (U_H * U_Hᵀ) * Zᵀ := by rw [h1]
      _ = Z * Zᵀ := by rw [hUHUHt, Matrix.mul_one]
  have hproj_y : (LinearMap.range Z.toEuclideanLin).starProjection y =
      V_bot.toEuclideanLin (V_botᵀ.toEuclideanLin y) := by
    rw [starProjection_range_eq_mul_transpose hZ, ← hZZt_V, map_add, LinearMap.add_apply,
      ← starProjection_range_eq_mul_transpose (topRitzVectors_transpose_mul_self A hA Z hZ hkp),
      (Submodule.starProjection_apply_eq_zero_iff _).mpr hy, zero_add, toEuclideanLin_mul_apply]
  have hnorm_yW :
      ‖V_botᵀ.toEuclideanLin y‖ = ‖(LinearMap.range Z.toEuclideanLin).starProjection y‖ := by
    rw [hproj_y, isometry_toEuclideanLin hVbot_orth]
  rcases eq_or_lt_of_le hkp with rfl | hkp_lt
  · have hV0 : V_bot = 0 := Matrix.ext fun _ j ↦ absurd j.2 (by omega)
    rw [hproj_y, hV0, Matrix.transpose_zero, map_zero, LinearMap.zero_apply, map_zero, map_zero,
      norm_zero]; positivity
  rw [← hnorm_yW, hproj_y, ← toEuclideanLin_mul_apply Q₁ᵀ V_bot,
    ← toEuclideanLin_mul_apply D_sqrt1 (Q₁ᵀ * V_bot)]
  refine (norm_toEuclideanLin_le_l2OpNorm (D_sqrt1 * (Q₁ᵀ * V_bot)) _).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  let Q_mid := subCols E (segEmb r (k - r) (by omega))
  let Q_tail := subCols E (segEmb k (n - k) (by omega))
  have hE_part : Q₁ * Q₁ᵀ + Q_mid * Q_midᵀ + Q_tail * Q_tailᵀ = 1 := by
    have h1 := subCols_seg_mul_transpose_add E (by omega : 0 + r ≤ n)
      (by omega : 0 + (r + (k - r)) ≤ n)
    simp only [zero_add] at h1
    have h1' := h1.trans
      (subCols_seg_congr_len E (Nat.add_sub_of_le hrk) _ (by omega : 0 + k ≤ n))
    rw [h1', subCols_seg_two_mul_transpose E hkn (by omega) (by omega), hEEt]
  let C₁ : Matrix (Fin p) (Fin r) ℝ := Zᵀ * X₁
  have hZC1 : Z * C₁ = X₁ := mul_transpose_mul_eq_self_of_range hZ hX1_mem
  have hC1_inj : Function.Injective C₁.toEuclideanLin := fun a b hab ↦ by
    have h1 : (Q₁ᵀ * X₁).toEuclideanLin a = (Q₁ᵀ * X₁).toEuclideanLin b := by
      rw [← hZC1, toEuclideanLin_mul_apply Q₁ᵀ (Z * C₁),
        toEuclideanLin_mul_apply Q₁ᵀ (Z * C₁), toEuclideanLin_mul_apply Z C₁,
        toEuclideanLin_mul_apply Z C₁, hab]
    rwa [hX1_top, toEuclideanLin_one_apply, toEuclideanLin_one_apply] at h1
  have hdimS1 : Module.finrank ℝ (LinearMap.range C₁.toEuclideanLin) = r := by
    simpa [finrank_euclideanSpace_fin] using LinearMap.finrank_range_of_inj hC1_inj
  obtain ⟨U₁_Z, U₂_Z, hU1Z, hU2Z, _, hUZ_full, hU1Z_rng, hU2Z_rng⟩ :=
    exists_orth_compl_of_finrank (hrk.trans hkp) (LinearMap.range C₁.toEuclideanLin) hdimS1
  let U₁ := Z * U₁_Z; let Wp := Z * U₂_Z
  have hU1tU1 : U₁ᵀ * U₁ = 1 := by
    rw [show U₁ = Z * U₁_Z from rfl, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Zᵀ Z, hZ, Matrix.one_mul, hU1Z]
  have hWptWp : Wpᵀ * Wp = 1 := by
    rw [show Wp = Z * U₂_Z from rfl, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Zᵀ Z, hZ, Matrix.one_mul, hU2Z]
  have hZZt_split : U₁ * U₁ᵀ + Wp * Wpᵀ = Z * Zᵀ := by
    calc U₁ * U₁ᵀ + Wp * Wpᵀ = Z * (U₁_Z * U₁_Zᵀ + U₂_Z * U₂_Zᵀ) * Zᵀ := by
          simp only [U₁, Wp, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = Z * Zᵀ := by rw [hUZ_full, Matrix.mul_one]
  have hX1_Wp : X₁ᵀ * Wp = 0 := by
    ext a b
    have h1 : (X₁ᵀ * Wp) a b = (C₁ᵀ * U₂_Z) a b := by
      rw [← hZC1, show Wp = Z * U₂_Z from rfl, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc Zᵀ Z, hZ, Matrix.one_mul]
    rw [h1, Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
    change ∑ j, C₁ j a * U₂_Z j b = 0
    refine (inner_toLp_col C₁ a (WithLp.toLp 2 (U₂_Z.col b))).symm.trans
      (Submodule.inner_right_of_mem_orthogonal (K := LinearMap.range C₁.toEuclideanLin) ?_ ?_)
    · exact toEuclideanLin_single_eq_toLp_col C₁ a ▸ ⟨EuclideanSpace.single a 1, rfl⟩
    · rw [← hU2Z_rng]
      exact ⟨EuclideanSpace.single b 1, toEuclideanLin_single_eq_toLp_col U₂_Z b⟩
  have hU1_factor : U₁ = X₁ * (Q₁ᵀ * U₁) := by
    have hcol (a : Fin r) :
        WithLp.toLp 2 (U₁.col a) ∈ LinearMap.range X₁.toEuclideanLin := by
      have hmem : WithLp.toLp 2 (U₁_Z.col a) ∈ LinearMap.range C₁.toEuclideanLin := by
        rw [← hU1Z_rng]
        exact ⟨EuclideanSpace.single a 1, toEuclideanLin_single_eq_toLp_col U₁_Z a⟩
      obtain ⟨c, hc⟩ := hmem; refine ⟨c, ?_⟩
      rw [← hZC1, toEuclideanLin_mul_apply Z C₁, hc, ← toEuclideanLin_single_eq_toLp_col U₁_Z a,
        ← toEuclideanLin_mul_apply Z U₁_Z, toEuclideanLin_single_eq_toLp_col]
    ext row a; obtain ⟨c, hc⟩ := hcol a
    have hcq : c = WithLp.toLp 2 ((Q₁ᵀ * U₁).col a) := by
      have h1 := congrArg Q₁ᵀ.toEuclideanLin hc
      rw [← toEuclideanLin_mul_apply Q₁ᵀ X₁, hX1_top, toEuclideanLin_one_apply] at h1
      rw [h1, ← toEuclideanLin_single_eq_toLp_col U₁ a, ← toEuclideanLin_mul_apply Q₁ᵀ U₁,
        toEuclideanLin_single_eq_toLp_col]
    have hrow := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp row) hc
    rw [hcq] at hrow
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.col_apply] using hrow.symm
  let R₁ := Q₁ᵀ * U₁; let E₁ := Q_tailᵀ * U₁
  have hQm_U1 : Q_midᵀ * U₁ = 0 := by rw [hU1_factor, ← Matrix.mul_assoc, hX1_mid, Matrix.zero_mul]
  have hR1_norm : Matrix.l2OpNorm R₁ ≤ 1 :=
    l2OpNorm_mul_le_one (l2OpNorm_transpose_le_one (subCols_transpose_mul_self hEtE _))
      (l2OpNorm_le_one_of_transpose_mul_self hU1tU1)
  have hE1_norm : Matrix.l2OpNorm E₁ ≤ δ₁ := by
    rw [show E₁ = (Q_tailᵀ * X₁) * R₁ by
      dsimp only [E₁, R₁]; conv_lhs => rw [hU1_factor, ← Matrix.mul_assoc]]
    exact (Matrix.l2OpNorm_mul_le _ _).trans
      ((mul_le_mul hX1_tail hR1_norm (Matrix.l2OpNorm_nonneg _) hδ1_nn).trans_eq (mul_one _))
  have hQ1_Wp : Q₁ᵀ * Wp = -((Q_tailᵀ * X₁)ᵀ * (Q_tailᵀ * Wp)) := by
    have h0 : X₁ᵀ * (Q₁ * Q₁ᵀ + Q_mid * Q_midᵀ + Q_tail * Q_tailᵀ) * Wp = 0 := by
      rw [hE_part, Matrix.mul_one, hX1_Wp]
    have hX1tQ1 : X₁ᵀ * Q₁ = 1 := by
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hX1_top
    have hX1tQm : X₁ᵀ * Q_mid = 0 := by
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hX1_mid
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] at h0
    rw [← Matrix.mul_assoc X₁ᵀ Q₁, hX1tQ1, Matrix.one_mul, ← Matrix.mul_assoc X₁ᵀ Q_mid,
      hX1tQm, Matrix.zero_mul, add_zero] at h0
    rw [show X₁ᵀ * (Q_tail * (Q_tailᵀ * Wp)) = (Q_tailᵀ * X₁)ᵀ * (Q_tailᵀ * Wp) by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hD1_Wp_norm : Matrix.l2OpNorm (D_sqrt1 * (Q₁ᵀ * Wp)) ≤ δ₁ * Real.sqrt lam_k := by
    have hDs_tr : D_sqrt1ᵀ = D_sqrt1 := Matrix.diagonal_transpose _
    rw [hQ1_Wp, Matrix.mul_neg, Matrix.l2OpNorm_def, map_neg, norm_neg, ← Matrix.l2OpNorm_def,
      show D_sqrt1 * ((Q_tailᵀ * X₁)ᵀ * (Q_tailᵀ * Wp)) =
        ((Q_tailᵀ * X₁) * D_sqrt1)ᵀ * (Q_tailᵀ * Wp) by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hDs_tr, Matrix.mul_assoc]]
    have ht1 : Matrix.l2OpNorm ((Q_tailᵀ * X₁) * D_sqrt1)ᵀ ≤ δ₁ * Real.sqrt lam_k :=
      (Matrix.l2OpNorm_transpose ((Q_tailᵀ * X₁) * D_sqrt1)).symm ▸ hX1_tail_D1
    have ht2 : Matrix.l2OpNorm (Q_tailᵀ * Wp) ≤ 1 :=
      l2OpNorm_mul_le_one (l2OpNorm_transpose_le_one (subCols_transpose_mul_self hEtE _))
        (l2OpNorm_le_one_of_transpose_mul_self hWptWp)
    exact (Matrix.l2OpNorm_mul_le _ _).trans ((mul_le_mul ht1 ht2
      (Matrix.l2OpNorm_nonneg _) (by positivity)).trans_eq (mul_one _))
  let D₁ := Matrix.diagonal fun a : Fin r ↦ lam (Fin.castLE (hrk.trans hkn) a)
  let D_tail := Matrix.diagonal fun c : Fin (n - k) ↦ lam (segEmb k (n - k) (by omega) c)
  have hA_split (B₁ : Matrix (Fin n) (Fin r) ℝ) {s : ℕ} (B₂ : Matrix (Fin n) (Fin s) ℝ)
      (hQmB1 : Q_midᵀ * B₁ = 0) :
      B₁ᵀ * A * B₂ = (Q₁ᵀ * B₁)ᵀ * D₁ * (Q₁ᵀ * B₂) + (Q_tailᵀ * B₁)ᵀ * D_tail * (Q_tailᵀ * B₂) := by
    have h1 := mul_subCols_of_diagonal hEEt hEtAE (segEmb 0 r (by omega))
    have hD1_eq : (fun c : Fin r ↦ lam (segEmb 0 r (by omega) c)) =
        fun a : Fin r ↦ lam (Fin.castLE (hrk.trans hkn) a) :=
      funext fun a ↦ congrArg lam (Fin.ext (by rw [segEmb_apply, Fin.val_castLE, zero_add]))
    rw [hD1_eq] at h1
    have h2 := mul_subCols_of_diagonal hEEt hEtAE (segEmb r (k - r) (by omega))
    have h3 := mul_subCols_of_diagonal hEEt hEtAE (segEmb k (n - k) (by omega))
    have hA_eq : A = Q₁ * D₁ * Q₁ᵀ + Q_mid * Matrix.diagonal
        (fun c ↦ lam (segEmb r (k - r) (by omega) c)) * Q_midᵀ + Q_tail * D_tail * Q_tailᵀ := by
      conv_lhs => rw [← Matrix.mul_one A, ← hE_part, Matrix.mul_add, Matrix.mul_add,
        ← Matrix.mul_assoc A Q₁, h1, ← Matrix.mul_assoc A Q_mid, h2,
        ← Matrix.mul_assoc A Q_tail, h3]
    have hB1m : B₁ᵀ * Q_mid = 0 := by
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hQmB1
    rw [hA_eq]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    have h0 : B₁ᵀ * (Q_mid * (Matrix.diagonal
        (fun c ↦ lam (segEmb r (k - r) (by omega) c)) * (Q_midᵀ * B₂))) = 0 := by
      rw [← Matrix.mul_assoc B₁ᵀ Q_mid, hB1m, Matrix.zero_mul]
    rw [h0, add_zero]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  let A₁₁ := U₁ᵀ * A * U₁; let A₁₂ := U₁ᵀ * A * Wp
  have hA₁₁ : A₁₁.IsHermitian := by
    simpa only [A₁₁, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_mul U₁ hA
  have hA12_norm : Matrix.l2OpNorm A₁₂ ≤ 2 * δ₁ * lam_k := by
    have hD1_tr : D₁ᵀ = D₁ := Matrix.diagonal_transpose _
    have hDtail_tr : D_tailᵀ = D_tail := Matrix.diagonal_transpose _
    rw [show A₁₂ = R₁ᵀ * (D₁ * (Q₁ᵀ * Wp)) + (D_tail * E₁)ᵀ * (Q_tailᵀ * Wp) by
      rw [show (D_tail * E₁)ᵀ = E₁ᵀ * D_tail by rw [Matrix.transpose_mul, hDtail_tr]]
      dsimp only [A₁₂, R₁, E₁]; rw [hA_split U₁ Wp hQm_U1]; simp only [Matrix.mul_assoc]]
    have h1 : Matrix.l2OpNorm (D₁ * (Q₁ᵀ * Wp)) ≤ δ₁ * lam_k := by
      rw [hQ1_Wp, Matrix.mul_neg, Matrix.l2OpNorm_def, map_neg, norm_neg, ← Matrix.l2OpNorm_def,
        show D₁ * ((Q_tailᵀ * X₁)ᵀ * (Q_tailᵀ * Wp)) =
          ((Q_tailᵀ * X₁) * D₁)ᵀ * (Q_tailᵀ * Wp) by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hD1_tr, Matrix.mul_assoc]]
      have ht1 : Matrix.l2OpNorm ((Q_tailᵀ * X₁) * D₁)ᵀ ≤ δ₁ * lam_k :=
        (Matrix.l2OpNorm_transpose ((Q_tailᵀ * X₁) * D₁)).symm ▸ hX1_tail_lam1
      have ht2 : Matrix.l2OpNorm (Q_tailᵀ * Wp) ≤ 1 :=
        l2OpNorm_mul_le_one (l2OpNorm_transpose_le_one (subCols_transpose_mul_self hEtE _))
          (l2OpNorm_le_one_of_transpose_mul_self hWptWp)
      exact (Matrix.l2OpNorm_mul_le _ _).trans ((mul_le_mul ht1 ht2
        (Matrix.l2OpNorm_nonneg _) (by positivity)).trans_eq (mul_one _))
    have h2 : Matrix.l2OpNorm (D_tail * E₁) ≤ δ₁ * lam_k := by
      rw [show D_tail * E₁ = (D_tail * (Q_tailᵀ * X₁)) * R₁ by
        dsimp only [E₁, R₁]; conv_lhs => rw [hU1_factor]
        simp only [Matrix.mul_assoc]]
      exact (Matrix.l2OpNorm_mul_le _ _).trans ((mul_le_mul hX1_tail_lam hR1_norm
        (Matrix.l2OpNorm_nonneg _) (by positivity)).trans_eq (mul_one _))
    refine (Matrix.l2OpNorm_add_le _ _).trans ?_
    have hm1 := (Matrix.l2OpNorm_mul_le R₁ᵀ (D₁ * (Q₁ᵀ * Wp))).trans (mul_le_mul
      ((Matrix.l2OpNorm_transpose R₁).symm ▸ hR1_norm) h1 (Matrix.l2OpNorm_nonneg _) zero_le_one)
    have hm2 := (Matrix.l2OpNorm_mul_le (D_tail * E₁)ᵀ (Q_tailᵀ * Wp)).trans (mul_le_mul
      ((Matrix.l2OpNorm_transpose (D_tail * E₁)).symm ▸ h2)
      (l2OpNorm_mul_le_one (l2OpNorm_transpose_le_one (subCols_transpose_mul_self hEtE _))
        (l2OpNorm_le_one_of_transpose_mul_self hWptWp))
      (Matrix.l2OpNorm_nonneg _) (by positivity))
    linarith only [hm1, hm2]
  have hRE_sum : R₁ᵀ * R₁ + E₁ᵀ * E₁ = 1 := by
    calc R₁ᵀ * R₁ + E₁ᵀ * E₁ = U₁ᵀ * (Q₁ * Q₁ᵀ + Q_mid * Q_midᵀ + Q_tail * Q_tailᵀ) * U₁ := by
          simp only [R₁, E₁, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, Matrix.mul_assoc]
          have h0 : U₁ᵀ * (Q_mid * (Q_midᵀ * U₁)) = 0 := by
            rw [hQm_U1, Matrix.mul_zero, Matrix.mul_zero]
          rw [h0, add_zero]
      _ = 1 := by rw [hE_part, Matrix.mul_one, hU1tU1]
  have hA11_quad (x : EuclideanSpace ℝ (Fin r)) :
      ⟪x, A₁₁.toEuclideanLin x⟫_ℝ = ‖D_sqrt1.toEuclideanLin (R₁.toEuclideanLin x)‖ ^ 2 +
        ∑ c : Fin (n - k),
          lam (segEmb k (n - k) (by omega) c) * (E₁.toEuclideanLin x).ofLp c ^ 2 := by
    have hmat : A₁₁ = (D_sqrt1 * R₁)ᵀ * (D_sqrt1 * R₁) + E₁ᵀ * D_tail * E₁ := by
      have hD : D_sqrt1 * D_sqrt1 = D₁ := by
        rw [Matrix.diagonal_mul_diagonal]; refine congrArg Matrix.diagonal (funext fun a ↦ ?_)
        exact Real.mul_self_sqrt (hlam0 _)
      have hD_tr : D_sqrt1ᵀ = D_sqrt1 := Matrix.diagonal_transpose _
      have hrhs : (D_sqrt1 * R₁)ᵀ * (D_sqrt1 * R₁) = R₁ᵀ * D₁ * R₁ := by
        rw [Matrix.transpose_mul, hD_tr, Matrix.mul_assoc, ← Matrix.mul_assoc D_sqrt1 D_sqrt1, hD,
          ← Matrix.mul_assoc]
      dsimp only [A₁₁]; rw [hA_split U₁ U₁ hQm_U1, hrhs]
    rw [hmat, map_add, LinearMap.add_apply, inner_add_right]
    have h1 : ⟪x, ((D_sqrt1 * R₁)ᵀ * (D_sqrt1 * R₁)).toEuclideanLin x⟫_ℝ =
        ‖D_sqrt1.toEuclideanLin (R₁.toEuclideanLin x)‖ ^ 2 := by
      rw [toEuclideanLin_mul_apply (D_sqrt1 * R₁)ᵀ, ← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        toEuclideanLin_mul_apply D_sqrt1 R₁, real_inner_self_eq_norm_sq]
    have h2 : ⟪x, (E₁ᵀ * D_tail * E₁).toEuclideanLin x⟫_ℝ =
        ∑ c : Fin (n - k),
          lam (segEmb k (n - k) (by omega) c) * (E₁.toEuclideanLin x).ofLp c ^ 2 := by
      rw [Matrix.mul_assoc, toEuclideanLin_mul_apply E₁ᵀ,
        ← Matrix.conjTranspose_eq_transpose_of_trivial E₁,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        toEuclideanLin_mul_apply D_tail E₁, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      change ((D_tail *ᵥ (E₁.toEuclideanLin x).ofLp) c) * star ((E₁.toEuclideanLin x).ofLp c) = _
      rw [Matrix.mulVec_diagonal, star_trivial]; ring
    rw [h1, h2]
  have hD1_le_A11 (x : EuclideanSpace ℝ (Fin r)) :
      ‖D_sqrt1.toEuclideanLin (R₁.toEuclideanLin x)‖ ^ 2 ≤ ⟪x, A₁₁.toEuclideanLin x⟫_ℝ := by
    rw [hA11_quad]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun c _ ↦ mul_nonneg (hlam0 _) (sq_nonneg _))
  let c₁ : ℝ := (1 + 2 * ε₀ / 5) * lam_k
  have hc1_pos : 0 < c₁ := mul_pos (by linarith only [hε0]) hlam_k
  have hc1_le_A11 (x : EuclideanSpace ℝ (Fin r)) : c₁ * ‖x‖ ^ 2 ≤ ⟪x, A₁₁.toEuclideanLin x⟫_ℝ := by
    have hnorm_split : ‖R₁.toEuclideanLin x‖ ^ 2 + ‖E₁.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
        ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint R₁,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint E₁,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
        ← toEuclideanLin_mul_apply R₁ᵀ R₁, ← toEuclideanLin_mul_apply E₁ᵀ E₁, ← inner_add_right,
        ← LinearMap.add_apply, ← map_add, hRE_sum, toEuclideanLin_one_apply]
    have hE_le : ‖E₁.toEuclideanLin x‖ ^ 2 ≤ δ₁ ^ 2 * ‖x‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_toEuclideanLin_le_l2OpNorm E₁ x).trans
        (mul_le_mul_of_nonneg_right hE1_norm (norm_nonneg _))) 2).trans_eq (by ring)
    have hD_ge : (1 + ε₀ / 2) * lam_k * ‖R₁.toEuclideanLin x‖ ^ 2 ≤
        ‖D_sqrt1.toEuclideanLin (R₁.toEuclideanLin x)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      change (1 + ε₀ / 2) * lam_k * ‖(R₁.toEuclideanLin x).ofLp a‖ ^ 2 ≤
        ‖(D_sqrt1 *ᵥ (R₁.toEuclideanLin x).ofLp) a‖ ^ 2
      rw [Matrix.mulVec_diagonal, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow,
        Real.sq_sqrt (hlam0 _)]
      exact mul_le_mul_of_nonneg_right (hlam_top a).le (sq_nonneg _)
    have hδ_le_lin : δ₁ ≤ ε₀ / 128 := by nlinarith only [hδ1, hε0, hε_le]
    have hδ_sq_le : δ₁ ^ 2 ≤ ε₀ / 128 := by nlinarith only [hδ_le_lin, hδ1_nn, hε0, hε_le]
    have hδ_sq : 1 + 2 * ε₀ / 5 ≤ (1 + ε₀ / 2) * (1 - δ₁ ^ 2) := by
      nlinarith only [hδ_sq_le, hε0, hε_le]
    calc c₁ * ‖x‖ ^ 2 = (1 + 2 * ε₀ / 5) * (lam_k * ‖x‖ ^ 2) := by dsimp only [c₁]; ring
      _ ≤ (1 + ε₀ / 2) * (1 - δ₁ ^ 2) * (lam_k * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hδ_sq (mul_nonneg hlam_k.le (sq_nonneg _))
      _ = (1 + ε₀ / 2) * lam_k * ((1 - δ₁ ^ 2) * ‖x‖ ^ 2) := by ring
      _ ≤ (1 + ε₀ / 2) * lam_k * ‖R₁.toEuclideanLin x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (by linarith only [hnorm_split, hE_le]) (by positivity)
      _ ≤ ‖D_sqrt1.toEuclideanLin (R₁.toEuclideanLin x)‖ ^ 2 := hD_ge
      _ ≤ ⟪x, A₁₁.toEuclideanLin x⟫_ℝ := hD1_le_A11 x
  let U₁₁ : Matrix (Fin r) (Fin r) ℝ := hA₁₁.eigenvectorUnitary
  let ν : Fin r → ℝ := hA₁₁.eigenvalues
  have hU11t : U₁₁ᵀ * U₁₁ = 1 := by
    simpa only [U₁₁, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self hA₁₁.eigenvectorUnitary
  have hU11 : U₁₁ * U₁₁ᵀ = 1 := by
    simpa only [U₁₁, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hA₁₁.eigenvectorUnitary
  have hU11_diag : U₁₁ᵀ * A₁₁ * U₁₁ = Matrix.diagonal ν := by
    have h0 := hA₁₁.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h0
    simpa only [U₁₁, ν, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using h0
  have hA11_eq : A₁₁ = U₁₁ * Matrix.diagonal ν * U₁₁ᵀ := by
    calc A₁₁ = (U₁₁ * U₁₁ᵀ) * A₁₁ * (U₁₁ * U₁₁ᵀ) := by rw [hU11, Matrix.one_mul, Matrix.mul_one]
      _ = U₁₁ * (U₁₁ᵀ * A₁₁ * U₁₁) * U₁₁ᵀ := by simp only [Matrix.mul_assoc]
      _ = U₁₁ * Matrix.diagonal ν * U₁₁ᵀ := by rw [hU11_diag]
  have hν_ge (i : Fin r) : c₁ ≤ ν i := by
    let x := WithLp.toLp 2 (U₁₁.col i)
    have hx1 : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [x, Matrix.mul_apply, sq] using
        congrArg (fun M : Matrix (Fin r) (Fin r) ℝ ↦ M i i) hU11t
    have hquad : ⟪x, A₁₁.toEuclideanLin x⟫_ℝ = ν i := by
      have hx_col : x = U₁₁.toEuclideanLin (EuclideanSpace.single i 1) :=
        (toEuclideanLin_single_eq_toLp_col U₁₁ i).symm
      rw [hx_col, ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, ← toEuclideanLin_mul_apply A₁₁ U₁₁,
        ← toEuclideanLin_mul_apply U₁₁ᵀ (A₁₁ * U₁₁),
        ← Matrix.mul_assoc, hU11_diag, PiLp.inner_apply]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]
    have hle := hc1_le_A11 x; rw [hx1, mul_one, hquad] at hle; exact hle
  let A₁₁_half := U₁₁ * Matrix.diagonal (fun i ↦ Real.sqrt (ν i)) * U₁₁ᵀ
  let A₁₁_invhalf := U₁₁ * Matrix.diagonal (fun i ↦ (Real.sqrt (ν i))⁻¹) * U₁₁ᵀ
  let A₁₁_inv := U₁₁ * Matrix.diagonal (fun i ↦ (ν i)⁻¹) * U₁₁ᵀ
  have conj_diag (d₁ d₂ : Fin r → ℝ) :
      (U₁₁ * Matrix.diagonal d₁ * U₁₁ᵀ) * (U₁₁ * Matrix.diagonal d₂ * U₁₁ᵀ) =
        U₁₁ * Matrix.diagonal (fun i ↦ d₁ i * d₂ i) * U₁₁ᵀ := by
    calc (U₁₁ * Matrix.diagonal d₁ * U₁₁ᵀ) * (U₁₁ * Matrix.diagonal d₂ * U₁₁ᵀ)
        = U₁₁ * (Matrix.diagonal d₁ * (U₁₁ᵀ * U₁₁) * Matrix.diagonal d₂) * U₁₁ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U₁₁ * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * U₁₁ᵀ := by
            rw [hU11t, Matrix.mul_one]
      _ = U₁₁ * Matrix.diagonal (fun i ↦ d₁ i * d₂ i) * U₁₁ᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
  have hA11_half_sq : A₁₁_halfᵀ * A₁₁_half = A₁₁ := by
    have htr : A₁₁_halfᵀ = A₁₁_half := by
      simp only [A₁₁_half, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [htr, conj_diag, hA11_eq]
    exact congrArg (fun d ↦ U₁₁ * Matrix.diagonal d * U₁₁ᵀ)
      (funext fun i ↦ Real.mul_self_sqrt ((hc1_pos.le).trans (hν_ge i)))
  have hA11_invhalf_mul : A₁₁_invhalf * A₁₁ = A₁₁_half := by
    rw [hA11_eq, conj_diag]
    refine congrArg (fun d ↦ U₁₁ * Matrix.diagonal d * U₁₁ᵀ) (funext fun i ↦ ?_)
    have hpos := Real.sqrt_pos.mpr (hc1_pos.trans_le (hν_ge i))
    conv_lhs => rhs; rw [← Real.mul_self_sqrt ((hc1_pos.le).trans (hν_ge i))]
    field_simp [hpos.ne']
  have hA11_inv_half : A₁₁_inv * A₁₁_half = A₁₁_invhalf := by
    rw [conj_diag]
    refine congrArg (fun d ↦ U₁₁ * Matrix.diagonal d * U₁₁ᵀ) (funext fun i ↦ ?_)
    have hnn := (hc1_pos.le).trans (hν_ge i)
    have hpos := Real.sqrt_pos.mpr (hc1_pos.trans_le (hν_ge i))
    conv_lhs => lhs; rw [← Real.mul_self_sqrt hnn]
    field_simp [hpos.ne']
  have hU11_norm := l2OpNorm_le_one_of_transpose_mul_self hU11t
  have hU11t_norm := l2OpNorm_transpose_le_one hU11t
  have hA11_inv_norm : Matrix.l2OpNorm A₁₁_inv ≤ c₁⁻¹ := by
    have hd : Matrix.l2OpNorm (Matrix.diagonal fun i ↦ (ν i)⁻¹) ≤ c₁⁻¹ :=
      l2OpNorm_diagonal_le _ (inv_nonneg.mpr hc1_pos.le) fun i ↦ by
        rw [abs_of_nonneg (inv_nonneg.mpr (hc1_pos.le.trans (hν_ge i)))]
        exact inv_anti₀ hc1_pos (hν_ge i)
    exact ((Matrix.l2OpNorm_mul_le _ _).trans (mul_le_mul ((Matrix.l2OpNorm_mul_le _ _).trans
      (mul_le_mul hU11_norm hd (Matrix.l2OpNorm_nonneg _) zero_le_one)) hU11t_norm
      (Matrix.l2OpNorm_nonneg _) (by positivity))).trans_eq (by ring)
  have hA11_invhalf_norm : Matrix.l2OpNorm A₁₁_invhalf ≤ (Real.sqrt c₁)⁻¹ := by
    have hd : Matrix.l2OpNorm (Matrix.diagonal fun i ↦ (Real.sqrt (ν i))⁻¹) ≤
        (Real.sqrt c₁)⁻¹ :=
      l2OpNorm_diagonal_le _ (inv_nonneg.mpr (Real.sqrt_nonneg _)) fun i ↦ by
        rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact inv_anti₀ (Real.sqrt_pos.mpr hc1_pos) (Real.sqrt_le_sqrt (hν_ge i))
    exact ((Matrix.l2OpNorm_mul_le _ _).trans (mul_le_mul ((Matrix.l2OpNorm_mul_le _ _).trans
      (mul_le_mul hU11_norm hd (Matrix.l2OpNorm_nonneg _) zero_le_one)) hU11t_norm
      (Matrix.l2OpNorm_nonneg _) (by positivity))).trans_eq (by ring)
  let X_syl := U₁ᵀ * V_bot; let Y_syl := Wpᵀ * V_bot
  let W_syl := A₁₁_half * X_syl
  have hVbot_split : V_bot = U₁ * X_syl + Wp * Y_syl := by
    have hZ_Vb : (Z * Zᵀ) * V_bot = V_bot := by
      calc (Z * Zᵀ) * V_bot = Z * (Zᵀ * Z) * U_H_bot := by simp only [V_bot, Matrix.mul_assoc]
        _ = V_bot := by rw [hZ, Matrix.mul_one]
    rw [← hZ_Vb, ← hZZt_split, Matrix.add_mul, Matrix.mul_assoc U₁, Matrix.mul_assoc Wp]
  let μ_bot : Fin (p - k) → ℝ := fun c ↦ μ (segEmb k (p - k) (by omega) c)
  have hsyl_eq :
      W_syl - A₁₁_inv * W_syl * Matrix.diagonal μ_bot = -(A₁₁_invhalf * A₁₂ * Y_syl) := by
    have hU1_Vb : U₁ᵀ * A * V_bot = X_syl * Matrix.diagonal μ_bot := by
      have hritz_bot : ritzGram A Z * U_H_bot = U_H_bot * Matrix.diagonal μ_bot :=
        mul_subCols_of_diagonal hUHUHt hUH_diag (segEmb k (p - k) (by omega))
      calc U₁ᵀ * A * V_bot = U₁_Zᵀ * (ritzGram A Z * U_H_bot) := by
            simp only [U₁, V_bot, ritzGram_def, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = U₁_Zᵀ * U_H_bot * Matrix.diagonal μ_bot := by rw [hritz_bot, Matrix.mul_assoc]
        _ = X_syl * Matrix.diagonal μ_bot := by
            simp only [X_syl, U₁, V_bot, Matrix.transpose_mul, Matrix.mul_assoc,
              ← Matrix.mul_assoc Zᵀ Z, hZ, Matrix.one_mul]
    have hsyl0 : A₁₁ * X_syl - X_syl * Matrix.diagonal μ_bot = -(A₁₂ * Y_syl) := by
      have h1 := hU1_Vb; rw [hVbot_split, Matrix.mul_add] at h1
      rw [← Matrix.mul_assoc (U₁ᵀ * A) U₁ X_syl, ← Matrix.mul_assoc (U₁ᵀ * A) Wp Y_syl] at h1
      change A₁₁ * X_syl + A₁₂ * Y_syl = X_syl * Matrix.diagonal μ_bot at h1
      rw [← h1]; abel
    have h2 := congrArg (A₁₁_invhalf * ·) hsyl0
    rw [Matrix.mul_sub, Matrix.mul_neg] at h2
    calc W_syl - A₁₁_inv * W_syl * Matrix.diagonal μ_bot
        = A₁₁_invhalf * (A₁₁ * X_syl) - A₁₁_invhalf * (X_syl * Matrix.diagonal μ_bot) := by
            rw [← Matrix.mul_assoc A₁₁_invhalf A₁₁, hA11_invhalf_mul]
            congr 1; simp only [W_syl, ← hA11_inv_half, Matrix.mul_assoc]
      _ = -(A₁₁_invhalf * A₁₂ * Y_syl) := by
            rw [h2]; simp only [A₁₁_invhalf, Matrix.mul_assoc]
  have hk_lt_n : k < n := by
    have hZinj : Function.Injective Z.toEuclideanLin := fun a b hab ↦ by
      have h := congrArg Zᵀ.toEuclideanLin hab
      rwa [← toEuclideanLin_mul_apply Zᵀ Z, ← toEuclideanLin_mul_apply Zᵀ Z, hZ,
        toEuclideanLin_one_apply, toEuclideanLin_one_apply] at h
    have hp_le_n : p ≤ n := by
      simpa only [finrank_euclideanSpace_fin] using
        (LinearMap.finrank_range_of_inj hZinj).symm.trans_le
          (Submodule.finrank_le (LinearMap.range Z.toEuclideanLin))
    omega
  have hμ_bot_norm : Matrix.l2OpNorm (Matrix.diagonal μ_bot) ≤ lam_k := by
    refine l2OpNorm_diagonal_le _ hlam_k.le fun c ↦ ?_
    have h0 := hμ0 (segEmb k (p - k) (by omega) c)
    have hle_k := hμ_anti (Fin.le_def.mpr (by rw [segEmb_apply]; change k ≤ k + c.1; omega) :
      (⟨k, hkp_lt⟩ : Fin p) ≤ segEmb k (p - k) (by omega) c)
    have heig := eigenvalues₀_ritzGram_le A_hat hZ hH ⟨k, by simpa using hkp_lt⟩
    have hsq := hlam_eq ⟨k, hk_lt_n⟩
    have htail := hlam_tail ⟨k, hk_lt_n⟩ le_rfl
    rw [abs_of_nonneg h0]
    exact hle_k.trans ((heig.trans_eq hsq).trans htail)
  have hY_norm : Matrix.l2OpNorm Y_syl ≤ 1 :=
    l2OpNorm_mul_le_one (l2OpNorm_transpose_le_one hWptWp)
      (l2OpNorm_le_one_of_transpose_mul_self hVbot_orth)
  have hW_norm : Matrix.l2OpNorm W_syl ≤ (3 / 32) * ε₀ * Real.sqrt lam_k := by
    have hw_eq :
        W_syl = A₁₁_inv * W_syl * Matrix.diagonal μ_bot - A₁₁_invhalf * A₁₂ * Y_syl := by
      conv_lhs => rw [sub_eq_iff_eq_add.mp hsyl_eq, neg_add_eq_sub]
    have hw_le : Matrix.l2OpNorm W_syl ≤
        (lam_k / c₁) * Matrix.l2OpNorm W_syl + (Real.sqrt c₁)⁻¹ * (2 * δ₁ * lam_k) := by
      conv_lhs => rw [hw_eq]
      refine (l2OpNorm_sub_le _ _).trans (add_le_add ?_ ?_)
      · have m1 := (Matrix.l2OpNorm_mul_le (A₁₁_inv * W_syl) (Matrix.diagonal μ_bot)).trans
          (mul_le_mul ((Matrix.l2OpNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            hA11_inv_norm (Matrix.l2OpNorm_nonneg _))) hμ_bot_norm (Matrix.l2OpNorm_nonneg _)
            (mul_nonneg (inv_nonneg.mpr hc1_pos.le) (Matrix.l2OpNorm_nonneg _)))
        exact m1.trans_eq (by rw [div_eq_mul_inv]; ring)
      · have m2 := (Matrix.l2OpNorm_mul_le (A₁₁_invhalf * A₁₂) Y_syl).trans
          (mul_le_mul ((Matrix.l2OpNorm_mul_le _ _).trans (mul_le_mul hA11_invhalf_norm hA12_norm
            (Matrix.l2OpNorm_nonneg _) (by positivity))) hY_norm (Matrix.l2OpNorm_nonneg _)
            (by positivity))
        exact m2.trans_eq (mul_one _)
    have hcoeff : ε₀ / 3 ≤ 1 - lam_k / c₁ := by
      rw [show lam_k / c₁ = (1 + 2 * ε₀ / 5)⁻¹ by dsimp only [c₁]; field_simp [hlam_k.ne']]
      rw [show 1 - (1 + 2 * ε₀ / 5)⁻¹ = (2 * ε₀ / 5) / (1 + 2 * ε₀ / 5) by field_simp; ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hε0, hε_le]
    have hsqrt_c1 : Real.sqrt lam_k ≤ Real.sqrt c₁ :=
      Real.sqrt_le_sqrt (by dsimp only [c₁]; nlinarith only [hε0, hlam_k])
    have hrhs : (Real.sqrt c₁)⁻¹ * (2 * δ₁ * lam_k) ≤ 2 * δ₁ * Real.sqrt lam_k := by
      have h1 := mul_le_mul_of_nonneg_right
        (inv_anti₀ (Real.sqrt_pos.mpr hlam_k) hsqrt_c1) (by positivity : 0 ≤ 2 * δ₁ * lam_k)
      have hsq : Real.sqrt lam_k * Real.sqrt lam_k = lam_k := Real.mul_self_sqrt hlam_k.le
      refine h1.trans_eq ?_
      calc (Real.sqrt lam_k)⁻¹ * (2 * δ₁ * lam_k) =
            (Real.sqrt lam_k)⁻¹ * (2 * δ₁ * (Real.sqrt lam_k * Real.sqrt lam_k)) := by rw [hsq]
        _ = 2 * δ₁ * Real.sqrt lam_k := by field_simp [(Real.sqrt_pos.mpr hlam_k).ne']
    have hW1 : (ε₀ / 3) * Matrix.l2OpNorm W_syl ≤ 2 * δ₁ * Real.sqrt lam_k := by
      have h0 :
          (1 - lam_k / c₁) * Matrix.l2OpNorm W_syl ≤ (Real.sqrt c₁)⁻¹ * (2 * δ₁ * lam_k) := by
        linarith only [hw_le]
      exact (mul_le_mul_of_nonneg_right hcoeff (Matrix.l2OpNorm_nonneg _)).trans (h0.trans hrhs)
    have hW2 : Matrix.l2OpNorm W_syl ≤ (6 * δ₁ / ε₀) * Real.sqrt lam_k := by
      rw [← mul_le_mul_iff_right₀ hε0]
      linarith only [hW1, show ((6 * δ₁ / ε₀) * Real.sqrt lam_k) * ε₀ =
        6 * δ₁ * Real.sqrt lam_k by field_simp [hε0.ne']]
    exact hW2.trans (mul_le_mul_of_nonneg_right (by
      rw [div_le_iff₀ hε0]; nlinarith only [hδ1, hε0]) (Real.sqrt_nonneg _))
  have hD1_R1X_norm : Matrix.l2OpNorm (D_sqrt1 * (R₁ * X_syl)) ≤ Matrix.l2OpNorm W_syl := by
    refine l2OpNorm_le_of_forall_norm_toEuclideanLin _ (Matrix.l2OpNorm_nonneg _) fun v ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Matrix.l2OpNorm_nonneg _) (norm_nonneg _))).mp ?_
    rw [mul_pow, toEuclideanLin_mul_apply D_sqrt1, toEuclideanLin_mul_apply R₁]
    have h1 := hD1_le_A11 (X_syl.toEuclideanLin v)
    have h2 : ⟪X_syl.toEuclideanLin v, A₁₁.toEuclideanLin (X_syl.toEuclideanLin v)⟫_ℝ =
        ‖W_syl.toEuclideanLin v‖ ^ 2 := by
      rw [← hA11_half_sq, toEuclideanLin_mul_apply A₁₁_halfᵀ A₁₁_half,
        ← Matrix.conjTranspose_eq_transpose_of_trivial A₁₁_half,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        ← toEuclideanLin_mul_apply A₁₁_half X_syl, ← show W_syl = A₁₁_half * X_syl from rfl,
        real_inner_self_eq_norm_sq]
    exact (h1.trans_eq h2).trans ((pow_le_pow_left₀ (norm_nonneg _)
      (norm_toEuclideanLin_le_l2OpNorm W_syl v) 2).trans_eq (by ring))
  have hfinal_split : D_sqrt1 * (Q₁ᵀ * V_bot) =
      D_sqrt1 * (R₁ * X_syl) + (D_sqrt1 * (Q₁ᵀ * Wp)) * Y_syl := by
    conv_lhs => rw [hVbot_split, Matrix.mul_add, Matrix.mul_add]
    simp only [R₁, Matrix.mul_assoc]
  rw [hfinal_split]
  refine (Matrix.l2OpNorm_add_le _ _).trans ?_
  have hterm2 := (Matrix.l2OpNorm_mul_le (D_sqrt1 * (Q₁ᵀ * Wp)) Y_syl).trans
    (mul_le_mul hD1_Wp_norm hY_norm (Matrix.l2OpNorm_nonneg _) (by positivity))
  have hsum_coef : (3 / 32) * ε₀ + δ₁ ≤ ε₀ / 4 := by nlinarith only [hδ1, hε0, hε_le]
  calc Matrix.l2OpNorm (D_sqrt1 * (R₁ * X_syl)) +
          Matrix.l2OpNorm ((D_sqrt1 * (Q₁ᵀ * Wp)) * Y_syl)
      ≤ (3 / 32) * ε₀ * Real.sqrt lam_k + δ₁ * Real.sqrt lam_k :=
          add_le_add (hD1_R1X_norm.trans hW_norm) (hterm2.trans_eq (mul_one _))
    _ = ((3 / 32) * ε₀ + δ₁) * Real.sqrt lam_k := by ring
    _ ≤ (ε₀ / 4) * Real.sqrt lam_k := mul_le_mul_of_nonneg_right hsum_coef (Real.sqrt_nonneg _)

end Papers.arxiv_2507_10144
