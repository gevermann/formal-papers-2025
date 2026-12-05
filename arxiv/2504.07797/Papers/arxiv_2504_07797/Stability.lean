module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Tiago Roux
   Oliveira, Miroslav Krstic, "Event-Triggered Source Seeking Control for Nonholonomic Systems",
   arXiv:2504.07797, https://arxiv.org/abs/2504.07797. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LyapunovComparison
public import Papers.arxiv_2504_07797.Averaging

/-!
# Rayleigh–Ritz Bounds, Lyapunov Equation, and Exponential Convergence Analysis

Eigenvalue Rayleigh–Ritz inequalities for real symmetric positive-definite matrices, constructive
solvability of the continuous-time Lyapunov equation for Hurwitz matrices, quadratic Lyapunov
dissipation along event-triggered intervals, piecewise exponential decay of the averaged gradient
estimate, and the averaged-pose state convergence bound of Theorem 1.

## Main declarations

- Eigenvalue & Rayleigh–Ritz bounds: `minEigenvalue_le_maxEigenvalue`, `minEigenvalue_pos`,
  `maxEigenvalue_pos`, `rayleigh_ritz_bounds`.
- Lyapunov equation & candidate: `exists_posDef_lyapunov_solution`,
  `exists_posDef_lyapunov_solution_of_posDef`, `lyapunovCandidate`, `lyapunovCandidate_nonneg`,
  `lyapunov_quadratic_identity`, `hasDerivWithinAt_lyapunovCandidate`, `lyapunov_deriv_exact`,
  `erratum_lyapunov_deriv_formula_counterexample`, `lyapunov_deriv_bound`.
- Exponential convergence: `avgGradientEstimate_exp_decay`, `state_error_exp_convergence`.

## Source correspondence

- `ROK_CDC2025_v1.tex`, Section 2 (`L533`–`L555`), Section 3
  (`L736`–`L748`), and Appendix (`L846`–`L994`):
  - `\label{assumption2}`, `\label{eq:LyapEq}` (`L533`–`L537`): `exists_posDef_lyapunov_solution`,
    `exists_posDef_lyapunov_solution_of_posDef`.
  - `\label{eq:lyapunov_dynamicETC_1_pf4}` (`L850`): `lyapunovCandidate`.
  - `\label{ineq:RRI_dynamic_pf4}` (`L854`): `rayleigh_ritz_bounds`.
  - `\label{eq:dotLyapunov_dynamicETC_2_pf4}`–`\label{eq:dotV_ETSSC_v6}` (`L862`–`L898`):
    `lyapunov_deriv_exact`, `erratum_lyapunov_deriv_formula_counterexample`, `lyapunov_deriv_bound`.
  - `\label{METES_eq:barVav_dynamic_pf4}`–`\label{ineq:tildeQav_v1}` (`L931`–`L968`):
    `avgGradientEstimate_exp_decay`.
  - `\label{thm:NETESC_4}`, `\label{eq:normQ_thm}` (`L736`–`L746`, `L988`–`L994`):
    `state_error_exp_convergence` (for the averaged closed-loop pose `qAv (ω₃ * s) + S(s)`).

## Formalization Notes

- `erratum_lyapunov_deriv_formula_counterexample`: `eq:dotLyapunov_dynamicETC_2_pf4` (`L862`–`L863`)
  writes `+ (2 / ω₃) Ĝ_avᵀ P (A - B K) e_av + (2 / ω₃) Ĝ_avᵀ P (A - B K) Δ̄`, whereas
  differentiating `Ĝ_avᵀ P Ĝ_av` along `eq:dhatG_ETSSC_v_5` (`L694`) yields
  `- (2 / ω₃) Ĝ_avᵀ P B K e_av + (2 / ω₃) Ĝ_avᵀ P Δ̄` (`lyapunov_deriv_exact`).
- In `ROK_CDC2025_v1.tex` (`eq:barVav_dynamic_pf4`–`ineq:Vav_dynamic_pf4`, `L915`–`L919`), the
  exponent momentarily omits `- t̄_k` before self-correcting at `L921`–`L924` (`METES_eq:mmd_2_s`);
  here piecewise decay across `[t̄_k, t̄_{k+1})` (`k < N`) is established directly via
  `ODE.piecewise_le_mul_exp_of_hasDerivWithinAt_fin`. Because admissible gains satisfy
  `a₁ ω₃ |J₂(a₃)| > 0`, `0 ≤ Ξ(Ĝ_av, e_av)` can only hold prior to entering the residual ball
  (see `Zeno.lean` and `README.md#formalization-notes` §4), so finite pre-residual-ball prefixes
  `[0, t N]` are both
  sharp and non-vacuous. As shown in `Zeno.lean` and `README.md#formalization-notes` §5, genuine
  zero-order-hold
  feedback fails the original-system `O(1 / ω₃)` Plotnikov proximity (`eq:plotnikov`), so
  `state_error_exp_convergence` establishes `eq:normQ_thm` directly for the averaged pose
  `qAv (ω₃ * s) + S(s)`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2504_07797

noncomputable section

/-! ### 1. Eigenvalue Bounds and Rayleigh–Ritz Inequality -/

/-- Minimum eigenvalue never exceeds maximum eigenvalue on `Fin 3`. -/
theorem minEigenvalue_le_maxEigenvalue {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) :
    minEigenvalue hM ≤ maxEigenvalue hM :=
  (Finset.inf'_le (Matrix.IsHermitian.eigenvalues hM) (Finset.mem_univ (0 : Fin 3))).trans
    (Finset.le_sup' (Matrix.IsHermitian.eigenvalues hM) (Finset.mem_univ (0 : Fin 3)))

/-- Every symmetric positive-definite `3 × 3` matrix has strictly positive minimum eigenvalue. -/
theorem minEigenvalue_pos {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) (hpos : M.PosDef) :
    0 < minEigenvalue hM := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (Matrix.IsHermitian.eigenvalues hM)
  rw [minEigenvalue_def, hi]
  exact hpos.eigenvalues_pos i

/-- Every symmetric positive-definite `3 × 3` matrix has strictly positive maximum eigenvalue. -/
theorem maxEigenvalue_pos {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) (hpos : M.PosDef) :
    0 < maxEigenvalue hM :=
  (minEigenvalue_pos hM hpos).trans_le (minEigenvalue_le_maxEigenvalue hM)

private lemma toEuclideanLin_mul_apply (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin (A * B) x =
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  ext i
  simp [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin 3) (Fin 3) ℝ) x = x := by
  ext i
  simp

private lemma toEuclideanLin_eigenvectorBasis {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : M.IsHermitian) (j : Fin 3) :
    Matrix.toEuclideanLin M (hH.eigenvectorBasis j) =
      (hH.eigenvalues j) • hH.eigenvectorBasis j := by
  ext i
  simp only [Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul]
  have hmul := congr_fun (hH.mulVec_eigenvectorBasis j) i
  simpa only [Pi.smul_apply, smul_eq_mul] using hmul

private lemma inner_toEuclideanLin_eq_sum_eigenvalues {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.IsSymm) (x : EuclideanSpace ℝ (Fin 3)) :
    let hH : M.IsHermitian := hM
    ⟪x, Matrix.toEuclideanLin M x⟫ =
      ∑ j : Fin 3, hH.eigenvalues j * ⟪hH.eigenvectorBasis j, x⟫ ^ 2 := by
  intro hH
  set b := hH.eigenvectorBasis
  have hx : x = ∑ j : Fin 3, ⟪b j, x⟫ • b j := by
    simpa only [b.repr_apply_apply] using (b.sum_repr x).symm
  have hMx : Matrix.toEuclideanLin M x =
      ∑ j : Fin 3, (⟪b j, x⟫ * hH.eigenvalues j) • b j := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, toEuclideanLin_eigenvectorBasis hH j, smul_smul]
  rw [hMx]
  have h1 : ⟪x, ∑ j : Fin 3, (⟪b j, x⟫ * hH.eigenvalues j) • b j⟫ =
      ⟪∑ i : Fin 3, ⟪b i, x⟫ • b i,
        ∑ j : Fin 3, (⟪b j, x⟫ * hH.eigenvalues j) • b j⟫ := by
    rw [← hx]
  rw [h1, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
    simp only [starRingEnd_apply, star_trivial, one_pow]
    ring
  · intro j _ hji
    rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hji.symm, mul_zero, mul_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- **Rayleigh–Ritz inequality** (`ineq:RRI_dynamic_pf4`):
`λ_min(M) ‖x‖² ≤ ⟪x, M x⟫ ≤ λ_max(M) ‖x‖²` for every real symmetric `3 × 3` matrix `M`. -/
theorem rayleigh_ritz_bounds {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    (x : EuclideanSpace ℝ (Fin 3)) :
    minEigenvalue hM * ‖x‖ ^ 2 ≤ ⟪x, Matrix.toEuclideanLin M x⟫ ∧
      ⟪x, Matrix.toEuclideanLin M x⟫ ≤ maxEigenvalue hM * ‖x‖ ^ 2 := by
  let hH : M.IsHermitian := hM
  set b := hH.eigenvectorBasis
  have hnorm : ‖x‖ ^ 2 = ∑ j : Fin 3, ⟪b j, x⟫ ^ 2 := by
    rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
    simp [b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  rw [inner_toEuclideanLin_eq_sum_eigenvalues hM x, hnorm, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun j _ ↦ ?_, Finset.sum_le_sum fun j _ ↦ ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (Finset.inf'_le (Matrix.IsHermitian.eigenvalues hM) (Finset.mem_univ j)) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (Finset.le_sup' (Matrix.IsHermitian.eigenvalues hM) (Finset.mem_univ j)) (sq_nonneg _)

/-! ### 2. Continuous-Time Lyapunov Equation for Hurwitz Matrices -/

/-- Constructive solvability of the continuous-time Lyapunov equation (`Assumption 2`, `eq:LyapEq`)
for an arbitrary symmetric positive-definite matrix `Q = Qᵀ > 0`: for any Hurwitz matrix
`Acl : Matrix (Fin 3) (Fin 3) ℝ`, there exists `P = Pᵀ > 0` with `Aclᵀ P + P Acl = -Q`. -/
theorem exists_posDef_lyapunov_solution_of_posDef {Acl Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hAcl : Acl.IsHurwitzStable) (hQ : Q.PosDef) :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (_hPsym : P.IsSymm),
      P.PosDef ∧ Aclᵀ * P + P * Acl = -Q := by
  let hQsym : Q.IsHermitian := hQ.isHermitian
  let b := hQsym.eigenvectorBasis
  let μ := hQsym.eigenvalues
  have hμ_pos : ∀ j : Fin 3, 0 < μ j := fun j ↦ hQ.eigenvalues_pos j
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Acl)
  have hB : B.IsHurwitzStable := by
    let eLp : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
    have hconj : eLp.symm.toContinuousLinearMap.comp
        ((LinearMap.toContinuousLinearMap Acl.mulVecLin).comp eLp.toContinuousLinearMap) = B := by
      ext u i
      simp [B, eLp]
    rw [← hconj]
    exact (ContinuousLinearMap.isHurwitzStable_conj_iff eLp.symm
      (LinearMap.toContinuousLinearMap Acl.mulVecLin)).mpr
      ((Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff Acl).mpr hAcl)
  let T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ∑ j : Fin 3, Real.sqrt (μ j) • ((innerSL ℝ (b j)).smulRight (b j))
  let Tinv : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ∑ j : Fin 3, (Real.sqrt (μ j))⁻¹ • ((innerSL ℝ (b j)).smulRight (b j))
  have hT_apply : ∀ x : EuclideanSpace ℝ (Fin 3),
      T x = ∑ j : Fin 3, (Real.sqrt (μ j) * ⟪b j, x⟫) • b j := by
    intro x
    simp only [T, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
  have hTinv_apply : ∀ x : EuclideanSpace ℝ (Fin 3),
      Tinv x = ∑ j : Fin 3, ((Real.sqrt (μ j))⁻¹ * ⟪b j, x⟫) • b j := by
    intro x
    simp only [Tinv, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
  have hT_Tinv : ∀ x : EuclideanSpace ℝ (Fin 3), T (Tinv x) = x := by
    intro x
    rw [hT_apply, hTinv_apply]
    have hcoeff : ∀ j : Fin 3,
        Real.sqrt (μ j) * ⟪b j, ∑ k : Fin 3, ((Real.sqrt (μ k))⁻¹ * ⟪b k, x⟫) • b k⟫ =
          ⟪b j, x⟫ := by
      intro j
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow,
          mul_one, ← mul_assoc,
          mul_inv_cancel₀ (Real.sqrt_pos.mpr (hμ_pos j)).ne', one_mul]
      · intro k _ hkj
        rw [inner_smul_right, b.orthonormal.2 hkj.symm, mul_zero]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    simp_rw [hcoeff]
    simpa only [b.repr_apply_apply] using b.sum_repr x
  have hTinv_T : ∀ x : EuclideanSpace ℝ (Fin 3), Tinv (T x) = x := by
    intro x
    rw [hTinv_apply, hT_apply]
    have hcoeff : ∀ j : Fin 3,
        (Real.sqrt (μ j))⁻¹ * ⟪b j, ∑ k : Fin 3, (Real.sqrt (μ k) * ⟪b k, x⟫) • b k⟫ =
          ⟪b j, x⟫ := by
      intro j
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow,
          mul_one, ← mul_assoc,
          inv_mul_cancel₀ (Real.sqrt_pos.mpr (hμ_pos j)).ne', one_mul]
      · intro k _ hkj
        rw [inner_smul_right, b.orthonormal.2 hkj.symm, mul_zero]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    simp_rw [hcoeff]
    simpa only [b.repr_apply_apply] using b.sum_repr x
  have hT_symm : ∀ u v : EuclideanSpace ℝ (Fin 3), ⟪T u, v⟫ = ⟪u, T v⟫ := by
    intro u v
    rw [hT_apply, hT_apply, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, real_inner_comm (b j) u]
    simp only [starRingEnd_apply, star_trivial]
    ring
  have hT_sq : ∀ u : EuclideanSpace ℝ (Fin 3), T (T u) = Matrix.toEuclideanLin Q u := by
    intro u
    rw [hT_apply, hT_apply]
    have hcoeff : ∀ j : Fin 3,
        Real.sqrt (μ j) * ⟪b j, ∑ k : Fin 3, (Real.sqrt (μ k) * ⟪b k, u⟫) • b k⟫ =
          μ j * ⟪b j, u⟫ := by
      intro j
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow,
          mul_one, ← mul_assoc,
          Real.mul_self_sqrt (hμ_pos j).le]
      · intro k _ hkj
        rw [inner_smul_right, b.orthonormal.2 hkj.symm, mul_zero]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    simp_rw [hcoeff]
    have hu : u = ∑ j : Fin 3, ⟪b j, u⟫ • b j := by
      simpa only [b.repr_apply_apply] using (b.sum_repr u).symm
    conv_rhs => rw [hu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, toEuclideanLin_eigenvectorBasis hQsym j, smul_smul, mul_comm]
  let Tcle : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toLinearEquiv :=
        { toFun := T
          invFun := Tinv
          left_inv := hTinv_T
          right_inv := hT_Tinv
          map_add' := T.map_add
          map_smul' := T.map_smul }
      continuous_toFun := T.continuous
      continuous_invFun := Tinv.continuous }
  let BQ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    Tcle.toContinuousLinearMap.comp (B.comp Tcle.symm.toContinuousLinearMap)
  have hBQ : BQ.IsHurwitzStable := (ContinuousLinearMap.isHurwitzStable_conj_iff Tcle B).mpr hB
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i 1
  let P : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ BQ.lyapunovBilinForm (T (e i)) (T (e j))
  have hP_symm : P.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, P, Matrix.of_apply]
    exact BQ.lyapunovBilinForm_symm (T (e j)) (T (e i))
  have hP_bilin : ∀ u v : EuclideanSpace ℝ (Fin 3),
      ⟪u, Matrix.toEuclideanLin P v⟫ = BQ.lyapunovBilinForm (T u) (T v) := by
    intro u v
    have hu : u = ∑ i : Fin 3, u i • e i := by
      ext k
      simp [e, Finset.sum_apply, Pi.single_apply]
    have hv : v = ∑ j : Fin 3, v j • e j := by
      ext k
      simp [e, Finset.sum_apply, Pi.single_apply]
    have h1 : ⟪u, Matrix.toEuclideanLin P v⟫ = ∑ i : Fin 3, ∑ j : Fin 3, u i * (v j * P i j) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Matrix.toLpLin_apply, Matrix.mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have h2 : BQ.lyapunovBilinForm (T u) (T v) =
        ∑ i : Fin 3, ∑ j : Fin 3, u i * (v j * BQ.lyapunovBilinForm (T (e i)) (T (e j))) := by
      conv_lhs => rw [hu, hv, map_sum, map_sum]
      have hleft : ∀ x : EuclideanSpace ℝ (Fin 3),
          BQ.lyapunovBilinForm (∑ i : Fin 3, T (u i • e i)) x =
            ∑ i : Fin 3, u i * BQ.lyapunovBilinForm (T (e i)) x := by
        intro x
        induction (Finset.univ : Finset (Fin 3)) using Finset.induction_on with
        | empty => simp [BQ.lyapunovBilinForm_zero_left]
        | @insert a s ha ih =>
            rw [Finset.sum_insert ha, hBQ.lyapunovBilinForm_add_left, map_smul,
              BQ.lyapunovBilinForm_smul_left, ih, Finset.sum_insert ha]
      have hright : ∀ i : Fin 3,
          BQ.lyapunovBilinForm (T (e i)) (∑ j : Fin 3, T (v j • e j)) =
            ∑ j : Fin 3, v j * BQ.lyapunovBilinForm (T (e i)) (T (e j)) := by
        intro i
        induction (Finset.univ : Finset (Fin 3)) using Finset.induction_on with
        | empty => simp [BQ.lyapunovBilinForm_zero_right]
        | @insert a s ha ih =>
            rw [Finset.sum_insert ha, hBQ.lyapunovBilinForm_add_right, map_smul,
              BQ.lyapunovBilinForm_smul_right, ih, Finset.sum_insert ha]
      rw [hleft]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hright i, Finset.mul_sum]
    rw [h1, h2]
    rfl
  have hP_pos : P.PosDef := by
    refine ⟨hP_symm, fun x hx ↦ ?_⟩
    let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (⇑x)
    have hu : u ≠ 0 := by
      intro h
      apply hx
      ext i
      exact congr_fun (congr_arg (WithLp.ofLp (p := 2)) h) i
    have hTu : T u ≠ 0 := fun h ↦ hu (Tcle.injective (by simpa [Tcle] using h))
    have hquad := hP_bilin u u
    have hlow := hBQ.le_lyapunovQuadratic (T u)
    rw [BQ.lyapunovQuadratic_def] at hlow
    have hpos_u : 0 < (1 / (2 * (‖BQ‖ + 1))) * ‖T u‖ ^ 2 :=
      mul_pos (one_div_pos.mpr (by positivity)) (sq_pos_of_pos (norm_pos_iff.mpr hTu))
    have hsum_eq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * P i j * xj) =
        ⟪u, Matrix.toEuclideanLin P u⟫ := by
      rw [Finsupp.sum_fintype x _ (fun _ ↦ by
        simp only [star_zero, zero_mul]
        exact Finset.sum_const_zero)]
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦
        Finsupp.sum_fintype x (fun j xj ↦ star (x i) * P i j * xj) (fun _ ↦ mul_zero _)) ?_
      simp only [u, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, star_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    linarith
  have hlyap : Aclᵀ * P + P * Acl = -Q := by
    ext i j
    have hpol := hBQ.two_mul_lyapunovBilinForm_apply (T (e i) + T (e j))
    have hi := hBQ.two_mul_lyapunovBilinForm_apply (T (e i))
    have hj := hBQ.two_mul_lyapunovBilinForm_apply (T (e j))
    have hcross : BQ.lyapunovBilinForm (T (e i)) (BQ (T (e j))) +
        BQ.lyapunovBilinForm (T (e j)) (BQ (T (e i))) = -⟪T (e i), T (e j)⟫ := by
      have h1 : BQ.lyapunovBilinForm (T (e i) + T (e j)) (BQ (T (e i) + T (e j))) =
          BQ.lyapunovBilinForm (T (e i)) (BQ (T (e i))) +
            BQ.lyapunovBilinForm (T (e i)) (BQ (T (e j))) +
            BQ.lyapunovBilinForm (T (e j)) (BQ (T (e i))) +
            BQ.lyapunovBilinForm (T (e j)) (BQ (T (e j))) := by
        rw [map_add, hBQ.lyapunovBilinForm_add_left, hBQ.lyapunovBilinForm_add_right,
          hBQ.lyapunovBilinForm_add_right]
        ring
      have h2 : ‖T (e i) + T (e j)‖ ^ 2 =
          ‖T (e i)‖ ^ 2 + 2 * ⟪T (e i), T (e j)⟫ + ‖T (e j)‖ ^ 2 :=
        norm_add_sq_real (T (e i)) (T (e j))
      linarith
    have hBQ_T : ∀ w : EuclideanSpace ℝ (Fin 3), BQ (T w) = T (B w) := fun w ↦ by
      change T (B (Tinv (T w))) = T (B w)
      rw [hTinv_T]
    have hmat : ⟪e i, Matrix.toEuclideanLin (Aclᵀ * P + P * Acl) (e j)⟫ =
        BQ.lyapunovBilinForm (BQ (T (e i))) (T (e j)) +
          BQ.lyapunovBilinForm (T (e i)) (BQ (T (e j))) := by
      have hleft_eq : ⟪e i, Matrix.toEuclideanLin (Aclᵀ * P) (e j)⟫ =
          ⟪B (e i), Matrix.toEuclideanLin P (e j)⟫ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          Matrix.toLpLin_apply, B, LinearMap.coe_toContinuousLinearMap',
          ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        rw [Matrix.mulVec_transpose]
      have hright_eq : ⟪e i, Matrix.toEuclideanLin (P * Acl) (e j)⟫ =
          ⟪e i, Matrix.toEuclideanLin P (B (e j))⟫ := by
        simp only [Matrix.toLpLin_apply, B, LinearMap.coe_toContinuousLinearMap',
          ← Matrix.mulVec_mulVec]
      rw [map_add, LinearMap.add_apply, inner_add_right,
        hleft_eq, hright_eq, hP_bilin, hP_bilin, hBQ_T, hBQ_T]
    rw [BQ.lyapunovBilinForm_symm (BQ (T (e i))) (T (e j))] at hmat
    have hij_lhs : (Aclᵀ * P + P * Acl) i j =
        ⟪e i, Matrix.toEuclideanLin (Aclᵀ * P + P * Acl) (e j)⟫ := by
      simp [e, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct,
        Pi.single_apply, Matrix.mul_apply, Matrix.mulVec]
    have hij_rhs : (-Q) i j = -⟪T (e i), T (e j)⟫ := by
      rw [hT_symm, hT_sq]
      simp [e, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct,
        Pi.single_apply]
    linarith
  exact ⟨P, hP_symm, hP_pos, hlyap⟩

/-- Constructive solvability of the continuous-time Lyapunov equation (`Assumption 2`, `eq:LyapEq`)
with `Q = I₃`: for any Hurwitz matrix `Acl : Matrix (Fin 3) (Fin 3) ℝ`, there exists `P = Pᵀ > 0`
solving `Aclᵀ P + P Acl = -I₃`. -/
theorem exists_posDef_lyapunov_solution {Acl : Matrix (Fin 3) (Fin 3) ℝ}
    (hAcl : Acl.IsHurwitzStable) :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (_hPsym : P.IsSymm),
      P.PosDef ∧ Aclᵀ * P + P * Acl = -(1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hOne : (1 : Matrix (Fin 3) (Fin 3) ℝ).PosDef := by
    refine ⟨Matrix.isSymm_one, fun x hx ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp hx
    rw [Finsupp.sum_fintype x _ (fun _ ↦ by
      simp only [star_zero, zero_mul]
      exact Finset.sum_const_zero)]
    rw [Finset.sum_congr rfl fun i _ ↦
      Finsupp.sum_fintype x (fun j xj ↦ star (x i) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * xj)
        (fun _ ↦ mul_zero _)]
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, star_trivial]
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  exact exists_posDef_lyapunov_solution_of_posDef hAcl hOne

/-! ### 3. Quadratic Lyapunov Function and Inter-Event Dissipation -/

/-- Quadratic Lyapunov candidate `V_av(g) = gᵀ P g` (`eq:lyapunov_dynamicETC_1_pf4`). -/
def lyapunovCandidate (P : Matrix (Fin 3) (Fin 3) ℝ) (g : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪g, Matrix.toEuclideanLin P g⟫

lemma lyapunovCandidate_def (P : Matrix (Fin 3) (Fin 3) ℝ) :
    lyapunovCandidate P = fun g ↦ ⟪g, Matrix.toEuclideanLin P g⟫ := rfl

@[simp]
lemma lyapunovCandidate_apply (P : Matrix (Fin 3) (Fin 3) ℝ) (g : EuclideanSpace ℝ (Fin 3)) :
    lyapunovCandidate P g = ⟪g, Matrix.toEuclideanLin P g⟫ := rfl

/-- Nonnegativity of `V_av(g) = gᵀ P g` for symmetric `P`. -/
lemma lyapunovCandidate_nonneg {P : Matrix (Fin 3) (Fin 3) ℝ} (hPsym : P.IsSymm)
    (hPpos : P.PosDef) (g : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ lyapunovCandidate P g := by
  have hrr := (rayleigh_ritz_bounds hPsym g).1
  have hmin : 0 < minEigenvalue hPsym := minEigenvalue_pos hPsym hPpos
  rw [lyapunovCandidate_apply]
  nlinarith [sq_nonneg ‖g‖]

/-- Algebraic Lyapunov identity `2 ⟪g, P Acl g⟫ = -⟪g, Q g⟫` whenever `Pᵀ = P` and
`Aclᵀ P + P Acl = -Q`. -/
theorem lyapunov_quadratic_identity {Acl P Q : Matrix (Fin 3) (Fin 3) ℝ} (hPsym : P.IsSymm)
    (hlyap : Aclᵀ * P + P * Acl = -Q) (g : EuclideanSpace ℝ (Fin 3)) :
    2 * ⟪g, Matrix.toEuclideanLin P (Matrix.toEuclideanLin Acl g)⟫ =
      -⟪g, Matrix.toEuclideanLin Q g⟫ := by
  have h1 : ⟪g, Matrix.toEuclideanLin P (Matrix.toEuclideanLin Acl g)⟫ =
      ⟪Matrix.toEuclideanLin Acl g, Matrix.toEuclideanLin P g⟫ := by
    rw [real_inner_comm]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toLpLin_apply, Matrix.dotProduct_mulVec]
    have hvec : (WithLp.ofLp g) ᵥ* P = P *ᵥ (WithLp.ofLp g) := by
      ext i
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hPsym.apply i j, mul_comm]
    rw [hvec]
  have h2 : ⟪Matrix.toEuclideanLin Acl g, Matrix.toEuclideanLin P g⟫ =
      ⟪g, Matrix.toEuclideanLin Aclᵀ (Matrix.toEuclideanLin P g)⟫ := by
    rw [← toEuclideanLin_mul_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toLpLin_apply, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.mulVec_transpose]
  have h3 : ⟪g, Matrix.toEuclideanLin (Aclᵀ * P + P * Acl) g⟫ =
      ⟪g, Matrix.toEuclideanLin (-Q) g⟫ := by rw [hlyap]
  rw [map_add, LinearMap.add_apply, inner_add_right,
    map_neg, LinearMap.neg_apply, inner_neg_right,
    toEuclideanLin_mul_apply, toEuclideanLin_mul_apply] at h3
  linarith

/-- Right-derivative of `s ↦ V_av(gAv s)` along a differentiable trajectory segment. -/
theorem hasDerivWithinAt_lyapunovCandidate {P : Matrix (Fin 3) (Fin 3) ℝ} (hPsym : P.IsSymm)
    {gAv : ℝ → EuclideanSpace ℝ (Fin 3)} {gAv' : EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hg : HasDerivWithinAt gAv gAv' (Ici s) s) :
    HasDerivWithinAt (fun τ ↦ lyapunovCandidate P (gAv τ))
      (2 * ⟪gAv s, Matrix.toEuclideanLin P gAv'⟫) (Ici s) s := by
  let PL : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)
  have hPL : HasDerivWithinAt (fun τ ↦ PL (gAv τ)) (PL gAv') (Ici s) s :=
    PL.hasFDerivAt.comp_hasDerivWithinAt s hg
  have hinner := HasDerivWithinAt.inner ℝ hg hPL
  have hsym : ⟪gAv s, PL gAv'⟫ = ⟪gAv', PL (gAv s)⟫ := by
    rw [real_inner_comm]
    simp only [PL, LinearMap.coe_toContinuousLinearMap', EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, Matrix.toLpLin_apply, Matrix.dotProduct_mulVec]
    have hvec : (WithLp.ofLp (gAv s)) ᵥ* P = P *ᵥ (WithLp.ofLp (gAv s)) := by
      ext i
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hPsym.apply i j, mul_comm]
    rw [hvec]
  refine hinner.congr_deriv ?_
  dsimp [PL] at hsym ⊢
  linarith

/-- Exact Lyapunov derivative identity along `eq:dhatG_ETSSC_v_5` (`L694`):
`2 ⟪gAv, P gAv'⟫ = (1 / ω₃) (-⟪gAv, Q gAv⟫ - 2 ⟪gAv, P B K eAv⟫ + 2 ⟪gAv, P Δ̄⟫)`. -/
theorem lyapunov_deriv_exact (a₁ a₃ ω₃ thetaStar : ℝ) (K : Matrix (Fin 2) (Fin 3) ℝ)
    {P Q : Matrix (Fin 3) (Fin 3) ℝ} (hPsym : P.IsSymm)
    (hlyap : (avgStateMatrix a₁ a₃ ω₃ thetaStar - avgInputMatrix a₃ thetaStar * K)ᵀ * P +
      P * (avgStateMatrix a₁ a₃ ω₃ thetaStar - avgInputMatrix a₃ thetaStar * K) = -Q)
    (gAv eAv : EuclideanSpace ℝ (Fin 3)) :
    2 * ⟪gAv, Matrix.toEuclideanLin P
        (avgGradientDynamicsRhs a₁ a₃ ω₃ thetaStar K gAv eAv)⟫ =
      (1 / ω₃) * (-⟪gAv, Matrix.toEuclideanLin Q gAv⟫ -
        2 * ⟪gAv, Matrix.toEuclideanLin (P * (avgInputMatrix a₃ thetaStar * K)) eAv⟫ +
        2 * ⟪gAv, Matrix.toEuclideanLin P (avgDisturbance a₁ a₃ ω₃ thetaStar)⟫) := by
  set Acl := avgStateMatrix a₁ a₃ ω₃ thetaStar - avgInputMatrix a₃ thetaStar * K
  set BK := avgInputMatrix a₃ thetaStar * K
  set Δbar := avgDisturbance a₁ a₃ ω₃ thetaStar
  rw [avgGradientDynamicsRhs_apply]
  change 2 * ⟪gAv, Matrix.toEuclideanLin P
      ((1 / ω₃) • ((Matrix.toEuclideanLin Acl gAv - Matrix.toEuclideanLin BK eAv) + Δbar))⟫ =
    (1 / ω₃) * (-⟪gAv, Matrix.toEuclideanLin Q gAv⟫ -
      2 * ⟪gAv, Matrix.toEuclideanLin (P * BK) eAv⟫ +
      2 * ⟪gAv, Matrix.toEuclideanLin P Δbar⟫)
  rw [map_smul, inner_smul_right, map_add, map_sub, inner_add_right, inner_sub_right]
  have hquad := lyapunov_quadratic_identity hPsym hlyap gAv
  calc 2 * ((1 / ω₃) * ((⟪gAv, Matrix.toEuclideanLin P (Matrix.toEuclideanLin Acl gAv)⟫ -
        ⟪gAv, Matrix.toEuclideanLin P (Matrix.toEuclideanLin BK eAv)⟫) +
        ⟪gAv, Matrix.toEuclideanLin P Δbar⟫))
      = (1 / ω₃) * (2 * ⟪gAv, Matrix.toEuclideanLin P (Matrix.toEuclideanLin Acl gAv)⟫ -
          2 * ⟪gAv, Matrix.toEuclideanLin P (Matrix.toEuclideanLin BK eAv)⟫ +
          2 * ⟪gAv, Matrix.toEuclideanLin P Δbar⟫) := by ring
    _ = (1 / ω₃) * (-⟪gAv, Matrix.toEuclideanLin Q gAv⟫ -
          2 * ⟪gAv, Matrix.toEuclideanLin (P * BK) eAv⟫ +
          2 * ⟪gAv, Matrix.toEuclideanLin P Δbar⟫) := by
        rw [hquad, toEuclideanLin_mul_apply]

/-- Positivity of the second Bessel function at `1`: `0 < J₂(1)`. -/
theorem besselJ_two_one_pos : 0 < Real.besselJ 2 1 := by
  let f : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ (2 * j + 2) /
    ((j.factorial : ℝ) * ((j + 2).factorial : ℝ))
  have hsum : HasSum f (Real.besselJ 2 1) := by
    simpa [f] using Real.hasSum_besselJ_natCast 2 1
  have heven : Summable (fun k : ℕ ↦ f (2 * k)) :=
    hsum.summable.comp_injective (fun _ _ h ↦ by omega)
  have hodd : Summable (fun k : ℕ ↦ f (2 * k + 1)) :=
    hsum.summable.comp_injective (fun _ _ h ↦ by omega)
  have heven_odd : HasSum (fun k : ℕ ↦ f (2 * k) + f (2 * k + 1)) (Real.besselJ 2 1) := by
    rw [← hsum.tsum_eq, ← tsum_even_add_odd heven hodd, ← heven.tsum_add hodd]
    exact (heven.add hodd).hasSum
  have hpair_nonneg : ∀ k : ℕ, 0 ≤ f (2 * k) + f (2 * k + 1) := by
    intro k
    dsimp [f]
    have hpow1 : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    have hpow2 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hpow1, hpow2, one_mul, neg_one_mul]
    have hden1 : (0 : ℝ) < ((2 * k).factorial : ℝ) * ((2 * k + 2).factorial : ℝ) := by positivity
    have hden2 : (0 : ℝ) < ((2 * k + 1).factorial : ℝ) * ((2 * k + 1 + 2).factorial : ℝ) := by
      positivity
    have hfac1 : ((2 * k + 1).factorial : ℝ) = ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hfac2 : ((2 * k + 1 + 2).factorial : ℝ) =
        ((2 * k + 3 : ℕ) : ℝ) * ((2 * k + 2).factorial : ℝ) := by
      have heq : 2 * k + 1 + 2 = (2 * k + 2) + 1 := by omega
      rw [heq, Nat.factorial_succ, Nat.cast_mul]
    have hpow_rel : (1 / 2 : ℝ) ^ (2 * (2 * k + 1) + 2) =
        (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * (2 * k) + 2) := by
      have heq : 2 * (2 * k + 1) + 2 = (2 * (2 * k) + 2) + 2 := by omega
      rw [heq, pow_add]; norm_num; ring
    have hge1 : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
      have h3 : (1 : ℝ) ≤ ((2 * k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k + 3)
      nlinarith
    have hterm_le : (1 / 2 : ℝ) ^ (2 * (2 * k + 1) + 2) /
        (((2 * k + 1).factorial : ℝ) * ((2 * k + 1 + 2).factorial : ℝ)) ≤
        (1 / 2 : ℝ) ^ (2 * (2 * k) + 2) /
          (((2 * k).factorial : ℝ) * ((2 * k + 2).factorial : ℝ)) := by
      rw [div_le_div_iff₀ hden2 hden1, hpow_rel, hfac1, hfac2]
      have hp : 0 ≤ (1 / 2 : ℝ) ^ (2 * (2 * k) + 2) := by positivity
      have hf : 0 ≤ ((2 * k).factorial : ℝ) * ((2 * k + 2).factorial : ℝ) := by positivity
      have hpf : 0 ≤ (1 / 2 : ℝ) ^ (2 * (2 * k) + 2) *
          (((2 * k).factorial : ℝ) * ((2 * k + 2).factorial : ℝ)) := mul_nonneg hp hf
      calc (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * (2 * k) + 2) *
            (((2 * k).factorial : ℝ) * ((2 * k + 2).factorial : ℝ))
          ≤ 1 * (1 / 2 : ℝ) ^ (2 * (2 * k) + 2) *
              (((2 * k).factorial : ℝ) * ((2 * k + 2).factorial : ℝ)) := by nlinarith
        _ ≤ (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ)) *
              (1 / 2 : ℝ) ^ (2 * (2 * k) + 2) *
              (((2 * k).factorial : ℝ) * ((2 * k + 2).factorial : ℝ)) := by nlinarith
        _ = (1 / 2 : ℝ) ^ (2 * (2 * k) + 2) *
              (((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) *
                (((2 * k + 3 : ℕ) : ℝ) * ((2 * k + 2).factorial : ℝ))) := by ring
    rw [neg_div]
    linarith
  have h0 : 0 < f 0 + f 1 := by
    dsimp [f]
    norm_num [Nat.factorial]
  have hsum_tail := (hasSum_nat_add_iff' 1).mpr heven_odd
  rw [← heven_odd.tsum_eq] at hsum_tail
  have htail_nonneg : 0 ≤ ∑' k : ℕ, (f (2 * (k + 1)) + f (2 * (k + 1) + 1)) :=
    tsum_nonneg fun k ↦ hpair_nonneg (k + 1)
  have hsub := hsum_tail.tsum_eq
  rw [heven_odd.tsum_eq] at hsub
  simp only [Finset.sum_range_one] at hsub
  linarith

/-- Counterexample showing `eq:dotLyapunov_dynamicETC_2_pf4` (`L862`–`L863`, which writes
`+ (2 / ω₃) Ĝ_avᵀ P (A - B K) e_av + (2 / ω₃) Ĝ_avᵀ P (A - B K) Δ̄`) disagrees with the exact
derivative `2 ⟪gAv, P gAv'⟫` along `eq:dhatG_ETSSC_v_5` (`L694`). -/
theorem erratum_lyapunov_deriv_formula_counterexample :
    let a₁ : ℝ := 1
    let a₃ : ℝ := 1
    let ω₃ : ℝ := 1
    let thetaStar : ℝ := 0
    let K : Matrix (Fin 2) (Fin 3) ℝ := 0
    let P : Matrix (Fin 3) (Fin 3) ℝ := 1
    let Acl := avgStateMatrix a₁ a₃ ω₃ thetaStar - avgInputMatrix a₃ thetaStar * K
    let Q : Matrix (Fin 3) (Fin 3) ℝ := -(Aclᵀ * P + P * Acl)
    let gAv : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let eAv : EuclideanSpace ℝ (Fin 3) := 0
    let paperRhs := (1 / ω₃) * (-⟪gAv, Matrix.toEuclideanLin Q gAv⟫ +
      2 * ⟪gAv, Matrix.toEuclideanLin (P * Acl) eAv⟫ +
      2 * ⟪gAv, Matrix.toEuclideanLin (P * Acl) (avgDisturbance a₁ a₃ ω₃ thetaStar)⟫)
    2 * ⟪gAv, Matrix.toEuclideanLin P
        (avgGradientDynamicsRhs a₁ a₃ ω₃ thetaStar K gAv eAv)⟫ ≠ paperRhs := by
  dsimp only
  have hlyap : (avgStateMatrix 1 1 1 0 - avgInputMatrix 1 0 * (0 : Matrix (Fin 2) (Fin 3) ℝ))ᵀ *
      (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      (1 : Matrix (Fin 3) (Fin 3) ℝ) *
        (avgStateMatrix 1 1 1 0 - avgInputMatrix 1 0 * (0 : Matrix (Fin 2) (Fin 3) ℝ)) =
      -(-(
        (avgStateMatrix 1 1 1 0 - avgInputMatrix 1 0 * (0 : Matrix (Fin 2) (Fin 3) ℝ))ᵀ *
          (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (1 : Matrix (Fin 3) (Fin 3) ℝ) *
          (avgStateMatrix 1 1 1 0 - avgInputMatrix 1 0 * (0 : Matrix (Fin 2) (Fin 3) ℝ)))) :=
    (neg_neg _).symm
  rw [lyapunov_deriv_exact 1 1 1 0 0 Matrix.isSymm_one hlyap]
  have hcos : Real.cos (2 * (0 : ℝ) - Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 2 * (0 : ℝ) - Real.pi / 4 = -(Real.pi / 4) by ring, Real.cos_neg,
      Real.cos_pi_div_four]
  have h1 : ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)),
      Matrix.toEuclideanLin (1 : Matrix (Fin 3) (Fin 3) ℝ) (avgDisturbance 1 1 1 0)⟫ =
      (1 / 2 : ℝ) * Real.besselJ 2 1 := by
    rw [toEuclideanLin_one_apply, EuclideanSpace.inner_single_left]
    simp only [starRingEnd_apply, star_trivial, one_mul, avgDisturbance_apply_zero, hcos]
    calc (Real.sqrt 2 / 2) * 1 * 1 * (Real.sqrt 2 / 2) * Real.besselJ 2 1
        = ((Real.sqrt 2) ^ 2 / 4) * Real.besselJ 2 1 := by ring
      _ = (1 / 2 : ℝ) * Real.besselJ 2 1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have h2 : Matrix.toEuclideanLin ((1 : Matrix (Fin 3) (Fin 3) ℝ) *
      (avgStateMatrix 1 1 1 0 - avgInputMatrix 1 0 * (0 : Matrix (Fin 2) (Fin 3) ℝ)))
      (avgDisturbance 1 1 1 0) = 0 := by
    ext i
    fin_cases i <;>
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        avgStateMatrix_apply, avgDisturbance_apply_two]
  rw [h1, h2]
  simp only [Matrix.mul_zero, map_zero, inner_zero_right]
  linarith [besselJ_two_one_pos]

/-- Dissipation rate bound along inter-event intervals (`eq:dotV_ETSSC_v4`–`eq:dotV_ETSSC_v6`):
whenever `0 ≤ Ξ(gAv, eAv)` and `α` satisfies `2 max(‖P B K‖, ‖P‖) / λ_min(Q) ≤ α`,
`V̇_av ≤ -(1 / ω₃) (λ_min(Q) / λ_max(P)) (1 - σ) V_av`. -/
theorem lyapunov_deriv_bound {a₁ a₃ ω₃ thetaStar σ α : ℝ}
    (ha₁ : 0 ≤ a₁) (hω₃ : 0 < ω₃) (hσ : σ < 1)
    {K : Matrix (Fin 2) (Fin 3) ℝ} {P Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQsym : Q.IsSymm) (hQpos : Q.PosDef) (hPsym : P.IsSymm) (hPpos : P.PosDef)
    (hlyap : (avgStateMatrix a₁ a₃ ω₃ thetaStar - avgInputMatrix a₃ thetaStar * K)ᵀ * P +
      P * (avgStateMatrix a₁ a₃ ω₃ thetaStar - avgInputMatrix a₃ thetaStar * K) = -Q)
    (halpha : 2 * max ‖LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin (P * (avgInputMatrix a₃ thetaStar * K)))‖
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)‖ /
      minEigenvalue hQsym ≤ α)
    {gAv eAv : EuclideanSpace ℝ (Fin 3)}
    (htrig : 0 ≤ triggerFunctional σ α a₁ a₃ ω₃ gAv eAv) :
    2 * ⟪gAv, Matrix.toEuclideanLin P
        (avgGradientDynamicsRhs a₁ a₃ ω₃ thetaStar K gAv eAv)⟫ ≤
      -((1 / ω₃) * (minEigenvalue hQsym / maxEigenvalue hPsym) * (1 - σ)) *
        lyapunovCandidate P gAv := by
  set BK := avgInputMatrix a₃ thetaStar * K
  set Δbar := avgDisturbance a₁ a₃ ω₃ thetaStar
  let PBKL : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (P * BK))
  let PL : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)
  have hQmin : 0 < minEigenvalue hQsym := minEigenvalue_pos hQsym hQpos
  have hPmax : 0 < maxEigenvalue hPsym := maxEigenvalue_pos hPsym hPpos
  rw [lyapunov_deriv_exact a₁ a₃ ω₃ thetaStar K hPsym hlyap]
  have hQ_rr : minEigenvalue hQsym * ‖gAv‖ ^ 2 ≤ ⟪gAv, Matrix.toEuclideanLin Q gAv⟫ :=
    (rayleigh_ritz_bounds hQsym gAv).1
  have hPBK_bound : -⟪gAv, Matrix.toEuclideanLin (P * BK) eAv⟫ ≤
      ‖gAv‖ * (‖PBKL‖ * ‖eAv‖) := by
    calc -⟪gAv, Matrix.toEuclideanLin (P * BK) eAv⟫
        ≤ |⟪gAv, PBKL eAv⟫| := neg_le_abs _
      _ ≤ ‖gAv‖ * ‖PBKL eAv‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖gAv‖ * (‖PBKL‖ * ‖eAv‖) :=
          mul_le_mul_of_nonneg_left (PBKL.le_opNorm eAv) (norm_nonneg _)
  have hΔ_norm : ‖Δbar‖ ≤ a₁ * ω₃ * |Real.besselJ 2 a₃| :=
    norm_avgDisturbance_le ha₁ hω₃.le a₃ thetaStar
  have hPΔ_bound : ⟪gAv, Matrix.toEuclideanLin P Δbar⟫ ≤
      ‖gAv‖ * (‖PL‖ * (a₁ * ω₃ * |Real.besselJ 2 a₃|)) := by
    calc ⟪gAv, Matrix.toEuclideanLin P Δbar⟫
        ≤ |⟪gAv, PL Δbar⟫| := le_abs_self _
      _ ≤ ‖gAv‖ * ‖PL Δbar‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖gAv‖ * (‖PL‖ * ‖Δbar‖) :=
          mul_le_mul_of_nonneg_left (PL.le_opNorm Δbar) (norm_nonneg _)
      _ ≤ ‖gAv‖ * (‖PL‖ * (a₁ * ω₃ * |Real.besselJ 2 a₃|)) := by
          gcongr
  set M := max ‖PBKL‖ ‖PL‖
  have hM_nonneg : 0 ≤ M := le_max_of_le_left (norm_nonneg _)
  have hpert : -2 * ⟪gAv, Matrix.toEuclideanLin (P * BK) eAv⟫ +
      2 * ⟪gAv, Matrix.toEuclideanLin P Δbar⟫ ≤
      2 * ‖gAv‖ * M * (‖eAv‖ + a₁ * ω₃ * |Real.besselJ 2 a₃|) := by
    have h1 : ‖PBKL‖ * ‖eAv‖ ≤ M * ‖eAv‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have h2 : ‖PL‖ * (a₁ * ω₃ * |Real.besselJ 2 a₃|) ≤
        M * (a₁ * ω₃ * |Real.besselJ 2 a₃|) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    nlinarith [norm_nonneg gAv]
  have hM_alpha : 2 * M ≤ minEigenvalue hQsym * α :=
    (div_le_iff₀ hQmin).mp halpha |>.trans_eq (mul_comm _ _)
  have htrig_le : α * (‖eAv‖ + a₁ * ω₃ * |Real.besselJ 2 a₃|) ≤ σ * ‖gAv‖ := by
    rw [triggerFunctional_apply] at htrig; linarith
  have hpert_sigma : 2 * ‖gAv‖ * M * (‖eAv‖ + a₁ * ω₃ * |Real.besselJ 2 a₃|) ≤
      minEigenvalue hQsym * σ * ‖gAv‖ ^ 2 := by
    have hpert_nn : 0 ≤ ‖eAv‖ + a₁ * ω₃ * |Real.besselJ 2 a₃| := by positivity
    calc 2 * ‖gAv‖ * M * (‖eAv‖ + a₁ * ω₃ * |Real.besselJ 2 a₃|)
        = ‖gAv‖ * ((2 * M) * (‖eAv‖ + a₁ * ω₃ * |Real.besselJ 2 a₃|)) := by ring
      _ ≤ ‖gAv‖ * ((minEigenvalue hQsym * α) *
            (‖eAv‖ + a₁ * ω₃ * |Real.besselJ 2 a₃|)) := by gcongr
      _ = minEigenvalue hQsym * ‖gAv‖ *
            (α * (‖eAv‖ + a₁ * ω₃ * |Real.besselJ 2 a₃|)) := by ring
      _ ≤ minEigenvalue hQsym * ‖gAv‖ * (σ * ‖gAv‖) := by gcongr
      _ = minEigenvalue hQsym * σ * ‖gAv‖ ^ 2 := by ring
  have hnum : -⟪gAv, Matrix.toEuclideanLin Q gAv⟫ -
      2 * ⟪gAv, Matrix.toEuclideanLin (P * BK) eAv⟫ +
      2 * ⟪gAv, Matrix.toEuclideanLin P Δbar⟫ ≤
      -(minEigenvalue hQsym * (1 - σ)) * ‖gAv‖ ^ 2 := by
    linarith
  have hP_rr : lyapunovCandidate P gAv ≤ maxEigenvalue hPsym * ‖gAv‖ ^ 2 :=
    (rayleigh_ritz_bounds hPsym gAv).2
  have hV_div : lyapunovCandidate P gAv / maxEigenvalue hPsym ≤ ‖gAv‖ ^ 2 :=
    (div_le_iff₀ hPmax).mpr (by linarith)
  have hrate_nonneg : 0 ≤ minEigenvalue hQsym * (1 - σ) := by nlinarith
  have h1ω : 0 ≤ 1 / ω₃ := by positivity
  calc (1 / ω₃) * (-⟪gAv, Matrix.toEuclideanLin Q gAv⟫ -
        2 * ⟪gAv, Matrix.toEuclideanLin (P * BK) eAv⟫ +
        2 * ⟪gAv, Matrix.toEuclideanLin P Δbar⟫)
      ≤ (1 / ω₃) * (-(minEigenvalue hQsym * (1 - σ)) * ‖gAv‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnum h1ω
    _ ≤ (1 / ω₃) * (-(minEigenvalue hQsym * (1 - σ)) *
          (lyapunovCandidate P gAv / maxEigenvalue hPsym)) := by
        refine mul_le_mul_of_nonneg_left ?_ h1ω
        nlinarith
    _ = -((1 / ω₃) * (minEigenvalue hQsym / maxEigenvalue hPsym) * (1 - σ)) *
          lyapunovCandidate P gAv := by ring

/-! ### 4. Exponential Decay and State Error Convergence (`Theorem 1`, Part 1) -/

/-- Piecewise exponential decay of the averaged gradient estimate (`ineq:hatGav_Vav_dynamic_7_pf4`
and `ineq:tildeQav_v1`, `L960`–`L967`) across any finite event-triggering prefix `0 = t 0 ≤ … ≤ t N`
on which `0 ≤ Ξ(gAv s, triggerError gAv t k s)` holds on `[t k, t (k + 1))` (`k < N`). -/
theorem avgGradientEstimate_exp_decay {a₁ a₃ ω₃ thetaStar σ α : ℝ}
    (ha₁ : 0 ≤ a₁) (hω₃ : 0 < ω₃) (hσ : σ < 1)
    {K : Matrix (Fin 2) (Fin 3) ℝ} {P Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQsym : Q.IsSymm) (hQpos : Q.PosDef) (hPsym : P.IsSymm) (hPpos : P.PosDef)
    (hlyap : (avgStateMatrix a₁ a₃ ω₃ thetaStar - avgInputMatrix a₃ thetaStar * K)ᵀ * P +
      P * (avgStateMatrix a₁ a₃ ω₃ thetaStar - avgInputMatrix a₃ thetaStar * K) = -Q)
    (halpha : 2 * max ‖LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin (P * (avgInputMatrix a₃ thetaStar * K)))‖
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)‖ /
      minEigenvalue hQsym ≤ α)
    {gAv : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℕ → ℝ} {N : ℕ}
    (ht0 : t 0 = 0) (ht_mono : Monotone t)
    (htrig : ∀ k < N, ∀ s ∈ Ico (t k) (t (k + 1)),
      0 ≤ triggerFunctional σ α a₁ a₃ ω₃ (gAv s) (triggerError gAv t k s))
    (hg_cont : ContinuousOn gAv (Icc 0 (t N)))
    (hg_deriv : ∀ k < N, ∀ s ∈ Ico (t k) (t (k + 1)),
      HasDerivWithinAt gAv
        (avgGradientDynamicsRhs a₁ a₃ ω₃ thetaStar K (gAv s) (triggerError gAv t k s))
        (Ici s) s)
    {tBar : ℝ} (htBar : tBar ∈ Icc 0 (t N)) :
    ‖gAv tBar‖ ≤
      Real.exp (-((1 / (2 * ω₃)) * (minEigenvalue hQsym / maxEigenvalue hPsym) * (1 - σ)) *
        tBar) *
      Real.sqrt (maxEigenvalue hPsym / minEigenvalue hPsym) * ‖gAv 0‖ := by
  classical
  let V : ℝ → ℝ := fun s ↦ lyapunovCandidate P (gAv s)
  let PL : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)
  let idx : ℝ → ℕ := fun s ↦
    if h : ∃ k < N, s ∈ Ico (t k) (t (k + 1)) then Nat.find h else 0
  let V' : ℝ → ℝ := fun s ↦
    2 * ⟪gAv s, Matrix.toEuclideanLin P
      (avgGradientDynamicsRhs a₁ a₃ ω₃ thetaStar K (gAv s) (triggerError gAv t (idx s) s))⟫
  let μ : ℝ := (1 / ω₃) * (minEigenvalue hQsym / maxEigenvalue hPsym) * (1 - σ)
  have hV_cont : ContinuousOn V (Icc 0 (t N)) :=
    hg_cont.inner (PL.continuous.comp_continuousOn hg_cont)
  have hidx_eq : ∀ {k : ℕ} {s : ℝ}, k < N → s ∈ Ico (t k) (t (k + 1)) → idx s = k := by
    intro k s hk hs
    have hex : ∃ j < N, s ∈ Ico (t j) (t (j + 1)) := ⟨k, hk, hs⟩
    change (if h : ∃ k < N, s ∈ Ico (t k) (t (k + 1)) then Nat.find h else 0) = k
    simp only [hex, ↓reduceDIte]
    refine le_antisymm (Nat.find_min' hex ⟨hk, hs⟩) ?_
    by_contra hlt
    push Not at hlt
    have hspec := (Nat.find_spec hex).2
    have hle : t (Nat.find hex + 1) ≤ t k := ht_mono (Nat.succ_le_of_lt hlt)
    linarith [hs.1, hspec.2]
  have hV_deriv : ∀ k < N, ∀ s ∈ Ico (t k) (t (k + 1)),
      HasDerivWithinAt V (V' s) (Ici s) s := by
    intro k hk s hs
    have hk_eq := hidx_eq hk hs
    have hvd := hasDerivWithinAt_lyapunovCandidate hPsym (hg_deriv k hk s hs)
    simpa only [V', hk_eq] using hvd
  have hV_le : ∀ k < N, ∀ s ∈ Ico (t k) (t (k + 1)), V' s ≤ -μ * V s := by
    intro k hk s hs
    have hk_eq := hidx_eq hk hs
    have hbd := lyapunov_deriv_bound ha₁ hω₃ hσ hQsym hQpos hPsym hPpos hlyap halpha
      (htrig k hk s hs)
    simpa only [V', V, μ, hk_eq] using hbd
  have hV_decay : V tBar ≤ V 0 * Real.exp (-(μ * (tBar - 0))) :=
    ODE.piecewise_le_mul_exp_of_hasDerivWithinAt_fin ht_mono ht0 hV_cont hV_deriv hV_le tBar htBar
  have hPmin : 0 < minEigenvalue hPsym := minEigenvalue_pos hPsym hPpos
  have hPmax : 0 < maxEigenvalue hPsym := maxEigenvalue_pos hPsym hPpos
  have hlow : minEigenvalue hPsym * ‖gAv tBar‖ ^ 2 ≤ V tBar :=
    (rayleigh_ritz_bounds hPsym (gAv tBar)).1
  have hup : V 0 ≤ maxEigenvalue hPsym * ‖gAv 0‖ ^ 2 :=
    (rayleigh_ritz_bounds hPsym (gAv 0)).2
  have hexp_nonneg : 0 ≤ Real.exp (-(μ * (tBar - 0))) := Real.exp_nonneg _
  have hsq : ‖gAv tBar‖ ^ 2 ≤
      (Real.exp (-((1 / (2 * ω₃)) * (minEigenvalue hQsym / maxEigenvalue hPsym) * (1 - σ)) *
        tBar) *
       Real.sqrt (maxEigenvalue hPsym / minEigenvalue hPsym) * ‖gAv 0‖) ^ 2 := by
    have h1 : minEigenvalue hPsym * ‖gAv tBar‖ ^ 2 ≤
        maxEigenvalue hPsym * ‖gAv 0‖ ^ 2 * Real.exp (-(μ * (tBar - 0))) := by
      nlinarith
    have h2 : ‖gAv tBar‖ ^ 2 ≤
        (maxEigenvalue hPsym / minEigenvalue hPsym) * ‖gAv 0‖ ^ 2 *
          Real.exp (-(μ * (tBar - 0))) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hPmin]
      linarith
    have hexp_sq :
        (Real.exp (-((1 / (2 * ω₃)) * (minEigenvalue hQsym / maxEigenvalue hPsym) * (1 - σ)) *
          tBar)) ^ 2 = Real.exp (-(μ * (tBar - 0))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp [μ]
      field_simp [hω₃.ne', hPmax.ne']
      ring
    calc ‖gAv tBar‖ ^ 2
        ≤ (maxEigenvalue hPsym / minEigenvalue hPsym) * ‖gAv 0‖ ^ 2 *
            Real.exp (-(μ * (tBar - 0))) := h2
      _ = (Real.exp (-((1 / (2 * ω₃)) * (minEigenvalue hQsym / maxEigenvalue hPsym) * (1 - σ)) *
              tBar) *
            Real.sqrt (maxEigenvalue hPsym / minEigenvalue hPsym) * ‖gAv 0‖) ^ 2 := by
          rw [mul_pow, mul_pow, hexp_sq, Real.sq_sqrt (div_pos hPmax hPmin).le]
          ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- **Averaged-Pose State Error Exponential Convergence (`thm:NETESC_4`, Part 1, `eq:normQ_thm`,
`L736`–`L746`, `L960`–`L994`)**: for `0 ≤ a₁, a₂ ≤ a₃`, `0 < ω₃`, `ω₁ = ω₂ = 2 ω₃`, `σ < 1`,
and an averaged closed-loop gradient-estimate trajectory `qAv` solving `avgGradientDynamicsRhs`
along a finite pre-residual-ball prefix `0 = t 0 ≤ … ≤ t N`, the corresponding averaged pose
offset `qAv (ω₃ * s) + ditherVector a₁ a₂ a₃ ω₁ ω₂ ω₃ s` converges exponentially to the
`(1 + √(λ_max(P)/λ_min(P))) (3 / 2) a₃` dither neighborhood for all `s ≥ 0` with `ω₃ * s ≤ t N`.
(Because zero-order-hold demodulated feedback fails `eq:plotnikov` and `Definition 1` fails
`O(1)` dwell time — see `Zeno.lean` and `README.md#formalization-notes` §§5–6 — the non-averaged ZOH
`O(1 / ω₃)`
transfer residual is not asserted here.) -/
theorem state_error_exp_convergence {a₁ a₂ a₃ ω₁ ω₂ ω₃ thetaStar σ α : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₁ : a₁ ≤ a₃) (ha₂0 : 0 ≤ a₂) (ha₂ : a₂ ≤ a₃) (ha₃ : 0 ≤ a₃)
    (hω₃ : 0 < ω₃) (_hω₁ : ω₁ = 2 * ω₃) (_hω₂ : ω₂ = 2 * ω₃) (hσ1 : σ < 1)
    {K : Matrix (Fin 2) (Fin 3) ℝ} {P Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQsym : Q.IsSymm) (hQpos : Q.PosDef) (hPsym : P.IsSymm) (hPpos : P.PosDef)
    (hlyap : (avgStateMatrix a₁ a₃ ω₃ thetaStar - avgInputMatrix a₃ thetaStar * K)ᵀ * P +
      P * (avgStateMatrix a₁ a₃ ω₃ thetaStar - avgInputMatrix a₃ thetaStar * K) = -Q)
    (halpha : 2 * max ‖LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin (P * (avgInputMatrix a₃ thetaStar * K)))‖
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)‖ /
      minEigenvalue hQsym ≤ α)
    {qAv : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℕ → ℝ} {N : ℕ}
    (ht0 : t 0 = 0) (ht_mono : Monotone t)
    (htrig : ∀ k < N, ∀ s ∈ Ico (t k) (t (k + 1)),
      0 ≤ triggerFunctional σ α a₁ a₃ ω₃ (qAv s) (triggerError qAv t k s))
    (hqAv_cont : ContinuousOn qAv (Icc 0 (t N)))
    (hqAv_deriv : ∀ k < N, ∀ s ∈ Ico (t k) (t (k + 1)),
      HasDerivWithinAt qAv
        (avgGradientDynamicsRhs a₁ a₃ ω₃ thetaStar K (qAv s) (triggerError qAv t k s))
        (Ici s) s)
    {s : ℝ} (hs0 : 0 ≤ s) (hsN : ω₃ * s ≤ t N) :
    ‖qAv (ω₃ * s) + ditherVector a₁ a₂ a₃ ω₁ ω₂ ω₃ s‖ ≤
      Real.exp (-((1 / 2 : ℝ) * (minEigenvalue hQsym / maxEigenvalue hPsym) * (1 - σ)) * s) *
        Real.sqrt (maxEigenvalue hPsym / minEigenvalue hPsym) *
          ‖qAv 0 + ditherVector a₁ a₂ a₃ ω₁ ω₂ ω₃ 0‖ +
      (1 + Real.sqrt (maxEigenvalue hPsym / minEigenvalue hPsym)) * ((3 / 2 : ℝ) * a₃) := by
  have h1 := avgGradientEstimate_exp_decay ha₁0 hω₃ hσ1 hQsym hQpos hPsym hPpos hlyap halpha
    ht0 ht_mono htrig hqAv_cont hqAv_deriv ⟨mul_nonneg hω₃.le hs0, hsN⟩
  have hexp_eq :
      -((1 / (2 * ω₃)) * (minEigenvalue hQsym / maxEigenvalue hPsym) * (1 - σ)) * (ω₃ * s) =
        -((1 / 2 : ℝ) * (minEigenvalue hQsym / maxEigenvalue hPsym) * (1 - σ)) * s := by
    field_simp [hω₃.ne']
  rw [hexp_eq] at h1
  have h3 := norm_ditherVector_le_three_halves ha₁0 ha₁ ha₂0 ha₂ ha₃ ω₁ ω₂ ω₃ s
  have hq0_eq : qAv 0 =
      (qAv 0 + ditherVector a₁ a₂ a₃ ω₁ ω₂ ω₃ 0) - ditherVector a₁ a₂ a₃ ω₁ ω₂ ω₃ 0 := by
    abel
  have h0_bound : ‖qAv 0‖ ≤
      ‖qAv 0 + ditherVector a₁ a₂ a₃ ω₁ ω₂ ω₃ 0‖ + (3 / 2 : ℝ) * a₃ := by
    conv_lhs => rw [hq0_eq]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl
      (norm_ditherVector_le_three_halves ha₁0 ha₁ ha₂0 ha₂ ha₃ ω₁ ω₂ ω₃ 0))
  have hPmin : 0 < minEigenvalue hPsym := minEigenvalue_pos hPsym hPpos
  have hPmax : 0 < maxEigenvalue hPsym := maxEigenvalue_pos hPsym hPpos
  have hQmin : 0 < minEigenvalue hQsym := minEigenvalue_pos hQsym hQpos
  have hrate_nn : 0 ≤ (1 / 2 : ℝ) * (minEigenvalue hQsym / maxEigenvalue hPsym) * (1 - σ) := by
    have hsub : 0 ≤ 1 - σ := sub_nonneg.mpr hσ1.le
    positivity
  have hexp_le_one :
      Real.exp (-((1 / 2 : ℝ) * (minEigenvalue hQsym / maxEigenvalue hPsym) * (1 - σ)) * s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hpref_nn :
      0 ≤ Real.exp (-((1 / 2 : ℝ) * (minEigenvalue hQsym / maxEigenvalue hPsym) * (1 - σ)) * s) *
        Real.sqrt (maxEigenvalue hPsym / minEigenvalue hPsym) := by
    positivity
  have hqAv_le : ‖qAv (ω₃ * s)‖ ≤
      Real.exp (-((1 / 2 : ℝ) * (minEigenvalue hQsym / maxEigenvalue hPsym) * (1 - σ)) * s) *
        Real.sqrt (maxEigenvalue hPsym / minEigenvalue hPsym) *
          ‖qAv 0 + ditherVector a₁ a₂ a₃ ω₁ ω₂ ω₃ 0‖ +
      Real.sqrt (maxEigenvalue hPsym / minEigenvalue hPsym) * ((3 / 2 : ℝ) * a₃) := by
    calc ‖qAv (ω₃ * s)‖
        ≤ Real.exp (-((1 / 2 : ℝ) * (minEigenvalue hQsym / maxEigenvalue hPsym) * (1 - σ)) * s) *
            Real.sqrt (maxEigenvalue hPsym / minEigenvalue hPsym) *
            (‖qAv 0 + ditherVector a₁ a₂ a₃ ω₁ ω₂ ω₃ 0‖ + (3 / 2 : ℝ) * a₃) :=
          h1.trans (mul_le_mul_of_nonneg_left h0_bound hpref_nn)
      _ = Real.exp (-((1 / 2 : ℝ) * (minEigenvalue hQsym / maxEigenvalue hPsym) * (1 - σ)) * s) *
            Real.sqrt (maxEigenvalue hPsym / minEigenvalue hPsym) *
              ‖qAv 0 + ditherVector a₁ a₂ a₃ ω₁ ω₂ ω₃ 0‖ +
          (Real.exp (-((1 / 2 : ℝ) * (minEigenvalue hQsym / maxEigenvalue hPsym) * (1 - σ)) * s) *
            ((3 / 2 : ℝ) * a₃)) * Real.sqrt (maxEigenvalue hPsym / minEigenvalue hPsym) := by
          ring
      _ ≤ Real.exp (-((1 / 2 : ℝ) * (minEigenvalue hQsym / maxEigenvalue hPsym) * (1 - σ)) * s) *
            Real.sqrt (maxEigenvalue hPsym / minEigenvalue hPsym) *
              ‖qAv 0 + ditherVector a₁ a₂ a₃ ω₁ ω₂ ω₃ 0‖ +
          (1 * ((3 / 2 : ℝ) * a₃)) * Real.sqrt (maxEigenvalue hPsym / minEigenvalue hPsym) := by
          gcongr
      _ = Real.exp (-((1 / 2 : ℝ) * (minEigenvalue hQsym / maxEigenvalue hPsym) * (1 - σ)) * s) *
            Real.sqrt (maxEigenvalue hPsym / minEigenvalue hPsym) *
              ‖qAv 0 + ditherVector a₁ a₂ a₃ ω₁ ω₂ ω₃ 0‖ +
          Real.sqrt (maxEigenvalue hPsym / minEigenvalue hPsym) * ((3 / 2 : ℝ) * a₃) := by
          ring
  calc ‖qAv (ω₃ * s) + ditherVector a₁ a₂ a₃ ω₁ ω₂ ω₃ s‖
      ≤ ‖qAv (ω₃ * s)‖ + ‖ditherVector a₁ a₂ a₃ ω₁ ω₂ ω₃ s‖ := norm_add_le _ _
    _ ≤ Real.exp (-((1 / 2 : ℝ) * (minEigenvalue hQsym / maxEigenvalue hPsym) * (1 - σ)) * s) *
          Real.sqrt (maxEigenvalue hPsym / minEigenvalue hPsym) *
            ‖qAv 0 + ditherVector a₁ a₂ a₃ ω₁ ω₂ ω₃ 0‖ +
        (1 + Real.sqrt (maxEigenvalue hPsym / minEigenvalue hPsym)) * ((3 / 2 : ℝ) * a₃) := by
        linarith

end

end Papers.arxiv_2504_07797
