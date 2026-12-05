module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantan Choudhury, Nicolas Loizou,
   "Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems", arXiv:2510.22421,
   https://arxiv.org/abs/2510.22421v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22421/README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2510_22421.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.Spectrum
import Papers.arxiv_2510_22421.EquivFormulation
import Papers.arxiv_2510_22421.TechLemmas

/-!
# Appendix E.2: Exact Jacobian Spectral Norm and `(10, 10)`-Lipschitzness of 2D Cubic Saddle

Formalizes Appendix E.2 of Sayantan Choudhury and Nicolas Loizou,
*Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems* (`arXiv:2510.22421`):

For the cubic min-max problem `\eqref{eq:min_max_cubic}`,
`L(w₁, w₂) = w₁³ / 3 + w₁ w₂ - w₂³ / 3`, the associated operator is
`F(w₁, w₂) = (w₁² + w₂, w₂² - w₁)`, with Jacobian `J(x) = !![2 w₁, 1; -1, 2 w₂]`. We prove:
- exact Fréchet differentiability `Papers.arxiv_2510_22421.cubicSaddleOp_hasFDerivAt`,
- exact spectral norm formula `Papers.arxiv_2510_22421.cubicSaddleOp_norm_fderiv_eq`,
- global `(10, 10)`-Lipschitz bound `Papers.arxiv_2510_22421.cubicSaddleOp_norm_fderiv_le`,
- `IsAlphaSymL0L1 1 10 10 cubicSaddleOp` via Jacobian characterization
  (`Papers.arxiv_2510_22421.isAlphaSymL0L1_cubicSaddleOp`),
- non-Lipschitzness `Papers.arxiv_2510_22421.not_lipschitz_cubicSaddleOp`.

## Main declarations

- `Papers.arxiv_2510_22421.cubicSaddleOp`, `Papers.arxiv_2510_22421.cubicSaddleOp_def`,
  `Papers.arxiv_2510_22421.cubicSaddleOp_zero_coord`,
  `Papers.arxiv_2510_22421.cubicSaddleOp_one_coord`,
  `Papers.arxiv_2510_22421.cubicSaddleOp_hasFDerivAt`,
  `Papers.arxiv_2510_22421.cubicSaddleOp_norm_fderiv_eq`,
  `Papers.arxiv_2510_22421.cubicSaddleOp_norm_fderiv_le`,
  `Papers.arxiv_2510_22421.isAlphaSymL0L1_cubicSaddleOp`,
  `Papers.arxiv_2510_22421.not_lipschitz_cubicSaddleOp`.

## Source correspondence

- `\eqref{eq:min_max_cubic}` & Appendix E.2:
  all declarations in this module.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2510_22421

open scoped InnerProductSpace

/-- Cubic saddle operator `F(w₁, w₂) = (w₁² + w₂, w₂² - w₁)` of `\eqref{eq:min_max_cubic}` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def cubicSaddleOp (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x.ofLp 0 ^ 2 + x.ofLp 1, x.ofLp 1 ^ 2 - x.ofLp 0]

theorem cubicSaddleOp_def (x : EuclideanSpace ℝ (Fin 2)) :
    cubicSaddleOp x = WithLp.toLp 2 ![x.ofLp 0 ^ 2 + x.ofLp 1, x.ofLp 1 ^ 2 - x.ofLp 0] := rfl

@[simp]
theorem cubicSaddleOp_zero_coord (x : EuclideanSpace ℝ (Fin 2)) :
    (cubicSaddleOp x).ofLp 0 = x.ofLp 0 ^ 2 + x.ofLp 1 := rfl

@[simp]
theorem cubicSaddleOp_one_coord (x : EuclideanSpace ℝ (Fin 2)) :
    (cubicSaddleOp x).ofLp 1 = x.ofLp 1 ^ 2 - x.ofLp 0 := rfl

/-- The Fréchet derivative of `cubicSaddleOp` at `x = (w₁, w₂)` is the linear map of
`J(x) = Matrix.of ![![2 * w₁, 1], ![-1, 2 * w₂]]`. -/
theorem cubicSaddleOp_hasFDerivAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt cubicSaddleOp
      ((Matrix.toEuclideanLin
        (Matrix.of ![![2 * x.ofLp 0, 1], ![-1, 2 * x.ofLp 1]])).toContinuousLinearMap) x := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  have hdec : cubicSaddleOp = e.symm ∘ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      ![z.ofLp 0 ^ 2 + z.ofLp 1, z.ofLp 1 ^ 2 - z.ofLp 0]) := by
    ext z i; fin_cases i <;> rfl
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0 ^ 2 + z.ofLp 1)
      ((2 * x.ofLp 0) • p0 + p1) x := by
    have hp0 := (p0.hasFDerivAt (x := x)).pow 2
    have hp1 := p1.hasFDerivAt (x := x)
    refine (hp0.add hp1).congr_fderiv ?_
    ext v; simp [p0, p1]
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1 ^ 2 - z.ofLp 0)
      ((2 * x.ofLp 1) • p1 - p0) x := by
    have hp1 := (p1.hasFDerivAt (x := x)).pow 2
    have hp0 := p0.hasFDerivAt (x := x)
    refine (hp1.sub hp0).congr_fderiv ?_
    ext v; simp [p0, p1]
  have hpi : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
      ![z.ofLp 0 ^ 2 + z.ofLp 1, z.ofLp 1 ^ 2 - z.ofLp 0])
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ match i with
        | 0 => (2 * x.ofLp 0) • p0 + p1
        | 1 => (2 * x.ofLp 1) • p1 - p0) x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1
  have hcomp := e.symm.hasFDerivAt.comp x hpi
  rw [← hdec] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v i
  fin_cases i
  · simp [p0, p1, e, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct]
  · simp [p0, p1, e, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct]
    ring

/-- **Appendix E.2 (Exact singular value formula)**: for `F(w₁, w₂) = (w₁² + w₂, w₂² - w₁)`,
`‖fderiv ℝ cubicSaddleOp x‖ = √(2 (w₁² + w₂²) + 1 + 2 √((w₁ - w₂)² + (w₁² - w₂²)²))`. -/
theorem cubicSaddleOp_norm_fderiv_eq (x : EuclideanSpace ℝ (Fin 2)) :
    let w₁ := x.ofLp 0
    let w₂ := x.ofLp 1
    ‖fderiv ℝ cubicSaddleOp x‖ =
      Real.sqrt (2 * (w₁ ^ 2 + w₂ ^ 2) + 1 +
        2 * Real.sqrt ((w₁ - w₂) ^ 2 + (w₁ ^ 2 - w₂ ^ 2) ^ 2)) := by
  intro w₁ w₂
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2 * w₁, 1], ![-1, 2 * w₂]]
  let G : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![4 * w₁ ^ 2 + 1, 2 * (w₁ - w₂)], ![2 * (w₁ - w₂), 4 * w₂ ^ 2 + 1]]
  have hG_herm : G.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G]
  let T := (Matrix.toEuclideanLin J).toContinuousLinearMap
  have hfd : fderiv ℝ cubicSaddleOp x = T := (cubicSaddleOp_hasFDerivAt x).fderiv
  rw [hfd]
  have hT_sq : ‖T‖ ^ 2 = max (hG_herm.eigenvalues 0) (hG_herm.eigenvalues 1) := by
    have hGram : ∀ v : EuclideanSpace ℝ (Fin 2),
        ‖T v‖ ^ 2 = ⟪v, (Matrix.toEuclideanLin G).toContinuousLinearMap v⟫_ℝ := fun v ↦ by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [T, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, dotProduct, star_trivial,
        Matrix.mulVec, J, G, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hlin_eig : ∀ i : Fin 2,
        (Matrix.toEuclideanLin G).toContinuousLinearMap (hG_herm.eigenvectorBasis i) =
          (hG_herm.eigenvalues i) • hG_herm.eigenvectorBasis i := fun i ↦ by
      ext j
      have := congrFun (hG_herm.mulVec_eigenvectorBasis i) j
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.ofReal_real_eq_id] using this
    have hquad_le : ∀ v : EuclideanSpace ℝ (Fin 2),
        ⟪v, (Matrix.toEuclideanLin G).toContinuousLinearMap v⟫_ℝ ≤
          max (hG_herm.eigenvalues 0) (hG_herm.eigenvalues 1) * ‖v‖ ^ 2 := by
      intro v
      set b := hG_herm.eigenvectorBasis
      have hb_parseval : ‖v‖ ^ 2 = ∑ i : Fin 2, ⟪b i, v⟫_ℝ ^ 2 := by
        have hs := (b.sum_sq_inner_left v).symm
        simp only [sq] at hs ⊢
        refine hs.trans ?_
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_comm]
      have hG_diag : (Matrix.toEuclideanLin G).toContinuousLinearMap v =
          ∑ i : Fin 2, (hG_herm.eigenvalues i * ⟪b i, v⟫_ℝ) • b i := by
        have hv_rep := (b.sum_repr' v).symm
        conv_lhs => rw [hv_rep, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, hlin_eig i, smul_smul, mul_comm]
      have hinner_val : ⟪v, (Matrix.toEuclideanLin G).toContinuousLinearMap v⟫_ℝ =
          ∑ i : Fin 2, hG_herm.eigenvalues i * ⟪b i, v⟫_ℝ ^ 2 := by
        rw [hG_diag, inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_right, real_inner_comm v (b i)]
        ring
      rw [hinner_val, hb_parseval, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : hG_herm.eigenvalues i ≤ max (hG_herm.eigenvalues 0) (hG_herm.eigenvalues 1) := by
        fin_cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
      exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
    have hlam_nonneg : 0 ≤ max (hG_herm.eigenvalues 0) (hG_herm.eigenvalues 1) := by
      have h0 := hGram (hG_herm.eigenvectorBasis 0)
      have hq := hquad_le (hG_herm.eigenvectorBasis 0)
      have hn : ‖hG_herm.eigenvectorBasis 0‖ = 1 :=
        hG_herm.eigenvectorBasis.orthonormal.norm_eq_one 0
      rw [hn, one_pow, mul_one] at hq
      linarith [sq_nonneg ‖T (hG_herm.eigenvectorBasis 0)‖]
    have hle : ‖T‖ ^ 2 ≤ max (hG_herm.eigenvalues 0) (hG_herm.eigenvalues 1) := by
      have hnorm : ‖T‖ ≤ Real.sqrt (max (hG_herm.eigenvalues 0) (hG_herm.eigenvalues 1)) := by
        refine ContinuousLinearMap.opNorm_le_bound T (Real.sqrt_nonneg _) fun v ↦ ?_
        have hsq : ‖T v‖ ^ 2 ≤ (Real.sqrt (max (hG_herm.eigenvalues 0) (hG_herm.eigenvalues 1)) *
            ‖v‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hlam_nonneg, hGram v]
          exact hquad_le v
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      rwa [Real.sq_sqrt hlam_nonneg] at hsq
    have hge : max (hG_herm.eigenvalues 0) (hG_herm.eigenvalues 1) ≤ ‖T‖ ^ 2 := by
      suffices h_each : ∀ i : Fin 2, hG_herm.eigenvalues i ≤ ‖T‖ ^ 2 by
        exact max_le (h_each 0) (h_each 1)
      intro i
      set vi := hG_herm.eigenvectorBasis i
      have hvi_norm : ‖vi‖ = 1 := hG_herm.eigenvectorBasis.orthonormal.norm_eq_one i
      have hval : ‖T vi‖ ^ 2 = hG_herm.eigenvalues i := by
        rw [hGram vi, hlin_eig i, inner_smul_right, real_inner_self_eq_norm_sq, hvi_norm, one_pow,
          mul_one]
      have hle_op := T.le_opNorm vi
      rw [hvi_norm, mul_one] at hle_op
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hle_op 2
      linarith
    exact le_antisymm hle hge
  have heig_formula := symm2x2_maxEigenvalue_eq (4 * w₁ ^ 2 + 1) (2 * (w₁ - w₂)) (4 * w₂ ^ 2 + 1)
    hG_herm
  have hformula : max (hG_herm.eigenvalues 0) (hG_herm.eigenvalues 1) =
      2 * (w₁ ^ 2 + w₂ ^ 2) + 1 + 2 * Real.sqrt ((w₁ - w₂) ^ 2 + (w₁ ^ 2 - w₂ ^ 2) ^ 2) := by
    rw [heig_formula]
    have hdisc : (4 * w₁ ^ 2 + 1 - (4 * w₂ ^ 2 + 1)) ^ 2 + 4 * (2 * (w₁ - w₂)) ^ 2 =
        16 * ((w₁ - w₂) ^ 2 + (w₁ ^ 2 - w₂ ^ 2) ^ 2) := by ring
    rw [hdisc, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
    ring
  rw [hformula] at hT_sq
  have hsqrt := congrArg Real.sqrt hT_sq
  rwa [Real.sqrt_sq (norm_nonneg T)] at hsqrt

/-- **Appendix E.2 (`1`-symmetric `(10, 10)`-Lipschitz verification)**: for all `w₁, w₂ : ℝ`,
`‖J(x)‖ ≤ 10 + 10 ‖F(x)‖` for `cubicSaddleOp`. -/
theorem cubicSaddleOp_norm_fderiv_le (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ cubicSaddleOp x‖ ≤ 10 + 10 * ‖cubicSaddleOp x‖ := by
  rw [cubicSaddleOp_norm_fderiv_eq x]
  set w₁ := x.ofLp 0
  set w₂ := x.ofLp 1
  have hF_sq : ‖cubicSaddleOp x‖ ^ 2 = (w₁ ^ 2 + w₂) ^ 2 + (w₂ ^ 2 - w₁) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, w₁, w₂]
  set Fsq := (w₁ ^ 2 + w₂) ^ 2 + (w₂ ^ 2 - w₁) ^ 2
  have ha : w₁ ^ 4 ≤ 2 * (w₁ ^ 2 + w₂) ^ 2 + 2 * w₂ ^ 2 := by linarith [sq_nonneg (w₁ ^ 2 + 2 * w₂)]
  have hb : w₂ ^ 4 ≤ 2 * (w₂ ^ 2 - w₁) ^ 2 + 2 * w₁ ^ 2 := by linarith [sq_nonneg (w₂ ^ 2 - 2 * w₁)]
  have hw1 : 4 * w₁ ^ 2 ≤ w₁ ^ 4 + 4 := by linarith [sq_nonneg (w₁ ^ 2 - 2)]
  have hw2 : 4 * w₂ ^ 2 ≤ w₂ ^ 4 + 4 := by linarith [sq_nonneg (w₂ ^ 2 - 2)]
  have hsum4 : w₁ ^ 4 + w₂ ^ 4 ≤ 2 * Fsq + 2 * (w₁ ^ 2 + w₂ ^ 2) := by
    dsimp only [Fsq]; linarith
  have hsum_sq : w₁ ^ 2 + w₂ ^ 2 ≤ Fsq + 4 := by linarith
  have hroot_lin : (w₁ - w₂) ^ 2 + (w₁ ^ 2 - w₂ ^ 2) ^ 2 ≤ (w₁ ^ 2 + w₂ ^ 2 + 1) ^ 2 := by
    have h1 : (w₁ - w₂) ^ 2 ≤ 2 * (w₁ ^ 2 + w₂ ^ 2) := by linarith [sq_nonneg (w₁ + w₂)]
    have h2 : (w₁ ^ 2 - w₂ ^ 2) ^ 2 ≤ (w₁ ^ 2 + w₂ ^ 2) ^ 2 := by linarith [sq_nonneg (2 * w₁ * w₂)]
    linarith [show (w₁ ^ 2 + w₂ ^ 2 + 1) ^ 2 =
      (w₁ ^ 2 + w₂ ^ 2) ^ 2 + 2 * (w₁ ^ 2 + w₂ ^ 2) + 1 by ring]
  have hsqrt : Real.sqrt ((w₁ - w₂) ^ 2 + (w₁ ^ 2 - w₂ ^ 2) ^ 2) ≤ w₁ ^ 2 + w₂ ^ 2 + 1 :=
    (Real.sqrt_le_iff).mpr ⟨by positivity, hroot_lin⟩
  have hFsq_nn : 0 ≤ Fsq := by positivity
  have hFsqrt_nn : 0 ≤ Real.sqrt Fsq := Real.sqrt_nonneg _
  have hrhs : (10 + 10 * Real.sqrt Fsq) ^ 2 = 100 + 100 * Fsq + 200 * Real.sqrt Fsq := by
    rw [add_sq, mul_pow, Real.sq_sqrt hFsq_nn]; ring
  have hmain : 2 * (w₁ ^ 2 + w₂ ^ 2) + 1 +
      2 * Real.sqrt ((w₁ - w₂) ^ 2 + (w₁ ^ 2 - w₂ ^ 2) ^ 2) ≤
      (10 + 10 * Real.sqrt Fsq) ^ 2 := by
    nlinarith
  have hnorm_eq : ‖cubicSaddleOp x‖ = Real.sqrt Fsq := by
    rw [← hF_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm_eq]
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, hmain⟩

/-- `cubicSaddleOp` is `1`-symmetric `(10, 10)`-Lipschitz everywhere on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isAlphaSymL0L1_cubicSaddleOp :
    IsAlphaSymL0L1 1 10 10 cubicSaddleOp := by
  have hC1 : ContDiff ℝ 1 cubicSaddleOp := by
    let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    have hdec : cubicSaddleOp = e.symm ∘ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ![z.ofLp 0 ^ 2 + z.ofLp 1, z.ofLp 1 ^ 2 - z.ofLp 0]) := by
      ext z i; fin_cases i <;> rfl
    rw [hdec]
    exact e.symm.toContinuousLinearMap.contDiff.comp (contDiff_pi.2 fun i ↦ by
      fin_cases i
      · exact (p0.contDiff.pow 2).add p1.contDiff
      · exact (p1.contDiff.pow 2).sub p0.contDiff)
  rw [isAlphaSymL0L1_iff_norm_fderiv_le hC1]
  refine ⟨zero_lt_one, le_rfl, by norm_num, by norm_num, fun x ↦ ?_⟩
  simpa [Real.rpow_one] using cubicSaddleOp_norm_fderiv_le x

/-- `cubicSaddleOp` is not globally `L`-Lipschitz for any finite `L`. -/
theorem not_lipschitz_cubicSaddleOp :
    ¬ ∃ L : ℝ, ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖cubicSaddleOp x - cubicSaddleOp y‖ ≤ L * ‖x - y‖ := by
  rintro ⟨L, hL⟩
  let t : ℝ := max (|L| + 1) 1
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 0]
  have hx_norm : ‖x - 0‖ = t := by
    have hsq : ‖x - 0‖ ^ 2 = t ^ 2 := by
      rw [sub_zero, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, x]
    exact (sq_eq_sq₀ (norm_nonneg _) ht_pos.le).mp hsq
  have h0 : cubicSaddleOp 0 = 0 := by
    ext i; fin_cases i <;> simp
  have hFx_ge : t ^ 2 ≤ ‖cubicSaddleOp x - cubicSaddleOp 0‖ := by
    rw [h0, sub_zero]
    have hsq : (t ^ 2) ^ 2 ≤ ‖cubicSaddleOp x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, cubicSaddleOp_zero_coord,
        cubicSaddleOp_one_coord, x, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub, even_two, Even.neg_pow]
      have : (0 : ℝ) ≤ (-t) ^ 2 := sq_nonneg _
      linarith
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
  have hb := hL x 0
  rw [hx_norm] at hb
  have ht2 : t ≤ t ^ 2 := by nlinarith [le_max_right (|L| + 1) 1]
  have hL_lt : L < t := lt_of_le_of_lt (le_abs_self L) (by linarith [le_max_left (|L| + 1) 1])
  have h1 : L * t < t * 1 := by nlinarith [ht_pos]
  nlinarith [ht_pos, hFx_ge, hb, ht2]

end Papers.arxiv_2510_22421
