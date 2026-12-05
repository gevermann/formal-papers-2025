module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kira van Treek, Javier F. Peña, Juan C.
   Vera, Luis F. Zuluaga, "Linear Convergence and Error Bounds for Optimization Without Strong
   Convexity", arXiv:2510.27540, https://arxiv.org/abs/2510.27540. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27540.LinearProgramming
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# QP Splitting Decomposition, Spectral Invariants, and Lemma 4

First half of Section 4.4 of *Linear Convergence and Error Bounds for
Optimization Without Strong Convexity* (`arXiv:2510.27540v1`):

- Convex quadratic objective `qpObj Q c`, $\Gamma_0$ and PLQ membership (`inGamma0_qpObj`,
  `isPLQFunction_qpObj`), invertibility of `γ • Q + 1`, and explicit proximal/reflector formulas
  (`proxOp_qpObj`, `reflectOp_qpObj`).
- Closed-form QP Douglas--Rachford operator `qpDrOp` (`\eqref{eq.FDR.QP}`) and piecewise affine
  residual decomposition $I - F_{DR} = \bigcup_{J \in \mathcal{J}} G_J|_{P_J}$
  (`\eqref{eq.GJ.QP}`--`\eqref{eq:IminusFLPQP}`) via `qpMatrixM`, `qpVecV`, `qpPieceAffineOp`.
- Spectral invariants `qpLamMax`, `qpLamMinPos`, and `qpCond`, together with positive-definite
  eigenvalue bounds (`qp_spectrum_bounds_of_posDef`) and operator-norm bounds
  (`qp_spectral_norm_bounds`).
- Preconditioned residual matrix `qpMatrixL` (`qpMatrixL_eq_comp_qpMatrixM`) and **Lemma 4**:
  `lem_subGzP_QP_part1` (for all PSD `Q`) and
  `lem_subGzP_QP_part2_of_posDef` (for `Q.PosDef`; sharpness for singular PSD `Q` is witnessed by
  `ErrataExamples.not_subset_errata2GEmpty_preimage_zero`).

## Main declarations

- `qpObj`, `qpObj_add_charIndicator_isMinOn_iff`, `inGamma0_qpObj`, `isPLQFunction_qpObj`.
- `posDef_smul_add_one`, `isUnit_smul_add_one`, `proxOp_qpObj`, `reflectOp_qpObj`.
- `qpDrOp`, `isAveragedOp_qpDrOp`, `qpDrOp_eq`.
- `qpMatrixM`, `qpVecV`, `qpPieceAffineOp`, `qpPieceAffineOp_eq_prox`,
  `sub_qpDrOp_eq_qpPieceAffineOp_of_mem`, `isCompatiblePolyhedralCollection_qpDrOp`,
  `sub_qpDrOp_eq_piecewiseAffineOp`.
- `qpLamMax`, `qpLamMinPos`, `qpCond`, `qp_spectrum_bounds_of_posDef`, `qp_spectral_norm_bounds`.
- `qpMatrixL`, `qpMatrixL_eq_comp_qpMatrixM`, `lem_subGzP_QP_part1`,
  `lem_subGzP_QP_part2_of_posDef`.

## Source correspondence

- `LC_EB_PLQ_arXiv.tex` (`arXiv:2510.27540v1`), Section 4.4: `\eqref{model.QP}`,
  `\eqref{eq.FDR.QP}`, `\eqref{eq.GJ.QP}`--
  `\eqref{eq:IminusFLPQP}`, and Lemma 4.

## Formalization Notes

- For singular PSD `Q`, `G_J⁻¹(0) ⊆ P_J` in `\label{lem:subGzP.QP}`(ii) can fail
  (`Papers/arxiv_2510_27540/ErrataExamples.lean`, Section 4). In this module,
  `lem_subGzP_QP_part1` holds for all PSD `Q`, while `lem_subGzP_QP_part2_of_posDef` establishes
  part (ii) and $H(G_J | P_J) \le H(G_J)$ under `Q.PosDef`.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2510_27540

/-! ### QP Objective, Proximal Operator, and Douglas--Rachford Operator -/

/-- Extended-real quadratic objective $g(z) := \frac{1}{2} z^\top Q z + c^\top z$ of
`\eqref{model.QP}`. -/
noncomputable def qpObj {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Euc n) (z : Euc n) : EReal :=
  (((1 / 2 : ℝ) * ⟪z, Q.toEuclideanLin z⟫_ℝ + ⟪c, z⟫_ℝ : ℝ) : EReal)

/-- Definitional unfolding for `qpObj`. -/
theorem qpObj_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Euc n) :
    qpObj Q c =
      fun z : Euc n ↦ (((1 / 2 : ℝ) * ⟪z, Q.toEuclideanLin z⟫_ℝ + ⟪c, z⟫_ℝ : ℝ) : EReal) := by
  rfl

/-- Evaluation lemma for `qpObj`. -/
@[simp]
theorem qpObj_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c z : Euc n) :
    qpObj Q c z = (((1 / 2 : ℝ) * ⟪z, Q.toEuclideanLin z⟫_ℝ + ⟪c, z⟫_ℝ : ℝ) : EReal) := by
  rfl

private lemma isSymm_of_isHermitian {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) : Q.IsSymm := by
  simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.eq

/-- Minimizing $\delta_X + g$ on $\mathbb{R}^n$ is equivalent to minimizing $g$ over $X$. -/
theorem qpObj_add_charIndicator_isMinOn_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (hX_ne : (lpFeasibleSet A b).Nonempty) (Q : Matrix (Fin n) (Fin n) ℝ)
    (c xStar : Euc n) :
    IsMinOn (fun z : Euc n ↦ VariationalAnalysis.charIndicator (lpFeasibleSet A b) z +
          qpObj Q c z) Set.univ xStar ↔
      xStar ∈ lpFeasibleSet A b ∧
        IsMinOn (fun x : Euc n ↦ (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪c, x⟫_ℝ)
          (lpFeasibleSet A b) xStar := by
  constructor
  · intro hmin
    rw [isMinOn_iff] at hmin
    have ⟨x₀, hx₀⟩ := hX_ne
    have hfin' := hmin x₀ (Set.mem_univ x₀)
    rw [VariationalAnalysis.charIndicator_of_mem hx₀, zero_add, qpObj_apply] at hfin'
    have hfin :
        VariationalAnalysis.charIndicator (lpFeasibleSet A b) xStar + qpObj Q c xStar < ⊤ :=
      lt_of_le_of_lt hfin' (EReal.coe_lt_top _)
    have hxStar_mem : xStar ∈ lpFeasibleSet A b := by
      by_contra hnot
      rw [VariationalAnalysis.charIndicator_of_notMem hnot,
        EReal.top_add_of_ne_bot (by rw [qpObj_apply]; exact EReal.coe_ne_bot _)] at hfin
      exact lt_irrefl _ hfin
    refine ⟨hxStar_mem, isMinOn_iff.mpr fun z hz ↦ ?_⟩
    have hle := hmin z (Set.mem_univ z)
    rw [VariationalAnalysis.charIndicator_of_mem hxStar_mem,
      VariationalAnalysis.charIndicator_of_mem hz, zero_add, zero_add, qpObj_apply, qpObj_apply,
      EReal.coe_le_coe_iff] at hle
    exact hle
  · rintro ⟨hxStar_mem, hmin⟩
    rw [isMinOn_iff] at hmin ⊢
    intro z _
    by_cases hz : z ∈ lpFeasibleSet A b
    · rw [VariationalAnalysis.charIndicator_of_mem hxStar_mem,
        VariationalAnalysis.charIndicator_of_mem hz, zero_add, zero_add, qpObj_apply, qpObj_apply,
        EReal.coe_le_coe_iff]
      exact hmin z hz
    · rw [VariationalAnalysis.charIndicator_of_notMem hz,
        EReal.top_add_of_ne_bot (by rw [qpObj_apply]; exact EReal.coe_ne_bot _)]
      exact le_top

/-- Exact Taylor expansion identity for symmetric quadratic objectives. -/
theorem quad_diff_identity {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (c z p : Euc n) :
    ((1 / 2 : ℝ) * ⟪z, Q.toEuclideanLin z⟫_ℝ + ⟪c, z⟫_ℝ) -
        ((1 / 2 : ℝ) * ⟪p, Q.toEuclideanLin p⟫_ℝ + ⟪c, p⟫_ℝ) =
      ⟪Q.toEuclideanLin p + c, z - p⟫_ℝ +
        (1 / 2 : ℝ) * ⟪z - p, Q.toEuclideanLin (z - p)⟫_ℝ := by
  have hz : z = p + (z - p) := by abel
  have hsym : ⟪p, Q.toEuclideanLin (z - p)⟫_ℝ = ⟪Q.toEuclideanLin p, z - p⟫_ℝ :=
    inner_toEuclideanLin_symm hQ p (z - p)
  have hL1 : ⟪p + (z - p), Q.toEuclideanLin p⟫_ℝ =
      ⟪p, Q.toEuclideanLin p⟫_ℝ + ⟪z - p, Q.toEuclideanLin p⟫_ℝ :=
    inner_add_left p (z - p) (Q.toEuclideanLin p)
  have hL2 : ⟪p + (z - p), Q.toEuclideanLin (z - p)⟫_ℝ =
      ⟪p, Q.toEuclideanLin (z - p)⟫_ℝ + ⟪z - p, Q.toEuclideanLin (z - p)⟫_ℝ :=
    inner_add_left p (z - p) (Q.toEuclideanLin (z - p))
  have hL3 : ⟪c, p + (z - p)⟫_ℝ = ⟪c, p⟫_ℝ + ⟪c, z - p⟫_ℝ := inner_add_right c p (z - p)
  conv_lhs => rw [hz]
  rw [map_add, inner_add_right, hL1, hL2, hL3]
  linarith [hsym, real_inner_comm (Q.toEuclideanLin p) (z - p),
    inner_add_left (𝕜 := ℝ) (Q.toEuclideanLin p) c (z - p)]

/-- Positive semidefiniteness in Euclidean inner-product form. -/
theorem quad_inner_self_nonneg {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (x : Euc n) : 0 ≤ ⟪x, Q.toEuclideanLin x⟫_ℝ := by
  have h := hQ.dotProduct_mulVec_nonneg x.ofLp
  rwa [dotProduct_mulVec_eq_inner_toEuclideanLin] at h

/-- For positive semidefinite `Q`, `qpObj Q c` belongs to $\Gamma_0(\mathbb{R}^n)$. -/
theorem inGamma0_qpObj {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (c : Euc n) :
    VariationalAnalysis.InGamma0 (qpObj Q c) := by
  let q : Euc n → ℝ := fun z ↦ (1 / 2 : ℝ) * ⟪z, Q.toEuclideanLin z⟫_ℝ + ⟪c, z⟫_ℝ
  have hq_cont : Continuous q :=
    (continuous_const.mul
      (continuous_id.inner Q.toEuclideanLin.toContinuousLinearMap.continuous)).add
      (continuous_const.inner continuous_id)
  have hq_conv : ConvexOn ℝ Set.univ q := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    let z : Euc n := a • x + b • y
    have hid (u : Euc n) :
        q u - q z = ⟪Q.toEuclideanLin z + c, u - z⟫_ℝ +
          (1 / 2 : ℝ) * ⟪u - z, Q.toEuclideanLin (u - z)⟫_ℝ :=
      quad_diff_identity (isSymm_of_isHermitian hQ.1) c u z
    have h1 := hid x
    have h2 := hid y
    have hb_eq : b = 1 - a := by linarith
    have hcomb : a • (x - z) + b • (y - z) = 0 := by
      dsimp only [z]
      rw [hb_eq]
      module
    have hlin : a * ⟪Q.toEuclideanLin z + c, x - z⟫_ℝ +
        b * ⟪Q.toEuclideanLin z + c, y - z⟫_ℝ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
        inner_zero_right]
    have hnn1 : 0 ≤ a * ((1 / 2 : ℝ) * ⟪x - z, Q.toEuclideanLin (x - z)⟫_ℝ) :=
      mul_nonneg ha (mul_nonneg (by norm_num) (quad_inner_self_nonneg hQ (x - z)))
    have hnn2 : 0 ≤ b * ((1 / 2 : ℝ) * ⟪y - z, Q.toEuclideanLin (y - z)⟫_ℝ) :=
      mul_nonneg hb (mul_nonneg (by norm_num) (quad_inner_self_nonneg hQ (y - z)))
    have hsum : a * (q x - q z) + b * (q y - q z) =
        a * ((1 / 2 : ℝ) * ⟪x - z, Q.toEuclideanLin (x - z)⟫_ℝ) +
          b * ((1 / 2 : ℝ) * ⟪y - z, Q.toEuclideanLin (y - z)⟫_ℝ) := by
      rw [h1, h2]; linarith
    have hq_le : q z ≤ a * q x + b * q y := by
      have heq : a * q x + b * q y - q z = a * (q x - q z) + b * (q y - q z) := by
        calc a * q x + b * q y - q z = a * q x + b * q y - (a + b) * q z := by rw [hab, one_mul]
          _ = a * (q x - q z) + b * (q y - q z) := by ring
      linarith
    simpa [smul_eq_mul] using hq_le
  have hqE_conv : Convex ℝ {p : Euc n × ℝ | qpObj Q c p.1 ≤ (p.2 : EReal)} := by
    convert hq_conv.convex_epigraph using 1
    ext p
    simp only [Set.mem_ofPred_eq, qpObj_apply, EReal.coe_le_coe_iff, q, Set.mem_univ, true_and]
  exact ⟨⟨fun _ ↦ by rw [qpObj_apply]; exact EReal.coe_ne_bot _, 0,
      by rw [qpObj_apply]; exact EReal.coe_ne_top _⟩,
    by
      have hfun : qpObj Q c = fun z ↦ (q z : EReal) := funext fun z ↦ qpObj_apply Q c z
      rw [hfun]
      exact (continuous_coe_real_ereal.comp hq_cont).lowerSemicontinuous,
    hqE_conv⟩

/-- Every symmetric quadratic objective `qpObj Q c` is PLQ (with a single piece `Set.univ`). -/
theorem isPLQFunction_qpObj {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (c : Euc n) :
    IsPLQFunction (qpObj Q c) :=
  ⟨fun _ ↦ by rw [qpObj_apply]; exact EReal.coe_ne_bot _,
    1, fun _ ↦ Set.univ, fun _ ↦ Q, fun _ ↦ c, fun _ ↦ 0,
    fun _ ↦ ⟨Set.univ_nonempty, TauCeti.isConvexPolyhedron_univ, hQ⟩,
    by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_univ, exists_const, qpObj_apply, ne_eq,
        EReal.coe_ne_top, not_false_eq_true],
    fun _ x _ ↦ by rw [qpObj_apply, add_zero]⟩

/-- If `Q` is positive semidefinite and `γ > 0`, then `γ • Q + 1` is positive definite. -/
theorem posDef_smul_add_one {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    {γ : ℝ} (hγ : 0 < γ) : (γ • Q + 1).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, star_trivial]
    have hij : Q j i = Q i j := by simpa using hQ.1.apply i j
    simp [hij, eq_comm]
  · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    have hq := hQ.dotProduct_mulVec_nonneg x
    have hpos : 0 < star x ⬝ᵥ x := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      have hi2 : 0 < x i * x i := mul_self_pos.mpr hi
      have hle : x i * x i ≤ ∑ j : Fin n, x j * x j :=
        Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
      simpa [dotProduct] using hi2.trans_le hle
    linarith [mul_nonneg hγ.le hq]

/-- If `Q` is positive semidefinite and `γ > 0`, then `γ • Q + 1` is invertible. -/
theorem isUnit_smul_add_one {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    {γ : ℝ} (hγ : 0 < γ) : IsUnit (γ • Q + 1) :=
  (posDef_smul_add_one hQ hγ).isUnit

/-- Explicit proximal operator for a PSD quadratic objective:
$\mathrm{prox}_{\gamma g}(u) = (\gamma Q + I)^{-1}(u - \gamma c)$. -/
theorem proxOp_qpObj {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (c : Euc n)
    {γ : ℝ} (hγ : 0 < γ) (u : Euc n) :
    proxOp (qpObj Q c) γ u = (γ • Q + 1)⁻¹.toEuclideanLin (u - γ • c) := by
  let p : Euc n := (γ • Q + 1)⁻¹.toEuclideanLin (u - γ • c)
  have hunit : IsUnit (γ • Q + 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_smul_add_one hQ hγ)
  have hp_lin : (γ • Q + 1).toEuclideanLin p = u - γ • c := by
    simpa [p, Matrix.toEuclideanCLM_apply] using
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hunit.ne_zero (u - γ • c)
  have hp_ap : (γ • Q + 1).toEuclideanLin p = γ • Q.toEuclideanLin p + p := by
    ext i; simp [Matrix.toLpLin_apply]
  have hp_eq : γ • Q.toEuclideanLin p + p = u - γ • c := by rwa [← hp_ap]
  have hsubgrad : γ⁻¹ • (u - p) = Q.toEuclideanLin p + c := by
    have hdiff : u - p = γ • (Q.toEuclideanLin p + c) := by
      rw [smul_add]
      calc u - p = (u - γ • c) - p + γ • c := by abel
        _ = (γ • Q.toEuclideanLin p + p) - p + γ • c := by rw [← hp_eq]
        _ = γ • Q.toEuclideanLin p + γ • c := by abel
    rw [hdiff, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
  symm
  change p = proxOp (qpObj Q c) γ u
  rw [proxOp_eq_iff_mem_subdifferential (inGamma0_qpObj hQ c) hγ,
    TauCeti.mem_subdifferential_iff]
  refine ⟨by rw [qpObj_apply]; exact EReal.coe_ne_bot _,
    by rw [qpObj_apply]; exact EReal.coe_ne_top _, fun z ↦ ?_⟩
  simp only [innerₗ_apply_apply, qpObj_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [hsubgrad]
  have hid := quad_diff_identity (isSymm_of_isHermitian hQ.1) c z p
  have hnn := quad_inner_self_nonneg hQ (z - p)
  rw [real_inner_comm (z - p) (Q.toEuclideanLin p + c)] at hid
  linarith

/-- Reflector of a PSD quadratic objective:
$\mathrm{ref}_{\gamma g}(u) = 2(\gamma Q + I)^{-1}(u - \gamma c) - u$. -/
theorem reflectOp_qpObj {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (c : Euc n)
    {γ : ℝ} (hγ : 0 < γ) (u : Euc n) :
    reflectOp (qpObj Q c) γ u = (2 : ℝ) • (γ • Q + 1)⁻¹.toEuclideanLin (u - γ • c) - u := by
  rw [reflectOp_apply, proxOp_qpObj hQ c hγ]

/-- Douglas--Rachford fixed-point operator for the convex quadratic program `\eqref{model.QP}`. -/
noncomputable def qpDrOp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Euc n) (γ α : ℝ) (x : Euc n) : Euc n :=
  drOp (VariationalAnalysis.charIndicator (lpFeasibleSet A b)) (qpObj Q c) γ α x

/-- Definitional unfolding for `qpDrOp`. -/
theorem qpDrOp_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Euc n) (γ α : ℝ) :
    qpDrOp A b Q c γ α =
      drOp (VariationalAnalysis.charIndicator (lpFeasibleSet A b)) (qpObj Q c) γ α := by
  rfl

/-- Evaluation lemma for `qpDrOp`. -/
@[simp]
theorem qpDrOp_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Euc n) (γ α : ℝ) (x : Euc n) :
    qpDrOp A b Q c γ α x =
      drOp (VariationalAnalysis.charIndicator (lpFeasibleSet A b)) (qpObj Q c) γ α x := by
  rfl

/-- For nonempty `lpFeasibleSet A b`, PSD `Q`, `0 < γ`, and `α ∈ (0, 1)`, `qpDrOp` is
`α`-averaged. -/
theorem isAveragedOp_qpDrOp {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hX_ne : (lpFeasibleSet A b).Nonempty) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (c : Euc n) {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsAveragedOp α (qpDrOp A b Q c γ α) := by
  rw [qpDrOp_def]
  exact isAveragedOp_drOp (VariationalAnalysis.inGamma0_charIndicator_iff.mpr
    ⟨hX_ne, isClosed_lpFeasibleSet A b, convex_lpFeasibleSet A b⟩) (inGamma0_qpObj hQ c) hγ hα

/-- Closed-form QP Douglas--Rachford operator (`\eqref{eq.FDR.QP}`):
$F_{DR}(x) = x + 2\alpha(\gamma Q + I)^{-1}(2\Pi_X(x) - x - \gamma c) - 2\alpha \Pi_X(x)$. -/
theorem qpDrOp_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hX_ne : (lpFeasibleSet A b).Nonempty) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (c : Euc n) {γ : ℝ} (hγ : 0 < γ) (α : ℝ) (x : Euc n) :
    qpDrOp A b Q c γ α x =
      x + (2 * α) • ((γ • Q + 1)⁻¹.toEuclideanLin
          ((2 : ℝ) • projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
            (convex_lpFeasibleSet A b) x - x - γ • c) -
        projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
          (convex_lpFeasibleSet A b) x) := by
  rw [qpDrOp_apply, drOp_apply, prOp_apply, reflectOp_apply, reflectOp_apply,
    proxOp_charIndicator_eq_projPoly hX_ne (isClosed_lpFeasibleSet A b)
      (convex_lpFeasibleSet A b) hγ,
    proxOp_qpObj hQ c hγ]
  module

/-! ### Piecewise Affine Decomposition (`\eqref{eq.GJ.QP}`--`\eqref{eq:IminusFLPQP}`) -/

/-- Linear part $M_J := 2\alpha(I - A_J^\dagger A_J - (\gamma Q + I)^{-1}(I - 2 A_J^\dagger A_J))$
of the chamber residual `\eqref{eq:Mdef}`. -/
noncomputable def qpMatrixM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (γ α : ℝ) (J : Finset (Fin m)) : Euc n →L[ℝ] Euc n :=
  let A_J := (lpSubmatrix A J).toEuclideanLin
  let P_A := (A_J.moorePenroseInverse ∘ₗ A_J).toContinuousLinearMap
  let Qinv := (γ • Q + 1)⁻¹.toEuclideanLin.toContinuousLinearMap
  (2 * α) • (ContinuousLinearMap.id ℝ (Euc n) - P_A -
    Qinv.comp (ContinuousLinearMap.id ℝ (Euc n) - (2 : ℝ) • P_A))

/-- Definitional unfolding for `qpMatrixM`. -/
theorem qpMatrixM_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (γ α : ℝ) (J : Finset (Fin m)) :
    qpMatrixM A Q γ α J =
      let A_J := (lpSubmatrix A J).toEuclideanLin
      let P_A := (A_J.moorePenroseInverse ∘ₗ A_J).toContinuousLinearMap
      let Qinv := (γ • Q + 1)⁻¹.toEuclideanLin.toContinuousLinearMap
      (2 * α) • (ContinuousLinearMap.id ℝ (Euc n) - P_A -
        Qinv.comp (ContinuousLinearMap.id ℝ (Euc n) - (2 : ℝ) • P_A)) := by
  rfl

/-- Pointwise evaluation of `qpMatrixM`. -/
@[simp]
theorem qpMatrixM_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (γ α : ℝ) (J : Finset (Fin m)) (x : Euc n) :
    qpMatrixM A Q γ α J x =
      let p := (lpSubmatrix A J).toEuclideanLin.moorePenroseInverse
        ((lpSubmatrix A J).toEuclideanLin x)
      (2 * α) • (x - p - (γ • Q + 1)⁻¹.toEuclideanLin (x - (2 : ℝ) • p)) := by
  rw [qpMatrixM_def]
  rfl

/-- Constant vector $v_J := 2\alpha((\gamma Q + I)^{-1}(2 A_J^\dagger b_J - \gamma c) -
A_J^\dagger b_J)$ of the chamber residual `\eqref{eq:vdef}`. -/
noncomputable def qpVecV {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Euc n) (γ α : ℝ) (J : Finset (Fin m)) : Euc n :=
  let d_J := (lpSubmatrix A J).toEuclideanLin.moorePenroseInverse (lpSubRhs b J)
  (2 * α) • ((γ • Q + 1)⁻¹.toEuclideanLin ((2 : ℝ) • d_J - γ • c) - d_J)

/-- Definitional unfolding for `qpVecV`. -/
theorem qpVecV_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Euc n) (γ α : ℝ) (J : Finset (Fin m)) :
    qpVecV A b Q c γ α J =
      let d_J := (lpSubmatrix A J).toEuclideanLin.moorePenroseInverse (lpSubRhs b J)
      (2 * α) • ((γ • Q + 1)⁻¹.toEuclideanLin ((2 : ℝ) • d_J - γ • c) - d_J) := by
  rfl

/-- Chamber residual affine operator $G_J(x) := M_J x - v_J$ (`\eqref{eq.GJ.QP}`). -/
noncomputable def qpPieceAffineOp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Euc n) (γ α : ℝ) (J : Finset (Fin m)) :
    Euc n →ᴬ[ℝ] Euc n :=
  (qpMatrixM A Q γ α J).toContinuousAffineMap -
    ContinuousAffineMap.const ℝ (Euc n) (qpVecV A b Q c γ α J)

/-- Definitional unfolding for `qpPieceAffineOp`. -/
theorem qpPieceAffineOp_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Euc n) (γ α : ℝ) (J : Finset (Fin m)) :
    qpPieceAffineOp A b Q c γ α J =
      (qpMatrixM A Q γ α J).toContinuousAffineMap -
        ContinuousAffineMap.const ℝ (Euc n) (qpVecV A b Q c γ α J) := by
  rfl

/-- Pointwise evaluation $G_J(x) = M_J x - v_J$. -/
@[simp]
theorem qpPieceAffineOp_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Euc n) (γ α : ℝ) (J : Finset (Fin m)) (x : Euc n) :
    qpPieceAffineOp A b Q c γ α J x = qpMatrixM A Q γ α J x - qpVecV A b Q c γ α J := by
  rw [qpPieceAffineOp_def]
  rfl

/-- Explicit projection identity (`\eqref{eq.GJ.QP}`, first equality):
$G_J(x) = 2\alpha(\Pi_J(x) - (\gamma Q + I)^{-1}(2\Pi_J(x) - x - \gamma c))$. -/
theorem qpPieceAffineOp_eq_prox {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Euc n) (γ α : ℝ) (J : Finset (Fin m)) (x : Euc n) :
    qpPieceAffineOp A b Q c γ α J x =
      (2 * α) • (lpSubProj A b J x -
        (γ • Q + 1)⁻¹.toEuclideanLin ((2 : ℝ) • lpSubProj A b J x - x - γ • c)) := by
  rw [qpPieceAffineOp_apply, qpMatrixM_apply, qpVecV_def, lpSubProj_apply]
  let p := (lpSubmatrix A J).toEuclideanLin.moorePenroseInverse
    ((lpSubmatrix A J).toEuclideanLin x)
  let d := (lpSubmatrix A J).toEuclideanLin.moorePenroseInverse (lpSubRhs b J)
  have hlin : (γ • Q + 1)⁻¹.toEuclideanLin ((2 : ℝ) • (x - p + d) - x - γ • c) =
      (γ • Q + 1)⁻¹.toEuclideanLin (x - (2 : ℝ) • p) +
        (γ • Q + 1)⁻¹.toEuclideanLin ((2 : ℝ) • d - γ • c) := by
    rw [← map_add]; congr 1; module
  change (2 * α) • (x - p - (γ • Q + 1)⁻¹.toEuclideanLin (x - (2 : ℝ) • p)) -
      (2 * α) • ((γ • Q + 1)⁻¹.toEuclideanLin ((2 : ℝ) • d - γ • c) - d) =
    (2 * α) • (x - p + d - (γ • Q + 1)⁻¹.toEuclideanLin ((2 : ℝ) • (x - p + d) - x - γ • c))
  rw [hlin]
  module

/-- On each chamber `lpPiece A b J`, the residual `x - qpDrOp A b Q c γ α x` agrees with
`qpPieceAffineOp A b Q c γ α J x`. -/
theorem sub_qpDrOp_eq_qpPieceAffineOp_of_mem {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (hX_ne : (lpFeasibleSet A b).Nonempty) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (c : Euc n) {γ : ℝ} (hγ : 0 < γ) (α : ℝ) (J : Finset (Fin m))
    {x : Euc n} (hx : x ∈ lpPiece A b J) :
    x - qpDrOp A b Q c γ α x = qpPieceAffineOp A b Q c γ α J x := by
  rw [qpDrOp_eq hX_ne hQ c hγ α x, projPoly_lpFeasibleSet_eq_lpSubProj hX_ne J hx,
    qpPieceAffineOp_eq_prox]
  module

/-- Compatible polyhedral representation of `qpDrOp` with piece maps `I - G_J`. -/
theorem isCompatiblePolyhedralCollection_qpDrOp {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (hX_ne : (lpFeasibleSet A b).Nonempty) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (c : Euc n) {γ : ℝ} (hγ : 0 < γ) (α : ℝ) :
    IsCompatiblePolyhedralCollection (lpPieceFamily A b)
        (fun i ↦ ContinuousAffineMap.id ℝ (Euc n) -
          qpPieceAffineOp A b Q c γ α (lpIndexEquiv A b i).1) ∧
      qpDrOp A b Q c γ α = piecewiseAffineOp (lpPieceFamily A b)
        (fun i ↦ ContinuousAffineMap.id ℝ (Euc n) -
          qpPieceAffineOp A b Q c γ α (lpIndexEquiv A b i).1) :=
  isCompatiblePolyhedralCollection_of_lpPiece hX_ne (qpDrOp A b Q c γ α)
    (fun J ↦ ContinuousAffineMap.id ℝ (Euc n) - qpPieceAffineOp A b Q c γ α J)
    fun J _ x hx ↦ by
      simp only [ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_id, id_eq]
      rw [← sub_qpDrOp_eq_qpPieceAffineOp_of_mem hX_ne hQ c hγ α J hx]; abel

/-- Piecewise affine identity $I - F_{DR} = \bigcup_{J \in \mathcal{J}} G_J|_{P_J}$
(`\eqref{eq:IminusFLPQP}`). -/
theorem sub_qpDrOp_eq_piecewiseAffineOp {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (hX_ne : (lpFeasibleSet A b).Nonempty) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (c : Euc n) {γ : ℝ} (hγ : 0 < γ) (α : ℝ) :
    IsCompatiblePolyhedralCollection (lpPieceFamily A b)
        (fun i ↦ qpPieceAffineOp A b Q c γ α (lpIndexEquiv A b i).1) ∧
      (fun x : Euc n ↦ x - qpDrOp A b Q c γ α x) =
        piecewiseAffineOp (lpPieceFamily A b)
          (fun i ↦ qpPieceAffineOp A b Q c γ α (lpIndexEquiv A b i).1) :=
  isCompatiblePolyhedralCollection_of_lpPiece hX_ne (fun x ↦ x - qpDrOp A b Q c γ α x)
    (qpPieceAffineOp A b Q c γ α) fun J _ _ hx ↦
      sub_qpDrOp_eq_qpPieceAffineOp_of_mem hX_ne hQ c hγ α J hx

/-! ### Spectral Invariants and Preconditioned Matrix $L_J$ -/

/-- Largest real eigenvalue $\lambda_{\max}(Q) := \sup(\mathrm{spec}_{\mathbb{R}}(Q))$. -/
noncomputable def qpLamMax {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup (spectrum ℝ Q)

/-- Definitional unfolding for `qpLamMax`. -/
theorem qpLamMax_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    qpLamMax Q = sSup (spectrum ℝ Q) := by
  rfl

/-- Smallest positive real eigenvalue
$\lambda_{\min}^+(Q) := \inf\{\mu \in \mathrm{spec}_{\mathbb{R}}(Q) : \mu > 0\}$. -/
noncomputable def qpLamMinPos {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {μ ∈ spectrum ℝ Q | 0 < μ}

/-- Definitional unfolding for `qpLamMinPos`. -/
theorem qpLamMinPos_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    qpLamMinPos Q = sInf {μ ∈ spectrum ℝ Q | 0 < μ} := by
  rfl

/-- Generalized spectral condition number
$\kappa^+(Q) := \lambda_{\max}(Q) / \lambda_{\min}^+(Q)$. -/
noncomputable def qpCond {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  qpLamMax Q / qpLamMinPos Q

/-- Definitional unfolding for `qpCond`. -/
theorem qpCond_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    qpCond Q = qpLamMax Q / qpLamMinPos Q := by
  rfl

/-- Preconditioned linear map $L_J := 2\alpha(\gamma Q(I - A_J^\dagger A_J) + A_J^\dagger A_J)$
appearing in the proof of `\label{lem:subGzP.QP}`. -/
noncomputable def qpMatrixL {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (γ α : ℝ) (J : Finset (Fin m)) : Euc n →L[ℝ] Euc n :=
  let A_J := (lpSubmatrix A J).toEuclideanLin
  let P_A := (A_J.moorePenroseInverse ∘ₗ A_J).toContinuousLinearMap
  let Qclm := Q.toEuclideanLin.toContinuousLinearMap
  (2 * α) • (γ • Qclm.comp (ContinuousLinearMap.id ℝ (Euc n) - P_A) + P_A)

/-- Definitional unfolding for `qpMatrixL`. -/
theorem qpMatrixL_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (γ α : ℝ) (J : Finset (Fin m)) :
    qpMatrixL A Q γ α J =
      let A_J := (lpSubmatrix A J).toEuclideanLin
      let P_A := (A_J.moorePenroseInverse ∘ₗ A_J).toContinuousLinearMap
      let Qclm := Q.toEuclideanLin.toContinuousLinearMap
      (2 * α) • (γ • Qclm.comp (ContinuousLinearMap.id ℝ (Euc n) - P_A) + P_A) := by
  rfl

/-- Pointwise evaluation of `qpMatrixL`. -/
@[simp]
theorem qpMatrixL_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (γ α : ℝ) (J : Finset (Fin m)) (w : Euc n) :
    qpMatrixL A Q γ α J w =
      let p := (lpSubmatrix A J).toEuclideanLin.moorePenroseInverse
        ((lpSubmatrix A J).toEuclideanLin w)
      (2 * α) • (γ • Q.toEuclideanLin (w - p) + p) := by
  rw [qpMatrixL_def]
  rfl

/-- Exact matrix identity $L_J = (\gamma Q + I) M_J$ for PSD `Q` and `γ > 0`. -/
theorem qpMatrixL_eq_comp_qpMatrixM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) {γ : ℝ} (hγ : 0 < γ) (α : ℝ)
    (J : Finset (Fin m)) :
    (γ • Q + 1).toEuclideanLin.toContinuousLinearMap.comp (qpMatrixM A Q γ α J) =
      qpMatrixL A Q γ α J := by
  have hunit : IsUnit (γ • Q + 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_smul_add_one hQ hγ)
  ext1 w
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    qpMatrixM_apply, qpMatrixL_apply]
  have hid (v : Euc n) : (γ • Q + 1).toEuclideanLin ((γ • Q + 1)⁻¹.toEuclideanLin v) = v := by
    simpa [Matrix.toEuclideanCLM_apply] using
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hunit.ne_zero v
  rw [map_smul, map_sub, hid]
  have hlin (v : Euc n) : (γ • Q + 1).toEuclideanLin v = γ • Q.toEuclideanLin v + v := by
    ext i; simp [Matrix.toLpLin_apply]
  let p := (lpSubmatrix A J).toEuclideanLin.moorePenroseInverse
    ((lpSubmatrix A J).toEuclideanLin w)
  change (2 * α) • ((γ • Q + 1).toEuclideanLin (w - p) - (w - (2 : ℝ) • p)) =
    (2 * α) • (γ • Q.toEuclideanLin (w - p) + p)
  rw [hlin (w - p)]
  congr 1; module

/-- Eigenbasis action for `Q.toEuclideanLin`. -/
theorem toEuclideanLin_eigenvectorBasis {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) (j : Fin n) :
    Q.toEuclideanLin (hQ.eigenvectorBasis j) = (hQ.eigenvalues j) • hQ.eigenvectorBasis j := by
  ext i
  have hmv := congrFun (hQ.mulVec_eigenvectorBasis j) i
  simpa [Matrix.toLpLin_apply] using hmv

private lemma inner_eigenvectorBasis_linComb {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) (a t : ℝ) (u : Euc n) (j : Fin n) :
    ⟪hQ.eigenvectorBasis j, (a • (1 : Matrix (Fin n) (Fin n) ℝ) + t • Q).toEuclideanLin u⟫_ℝ =
      (a + t * hQ.eigenvalues j) * ⟪hQ.eigenvectorBasis j, u⟫_ℝ := by
  have hsym := isSymm_of_isHermitian hQ
  have hQ_inner : ⟪hQ.eigenvectorBasis j, Q.toEuclideanLin u⟫_ℝ =
      hQ.eigenvalues j * ⟪hQ.eigenvectorBasis j, u⟫_ℝ := by
    rw [inner_toEuclideanLin_symm hsym, toEuclideanLin_eigenvectorBasis hQ j, real_inner_smul_left]
  have hB_ap : (a • (1 : Matrix (Fin n) (Fin n) ℝ) + t • Q).toEuclideanLin u =
      a • u + t • Q.toEuclideanLin u := by
    ext i; simp [Matrix.toLpLin_apply]
  rw [hB_ap, inner_add_right, real_inner_smul_right, real_inner_smul_right, hQ_inner]
  ring

private lemma norm_sq_linComb_eye_add_Q {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) (a t : ℝ) (u : Euc n) :
    ‖(a • (1 : Matrix (Fin n) (Fin n) ℝ) + t • Q).toEuclideanLin u‖ ^ 2 =
      ∑ j : Fin n, (a + t * hQ.eigenvalues j) ^ 2 * ‖⟪hQ.eigenvectorBasis j, u⟫_ℝ‖ ^ 2 := by
  have hsum := hQ.eigenvectorBasis.sum_sq_norm_inner_right
    ((a • (1 : Matrix (Fin n) (Fin n) ℝ) + t • Q).toEuclideanLin u)
  rw [← hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_eigenvectorBasis_linComb hQ a t u j, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    mul_pow]

/-- Eigenbasis diagonalization of the quadratic form $\langle u, Q u \rangle$. -/
theorem inner_toEuclideanLin_eq_sum_eigenvalues {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) (u : Euc n) :
    ⟪u, Q.toEuclideanLin u⟫_ℝ =
      ∑ j : Fin n, hQ.eigenvalues j * ‖⟪hQ.eigenvectorBasis j, u⟫_ℝ‖ ^ 2 := by
  rw [← hQ.eigenvectorBasis.sum_inner_mul_inner u (Q.toEuclideanLin u)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hQ_inner : ⟪hQ.eigenvectorBasis j, Q.toEuclideanLin u⟫_ℝ =
      hQ.eigenvalues j * ⟪hQ.eigenvectorBasis j, u⟫_ℝ := by
    rw [inner_toEuclideanLin_symm (isSymm_of_isHermitian hQ),
      toEuclideanLin_eigenvectorBasis hQ j, real_inner_smul_left]
  rw [hQ_inner, Real.norm_eq_abs, sq_abs, real_inner_comm u (hQ.eigenvectorBasis j)]; ring

private lemma toEuclideanLin_eq_zero_of_inner_eq_zero {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) {w : Euc n} (hw : ⟪w, Q.toEuclideanLin w⟫_ℝ = 0) :
    Q.toEuclideanLin w = 0 := by
  have hsum := inner_toEuclideanLin_eq_sum_eigenvalues hQ.1 w
  rw [hw] at hsum
  have hzero : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      hQ.1.eigenvalues j * ‖⟪hQ.1.eigenvectorBasis j, w⟫_ℝ‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hQ.eigenvalues_nonneg j) (sq_nonneg _)).mp hsum.symm
  have hcoord (j : Fin n) : ⟪hQ.1.eigenvectorBasis j, Q.toEuclideanLin w⟫_ℝ = 0 := by
    have hj := hzero j (Finset.mem_univ j)
    rw [Real.norm_eq_abs, sq_abs, mul_eq_zero] at hj
    rw [inner_toEuclideanLin_symm (isSymm_of_isHermitian hQ.1),
      toEuclideanLin_eigenvectorBasis hQ.1 j, real_inner_smul_left]
    rcases hj with h0 | h0
    · rw [h0, zero_mul]
    · rw [sq_eq_zero_iff.mp h0, mul_zero]
  have hnorm : ‖Q.toEuclideanLin w‖ ^ 2 = 0 := by
    rw [← hQ.1.eigenvectorBasis.sum_sq_norm_inner_right (Q.toEuclideanLin w)]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hcoord j]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

/-- Kernel inclusion for QP chamber residual matrices: for any PSD `Q`,
`γ > 0`, `α ≠ 0`, and `J : Finset (Fin m)`, $\ker(M_J) \le \ker(Q) \sqcap \ker(A_J)$. -/
theorem lem_subGzP_QP_part1 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) {γ α : ℝ} (hγ : 0 < γ) (hα : α ≠ 0)
    (J : Finset (Fin m)) :
    LinearMap.ker (qpMatrixM A Q γ α J).toLinearMap ≤
      LinearMap.ker Q.toEuclideanLin ⊓ LinearMap.ker (lpSubmatrix A J).toEuclideanLin := by
  intro w hw
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw
  have hLw : qpMatrixL A Q γ α J w = 0 := by
    have hcomp := congrFun (congrArg DFunLike.coe
      (qpMatrixL_eq_comp_qpMatrixM A hQ hγ α J)) w
    rw [ContinuousLinearMap.comp_apply] at hcomp
    rw [← hcomp, hw, map_zero]
  let A_J := (lpSubmatrix A J).toEuclideanLin
  let wPerp : Euc n := A_J.moorePenroseInverse (A_J w)
  let wN : Euc n := w - wPerp
  have hmp := A_J.isMoorePenroseInverse_moorePenroseInverse
  have hwPerp_idem : A_J.moorePenroseInverse (A_J wPerp) = wPerp :=
    hmp.apply_apply_apply' (A_J w)
  have horth : ⟪wN, wPerp⟫_ℝ = 0 := by
    have hs := hmp.isSymmetric_comp' w wPerp
    change ⟪wPerp, wPerp⟫_ℝ = ⟪w, A_J.moorePenroseInverse (A_J wPerp)⟫_ℝ at hs
    rw [hwPerp_idem] at hs
    change ⟪w - wPerp, wPerp⟫_ℝ = 0
    rw [inner_sub_left, hs, real_inner_comm wPerp w, sub_self]
  have hL_eq : (2 * α) • (γ • Q.toEuclideanLin wN + wPerp) = 0 := by
    simpa [qpMatrixL_apply, A_J, wPerp, wN] using hLw
  have hlin_zero : γ • Q.toEuclideanLin wN + wPerp = 0 :=
    (smul_eq_zero.mp hL_eq).resolve_left (mul_ne_zero two_ne_zero hα)
  have hwPerp_eq : wPerp = -(γ • Q.toEuclideanLin wN) := eq_neg_of_add_eq_zero_right hlin_zero
  have hinner_Q : ⟪wN, Q.toEuclideanLin wN⟫_ℝ = 0 := by
    have h0 := horth
    rw [hwPerp_eq, inner_neg_right, real_inner_smul_right, neg_eq_zero, mul_eq_zero] at h0
    exact h0.resolve_left hγ.ne'
  have hQwN : Q.toEuclideanLin wN = 0 := toEuclideanLin_eq_zero_of_inner_eq_zero hQ hinner_Q
  have hwPerp_zero : wPerp = 0 := by rw [hwPerp_eq, hQwN, smul_zero, neg_zero]
  have hw_eq : w = wN := by dsimp only [wN]; rw [hwPerp_zero, sub_zero]
  have hAwN : A_J wN = 0 := by
    dsimp only [wN, wPerp]; rw [map_sub, hmp.apply_apply_apply w, sub_self]
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, hw_eq]
  exact ⟨hQwN, hAwN⟩

/-- Zero-locus inclusion and relative Hoffman bound: whenever
`Q.PosDef`, `γ > 0`, `α ≠ 0`, and $G_J^{-1}(0) \cap P_J \ne \emptyset$, we have $\ker(M_J) = \bot$,
$G_J^{-1}(0) \subseteq P_J$, and $H(G_J | P_J) \le H(G_J)$. (For singular PSD `Q`,
`G_J⁻¹(0) ⊆ P_J` can fail; see `ErrataExamples.not_subset_errata2GEmpty_preimage_zero`.) -/
theorem lem_subGzP_QP_part2_of_posDef {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (c : Euc n) {γ α : ℝ} (hγ : 0 < γ)
    (hα : α ≠ 0) (J : Finset (Fin m))
    (hne : (qpPieceAffineOp A b Q c γ α J ⁻¹' {0} ∩ lpPiece A b J).Nonempty) :
    LinearMap.ker (qpMatrixM A Q γ α J).toLinearMap = ⊥ ∧
      qpPieceAffineOp A b Q c γ α J ⁻¹' {0} ⊆ lpPiece A b J ∧
      relHoffmanConst (qpPieceAffineOp A b Q c γ α J) (lpPiece A b J) ≤
        hoffmanConst (qpPieceAffineOp A b Q c γ α J) := by
  have hker_Q : LinearMap.ker Q.toEuclideanLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    by_contra hx0
    have hpos := hQ.dotProduct_mulVec_pos (x := x.ofLp) (fun h ↦ hx0 (WithLp.ofLp_injective _ h))
    rw [dotProduct_mulVec_eq_inner_toEuclideanLin, hx, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  have hker_M : LinearMap.ker (qpMatrixM A Q γ α J).toLinearMap = ⊥ :=
    eq_bot_iff.mpr ((lem_subGzP_QP_part1 A hQ.posSemidef hγ hα J).trans (by
      rw [hker_Q]; exact inf_le_left))
  obtain ⟨w₀, hw₀G, hw₀P⟩ := hne
  have hsub : qpPieceAffineOp A b Q c γ α J ⁻¹' {0} ⊆ lpPiece A b J := by
    intro w hwG
    have hw_zero : qpPieceAffineOp A b Q c γ α J w = 0 := Set.mem_preimage.mp hwG
    have hw₀_zero : qpPieceAffineOp A b Q c γ α J w₀ = 0 := Set.mem_preimage.mp hw₀G
    have hdiff : qpMatrixM A Q γ α J (w - w₀) = 0 := by
      rw [map_sub]
      rw [qpPieceAffineOp_apply, sub_eq_zero] at hw_zero hw₀_zero
      rw [hw_zero, hw₀_zero, sub_self]
    have hww₀ : w - w₀ = 0 := by
      have hmem : w - w₀ ∈ LinearMap.ker (qpMatrixM A Q γ α J).toLinearMap :=
        LinearMap.mem_ker.mpr hdiff
      rwa [hker_M, Submodule.mem_bot] at hmem
    rwa [sub_eq_zero.mp hww₀]
  have hhoff : relHoffmanConst (qpPieceAffineOp A b Q c γ α J) (lpPiece A b J) ≤
      hoffmanConst (qpPieceAffineOp A b Q c γ α J) := by
    let G := qpPieceAffineOp A b Q c γ α J
    by_cases hPsub : lpPiece A b J ⊆ G ⁻¹' {0}
    · rw [relHoffmanConst_of_subset hPsub]; exact hoffmanConst_nonneg _
    · have hUsub : ¬ (Set.univ : Set (Euc n)) ⊆ G ⁻¹' {0} :=
        fun hu ↦ hPsub fun x _ ↦ hu (Set.mem_univ x)
      obtain ⟨x₀, hx₀P, hx₀0⟩ := Set.not_subset.mp hPsub
      have hne_img : ((fun x : Euc n ↦ Metric.infDist x (lpPiece A b J ∩ G ⁻¹' {0}) / ‖G x‖) ''
          (lpPiece A b J \ G ⁻¹' {0})).Nonempty := ⟨_, x₀, ⟨hx₀P, hx₀0⟩, rfl⟩
      have hne_univ : ((Set.univ : Set (Euc n)) ∩ G ⁻¹' {0}).Nonempty :=
        ⟨w₀, Set.mem_univ w₀, hw₀G⟩
      have hbdd := relHoffmanConst_bddAbove_of_isConvexPolyhedron TauCeti.isConvexPolyhedron_univ
        hne_univ
      rw [relHoffmanConst_eq_sSup hPsub, hoffmanConst_def, relHoffmanConst_eq_sSup hUsub]
      refine csSup_le hne_img ?_
      rintro _ ⟨x, ⟨_, hx0⟩, rfl⟩
      dsimp only
      have hinter : lpPiece A b J ∩ G ⁻¹' {0} = Set.univ ∩ G ⁻¹' {0} := by
        rw [Set.univ_inter]; exact Set.inter_eq_right.mpr hsub
      rw [hinter]
      exact le_csSup hbdd ⟨x, ⟨Set.mem_univ x, hx0⟩, rfl⟩
  exact ⟨hker_M, hsub, hhoff⟩

/-! ### Positive Definite Spectral Bounds -/

/-- Spectral bounds for positive definite `Q` on `Euc n` (`0 < n`): positivity of `qpLamMinPos`,
ordering `qpLamMinPos Q ≤ qpLamMax Q`, condition number `1 ≤ qpCond Q`, and eigenvalue envelope. -/
theorem qp_spectrum_bounds_of_posDef {n : ℕ} (hn : 0 < n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    0 < qpLamMinPos Q ∧ qpLamMinPos Q ≤ qpLamMax Q ∧ 0 < qpLamMax Q ∧ 1 ≤ qpCond Q ∧
      ∀ i : Fin n, qpLamMinPos Q ≤ hQ.1.eigenvalues i ∧ hQ.1.eigenvalues i ≤ qpLamMax Q := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hspec_eq : spectrum ℝ Q = Set.range hQ.1.eigenvalues :=
    hQ.1.spectrum_real_eq_range_eigenvalues
  have hpos_spec : {μ ∈ spectrum ℝ Q | 0 < μ} = spectrum ℝ Q := by
    ext μ; simp only [Set.mem_ofPred_eq, hspec_eq, Set.mem_range, and_iff_left_iff_imp]
    rintro ⟨i, rfl⟩; exact hQ.eigenvalues_pos i
  obtain ⟨i_min, _, hi_min⟩ :=
    Finset.exists_min_image Finset.univ hQ.1.eigenvalues Finset.univ_nonempty
  obtain ⟨i_max, _, hi_max⟩ :=
    Finset.exists_max_image Finset.univ hQ.1.eigenvalues Finset.univ_nonempty
  have hmin_eq : qpLamMinPos Q = hQ.1.eigenvalues i_min := by
    rw [qpLamMinPos_def, hpos_spec, hspec_eq]
    refine le_antisymm (csInf_le (Set.Finite.bddBelow (Set.finite_range _)) (Set.mem_range_self _))
      (le_csInf (Set.range_nonempty _) ?_)
    rintro _ ⟨i, rfl⟩; exact hi_min i (Finset.mem_univ i)
  have hmax_eq : qpLamMax Q = hQ.1.eigenvalues i_max := by
    rw [qpLamMax_def, hspec_eq]
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
      (le_csSup (Set.Finite.bddAbove (Set.finite_range _)) (Set.mem_range_self _))
    rintro _ ⟨i, rfl⟩; exact hi_max i (Finset.mem_univ i)
  have hmin_pos : 0 < qpLamMinPos Q := hmin_eq ▸ hQ.eigenvalues_pos i_min
  have hbound : ∀ i : Fin n, qpLamMinPos Q ≤ hQ.1.eigenvalues i ∧
      hQ.1.eigenvalues i ≤ qpLamMax Q := fun i ↦
    ⟨hmin_eq ▸ hi_min i (Finset.mem_univ i), hmax_eq ▸ hi_max i (Finset.mem_univ i)⟩
  have hmin_le_max : qpLamMinPos Q ≤ qpLamMax Q :=
    (hbound ⟨0, hn⟩).1.trans (hbound ⟨0, hn⟩).2
  have hmax_pos : 0 < qpLamMax Q := hmin_pos.trans_le hmin_le_max
  have hcond : 1 ≤ qpCond Q := by rw [qpCond_def, one_le_div hmin_pos]; exact hmin_le_max
  exact ⟨hmin_pos, hmin_le_max, hmax_pos, hcond, hbound⟩

/-- Operator norm bounds for `1 - γ • Q` and `γ • Q + 1` when `Q.PosDef` and
`γ * qpLamMax Q < 1`. -/
theorem qp_spectral_norm_bounds {n : ℕ} (hn : 0 < n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) {γ : ℝ} (hγ : 0 < γ) (hγ₀ : γ * qpLamMax Q < 1) :
    IsUnit (1 - γ • Q) ∧
      (∀ u : Euc n, (1 - γ * qpLamMax Q) * ‖u‖ ≤ ‖(1 - γ • Q).toEuclideanLin u‖ ∧
        ‖(1 - γ • Q).toEuclideanLin u‖ ≤ (1 - γ * qpLamMinPos Q) * ‖u‖) ∧
      (∀ y : Euc n, ‖(γ • Q + 1).toEuclideanLin y‖ ≤ (1 + γ * qpLamMax Q) * ‖y‖) := by
  obtain ⟨_, hmin_le_max, _, _, hbound⟩ := qp_spectrum_bounds_of_posDef hn hQ
  have h1m_eq : (1 - γ • Q : Matrix (Fin n) (Fin n) ℝ) =
      (1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + (-γ) • Q := by
    ext i j; simp [sub_eq_add_neg]
  have h1p_eq : (γ • Q + 1 : Matrix (Fin n) (Fin n) ℝ) =
      (1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + γ • Q := by
    ext i j; simp [add_comm]
  have h1m_posDef : (1 - γ • Q).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, star_trivial]
      have hij : Q j i = Q i j := by simpa using hQ.1.apply i j
      simp [hij, eq_comm]
    · let u : Euc n := WithLp.toLp 2 x
      have hu_ne : u ≠ 0 := fun h ↦ hx (by simpa [u] using congrArg WithLp.ofLp h)
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      have hdot : star x ⬝ᵥ ((1 - γ • Q) *ᵥ x) = ⟪u, (1 - γ • Q).toEuclideanLin u⟫_ℝ := by
        rw [dotProduct_mulVec_eq_inner_toEuclideanLin]
      have h1m_inner : ⟪u, (1 - γ • Q).toEuclideanLin u⟫_ℝ =
          ‖u‖ ^ 2 - γ * ⟪u, Q.toEuclideanLin u⟫_ℝ := by
        have hlin : (1 - γ • Q).toEuclideanLin u = u - γ • Q.toEuclideanLin u := by
          ext i; simp [Matrix.toLpLin_apply]
        rw [hlin, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right]
      have hQ_ub : ⟪u, Q.toEuclideanLin u⟫_ℝ ≤ qpLamMax Q * ‖u‖ ^ 2 := by
        rw [inner_toEuclideanLin_eq_sum_eigenvalues hQ.1 u,
          ← hQ.1.eigenvectorBasis.sum_sq_norm_inner_right u, Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hbound j).2 (sq_nonneg _)
      rw [hdot, h1m_inner]
      nlinarith [mul_le_mul_of_nonneg_left hQ_ub hγ.le, sq_pos_of_pos hu_pos, sub_pos.mpr hγ₀]
  have h1m_bounds (u : Euc n) : (1 - γ * qpLamMax Q) * ‖u‖ ≤ ‖(1 - γ • Q).toEuclideanLin u‖ ∧
      ‖(1 - γ • Q).toEuclideanLin u‖ ≤ (1 - γ * qpLamMinPos Q) * ‖u‖ := by
    have hnorm := norm_sq_linComb_eye_add_Q hQ.1 1 (-γ) u
    rw [← h1m_eq] at hnorm
    have hlb_coeff : 0 ≤ 1 - γ * qpLamMax Q := (sub_pos.mpr hγ₀).le
    have hub_coeff : 0 ≤ 1 - γ * qpLamMinPos Q := by nlinarith [hγ.le, hmin_le_max]
    have hterm_lb (j : Fin n) :
        (1 - γ * qpLamMax Q) ^ 2 * ‖⟪hQ.1.eigenvectorBasis j, u⟫_ℝ‖ ^ 2 ≤
          (1 + -γ * hQ.1.eigenvalues j) ^ 2 * ‖⟪hQ.1.eigenvectorBasis j, u⟫_ℝ‖ ^ 2 := by
      have h1 : 1 - γ * qpLamMax Q ≤ 1 + -γ * hQ.1.eigenvalues j := by
        nlinarith [(hbound j).2, hγ.le]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlb_coeff h1 2) (sq_nonneg _)
    have hterm_ub (j : Fin n) :
        (1 + -γ * hQ.1.eigenvalues j) ^ 2 * ‖⟪hQ.1.eigenvectorBasis j, u⟫_ℝ‖ ^ 2 ≤
          (1 - γ * qpLamMinPos Q) ^ 2 * ‖⟪hQ.1.eigenvectorBasis j, u⟫_ℝ‖ ^ 2 := by
      have h0 : 0 ≤ 1 + -γ * hQ.1.eigenvalues j := by nlinarith [(hbound j).2]
      have h1 : 1 + -γ * hQ.1.eigenvalues j ≤ 1 - γ * qpLamMinPos Q := by
        nlinarith [(hbound j).1, hγ.le]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (sq_nonneg _)
    have hsq_lb : ((1 - γ * qpLamMax Q) * ‖u‖) ^ 2 ≤ ‖(1 - γ • Q).toEuclideanLin u‖ ^ 2 := by
      rw [hnorm, mul_pow, ← hQ.1.eigenvectorBasis.sum_sq_norm_inner_right u, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hterm_lb j
    have hsq_ub : ‖(1 - γ • Q).toEuclideanLin u‖ ^ 2 ≤ ((1 - γ * qpLamMinPos Q) * ‖u‖) ^ 2 := by
      rw [hnorm, mul_pow, ← hQ.1.eigenvectorBasis.sum_sq_norm_inner_right u, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hterm_ub j
    exact ⟨(sq_le_sq₀ (mul_nonneg hlb_coeff (norm_nonneg u)) (norm_nonneg _)).mp hsq_lb,
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hub_coeff (norm_nonneg u))).mp hsq_ub⟩
  have h1p_bounds (y : Euc n) : ‖(γ • Q + 1).toEuclideanLin y‖ ≤ (1 + γ * qpLamMax Q) * ‖y‖ := by
    have hnorm := norm_sq_linComb_eye_add_Q hQ.1 1 γ y
    rw [← h1p_eq] at hnorm
    have hcoeff : 0 ≤ 1 + γ * qpLamMax Q := by positivity
    have hsq_ub : ‖(γ • Q + 1).toEuclideanLin y‖ ^ 2 ≤ ((1 + γ * qpLamMax Q) * ‖y‖) ^ 2 := by
      rw [hnorm, mul_pow, ← hQ.1.eigenvectorBasis.sum_sq_norm_inner_right y, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h0 : 0 ≤ 1 + γ * hQ.1.eigenvalues j := by
        nlinarith [(hQ.eigenvalues_pos j).le, hγ.le]
      have h1 : 1 + γ * hQ.1.eigenvalues j ≤ 1 + γ * qpLamMax Q := by
        nlinarith [(hbound j).2, hγ.le]
      exact pow_le_pow_left₀ h0 h1 2
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hcoeff (norm_nonneg y))).mp hsq_ub
  exact ⟨h1m_posDef.isUnit, h1m_bounds, h1p_bounds⟩

end Papers.arxiv_2510_27540
