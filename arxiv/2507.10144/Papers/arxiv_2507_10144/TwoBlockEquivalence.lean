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

public import Papers.arxiv_2507_10144.MainTheorem

import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle

/-!
# Subspace Augmentation, Cluster Unification, and Two-Block Tangent Equivalence

Subspace-augmentation monotonicity, exterior/interior-cluster unification,
two-block Vandermonde tangent equivalence (`Section 3.2.2`), and an explicit
`n = 6, b = 2, m = 3, d = 2` interior-cluster non-vacuity witness under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), from Sections 3.1–3.2.2 of Nian Shao, *A structural
bound for cluster robustness of randomized small-block Lanczos* (`arXiv:2507.10144v2`,
`arXiv_new.tex:898, 925-928, 1081-1105`).

## Main declarations

- **Subspace augmentation & exterior/interior unification**: `tan_principalAngles_zero_mono_left`,
  `thm_sb_augment_subspace`, `rmk_sb_exterior_and_interior`.
- **Two-block Vandermonde tangent equivalence (`Section 3.2.2`)**:
  `sec3_twoBlock_van_perp_diag`, `sec3_twoBlock_tan_equiv`.
- **Non-vacuity witness**: `mainTheorem_witness_fin6`.

## Source correspondence

- `arXiv_new.tex`:
  - Section 3.1 (augmentation remark, line 898): `tan_principalAngles_zero_mono_left`,
    `thm_sb_augment_subspace`.
  - Section 3.2 (`\label{rmk:sb}`, lines 925–928): `rmk_sb_exterior_and_interior`.
  - Section 3.2.2 (lines 1081–1105): `sec3_twoBlock_van_perp_diag`, `sec3_twoBlock_tan_equiv`.

## Formalization Notes

- `arXiv_new.tex`, line 1085 writes
  `3b I_b, 4b I_b, ..., m I_b` (with `mb I_b` intended, as on lines 1091 and 1102): for `m = 3`
  only `3b I_b` is present, so `‖van⁻¹‖ ≤ C₁ ‖van_perp * van⁻¹‖` holds for all `m ≥ 3` with an
  `Ω_0`-dependent `C₁` and for `m ≥ 4` with the absolute constant `C₁ = √30` (both proved in
  `sec3_twoBlock_tan_equiv`).
-/

public section

namespace Papers.arxiv_2507_10144

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

/-! ### 4. Augmentation Remark, Exterior/Interior Remark, and Section 3.2.2 Equivalence -/
section RemarksAndTwoBlockEquiv

private lemma l2OpNorm_submatrix_equiv_le' {m n m' n' : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype m'] [Fintype n'] [DecidableEq n']
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (M : Matrix m n ℝ) :
    ‖M.submatrix e₁ e₂‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  let U₁ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e₁.symm
  let U₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e₂.symm
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x' ↦ ?_
  have hT : (((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
      (M.submatrix e₁ e₂)) x' =
      U₁ ((((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap) M)
        (U₂.symm x')) := by
    ext i'
    change (M.submatrix e₁ e₂ *ᵥ x'.ofLp) i' = (M *ᵥ (U₂.symm x').ofLp) (e₁ i')
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e₂ _ _ fun j' ↦ by simp [U₂]
  rw [hT, U₁.norm_map]
  exact ((((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap) M).le_opNorm
    (U₂.symm x')).trans_eq (by rw [U₂.symm.norm_map])

private lemma l2OpNorm_submatrix_equiv' {m n m' n' : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype m'] [Fintype n'] [DecidableEq n']
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (M : Matrix m n ℝ) :
    ‖M.submatrix e₁ e₂‖ = ‖M‖ :=
  le_antisymm (l2OpNorm_submatrix_equiv_le' e₁ e₂ M) <| by
    have hback : (M.submatrix e₁ e₂).submatrix e₁.symm e₂.symm = M := by ext i j; simp
    simpa only [hback] using l2OpNorm_submatrix_equiv_le' e₁.symm e₂.symm (M.submatrix e₁ e₂)

private lemma matrix_mul_inv_rev' {α : Type*} [Fintype α] [DecidableEq α]
    {X Y : Matrix α α ℝ} (hX : IsUnit X) (hY : IsUnit Y) :
    (X * Y)⁻¹ = Y⁻¹ * X⁻¹ :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y,
      Matrix.mul_nonsing_inv Y ((Matrix.isUnit_iff_isUnit_det Y).mp hY), Matrix.one_mul,
      Matrix.mul_nonsing_inv X ((Matrix.isUnit_iff_isUnit_det X).mp hX)]

/-- Monotonicity of `Real.tan (U.principalAngles W 0)` under left subspace inclusion `U₀ ≤ U`. -/
theorem tan_principalAngles_zero_mono_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {U₀ U W : Submodule ℝ E}
    (hU : U₀ ≤ U) (hgap : U.directedProjectionGap W < 1) :
    Real.tan (U₀.principalAngles W 0) ≤ Real.tan (U.principalAngles W 0) := by
  let s₀ : ℝ := U₀.directedProjectionGap W
  let s : ℝ := U.directedProjectionGap W
  have hs₀0 : 0 ≤ s₀ := U₀.directedProjectionGap_nonneg W
  have hs0 : 0 ≤ s := U.directedProjectionGap_nonneg W
  have hle : s₀ ≤ s := (Submodule.directedProjectionGap_le_iff U₀ W hs0).mpr fun u hu ↦
    (Submodule.directedProjectionGap_le_iff U W hs0).mp le_rfl u (hU hu)
  have h1s_pos : 0 < 1 - s ^ 2 := by nlinarith
  have hsqrt_le : Real.sqrt (1 - s ^ 2) ≤ Real.sqrt (1 - s₀ ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  rw [Submodule.principalAngles_apply, Submodule.principalSines_zero, Real.tan_arcsin,
    Submodule.principalAngles_apply, Submodule.principalSines_zero, Real.tan_arcsin]
  exact div_le_div₀ (hs₀0.trans hle) hle (Real.sqrt_pos.mpr h1s_pos) hsqrt_le

/-- **Subspace augmentation (`arXiv_new.tex:898`)**: if `Q₀ = Q.submatrix id f` extracts `r₀`
columns of `Q` (so `range Q₀ ≤ range Q`) under the hypotheses of
`thm_sb_structural_deterministic`, then
`tan (principalAngles (range Q₀) K_d 0) ≤ tan (maxPrincipalAngle (range Q) K_d) ≤ c_Ω · G_d`. -/
theorem thm_sb_augment_subspace {m b n d r₀ : ℕ} (hmb : m * b = n) (hb : 1 ≤ b)
    (hd : 1 ≤ d) (hdm : d < m) (f : Fin r₀ → Fin (d * b))
    {Q : Matrix (Fin n) (Fin (d * b)) ℝ} {Q_perp : Matrix (Fin n) (Fin ((m - d) * b)) ℝ}
    (hQ : Qᵀ * Q = 1) (hQp : Q_perpᵀ * Q_perp = 1) (hQQp : Qᵀ * Q_perp = 0)
    {lam : Fin d → Fin b → ℝ} {lam_perp : Fin (m - d) → Fin b → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A = Matrix.fromCols Q Q_perp *
      Matrix.fromBlocks
        (Matrix.diagonal fun p ↦ lam (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) 0 0
        (Matrix.diagonal fun p ↦
          lam_perp (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) *
      (Matrix.fromCols Q Q_perp)ᵀ)
    {lmin lmax lmin_cl lmax_cl : ℝ}
    (hIcc_perp : ∀ (j : Fin (m - d)) (r : Fin b),
      lam_perp j r ∈ Set.Icc lmin lmax \ Set.Icc lmin_cl lmax_cl)
    {Ω : Matrix (Fin n) (Fin b) ℝ}
    (hΩ_unit : ∀ i : Fin m,
      IsUnit (blockSlice (eigenBasisOfBlockPartition hmb hdm.le Q Q_perp) hmb Ω i))
    (hwp : let U := eigenBasisOfBlockPartition hmb hdm.le Q Q_perp
      let Ω_head : Fin d → Matrix (Fin b) (Fin b) ℝ :=
        fun i ↦ blockSlice U hmb Ω (Fin.castLE hdm.le i)
      let B : Fin d → Matrix (Fin b) (Fin b) ℝ :=
        fun i ↦ (Ω_head i)⁻¹ * Matrix.diagonal (lam i) * Ω_head i
      IsAllCycleChainWellPosed B Ω_head lam) :
    let U := eigenBasisOfBlockPartition hmb hdm.le Q Q_perp
    let B : Fin d → Matrix (Fin b) (Fin b) ℝ := fun i ↦
      (blockSlice U hmb Ω (Fin.castLE hdm.le i))⁻¹ * Matrix.diagonal (lam i) *
        blockSlice U hmb Ω (Fin.castLE hdm.le i)
    let Q₀ : Matrix (Fin n) (Fin r₀) ℝ := Q.submatrix id f
    Real.tan ((LinearMap.range Q₀.toEuclideanLin).principalAngles (blockKrylovSubspace A Ω d) 0) ≤
      Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
        (blockKrylovSubspace A Ω d)) ∧
    Real.tan ((LinearMap.range Q₀.toEuclideanLin).principalAngles (blockKrylovSubspace A Ω d) 0) ≤
      blockConditionFactor U hmb d Ω * clusterPolyGrowth B lmin lmax lmin_cl lmax_cl := by
  let U := eigenBasisOfBlockPartition hmb hdm.le Q Q_perp
  let Ω_head : Fin d → Matrix (Fin b) (Fin b) ℝ :=
    fun i ↦ blockSlice U hmb Ω (Fin.castLE hdm.le i)
  let B : Fin d → Matrix (Fin b) (Fin b) ℝ :=
    fun i ↦ (Ω_head i)⁻¹ * Matrix.diagonal (lam i) * Ω_head i
  let M : Matrix (Fin n) (Fin (d * b)) ℝ :=
    (blockKrylovMatrix A Ω d).submatrix id finProdFinEquiv.symm
  have hΩ_h : ∀ i : Fin d, IsUnit (Ω_head i) := fun i ↦ hΩ_unit (Fin.castLE hdm.le i)
  have hD : IsUnit (blockDiagProd Ω_head) := (isUnit_blockDiagProd_iff Ω_head).mpr hΩ_h
  have hV : IsUnit (blockVandermonde B) :=
    isUnit_blockVandermonde_of_allCycleChainWellPosed (fun _ ↦ rfl) hwp
  have hQM_unit : IsUnit (Qᵀ * M) := by
    rw [transpose_mul_blockKrylovMatrix_submatrix hmb hdm.le hQ hQp hQQp hA Ω hΩ_h,
      Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (hD.mul hV)
  have hsub : LinearMap.range (Q.submatrix id f).toEuclideanLin ≤
      LinearMap.range Q.toEuclideanLin := by
    rintro _ ⟨x, rfl⟩
    refine ⟨WithLp.toLp 2 (fun k : Fin (d * b) ↦ ∑ j : Fin r₀, if f j = k then x.ofLp j else 0),
      ?_⟩
    apply WithLp.ofLp_injective 2
    ext i
    change (Q *ᵥ (fun k ↦ ∑ j : Fin r₀, if f j = k then x.ofLp j else 0)) i =
      (Q.submatrix id f *ᵥ x.ofLp) i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Finset.mul_sum, mul_ite,
      mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hdisj : Disjoint (LinearMap.range Q.toEuclideanLin) (blockKrylovSubspace A Ω d)ᗮ := by
    rw [Submodule.disjoint_def]
    rintro z ⟨x, rfl⟩ hz_orth
    let y : EuclideanSpace ℝ (Fin (d * b)) :=
      (Qᵀ * M)⁻¹.toEuclideanLin x
    have hMy : M.toEuclideanLin y ∈ blockKrylovSubspace A Ω d := by
      rw [← range_blockKrylovMatrix_submatrix_eq_blockKrylovSubspace]
      exact ⟨y, rfl⟩
    have h0 : ⟪M.toEuclideanLin y, Q.toEuclideanLin x⟫_ℝ = 0 := hz_orth _ hMy
    have hinner : ⟪M.toEuclideanLin y, Q.toEuclideanLin x⟫_ℝ = ⟪x, x⟫_ℝ := by
      have hQM_y : Qᵀ.toEuclideanLin (M.toEuclideanLin y) = x := by
        ext i
        have hmul : (Qᵀ * M) *ᵥ ((Qᵀ * M)⁻¹ *ᵥ x.ofLp) = x.ofLp := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
            ((Matrix.isUnit_iff_isUnit_det _).mp hQM_unit), Matrix.one_mulVec]
        simpa [y, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
          Matrix.mul_assoc] using congrFun hmul i
      have hadj : ⟪M.toEuclideanLin y, Q.toEuclideanLin x⟫_ℝ =
          ⟪Qᵀ.toEuclideanLin (M.toEuclideanLin y), x⟫_ℝ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial Q,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
      rw [hadj, hQM_y]
    rw [hinner, inner_self_eq_zero] at h0
    simp [h0]
  have hgap : (LinearMap.range Q.toEuclideanLin).directedProjectionGap
      (blockKrylovSubspace A Ω d) < 1 :=
    (Submodule.directedProjectionGap_lt_one_iff _ _).mpr hdisj
  have hQ_inj : Function.Injective Q.toEuclideanLin := fun x y hxy ↦ by
    have h1 := congrArg Qᵀ.toEuclideanLin hxy
    have hmul : ∀ v : EuclideanSpace ℝ (Fin (d * b)),
        Qᵀ.toEuclideanLin (Q.toEuclideanLin v) = v := fun v ↦ by
      apply WithLp.ofLp_injective 2
      change Qᵀ *ᵥ (Q *ᵥ v.ofLp) = v.ofLp
      rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
    simpa only [hmul] using h1
  have hdim_Q : Module.finrank ℝ (LinearMap.range Q.toEuclideanLin) = d * b := by
    simpa [finrank_euclideanSpace] using LinearMap.finrank_range_of_inj hQ_inj
  have hrs : d * b + (m - d) * b = n := by rw [← Nat.add_mul, Nat.add_sub_cancel' hdm.le, hmb]
  have hdim_K : Module.finrank ℝ (blockKrylovSubspace A Ω d) = d * b := by
    rw [← range_blockKrylovMatrix_submatrix_eq_blockKrylovSubspace]
    exact (tan_maxPrincipalAngle_range_fromCols_inv hrs Q Q_perp hQ hQp hQQp M hQM_unit).1
  have hangle_eq : (LinearMap.range Q.toEuclideanLin).principalAngles
      (blockKrylovSubspace A Ω d) 0 =
      (LinearMap.range Q.toEuclideanLin).maxPrincipalAngle (blockKrylovSubspace A Ω d) :=
    (Submodule.maxPrincipalAngle_eq_principalAngles_zero _ _ (hdim_Q.trans hdim_K.symm)).symm
  have hmono : Real.tan ((LinearMap.range (Q.submatrix id f).toEuclideanLin).principalAngles
      (blockKrylovSubspace A Ω d) 0) ≤
      Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
        (blockKrylovSubspace A Ω d)) := by
    simpa only [hangle_eq] using tan_principalAngles_zero_mono_left hsub hgap
  exact ⟨hmono, hmono.trans
    (thm_sb_structural_deterministic hmb hb hd hdm hQ hQp hQQp hA hIcc_perp hΩ_unit hwp)⟩

/-- **Exterior and interior cluster unification**: both exterior clusters
(`∀ j r, lam_perp j r < lmin_cl`, or `> lmax_cl`) and interior clusters (with exterior
eigenvalues strictly on both sides of `[lmin_cl, lmax_cl]`) satisfy
`thm_sb_structural_deterministic`, and for `2 ≤ d` the growth bound is independent of the gap
between `[lmin_cl, lmax_cl]` and `lam_perp`. -/
theorem rmk_sb_exterior_and_interior {m b n d : ℕ} (hmb : m * b = n) (hb : 1 ≤ b)
    (hd : 1 ≤ d) (hdm : d < m)
    {Q : Matrix (Fin n) (Fin (d * b)) ℝ} {Q_perp : Matrix (Fin n) (Fin ((m - d) * b)) ℝ}
    (hQ : Qᵀ * Q = 1) (hQp : Q_perpᵀ * Q_perp = 1) (hQQp : Qᵀ * Q_perp = 0)
    {lam : Fin d → Fin b → ℝ} {lam_perp : Fin (m - d) → Fin b → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A = Matrix.fromCols Q Q_perp *
      Matrix.fromBlocks
        (Matrix.diagonal fun p ↦ lam (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) 0 0
        (Matrix.diagonal fun p ↦
          lam_perp (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) *
      (Matrix.fromCols Q Q_perp)ᵀ)
    {lmin lmax lmin_cl lmax_cl : ℝ}
    (hIcc_cl : ∀ (i : Fin d) (r : Fin b), lam i r ∈ Set.Icc lmin_cl lmax_cl)
    (hperp_range : ∀ (j : Fin (m - d)) (r : Fin b), lam_perp j r ∈ Set.Icc lmin lmax)
    (hcluster : (∀ j r, lam_perp j r < lmin_cl) ∨ (∀ j r, lmax_cl < lam_perp j r) ∨
      ((∃ j₁ r₁, lam_perp j₁ r₁ < lmin_cl) ∧ (∃ j₂ r₂, lmax_cl < lam_perp j₂ r₂) ∧
        ∀ j r, lam_perp j r < lmin_cl ∨ lmax_cl < lam_perp j r))
    {Ω : Matrix (Fin n) (Fin b) ℝ}
    (hΩ_unit : ∀ i : Fin m,
      IsUnit (blockSlice (eigenBasisOfBlockPartition hmb hdm.le Q Q_perp) hmb Ω i))
    (hwp : let U := eigenBasisOfBlockPartition hmb hdm.le Q Q_perp
      let Ω_head : Fin d → Matrix (Fin b) (Fin b) ℝ :=
        fun i ↦ blockSlice U hmb Ω (Fin.castLE hdm.le i)
      let B : Fin d → Matrix (Fin b) (Fin b) ℝ :=
        fun i ↦ (Ω_head i)⁻¹ * Matrix.diagonal (lam i) * Ω_head i
      IsAllCycleChainWellPosed B Ω_head lam) :
    let U := eigenBasisOfBlockPartition hmb hdm.le Q Q_perp
    let Ω_head : Fin d → Matrix (Fin b) (Fin b) ℝ :=
      fun i ↦ blockSlice U hmb Ω (Fin.castLE hdm.le i)
    let B : Fin d → Matrix (Fin b) (Fin b) ℝ :=
      fun i ↦ (Ω_head i)⁻¹ * Matrix.diagonal (lam i) * Ω_head i
    Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
      (blockKrylovSubspace A Ω d)) ≤
      blockConditionFactor U hmb d Ω * clusterPolyGrowth B lmin lmax lmin_cl lmax_cl ∧
    (2 ≤ d → lmin ≤ lmin_cl ∧ lmax_cl ≤ lmax →
      (∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s) →
      Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
        (blockKrylovSubspace A Ω d)) ≤
        blockConditionFactor U hmb d Ω *
          ((lmax - lmin) / crossBlockGap lam * chiMono lmin_cl lmax_cl B Ω_head lam *
            chiCoef B Ω_head lam) ^ (d - 1)) := by
  have hIcc_perp : ∀ j r, lam_perp j r ∈ Set.Icc lmin lmax \ Set.Icc lmin_cl lmax_cl :=
    fun j r ↦ by
    refine ⟨hperp_range j r, fun hmem ↦ ?_⟩
    rcases hcluster with hL | hR | ⟨_, _, hLR⟩
    · exact absurd (hL j r) (not_lt.mpr hmem.1)
    · exact absurd (hR j r) (not_lt.mpr hmem.2)
    · rcases hLR j r with hlt | hgt
      · exact absurd hlt (not_lt.mpr hmem.1)
      · exact absurd hgt (not_lt.mpr hmem.2)
  have hsb := thm_sb_structural_deterministic hmb hb hd hdm hQ hQp hQQp hA hIcc_perp
    hΩ_unit hwp
  refine ⟨hsb, fun hd2 hspec hdisj ↦ hsb.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (blockConditionFactor_nonneg _ _ _ _)
  exact clusterPolyGrowth_le_chi_div_relgap hd2 hb (fun _ ↦ rfl) hdisj hIcc_cl hspec hwp

/-- **Section 3.2.2 deterministic `van_perp` identity (`arXiv_new.tex:1081–1104`)**: for `d = 2`,
`m ≥ 3`, and `lam_perp j r = (j + 3) * b`, every invertible `Ω_tail j` leaves
`B_perp j = ((j + 3) * b) • 1` independent of `Ω_tail j`, and `van_perp` is deterministic. -/
theorem sec3_twoBlock_van_perp_diag {m b n : ℕ} (hm : 3 ≤ m) (hmb : m * b = n)
    {Q : Matrix (Fin n) (Fin (2 * b)) ℝ} {Q_perp : Matrix (Fin n) (Fin ((m - 2) * b)) ℝ}
    {Ω : Matrix (Fin n) (Fin b) ℝ}
    (hΩ_tail : ∀ j : Fin (m - 2),
      IsUnit (blockSlice (eigenBasisOfBlockPartition hmb (by omega : 2 ≤ m) Q Q_perp) hmb Ω
        ⟨2 + j.1, by omega⟩)) :
    let U := eigenBasisOfBlockPartition hmb (by omega : 2 ≤ m) Q Q_perp
    let Ω_tail : Fin (m - 2) → Matrix (Fin b) (Fin b) ℝ :=
      fun j ↦ blockSlice U hmb Ω ⟨2 + j.1, by omega⟩
    let lam_perp : Fin (m - 2) → Fin b → ℝ := fun j _ ↦ (((j.1 + 3 : ℕ) * b : ℕ) : ℝ)
    let B_perp : Fin (m - 2) → Matrix (Fin b) (Fin b) ℝ :=
      fun j ↦ (Ω_tail j)⁻¹ * Matrix.diagonal (lam_perp j) * Ω_tail j
    (∀ j : Fin (m - 2), B_perp j = (((j.1 + 3 : ℕ) * b : ℕ) : ℝ) •
      (1 : Matrix (Fin b) (Fin b) ℝ)) ∧
    blockVandermondeRect (d := 2) B_perp =
      blockVandermondeRect (d := 2)
        (fun j : Fin (m - 2) ↦ (((j.1 + 3 : ℕ) * b : ℕ) : ℝ) •
          (1 : Matrix (Fin b) (Fin b) ℝ)) := by
  have hB : ∀ j : Fin (m - 2),
      (blockSlice (eigenBasisOfBlockPartition hmb (by omega : 2 ≤ m) Q Q_perp) hmb Ω
        ⟨2 + j.1, by omega⟩)⁻¹ *
        Matrix.diagonal (fun _ : Fin b ↦ (((j.1 + 3 : ℕ) * b : ℕ) : ℝ)) *
        blockSlice (eigenBasisOfBlockPartition hmb (by omega : 2 ≤ m) Q Q_perp) hmb Ω
          ⟨2 + j.1, by omega⟩ =
      (((j.1 + 3 : ℕ) * b : ℕ) : ℝ) • (1 : Matrix (Fin b) (Fin b) ℝ) := fun j ↦ by
    have hdiag : Matrix.diagonal (fun _ : Fin b ↦ (((j.1 + 3 : ℕ) * b : ℕ) : ℝ)) =
        (((j.1 + 3 : ℕ) * b : ℕ) : ℝ) • (1 : Matrix (Fin b) (Fin b) ℝ) := by
      ext r s; simp [Matrix.diagonal_apply, Matrix.one_apply]
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hΩ_tail j)
    rw [hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hdet]
  exact ⟨hB, by congr 1; funext j; exact hB j⟩

private lemma l2OpNorm_sec3_van_perp_le {m b : ℕ} (hm : 3 ≤ m)
    (B_perp : Fin (m - 2) → Matrix (Fin b) (Fin b) ℝ)
    (hB : ∀ j : Fin (m - 2), B_perp j = (((j.1 + 3 : ℕ) * b : ℕ) : ℝ) •
      (1 : Matrix (Fin b) (Fin b) ℝ)) :
    ‖blockVandermondeRect (d := 2) B_perp‖ ≤
      Real.sqrt (((m - 2 : ℕ) : ℝ) * (1 + ((m : ℝ) * b) ^ 2)) := by
  let Vp := blockVandermondeRect (d := 2) B_perp
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound (Matrix.toEuclideanRectCLM Vp)
    (Real.sqrt_nonneg _) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hrow (j : Fin (m - 2)) (r : Fin b) :
      ((Vp *ᵥ x.ofLp) (j, r)) ^ 2 =
        (x.ofLp (0, r) + (((j.1 + 3 : ℕ) * b : ℕ) : ℝ) * x.ofLp (1, r)) ^ 2 := by
    dsimp only [Vp]
    simp [blockVandermondeRect_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, hB j, Matrix.one_apply]
  have hcs (j : Fin (m - 2)) (r : Fin b) :
      (x.ofLp (0, r) + (((j.1 + 3 : ℕ) * b : ℕ) : ℝ) * x.ofLp (1, r)) ^ 2 ≤
        (1 + ((m : ℝ) * b) ^ 2) * (x.ofLp (0, r) ^ 2 + x.ofLp (1, r) ^ 2) := by
    let c : ℝ := (((j.1 + 3 : ℕ) * b : ℕ) : ℝ)
    have hc_le : c ≤ (m : ℝ) * b := by
      have hj : (j.1 + 3) * b ≤ m * b := Nat.mul_le_mul_right b (by omega)
      calc c = (((j.1 + 3) * b : ℕ) : ℝ) := rfl
        _ ≤ ((m * b : ℕ) : ℝ) := by exact_mod_cast hj
        _ = (m : ℝ) * b := Nat.cast_mul m b
    have hcs1 : (x.ofLp (0, r) + c * x.ofLp (1, r)) ^ 2 ≤
        (1 + c ^ 2) * (x.ofLp (0, r) ^ 2 + x.ofLp (1, r) ^ 2) := by
      have hsq : 0 ≤ (c * x.ofLp (0, r) - x.ofLp (1, r)) ^ 2 := sq_nonneg _
      linarith
    have hc2 : c ^ 2 ≤ ((m : ℝ) * b) ^ 2 := by nlinarith [show (0 : ℝ) ≤ c by positivity]
    exact hcs1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hsum_j (j : Fin (m - 2)) :
      ∑ r : Fin b, ‖(Matrix.toEuclideanRectCLM Vp x).ofLp (j, r)‖ ^ 2 ≤
        (1 + ((m : ℝ) * b) ^ 2) * ‖x‖ ^ 2 := by
    calc ∑ r : Fin b, ‖(Matrix.toEuclideanRectCLM Vp x).ofLp (j, r)‖ ^ 2
        = ∑ r : Fin b, ((Vp *ᵥ x.ofLp) (j, r)) ^ 2 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_; simp [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ r : Fin b, (1 + ((m : ℝ) * b) ^ 2) * (x.ofLp (0, r) ^ 2 + x.ofLp (1, r) ^ 2) :=
          Finset.sum_le_sum fun r _ ↦ by rw [hrow j r]; exact hcs j r
      _ = (1 + ((m : ℝ) * b) ^ 2) * ‖x‖ ^ 2 := by
          rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
            Fin.sum_univ_two]
          simp [Finset.sum_add_distrib, Real.norm_eq_abs, sq_abs]
  calc ∑ j : Fin (m - 2), ∑ r : Fin b, ‖(Matrix.toEuclideanRectCLM Vp x).ofLp (j, r)‖ ^ 2
      ≤ ∑ _j : Fin (m - 2), (1 + ((m : ℝ) * b) ^ 2) * ‖x‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hsum_j j
    _ = ((m - 2 : ℕ) : ℝ) * (1 + ((m : ℝ) * b) ^ 2) * ‖x‖ ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma l2OpNorm_inv_le_of_ge_four {m b : ℕ} (hm4 : 4 ≤ m) (hb : 1 ≤ b)
    {B : Fin 2 → Matrix (Fin b) (Fin b) ℝ} (hV : IsUnit (blockVandermonde B))
    (B_perp : Fin (m - 2) → Matrix (Fin b) (Fin b) ℝ)
    (hB : ∀ j : Fin (m - 2), B_perp j = (((j.1 + 3 : ℕ) * b : ℕ) : ℝ) •
      (1 : Matrix (Fin b) (Fin b) ℝ)) :
    ‖(blockVandermonde B)⁻¹‖ ≤
      Real.sqrt 30 * ‖blockVandermondeRect (d := 2) B_perp * (blockVandermonde B)⁻¹‖ := by
  let V := blockVandermonde B
  let Vp := blockVandermondeRect (d := 2) B_perp
  have _hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound (Matrix.toEuclideanRectCLM V⁻¹)
    (by positivity) fun y ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  let w : EuclideanSpace ℝ (Fin 2 × Fin b) := Matrix.toEuclideanRectCLM V⁻¹ y
  let z : EuclideanSpace ℝ (Fin (m - 2) × Fin b) := Matrix.toEuclideanRectCLM (Vp * V⁻¹) y
  have hz_eq : z.ofLp = Vp *ᵥ w.ofLp := by
    change (Vp * V⁻¹) *ᵥ y.ofLp = Vp *ᵥ (V⁻¹ *ᵥ y.ofLp)
    rw [Matrix.mulVec_mulVec]
  have hz_row (j : Fin (m - 2)) (r : Fin b) :
      z.ofLp (j, r) = w.ofLp (0, r) + (((j.1 + 3 : ℕ) * b : ℕ) : ℝ) * w.ofLp (1, r) := by
    rw [hz_eq]
    dsimp only [Vp]
    simp [blockVandermondeRect_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, hB j, Matrix.one_apply]
  let j0 : Fin (m - 2) := ⟨0, by omega⟩
  let j1 : Fin (m - 2) := ⟨1, by omega⟩
  have hquad (r : Fin b) :
      w.ofLp (0, r) ^ 2 + w.ofLp (1, r) ^ 2 ≤
        30 * (z.ofLp (j0, r) ^ 2 + z.ofLp (j1, r) ^ 2) := by
    have h0 := hz_row j0 r
    have h1 := hz_row j1 r
    dsimp only [j0, j1] at h0 h1
    push_cast at h0 h1
    have hw1 : (b : ℝ) * w.ofLp (1, r) = z.ofLp (j1, r) - z.ofLp (j0, r) := by linarith
    have hw0 : w.ofLp (0, r) = 4 * z.ofLp (j0, r) - 3 * z.ofLp (j1, r) := by linarith
    have hb_sq : w.ofLp (1, r) ^ 2 ≤ ((b : ℝ) * w.ofLp (1, r)) ^ 2 := by
      rw [mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hb1)
    have hsq0 : (4 * z.ofLp (j0, r) - 3 * z.ofLp (j1, r)) ^ 2 ≤
        25 * (z.ofLp (j0, r) ^ 2 + z.ofLp (j1, r) ^ 2) := by
      nlinarith [sq_nonneg (3 * z.ofLp (j0, r) + 4 * z.ofLp (j1, r))]
    have hsq1 : (z.ofLp (j1, r) - z.ofLp (j0, r)) ^ 2 ≤
        2 * (z.ofLp (j0, r) ^ 2 + z.ofLp (j1, r) ^ 2) := by
      nlinarith [sq_nonneg (z.ofLp (j0, r) + z.ofLp (j1, r))]
    have hz_nn : 0 ≤ z.ofLp (j0, r) ^ 2 + z.ofLp (j1, r) ^ 2 := by positivity
    rw [hw0]
    rw [hw1] at hb_sq
    linarith
  have hnorm_w_sq : ‖w‖ ^ 2 ≤ 30 * ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two,
      ← Finset.sum_add_distrib]
    have hsum_w : ∑ r : Fin b, (‖w.ofLp (0, r)‖ ^ 2 + ‖w.ofLp (1, r)‖ ^ 2) ≤
        30 * ∑ r : Fin b, (z.ofLp (j0, r) ^ 2 + z.ofLp (j1, r) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      simpa only [Real.norm_eq_abs, sq_abs] using hquad r
    have hz_sub : ∑ r : Fin b, (z.ofLp (j0, r) ^ 2 + z.ofLp (j1, r) ^ 2) ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_add_distrib]
      have hj01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
      have hsub := Finset.sum_le_univ_sum_of_nonneg (s := {j0, j1})
        (f := fun j : Fin (m - 2) ↦ ∑ r : Fin b, ‖z.ofLp (j, r)‖ ^ 2)
        (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [Finset.sum_pair hj01] at hsub
      simpa [Real.norm_eq_abs, sq_abs] using hsub
    exact hsum_w.trans (mul_le_mul_of_nonneg_left hz_sub (by norm_num))
  have hz_le : ‖z‖ ≤ ‖Vp * V⁻¹‖ * ‖y‖ := by
    simpa [z, Matrix.l2_opNorm_def] using (Matrix.toEuclideanRectCLM (Vp * V⁻¹)).le_opNorm y
  have hz_sq : ‖z‖ ^ 2 ≤ (‖Vp * V⁻¹‖ * ‖y‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hz_le
  calc ‖w‖ ^ 2 ≤ 30 * ‖z‖ ^ 2 := hnorm_w_sq
    _ ≤ 30 * (‖Vp * V⁻¹‖ * ‖y‖) ^ 2 := mul_le_mul_of_nonneg_left hz_sq (by norm_num)
    _ = ((Real.sqrt 30 * ‖Vp * V⁻¹‖) * ‖y‖) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      ring

private lemma l2OpNorm_inv_le_of_ge_three {m b : ℕ} (hm : 3 ≤ m) (hb : 1 ≤ b)
    {Ω₀ : Matrix (Fin b) (Fin b) ℝ} (hΩ₀ : IsUnit Ω₀)
    {B : Fin 2 → Matrix (Fin b) (Fin b) ℝ}
    (hB0 : B 0 = Ω₀⁻¹ * Matrix.diagonal (fun r : Fin b ↦ ((r.1 + 1 : ℕ) : ℝ)) * Ω₀)
    (hV : IsUnit (blockVandermonde B))
    (B_perp : Fin (m - 2) → Matrix (Fin b) (Fin b) ℝ)
    (hB_perp : ∀ j : Fin (m - 2), B_perp j = (((j.1 + 3 : ℕ) * b : ℕ) : ℝ) •
      (1 : Matrix (Fin b) (Fin b) ℝ)) :
    let VpVinv := blockVandermondeRect (d := 2) B_perp * (blockVandermonde B)⁻¹
    let cond₀ : ℝ := ‖Ω₀⁻¹‖ * ‖Ω₀‖
    ‖(blockVandermonde B)⁻¹‖ ≤
      Real.sqrt (((3 + Real.sqrt 5) / 2) *
        (2 + ((b : ℝ) ^ 2 * cond₀ ^ 2 + 1) * (cond₀ / (2 * b)) ^ 2)) * ‖VpVinv‖ := by
  let V := blockVandermonde B
  let Vp := blockVandermondeRect (d := 2) B_perp
  let cond₀ : ℝ := ‖Ω₀⁻¹‖ * ‖Ω₀‖
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hV_two : IsUnit (blockVandermondeTwo (B 0) (B 1)) := by
    have heq : V = (blockVandermondeTwo (B 0) (B 1)).submatrix (finTwoProdEquiv b)
        (finTwoProdEquiv b) :=
      (blockVandermonde_finTwo_eq_blockVandermondeTwoProd B).trans
        (blockVandermondeTwoProd_eq_submatrix (B 0) (B 1))
    have hV' : IsUnit V := hV
    rw [heq, Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self] at hV'
    exact (Matrix.isUnit_iff_isUnit_det (blockVandermondeTwo (B 0) (B 1))).mpr hV'
  have hsub : IsUnit (B 0 - B 1) := by
    let L : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ := Matrix.fromBlocks 1 0 (-1) 1
    have hmul : L * blockVandermondeTwo (B 0) (B 1) =
        Matrix.fromBlocks 1 (B 0) 0 (B 1 - B 0) := by
      have hBV : blockVandermondeTwo (B 0) (B 1) = Matrix.fromBlocks 1 (B 0) 1 (B 1) := rfl
      rw [hBV]
      simp [L, Matrix.fromBlocks_multiply, sub_eq_neg_add]
    have hdet_eq : (blockVandermondeTwo (B 0) (B 1)).det = (B 1 - B 0).det := by
      have hLdet : L.det = 1 := by simp [L]
      have h := congrArg Matrix.det hmul
      rw [Matrix.det_mul, hLdet, one_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
        one_mul] at h
      exact h
    have hB10 : IsUnit (B 1 - B 0) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (hdet_eq ▸ (Matrix.isUnit_iff_isUnit_det _).mp hV_two)
    simpa [neg_sub] using hB10.neg
  have hsub10 : IsUnit (B 1 - B 0) := by simpa [neg_sub] using hsub.neg
  have hdet10 : IsUnit (B 1 - B 0).det := (Matrix.isUnit_iff_isUnit_det _).mp hsub10
  let Y : Matrix (Fin b) (Fin b) ℝ := (B 1 - B 0)⁻¹
  have hY_norm : ‖(B 0 - B 1)⁻¹‖ = ‖Y‖ := by
    have hinv : (B 0 - B 1)⁻¹ = -Y := Matrix.inv_eq_right_inv <| by
      rw [← neg_sub (B 1) (B 0), Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        Matrix.mul_nonsing_inv _ hdet10]
    rw [hinv, norm_neg]
  have h1_le_norm : 1 ≤ 2 * ‖Vp * V⁻¹‖ ^ 2 := by
    let e₀ : EuclideanSpace ℝ (Fin b) := PiLp.single 2 ⟨0, hb⟩ (1 : ℝ)
    let x : EuclideanSpace ℝ (Fin 2 × Fin b) :=
      WithLp.toLp 2 fun p : Fin 2 × Fin b ↦ if p.1 = 0 then e₀.ofLp p.2 else 0
    let y : EuclideanSpace ℝ (Fin 2 × Fin b) := Matrix.toEuclideanRectCLM V x
    have hy_eq (p : Fin 2 × Fin b) : y.ofLp p = e₀.ofLp p.2 := by
      change (V *ᵥ x.ofLp) p = e₀.ofLp p.2
      dsimp only [V, x]
      simp [blockVandermonde_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Matrix.one_apply]
    have he0 : ∑ r : Fin b, e₀.ofLp r ^ 2 = 1 := by
      have h1 : ‖e₀‖ ^ 2 = 1 := by simp [e₀, PiLp.norm_single]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa only [Real.norm_eq_abs, sq_abs] using h1
    have hy_norm : ‖y‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [hy_eq, Real.norm_eq_abs, sq_abs]
      linarith [he0]
    have hVpy : Matrix.toEuclideanRectCLM (Vp * V⁻¹) y = Matrix.toEuclideanRectCLM Vp x := by
      apply WithLp.ofLp_injective 2
      change (Vp * V⁻¹) *ᵥ (V *ᵥ x.ofLp) = Vp *ᵥ x.ofLp
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul V ((Matrix.isUnit_iff_isUnit_det V).mp hV), Matrix.mul_one]
    have hj0_coord (r : Fin b) :
        (Matrix.toEuclideanRectCLM Vp x).ofLp (⟨0, by omega⟩, r) = e₀.ofLp r := by
      change (Vp *ᵥ x.ofLp) (⟨0, by omega⟩, r) = e₀.ofLp r
      dsimp only [Vp, x]
      simp [blockVandermondeRect_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Matrix.one_apply]
    have hVpx_ge : 1 ≤ ‖Matrix.toEuclideanRectCLM Vp x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine le_trans ?_ (Finset.single_le_sum (f := fun j : Fin (m - 2) ↦
        ∑ r : Fin b, ‖(Matrix.toEuclideanRectCLM Vp x).ofLp (j, r)‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ⟨0, by omega⟩))
      simp only [hj0_coord, Real.norm_eq_abs, sq_abs]
      linarith [he0]
    have hnorm_bound : ‖Matrix.toEuclideanRectCLM (Vp * V⁻¹) y‖ ^ 2 ≤
        ‖Vp * V⁻¹‖ ^ 2 * ‖y‖ ^ 2 := by
      rw [← mul_pow]
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ?_
      simpa [Matrix.l2_opNorm_def] using (Matrix.toEuclideanRectCLM (Vp * V⁻¹)).le_opNorm y
    rw [hVpy] at hnorm_bound
    rw [hy_norm] at hnorm_bound
    linarith
  let M_lin : Matrix (Fin b) (Fin b) ℝ := ((3 * b : ℕ) : ℝ) • 1 - B 0
  have hM_eq_conj :
      M_lin = Ω₀⁻¹ * Matrix.diagonal (fun r : Fin b ↦ (3 * b : ℝ) - (r.1 + 1)) * Ω₀ := by
    have h1 : ((3 * b : ℕ) : ℝ) • (1 : Matrix (Fin b) (Fin b) ℝ) =
        Ω₀⁻¹ * Matrix.diagonal (fun _ : Fin b ↦ (3 * b : ℝ)) * Ω₀ := by
      have hdet := (Matrix.isUnit_iff_isUnit_det Ω₀).mp hΩ₀
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.nonsing_inv_mul Ω₀ hdet]; norm_cast
    rw [show M_lin = ((3 * b : ℕ) : ℝ) • 1 - B 0 from rfl, h1, hB0]
    simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.diagonal_sub]
    congr 2; ext r s; simp
  let invD : Matrix (Fin b) (Fin b) ℝ :=
    Matrix.diagonal fun r : Fin b ↦ ((3 * b : ℝ) - (r.1 + 1))⁻¹
  have hpos_r (r : Fin b) : (2 * b : ℝ) ≤ (3 * b : ℝ) - (r.1 + 1) := by
    have hr : (r.1 + 1 : ℝ) ≤ b := by exact_mod_cast Nat.succ_le_of_lt r.isLt
    linarith
  have hdiag_inv : Matrix.diagonal (fun r : Fin b ↦ (3 * b : ℝ) - (r.1 + 1)) * invD = 1 := by
    dsimp only [invD]
    rw [Matrix.diagonal_mul_diagonal]
    ext r s
    by_cases hrs : r = s
    · subst hrs
      have hne : (3 * b : ℝ) - (r.1 + 1) ≠ 0 := by linarith [hpos_r r, hb_pos]
      simp [mul_inv_cancel₀ hne]
    · simp [hrs]
  have hM_mul_inv : M_lin * (Ω₀⁻¹ * invD * Ω₀) = 1 := by
    have hdet := (Matrix.isUnit_iff_isUnit_det Ω₀).mp hΩ₀
    rw [hM_eq_conj]
    calc (Ω₀⁻¹ * Matrix.diagonal (fun r ↦ (3 * b : ℝ) - (r.1 + 1)) * Ω₀) * (Ω₀⁻¹ * invD * Ω₀)
        = Ω₀⁻¹ * Matrix.diagonal (fun r ↦ (3 * b : ℝ) - (r.1 + 1)) * (Ω₀ * Ω₀⁻¹) * invD * Ω₀ := by
          simp only [Matrix.mul_assoc]
      _ = Ω₀⁻¹ * (Matrix.diagonal (fun r ↦ (3 * b : ℝ) - (r.1 + 1)) * invD) * Ω₀ := by
          rw [Matrix.mul_nonsing_inv Ω₀ hdet, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hdiag_inv, Matrix.mul_one, Matrix.nonsing_inv_mul Ω₀ hdet]
  have hM_unit : IsUnit M_lin :=
    (Matrix.isUnit_iff_isUnit_det M_lin).mpr
      (IsUnit.of_mul_eq_one (Ω₀⁻¹ * invD * Ω₀).det
        (by rw [← Matrix.det_mul, hM_mul_inv, Matrix.det_one]))
  have hM_inv_eq : M_lin⁻¹ = Ω₀⁻¹ * invD * Ω₀ := Matrix.inv_eq_right_inv hM_mul_inv
  have hM_inv_norm : ‖M_lin⁻¹‖ ≤ cond₀ / (2 * b) := by
    have hinvD_norm : ‖invD‖ ≤ (2 * b : ℝ)⁻¹ := by
      rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
      intro r
      rw [Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hpos_r r, hb_pos])]
      exact inv_anti₀ (by positivity) (hpos_r r)
    calc ‖M_lin⁻¹‖ = ‖Ω₀⁻¹ * invD * Ω₀‖ := by rw [hM_inv_eq]
      _ ≤ ‖Ω₀⁻¹ * invD‖ * ‖Ω₀‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Ω₀⁻¹‖ * ‖invD‖) * ‖Ω₀‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (‖Ω₀⁻¹‖ * (2 * b : ℝ)⁻¹) * ‖Ω₀‖ := by gcongr
      _ = cond₀ / (2 * b) := by dsimp only [cond₀]; ring
  have hM_mul_Y : M_lin * Y =
      (Vp * V⁻¹).submatrix (fun r : Fin b ↦ (⟨0, by omega⟩, r)) (fun c : Fin b ↦ (1, c)) := by
    have hVinv : V⁻¹ = ((blockVandermondeTwo (B 0) (B 1))⁻¹).submatrix
        (finTwoProdEquiv b) (finTwoProdEquiv b) := by
      have heq : V = (blockVandermondeTwo (B 0) (B 1)).submatrix (finTwoProdEquiv b)
          (finTwoProdEquiv b) :=
        (blockVandermonde_finTwo_eq_blockVandermondeTwoProd B).trans
          (blockVandermondeTwoProd_eq_submatrix (B 0) (B 1))
      rw [heq, Matrix.inv_submatrix_equiv]
    have hUL : (blockVandermondeTwo (B 0) (B 1))⁻¹ =
        Matrix.fromBlocks (1 + B 0 * Y) (-B 0 * Y) (-Y) Y := by
      rw [(isUnit_blockVandermondeTwo_of_isUnit_sub hsub).2, Matrix.fromBlocks_multiply]
      simp [Y, sub_eq_add_neg]
    ext r c
    dsimp only [Vp, M_lin]
    simp [blockVandermondeRect_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, hVinv, hUL, hB_perp ⟨0, by omega⟩, sub_mul,
      Matrix.one_apply]
    ring
  have hMY_norm : ‖M_lin * Y‖ ≤ ‖Vp * V⁻¹‖ := by
    rw [hM_mul_Y, Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    let x_ext : EuclideanSpace ℝ (Fin 2 × Fin b) :=
      WithLp.toLp 2 fun p : Fin 2 × Fin b ↦ if p.1 = 1 then x.ofLp p.2 else 0
    have hx_norm : ‖x_ext‖ = ‖x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      dsimp only [x_ext]
      simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hsub_le : ‖Matrix.toEuclideanRectCLM ((Vp * V⁻¹).submatrix
        (fun r : Fin b ↦ (⟨0, by omega⟩, r)) (fun c : Fin b ↦ (1, c))) x‖ ^ 2 ≤
        ‖Matrix.toEuclideanRectCLM (Vp * V⁻¹) x_ext‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun j : Fin (m - 2) ↦
          ∑ r : Fin b, ‖(Matrix.toEuclideanRectCLM (Vp * V⁻¹) x_ext).ofLp (j, r)‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ⟨0, by omega⟩))
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 2
      change ((Vp * V⁻¹).submatrix (fun r : Fin b ↦ (⟨0, by omega⟩, r))
        (fun c : Fin b ↦ (1, c)) *ᵥ x.ofLp) r = ((Vp * V⁻¹) *ᵥ x_ext.ofLp) (⟨0, by omega⟩, r)
      dsimp only [x_ext]
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    calc ‖Matrix.toEuclideanRectCLM ((Vp * V⁻¹).submatrix
            (fun r : Fin b ↦ (⟨0, by omega⟩, r)) (fun c : Fin b ↦ (1, c))) x‖
        ≤ ‖Matrix.toEuclideanRectCLM (Vp * V⁻¹) x_ext‖ :=
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsub_le
      _ ≤ ‖Vp * V⁻¹‖ * ‖x_ext‖ := by
          simpa [Matrix.l2_opNorm_def] using
            (Matrix.toEuclideanRectCLM (Vp * V⁻¹)).le_opNorm x_ext
      _ = ‖Vp * V⁻¹‖ * ‖x‖ := by rw [hx_norm]
  have hY_le : ‖(B 0 - B 1)⁻¹‖ ≤ (cond₀ / (2 * b)) * ‖Vp * V⁻¹‖ := by
    have hY_eq : Y = M_lin⁻¹ * (M_lin * Y) := by
      rw [← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul M_lin ((Matrix.isUnit_iff_isUnit_det M_lin).mp hM_unit),
        Matrix.one_mul]
    rw [hY_norm, hY_eq]
    exact (Matrix.l2_opNorm_mul M_lin⁻¹ (M_lin * Y)).trans
      (mul_le_mul hM_inv_norm hMY_norm (norm_nonneg _) (by positivity))
  have hB0_norm : ‖B 0‖ ≤ (b : ℝ) * cond₀ := by
    have hdiag_norm : ‖Matrix.diagonal (fun r : Fin b ↦ ((r.1 + 1 : ℕ) : ℝ))‖ ≤ b := by
      rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg b)]
      intro r
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact_mod_cast Nat.succ_le_of_lt r.isLt
    rw [hB0]
    calc ‖Ω₀⁻¹ * Matrix.diagonal (fun r : Fin b ↦ ((r.1 + 1 : ℕ) : ℝ)) * Ω₀‖
        ≤ ‖Ω₀⁻¹ * Matrix.diagonal (fun r : Fin b ↦ ((r.1 + 1 : ℕ) : ℝ))‖ * ‖Ω₀‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Ω₀⁻¹‖ * ‖Matrix.diagonal (fun r : Fin b ↦ ((r.1 + 1 : ℕ) : ℝ))‖) * ‖Ω₀‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (‖Ω₀⁻¹‖ * b) * ‖Ω₀‖ := by gcongr
      _ = (b : ℝ) * cond₀ := by dsimp only [cond₀]; ring
  have hV_sq := (sq_l2OpNorm_inv_blockVandermondeTwoProd_bounds hsub).2
  rw [← blockVandermonde_finTwo_eq_blockVandermondeTwoProd] at hV_sq
  have hB0_sq : ‖B 0‖ ^ 2 ≤ ((b : ℝ) * cond₀) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hB0_norm
  have hY_sq : ‖(B 0 - B 1)⁻¹‖ ^ 2 ≤ (cond₀ / (2 * b)) ^ 2 * ‖Vp * V⁻¹‖ ^ 2 := by
    have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hY_le
    simpa only [mul_pow] using h
  have hV_final : ‖V⁻¹‖ ^ 2 ≤
      (((3 + Real.sqrt 5) / 2) * (2 + ((b : ℝ) ^ 2 * cond₀ ^ 2 + 1) * (cond₀ / (2 * b)) ^ 2)) *
        ‖Vp * V⁻¹‖ ^ 2 := by
    have h35 : 0 ≤ (3 + Real.sqrt 5) / 2 := by positivity
    calc ‖V⁻¹‖ ^ 2
        ≤ ((3 + Real.sqrt 5) / 2) * (1 + (‖B 0‖ ^ 2 + 1) * ‖(B 0 - B 1)⁻¹‖ ^ 2) := hV_sq
      _ ≤ ((3 + Real.sqrt 5) / 2) * (2 * ‖Vp * V⁻¹‖ ^ 2 +
            (((b : ℝ) * cond₀) ^ 2 + 1) * ((cond₀ / (2 * b)) ^ 2 * ‖Vp * V⁻¹‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add h1_le_norm ?_) h35
          exact mul_le_mul (add_le_add hB0_sq le_rfl) hY_sq (sq_nonneg _) (by positivity)
      _ = (((3 + Real.sqrt 5) / 2) * (2 + ((b : ℝ) ^ 2 * cond₀ ^ 2 + 1) *
            (cond₀ / (2 * b)) ^ 2)) * ‖Vp * V⁻¹‖ ^ 2 := by ring
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact hV_final

/-- **Section 3.2.2 equivalence (`arXiv_new.tex:1081–1105`)**: for `d = 2`, `m ≥ 3`, and
`A = \mathrm{diag}\{1,\dots,2b, 3b I_b, \dots, mb I_b\}`, under invertibility of `Ω_i` and `van`,
(1) `‖van_perp * van⁻¹‖` is upper-bounded by `C₂(m, b) * ‖van⁻¹‖` and lower-bounded for all
`m ≥ 3` (with an `Ω₀`-dependent constant, and with the absolute constant `√30` when `4 ≤ m`),
and (2) `tan ∠(\mathrm{range}(Q), \mathcal{K}_2(A, \Omega))` is two-sidedly equivalent to
`‖van_perp * van⁻¹‖` via the condition factors of `D` and `D_perp`. -/
theorem sec3_twoBlock_tan_equiv {m b n : ℕ} (hm : 3 ≤ m) (hb : 1 ≤ b) (hmb : m * b = n)
    {Q : Matrix (Fin n) (Fin (2 * b)) ℝ} {Q_perp : Matrix (Fin n) (Fin ((m - 2) * b)) ℝ}
    (hQ : Qᵀ * Q = 1) (hQp : Q_perpᵀ * Q_perp = 1) (hQQp : Qᵀ * Q_perp = 0)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : let lam : Fin 2 → Fin b → ℝ := fun i r ↦ ((i.1 * b + r.1 + 1 : ℕ) : ℝ)
      let lam_perp : Fin (m - 2) → Fin b → ℝ := fun j _ ↦ (((j.1 + 3 : ℕ) * b : ℕ) : ℝ)
      A = Matrix.fromCols Q Q_perp *
        Matrix.fromBlocks
          (Matrix.diagonal fun p ↦ lam (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) 0 0
          (Matrix.diagonal fun p ↦
            lam_perp (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) *
        (Matrix.fromCols Q Q_perp)ᵀ)
    {Ω : Matrix (Fin n) (Fin b) ℝ}
    (hΩ_unit : ∀ i : Fin m,
      IsUnit (blockSlice (eigenBasisOfBlockPartition hmb (Nat.le_trans (by decide : 2 ≤ 3) hm)
        Q Q_perp) hmb Ω i))
    (hV : let U := eigenBasisOfBlockPartition hmb (Nat.le_trans (by decide : 2 ≤ 3) hm) Q Q_perp
      let Ω_head : Fin 2 → Matrix (Fin b) (Fin b) ℝ :=
        fun i ↦ blockSlice U hmb Ω (Fin.castLE (Nat.le_trans (by decide : 2 ≤ 3) hm) i)
      let lam : Fin 2 → Fin b → ℝ := fun i r ↦ ((i.1 * b + r.1 + 1 : ℕ) : ℝ)
      let B : Fin 2 → Matrix (Fin b) (Fin b) ℝ :=
        fun i ↦ (Ω_head i)⁻¹ * Matrix.diagonal (lam i) * Ω_head i
      IsUnit (blockVandermonde B)) :
    let U := eigenBasisOfBlockPartition hmb (Nat.le_trans (by decide : 2 ≤ 3) hm) Q Q_perp
    let Ω_head : Fin 2 → Matrix (Fin b) (Fin b) ℝ :=
      fun i ↦ blockSlice U hmb Ω (Fin.castLE (Nat.le_trans (by decide : 2 ≤ 3) hm) i)
    let Ω_tail : Fin (m - 2) → Matrix (Fin b) (Fin b) ℝ :=
      fun j ↦ blockSlice U hmb Ω ⟨2 + j.1, by omega⟩
    let lam : Fin 2 → Fin b → ℝ := fun i r ↦ ((i.1 * b + r.1 + 1 : ℕ) : ℝ)
    let lam_perp : Fin (m - 2) → Fin b → ℝ := fun j _ ↦ (((j.1 + 3 : ℕ) * b : ℕ) : ℝ)
    let B : Fin 2 → Matrix (Fin b) (Fin b) ℝ :=
      fun i ↦ (Ω_head i)⁻¹ * Matrix.diagonal (lam i) * Ω_head i
    let B_perp : Fin (m - 2) → Matrix (Fin b) (Fin b) ℝ :=
      fun j ↦ (Ω_tail j)⁻¹ * Matrix.diagonal (lam_perp j) * Ω_tail j
    let van := blockVandermonde B
    let van_perp := blockVandermondeRect (d := 2) B_perp
    let cond₀ := ‖(Ω_head 0)⁻¹‖ * ‖Ω_head 0‖
    ‖van_perp * van⁻¹‖ ≤
      Real.sqrt (((m - 2 : ℕ) : ℝ) * (1 + ((m : ℝ) * b) ^ 2)) * ‖van⁻¹‖ ∧
    ‖van⁻¹‖ ≤ Real.sqrt (((3 + Real.sqrt 5) / 2) *
      (2 + ((b : ℝ) ^ 2 * cond₀ ^ 2 + 1) * (cond₀ / (2 * b)) ^ 2)) * ‖van_perp * van⁻¹‖ ∧
    (4 ≤ m → ‖van⁻¹‖ ≤ Real.sqrt 30 * ‖van_perp * van⁻¹‖) ∧
    Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
        (blockKrylovSubspace A Ω 2)) ≤
      (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j ↦ ‖Ω_tail j‖) *
        (Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ fun i ↦ ‖(Ω_head i)⁻¹‖) *
        ‖van_perp * van⁻¹‖ ∧
    ‖van_perp * van⁻¹‖ ≤
      (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j ↦ ‖(Ω_tail j)⁻¹‖) *
        (Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ fun i ↦ ‖Ω_head i‖) *
        Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
          (blockKrylovSubspace A Ω 2)) := by
  dsimp only at hA hV ⊢
  let h2m : 2 ≤ m := Nat.le_trans (by decide : 2 ≤ 3) hm
  let U := eigenBasisOfBlockPartition hmb h2m Q Q_perp
  let Ω_head : Fin 2 → Matrix (Fin b) (Fin b) ℝ :=
    fun i ↦ blockSlice U hmb Ω (Fin.castLE h2m i)
  let Ω_tail : Fin (m - 2) → Matrix (Fin b) (Fin b) ℝ :=
    fun j ↦ blockSlice U hmb Ω ⟨2 + j.1, by omega⟩
  let lam : Fin 2 → Fin b → ℝ := fun i r ↦ ((i.1 * b + r.1 + 1 : ℕ) : ℝ)
  let lam_perp : Fin (m - 2) → Fin b → ℝ := fun j _ ↦ (((j.1 + 3 : ℕ) * b : ℕ) : ℝ)
  let B : Fin 2 → Matrix (Fin b) (Fin b) ℝ :=
    fun i ↦ (Ω_head i)⁻¹ * Matrix.diagonal (lam i) * Ω_head i
  let B_perp : Fin (m - 2) → Matrix (Fin b) (Fin b) ℝ :=
    fun j ↦ (Ω_tail j)⁻¹ * Matrix.diagonal (lam_perp j) * Ω_tail j
  let van := blockVandermonde B
  let van_perp := blockVandermondeRect (d := 2) B_perp
  let cond₀ := ‖(Ω_head 0)⁻¹‖ * ‖Ω_head 0‖
  have hΩ_h : ∀ i : Fin 2, IsUnit (Ω_head i) := fun i ↦ hΩ_unit (Fin.castLE h2m i)
  have hΩ_t : ∀ j : Fin (m - 2), IsUnit (Ω_tail j) := fun j ↦ hΩ_unit ⟨2 + j.1, by omega⟩
  have hB_perp : ∀ j : Fin (m - 2), B_perp j = (((j.1 + 3 : ℕ) * b : ℕ) : ℝ) •
      (1 : Matrix (Fin b) (Fin b) ℝ) := fun j ↦ by
    dsimp only [B_perp, lam_perp]
    have hdiag : Matrix.diagonal (fun _ : Fin b ↦ (((j.1 + 3 : ℕ) * b : ℕ) : ℝ)) =
        (((j.1 + 3 : ℕ) * b : ℕ) : ℝ) • (1 : Matrix (Fin b) (Fin b) ℝ) := by
      ext r s; simp [Matrix.diagonal_apply, Matrix.one_apply]
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hΩ_t j)
    rw [hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hdet]
  have hup : ‖van_perp * van⁻¹‖ ≤
      Real.sqrt (((m - 2 : ℕ) : ℝ) * (1 + ((m : ℝ) * b) ^ 2)) * ‖van⁻¹‖ :=
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (l2OpNorm_sec3_van_perp_le hm B_perp hB_perp) (norm_nonneg _))
  have hB0_eq : B 0 =
      (Ω_head 0)⁻¹ * Matrix.diagonal (fun r : Fin b ↦ ((r.1 + 1 : ℕ) : ℝ)) * Ω_head 0 := by
    dsimp only [B, lam]
    congr 2
    ext r s
    simp
  have hlo3 : ‖van⁻¹‖ ≤
      Real.sqrt (((3 + Real.sqrt 5) / 2) *
        (2 + ((b : ℝ) ^ 2 * cond₀ ^ 2 + 1) * (cond₀ / (2 * b)) ^ 2)) *
        ‖van_perp * van⁻¹‖ :=
    l2OpNorm_inv_le_of_ge_three hm hb (hΩ_h 0) hB0_eq hV B_perp hB_perp
  have hlo4 : 4 ≤ m → ‖van⁻¹‖ ≤ Real.sqrt 30 * ‖van_perp * van⁻¹‖ :=
    fun hm4 ↦ l2OpNorm_inv_le_of_ge_four hm4 hb hV B_perp hB_perp
  have hD : IsUnit (blockDiagProd Ω_head) := (isUnit_blockDiagProd_iff Ω_head).mpr hΩ_h
  have hDt : IsUnit (blockDiagProd Ω_tail) := (isUnit_blockDiagProd_iff Ω_tail).mpr hΩ_t
  let M : Matrix (Fin n) (Fin (2 * b)) ℝ :=
    (blockKrylovMatrix A Ω 2).submatrix id finProdFinEquiv.symm
  have hQM : Qᵀ * M = (blockDiagProd Ω_head * blockVandermonde B).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm :=
    transpose_mul_blockKrylovMatrix_submatrix (lam := lam) (lam_perp := lam_perp)
      hmb h2m hQ hQp hQQp hA Ω hΩ_h
  have hQpM : Q_perpᵀ * M = (blockDiagProd Ω_tail * van_perp).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm := by
    have h0 := transpose_perp_mul_blockKrylovMatrix_submatrix (d := 2) (lam := lam)
      (lam_perp := lam_perp) hmb h2m hQ hQp hQQp hA Ω
      (fun j ↦ hΩ_unit ⟨2 + j.1, by omega⟩)
    dsimp only at h0
    have hΩt_eq : (fun j : Fin (m - 2) ↦
        blockSlice (eigenBasisOfBlockPartition hmb h2m Q Q_perp) hmb Ω ⟨2 + j.1, by omega⟩) =
        Ω_tail :=
      funext fun j ↦ congrArg (blockSlice U hmb Ω) (Fin.ext rfl)
    simpa only [hΩt_eq] using h0
  have hQM_unit : IsUnit (Qᵀ * M) := by
    rw [hQM, Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (hD.mul hV)
  have hrs : 2 * b + (m - 2) * b = n := by rw [← Nat.add_mul, Nat.add_sub_cancel' h2m, hmb]
  have htan : Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
      (blockKrylovSubspace A Ω 2)) = ‖(Q_perpᵀ * M) * (Qᵀ * M)⁻¹‖ := by
    have h0 := (tan_maxPrincipalAngle_range_fromCols_inv hrs Q Q_perp hQ hQp hQQp M hQM_unit).2
    rw [← h0]
    congr 2
    exact (range_blockKrylovMatrix_submatrix_eq_blockKrylovSubspace A Ω).symm
  have hprod_eq : (Q_perpᵀ * M) * (Qᵀ * M)⁻¹ =
      (blockDiagProd Ω_tail * (van_perp * van⁻¹) *
        (blockDiagProd Ω_head)⁻¹).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
    rw [hQpM, hQM, Matrix.inv_submatrix_equiv, matrix_mul_inv_rev' hD hV,
      Matrix.submatrix_mul_equiv]
    congr 1; dsimp only [van, B, Ω_head, U, lam]; simp only [Matrix.mul_assoc]
  have htan_norm : Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
      (blockKrylovSubspace A Ω 2)) =
      ‖blockDiagProd Ω_tail * (van_perp * van⁻¹) * (blockDiagProd Ω_head)⁻¹‖ := by
    rw [htan, hprod_eq, l2OpNorm_submatrix_equiv']
  have hvan_eq : van_perp * van⁻¹ =
      (blockDiagProd Ω_tail)⁻¹ *
        (blockDiagProd Ω_tail * (van_perp * van⁻¹) * (blockDiagProd Ω_head)⁻¹) *
          blockDiagProd Ω_head := by
    have hDt_det := (Matrix.isUnit_iff_isUnit_det _).mp hDt
    have hD_det := (Matrix.isUnit_iff_isUnit_det _).mp hD
    calc van_perp * van⁻¹
        = ((blockDiagProd Ω_tail)⁻¹ * blockDiagProd Ω_tail) * (van_perp * van⁻¹) *
            ((blockDiagProd Ω_head)⁻¹ * blockDiagProd Ω_head) := by
          rw [Matrix.nonsing_inv_mul _ hDt_det, Matrix.one_mul,
            Matrix.nonsing_inv_mul _ hD_det, Matrix.mul_one]
      _ = (blockDiagProd Ω_tail)⁻¹ *
            (blockDiagProd Ω_tail * (van_perp * van⁻¹) * (blockDiagProd Ω_head)⁻¹) *
            blockDiagProd Ω_head := by
          simp only [Matrix.mul_assoc]
  have htan_le : Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
      (blockKrylovSubspace A Ω 2)) ≤
      (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j ↦ ‖Ω_tail j‖) *
        (Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ fun i ↦ ‖(Ω_head i)⁻¹‖) *
        ‖van_perp * van⁻¹‖ := by
    rw [htan_norm]
    calc ‖blockDiagProd Ω_tail * (van_perp * van⁻¹) * (blockDiagProd Ω_head)⁻¹‖
        ≤ ‖blockDiagProd Ω_tail * (van_perp * van⁻¹)‖ * ‖(blockDiagProd Ω_head)⁻¹‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ (‖blockDiagProd Ω_tail‖ * ‖van_perp * van⁻¹‖) * ‖(blockDiagProd Ω_head)⁻¹‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ((Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j ↦ ‖Ω_tail j‖) *
            ‖van_perp * van⁻¹‖) *
            (Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ fun i ↦ ‖(Ω_head i)⁻¹‖) := by
          have h1 := l2OpNorm_blockDiagProd_le (by omega : 1 ≤ m - 2) Ω_tail
          have h2 : ‖(blockDiagProd Ω_head)⁻¹‖ ≤ Finset.univ.sup'
              ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ fun i : Fin 2 ↦ ‖(Ω_head i)⁻¹‖ := by
            rw [inv_blockDiagProd hΩ_h]
            exact l2OpNorm_blockDiagProd_le (by decide : 1 ≤ 2) (fun i ↦ (Ω_head i)⁻¹)
          exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2 (norm_nonneg _)
            (mul_nonneg ((norm_nonneg _).trans (Finset.le_sup' (fun j ↦ ‖Ω_tail j‖)
              (Finset.mem_univ ⟨0, by omega⟩))) (norm_nonneg _))
      _ = (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j ↦ ‖Ω_tail j‖) *
            (Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ fun i ↦ ‖(Ω_head i)⁻¹‖) *
            ‖van_perp * van⁻¹‖ := mul_right_comm _ _ _
  have hvan_le : ‖van_perp * van⁻¹‖ ≤
      (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j ↦ ‖(Ω_tail j)⁻¹‖) *
        (Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ fun i ↦ ‖Ω_head i‖) *
        Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
          (blockKrylovSubspace A Ω 2)) := by
    conv_lhs => rw [hvan_eq]
    rw [htan_norm]
    calc ‖(blockDiagProd Ω_tail)⁻¹ *
            (blockDiagProd Ω_tail * (van_perp * van⁻¹) * (blockDiagProd Ω_head)⁻¹) *
            blockDiagProd Ω_head‖
        ≤ ‖(blockDiagProd Ω_tail)⁻¹ *
            (blockDiagProd Ω_tail * (van_perp * van⁻¹) * (blockDiagProd Ω_head)⁻¹)‖ *
            ‖blockDiagProd Ω_head‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(blockDiagProd Ω_tail)⁻¹‖ *
            ‖blockDiagProd Ω_tail * (van_perp * van⁻¹) * (blockDiagProd Ω_head)⁻¹‖) *
            ‖blockDiagProd Ω_head‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ((Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j ↦ ‖(Ω_tail j)⁻¹‖) *
            ‖blockDiagProd Ω_tail * (van_perp * van⁻¹) * (blockDiagProd Ω_head)⁻¹‖) *
            (Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ fun i ↦ ‖Ω_head i‖) := by
          have h1 : ‖(blockDiagProd Ω_tail)⁻¹‖ ≤ Finset.univ.sup'
              ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j : Fin (m - 2) ↦ ‖(Ω_tail j)⁻¹‖ := by
            rw [inv_blockDiagProd hΩ_t]
            exact l2OpNorm_blockDiagProd_le (by omega : 1 ≤ m - 2) (fun j ↦ (Ω_tail j)⁻¹)
          have h2 := l2OpNorm_blockDiagProd_le (by decide : 1 ≤ 2) Ω_head
          exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2 (norm_nonneg _)
            (mul_nonneg ((norm_nonneg _).trans (Finset.le_sup' (fun j ↦ ‖(Ω_tail j)⁻¹‖)
              (Finset.mem_univ ⟨0, by omega⟩))) (norm_nonneg _))
      _ = (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j ↦ ‖(Ω_tail j)⁻¹‖) *
            (Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ fun i ↦ ‖Ω_head i‖) *
            ‖blockDiagProd Ω_tail * (van_perp * van⁻¹) * (blockDiagProd Ω_head)⁻¹‖ :=
          mul_right_comm _ _ _
  exact ⟨hup, hlo3, hlo4, htan_le, hvan_le⟩

end RemarksAndTwoBlockEquiv

/-! ### 5. Non-Vacuity Interior-Cluster Witness (`n = 6, b = 2, m = 3, d = 2`) -/
section NonVacuityWitness

private def witnessQ : Matrix (Fin 6) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

private def witnessQp : Matrix (Fin 6) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 4 + j.1 then 1 else 0

private def witnessOmega : Matrix (Fin 6) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    (![![(1 : ℝ), 1], ![0, 1], ![1, 0], ![1, 1], ![1, 2], ![0, 1]] : Fin 6 → Fin 2 → ℝ) i j

/-- Explicit `n = 6, b = 2, m = 3, d = 2` interior-cluster non-vacuity witness:
`lam = ![![1, 2], ![3, 4]]` inside `[1, 4]` and exterior eigenvalues `lam_perp = ![![0, 5]]`
outside `[1, 4]` on `[0, 5]`, with non-diagonal invertible `[Ω₀, Ω₁, Ω₂]`, verifying all
hypotheses of `thm_sb_structural_deterministic` and strict positivity
`0 < tan ∠ ≤ c_Ω · G_2`. -/
theorem mainTheorem_witness_fin6 :
    ∃ (Q : Matrix (Fin 6) (Fin 4) ℝ) (Q_perp : Matrix (Fin 6) (Fin 2) ℝ)
      (A : Matrix (Fin 6) (Fin 6) ℝ) (Ω : Matrix (Fin 6) (Fin 2) ℝ)
      (lam : Fin 2 → Fin 2 → ℝ) (lam_perp : Fin 1 → Fin 2 → ℝ),
      let U := eigenBasisOfBlockPartition (show 3 * 2 = 6 by rfl) (by decide : 2 ≤ 3) Q Q_perp
      let Ω_head : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
        fun i ↦ blockSlice U (show 3 * 2 = 6 by rfl) Ω (Fin.castLE (by decide : 2 ≤ 3) i)
      let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
        fun i ↦ (Ω_head i)⁻¹ * Matrix.diagonal (lam i) * Ω_head i
      Qᵀ * Q = 1 ∧ Q_perpᵀ * Q_perp = 1 ∧ Qᵀ * Q_perp = 0 ∧
      A = Matrix.fromCols Q Q_perp *
        Matrix.fromBlocks
          (Matrix.diagonal fun p ↦ lam (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
          0 0
          (Matrix.diagonal fun p ↦
            lam_perp (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) *
        (Matrix.fromCols Q Q_perp)ᵀ ∧
      (∀ i r, lam i r ∈ Set.Icc (1 : ℝ) 4) ∧
      (∀ j r, lam_perp j r ∈ Set.Icc (0 : ℝ) 5 \ Set.Icc (1 : ℝ) 4) ∧
      (∃ j₁ r₁, lam_perp j₁ r₁ < 1) ∧ (∃ j₂ r₂, 4 < lam_perp j₂ r₂) ∧
      (∀ i : Fin 3, IsUnit (blockSlice U (show 3 * 2 = 6 by rfl) Ω i)) ∧
      (∃ i : Fin 3, blockSlice U (show 3 * 2 = 6 by rfl) Ω i ≠
        Matrix.diagonal (Matrix.diag (blockSlice U (show 3 * 2 = 6 by rfl) Ω i))) ∧
      IsAllCycleChainWellPosed B Ω_head lam ∧ IsUnit (blockVandermonde B) ∧
      0 < Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
        (blockKrylovSubspace A Ω 2)) ∧
      Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
        (blockKrylovSubspace A Ω 2)) ≤
        blockConditionFactor U (show 3 * 2 = 6 by rfl) 2 Ω *
          clusterPolyGrowth B 0 5 1 4 := by
  let Q := witnessQ
  let Q_perp := witnessQp
  let Ω := witnessOmega
  let lam : Fin 2 → Fin 2 → ℝ := ![![1, 2], ![3, 4]]
  let lam_perp : Fin 1 → Fin 2 → ℝ := ![![0, 5]]
  let A : Matrix (Fin 6) (Fin 6) ℝ := Matrix.fromCols Q Q_perp *
    Matrix.fromBlocks
      (Matrix.diagonal fun p ↦ lam (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) 0 0
      (Matrix.diagonal fun p ↦ lam_perp (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) *
    (Matrix.fromCols Q Q_perp)ᵀ
  have hQ : Qᵀ * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, witnessQ, Matrix.mul_apply, Fin.sum_univ_six]
  have hQp : Q_perpᵀ * Q_perp = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q_perp, witnessQp, Matrix.mul_apply, Fin.sum_univ_six]
  have hQQp : Qᵀ * Q_perp = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, witnessQ, Q_perp, witnessQp, Matrix.mul_apply, Fin.sum_univ_six]
  let hmb6 : 3 * 2 = 6 := rfl
  let U := eigenBasisOfBlockPartition hmb6 (by decide : 2 ≤ 3) Q Q_perp
  let Ω_head : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun i ↦ blockSlice U hmb6 Ω (Fin.castLE (by decide : 2 ≤ 3) i)
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun i ↦ (Ω_head i)⁻¹ * Matrix.diagonal (lam i) * Ω_head i
  have hs0 : blockSlice U hmb6 Ω 0 = Matrix.of ![![1, 1], ![0, 1]] := by
    ext r s
    change blockSlice U hmb6 Ω (Fin.castLE (by decide : 2 ≤ 3) 0) r s = _
    rw [blockSlice_eigenBasisOfBlockPartition_head]
    fin_cases r <;> fin_cases s <;>
      simp [Q, witnessQ, Ω, witnessOmega, Matrix.mul_apply, Fin.sum_univ_six, finProdFinEquiv]
  have hs1 : blockSlice U hmb6 Ω 1 = Matrix.of ![![1, 0], ![1, 1]] := by
    ext r s
    change blockSlice U hmb6 Ω (Fin.castLE (by decide : 2 ≤ 3) 1) r s = _
    rw [blockSlice_eigenBasisOfBlockPartition_head]
    fin_cases r <;> fin_cases s <;>
      simp [Q, witnessQ, Ω, witnessOmega, Matrix.mul_apply, Fin.sum_univ_six, finProdFinEquiv]
  have hs2 : blockSlice U hmb6 Ω 2 = Matrix.of ![![1, 2], ![0, 1]] := by
    ext r s
    change blockSlice U hmb6 Ω ⟨2 + (0 : Fin 1).1, by omega⟩ r s = _
    rw [blockSlice_eigenBasisOfBlockPartition_tail]
    fin_cases r <;> fin_cases s <;>
      simp [Q_perp, witnessQp, Ω, witnessOmega, Matrix.mul_apply, Fin.sum_univ_six, finProdFinEquiv]
  have hΩ_unit : ∀ i : Fin 3, IsUnit (blockSlice U hmb6 Ω i) := fun i ↦ by
    fin_cases i <;> rw [Matrix.isUnit_iff_isUnit_det] <;>
      simp [hs0, hs1, hs2, Matrix.det_fin_two]
  have hΩ_nondiag : ∃ i : Fin 3, blockSlice U hmb6 Ω i ≠
      Matrix.diagonal (Matrix.diag (blockSlice U hmb6 Ω i)) := by
    refine ⟨0, fun heq ↦ ?_⟩
    have h01 := congrFun (congrFun heq 0) 1
    rw [hs0] at h01
    norm_num [Matrix.diagonal, Matrix.diag] at h01
  have hΩ0_inv : (Ω_head 0)⁻¹ = Matrix.of ![![1, -1], ![0, 1]] := Matrix.inv_eq_right_inv <| by
    change blockSlice U hmb6 Ω 0 * _ = 1; rw [hs0]; ext r s; fin_cases r <;> fin_cases s <;> simp
  have hΩ1_inv : (Ω_head 1)⁻¹ = Matrix.of ![![1, 0], ![-1, 1]] := Matrix.inv_eq_right_inv <| by
    change blockSlice U hmb6 Ω 1 * _ = 1; rw [hs1]; ext r s; fin_cases r <;> fin_cases s <;> simp
  have hB0 : B 0 = Matrix.of ![![1, -1], ![0, 2]] := by
    dsimp only [B]; rw [hΩ0_inv]; change _ * _ * blockSlice U hmb6 Ω 0 = _; rw [hs0]
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [lam, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two,
        Matrix.of_apply]; norm_num
  have hB1 : B 1 = Matrix.of ![![3, 0], ![1, 4]] := by
    dsimp only [B]; rw [hΩ1_inv]; change _ * _ * blockSlice U hmb6 Ω 1 = _; rw [hs1]
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [lam, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two,
        Matrix.of_apply]; norm_num
  have hB01 : IsUnit (B 0 - B 1) := by
    rw [hB0, hB1, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
    norm_num
  have hB10 : IsUnit (B 1 - B 0) := by simpa [neg_sub] using hB01.neg
  have hwp : IsAllCycleChainWellPosed B Ω_head lam := by
    rw [isAllCycleChainWellPosed_iff]
    intro k
    refine (isChainWellPosed_iff _ _ _).mpr
      ⟨fun i ↦ hΩ_unit (Fin.castLE (by decide : 2 ≤ 3) (cycleToFront k i)), fun i ↦ ?_⟩
    fin_cases i
    · dsimp only
      rw [chainSolventFactor_def]
      change IsUnit (chainInner (B ∘ cycleToFront k) (Ω_head ∘ cycleToFront k)
        (lam ∘ cycleToFront k) 0 1)
      rw [chainInner_succ _ _ _ 0 (by decide), chainInner_zero, Matrix.mul_one, Matrix.one_mul]
      have hlast : chainSolventFactor (B ∘ cycleToFront k) (Ω_head ∘ cycleToFront k)
          (lam ∘ cycleToFront k) 1 = 1 :=
        chainSolventFactor_last (by decide : 1 ≤ 2)
          (B ∘ cycleToFront k) (Ω_head ∘ cycleToFront k) (lam ∘ cycleToFront k)
      have hBH1 : chainBHat (B ∘ cycleToFront k) (Ω_head ∘ cycleToFront k)
          (lam ∘ cycleToFront k) 1 = B (cycleToFront k 1) := by
        have hm := chainSolventFactor_mul_chainBHat (B := B ∘ cycleToFront k)
          (Ω := Ω_head ∘ cycleToFront k) (lam := lam ∘ cycleToFront k) (i := 1) rfl
          (hΩ_unit (Fin.castLE (by decide : 2 ≤ 3) (cycleToFront k 1)))
          (hlast.symm ▸ isUnit_one)
        rw [hlast, Matrix.one_mul, Matrix.mul_one] at hm
        exact hm
      rw [show (⟨2 - 1 - 0, by omega⟩ : Fin 2) = 1 from rfl, hBH1]
      change IsUnit (B (cycleToFront k ⟨0, k.pos⟩) - B (cycleToFront k ⟨1, by decide⟩))
      fin_cases k
      · rw [cycleToFront_apply_zero, cycleToFront_apply_of_gt _ _ (by decide)]
        exact hB01
      · rw [cycleToFront_apply_zero, cycleToFront_apply_of_le _ _ (by decide) (by decide)]
        exact hB10
    · exact (chainSolventFactor_last (by decide : 1 ≤ 2)
        (B ∘ cycleToFront k) (Ω_head ∘ cycleToFront k) (lam ∘ cycleToFront k)).symm ▸ isUnit_one
  have hV : IsUnit (blockVandermonde B) :=
    isUnit_blockVandermonde_of_allCycleChainWellPosed (fun _ ↦ rfl) hwp
  have hIcc_cl : ∀ i r, lam i r ∈ Set.Icc (1 : ℝ) 4 := fun i r ↦ by
    fin_cases i <;> fin_cases r <;> simp [lam] <;> norm_num
  have hIcc_perp : ∀ j r, lam_perp j r ∈ Set.Icc (0 : ℝ) 5 \ Set.Icc (1 : ℝ) 4 := fun j r ↦ by
    fin_cases j; fin_cases r <;> simp [lam_perp]; norm_num
  have hsb := thm_sb_structural_deterministic hmb6 (by decide) (by decide)
    (by decide) hQ hQp hQQp (rfl : A = _) hIcc_perp hΩ_unit hwp
  have htan_pos : 0 < Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
      (blockKrylovSubspace A Ω 2)) := by
    let M : Matrix (Fin 6) (Fin (2 * 2)) ℝ :=
      (blockKrylovMatrix A Ω 2).submatrix id finProdFinEquiv.symm
    let Ω_tail : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun j ↦ blockSlice U hmb6 Ω ⟨2 + j.1, by omega⟩
    let B_perp : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun j ↦ (Ω_tail j)⁻¹ * Matrix.diagonal (lam_perp j) * Ω_tail j
    have hΩ_h : ∀ i : Fin 2, IsUnit (Ω_head i) := fun i ↦ hΩ_unit (Fin.castLE (by decide) i)
    have hΩ_t : ∀ j : Fin 1, IsUnit (Ω_tail j) := fun j ↦ hΩ_unit ⟨2 + j.1, by omega⟩
    have hQM : Qᵀ * M = (blockDiagProd Ω_head * blockVandermonde B).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm :=
      transpose_mul_blockKrylovMatrix_submatrix (lam := lam) (lam_perp := lam_perp)
        hmb6 (by decide) hQ hQp hQQp rfl Ω hΩ_h
    have hQpM : Q_perpᵀ * M =
        (blockDiagProd Ω_tail * blockVandermondeRect (d := 2) B_perp).submatrix
          finProdFinEquiv.symm finProdFinEquiv.symm :=
      transpose_perp_mul_blockKrylovMatrix_submatrix (d := 2) (lam := lam) (lam_perp := lam_perp)
        hmb6 (by decide) hQ hQp hQQp rfl Ω hΩ_t
    have hQM_unit : IsUnit (Qᵀ * M) := by
      rw [hQM, Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]
      exact (Matrix.isUnit_iff_isUnit_det _).mp
        (((isUnit_blockDiagProd_iff Ω_head).mpr hΩ_h).mul hV)
    have htan : Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
        (blockKrylovSubspace A Ω 2)) = ‖(Q_perpᵀ * M) * (Qᵀ * M)⁻¹‖ := by
      have h0 := (tan_maxPrincipalAngle_range_fromCols_inv (by decide : 2 * 2 + 1 * 2 = 6)
        Q Q_perp hQ hQp hQQp M hQM_unit).2
      rw [← h0]
      congr 2
      exact (range_blockKrylovMatrix_submatrix_eq_blockKrylovSubspace A Ω).symm
    rw [htan, norm_pos_iff]
    intro h0
    have hQpM0 : Q_perpᵀ * M = 0 := by
      calc Q_perpᵀ * M = ((Q_perpᵀ * M) * (Qᵀ * M)⁻¹) * (Qᵀ * M) := by
            rw [Matrix.mul_assoc,
              Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hQM_unit),
              Matrix.mul_one]
        _ = 0 := by rw [h0, Matrix.zero_mul]
    rw [hQpM] at hQpM0
    have hprod0 : blockDiagProd Ω_tail * blockVandermondeRect (d := 2) B_perp = 0 := by
      ext p q
      simpa using congrFun (congrFun hQpM0 (finProdFinEquiv p)) (finProdFinEquiv q)
    have hDt : IsUnit (blockDiagProd Ω_tail) := (isUnit_blockDiagProd_iff _).mpr hΩ_t
    have hrect0 : blockVandermondeRect (d := 2) B_perp = 0 := by
      calc blockVandermondeRect (d := 2) B_perp
          = (blockDiagProd Ω_tail)⁻¹ *
              (blockDiagProd Ω_tail * blockVandermondeRect (d := 2) B_perp) := by
            rw [← Matrix.mul_assoc,
              Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hDt),
              Matrix.one_mul]
        _ = 0 := by rw [hprod0, Matrix.mul_zero]
    have hentry := congrFun (congrFun hrect0 (0, 0)) (0, 0)
    simp [blockVandermondeRect_apply] at hentry
  exact ⟨Q, Q_perp, A, Ω, lam, lam_perp, hQ, hQp, hQQp, rfl, hIcc_cl, hIcc_perp,
    ⟨0, 0, by simp [lam_perp]⟩, ⟨0, 1, by simp [lam_perp]; norm_num⟩, hΩ_unit, hΩ_nondiag, hwp,
    hV, htan_pos, hsb⟩

end NonVacuityWitness

end Papers.arxiv_2507_10144
