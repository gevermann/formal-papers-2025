module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Octave Mestoudjian, Pablo Arrighi, "A
   self-contained proof of the Artin-Wedderburn theorem in the case of finite-dimensional Von
   Neumann algebras", arXiv:2507.08856, https://arxiv.org/abs/2507.08856. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08856.MaximalProjectors

/-!
# Cross-Corner Polar Relations and Equal-Rank Corner Projections

Formalization (in Lean with standard axioms) of the cross-corner polar relation
`M^* M = r Q_j` and `M M^* = r Q_i` for `M = Q_i A Q_j` (`r ≥ 0`), together with the
equality of traces and corner subspace dimensions when all cross-corners `Q_i B Q_j` are nonzero.

## Main declarations

* `Papers.arxiv_2507_08856.cross_corner_adjoint_mul_eq_real`,
  `Papers.arxiv_2507_08856.cross_corner_adjoint_mul_eq`: corrected cross-corner proportionality
  `M^* M = r Q_j` and `M M^* = r Q_i` with `0 ≤ r` and `0 < r ↔ M ≠ 0`.
* `Papers.arxiv_2507_08856.sympropto_swapped_counterexample`: counterexample on `ℂ²` (`B = ⊤`,
  diagonal rank-one projections `P₀`, `P₁`) refuting the swapped order `M^* M = λ P_i` and
  `M M^* = λ P_j`.
* `Papers.arxiv_2507_08856.trace_starProjection_eq_finrank_cornerSubspace`: trace of a star
  projection equals the complex dimension of its fixed-point subspace.
* `Papers.arxiv_2507_08856.trace_proj_eq_of_cross_corner_ne_zero`,
  `Papers.arxiv_2507_08856.finrank_cornerSubspace_eq`,
  `Papers.arxiv_2507_08856.finrank_cornerSubspace_pos`,
  `Papers.arxiv_2507_08856.exists_equal_finrank_corners`: equality and positivity of traces and
  corner dimensions across a connected block.

## Source correspondence

* Source file: `AW.tex` (`arXiv:2507.08856`, lines 204–220).
* Cross-corner proportionality (`\textsc{Third}` and Eq. (5), lines 204–210):
  `cross_corner_adjoint_mul_eq_real`, `cross_corner_adjoint_mul_eq`.
* Equal traces and ranks (`\textsc{Fourth}` and Eq. (6), lines 213–220):
  `trace_starProjection_eq_finrank_cornerSubspace`, `trace_proj_eq_of_cross_corner_ne_zero`,
  `finrank_cornerSubspace_eq`, `finrank_cornerSubspace_pos`, `exists_equal_finrank_corners`.

## Formalization notes

* At lines 207–210 of `AW.tex` (`arXiv:2507.08856`), the
  cross-corner proportionality formula writes `M^\dagger M = \lambda P_i \wedge M M^\dagger =
  \lambda P_j` for `M = P_i A P_j` instead of `M^\dagger M = \lambda P_j \wedge M M^\dagger =
  \lambda P_i`, and line 210 deduces `\lambda = \mu` from `\lambda^2 P_i = \mu \lambda P_i`
  without separating the case `M = 0` (`\lambda = 0`). The formalization proves the corrected
  order (`r Q_j` and `r Q_i`) with `M = 0` handled explicitly, and refutes the swapped order on
  `EuclideanSpace ℂ (Fin 2)` in `sympropto_swapped_counterexample`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2507_08856

section CrossCornerProportionality

/-- For a maximal orthogonal projector family `Q` in a finite-dimensional von Neumann algebra `B`,
any cross-corner `M = Q i * A * Q j` with `A ∈ B` satisfies `star M * M = r • Q j` and
`M * star M = r • Q i` for a real scalar `r ≥ 0`, with `0 < r ↔ M ≠ 0`. -/
theorem cross_corner_adjoint_mul_eq_real {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
    {B : VonNeumannAlgebra K} {p : ℕ} {Q : Fin p → (K →L[ℂ] K)}
    (hQ : IsMaximalOrthogonalProjFamily B Q) (i j : Fin p) {A : K →L[ℂ] K} (hA : A ∈ B) :
    let M := Q i * A * Q j
    ∃ r : ℝ, 0 ≤ r ∧ star M * M = (r : ℂ) • Q j ∧ M * star M = (r : ℂ) • Q i ∧
      (0 < r ↔ M ≠ 0) := by
  intro M
  by_cases hM : M = 0
  · refine ⟨0, le_rfl, ?_, ?_, ?_⟩
    · simp [hM]
    · simp [hM]
    · simp [hM]
  · have hQi : IsStarProjection (Q i) := hQ.isOrthogonalProjFamily.isStarProjection i
    have hQj : IsStarProjection (Q j) := hQ.isOrthogonalProjFamily.isStarProjection j
    have hQi_idem : Q i * Q i = Q i := hQi.isIdempotentElem.eq
    have hQj_idem : Q j * Q j = Q j := hQj.isIdempotentElem.eq
    have hQi_star : star (Q i) = Q i := hQi.isSelfAdjoint.star_eq
    have hQj_star : star (Q j) = Q j := hQj.isSelfAdjoint.star_eq
    have hM_mem : M ∈ B :=
      mul_mem (mul_mem (hQ.isOrthogonalProjFamily.mem i) hA) (hQ.isOrthogonalProjFamily.mem j)
    have hSM_mem : star M * M ∈ B := mul_mem (star_mem hM_mem) hM_mem
    have hMS_mem : M * star M ∈ B := mul_mem hM_mem (star_mem hM_mem)
    have hQiM : Q i * M = M := by
      simp only [M, ← mul_assoc, hQi_idem]
    have hMQj : M * Q j = M := by
      simp only [M, mul_assoc, hQj_idem]
    have hstarM : star M = Q j * star A * Q i := by
      simp only [M, star_mul, hQi_star, hQj_star, mul_assoc]
    have hQjSM : Q j * star M = star M := by
      simp only [hstarM, ← mul_assoc, hQj_idem]
    have hSMQi : star M * Q i = star M := by
      simp only [hstarM, mul_assoc, hQi_idem]
    have hSM_supp : Q j * (star M * M) * Q j = star M * M := by
      calc Q j * (star M * M) * Q j = (Q j * star M) * (M * Q j) := by simp only [mul_assoc]
        _ = star M * M := by rw [hQjSM, hMQj]
    have hMS_supp : Q i * (M * star M) * Q i = M * star M := by
      calc Q i * (M * star M) * Q i = (Q i * M) * (star M * Q i) := by simp only [mul_assoc]
        _ = M * star M := by rw [hQiM, hSMQi]
    obtain ⟨c, hc⟩ := hQ.corner_eq_scalars j hSM_mem
    obtain ⟨d, hd⟩ := hQ.corner_eq_scalars i hMS_mem
    have hSM_eq : star M * M = c • Q j := hSM_supp.symm.trans hc
    have hMS_eq : M * star M = d • Q i := hMS_supp.symm.trans hd
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp (hQ.isOrthogonalProjFamily.ne_zero j)
    let y : K := Q j x
    have hy_ne : y ≠ 0 := hx
    have hQjy : Q j y = y := by
      change (Q j * Q j) x = Q j x
      rw [hQj_idem]
    have h_inner_lhs : ⟪y, (star M * M) y⟫_ℂ = ((‖M y‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      norm_cast
    have h_inner_rhs : ⟪y, (star M * M) y⟫_ℂ = c * ((‖y‖ ^ 2 : ℝ) : ℂ) := by
      rw [hSM_eq, smul_apply, inner_smul_right, hQjy, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hy_sq_ne : ((‖y‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hy_ne)
    let r : ℝ := ‖M y‖ ^ 2 / ‖y‖ ^ 2
    have hr_nn : 0 ≤ r := div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hc_eq : c = (r : ℂ) := by
      have hmul : c * ((‖y‖ ^ 2 : ℝ) : ℂ) = ((‖M y‖ ^ 2 : ℝ) : ℂ) :=
        h_inner_rhs.symm.trans h_inner_lhs
      have hdiv : c = ((‖M y‖ ^ 2 : ℝ) : ℂ) / ((‖y‖ ^ 2 : ℝ) : ℂ) :=
        eq_div_of_mul_eq hy_sq_ne hmul
      simpa [r] using hdiv
    have hSM_real : star M * M = (r : ℂ) • Q j := hc_eq ▸ hSM_eq
    have hSM_ne : star M * M ≠ 0 := by
      intro h0
      apply hM
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_comp_self_eq_zero_iff] at h0
      exact h0
    have hr_ne_c : (r : ℂ) ≠ 0 := by
      intro hr0
      apply hSM_ne
      rw [hSM_real, hr0, zero_smul]
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm (Complex.ofReal_ne_zero.mp hr_ne_c))
    have h_sq_lhs : (star M * M) * (star M * M) = ((r : ℂ) * (r : ℂ)) • Q j := by
      rw [hSM_real, smul_mul_assoc, mul_smul_comm, hQj_idem, smul_smul]
    have h_sq_rhs : (star M * M) * (star M * M) = (d * (r : ℂ)) • Q j := by
      calc (star M * M) * (star M * M) = star M * (M * star M) * M := by simp only [mul_assoc]
        _ = star M * (d • Q i) * M := by rw [hMS_eq]
        _ = d • (star M * (Q i * M)) := by simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = d • (star M * M) := by rw [hQiM]
        _ = (d * (r : ℂ)) • Q j := by rw [hSM_real, smul_smul]
    have h_coeff : ((r : ℂ) * (r : ℂ) - d * (r : ℂ)) • Q j = 0 := by
      rw [sub_smul, ← h_sq_lhs, ← h_sq_rhs, sub_self]
    have h_mul_eq : (r : ℂ) * (r : ℂ) = d * (r : ℂ) :=
      sub_eq_zero.mp ((smul_eq_zero.mp h_coeff).resolve_right (hQ.isOrthogonalProjFamily.ne_zero j))
    have hd_eq : d = (r : ℂ) := (mul_right_cancel₀ hr_ne_c h_mul_eq).symm
    refine ⟨r, hr_nn, hSM_real, hd_eq ▸ hMS_eq, iff_of_true hr_pos hM⟩

/-- Complex-scalar form of the cross-corner proportionality relation for `M = Q i * A * Q j`. -/
theorem cross_corner_adjoint_mul_eq {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
    {B : VonNeumannAlgebra K} {p : ℕ} {Q : Fin p → (K →L[ℂ] K)}
    (hQ : IsMaximalOrthogonalProjFamily B Q) (i j : Fin p) {A : K →L[ℂ] K} (hA : A ∈ B) :
    let M := Q i * A * Q j
    ∃ c : ℂ, star M * M = c • Q j ∧ M * star M = c • Q i := by
  intro M
  obtain ⟨r, _, h1, h2, _⟩ := cross_corner_adjoint_mul_eq_real hQ i j hA
  exact ⟨(r : ℂ), h1, h2⟩

end CrossCornerProportionality

section SourceErrataCounterexample

private lemma card_le_finrank_of_isOrthogonalProjFamily {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
    {C : VonNeumannAlgebra E} {q : ℕ} {R : Fin q → (E →L[ℂ] E)}
    (hR : IsOrthogonalProjFamily C R) :
    q ≤ Module.finrank ℂ E := by
  have h_ex : ∀ k : Fin q, ∃ u : E, R k u ≠ 0 := fun k ↦
    DFunLike.ne_iff.mp (hR.ne_zero k)
  let v : Fin q → E := fun k ↦ R k (Classical.choose (h_ex k))
  have hv_ne (k : Fin q) : v k ≠ 0 := Classical.choose_spec (h_ex k)
  have hv_ortho {k l : Fin q} (hkl : k ≠ l) : ⟪v k, v l⟫_ℂ = 0 := by
    dsimp only [v]
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      (hR.isStarProjection k).isSelfAdjoint.star_eq, ← mul_apply_eq_comp,
      hR.mul_eq_zero hkl, zero_apply, inner_zero_right]
  have hli : LinearIndependent ℂ v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc l ↦ ?_
    have h0 : ⟪v l, ∑ k : Fin q, c k • v k⟫_ℂ = 0 := by
      rw [hc, inner_zero_right]
    rw [inner_sum] at h0
    have hsingle : (∑ k : Fin q, ⟪v l, c k • v k⟫_ℂ) = ⟪v l, c l • v l⟫_ℂ := by
      refine Finset.sum_eq_single l (fun k _ hkl ↦ ?_) (fun h ↦ absurd (Finset.mem_univ l) h)
      rw [inner_smul_right, hv_ortho hkl.symm, mul_zero]
    rw [hsingle, inner_smul_right, mul_eq_zero] at h0
    exact h0.resolve_right (inner_self_ne_zero.mpr (hv_ne l))
  simpa [Fintype.card_fin] using hli.fintype_card_le_finrank

private lemma finrank_projAlgebraSpan_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {C : VonNeumannAlgebra E} {q : ℕ}
    {R : Fin q → (E →L[ℂ] E)} (hR : IsOrthogonalProjFamily C R) :
    Module.finrank ℂ (projAlgebraSpan R) = q := by
  have hb := Module.Basis.span hR.linearIndependent
  have heq : Submodule.span ℂ (Set.range R) = projAlgebraSpan R := (projAlgebraSpan_def R).symm
  simpa [Fintype.card_fin] using Module.finrank_eq_card_basis (hb.map (LinearEquiv.ofEq _ _ heq))

/-- Counterexample on `ℂ²` refuting the swapped cross-corner identity `star M * M = c • P_i`
and `M * star M = c • P_j` for `M = P_i * T * P_j` when `i ≠ j`. Taking `A = ⊤`,
`P = ![|e₀⟩⟨e₀|, |e₁⟩⟨e₁|]`, and `T = |e₀⟩⟨e₁|`, `P` is a maximal orthogonal projector family in
`A` satisfying `P i * A * P j ≠ 0` for all `i, j`, and `M = P 0 * T * P 1 = T ≠ 0` satisfies
`star M * M = P 1` and `M * star M = P 0`, so no `c : ℂ` can satisfy the swapped equations. -/
theorem sympropto_swapped_counterexample :
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    let A : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)) := ⊤
    let P : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
      ![InnerProductSpace.rankOne ℂ e₀ e₀, InnerProductSpace.rankOne ℂ e₁ e₁]
    let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      InnerProductSpace.rankOne ℂ e₀ e₁
    IsMaximalOrthogonalProjFamily A P ∧
      (∀ i j : Fin 2, ∃ X ∈ A, P i * X * P j ≠ 0) ∧
      (P 0 * T * P 1 ≠ 0) ∧
      ¬ ∃ c : ℂ,
        star (P 0 * T * P 1) * (P 0 * T * P 1) = c • P 0 ∧
        (P 0 * T * P 1) * star (P 0 * T * P 1) = c • P 1 := by
  intro e₀ e₁ A P T
  have horth : Orthonormal ℂ (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℂ)) :=
    EuclideanSpace.orthonormal_single
  have he₀_norm : ‖e₀‖ = 1 := horth.1 0
  have he₁_norm : ‖e₁‖ = 1 := horth.1 1
  have hinner00 : ⟪e₀, e₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he₀_norm]
    norm_num
  have hinner11 : ⟪e₁, e₁⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he₁_norm]
    norm_num
  have hinner01 : ⟪e₀, e₁⟫_ℂ = 0 := horth.2 (by decide)
  have hinner10 : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by decide)
  have hP0_proj : IsStarProjection (P 0) :=
    InnerProductSpace.isStarProjection_rankOne_self he₀_norm
  have hP1_proj : IsStarProjection (P 1) :=
    InnerProductSpace.isStarProjection_rankOne_self he₁_norm
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have := he₀_norm
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have := he₁_norm
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hP0_e0 : P 0 e₀ = e₀ := by
    change InnerProductSpace.rankOne ℂ e₀ e₀ e₀ = e₀
    rw [InnerProductSpace.rankOne_apply, hinner00, one_smul]
  have hP1_e1 : P 1 e₁ = e₁ := by
    change InnerProductSpace.rankOne ℂ e₁ e₁ e₁ = e₁
    rw [InnerProductSpace.rankOne_apply, hinner11, one_smul]
  have hP0_ne : P 0 ≠ 0 := fun h0 ↦ he₀_ne (by simpa [h0] using hP0_e0.symm)
  have hP1_ne : P 1 ≠ 0 := fun h0 ↦ he₁_ne (by simpa [h0] using hP1_e1.symm)
  have hP0P1 : P 0 * P 1 = 0 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp [P, InnerProductSpace.rankOne_apply, hinner01]
  have hP1P0 : P 1 * P 0 = 0 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp [P, InnerProductSpace.rankOne_apply, hinner10]
  have hP_fam : IsOrthogonalProjFamily A P := by
    rw [isOrthogonalProjFamily_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · exact ⟨VonNeumannAlgebra.mem_top, hP0_proj, hP0_ne⟩
      · exact ⟨VonNeumannAlgebra.mem_top, hP1_proj, hP1_ne⟩
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hP0P1
      · exact hP1P0
      · exact absurd rfl hij
  have hP_max : IsMaximalOrthogonalProjFamily A P := by
    rw [isMaximalOrthogonalProjFamily_iff]
    refine ⟨hP_fam, ?_⟩
    rintro ⟨q, Q, hQ, hlt⟩
    have hdim_lt : Module.finrank ℂ (projAlgebraSpan P) < Module.finrank ℂ (projAlgebraSpan Q) :=
      Submodule.finrank_lt_finrank_of_lt hlt
    rw [finrank_projAlgebraSpan_eq hP_fam, finrank_projAlgebraSpan_eq hQ] at hdim_lt
    have hq_le : q ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) :=
      card_le_finrank_of_isOrthogonalProjFamily hQ
    rw [finrank_euclideanSpace_fin] at hq_le
    omega
  have hM_eq : P 0 * T * P 1 = T := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change InnerProductSpace.rankOne ℂ e₀ e₀
      (InnerProductSpace.rankOne ℂ e₀ e₁ (InnerProductSpace.rankOne ℂ e₁ e₁ x)) =
      InnerProductSpace.rankOne ℂ e₀ e₁ x
    simp [InnerProductSpace.rankOne_apply, he₀_norm, he₁_norm]
  have hT_e1 : T e₁ = e₀ := by
    simp [T, InnerProductSpace.rankOne_apply, he₁_norm]
  have hT_ne : T ≠ 0 := fun h0 ↦ he₀_ne (by simpa [h0] using hT_e1.symm)
  have hM_ne : P 0 * T * P 1 ≠ 0 := by
    rw [hM_eq]
    exact hT_ne
  let T' : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₁ e₀
  have hT'_eq : P 1 * T' * P 0 = T' := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change InnerProductSpace.rankOne ℂ e₁ e₁
      (InnerProductSpace.rankOne ℂ e₁ e₀ (InnerProductSpace.rankOne ℂ e₀ e₀ x)) =
      InnerProductSpace.rankOne ℂ e₁ e₀ x
    simp [InnerProductSpace.rankOne_apply, he₀_norm, he₁_norm]
  have hT'_e0 : T' e₀ = e₁ := by
    simp [T', InnerProductSpace.rankOne_apply, he₀_norm]
  have hT'_ne : T' ≠ 0 := fun h0 ↦ he₁_ne (by simpa [h0] using hT'_e0.symm)
  have hcross : ∀ i j : Fin 2, ∃ X ∈ A, P i * X * P j ≠ 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · refine ⟨P 0, VonNeumannAlgebra.mem_top, ?_⟩
      simpa [mul_assoc, hP0_proj.isIdempotentElem.eq] using hP0_ne
    · exact ⟨T, VonNeumannAlgebra.mem_top, hM_ne⟩
    · refine ⟨T', VonNeumannAlgebra.mem_top, ?_⟩
      rw [hT'_eq]
      exact hT'_ne
    · refine ⟨P 1, VonNeumannAlgebra.mem_top, ?_⟩
      simpa [mul_assoc, hP1_proj.isIdempotentElem.eq] using hP1_ne
  have hstarT : star T = T' := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact InnerProductSpace.adjoint_rankOne e₀ e₁
  have hstarT_T : star T * T = P 1 := by
    rw [hstarT]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change T' (T x) = P 1 x
    simp [T', T, P, InnerProductSpace.rankOne_apply, he₀_norm]
  have hno : ¬ ∃ c : ℂ,
      star (P 0 * T * P 1) * (P 0 * T * P 1) = c • P 0 ∧
      (P 0 * T * P 1) * star (P 0 * T * P 1) = c • P 1 := by
    rintro ⟨c, hc1, _⟩
    rw [hM_eq, hstarT_T] at hc1
    have hval := congrArg (fun L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ L e₁)
      hc1
    have hP0_e1 : P 0 e₁ = 0 := by
      change InnerProductSpace.rankOne ℂ e₀ e₀ e₁ = 0
      simp [InnerProductSpace.rankOne_apply, hinner01]
    rw [hP1_e1, smul_apply, hP0_e1, smul_zero] at hval
    exact he₁_ne hval
  exact ⟨hP_max, hcross, hM_ne, hno⟩

end SourceErrataCounterexample

section EqualRankCorners

/-- The trace of a star projection on a finite-dimensional complex Hilbert space equals the complex
dimension of its fixed-point subspace `VonNeumannAlgebra.cornerSubspace P`. -/
theorem trace_starProjection_eq_finrank_cornerSubspace {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
    {P : K →L[ℂ] K} (hP : IsStarProjection P) :
    P.toLinearMap.trace ℂ K = (Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace P) : ℂ) := by
  have hproj : LinearMap.IsProj (VonNeumannAlgebra.cornerSubspace P) P.toLinearMap :=
    ⟨fun x ↦ VonNeumannAlgebra.mem_cornerSubspace_iff.mpr
        (DFunLike.congr_fun hP.isIdempotentElem.eq x),
      fun x hx ↦ VonNeumannAlgebra.mem_cornerSubspace_iff.mp hx⟩
  exact hproj.trace

/-- When all cross-corners `Q i * B * Q j` of a maximal orthogonal projector family `Q` are
nonzero, all projections `Q i` have the same trace. -/
theorem trace_proj_eq_of_cross_corner_ne_zero {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
    {B : VonNeumannAlgebra K} {p : ℕ} {Q : Fin p → (K →L[ℂ] K)}
    (hQ : IsMaximalOrthogonalProjFamily B Q)
    (hneq : ∀ i j : Fin p, ∃ A ∈ B, Q i * A * Q j ≠ 0) :
    ∀ i j : Fin p, (Q i).toLinearMap.trace ℂ K = (Q j).toLinearMap.trace ℂ K := by
  intro i j
  obtain ⟨A, hA, hM_ne⟩ := hneq i j
  let M : K →L[ℂ] K := Q i * A * Q j
  obtain ⟨r, _, hSM, hMS, hpos_iff⟩ := cross_corner_adjoint_mul_eq_real hQ i j hA
  have hr_pos : 0 < r := hpos_iff.mpr hM_ne
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have htr_comm :
      (M * star M).toLinearMap.trace ℂ K = (star M * M).toLinearMap.trace ℂ K := by
    calc (M * star M).toLinearMap.trace ℂ K
      _ = (M.toLinearMap * (star M).toLinearMap).trace ℂ K := by
          rw [ContinuousLinearMap.toLinearMap_mul]
      _ = ((star M).toLinearMap * M.toLinearMap).trace ℂ K :=
          LinearMap.trace_mul_comm ℂ M.toLinearMap (star M).toLinearMap
      _ = (star M * M).toLinearMap.trace ℂ K := by
          rw [← ContinuousLinearMap.toLinearMap_mul]
  dsimp only [M] at htr_comm
  rw [hMS, hSM, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul] at htr_comm
  exact mul_left_cancel₀ hr_ne htr_comm

/-- Under the nonvanishing cross-corner condition, all corner subspaces
`VonNeumannAlgebra.cornerSubspace (Q i)` have the same finite dimension. -/
theorem finrank_cornerSubspace_eq {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
    {B : VonNeumannAlgebra K} {p : ℕ} {Q : Fin p → (K →L[ℂ] K)}
    (hQ : IsMaximalOrthogonalProjFamily B Q)
    (hneq : ∀ i j : Fin p, ∃ A ∈ B, Q i * A * Q j ≠ 0) :
    ∀ i j : Fin p,
      Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (Q i)) =
        Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (Q j)) := by
  intro i j
  have htr := trace_proj_eq_of_cross_corner_ne_zero hQ hneq i j
  rw [trace_starProjection_eq_finrank_cornerSubspace (hQ.isOrthogonalProjFamily.isStarProjection i),
    trace_starProjection_eq_finrank_cornerSubspace
      (hQ.isOrthogonalProjFamily.isStarProjection j)] at htr
  exact Nat.cast_injective htr

/-- Every projection `Q i` in an orthogonal projector family on a finite-dimensional Hilbert space
has strictly positive corner subspace dimension. -/
theorem finrank_cornerSubspace_pos {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
    {B : VonNeumannAlgebra K} {p : ℕ} {Q : Fin p → (K →L[ℂ] K)}
    (hQ : IsOrthogonalProjFamily B Q) (i : Fin p) :
    0 < Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (Q i)) := by
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp (hQ.ne_zero i)
  have hy_mem : Q i x ∈ VonNeumannAlgebra.cornerSubspace (Q i) := by
    rw [VonNeumannAlgebra.mem_cornerSubspace_iff]
    change (Q i * Q i) x = Q i x
    rw [(hQ.isStarProjection i).isIdempotentElem.eq]
  have : Nontrivial (VonNeumannAlgebra.cornerSubspace (Q i)) :=
    ⟨⟨⟨Q i x, hy_mem⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos

/-- For a nonempty maximal orthogonal projector family satisfying the nonvanishing cross-corner
condition, there exists a positive integer `q` equal to the dimension of every corner subspace. -/
theorem exists_equal_finrank_corners {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
    {B : VonNeumannAlgebra K} {p : ℕ} {Q : Fin p → (K →L[ℂ] K)}
    (hQ : IsMaximalOrthogonalProjFamily B Q)
    (hneq : ∀ i j : Fin p, ∃ A ∈ B, Q i * A * Q j ≠ 0) (hp : 0 < p) :
    ∃ q : ℕ, 0 < q ∧
      ∀ i : Fin p, Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (Q i)) = q := by
  let i₀ : Fin p := ⟨0, hp⟩
  exact ⟨Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (Q i₀)),
    finrank_cornerSubspace_pos hQ.isOrthogonalProjFamily i₀,
    fun i ↦ finrank_cornerSubspace_eq hQ hneq i i₀⟩

end EqualRankCorners

end Papers.arxiv_2507_08856
