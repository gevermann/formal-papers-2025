module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, "Parallelepipeds of maximal
   facet area and total edge length in ellipsoids, through prescribed boundary points",
   arXiv:2510.16488 (v4), https://arxiv.org/abs/2510.16488v4. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16488.TotalEdgeLength
public import Papers.arxiv_2510_16488.FacetAreaGlobal

/-!
# Stabiliser Diagonal Equalisation and Higher-Dimensional Attainment

Odd-dimension parity obstructions and positive Sylvester–Hadamard / axisymmetric results for the
restricted Schur–Horn stabiliser problem and vertex-constrained facet-area attainment in
Sections 5 and 6 of `main.tex` (`arXiv:2510.16488v4`).

## Main declarations

* **Odd-dimension obstructions**:
  `stabiliserCounterexample`, `posDef_stabiliserCounterexample`,
  `mulVec_ones_stabiliserCounterexample`, `not_exists_stabiliser_equalise_of_odd`,
  `ellipsoidCounterexample`, `vertexCounterexample`, `posDef_ellipsoidCounterexample`,
  `vertexCounterexample_mem_ellipsoid`, `vertexCounterexample_is_eigenvector`,
  `not_exists_barycentric_diag_eq_of_odd`,
  `not_exists_inscribed_hasVertex_totalFacetArea_eq_of_odd`.
* **Sylvester–Hadamard matrices and stabiliser equalisation**:
  `sylvesterOrthogonal`, `sylvesterOrthogonal_mem_orthogonalGroup`,
  `sylvesterOrthogonal_zero_row`, `sylvesterOrthogonal_sq`,
  `exists_mem_orthogonalGroup_stabiliser_diag_eq_const_of_exists_flat`,
  `exists_mem_orthogonalGroup_stabiliser_diag_eq_const_pow_two`.
* **Positive higher-dimensional attainment results**:
  `exists_barycentric_diag_eq_of_eigenvector_pow_two`,
  `exists_inscribed_hasVertex_totalFacetArea_eq_of_eigenvector_pow_two`,
  `exists_inscribed_hasVertex_totalFacetArea_eq_of_eigenvector_scalar_perp_ge_one`,
  `exists_inscribed_hasVertex_totalFacetArea_eq_of_eigenvector_scalar_perp`.

## Source correspondence

Read against Sections 5 and 6 of `main.tex` (`arXiv:2510.16488v4`):

* Section 6 (`\label{sec:restricted}`, `lines 687–709`):
  `stabiliserCounterexample`, `not_exists_stabiliser_equalise_of_odd`,
  `sylvesterOrthogonal`, `exists_mem_orthogonalGroup_stabiliser_diag_eq_const_of_exists_flat`,
  `exists_mem_orthogonalGroup_stabiliser_diag_eq_const_pow_two`.
* Section 5 (`\label{def:barycentric}`, `lines 529–671`) and Section 6:
  `ellipsoidCounterexample`, `vertexCounterexample`, `not_exists_barycentric_diag_eq_of_odd`,
  `not_exists_inscribed_hasVertex_totalFacetArea_eq_of_odd`,
  `exists_barycentric_diag_eq_of_eigenvector_pow_two`,
  `exists_inscribed_hasVertex_totalFacetArea_eq_of_eigenvector_pow_two`,
  `exists_inscribed_hasVertex_totalFacetArea_eq_of_eigenvector_scalar_perp`.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2510_16488

private lemma cfcSqrt_linearEquiv_symm_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv.symm x =
      (CFC.sqrt A)⁻¹.toEuclideanLin x :=
  Matrix.toEuclideanCLE_symm_apply (CFC.sqrt A) (posDef_cfcSqrt hA).det_pos.ne' x

/-! ### 1. Odd-Dimension Counterexamples -/

section Counterexamples

/-- Parity obstruction: if `a : Fin n → ℝ` has `a i ^ 2 = c ^ 2` with `0 < c` for every `i` and
zero sum `∑ i, a i = 0`, then `n` must be even. -/
private lemma even_of_sum_eq_zero_of_sq_eq {n : ℕ} {a : Fin n → ℝ} {c : ℝ}
    (hc : 0 < c) (hsq : ∀ i, a i ^ 2 = c ^ 2) (hsum : ∑ i, a i = 0) : Even n := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ a i = c
  have hS_eq : ∀ i ∈ S, a i = c := fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hSc_eq : ∀ i ∈ Finset.univ \ S, a i = -c := by
    intro i hi
    have hnot : a i ≠ c := fun heq ↦
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq i) with hpos | hneg
    · exact absurd hpos hnot
    · exact hneg
  have hsplit : ∑ i : Fin n, a i = ∑ i ∈ S, a i + ∑ i ∈ Finset.univ \ S, a i := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  have hcalc : (S.card : ℝ) * c - ((Finset.univ \ S).card : ℝ) * c = 0 := by
    calc
      (S.card : ℝ) * c - ((Finset.univ \ S).card : ℝ) * c
          = ∑ i ∈ S, a i + ∑ i ∈ Finset.univ \ S, a i := by
            rw [Finset.sum_congr rfl hS_eq, Finset.sum_congr rfl hSc_eq,
              Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
            ring
      _ = ∑ i : Fin n, a i := hsplit.symm
      _ = 0 := hsum
  have hcard_real : (S.card : ℝ) = ((Finset.univ \ S).card : ℝ) := by
    have hmul : ((S.card : ℝ) - ((Finset.univ \ S).card : ℝ)) * c = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hsub | hc0
    · linarith
    · exact absurd hc0 hc.ne'
  have hcard_nat : S.card = (Finset.univ \ S).card := Nat.cast_injective hcard_real
  have hle : S.card ≤ n := by
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S
  have htot : S.card + (Finset.univ \ S).card = n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    exact Nat.add_sub_cancel' hle
  refine ⟨S.card, ?_⟩
  omega

/-- Auxiliary rank-one vector `e₀ - e₁` in `Fin n → ℝ`. -/
private def counterVec (n : ℕ) (i : Fin n) : ℝ :=
  if i.val = 0 then 1 else if i.val = 1 then -1 else 0

private lemma sum_counterVec {n : ℕ} (hn : 2 ≤ n) : ∑ i : Fin n, counterVec n i = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hrest : ∀ i : Fin n, i ∉ ({i₀, i₁} : Finset (Fin n)) → counterVec n i = 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, i₀, i₁] at hi
    simp [counterVec, hi.1, hi.2]
  rw [← Finset.sum_subset (Finset.subset_univ {i₀, i₁}) (fun i _ hi ↦ hrest i hi),
    Finset.sum_pair h01]
  simp [counterVec, i₀, i₁]

private lemma sum_counterVec_sq {n : ℕ} (hn : 2 ≤ n) :
    ∑ i : Fin n, counterVec n i ^ 2 = 2 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hrest : ∀ i : Fin n, i ∉ ({i₀, i₁} : Finset (Fin n)) → counterVec n i ^ 2 = 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, i₀, i₁] at hi
    simp [counterVec, hi.1, hi.2]
  rw [← Finset.sum_subset (Finset.subset_univ {i₀, i₁}) (fun i _ hi ↦ hrest i hi),
    Finset.sum_pair h01]
  simp [counterVec, i₀, i₁]
  norm_num

/-- Matrix $I_n + (e_0 - e_1)(e_0 - e_1)^{\top}$ witnessing an odd-dimension ($n \ge 3$) parity
obstruction for orthogonal stabiliser diagonal equalisation. -/
@[expose] def stabiliserCounterexample (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + Matrix.of fun i j ↦
    if i.val = 0 ∧ j.val = 0 then 1
    else if i.val = 1 ∧ j.val = 1 then 1
    else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then -1
    else 0

theorem stabiliserCounterexample_def (n : ℕ) :
    stabiliserCounterexample n =
      1 + Matrix.of fun i j ↦
        if i.val = 0 ∧ j.val = 0 then 1
        else if i.val = 1 ∧ j.val = 1 then 1
        else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then -1
        else 0 := rfl

private lemma stabiliserCounterexample_eq_one_add_vecMulVec (n : ℕ) :
    stabiliserCounterexample n = 1 + Matrix.of fun i j ↦ counterVec n i * counterVec n j := by
  ext i j
  simp only [stabiliserCounterexample, Matrix.add_apply, Matrix.of_apply, counterVec]
  congr 1
  by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1 <;>
    by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;>
    simp [hi0, hi1, hj0, hj1]

/-- For `2 ≤ n`, `stabiliserCounterexample n` is positive definite. -/
theorem posDef_stabiliserCounterexample {n : ℕ} (hn : 2 ≤ n) :
    (stabiliserCounterexample n).PosDef := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let R : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
    Matrix.of fun i j ↦ counterVec (m + 2) i * counterVec (m + 2) j
  have hsymm : (stabiliserCounterexample (m + 2)).IsHermitian := by
    rw [stabiliserCounterexample_eq_one_add_vecMulVec]
    ext i j
    simp [Matrix.one_apply, eq_comm, mul_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  rw [stabiliserCounterexample_eq_one_add_vecMulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    dotProduct_add]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  have hnorm_pos : 0 < star x ⬝ᵥ x := by
    simp only [star_trivial, dotProduct]
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
      ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
  have hrank_nonneg : 0 ≤ star x ⬝ᵥ (R *ᵥ x) := by
    have hdot :
        star x ⬝ᵥ (R *ᵥ x) = (∑ i : Fin (m + 2), counterVec (m + 2) i * x i) ^ 2 := by
      simp only [R, star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum,
        sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hdot]
    exact sq_nonneg _
  linarith

/-- For `2 ≤ n`, the all-ones vector is an eigenvector of `stabiliserCounterexample n` with
eigenvalue `1`. -/
theorem mulVec_ones_stabiliserCounterexample {n : ℕ} (hn : 2 ≤ n) :
    stabiliserCounterexample n *ᵥ (fun _ ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ ↦ (1 : ℝ)) := by
  rw [stabiliserCounterexample_eq_one_add_vecMulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  ext i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one,
    ← Finset.mul_sum, sum_counterVec hn, mul_zero, add_zero, one_smul]

/-- For every odd `n ≥ 3`, there is no orthogonal stabiliser `V ∈ O(n)` of `1` equalising the
diagonal of `Vᵀ * stabiliserCounterexample n * V`. -/
theorem not_exists_stabiliser_equalise_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ¬ ∃ V ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      V *ᵥ (fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) ∧
        ∀ i, (Vᵀ * stabiliserCounterexample n * V) i i =
          (stabiliserCounterexample n).trace / (n : ℝ) := by
  rintro ⟨V, hV, hV1, hdiag⟩
  have hn2 : 2 ≤ n := by omega
  have htr : (stabiliserCounterexample n).trace = (n : ℝ) + 2 := by
    rw [stabiliserCounterexample_eq_one_add_vecMulVec, Matrix.trace_add, Matrix.trace_one,
      Fintype.card_fin]
    have htr_rank :
        (Matrix.of fun i j : Fin n ↦ counterVec n i * counterVec n j).trace = 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, ← sq]
      exact sum_counterVec_sq hn2
    rw [htr_rank]
  let z : Fin n → ℝ := fun i ↦ ∑ r : Fin n, counterVec n r * V r i
  have hdiag_val : ∀ i : Fin n, (Vᵀ * stabiliserCounterexample n * V) i i = 1 + z i ^ 2 := by
    intro i
    rw [stabiliserCounterexample_eq_one_add_vecMulVec, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, Matrix.add_apply, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV,
      Matrix.one_apply_eq]
    congr 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, z, sq, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let c : ℝ := √(2 / (n : ℝ))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos (by norm_num) hn_pos)
  have hz_sq : ∀ i : Fin n, z i ^ 2 = c ^ 2 := by
    intro i
    have hi := hdiag i
    rw [hdiag_val i, htr] at hi
    have hc_sq : c ^ 2 = 2 / (n : ℝ) := Real.sq_sqrt (by positivity)
    rw [hc_sq]
    have hdiv : ((n : ℝ) + 2) / (n : ℝ) = 1 + 2 / (n : ℝ) := by
      rw [add_div, div_self hn_pos.ne']
    linarith
  have hz_sum : ∑ i : Fin n, z i = 0 := by
    calc
      ∑ i : Fin n, z i = ∑ i : Fin n, ∑ r : Fin n, counterVec n r * V r i := rfl
      _ = ∑ r : Fin n, counterVec n r * ∑ i : Fin n, V r i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum Finset.univ _ _).symm
      _ = ∑ r : Fin n, counterVec n r * 1 := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hr := congrFun hV1 r
        simp only [Matrix.mulVec, dotProduct, mul_one] at hr
        rw [hr]
      _ = 0 := by
        simp_rw [mul_one]
        exact sum_counterVec hn2
  have heven : Even n := even_of_sum_eq_zero_of_sq_eq hc_pos hz_sq hz_sum
  exact (Nat.not_odd_iff_even.mpr heven) hodd

/-- Diagonal ellipsoid matrix $\mathrm{diag}(1, \dots, 1, 1/3)$ witnessing an odd-dimension
($n \ge 3$) obstruction for prescribed-vertex facet-area attainment. -/
@[expose] noncomputable def ellipsoidCounterexample (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ if i.val + 1 = n then (1 / 3 : ℝ) else 1

theorem ellipsoidCounterexample_def (n : ℕ) :
    ellipsoidCounterexample n =
      Matrix.diagonal fun i ↦ if i.val + 1 = n then (1 / 3 : ℝ) else 1 := rfl

/-- Boundary point $e_0 \in \partial E$ for `ellipsoidCounterexample n`. -/
@[expose] noncomputable def vertexCounterexample (n : ℕ) (hn : 1 ≤ n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single ⟨0, hn⟩ 1

theorem vertexCounterexample_def (n : ℕ) (hn : 1 ≤ n) :
    vertexCounterexample n hn = EuclideanSpace.single ⟨0, hn⟩ 1 := rfl

/-- `ellipsoidCounterexample n` is positive definite for every `n : ℕ`. -/
theorem posDef_ellipsoidCounterexample {n : ℕ} : (ellipsoidCounterexample n).PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun i ↦ by split_ifs <;> norm_num

private lemma cfcSqrt_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : ι → ℝ} (hσ : ∀ i, 0 ≤ σ i) :
    CFC.sqrt (Matrix.diagonal σ) = Matrix.diagonal (fun i ↦ √(σ i)) :=
  CFC.sqrt_unique
    (by rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hσ i))
    (Matrix.nonneg_iff_posSemidef.2 (Matrix.PosSemidef.diagonal fun i ↦ Real.sqrt_nonneg (σ i)))

private lemma inv_diagonal_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : ι → ℝ} (hσ : ∀ i, σ i ≠ 0) :
    (Matrix.diagonal σ)⁻¹ = Matrix.diagonal (fun i ↦ (σ i)⁻¹) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := ι) (α := ℝ) with i
  exact inv_mul_cancel₀ (hσ i)

private lemma ellipsoidCounterexample_inv {n : ℕ} :
    (ellipsoidCounterexample n)⁻¹ =
      Matrix.diagonal fun i ↦ if i.val + 1 = n then (3 : ℝ) else 1 := by
  rw [ellipsoidCounterexample_def, inv_diagonal_eq (fun i ↦ by split_ifs <;> norm_num)]
  congr 1
  ext i
  split_ifs <;> norm_num

private lemma inv_cfcSqrt_ellipsoidCounterexample_apply {n : ℕ} (hn : 3 ≤ n) :
    (CFC.sqrt (ellipsoidCounterexample n))⁻¹.toEuclideanLin (vertexCounterexample n (by omega)) =
      vertexCounterexample n (by omega) := by
  have hsqrt :
      CFC.sqrt (ellipsoidCounterexample n) =
        Matrix.diagonal fun i : Fin n ↦ √(if i.val + 1 = n then (1 / 3 : ℝ) else 1) :=
    cfcSqrt_diagonal fun i ↦ by split_ifs <;> norm_num
  have hinv :
      (CFC.sqrt (ellipsoidCounterexample n))⁻¹ =
        Matrix.diagonal fun i : Fin n ↦ (√(if i.val + 1 = n then (1 / 3 : ℝ) else 1))⁻¹ := by
    rw [hsqrt]
    exact inv_diagonal_eq fun i ↦ (Real.sqrt_pos.mpr (by split_ifs <;> norm_num)).ne'
  ext i
  simp only [Matrix.toLpLin_apply, hinv, Matrix.mulVec_diagonal, vertexCounterexample,
    PiLp.single_apply]
  by_cases hi : i = ⟨0, by omega⟩
  · subst hi
    have h0n : (0 : ℕ) + 1 ≠ n := by omega
    simp [h0n]
  · simp [hi]

/-- For `3 ≤ n`, `vertexCounterexample n` lies on `ellipsoid (ellipsoidCounterexample n)`. -/
theorem vertexCounterexample_mem_ellipsoid {n : ℕ} (hn : 3 ≤ n) :
    vertexCounterexample n (by omega) ∈ ellipsoid (ellipsoidCounterexample n) := by
  rw [mem_ellipsoid_iff, vertexCounterexample_def, EuclideanSpace.inner_single_left]
  have h0n : (0 : ℕ) + 1 ≠ n := by omega
  simp [Matrix.toLpLin_apply, ellipsoidCounterexample_inv, h0n]

/-- For `3 ≤ n`, `(CFC.sqrt (ellipsoidCounterexample n))⁻¹ (vertexCounterexample n)` is an
eigenvector of `(ellipsoidCounterexample n)⁻¹` with eigenvalue `1`. -/
theorem vertexCounterexample_is_eigenvector {n : ℕ} (hn : 3 ≤ n) :
    (ellipsoidCounterexample n)⁻¹ *ᵥ
        ((CFC.sqrt (ellipsoidCounterexample n))⁻¹.toEuclideanLin
          (vertexCounterexample n (by omega))).ofLp =
      (1 : ℝ) •
        ((CFC.sqrt (ellipsoidCounterexample n))⁻¹.toEuclideanLin
          (vertexCounterexample n (by omega))).ofLp := by
  rw [inv_cfcSqrt_ellipsoidCounterexample_apply hn, ellipsoidCounterexample_inv]
  ext i
  simp only [Matrix.mulVec_diagonal, vertexCounterexample, PiLp.single_apply, one_smul]
  by_cases hi : i = ⟨0, by omega⟩
  · subst hi
    have h0n : (0 : ℕ) + 1 ≠ n := by omega
    simp [h0n]
  · simp [hi]

/-- For every odd `n ≥ 3`, there is no barycentric orthogonal matrix `U ∈ O(n)` equalising the
diagonal of `Uᵀ * (ellipsoidCounterexample n)⁻¹ * U`. -/
theorem not_exists_barycentric_diag_eq_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ¬ ∃ U ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ i, (Uᵀ *ᵥ ((CFC.sqrt (ellipsoidCounterexample n))⁻¹.toEuclideanLin
        (vertexCounterexample n (by omega))).ofLp) i = 1 / √(n : ℝ)) ∧
      (∀ i, (Uᵀ * (ellipsoidCounterexample n)⁻¹ * U) i i =
        (ellipsoidCounterexample n)⁻¹.trace / (n : ℝ)) := by
  rintro ⟨U, hU, hbary, hdiag⟩
  let iL : Fin n := ⟨n - 1, by omega⟩
  have hiL_val : iL.val + 1 = n := by
    dsimp only [iL]
    omega
  have h0iL : (⟨0, by omega⟩ : Fin n) ≠ iL := by
    intro h
    have hval := congrArg Fin.val h
    dsimp only [iL] at hval
    omega
  have hrow0 : ∀ i : Fin n, U ⟨0, by omega⟩ i = 1 / √(n : ℝ) := by
    intro i
    have hi := hbary i
    rw [inv_cfcSqrt_ellipsoidCounterexample_apply hn] at hi
    simpa [vertexCounterexample, Matrix.mulVec, dotProduct, PiLp.single_apply] using hi
  have htr : (ellipsoidCounterexample n)⁻¹.trace = (n : ℝ) + 2 := by
    rw [ellipsoidCounterexample_inv, Matrix.trace_diagonal]
    have hnot : ∀ i : Fin n, i ≠ iL → i.val + 1 ≠ n := by
      intro i hi heq
      apply hi
      ext
      dsimp only [iL]
      omega
    calc
      ∑ i : Fin n, (if i.val + 1 = n then (3 : ℝ) else 1)
          = ∑ i : Fin n, ((1 : ℝ) + if i = iL then 2 else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i = iL
            · subst hi; simp [hiL_val]; norm_num
            · simp [hi, hnot i hi]
      _ = (∑ _i : Fin n, (1 : ℝ)) + ∑ i : Fin n, (if i = iL then (2 : ℝ) else 0) :=
            Finset.sum_add_distrib
      _ = (n : ℝ) + 2 := by simp
  have hdiag_val : ∀ i : Fin n,
      (Uᵀ * (ellipsoidCounterexample n)⁻¹ * U) i i = 1 + 2 * U iL i ^ 2 := by
    intro i
    rw [ellipsoidCounterexample_inv]
    have hsum1 : ∑ r : Fin n, U r i ^ 2 = 1 := by
      have hUU := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU) i) i
      simpa [Matrix.mul_apply, sq] using hUU
    have hmul :
        (Uᵀ * Matrix.diagonal (fun r : Fin n ↦ if r.val + 1 = n then (3 : ℝ) else 1) * U) i i =
          ∑ r : Fin n, (if r.val + 1 = n then (3 : ℝ) else 1) * U r i ^ 2 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs <;> ring
    have hsplit :
        ∑ r : Fin n, (if r.val + 1 = n then (3 : ℝ) else 1) * U r i ^ 2 =
          ∑ r : Fin n, (U r i ^ 2 + if r = iL then 2 * U r i ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hr : r = iL
      · subst hr; simp [hiL_val]; ring
      · have hr_ne : r.val + 1 ≠ n := by
          intro heq
          apply hr
          ext
          dsimp only [iL]
          omega
        simp [hr, hr_ne]
    rw [hmul, hsplit, Finset.sum_add_distrib, hsum1]
    simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let c : ℝ := 1 / √(n : ℝ)
  have hc_pos : 0 < c := div_pos zero_lt_one (Real.sqrt_pos.mpr hn_pos)
  have hlast_sq : ∀ i : Fin n, U iL i ^ 2 = c ^ 2 := by
    intro i
    have hi := hdiag i
    rw [hdiag_val i, htr] at hi
    have hc_sq : c ^ 2 = 1 / (n : ℝ) := by
      dsimp only [c]
      rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le]
    rw [hc_sq]
    have hdiv : ((n : ℝ) + 2) / (n : ℝ) = 1 + 2 * (1 / (n : ℝ)) := by
      rw [add_div, div_self hn_pos.ne']
      ring
    linarith
  have hlast_sum : ∑ i : Fin n, U iL i = 0 := by
    have horth : (U * Uᵀ) ⟨0, by omega⟩ iL = 0 := by
      rw [(Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU, Matrix.one_apply_ne h0iL]
    have hmul : (U * Uᵀ) ⟨0, by omega⟩ iL = (1 / √(n : ℝ)) * ∑ i : Fin n, U iL i := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.transpose_apply, hrow0 i]
    rw [hmul] at horth
    exact (mul_eq_zero.mp horth).resolve_left hc_pos.ne'
  have heven : Even n := even_of_sum_eq_zero_of_sq_eq hc_pos hlast_sq hlast_sum
  exact (Nat.not_odd_iff_even.mpr heven) hodd

/-- For every odd `n ≥ 3`, no centred parallelepiped inscribed in
`ellipsoid (ellipsoidCounterexample n)` has `vertexCounterexample n` as a vertex and attains
`maxTotalFacetArea n (ellipsoidCounterexample n)`. -/
theorem not_exists_inscribed_hasVertex_totalFacetArea_eq_of_odd {n : ℕ} (hn : 3 ≤ n)
    (hodd : Odd n) :
    ¬ ∃ P : CentredParallelepiped n,
      P.IsInscribed (ellipsoid (ellipsoidCounterexample n)) ∧
      P.HasVertex (vertexCounterexample n (by omega)) ∧
      P.totalFacetArea = maxTotalFacetArea n (ellipsoidCounterexample n) := by
  rintro ⟨P, hP, hvx, hmax⟩
  have hA : (ellipsoidCounterexample n).PosDef := posDef_ellipsoidCounterexample
  obtain ⟨U, hU, lam, hlam, hlam_const, hdiag, hPeq⟩ :=
    (totalFacetArea_eq_maxTotalFacetArea_iff (Or.inr hn) hA hP).mp hmax
  let y₀ := (CFC.sqrt (ellipsoidCounterexample n))⁻¹.toEuclideanLin
    (vertexCounterexample n (by omega))
  have hvx_y₀ : (CentredParallelepiped.ofOrthotope U hU lam hlam).HasVertex y₀ := by
    rw [hPeq, CentredParallelepiped.hasVertex_mapLinearEquiv_iff,
      cfcSqrt_linearEquiv_symm_apply hA] at hvx
    exact hvx
  obtain ⟨ε, hε⟩ := (CentredParallelepiped.hasVertex_ofOrthotope_iff U hU lam hlam y₀).mp hvx_y₀
  let U' := flipCols U ε
  have hU' : U' ∈ Matrix.orthogonalGroup (Fin n) ℝ := flipCols_mem_orthogonalGroup hU ε
  have hbary : ∀ i, (U'ᵀ *ᵥ y₀.ofLp) i = 1 / √(n : ℝ) := by
    intro i
    have hlam_i := hε i
    rw [hlam_const i, inner_orthCol_eq_transpose_mulVec] at hlam_i
    dsimp only [U']
    linarith [show 2 / √(n : ℝ) = 2 * (1 / √(n : ℝ)) by ring]
  have hdiag' : ∀ i,
      (U'ᵀ * (ellipsoidCounterexample n)⁻¹ * U') i i =
        (ellipsoidCounterexample n)⁻¹.trace / (n : ℝ) := by
    intro i
    have hf := congrFun (flipCols_transpose_mul_diag U (ellipsoidCounterexample n)⁻¹ ε) i
    change (U'ᵀ * (ellipsoidCounterexample n)⁻¹ * U') i i =
      (Uᵀ * (ellipsoidCounterexample n)⁻¹ * U) i i at hf
    rw [hf, hdiag i]
  exact not_exists_barycentric_diag_eq_of_odd hn hodd ⟨U', hU', hbary, hdiag'⟩

end Counterexamples

/-! ### 2. Sylvester–Hadamard Matrices and Stabiliser Diagonal Equalisation -/

section SylvesterHadamard

/-- Recursive sign matrix of the `k`-th Sylvester–Hadamard matrix on natural indices. -/
private def sylvesterSign : ℕ → ℕ → ℕ → ℝ :=
  Nat.rec (fun _ _ ↦ 1)
    (fun _ ih i j ↦ (if i % 2 = 1 ∧ j % 2 = 1 then -1 else 1) * ih (i / 2) (j / 2))

private lemma sylvesterSign_zero (i j : ℕ) : sylvesterSign 0 i j = 1 := rfl

private lemma sylvesterSign_succ (k i j : ℕ) :
    sylvesterSign (k + 1) i j =
      (if i % 2 = 1 ∧ j % 2 = 1 then -1 else 1) * sylvesterSign k (i / 2) (j / 2) := rfl

private lemma sylvesterSign_zero_left (k j : ℕ) : sylvesterSign k 0 j = 1 := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp [sylvesterSign_succ, ih]

private lemma sylvesterSign_sq (k i j : ℕ) : sylvesterSign k i j ^ 2 = 1 := by
  induction k generalizing i j with
  | zero => simp [sylvesterSign_zero]
  | succ k ih =>
    simp only [sylvesterSign_succ, mul_pow, ih, mul_one]
    split_ifs <;> norm_num

private lemma sylvesterSign_comm (k i j : ℕ) : sylvesterSign k i j = sylvesterSign k j i := by
  induction k generalizing i j with
  | zero => rfl
  | succ k ih => simp only [sylvesterSign_succ, and_comm, ih]

private lemma sum_range_two_mul (m : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ Finset.range (2 * m), f r = ∑ r ∈ Finset.range m, (f (2 * r) + f (2 * r + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma sum_range_sylvesterSign (k i j : ℕ) (hi : i < 2 ^ k) (hj : j < 2 ^ k) :
    ∑ r ∈ Finset.range (2 ^ k), sylvesterSign k i r * sylvesterSign k j r =
      if i = j then ((2 ^ k : ℕ) : ℝ) else 0 := by
  induction k generalizing i j with
  | zero =>
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    simp [sylvesterSign_zero]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [hpow, sum_range_two_mul]
    let si : ℝ := if i % 2 = 1 then -1 else 1
    let sj : ℝ := if j % 2 = 1 then -1 else 1
    have hterm : ∀ r : ℕ,
        sylvesterSign (k + 1) i (2 * r) * sylvesterSign (k + 1) j (2 * r) +
          sylvesterSign (k + 1) i (2 * r + 1) * sylvesterSign (k + 1) j (2 * r + 1) =
          (1 + si * sj) * (sylvesterSign k (i / 2) r * sylvesterSign k (j / 2) r) := by
      intro r
      have heven1 : (2 * r) % 2 = 0 := Nat.mul_mod_right 2 r
      have heven2 : (2 * r) / 2 = r := Nat.mul_div_right r zero_lt_two
      have hodd1 : (2 * r + 1) % 2 = 1 := by omega
      have hodd2 : (2 * r + 1) / 2 = r := by omega
      simp only [sylvesterSign_succ, heven1, heven2, hodd1, hodd2, zero_ne_one, and_false,
        ↓reduceIte, and_true, one_mul, si, sj]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hi2 : i / 2 < 2 ^ k := by omega
    have hj2 : j / 2 < 2 ^ k := by omega
    rw [ih (i / 2) (j / 2) hi2 hj2]
    by_cases hmod : i % 2 = j % 2
    · have h1s : 1 + si * sj = 2 := by
        dsimp only [si, sj]
        rw [hmod]
        split_ifs <;> norm_num
      rw [h1s]
      by_cases hij : i = j
      · subst hij
        simp
      · have hdiv : i / 2 ≠ j / 2 := by omega
        simp [hij, hdiv]
    · have hij : i ≠ j := fun h ↦ hmod (congrArg (· % 2) h)
      have h1s : 1 + si * sj = 0 := by
        dsimp only [si, sj]
        have hcases : (i % 2 = 1 ∧ j % 2 ≠ 1) ∨ (i % 2 ≠ 1 ∧ j % 2 = 1) := by omega
        rcases hcases with ⟨hi1, hj1⟩ | ⟨hi1, hj1⟩ <;> simp [hi1, hj1]
      rw [h1s, zero_mul, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]

/-- Normalized Sylvester–Hadamard matrix of order `2 ^ k` in `Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ`.
-/
@[expose] noncomputable def sylvesterOrthogonal (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ :=
  let sign : ℕ → ℕ → ℕ → ℝ := Nat.rec (fun _ _ ↦ 1)
    (fun _ ih i j ↦ (if i % 2 = 1 ∧ j % 2 = 1 then -1 else 1) * ih (i / 2) (j / 2))
  Matrix.of fun i j ↦ sign k i.val j.val / √((2 ^ k : ℕ) : ℝ)

theorem sylvesterOrthogonal_def (k : ℕ) :
    sylvesterOrthogonal k =
      Matrix.of fun i j ↦
        (Nat.rec (fun _ _ ↦ (1 : ℝ))
          (fun _ ih a b ↦ (if a % 2 = 1 ∧ b % 2 = 1 then -1 else 1) * ih (a / 2) (b / 2))
          k i.val j.val) / √((2 ^ k : ℕ) : ℝ) := rfl

private lemma sylvesterOrthogonal_apply (k : ℕ) (i j : Fin (2 ^ k)) :
    sylvesterOrthogonal k i j = sylvesterSign k i.val j.val / √((2 ^ k : ℕ) : ℝ) := rfl

/-- For every `k : ℕ`, `sylvesterOrthogonal k` belongs to the orthogonal group `O(2 ^ k)`. -/
theorem sylvesterOrthogonal_mem_orthogonalGroup (k : ℕ) :
    sylvesterOrthogonal k ∈ Matrix.orthogonalGroup (Fin (2 ^ k)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext i j
  have hpos : (0 : ℝ) < (2 ^ k : ℕ) := Nat.cast_pos.mpr (Nat.two_pow_pos k)
  rw [Matrix.mul_apply]
  have hterm : ∀ r : Fin (2 ^ k),
      (sylvesterOrthogonal k)ᵀ i r * sylvesterOrthogonal k r j =
        (sylvesterSign k i.val r.val * sylvesterSign k j.val r.val) / ((2 ^ k : ℕ) : ℝ) := by
    intro r
    rw [Matrix.transpose_apply, sylvesterOrthogonal_apply, sylvesterOrthogonal_apply,
      sylvesterSign_comm k r.val i.val, sylvesterSign_comm k r.val j.val, div_mul_div_comm,
      ← sq, Real.sq_sqrt hpos.le]
  simp_rw [hterm, ← Finset.sum_div, Fin.sum_univ_eq_sum_range
    (fun r ↦ sylvesterSign k i.val r * sylvesterSign k j.val r) (2 ^ k)]
  rw [sum_range_sylvesterSign k i.val j.val i.isLt j.isLt]
  by_cases hij : i = j
  · subst hij
    simp
  · have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    simp [hij, hval]

/-- Every entry in row `0` of `sylvesterOrthogonal k` equals `1 / √(2 ^ k)`. -/
theorem sylvesterOrthogonal_zero_row (k : ℕ) (j : Fin (2 ^ k)) :
    sylvesterOrthogonal k ⟨0, Nat.two_pow_pos k⟩ j = 1 / √((2 ^ k : ℕ) : ℝ) := by
  rw [sylvesterOrthogonal_apply, sylvesterSign_zero_left]

/-- Every entry of `sylvesterOrthogonal k` has square `1 / 2 ^ k`. -/
theorem sylvesterOrthogonal_sq (k : ℕ) (i j : Fin (2 ^ k)) :
    (sylvesterOrthogonal k i j) ^ 2 = 1 / ((2 ^ k : ℕ) : ℝ) := by
  rw [sylvesterOrthogonal_apply, div_pow, sylvesterSign_sq,
    Real.sq_sqrt (Nat.cast_nonneg (2 ^ k))]

end SylvesterHadamard

/-! ### 3. Stabiliser Equalisation from Flat Orthogonal Matrices -/

section StabiliserEqualisation

/-- Whenever `1 ≤ n` admits a flat orthogonal matrix `H ∈ O(n)` (`H 0 j = 1 / √n` and
`H i j ^ 2 = 1 / n`), any real symmetric matrix `M` with `M *ᵥ 1 = lam • 1` admits an orthogonal
stabiliser `V ∈ O(n)` (`V *ᵥ 1 = 1`) equalising the diagonal of `Vᵀ * M * V` to `M.trace / n`. -/
theorem exists_mem_orthogonalGroup_stabiliser_diag_eq_const_of_exists_flat
    {n : ℕ} (hn : 1 ≤ n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hH0 : ∀ j, H ⟨0, hn⟩ j = 1 / √(n : ℝ))
    (hHsq : ∀ i j, H i j ^ 2 = 1 / (n : ℝ))
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) {lam : ℝ}
    (hM1 : M *ᵥ (fun _ ↦ (1 : ℝ)) = lam • (fun _ ↦ (1 : ℝ))) :
    ∃ V ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      V *ᵥ (fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) ∧
        ∀ i, (Vᵀ * M * V) i i = M.trace / (n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hsqrt_pos : 0 < √((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn_pos
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) :=
    WithLp.toLp 2 (fun _ ↦ 1 / √((m + 1 : ℕ) : ℝ))
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [e₀, div_pow, one_pow, Real.sq_sqrt hn_pos.le,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel hn_pos.ne'
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])
  have heig : M *ᵥ e₀.ofLp = lam • e₀.ofLp := by
    have he₀_eq : e₀.ofLp = (1 / √((m + 1 : ℕ) : ℝ)) • (fun _ : Fin (m + 1) ↦ (1 : ℝ)) := by
      ext i
      simp [e₀]
    rw [he₀_eq, Matrix.mulVec_smul, hM1, smul_comm]
  obtain ⟨Q, μ, hQ, hQ_last, hQ_diag⟩ :=
    exists_mem_orthogonalGroup_diagonal_and_lastCol_eq (m := m) hM he₀_norm ⟨lam, heig⟩
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 (Fin.last m)
  let H' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun r j ↦ H (σ r) j
  have hH' : H' ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, H', Matrix.of_apply]
    rw [Equiv.sum_comp σ (fun r ↦ H r i * H r j)]
    have hHH := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin (m + 1)) ℝ).mp hH) i) j
    simpa [Matrix.mul_apply] using hHH
  have hH'last : ∀ j, H' (Fin.last m) j = 1 / √((m + 1 : ℕ) : ℝ) := by
    intro j
    simpa [H', σ, Equiv.swap_apply_right] using hH0 j
  have hH'sq : ∀ r j, H' r j ^ 2 = 1 / ((m + 1 : ℕ) : ℝ) := fun r j ↦ hHsq (σ r) j
  have hH'1 : H' *ᵥ (fun _ ↦ (1 : ℝ)) =
      fun r ↦ if r = Fin.last m then √((m + 1 : ℕ) : ℝ) else 0 := by
    ext r
    have horth := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin (m + 1)) ℝ).mp hH') r)
      (Fin.last m)
    rw [Matrix.mul_apply] at horth
    have hmul : ∑ j : Fin (m + 1), H' r j * (H')ᵀ j (Fin.last m) =
        (∑ j : Fin (m + 1), H' r j) * (1 / √((m + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.transpose_apply, hH'last j]
    rw [hmul, Matrix.one_apply] at horth
    simp only [Matrix.mulVec, dotProduct, mul_one]
    by_cases hr : r = Fin.last m
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr h)] at horth ⊢
      have hmul_sqrt := congrArg (· * √((m + 1 : ℕ) : ℝ)) horth
      rw [mul_assoc, one_div_mul_cancel hsqrt_pos.ne', mul_one] at hmul_sqrt
      rwa [one_mul] at hmul_sqrt
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr)] at horth ⊢
      exact (mul_eq_zero.mp horth).resolve_right (one_div_ne_zero hsqrt_pos.ne')
  let V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Q * H'
  have hV : V ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ := mul_mem hQ hH'
  have hV1 : V *ᵥ (fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) := by
    rw [← Matrix.mulVec_mulVec, hH'1]
    ext i
    simp only [Matrix.mulVec, dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    have hQi : Q i (Fin.last m) = e₀ i := by
      have hcol := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v i) hQ_last
      simpa [orthCol_apply] using hcol
    rw [hQi]
    simp only [e₀, one_div_mul_cancel hsqrt_pos.ne']
  have htr_μ : ∑ r : Fin (m + 1), μ r = M.trace := by
    calc
      ∑ r : Fin (m + 1), μ r = (Matrix.diagonal μ).trace := (Matrix.trace_diagonal μ).symm
      _ = (Qᵀ * M * Q).trace := by rw [hQ_diag]
      _ = M.trace := by
        rw [Matrix.trace_mul_comm (Qᵀ * M) Q, ← Matrix.mul_assoc,
          (Matrix.mem_orthogonalGroup_iff (Fin (m + 1)) ℝ).mp hQ, Matrix.one_mul]
  refine ⟨V, hV, hV1, fun i ↦ ?_⟩
  have hconj : Vᵀ * M * V = H'ᵀ * Matrix.diagonal μ * H' := by
    simp only [V, Matrix.transpose_mul, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc H'ᵀ Qᵀ M, Matrix.mul_assoc H'ᵀ (Qᵀ * M) Q, hQ_diag]
  rw [hconj]
  have hdiag_val : (H'ᵀ * Matrix.diagonal μ * H') i i = ∑ r : Fin (m + 1), μ r * H' r i ^ 2 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [hdiag_val]
  simp_rw [hH'sq, ← Finset.sum_mul, htr_μ, mul_one_div]

/-- Specialization of stabiliser diagonal equalisation to every power-of-two order `n = 2 ^ k`.
-/
theorem exists_mem_orthogonalGroup_stabiliser_diag_eq_const_pow_two
    {k : ℕ} {M : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ} (hM : M.IsHermitian) {lam : ℝ}
    (hM1 : M *ᵥ (fun _ ↦ (1 : ℝ)) = lam • (fun _ ↦ (1 : ℝ))) :
    ∃ V ∈ Matrix.orthogonalGroup (Fin (2 ^ k)) ℝ,
      V *ᵥ (fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) ∧
        ∀ i, (Vᵀ * M * V) i i = M.trace / ((2 ^ k : ℕ) : ℝ) :=
  exists_mem_orthogonalGroup_stabiliser_diag_eq_const_of_exists_flat
    (Nat.one_le_two_pow)
    (sylvesterOrthogonal_mem_orthogonalGroup k)
    (sylvesterOrthogonal_zero_row k)
    (sylvesterOrthogonal_sq k)
    hM hM1

end StabiliserEqualisation

/-! ### 4. Barycentric Bases and Repaired Higher-Dimensional Attainment -/

section RepairedAttainment

/-- Any unit vector `y₀` in `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`) admits a barycentric orthogonal
matrix `U₀ ∈ O(n)` satisfying `(U₀ᵀ *ᵥ y₀.ofLp) i = 1 / √n` for all `i`. -/
private lemma exists_barycentric_orthogonal {n : ℕ} (hn : 1 ≤ n)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : ‖y₀‖ = 1) :
    ∃ U₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      ∀ i, (U₀ᵀ *ᵥ y₀.ofLp) i = 1 / √(n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) :=
    WithLp.toLp 2 (fun _ ↦ 1 / √((m + 1 : ℕ) : ℝ))
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [e₀, div_pow, one_pow, Real.sq_sqrt hn_pos.le,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel hn_pos.ne'
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])
  let I₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := 1
  have hI₁ : I₁.IsHermitian := by
    ext i j
    simp [I₁, Matrix.one_apply, eq_comm]
  obtain ⟨Q, _, hQ, hQ_last, _⟩ :=
    exists_mem_orthogonalGroup_diagonal_and_lastCol_eq (m := m) hI₁ hy₀ ⟨1, by simp [I₁]⟩
  obtain ⟨W, _, hW, hW_last, _⟩ :=
    exists_mem_orthogonalGroup_diagonal_and_lastCol_eq (m := m) hI₁ he₀_norm ⟨1, by simp [I₁]⟩
  have hWT : Wᵀ ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    simpa using (Matrix.mem_orthogonalGroup_iff (Fin (m + 1)) ℝ).mp hW
  let U₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Q * Wᵀ
  have hU₀ : U₀ ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ := mul_mem hQ hWT
  have hQy₀ : Qᵀ *ᵥ y₀.ofLp = fun r ↦ if r = Fin.last m then 1 else 0 := by
    ext r
    rw [← inner_orthCol_eq_transpose_mulVec, ← hQ_last, inner_orthCol_eq,
      (Matrix.mem_orthogonalGroup_iff' (Fin (m + 1)) ℝ).mp hQ, Matrix.one_apply]
  refine ⟨U₀, hU₀, fun i ↦ ?_⟩
  rw [show U₀ᵀ = W * Qᵀ from by simp [U₀, Matrix.transpose_mul], ← Matrix.mulVec_mulVec, hQy₀]
  simp only [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  have hWi : W i (Fin.last m) = e₀ i := by
    have hcol := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v i) hW_last
    simpa [orthCol_apply] using hcol
  rw [hWi]

/-- Helper connecting a barycentric equal-diagonal frame `U ∈ O(n)` to an inscribed
`CentredParallelepiped n` through `x₀` attaining `maxTotalFacetArea n A`. -/
private lemma exists_inscribed_hasVertex_totalFacetArea_eq_of_barycentric_diag_eq
    {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ellipsoid A)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hU_bary : ∀ i, (Uᵀ *ᵥ ((CFC.sqrt A)⁻¹.toEuclideanLin x₀).ofLp) i = 1 / √(n : ℝ))
    (hU_diag : ∀ i, (Uᵀ * A⁻¹ * U) i i = A⁻¹.trace / (n : ℝ)) :
    ∃ P : CentredParallelepiped n,
      P.IsInscribed (ellipsoid A) ∧ P.HasVertex x₀ ∧ P.totalFacetArea = maxTotalFacetArea n A := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let lam : Fin n → ℝ := fun _ ↦ 2 / √(n : ℝ)
  have hlam : ∀ i, 0 < lam i := fun _ ↦ div_pos zero_lt_two (Real.sqrt_pos.mpr hn_pos)
  have hsum4 : ∑ i : Fin n, lam i ^ 2 = 4 := by
    simp only [lam, div_pow, Real.sq_sqrt hn_pos.le, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hn_pos.ne']
    norm_num
  let P := (CentredParallelepiped.ofOrthotope U hU lam hlam).mapLinearEquiv
    ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv
  have hP : P.IsInscribed (ellipsoid A) :=
    (CentredParallelepiped.isInscribed_ellipsoid_iff_exists_ofOrthotope hA P).mpr
      ⟨U, hU, lam, hlam, hsum4, rfl⟩
  have hvx : P.HasVertex x₀ := by
    rw [CentredParallelepiped.hasVertex_mapLinearEquiv_iff, cfcSqrt_linearEquiv_symm_apply hA,
      CentredParallelepiped.hasVertex_ofOrthotope_iff]
    refine ⟨fun _ ↦ true, fun i ↦ ?_⟩
    rw [show orthCol (flipCols U fun _ ↦ true) i = orthCol U i by simp,
      inner_orthCol_eq_transpose_mulVec, hU_bary i]
    dsimp only [lam]
    ring
  have hmax : P.totalFacetArea = maxTotalFacetArea n A := by
    rcases (by omega : n = 2 ∨ (n = 1 ∨ 3 ≤ n)) with rfl | hn13
    · refine (totalFacetArea_eq_maxTotalFacetArea_iff_fin_two hA hP).mpr
        ⟨U, hU, lam, hlam, hsum4, ?_, rfl⟩
      rw [hU_diag 0, hU_diag 1]
    · exact (totalFacetArea_eq_maxTotalFacetArea_iff hn13 hA hP).mpr
        ⟨U, hU, lam, hlam, fun _ ↦ rfl, hU_diag, rfl⟩
  exact ⟨P, hP, hvx, hmax⟩

/-- For power-of-two orders `n = 2 ^ k` (cf. `\label{sec:restricted}`): whenever
`y₀ = (CFC.sqrt A)⁻¹ x₀` is an eigenvector of `A⁻¹`, there exists a barycentric orthogonal frame
`U ∈ O(2 ^ k)` equalising the diagonal of `Uᵀ * A⁻¹ * U`. -/
theorem exists_barycentric_diag_eq_of_eigenvector_pow_two {k : ℕ}
    {A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin (2 ^ k))} (hx₀ : x₀ ∈ ellipsoid A)
    (heig : ∃ μ : ℝ, A⁻¹ *ᵥ ((CFC.sqrt A)⁻¹.toEuclideanLin x₀).ofLp =
      μ • ((CFC.sqrt A)⁻¹.toEuclideanLin x₀).ofLp) :
    ∃ U ∈ Matrix.orthogonalGroup (Fin (2 ^ k)) ℝ,
      (∀ i, (Uᵀ *ᵥ ((CFC.sqrt A)⁻¹.toEuclideanLin x₀).ofLp) i = 1 / √((2 ^ k : ℕ) : ℝ)) ∧
      (∀ i, (Uᵀ * A⁻¹ * U) i i = A⁻¹.trace / ((2 ^ k : ℕ) : ℝ)) := by
  let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
  have hy₀ : ‖y₀‖ = 1 :=
    mem_sphere_zero_iff_norm.mp ((mem_ellipsoid_iff_inv_sqrt_mem_sphere hA x₀).mp hx₀)
  have hn_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos k)
  have hsqrt_pos : 0 < √((2 ^ k : ℕ) : ℝ) := Real.sqrt_pos.mpr hn_pos
  obtain ⟨U₀, hU₀, hU₀_bary⟩ := exists_barycentric_orthogonal Nat.one_le_two_pow hy₀
  obtain ⟨μ, hμ⟩ := heig
  let M : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ := U₀ᵀ * A⁻¹ * U₀
  have hM : M.IsHermitian := by
    have hinv_symm : (A⁻¹).IsHermitian := hA.inv.isHermitian
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_mul U₀ hinv_symm
  have hU₀T_y₀ : U₀ᵀ *ᵥ y₀.ofLp =
      (1 / √((2 ^ k : ℕ) : ℝ)) • (fun _ : Fin (2 ^ k) ↦ (1 : ℝ)) := by
    ext i
    simp [hU₀_bary i]
  have hU₀_ones : U₀ *ᵥ (fun _ ↦ (1 : ℝ)) = √((2 ^ k : ℕ) : ℝ) • y₀.ofLp := by
    have hmul := congrArg (U₀ *ᵥ ·) hU₀T_y₀
    rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff (Fin (2 ^ k)) ℝ).mp hU₀,
      Matrix.one_mulVec, Matrix.mulVec_smul] at hmul
    have hmul2 := congrArg (√((2 ^ k : ℕ) : ℝ) • ·) hmul
    rw [smul_smul, mul_one_div_cancel hsqrt_pos.ne', one_smul] at hmul2
    exact hmul2.symm
  have hM1 : M *ᵥ (fun _ ↦ (1 : ℝ)) = μ • (fun _ ↦ (1 : ℝ)) := by
    have hμ' : A⁻¹ *ᵥ y₀.ofLp = μ • y₀.ofLp := hμ
    calc
      M *ᵥ (fun _ ↦ (1 : ℝ))
          = (U₀ᵀ * A⁻¹) *ᵥ (U₀ *ᵥ (fun _ ↦ (1 : ℝ))) := by
            dsimp only [M]
            rw [Matrix.mulVec_mulVec]
      _ = (U₀ᵀ * A⁻¹) *ᵥ (√((2 ^ k : ℕ) : ℝ) • y₀.ofLp) := by rw [hU₀_ones]
      _ = √((2 ^ k : ℕ) : ℝ) • (U₀ᵀ *ᵥ (A⁻¹ *ᵥ y₀.ofLp)) := by
            rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = √((2 ^ k : ℕ) : ℝ) • (U₀ᵀ *ᵥ (μ • y₀.ofLp)) := by rw [hμ']
      _ = (√((2 ^ k : ℕ) : ℝ) * μ) • (U₀ᵀ *ᵥ y₀.ofLp) := by
            rw [Matrix.mulVec_smul, smul_smul]
      _ = (√((2 ^ k : ℕ) : ℝ) * μ) •
            ((1 / √((2 ^ k : ℕ) : ℝ)) • (fun _ : Fin (2 ^ k) ↦ (1 : ℝ))) := by
            rw [hU₀T_y₀]
      _ = μ • (fun _ : Fin (2 ^ k) ↦ (1 : ℝ)) := by
            rw [smul_smul]
            congr 1
            field_simp [hsqrt_pos.ne']
  obtain ⟨V, hV, hV1, hV_diag⟩ :=
    exists_mem_orthogonalGroup_stabiliser_diag_eq_const_pow_two hM hM1
  let U : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ := U₀ * V
  have hU : U ∈ Matrix.orthogonalGroup (Fin (2 ^ k)) ℝ := mul_mem hU₀ hV
  have hVT1 : Vᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) := by
    calc
      Vᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = Vᵀ *ᵥ (V *ᵥ (fun _ ↦ (1 : ℝ))) := by rw [hV1]
      _ = (Vᵀ * V) *ᵥ (fun _ ↦ (1 : ℝ)) := Matrix.mulVec_mulVec _ _ _
      _ = (fun _ ↦ (1 : ℝ)) := by
        rw [(Matrix.mem_orthogonalGroup_iff' (Fin (2 ^ k)) ℝ).mp hV, Matrix.one_mulVec]
  have hU_bary : ∀ i, (Uᵀ *ᵥ y₀.ofLp) i = 1 / √((2 ^ k : ℕ) : ℝ) := by
    intro i
    rw [show Uᵀ = Vᵀ * U₀ᵀ from Matrix.transpose_mul U₀ V, ← Matrix.mulVec_mulVec, hU₀T_y₀,
      Matrix.mulVec_smul, hVT1]
    simp
  have hM_tr : M.trace = A⁻¹.trace := by
    dsimp only [M]
    rw [Matrix.trace_mul_comm (U₀ᵀ * A⁻¹) U₀, ← Matrix.mul_assoc,
      (Matrix.mem_orthogonalGroup_iff (Fin (2 ^ k)) ℝ).mp hU₀, Matrix.one_mul]
  have hU_diag : ∀ i, (Uᵀ * A⁻¹ * U) i i = A⁻¹.trace / ((2 ^ k : ℕ) : ℝ) := by
    intro i
    have hconj : Uᵀ * A⁻¹ * U = Vᵀ * M * V := by
      simp only [U, M, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hconj, hV_diag i, hM_tr]
  exact ⟨U, hU, hU_bary, hU_diag⟩

/-- For power-of-two orders `n = 2 ^ k` (cf. `\label{sec:restricted}`): whenever
`y₀ = (CFC.sqrt A)⁻¹ x₀` is an eigenvector of `A⁻¹`, there exists an inscribed centred
parallelepiped having `x₀` as a vertex and attaining `maxTotalFacetArea (2 ^ k) A`. -/
theorem exists_inscribed_hasVertex_totalFacetArea_eq_of_eigenvector_pow_two {k : ℕ}
    {A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin (2 ^ k))} (hx₀ : x₀ ∈ ellipsoid A)
    (heig : ∃ μ : ℝ, A⁻¹ *ᵥ ((CFC.sqrt A)⁻¹.toEuclideanLin x₀).ofLp =
      μ • ((CFC.sqrt A)⁻¹.toEuclideanLin x₀).ofLp) :
    ∃ P : CentredParallelepiped (2 ^ k),
      P.IsInscribed (ellipsoid A) ∧
      P.HasVertex x₀ ∧
      P.totalFacetArea = maxTotalFacetArea (2 ^ k) A := by
  obtain ⟨U, hU, hU_bary, hU_diag⟩ :=
    exists_barycentric_diag_eq_of_eigenvector_pow_two hA hx₀ heig
  exact exists_inscribed_hasVertex_totalFacetArea_eq_of_barycentric_diag_eq
    Nat.one_le_two_pow hA hx₀ hU hU_bary hU_diag

/-- For `1 ≤ n`, if `y₀ = (CFC.sqrt A)⁻¹ x₀` is an eigenvector of `A⁻¹` and `A⁻¹` acts as a
scalar multiple of the identity on the orthogonal complement of `y₀`, then there exists an
inscribed centred parallelepiped having `x₀` as a vertex and attaining
`maxTotalFacetArea n A`. -/
theorem exists_inscribed_hasVertex_totalFacetArea_eq_of_eigenvector_scalar_perp_ge_one
    {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ellipsoid A)
    (heig : ∃ μ₁ : ℝ, A⁻¹ *ᵥ ((CFC.sqrt A)⁻¹.toEuclideanLin x₀).ofLp =
      μ₁ • ((CFC.sqrt A)⁻¹.toEuclideanLin x₀).ofLp)
    (hperp : ∃ μ₂ : ℝ, ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪(CFC.sqrt A)⁻¹.toEuclideanLin x₀, v⟫_ℝ = 0 → A⁻¹ *ᵥ v.ofLp = μ₂ • v.ofLp) :
    ∃ P : CentredParallelepiped n,
      P.IsInscribed (ellipsoid A) ∧
      P.HasVertex x₀ ∧
      P.totalFacetArea = maxTotalFacetArea n A := by
  let y₀ := (CFC.sqrt A)⁻¹.toEuclideanLin x₀
  have hy₀ : ‖y₀‖ = 1 :=
    mem_sphere_zero_iff_norm.mp ((mem_ellipsoid_iff_inv_sqrt_mem_sphere hA x₀).mp hx₀)
  have hy₀_sq : ⟪y₀, y₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hy₀, one_pow]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨μ₁, hμ₁⟩ := heig
  obtain ⟨μ₂, hμ₂⟩ := hperp
  obtain ⟨U₀, hU₀, hU₀_bary⟩ := exists_barycentric_orthogonal hn hy₀
  have hdiag_const : ∀ i : Fin n,
      (U₀ᵀ * A⁻¹ * U₀) i i = (1 / (n : ℝ)) * μ₁ + (1 - 1 / (n : ℝ)) * μ₂ := by
    intro i
    let uᵢ := orthCol U₀ i
    let c : ℝ := 1 / √(n : ℝ)
    let wᵢ : EuclideanSpace ℝ (Fin n) := uᵢ - c • y₀
    have hinner_uy : ⟪uᵢ, y₀⟫_ℝ = c := by
      rw [inner_orthCol_eq_transpose_mulVec]
      exact hU₀_bary i
    have hinner_yu : ⟪y₀, uᵢ⟫_ℝ = c := by
      rw [real_inner_comm]
      exact hinner_uy
    have hw_orth : ⟪y₀, wᵢ⟫_ℝ = 0 := by
      simp only [wᵢ, inner_sub_right, real_inner_smul_right, hinner_yu, hy₀_sq, mul_one, sub_self]
    have hu_sq : ⟪uᵢ, uᵢ⟫_ℝ = 1 := by
      rw [inner_orthCol_eq, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU₀,
        Matrix.one_apply_eq]
    have hw_sq : ⟪wᵢ, wᵢ⟫_ℝ = 1 - 1 / (n : ℝ) := by
      have hc_sq : c ^ 2 = 1 / (n : ℝ) := by
        dsimp only [c]
        rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le]
      calc
        ⟪uᵢ - c • y₀, uᵢ - c • y₀⟫_ℝ
            = ⟪uᵢ, uᵢ⟫_ℝ - 2 * c * ⟪uᵢ, y₀⟫_ℝ + c ^ 2 * ⟪y₀, y₀⟫_ℝ := by
              rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
                real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
                real_inner_comm y₀ uᵢ]
              ring
        _ = 1 - c ^ 2 := by rw [hu_sq, hinner_uy, hy₀_sq]; ring
        _ = 1 - 1 / (n : ℝ) := by rw [hc_sq]
    have hAy : A⁻¹.toEuclideanLin y₀ = μ₁ • y₀ := by
      ext k
      exact congrFun hμ₁ k
    have hAw : A⁻¹.toEuclideanLin wᵢ = μ₂ • wᵢ := by
      ext k
      exact congrFun (hμ₂ wᵢ hw_orth) k
    have hu_decomp : uᵢ = c • y₀ + wᵢ := by
      dsimp only [wᵢ]
      abel
    have hAu : A⁻¹.toEuclideanLin uᵢ = (c * μ₁) • y₀ + μ₂ • wᵢ := by
      conv_lhs => rw [hu_decomp]
      rw [map_add, map_smul, hAy, hAw, smul_smul]
    have hquad : (U₀ᵀ * A⁻¹ * U₀) i i = ⟪uᵢ, A⁻¹.toEuclideanLin uᵢ⟫_ℝ := by
      simp only [uᵢ, Matrix.mul_apply, Matrix.transpose_apply, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, orthCol_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    have hw_orth' : ⟪wᵢ, y₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact hw_orth
    have hc_sq : c ^ 2 = 1 / (n : ℝ) := by
      dsimp only [c]
      rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le]
    calc
      (U₀ᵀ * A⁻¹ * U₀) i i = ⟪uᵢ, A⁻¹.toEuclideanLin uᵢ⟫_ℝ := hquad
      _ = ⟪c • y₀ + wᵢ, (c * μ₁) • y₀ + μ₂ • wᵢ⟫_ℝ := by
            nth_rw 1 [hu_decomp]
            rw [hAu]
      _ = c * ((c * μ₁) * 1) + c * (μ₂ * 0) + ((c * μ₁) * 0 + μ₂ * (1 - 1 / (n : ℝ))) := by
            simp only [inner_add_left, inner_add_right, real_inner_smul_left,
              real_inner_smul_right, hy₀_sq, hw_orth, hw_orth', hw_sq]
            ring
      _ = c ^ 2 * μ₁ + (1 - 1 / (n : ℝ)) * μ₂ := by ring
      _ = (1 / (n : ℝ)) * μ₁ + (1 - 1 / (n : ℝ)) * μ₂ := by rw [hc_sq]
  have htr : A⁻¹.trace = (n : ℝ) * ((1 / (n : ℝ)) * μ₁ + (1 - 1 / (n : ℝ)) * μ₂) := by
    calc
      A⁻¹.trace = (U₀ᵀ * A⁻¹ * U₀).trace := by
        rw [Matrix.trace_mul_comm (U₀ᵀ * A⁻¹) U₀, ← Matrix.mul_assoc,
          (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU₀, Matrix.one_mul]
      _ = ∑ i : Fin n, (U₀ᵀ * A⁻¹ * U₀) i i := rfl
      _ = ∑ _i : Fin n, ((1 / (n : ℝ)) * μ₁ + (1 - 1 / (n : ℝ)) * μ₂) :=
        Finset.sum_congr rfl fun i _ ↦ hdiag_const i
      _ = (n : ℝ) * ((1 / (n : ℝ)) * μ₁ + (1 - 1 / (n : ℝ)) * μ₂) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hU₀_diag : ∀ i : Fin n, (U₀ᵀ * A⁻¹ * U₀) i i = A⁻¹.trace / (n : ℝ) := fun i ↦ by
    rw [hdiag_const i, htr, mul_div_cancel_left₀ _ hn_pos.ne']
  exact exists_inscribed_hasVertex_totalFacetArea_eq_of_barycentric_diag_eq
    hn hA hx₀ hU₀ hU₀_bary hU₀_diag

/-- For `3 ≤ n`, if `y₀ = (CFC.sqrt A)⁻¹ x₀` is an eigenvector of `A⁻¹` and `A⁻¹` acts as a
scalar multiple of the identity on the orthogonal complement of `y₀`, then there exists an
inscribed centred parallelepiped having `x₀` as a vertex and attaining
`maxTotalFacetArea n A`. -/
theorem exists_inscribed_hasVertex_totalFacetArea_eq_of_eigenvector_scalar_perp
    {n : ℕ} (hn : 3 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ellipsoid A)
    (heig : ∃ μ₁ : ℝ, A⁻¹ *ᵥ ((CFC.sqrt A)⁻¹.toEuclideanLin x₀).ofLp =
      μ₁ • ((CFC.sqrt A)⁻¹.toEuclideanLin x₀).ofLp)
    (hperp : ∃ μ₂ : ℝ, ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪(CFC.sqrt A)⁻¹.toEuclideanLin x₀, v⟫_ℝ = 0 → A⁻¹ *ᵥ v.ofLp = μ₂ • v.ofLp) :
    ∃ P : CentredParallelepiped n,
      P.IsInscribed (ellipsoid A) ∧
      P.HasVertex x₀ ∧
      P.totalFacetArea = maxTotalFacetArea n A :=
  exists_inscribed_hasVertex_totalFacetArea_eq_of_eigenvector_scalar_perp_ge_one
    (by omega) hA hx₀ heig hperp

end RepairedAttainment

end Papers.arxiv_2510_16488
