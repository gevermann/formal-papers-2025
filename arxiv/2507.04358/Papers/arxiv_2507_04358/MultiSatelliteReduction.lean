module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Y. Alfakih, "A note on Global
   Positioning System (GPS) and Euclidean distance matrices", arXiv:2507.04358 (v1),
   https://arxiv.org/abs/2507.04358. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04358.EuclideanDistanceMatrix

import Mathlib.Analysis.Matrix.PosDef

/-!
# Multi-Satellite GPS Localization: Projected Gram Eigenbasis and Gale Reductions

This module formalizes the general multi-satellite algebraic reductions in Section 4 (lines
541–658) of A. Y. Alfakih, *"A Note on Global Positioning System (GPS) and Euclidean Distance
Matrices"* (`arXiv:2507.04358v1`), under standard Lean axioms.

For `n` origin-centered satellites affinely spanning `ℝ^r`, we construct the partitioned orthogonal
eigenbasis `[W  U]` of the `(n - 1) × (n - 1)` projected Gram matrix `X`, perform the `3 × 3` block
orthogonal and shear congruences on the Helmert-bordered matrix, and characterize pseudorange
self-consistency and global GPS optimality via any Gale matrix `Z` together with the quadratic
functional `κ_n(y)`. Eliminating the Gale constraint via `y - b = P x + s e` yields two equivalent
optimization formulations: an unconstrained quartic minimization (equivalent to nonlinear least
squares over receiver positions) and a quadratically constrained quadratic program (QCQP).

## Main declarations

- `Papers.«arxiv-2507.04358».exists_ordered_spectral_decomp`,
  `Papers.«arxiv-2507.04358».exists_isProjectedGramEigenbasis`,
  `Papers.«arxiv-2507.04358».IsProjectedGramEigenbasis.pinv_eq`: constructive partitioned
  orthogonal eigenbasis `[W  U]` of `projectedGram (distMatrix p) V` and its Moore–Penrose
  pseudoinverse formula `X† = W Δ⁻¹ Wᵀ`.
- `Papers.«arxiv-2507.04358».eigenBorderOrthogonal`, `Papers.«arxiv-2507.04358».eigenBorderMatrix`,
  `Papers.«arxiv-2507.04358».eigenBorderShear`,
  `Papers.«arxiv-2507.04358».eigenBorderShearedMatrix`,
  `Papers.«arxiv-2507.04358».posSemidef_and_rank_helmertBorderMatrix_iff`: `3 × 3` block orthogonal
  and shear congruences reducing the PSD rank-`r` border condition to linear Gale and scalar
  Schur-complement equations.
- `Papers.«arxiv-2507.04358».isSelfConsistent_iff_gale_and_kappa`,
  `Papers.«arxiv-2507.04358».isOptimalGPS_iff_isOptimalGaleKappa`: self-consistency and GPS
  optimality criteria in terms of any Gale matrix `Z` and `kappa n B`.
- `Papers.«arxiv-2507.04358».kappa_of_sub_diag_eq_configMatrix_add_smul`,
  `Papers.«arxiv-2507.04358».norm_sub_sq_eq_qcqpObjective5_add`,
  `Papers.«arxiv-2507.04358».isSelfConsistent_quarticOptimalY`,
  `Papers.«arxiv-2507.04358».isOptimalQuartic_iff_isOptimalGPS`,
  `Papers.«arxiv-2507.04358».nlpObjective_eq_quarticObjective_neg_two_smul`,
  `Papers.«arxiv-2507.04358».isOptimalNLP_iff_isOptimalQuartic`,
  `Papers.«arxiv-2507.04358».isOptimalQCQP5_iff_isOptimalGPS`: Gale parameterization and
  equivalences with the unconstrained quartic, nonlinear least-squares, and QCQP formulations.

## Source correspondence

Corresponds to Section 4 (lines 541–658) of `gps.tex`
(`arXiv:2507.04358v1`):
- Lines 543–612 (`\label{mat1n}`, `\label{eqs1n}`, `\label{prob3n}`):
  `exists_isProjectedGramEigenbasis`, `eigenBorderOrthogonal`, `eigenBorderMatrix`,
  `eigenBorderShear`, `eigenBorderShearedMatrix`, `posSemidef_and_rank_helmertBorderMatrix_iff`,
  `IsProjectedGramEigenbasis.pinv_eq`, `isSelfConsistent_iff_gale_and_kappa`,
  `isOptimalGPS_iff_isOptimalGaleKappa`.
- Lines 614–658 (`\label{prob4n}`, `\label{prob5n}`, and bridge to `\label{nlp}` at lines 185–187):
  `kappa_of_sub_diag_eq_configMatrix_add_smul`, `norm_sub_sq_eq_qcqpObjective5_add`,
  `norm_quarticOptimalY_sub_sq`, `isSelfConsistent_quarticOptimalY`,
  `isOptimalQuartic_iff_isOptimalGPS`, `nlpObjective_eq_quarticObjective_neg_two_smul`,
  `isOptimalNLP_iff_isOptimalQuartic`, `isOptimalQCQP5_iff_isOptimalGPS`.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2507_04358

private lemma conjTranspose_real {α β : Type*} (A : Matrix α β ℝ) : Aᴴ = Aᵀ := by
  ext i j; simp

private lemma norm_sq_eq_dotProduct {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    ‖x‖ ^ 2 = dotProduct x.ofLp x.ofLp := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [dotProduct, sq]

private lemma mul_eq_one_symm {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℝ} (h : A * B = 1) : B * A = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl α)).mp h

private lemma nonsing_inv_mul_of_isUnit {α : Type*} [Fintype α] [DecidableEq α]
    {G : Matrix α α ℝ} (hG : IsUnit G) : G⁻¹ * G = 1 :=
  Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det G).mp hG)

private lemma mul_nonsing_inv_of_isUnit {α : Type*} [Fintype α] [DecidableEq α]
    {G : Matrix α α ℝ} (hG : IsUnit G) : G * G⁻¹ = 1 :=
  Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hG)

/-! ### Ordered spectral decomposition helper for real symmetric matrices -/

/-- Every real Hermitian `m × m` matrix `A` admits an orthogonal matrix `O` and an antitone
eigenvalue tuple `μ : Fin m → ℝ` such that `A = O * Matrix.diagonal μ * Oᵀ`. -/
theorem exists_ordered_spectral_decomp {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) :
    ∃ (O : Matrix (Fin m) (Fin m) ℝ) (μ : Fin m → ℝ),
      Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧ A = O * Matrix.diagonal μ * Oᵀ ∧ Antitone μ := by
  let e₀ : Fin m ≃ Fin (Fintype.card (Fin m)) := finCongr (Fintype.card_fin m).symm
  let e₁ : Fin (Fintype.card (Fin m)) ≃ Fin m :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  let σ : Fin m ≃ Fin m := e₀.trans e₁
  let U : Matrix (Fin m) (Fin m) ℝ := hA.eigenvectorUnitary
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin m) ℝ := (hA.eigenvectorUnitary).2
  rw [Matrix.mem_unitaryGroup_iff] at hU_mem
  have hU_star : star U = Uᵀ := by rw [Matrix.star_eq_conjTranspose, conjTranspose_real]
  have hUU : U * Uᵀ = 1 := by rwa [← hU_star]
  have hUTU : Uᵀ * U = 1 := mul_eq_one_symm hUU
  let O : Matrix (Fin m) (Fin m) ℝ := U.submatrix id σ
  let μ : Fin m → ℝ := fun i ↦ hA.eigenvalues₀ (e₀ i)
  have hμ_eq : ∀ i : Fin m, μ i = hA.eigenvalues (σ i) := by
    intro i
    simp [μ, σ, e₁, Matrix.IsHermitian.eigenvalues]
  have hOTO : Oᵀ * O = 1 := by
    have h1 : Oᵀ * O = (Uᵀ * U).submatrix σ σ := by
      ext i j; simp [O, Matrix.mul_apply]
    rw [h1, hUTU]
    ext i j; simp [Matrix.one_apply]
  have hOOT : O * Oᵀ = 1 := mul_eq_one_symm hOTO
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    have hs := hA.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, hU_star, Function.comp_def] using hs
  have hdiag_sub : Matrix.diagonal μ = (Matrix.diagonal hA.eigenvalues).submatrix σ σ := by
    ext i j
    simp [Matrix.diagonal_apply, σ.injective.eq_iff, hμ_eq]
  have hA_eq : A = O * Matrix.diagonal μ * Oᵀ := by
    have hOT : Oᵀ = (Uᵀ).submatrix σ id := rfl
    rw [hspec, hdiag_sub, hOT]
    dsimp only [O]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have hanti : Antitone μ := fun i j hij ↦ hA.eigenvalues₀_antitone (by simpa [e₀] using hij)
  exact ⟨O, μ, hOTO, hOOT, hA_eq, hanti⟩

private lemma filter_antitone_pos_eq {m r : ℕ} (hr : r ≤ m) {μ : Fin m → ℝ}
    (hanti : Antitone μ) (hnn : ∀ i, 0 ≤ μ i)
    (hcard : (Finset.univ.filter (fun i : Fin m ↦ μ i ≠ 0)).card = r) :
    ∀ i : Fin m, (μ i ≠ 0) ↔ i.1 < r := by
  let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ μ i ≠ 0)
  let T : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i.1 < r)
  let emb : Fin r ↪ Fin m :=
    ⟨fun k ↦ ⟨k.1, by omega⟩, fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
  have hT_eq : T = Finset.map emb Finset.univ := by
    ext i
    simp only [T, emb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
  have hT_card : T.card = r := by rw [hT_eq, Finset.card_map, Finset.card_fin]
  have hsub : S ⊆ T := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hj_ge
    have hμj_pos : 0 < μ j := lt_of_le_of_ne (hnn j) (Ne.symm hj.2)
    have hT_sub : insert j T ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · exact Finset.mem_filter.mpr hj
      · rw [Finset.mem_filter] at hxT ⊢
        have hxj : x ≤ j := Fin.le_def.mpr (by omega)
        have hpos : 0 < μ x := lt_of_lt_of_le hμj_pos (hanti hxj)
        exact ⟨Finset.mem_univ _, hpos.ne'⟩
    have hj_not_T : j ∉ T := by simp [T, hj_ge]
    have hcard_le := Finset.card_le_card hT_sub
    rw [Finset.card_insert_of_notMem hj_not_T, hT_card, hcard] at hcard_le
    omega
  have hST : S = T := Finset.eq_of_subset_of_card_le hsub (by rw [hT_card, hcard])
  intro i
  simpa [S, T] using congr_arg (i ∈ ·) hST

/-! ### Section 4.1: Projected Gram eigenbasis `[W  U]` and `3 × 3` block congruences -/

/-- Every `m × m` positive semidefinite real matrix `X` of rank `r ≤ m` admits a partitioned
orthogonal eigenbasis `(W, U, δ)` satisfying `IsProjectedGramEigenbasis X W U δ`. -/
theorem exists_isProjectedGramEigenbasis_of_posSemidef {m r : ℕ}
    {X : Matrix (Fin m) (Fin m) ℝ} (hr : r ≤ m) (hPSD : X.PosSemidef) (hrank : X.rank = r) :
    ∃ (W : Matrix (Fin m) (Fin r) ℝ) (U : Matrix (Fin m) (Fin (m - r)) ℝ) (δ : Fin r → ℝ),
      IsProjectedGramEigenbasis X W U δ := by
  obtain ⟨O, μ, hOTO, hOOT, hX_eq, hanti⟩ := exists_ordered_spectral_decomp hPSD.isHermitian
  have hdiag_eq : Oᵀ * X * O = Matrix.diagonal μ := by
    calc Oᵀ * X * O = (Oᵀ * O) * Matrix.diagonal μ * (Oᵀ * O) := by
          rw [hX_eq]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal μ := by rw [hOTO, Matrix.one_mul, Matrix.mul_one]
  have hnn : ∀ i : Fin m, 0 ≤ μ i := by
    intro i
    have hdiag_psd : (Matrix.diagonal μ).PosSemidef := by
      rw [← hdiag_eq]
      exact (posSemidef_transpose_mul_self_iff hOOT).mpr hPSD
    simpa [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Pi.single_apply] using
      hdiag_psd.dotProduct_mulVec_nonneg (Pi.single i 1)
  have hcard : (Finset.univ.filter (fun i : Fin m ↦ μ i ≠ 0)).card = r := by
    have hr1 : X.rank = (Matrix.diagonal μ).rank := by
      rw [hX_eq, rank_mul_transpose_self hOTO]
    rw [hrank, Matrix.rank_diagonal, Fintype.card_subtype] at hr1
    exact hr1.symm
  have hiff := filter_antitone_pos_eq hr hanti hnn hcard
  let e : Fin r ⊕ Fin (m - r) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  have he_inl (k : Fin r) : (e (Sum.inl k)).1 = k.1 := by simp [e]
  have he_inr (k : Fin (m - r)) : (e (Sum.inr k)).1 = r + k.1 := by simp [e]
  let W : Matrix (Fin m) (Fin r) ℝ := O.submatrix id (fun k ↦ e (Sum.inl k))
  let U : Matrix (Fin m) (Fin (m - r)) ℝ := O.submatrix id (fun k ↦ e (Sum.inr k))
  let δ : Fin r → ℝ := fun k ↦ μ (e (Sum.inl k))
  have hfrom : Matrix.fromCols W U = O.submatrix id e := by
    ext i c
    rcases c with k | k <;> rfl
  have hQ1 : (Matrix.fromCols W U)ᵀ * Matrix.fromCols W U = 1 := by
    rw [hfrom]
    have h1 : (O.submatrix id e)ᵀ * O.submatrix id e = (Oᵀ * O).submatrix e e := by
      ext c₁ c₂
      simp [Matrix.mul_apply]
    rw [h1, hOTO]
    ext c₁ c₂
    simp [Matrix.one_apply]
  have hQ2 : Matrix.fromCols W U * (Matrix.fromCols W U)ᵀ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv e).mp hQ1
  have hδ_pos : ∀ k : Fin r, 0 < δ k := by
    intro k
    have hne : μ (e (Sum.inl k)) ≠ 0 := (hiff _).mpr (by rw [he_inl]; exact k.isLt)
    exact lt_of_le_of_ne (hnn _) hne.symm
  have hμ_inr : ∀ k : Fin (m - r), μ (e (Sum.inr k)) = 0 := by
    intro k
    by_contra hne
    have hlt := (hiff _).mp hne
    rw [he_inr] at hlt
    omega
  have hdiag_e : (Matrix.diagonal μ).submatrix e e =
      Matrix.fromBlocks (Matrix.diagonal δ) 0 0 0 := by
    ext c₁ c₂
    rcases c₁ with a | a <;> rcases c₂ with b | b <;>
      simp [Matrix.diagonal_apply, e.injective.eq_iff, δ, hμ_inr]
  have hX_W : X = W * Matrix.diagonal δ * Wᵀ := by
    have hsub : X =
        Matrix.fromCols W U * Matrix.fromBlocks (Matrix.diagonal δ) 0 0 0 *
          (Matrix.fromCols W U)ᵀ := by
      rw [hfrom, Matrix.transpose_submatrix, ← hdiag_e, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, ← hX_eq]
    rw [hsub]
    ext i j
    simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have hWTU : Wᵀ * U = 0 := by
    ext a b
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congr_fun (congr_fun hQ1 (Sum.inl a)) (Sum.inr b)
  have hXU : X * U = 0 := by
    rw [hX_W, Matrix.mul_assoc, hWTU, Matrix.mul_zero]
  refine ⟨W, U, δ, ?_⟩
  rw [isProjectedGramEigenbasis_iff]
  exact ⟨hr, hQ1, hQ2, hδ_pos, hX_W, hXU⟩

/-- For any origin-centered affinely spanning configuration `p : Fin n → EuclideanSpace ℝ (Fin r)`
and Helmert submatrix `V`, the `(n - 1) × (n - 1)` projected Gram matrix
`projectedGram (distMatrix p) V` admits a partitioned orthogonal eigenbasis `(W, U, δ)`. -/
theorem exists_isProjectedGramEigenbasis {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    {V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hV : IsHelmertSubmatrix V) :
    ∃ (W : Matrix (Fin (n - 1)) (Fin r) ℝ)
      (U : Matrix (Fin (n - 1)) (Fin (n - 1 - r)) ℝ) (δ : Fin r → ℝ),
      IsProjectedGramEigenbasis (projectedGram (distMatrix p) V) W U δ := by
  have hr1 : r + 1 ≤ n := rank_add_one_le_of_isCenteredSpanningConfig hp
  exact exists_isProjectedGramEigenbasis_of_posSemidef (by omega)
    (posSemidef_projectedGram_distMatrix p hV) (rank_projectedGram_distMatrix hp hV)

/-- Orthonormality `Wᵀ * W = 1` of the positive-eigenvector block `W`. -/
theorem IsProjectedGramEigenbasis.transpose_mul_self_left {m r : ℕ}
    {X : Matrix (Fin m) (Fin m) ℝ} {W : Matrix (Fin m) (Fin r) ℝ}
    {U : Matrix (Fin m) (Fin (m - r)) ℝ} {δ : Fin r → ℝ}
    (hEig : IsProjectedGramEigenbasis X W U δ) : Wᵀ * W = 1 := by
  rw [isProjectedGramEigenbasis_iff] at hEig
  ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    congr_fun (congr_fun hEig.2.1 (Sum.inl i)) (Sum.inl j)

/-- Orthonormality `Uᵀ * U = 1` of the null-eigenvector block `U`. -/
theorem IsProjectedGramEigenbasis.transpose_mul_self_right {m r : ℕ}
    {X : Matrix (Fin m) (Fin m) ℝ} {W : Matrix (Fin m) (Fin r) ℝ}
    {U : Matrix (Fin m) (Fin (m - r)) ℝ} {δ : Fin r → ℝ}
    (hEig : IsProjectedGramEigenbasis X W U δ) : Uᵀ * U = 1 := by
  rw [isProjectedGramEigenbasis_iff] at hEig
  ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    congr_fun (congr_fun hEig.2.1 (Sum.inr i)) (Sum.inr j)

/-- Mutual column orthogonality `Wᵀ * U = 0` between `W` and `U`. -/
theorem IsProjectedGramEigenbasis.transpose_left_mul_right {m r : ℕ}
    {X : Matrix (Fin m) (Fin m) ℝ} {W : Matrix (Fin m) (Fin r) ℝ}
    {U : Matrix (Fin m) (Fin (m - r)) ℝ} {δ : Fin r → ℝ}
    (hEig : IsProjectedGramEigenbasis X W U δ) : Wᵀ * U = 0 := by
  rw [isProjectedGramEigenbasis_iff] at hEig
  ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    congr_fun (congr_fun hEig.2.1 (Sum.inl i)) (Sum.inr j)

/-- Mutual column orthogonality `Uᵀ * W = 0` between `U` and `W`. -/
theorem IsProjectedGramEigenbasis.transpose_right_mul_left {m r : ℕ}
    {X : Matrix (Fin m) (Fin m) ℝ} {W : Matrix (Fin m) (Fin r) ℝ}
    {U : Matrix (Fin m) (Fin (m - r)) ℝ} {δ : Fin r → ℝ}
    (hEig : IsProjectedGramEigenbasis X W U δ) : Uᵀ * W = 0 := by
  rw [isProjectedGramEigenbasis_iff] at hEig
  ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    congr_fun (congr_fun hEig.2.1 (Sum.inr i)) (Sum.inl j)

private lemma inv_diagonal_eq {k : ℕ} {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hd i]
  · simp [hij]

/-- Spectral Moore–Penrose pseudoinverse formula `X.pinv = W * (Matrix.diagonal δ)⁻¹ * Wᵀ` for any
partitioned orthogonal eigenbasis `(W, U, δ)` of `X`. -/
theorem IsProjectedGramEigenbasis.pinv_eq {m r : ℕ}
    {X : Matrix (Fin m) (Fin m) ℝ} {W : Matrix (Fin m) (Fin r) ℝ}
    {U : Matrix (Fin m) (Fin (m - r)) ℝ} {δ : Fin r → ℝ}
    (hEig : IsProjectedGramEigenbasis X W U δ) :
    X.pinv = W * (Matrix.diagonal δ)⁻¹ * Wᵀ := by
  have hWW : Wᵀ * W = 1 := hEig.transpose_mul_self_left
  rw [isProjectedGramEigenbasis_iff] at hEig
  rcases hEig with ⟨_, _, _, hδ, hX, _⟩
  have hδ0 : ∀ i, δ i ≠ 0 := fun i ↦ (hδ i).ne'
  let D := Matrix.diagonal δ
  have hDDinv : D * D⁻¹ = 1 := by
    rw [inv_diagonal_eq hδ0]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D, hδ0 i]
    · simp [D, hij]
  have hDinvD : D⁻¹ * D = 1 := mul_eq_one_symm hDDinv
  let G := W * D⁻¹ * Wᵀ
  have hXG : X * G = W * Wᵀ := by
    calc X * G = W * (D * (Wᵀ * W) * D⁻¹) * Wᵀ := by
          dsimp [G, D] at hX ⊢; rw [hX]; simp only [Matrix.mul_assoc]
      _ = W * Wᵀ := by rw [hWW, Matrix.mul_one, hDDinv, Matrix.mul_one]
  have hGX : G * X = W * Wᵀ := by
    calc G * X = W * (D⁻¹ * (Wᵀ * W) * D) * Wᵀ := by
          dsimp [G, D] at hX ⊢; rw [hX]; simp only [Matrix.mul_assoc]
      _ = W * Wᵀ := by rw [hWW, Matrix.mul_one, hDinvD, Matrix.mul_one]
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc X * G * X = W * (Wᵀ * W) * D * Wᵀ := by
          rw [hXG, hX]; dsimp [D]; simp only [Matrix.mul_assoc]
      _ = X := by rw [hWW, Matrix.mul_one]; dsimp [D]; exact hX.symm
  · calc G * X * G = W * (Wᵀ * W) * D⁻¹ * Wᵀ := by
          rw [hGX]; dsimp [G]; simp only [Matrix.mul_assoc]
      _ = G := by rw [hWW, Matrix.mul_one]
  · rw [hXG, Matrix.IsHermitian, conjTranspose_real, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · rw [hGX, Matrix.IsHermitian, conjTranspose_real, Matrix.transpose_mul,
      Matrix.transpose_transpose]

/-- Block-orthogonal matrix `Q' = diag(1, [W  U])` partitioning the trailing `(n - 1)` coordinates
of `helmertBorderMatrix` into positive-eigenvalue and kernel subspaces of `X`. -/
def eigenBorderOrthogonal {m r : ℕ} (W : Matrix (Fin m) (Fin r) ℝ)
    (U : Matrix (Fin m) (Fin (m - r)) ℝ) :
    Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ (Fin r ⊕ Fin (m - r))) ℝ :=
  Matrix.fromBlocks 1 0 0 (Matrix.fromCols W U)
/-- Definitional unfolding of `eigenBorderOrthogonal`. -/
theorem eigenBorderOrthogonal_def {m r : ℕ} (W : Matrix (Fin m) (Fin r) ℝ)
    (U : Matrix (Fin m) (Fin (m - r)) ℝ) :
    eigenBorderOrthogonal W U = Matrix.fromBlocks 1 0 0 (Matrix.fromCols W U) := by rfl
/-- Top-left `(inl, inl)` entry of `eigenBorderOrthogonal W U`. -/
@[simp, grind =] theorem eigenBorderOrthogonal_inl_inl {m r : ℕ}
    (W : Matrix (Fin m) (Fin r) ℝ) (U : Matrix (Fin m) (Fin (m - r)) ℝ) (i j : Fin 1) :
    eigenBorderOrthogonal W U (Sum.inl i) (Sum.inl j) = (1 : Matrix (Fin 1) (Fin 1) ℝ) i j := by
  rfl
/-- Top-right `(inl, inr)` entry of `eigenBorderOrthogonal W U`. -/
@[simp, grind =] theorem eigenBorderOrthogonal_inl_inr {m r : ℕ}
    (W : Matrix (Fin m) (Fin r) ℝ) (U : Matrix (Fin m) (Fin (m - r)) ℝ)
    (i : Fin 1) (j : Fin r ⊕ Fin (m - r)) :
    eigenBorderOrthogonal W U (Sum.inl i) (Sum.inr j) = 0 := by rfl
/-- Bottom-left `(inr, inl)` entry of `eigenBorderOrthogonal W U`. -/
@[simp, grind =] theorem eigenBorderOrthogonal_inr_inl {m r : ℕ}
    (W : Matrix (Fin m) (Fin r) ℝ) (U : Matrix (Fin m) (Fin (m - r)) ℝ)
    (i : Fin m) (j : Fin 1) :
    eigenBorderOrthogonal W U (Sum.inr i) (Sum.inl j) = 0 := by rfl
/-- Trailing `(inr, inr)` entry of `eigenBorderOrthogonal W U`. -/
@[simp, grind =] theorem eigenBorderOrthogonal_inr_inr {m r : ℕ}
    (W : Matrix (Fin m) (Fin r) ℝ) (U : Matrix (Fin m) (Fin (m - r)) ℝ)
    (i : Fin m) (j : Fin r ⊕ Fin (m - r)) :
    eigenBorderOrthogonal W U (Sum.inr i) (Sum.inr j) = Matrix.fromCols W U i j := by rfl

/-- Left orthogonality `Q'ᵀ * Q' = 1` of `eigenBorderOrthogonal W U`. -/
theorem IsProjectedGramEigenbasis.eigenBorderOrthogonal_transpose_mul_self {m r : ℕ}
    {X : Matrix (Fin m) (Fin m) ℝ} {W : Matrix (Fin m) (Fin r) ℝ}
    {U : Matrix (Fin m) (Fin (m - r)) ℝ} {δ : Fin r → ℝ}
    (hEig : IsProjectedGramEigenbasis X W U δ) :
    (eigenBorderOrthogonal W U)ᵀ * eigenBorderOrthogonal W U = 1 := by
  rw [eigenBorderOrthogonal_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp [(isProjectedGramEigenbasis_iff.mp hEig).2.1]

/-- Right orthogonality `Q' * Q'ᵀ = 1` of `eigenBorderOrthogonal W U`. -/
theorem IsProjectedGramEigenbasis.eigenBorderOrthogonal_mul_transpose_self {m r : ℕ}
    {X : Matrix (Fin m) (Fin m) ℝ} {W : Matrix (Fin m) (Fin r) ℝ}
    {U : Matrix (Fin m) (Fin (m - r)) ℝ} {δ : Fin r → ℝ}
    (hEig : IsProjectedGramEigenbasis X W U δ) :
    eigenBorderOrthogonal W U * (eigenBorderOrthogonal W U)ᵀ = 1 := by
  rw [eigenBorderOrthogonal_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp [(isProjectedGramEigenbasis_iff.mp hEig).2.2.1]

/-- The `3 × 3` block-partitioned border matrix obtained by conjugating `helmertBorderMatrix` by
`eigenBorderOrthogonal W U`. -/
noncomputable def eigenBorderMatrix {n r : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (W : Matrix (Fin (n - 1)) (Fin r) ℝ)
    (U : Matrix (Fin (n - 1)) (Fin (n - 1 - r)) ℝ) (δ : Fin r → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin 1 ⊕ (Fin r ⊕ Fin (n - 1 - r)))
      (Fin 1 ⊕ (Fin r ⊕ Fin (n - 1 - r))) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun _ _ ↦ 2 * dotProduct (onesVec n) (y.ofLp - Matrix.diag B))
    (Matrix.fromCols
      (Matrix.replicateRow (Fin 1) (√(n : ℝ) • (Wᵀ *ᵥ (Vᵀ *ᵥ (y.ofLp - Matrix.diag B)))))
      (Matrix.replicateRow (Fin 1) (√(n : ℝ) • (Uᵀ *ᵥ (Vᵀ *ᵥ (y.ofLp - Matrix.diag B))))))
    (Matrix.fromRows
      (Matrix.replicateCol (Fin 1) (√(n : ℝ) • (Wᵀ *ᵥ (Vᵀ *ᵥ (y.ofLp - Matrix.diag B)))))
      (Matrix.replicateCol (Fin 1) (√(n : ℝ) • (Uᵀ *ᵥ (Vᵀ *ᵥ (y.ofLp - Matrix.diag B))))))
    (Matrix.fromBlocks ((2 : ℝ) • Matrix.diagonal δ) 0 0 0)
/-- Definitional unfolding of `eigenBorderMatrix`. -/
theorem eigenBorderMatrix_def {n r : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (W : Matrix (Fin (n - 1)) (Fin r) ℝ)
    (U : Matrix (Fin (n - 1)) (Fin (n - 1 - r)) ℝ) (δ : Fin r → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    eigenBorderMatrix B V W U δ y =
      Matrix.fromBlocks
        (Matrix.of fun _ _ ↦ 2 * dotProduct (onesVec n) (y.ofLp - Matrix.diag B))
        (Matrix.fromCols
          (Matrix.replicateRow (Fin 1) (√(n : ℝ) • (Wᵀ *ᵥ (Vᵀ *ᵥ (y.ofLp - Matrix.diag B)))))
          (Matrix.replicateRow (Fin 1) (√(n : ℝ) • (Uᵀ *ᵥ (Vᵀ *ᵥ (y.ofLp - Matrix.diag B))))))
        (Matrix.fromRows
          (Matrix.replicateCol (Fin 1) (√(n : ℝ) • (Wᵀ *ᵥ (Vᵀ *ᵥ (y.ofLp - Matrix.diag B)))))
          (Matrix.replicateCol (Fin 1) (√(n : ℝ) • (Uᵀ *ᵥ (Vᵀ *ᵥ (y.ofLp - Matrix.diag B))))))
        (Matrix.fromBlocks ((2 : ℝ) • Matrix.diagonal δ) 0 0 0) := by rfl
/-- Top-left `(inl, inl)` entry of `eigenBorderMatrix B V W U δ y`. -/
@[simp, grind =] theorem eigenBorderMatrix_inl_inl {n r : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (W : Matrix (Fin (n - 1)) (Fin r) ℝ)
    (U : Matrix (Fin (n - 1)) (Fin (n - 1 - r)) ℝ) (δ : Fin r → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i j : Fin 1) :
    eigenBorderMatrix B V W U δ y (Sum.inl i) (Sum.inl j) =
      2 * dotProduct (onesVec n) (y.ofLp - Matrix.diag B) := by rfl
/-- Trailing `(inr, inr)` block entry of `eigenBorderMatrix B V W U δ y`. -/
@[simp, grind =] theorem eigenBorderMatrix_inr_inr {n r : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (W : Matrix (Fin (n - 1)) (Fin r) ℝ)
    (U : Matrix (Fin (n - 1)) (Fin (n - 1 - r)) ℝ) (δ : Fin r → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i j : Fin r ⊕ Fin (n - 1 - r)) :
    eigenBorderMatrix B V W U δ y (Sum.inr i) (Sum.inr j) =
      Matrix.fromBlocks ((2 : ℝ) • Matrix.diagonal δ) 0 0 0 i j := by rfl

/-- Conjugating `helmertBorderMatrix B V X y` by `eigenBorderOrthogonal W U` yields the `3 × 3`
block matrix `eigenBorderMatrix B V W U δ y`. -/
theorem eigenBorderOrthogonal_conj_helmertBorderMatrix {n r : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin (n - 1)) ℝ)
    {X : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ} {W : Matrix (Fin (n - 1)) (Fin r) ℝ}
    {U : Matrix (Fin (n - 1)) (Fin (n - 1 - r)) ℝ} {δ : Fin r → ℝ}
    (hEig : IsProjectedGramEigenbasis X W U δ) (y : EuclideanSpace ℝ (Fin n)) :
    (eigenBorderOrthogonal W U)ᵀ * helmertBorderMatrix B V X y * eigenBorderOrthogonal W U =
      eigenBorderMatrix B V W U δ y := by
  have hWW : Wᵀ * W = 1 := hEig.transpose_mul_self_left
  have hUW : Uᵀ * W = 0 := hEig.transpose_right_mul_left
  rw [isProjectedGramEigenbasis_iff] at hEig
  rcases hEig with ⟨_, _, _, _, hX, hXU⟩
  have hX_from : X * Matrix.fromCols W U = Matrix.fromCols (W * Matrix.diagonal δ) 0 := by
    have hXW : X * W = W * Matrix.diagonal δ := by
      rw [hX, Matrix.mul_assoc, hWW, Matrix.mul_one]
    have hsplit : X * Matrix.fromCols W U = Matrix.fromCols (X * W) (X * U) := by
      ext a c; rcases c with b | b <;> simp [Matrix.mul_apply]
    rw [hsplit, hXW, hXU]
  have hQTXQ :
      (Matrix.fromCols W U)ᵀ * ((2 : ℝ) • X) * Matrix.fromCols W U =
        Matrix.fromBlocks ((2 : ℝ) • Matrix.diagonal δ) 0 0 0 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hX_from]
    let Z0 : Matrix (Fin (n - 1)) (Fin (n - 1 - r)) ℝ := 0
    have hsplit :
        (Matrix.fromCols W U)ᵀ * Matrix.fromCols (W * Matrix.diagonal δ) Z0 =
          Matrix.fromBlocks (Wᵀ * (W * Matrix.diagonal δ)) 0
            (Uᵀ * (W * Matrix.diagonal δ)) 0 := by
      ext c₁ c₂
      rcases c₁ with a | a <;> rcases c₂ with b | b <;> simp [Z0, Matrix.mul_apply]
    change (2 : ℝ) • ((Matrix.fromCols W U)ᵀ * Matrix.fromCols (W * Matrix.diagonal δ) Z0) = _
    rw [hsplit, ← Matrix.mul_assoc, hWW, Matrix.one_mul, ← Matrix.mul_assoc, hUW,
      Matrix.zero_mul]
    ext c₁ c₂
    rcases c₁ with a | a <;> rcases c₂ with b | b <;> simp
  rw [eigenBorderOrthogonal_def, helmertBorderMatrix_def, eigenBorderMatrix_def,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  set w : Fin (n - 1) → ℝ := Vᵀ *ᵥ (y.ofLp - Matrix.diag B)
  have hB : Matrix.replicateRow (Fin 1) (√(n : ℝ) • w) * Matrix.fromCols W U =
      Matrix.fromCols (Matrix.replicateRow (Fin 1) (√(n : ℝ) • (Wᵀ *ᵥ w)))
        (Matrix.replicateRow (Fin 1) (√(n : ℝ) • (Uᵀ *ᵥ w))) := by
    ext i c
    rcases c with j | k
    · simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.fromCols_apply_inl,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.fromCols_apply_inr,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hC : (Matrix.fromCols W U)ᵀ * Matrix.replicateCol (Fin 1) (√(n : ℝ) • w) =
      Matrix.fromRows (Matrix.replicateCol (Fin 1) (√(n : ℝ) • (Wᵀ *ᵥ w)))
        (Matrix.replicateCol (Fin 1) (√(n : ℝ) • (Uᵀ *ᵥ w))) := by
    ext c j
    rcases c with i | k
    · simp only [Matrix.mul_apply, Matrix.fromRows_apply_inl, Matrix.replicateCol_apply,
        Matrix.transpose_apply, Matrix.fromCols_apply_inl, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp only [Matrix.mul_apply, Matrix.fromRows_apply_inr, Matrix.replicateCol_apply,
        Matrix.transpose_apply, Matrix.fromCols_apply_inr, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hB, hC, hQTXQ]

/-- Nonsingular unit-lower-triangular `3 × 3` block shear matrix `M'` eliminating the `(1, 2)` and
`(2, 1)` blocks of `eigenBorderMatrix B V W U δ y`. -/
noncomputable def eigenBorderShear {n r : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (W : Matrix (Fin (n - 1)) (Fin r) ℝ)
    (δ : Fin r → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin 1 ⊕ (Fin r ⊕ Fin (n - 1 - r)))
      (Fin 1 ⊕ (Fin r ⊕ Fin (n - 1 - r))) ℝ :=
  Matrix.fromBlocks 1 0
    (Matrix.fromRows
      (Matrix.replicateCol (Fin 1)
        (- ((√(n : ℝ) / 2) • ((Matrix.diagonal δ)⁻¹ *ᵥ (Wᵀ *ᵥ (Vᵀ *ᵥ (y.ofLp - Matrix.diag B)))))))
      0)
    1
/-- Definitional unfolding of `eigenBorderShear`. -/
theorem eigenBorderShear_def {n r : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (W : Matrix (Fin (n - 1)) (Fin r) ℝ)
    (δ : Fin r → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    eigenBorderShear B V W δ y =
      Matrix.fromBlocks 1 0
        (Matrix.fromRows
          (Matrix.replicateCol (Fin 1)
            (- ((√(n : ℝ) / 2) •
              ((Matrix.diagonal δ)⁻¹ *ᵥ (Wᵀ *ᵥ (Vᵀ *ᵥ (y.ofLp - Matrix.diag B)))))))
          0)
        1 := by rfl
/-- Top-left `(inl, inl)` entry of `eigenBorderShear B V W δ y`. -/
@[simp, grind =] theorem eigenBorderShear_inl_inl {n r : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (W : Matrix (Fin (n - 1)) (Fin r) ℝ)
    (δ : Fin r → ℝ) (y : EuclideanSpace ℝ (Fin n)) (i j : Fin 1) :
    eigenBorderShear B V W δ y (Sum.inl i) (Sum.inl j) = (1 : Matrix (Fin 1) (Fin 1) ℝ) i j := by
  rfl
/-- Top-right `(inl, inr)` entry of `eigenBorderShear B V W δ y`. -/
@[simp, grind =] theorem eigenBorderShear_inl_inr {n r : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (W : Matrix (Fin (n - 1)) (Fin r) ℝ)
    (δ : Fin r → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (i : Fin 1) (j : Fin r ⊕ Fin (n - 1 - r)) :
    eigenBorderShear B V W δ y (Sum.inl i) (Sum.inr j) = 0 := by rfl
/-- Trailing `(inr, inr)` entry of `eigenBorderShear B V W δ y`. -/
@[simp, grind =] theorem eigenBorderShear_inr_inr {n r : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (W : Matrix (Fin (n - 1)) (Fin r) ℝ)
    (δ : Fin r → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (i j : Fin r ⊕ Fin (n - 1 - r)) :
    eigenBorderShear B V W δ y (Sum.inr i) (Sum.inr j) =
      (1 : Matrix (Fin r ⊕ Fin (n - 1 - r)) (Fin r ⊕ Fin (n - 1 - r)) ℝ) i j := by
  rfl

/-- The block unit-lower-triangular shear matrix `eigenBorderShear B V W δ y` is invertible. -/
theorem isUnit_eigenBorderShear {n r : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (W : Matrix (Fin (n - 1)) (Fin r) ℝ)
    (δ : Fin r → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    IsUnit (eigenBorderShear B V W δ y) := by
  let L : Matrix (Fin r ⊕ Fin (n - 1 - r)) (Fin 1) ℝ :=
    Matrix.fromRows
      (Matrix.replicateCol (Fin 1)
        (- ((√(n : ℝ) / 2) • ((Matrix.diagonal δ)⁻¹ *ᵥ (Wᵀ *ᵥ (Vᵀ *ᵥ (y.ofLp - Matrix.diag B)))))))
      0
  refine ⟨⟨Matrix.fromBlocks 1 0 L 1, Matrix.fromBlocks 1 0 (-L) 1, ?_, ?_⟩, rfl⟩
  · rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  · rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]

/-- Sheared `3 × 3` block matrix obtained after conjugating `eigenBorderMatrix B V W U δ y` by
`eigenBorderShear B V W δ y`. -/
noncomputable def eigenBorderShearedMatrix {n r : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (W : Matrix (Fin (n - 1)) (Fin r) ℝ)
    (U : Matrix (Fin (n - 1)) (Fin (n - 1 - r)) ℝ) (δ : Fin r → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin 1 ⊕ (Fin r ⊕ Fin (n - 1 - r)))
      (Fin 1 ⊕ (Fin r ⊕ Fin (n - 1 - r))) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun _ _ ↦
      2 * dotProduct (onesVec n) (y.ofLp - Matrix.diag B) -
        ((n : ℝ) / 2) *
          dotProduct (y.ofLp - Matrix.diag B)
            ((V * W * (Matrix.diagonal δ)⁻¹ * Wᵀ * Vᵀ) *ᵥ (y.ofLp - Matrix.diag B)))
    (Matrix.fromCols 0
      (Matrix.replicateRow (Fin 1) (√(n : ℝ) • (Uᵀ *ᵥ (Vᵀ *ᵥ (y.ofLp - Matrix.diag B))))))
    (Matrix.fromRows 0
      (Matrix.replicateCol (Fin 1) (√(n : ℝ) • (Uᵀ *ᵥ (Vᵀ *ᵥ (y.ofLp - Matrix.diag B))))))
    (Matrix.fromBlocks ((2 : ℝ) • Matrix.diagonal δ) 0 0 0)
/-- Definitional unfolding of `eigenBorderShearedMatrix`. -/
theorem eigenBorderShearedMatrix_def {n r : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (W : Matrix (Fin (n - 1)) (Fin r) ℝ)
    (U : Matrix (Fin (n - 1)) (Fin (n - 1 - r)) ℝ) (δ : Fin r → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    eigenBorderShearedMatrix B V W U δ y =
      Matrix.fromBlocks
        (Matrix.of fun _ _ ↦
          2 * dotProduct (onesVec n) (y.ofLp - Matrix.diag B) -
            ((n : ℝ) / 2) *
              dotProduct (y.ofLp - Matrix.diag B)
                ((V * W * (Matrix.diagonal δ)⁻¹ * Wᵀ * Vᵀ) *ᵥ (y.ofLp - Matrix.diag B)))
        (Matrix.fromCols 0
          (Matrix.replicateRow (Fin 1) (√(n : ℝ) • (Uᵀ *ᵥ (Vᵀ *ᵥ (y.ofLp - Matrix.diag B))))))
        (Matrix.fromRows 0
          (Matrix.replicateCol (Fin 1) (√(n : ℝ) • (Uᵀ *ᵥ (Vᵀ *ᵥ (y.ofLp - Matrix.diag B))))))
        (Matrix.fromBlocks ((2 : ℝ) • Matrix.diagonal δ) 0 0 0) := by rfl
/-- Top-left `(inl, inl)` Schur-complement entry of `eigenBorderShearedMatrix B V W U δ y`. -/
@[simp, grind =] theorem eigenBorderShearedMatrix_inl_inl {n r : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin (n - 1)) ℝ)
    (W : Matrix (Fin (n - 1)) (Fin r) ℝ) (U : Matrix (Fin (n - 1)) (Fin (n - 1 - r)) ℝ)
    (δ : Fin r → ℝ) (y : EuclideanSpace ℝ (Fin n)) (i j : Fin 1) :
    eigenBorderShearedMatrix B V W U δ y (Sum.inl i) (Sum.inl j) =
      2 * dotProduct (onesVec n) (y.ofLp - Matrix.diag B) -
        ((n : ℝ) / 2) *
          dotProduct (y.ofLp - Matrix.diag B)
            ((V * W * (Matrix.diagonal δ)⁻¹ * Wᵀ * Vᵀ) *ᵥ (y.ofLp - Matrix.diag B)) := by rfl
/-- Trailing `(inr, inr)` block entry of `eigenBorderShearedMatrix B V W U δ y`. -/
@[simp, grind =] theorem eigenBorderShearedMatrix_inr_inr {n r : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin (n - 1)) ℝ)
    (W : Matrix (Fin (n - 1)) (Fin r) ℝ) (U : Matrix (Fin (n - 1)) (Fin (n - 1 - r)) ℝ)
    (δ : Fin r → ℝ) (y : EuclideanSpace ℝ (Fin n)) (i j : Fin r ⊕ Fin (n - 1 - r)) :
    eigenBorderShearedMatrix B V W U δ y (Sum.inr i) (Sum.inr j) =
      Matrix.fromBlocks ((2 : ℝ) • Matrix.diagonal δ) 0 0 0 i j := by rfl

/-- Shear congruence
`M'ᵀ * eigenBorderMatrix B V W U δ y * M' = eigenBorderShearedMatrix B V W U δ y`
when all diagonal entries `δ i` are positive. -/
theorem eigenBorderShear_conj_eigenBorderMatrix {n r : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (W : Matrix (Fin (n - 1)) (Fin r) ℝ)
    (U : Matrix (Fin (n - 1)) (Fin (n - 1 - r)) ℝ) {δ : Fin r → ℝ}
    (hδ : ∀ i, 0 < δ i) (y : EuclideanSpace ℝ (Fin n)) :
    (eigenBorderShear B V W δ y)ᵀ * eigenBorderMatrix B V W U δ y * eigenBorderShear B V W δ y =
      eigenBorderShearedMatrix B V W U δ y := by
  have hδ0 : ∀ i, δ i ≠ 0 := fun i ↦ (hδ i).ne'
  have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  set v : Fin n → ℝ := y.ofLp - Matrix.diag B
  set u : Fin r → ℝ := Wᵀ *ᵥ (Vᵀ *ᵥ v)
  set z : Fin (n - 1 - r) → ℝ := Uᵀ *ᵥ (Vᵀ *ᵥ v)
  have hDinv : (Matrix.diagonal δ)⁻¹ = Matrix.diagonal (fun i ↦ (δ i)⁻¹) := inv_diagonal_eq hδ0
  set A₁₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2 * dotProduct (onesVec n) v
  set B₁₂ : Matrix (Fin 1) (Fin r ⊕ Fin (n - 1 - r)) ℝ :=
    Matrix.fromCols (Matrix.replicateRow (Fin 1) (√(n : ℝ) • u))
      (Matrix.replicateRow (Fin 1) (√(n : ℝ) • z))
  set B₂₁ : Matrix (Fin r ⊕ Fin (n - 1 - r)) (Fin 1) ℝ :=
    Matrix.fromRows (Matrix.replicateCol (Fin 1) (√(n : ℝ) • u))
      (Matrix.replicateCol (Fin 1) (√(n : ℝ) • z))
  set D₂₂ : Matrix (Fin r ⊕ Fin (n - 1 - r)) (Fin r ⊕ Fin (n - 1 - r)) ℝ :=
    Matrix.fromBlocks ((2 : ℝ) • Matrix.diagonal δ) 0 0 0
  set L : Matrix (Fin r ⊕ Fin (n - 1 - r)) (Fin 1) ℝ :=
    Matrix.fromRows
      (Matrix.replicateCol (Fin 1) (- ((√(n : ℝ) / 2) • ((Matrix.diagonal δ)⁻¹ *ᵥ u)))) 0
  have hB_tr : B₂₁ᵀ = B₁₂ := by
    ext i c; rcases c with k | k <;> rfl
  have hD_tr : D₂₂ᵀ = D₂₂ := by
    ext c₁ c₂
    rcases c₁ with a | a <;> rcases c₂ with b | b
    · by_cases hab : a = b
      · subst hab; simp [D₂₂]
      · simp [D₂₂, hab, Ne.symm hab]
    · simp [D₂₂]
    · simp [D₂₂]
    · simp [D₂₂]
  have hDL : B₂₁ + D₂₂ * L =
      Matrix.fromRows 0 (Matrix.replicateCol (Fin 1) (√(n : ℝ) • z)) := by
    ext c j
    rcases c with i | k
    · simp only [B₂₁, D₂₂, L, hDinv, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.replicateCol_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero, Matrix.smul_apply, Matrix.diagonal_apply,
        Matrix.mulVec_diagonal, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_ite, ite_mul,
        zero_mul]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hi := hδ0 i
      field_simp [hi]
      ring
    · simp [B₂₁, D₂₂, L, Matrix.mul_apply, Fintype.sum_sum_type]
  have hBLD : B₁₂ + Lᵀ * D₂₂ =
      Matrix.fromCols 0 (Matrix.replicateRow (Fin 1) (√(n : ℝ) • z)) := by
    have htr := congr_arg Matrix.transpose hDL
    rw [Matrix.transpose_add, hB_tr, Matrix.transpose_mul, hD_tr] at htr
    ext i c
    rcases c with k | k
    · simpa using congr_fun (congr_fun htr i) (Sum.inl k)
    · simpa using congr_fun (congr_fun htr i) (Sum.inr k)
  have hBLDL : (B₁₂ + Lᵀ * D₂₂) * L = 0 := by
    rw [hBLD]
    ext i j
    simp [L, Matrix.mul_apply, Fintype.sum_sum_type]
  have hquad : dotProduct v ((V * W * (Matrix.diagonal δ)⁻¹ * Wᵀ * Vᵀ) *ᵥ v) =
      ∑ k : Fin r, (δ k)⁻¹ * (u k) ^ 2 := by
    have hmul : (V * W * (Matrix.diagonal δ)⁻¹ * Wᵀ * Vᵀ) *ᵥ v =
        (V * W) *ᵥ ((Matrix.diagonal δ)⁻¹ *ᵥ u) := by
      simp only [u, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hmul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
      ← Matrix.mulVec_mulVec]
    change dotProduct u ((Matrix.diagonal δ)⁻¹ *ᵥ u) = _
    rw [hDinv]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hA_eq : A₁₁ + Lᵀ * B₂₁ + (B₁₂ + Lᵀ * D₂₂) * L =
      Matrix.of fun _ _ ↦
        2 * dotProduct (onesVec n) v -
          ((n : ℝ) / 2) *
            dotProduct v ((V * W * (Matrix.diagonal δ)⁻¹ * Wᵀ * Vᵀ) *ᵥ v) := by
    rw [hBLDL, add_zero, hquad]
    ext i j
    simp only [A₁₁, L, B₂₁, hDinv, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.transpose_apply, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, Matrix.replicateCol_apply, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_diagonal]
    have hsum : ∑ x : Fin r,
        - (√(n : ℝ) / 2 * ((δ x)⁻¹ * u x)) * (√(n : ℝ) * u x) =
        - ((n : ℝ) / 2) * ∑ x : Fin r, (δ x)⁻¹ * (u x) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      calc - (√(n : ℝ) / 2 * ((δ x)⁻¹ * u x)) * (√(n : ℝ) * u x)
          = - ((√(n : ℝ) * √(n : ℝ)) / 2) * ((δ x)⁻¹ * (u x) ^ 2) := by ring
        _ = - ((n : ℝ) / 2) * ((δ x)⁻¹ * (u x) ^ 2) := by rw [hsq]
    rw [hsum]
    ring
  rw [eigenBorderShear_def, eigenBorderMatrix_def, eigenBorderShearedMatrix_def]
  change (Matrix.fromBlocks 1 0 L 1)ᵀ * Matrix.fromBlocks A₁₁ B₁₂ B₂₁ D₂₂ *
      Matrix.fromBlocks 1 0 L 1 = _
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, zero_add]
  rw [hA_eq, hBLD, hDL]

private lemma posSemidef_and_rank_sheared_iff {n r : ℕ} (hn : 1 ≤ n)
    (B : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin (n - 1)) ℝ)
    (W : Matrix (Fin (n - 1)) (Fin r) ℝ) (U : Matrix (Fin (n - 1)) (Fin (n - 1 - r)) ℝ)
    {δ : Fin r → ℝ} (hδ : ∀ i, 0 < δ i) (y : EuclideanSpace ℝ (Fin n)) :
    (eigenBorderShearedMatrix B V W U δ y).PosSemidef ∧
        (eigenBorderShearedMatrix B V W U δ y).rank = r ↔
      Uᵀ *ᵥ (Vᵀ *ᵥ (y.ofLp - Matrix.diag B)) = 0 ∧
        2 * dotProduct (onesVec n) (y.ofLp - Matrix.diag B) -
          ((n : ℝ) / 2) *
            dotProduct (y.ofLp - Matrix.diag B)
              ((V * W * (Matrix.diagonal δ)⁻¹ * Wᵀ * Vᵀ) *ᵥ (y.ofLp - Matrix.diag B)) = 0 := by
  let S := eigenBorderShearedMatrix B V W U δ y
  let v := Uᵀ *ᵥ (Vᵀ *ᵥ (y.ofLp - Matrix.diag B))
  let α := 2 * dotProduct (onesVec n) (y.ofLp - Matrix.diag B) -
    ((n : ℝ) / 2) *
      dotProduct (y.ofLp - Matrix.diag B)
        ((V * W * (Matrix.diagonal δ)⁻¹ * Wᵀ * Vᵀ) *ᵥ (y.ofLp - Matrix.diag B))
  have hsqrt_ne : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn)
  refine ⟨?_, ?_⟩
  · rintro ⟨hPSD, hrank⟩
    have hv0 : v = 0 := by
      ext k
      let ek : Fin 1 ⊕ (Fin r ⊕ Fin (n - 1 - r)) → ℝ := Pi.single (Sum.inr (Sum.inr k)) 1
      have hquad0 : star ek ⬝ᵥ (S *ᵥ ek) = 0 := by
        simp [ek, S, eigenBorderShearedMatrix_def, dotProduct, Matrix.mulVec, Pi.single_apply]
      have hmul0 : S *ᵥ ek = 0 := hPSD.dotProduct_mulVec_zero_iff.mp hquad0
      have h0 := congr_fun hmul0 (Sum.inl 0)
      have hval : (S *ᵥ ek) (Sum.inl 0) = √(n : ℝ) * v k := by
        simp [ek, S, v, eigenBorderShearedMatrix_def, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hval] at h0
      exact (mul_eq_zero.mp h0).resolve_left hsqrt_ne
    refine ⟨hv0, ?_⟩
    by_contra hα
    let ι := Fin 1 ⊕ Fin r
    let b : ι → LinearMap.range S.mulVecLin := fun c ↦
      match c with
      | Sum.inl i =>
        ⟨Pi.single (Sum.inl i) 1,
          ⟨Pi.single (Sum.inl i) (1 / α), by
            rw [Matrix.mulVecLin_apply]
            ext d
            rcases d with d | (d | d)
            · rw [Subsingleton.elim i 0, Subsingleton.elim d 0]
              have hval : (S *ᵥ Pi.single (Sum.inl (0 : Fin 1)) (1 / α)) (Sum.inl 0) =
                  α * (1 / α) := by
                simp [S, α, eigenBorderShearedMatrix_def, Matrix.mulVec, dotProduct]
              rw [hval, mul_one_div_cancel hα]
              simp
            · simp [S, eigenBorderShearedMatrix_def, Matrix.mulVec, dotProduct]
            · simp [S, v, hv0, eigenBorderShearedMatrix_def, Matrix.mulVec, dotProduct]⟩⟩
      | Sum.inr i =>
        ⟨Pi.single (Sum.inr (Sum.inl i)) 1,
          ⟨Pi.single (Sum.inr (Sum.inl i)) (1 / (2 * δ i)), by
            have h2δ : 2 * δ i ≠ 0 := by linarith [hδ i]
            rw [Matrix.mulVecLin_apply]
            ext d
            rcases d with d | (d | d)
            · simp [S, eigenBorderShearedMatrix_def, Matrix.mulVec, dotProduct]
            · by_cases hid : d = i
              · subst hid
                have hval :
                    (S *ᵥ Pi.single (Sum.inr (Sum.inl d)) (1 / (2 * δ d)))
                        (Sum.inr (Sum.inl d)) =
                      (2 * δ d) * (1 / (2 * δ d)) := by
                  simp [S, eigenBorderShearedMatrix_def, Matrix.mulVec, dotProduct,
                    Matrix.diagonal_apply]
                rw [hval, mul_one_div_cancel h2δ]
                simp
              · simp [S, eigenBorderShearedMatrix_def, Matrix.mulVec, dotProduct,
                  Matrix.diagonal_apply, hid]
            · simp [S, eigenBorderShearedMatrix_def, Matrix.mulVec, dotProduct]⟩⟩
    have hli : LinearIndependent ℝ b := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hval : ∑ x : ι, c x • (b x).1 = 0 := by
        simpa [map_sum, map_smul] using congr_arg (LinearMap.range S.mulVecLin).subtype hc
      rw [Fintype.sum_sum_type] at hval
      rintro (i | i)
      · rw [Subsingleton.elim i 0]
        have hi := congr_fun hval (Sum.inl 0)
        simpa [b, Pi.single_apply] using hi
      · have hi := congr_fun hval (Sum.inr (Sum.inl i))
        simpa [b, Pi.single_apply] using hi
    have hcard_le := hli.fintype_card_le_finrank
    have hfin : Module.finrank ℝ (LinearMap.range S.mulVecLin) = r := hrank
    rw [hfin, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcard_le
    omega
  · rintro ⟨hv0, hα0⟩
    have hS_eq : S =
        Matrix.fromBlocks 0 0 0 (Matrix.fromBlocks ((2 : ℝ) • Matrix.diagonal δ) 0 0 0) := by
      ext c₁ c₂
      rcases c₁ with i | (i | i) <;> rcases c₂ with j | (j | j)
      · simpa [S, α, eigenBorderShearedMatrix_def] using hα0
      · simp [S, eigenBorderShearedMatrix_def]
      · simp [S, hv0, eigenBorderShearedMatrix_def]
      · simp [S, eigenBorderShearedMatrix_def]
      · simp [S, eigenBorderShearedMatrix_def]
      · simp [S, eigenBorderShearedMatrix_def]
      · simp [S, hv0, eigenBorderShearedMatrix_def]
      · simp [S, eigenBorderShearedMatrix_def]
      · simp [S, eigenBorderShearedMatrix_def]
    change S.PosSemidef ∧ S.rank = r
    rw [hS_eq]
    refine ⟨?_, ?_⟩
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
      · ext c₁ c₂
        rcases c₁ with i | (i | i) <;> rcases c₂ with j | (j | j)
        · simp
        · simp
        · simp
        · simp
        · by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        · simp
        · simp
        · simp
        · simp
      · simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
          Matrix.mulVec, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
          Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
        simp only [zero_mul, mul_zero, add_zero, zero_add, Finset.sum_const_zero, mul_ite,
          ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        refine Finset.sum_nonneg fun i _ ↦ ?_
        have hpos : 0 ≤ 2 * δ i := by linarith [hδ i]
        nlinarith [sq_nonneg (z (Sum.inr (Sum.inl i)))]
    · let M₀ : Matrix (Fin 1 ⊕ (Fin r ⊕ Fin (n - 1 - r)))
          (Fin 1 ⊕ (Fin r ⊕ Fin (n - 1 - r))) ℝ :=
        Matrix.fromBlocks 0 0 0 (Matrix.fromBlocks ((2 : ℝ) • Matrix.diagonal δ) 0 0 0)
      let φ : (Fin r → ℝ) →ₗ[ℝ] (Fin 1 ⊕ (Fin r ⊕ Fin (n - 1 - r)) → ℝ) :=
        { toFun := fun u ↦ Sum.elim 0 (Sum.elim u 0)
          map_add' := fun a b ↦ by ext (x | x | x) <;> simp
          map_smul' := fun c a ↦ by ext (x | x | x) <;> simp }
      have hφ_inj : Function.Injective φ := fun a b hab ↦ by
        ext i; exact congr_fun hab (Sum.inr (Sum.inl i))
      have hrange : LinearMap.range M₀.mulVecLin = LinearMap.range φ := by
        ext w
        simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
        refine ⟨?_, ?_⟩
        · rintro ⟨z, rfl⟩
          refine ⟨fun i ↦ 2 * δ i * z (Sum.inr (Sum.inl i)), ?_⟩
          ext (k | k | k)
          · simp [M₀, φ, Matrix.mulVec, dotProduct]
          · simp [M₀, φ, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
          · simp [M₀, φ, Matrix.mulVec, dotProduct]
        · rintro ⟨u, rfl⟩
          refine ⟨φ (fun i ↦ u i / (2 * δ i)), ?_⟩
          ext (k | k | k)
          · simp [M₀, φ, Matrix.mulVec, dotProduct]
          · have h2δ : 2 * δ k ≠ 0 := by linarith [hδ k]
            simp [M₀, φ, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_div_cancel₀ _ h2δ]
          · simp [M₀, φ, Matrix.mulVec, dotProduct]
      change Module.finrank ℝ (LinearMap.range M₀.mulVecLin) = r
      rw [hrange, LinearMap.finrank_range_of_inj hφ_inj, Module.finrank_pi, Fintype.card_fin]

/-- Positive semidefiniteness and rank-`r` characterization of `eigenBorderMatrix B V W U δ y` via
kernel orthogonality and vanishing Schur complement. -/
theorem posSemidef_and_rank_eigenBorderMatrix_iff {n r : ℕ} (hn : 1 ≤ n)
    (B : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin (n - 1)) ℝ)
    (W : Matrix (Fin (n - 1)) (Fin r) ℝ) (U : Matrix (Fin (n - 1)) (Fin (n - 1 - r)) ℝ)
    {δ : Fin r → ℝ} (hδ : ∀ i, 0 < δ i) (y : EuclideanSpace ℝ (Fin n)) :
    (eigenBorderMatrix B V W U δ y).PosSemidef ∧ (eigenBorderMatrix B V W U δ y).rank = r ↔
      Uᵀ *ᵥ (Vᵀ *ᵥ (y.ofLp - Matrix.diag B)) = 0 ∧
        2 * dotProduct (onesVec n) (y.ofLp - Matrix.diag B) -
          ((n : ℝ) / 2) *
            dotProduct (y.ofLp - Matrix.diag B)
              ((V * W * (Matrix.diagonal δ)⁻¹ * Wᵀ * Vᵀ) *ᵥ (y.ofLp - Matrix.diag B)) = 0 := by
  have hM : IsUnit (eigenBorderShear B V W δ y) := isUnit_eigenBorderShear B V W δ y
  rw [← posSemidef_transpose_mul_self_iff_of_isUnit hM,
    ← rank_transpose_mul_self_of_isUnit hM,
    eigenBorderShear_conj_eigenBorderMatrix B V W U hδ y,
    posSemidef_and_rank_sheared_iff hn B V W U hδ y]

/-- Positive semidefiniteness and rank-`r` characterization of `helmertBorderMatrix B V X y` given a
partitioned orthogonal eigenbasis `(W, U, δ)` of `X`. -/
theorem posSemidef_and_rank_helmertBorderMatrix_iff {n r : ℕ} (hn : 1 ≤ n)
    (B : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin (n - 1)) ℝ)
    {X : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ} {W : Matrix (Fin (n - 1)) (Fin r) ℝ}
    {U : Matrix (Fin (n - 1)) (Fin (n - 1 - r)) ℝ} {δ : Fin r → ℝ}
    (hEig : IsProjectedGramEigenbasis X W U δ) (y : EuclideanSpace ℝ (Fin n)) :
    (helmertBorderMatrix B V X y).PosSemidef ∧ (helmertBorderMatrix B V X y).rank = r ↔
      Uᵀ *ᵥ (Vᵀ *ᵥ (y.ofLp - Matrix.diag B)) = 0 ∧
        2 * dotProduct (onesVec n) (y.ofLp - Matrix.diag B) -
          ((n : ℝ) / 2) *
            dotProduct (y.ofLp - Matrix.diag B)
              ((V * W * (Matrix.diagonal δ)⁻¹ * Wᵀ * Vᵀ) *ᵥ (y.ofLp - Matrix.diag B)) = 0 := by
  have hQ2 := hEig.eigenBorderOrthogonal_mul_transpose_self
  have hδ := (isProjectedGramEigenbasis_iff.mp hEig).2.2.2.1
  rw [← posSemidef_transpose_mul_self_iff hQ2, ← rank_transpose_mul_self hQ2,
    eigenBorderOrthogonal_conj_helmertBorderMatrix B V hEig y,
    posSemidef_and_rank_eigenBorderMatrix_iff hn B V W U hδ y]

/-- **Gale and `κ_n` characterization of pseudorange self-consistency.** Let `p` be an
origin-centered affinely spanning configuration in `ℝ^r` and let `Z` be any Gale matrix for
`configMatrix p`. Then `y` is self-consistent for `(distMatrix p, r)` if and only if
`Zᵀ *ᵥ (y - diag(B)) = 0` and `kappa n B y = 0`. -/
theorem isSelfConsistent_iff_gale_and_kappa {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    {Z : Matrix (Fin n) (Fin (n - 1 - r)) ℝ} (hZ : IsGaleMatrix (configMatrix p) Z)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsSelfConsistent (distMatrix p) r y ↔
      Zᵀ *ᵥ (y.ofLp - Matrix.diag (gramMatrix p)) = 0 ∧ kappa n (gramMatrix p) y = 0 := by
  have hn : 1 ≤ n := card_pos_of_isCenteredSpanningConfig hp
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let V := stdHelmertSubmatrix n
  have hV : IsHelmertSubmatrix V := isHelmertSubmatrix_stdHelmertSubmatrix hn
  obtain ⟨W, U, δ, hEig⟩ := exists_isProjectedGramEigenbasis hp hV
  have hVU_gale : IsGaleMatrix (configMatrix p) (V * U) := hEig.isGaleMatrix_helmert_mul hp hV
  rw [isSelfConsistent_iff_helmertBorderMatrix hp hV,
    posSemidef_and_rank_helmertBorderMatrix_iff hn (gramMatrix p) V hEig y]
  have hpinv : V * W * (Matrix.diagonal δ)⁻¹ * Wᵀ * Vᵀ = (gramMatrix p).pinv := by
    calc V * W * (Matrix.diagonal δ)⁻¹ * Wᵀ * Vᵀ
        = V * (W * (Matrix.diagonal δ)⁻¹ * Wᵀ) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * (projectedGram (distMatrix p) V).pinv * Vᵀ := by rw [hEig.pinv_eq]
      _ = (gramMatrix p).pinv := (pinv_gramMatrix_eq_helmert hp hV).symm
  rw [hpinv]
  have hgale_eq : Uᵀ *ᵥ (Vᵀ *ᵥ (y.ofLp - Matrix.diag (gramMatrix p))) = 0 ↔
      Zᵀ *ᵥ (y.ofLp - Matrix.diag (gramMatrix p)) = 0 := by
    have hmul : Uᵀ *ᵥ (Vᵀ *ᵥ (y.ofLp - Matrix.diag (gramMatrix p))) =
        (V * U)ᵀ *ᵥ (y.ofLp - Matrix.diag (gramMatrix p)) := by
      rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
    rw [hmul, hVU_gale.transpose_mulVec_eq_zero_iff, hZ.transpose_mulVec_eq_zero_iff]
  have hkappa_eq :
      2 * dotProduct (onesVec n) (y.ofLp - Matrix.diag (gramMatrix p)) -
          ((n : ℝ) / 2) *
            dotProduct (y.ofLp - Matrix.diag (gramMatrix p))
              ((gramMatrix p).pinv *ᵥ (y.ofLp - Matrix.diag (gramMatrix p))) = 0 ↔
        kappa n (gramMatrix p) y = 0 := by
    rw [kappa_def]
    have hscale :
        2 * dotProduct (onesVec n) (y.ofLp - Matrix.diag (gramMatrix p)) -
          ((n : ℝ) / 2) *
            dotProduct (y.ofLp - Matrix.diag (gramMatrix p))
              ((gramMatrix p).pinv *ᵥ (y.ofLp - Matrix.diag (gramMatrix p))) =
        ((n : ℝ) / 2) *
          ((4 / (n : ℝ)) * dotProduct (onesVec n) (y.ofLp - Matrix.diag (gramMatrix p)) -
            dotProduct (y.ofLp - Matrix.diag (gramMatrix p))
              ((gramMatrix p).pinv *ᵥ (y.ofLp - Matrix.diag (gramMatrix p)))) := by
      field_simp [hn0]
      ring
    rw [hscale, mul_eq_zero]
    have hn2 : (n : ℝ) / 2 ≠ 0 := div_ne_zero hn0 two_ne_zero
    exact ⟨fun h ↦ h.resolve_left hn2, fun h ↦ Or.inr h⟩
  exact and_congr hgale_eq hkappa_eq

/-- **Equivalence of EDM-constrained GPS localization and Gale-`κ_n` optimization.** For any
origin-centered affinely spanning configuration `p` and Gale matrix `Z`, `IsOptimalGPS` is
equivalent to `IsOptimalGaleKappa`. -/
theorem isOptimalGPS_iff_isOptimalGaleKappa {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    {Z : Matrix (Fin n) (Fin (n - 1 - r)) ℝ} (hZ : IsGaleMatrix (configMatrix p) Z)
    (dm yStar : EuclideanSpace ℝ (Fin n)) :
    IsOptimalGPS (distMatrix p) r dm yStar ↔
      IsOptimalGaleKappa (gramMatrix p) Z dm yStar := by
  simp only [isOptimalGPS_iff, isOptimalGaleKappa_iff, gpsObjective_def,
    isSelfConsistent_iff_gale_and_kappa hp hZ, and_assoc]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun _ ↦ ⟨fun h h1 h2 ↦ h ⟨h1, h2⟩, fun h ⟨h1, h2⟩ ↦ h h1 h2⟩

/-! ### Section 4.2: Gale parameterization, unconstrained quartic, NLS, and QCQP -/

/-- For an origin-centered affinely spanning configuration `p`, every vector in the column space of
`configMatrix p` is orthogonal to `onesVec n`. -/
theorem dotProduct_onesVec_configMatrix_mulVec {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p) (u : Fin r → ℝ) :
    dotProduct (onesVec n) (configMatrix p *ᵥ u) = 0 := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    (isCenteredSpanningConfig_iff.mp hp).2, zero_dotProduct]

private lemma pinv_gramMatrix_mulVec_configMatrix_mulVec {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p) (u : Fin r → ℝ) :
    (gramMatrix p).pinv *ᵥ (configMatrix p *ᵥ u) =
      configMatrix p *ᵥ (((configMatrix p)ᵀ * configMatrix p)⁻¹ *ᵥ u) := by
  let P := configMatrix p
  have hG : IsUnit (Pᵀ * P) := isUnit_transpose_mul_configMatrix hp
  have hinv_mul : (Pᵀ * P)⁻¹ * (Pᵀ * P) = 1 := nonsing_inv_mul_of_isUnit hG
  rw [pinv_gramMatrix_eq_configMatrix hp, sq]
  calc (P * ((Pᵀ * P)⁻¹ * (Pᵀ * P)⁻¹) * Pᵀ) *ᵥ (P *ᵥ u)
      = P *ᵥ ((Pᵀ * P)⁻¹ *ᵥ (((Pᵀ * P)⁻¹ * (Pᵀ * P)) *ᵥ u)) := by
          simp only [P, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = P *ᵥ ((Pᵀ * P)⁻¹ *ᵥ u) := by rw [hinv_mul, Matrix.one_mulVec]

/-- Under `y - diag(B) = P *ᵥ x + s • e`, the negative `κ_n` quadratic form simplifies to
`‖x‖ ^ 2 - 4 * s`. -/
theorem kappa_of_sub_diag_eq_configMatrix_add_smul {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    {y : EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin r)} {s : ℝ}
    (hy : y.ofLp - Matrix.diag (gramMatrix p) = configMatrix p *ᵥ x.ofLp + s • onesVec n) :
    dotProduct (y.ofLp - Matrix.diag (gramMatrix p))
        ((gramMatrix p).pinv *ᵥ (y.ofLp - Matrix.diag (gramMatrix p))) -
      (4 / (n : ℝ)) * dotProduct (onesVec n) (y.ofLp - Matrix.diag (gramMatrix p)) =
      ‖x‖ ^ 2 - 4 * s := by
  have hn0 : (n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := card_pos_of_isCenteredSpanningConfig hp; omega)
  let P := configMatrix p
  have hG : IsUnit (Pᵀ * P) := isUnit_transpose_mul_configMatrix hp
  have hmul_inv : (Pᵀ * P) * (Pᵀ * P)⁻¹ = 1 := mul_nonsing_inv_of_isUnit hG
  rw [hy]
  have hpinv : (gramMatrix p).pinv *ᵥ (P *ᵥ x.ofLp + s • onesVec n) =
      P *ᵥ ((Pᵀ * P)⁻¹ *ᵥ x.ofLp) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, pinv_gramMatrix_mulVec_onesVec hp, smul_zero,
      add_zero, pinv_gramMatrix_mulVec_configMatrix_mulVec hp]
  have hquad : dotProduct (P *ᵥ x.ofLp + s • onesVec n) (P *ᵥ ((Pᵀ * P)⁻¹ *ᵥ x.ofLp)) =
      ‖x‖ ^ 2 := by
    rw [add_dotProduct, smul_dotProduct, dotProduct_onesVec_configMatrix_mulVec hp, smul_zero,
      add_zero, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec, dotProduct_comm,
      ← norm_sq_eq_dotProduct]
  have hlin : (4 / (n : ℝ)) * dotProduct (onesVec n) (P *ᵥ x.ofLp + s • onesVec n) = 4 * s := by
    rw [dotProduct_add, dotProduct_onesVec_configMatrix_mulVec hp, zero_add, dotProduct_smul,
      dotProduct_onesVec_self, smul_eq_mul]
    field_simp [hn0]
  rw [hpinv, hquad, hlin]

/-- Under `y - diag(B) = P *ᵥ x + s • e`, `kappa n (gramMatrix p) y` equals `4 * s - ‖x‖ ^ 2`. -/
theorem kappa_eq_of_sub_diag_eq_configMatrix_add_smul {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    {y : EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin r)} {s : ℝ}
    (hy : y.ofLp - Matrix.diag (gramMatrix p) = configMatrix p *ᵥ x.ofLp + s • onesVec n) :
    kappa n (gramMatrix p) y = 4 * s - ‖x‖ ^ 2 := by
  have h := kappa_of_sub_diag_eq_configMatrix_add_smul hp hy
  rw [kappa_def]
  linarith

/-- Squared residual expansion `‖y - dm‖² = qcqpObjective5 P B dm x s + ‖toLp(diag B) - dm‖²`
whenever `y - diag(B) = P *ᵥ x + s • e`. -/
theorem norm_sub_sq_eq_qcqpObjective5_add {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    (dm : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin r)} {s : ℝ}
    (hy : y.ofLp - Matrix.diag (gramMatrix p) = configMatrix p *ᵥ x.ofLp + s • onesVec n) :
    ‖y - dm‖ ^ 2 =
      qcqpObjective5 (configMatrix p) (gramMatrix p) dm x s +
        ‖WithLp.toLp 2 (Matrix.diag (gramMatrix p)) - dm‖ ^ 2 := by
  let P := configMatrix p
  let B := gramMatrix p
  let u := P *ᵥ x.ofLp
  let v := s • onesVec n
  let w := Matrix.diag B - dm.ofLp
  have hy_dm : (y - dm).ofLp = u + v + w := by
    ext i
    have hi := congr_fun hy i
    change y.ofLp i - B.diag i = u i + v i at hi
    change y.ofLp i - dm.ofLp i = u i + v i + (B.diag i - dm.ofLp i)
    linarith
  rw [norm_sq_eq_dotProduct, norm_sq_eq_dotProduct, hy_dm, qcqpObjective5_def]
  have hbw : (WithLp.toLp 2 (Matrix.diag B) - dm).ofLp = w := rfl
  rw [hbw]
  have hneg : Matrix.diag B - dm.ofLp = - (dm.ofLp - Matrix.diag B) := by
    ext i; simp only [Pi.sub_apply, Pi.neg_apply]; ring
  have huu : dotProduct u u = dotProduct x.ofLp ((Pᵀ * P) *ᵥ x.ofLp) := by
    dsimp [u]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
  have hvv : dotProduct v v = (n : ℝ) * s ^ 2 := by
    dsimp [v]
    rw [smul_dotProduct, dotProduct_smul, dotProduct_onesVec_self, smul_eq_mul, smul_eq_mul]
    ring
  have huv : dotProduct u v = 0 := by
    dsimp [u, v]
    rw [dotProduct_smul, dotProduct_comm, dotProduct_onesVec_configMatrix_mulVec hp, smul_zero]
  have hvu : dotProduct v u = 0 := by rw [dotProduct_comm, huv]
  have huw : dotProduct u w = - dotProduct x.ofLp (Pᵀ *ᵥ (dm.ofLp - Matrix.diag B)) := by
    dsimp [u, w]
    rw [hneg, dotProduct_neg, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct_comm]
  have hwu : dotProduct w u = - dotProduct x.ofLp (Pᵀ *ᵥ (dm.ofLp - Matrix.diag B)) := by
    rw [dotProduct_comm, huw]
  have hvw : dotProduct v w = - (s * dotProduct (onesVec n) (dm.ofLp - Matrix.diag B)) := by
    dsimp [v, w]
    rw [hneg, smul_dotProduct, dotProduct_neg, smul_eq_mul]
    ring
  have hwv : dotProduct w v = - (s * dotProduct (onesVec n) (dm.ofLp - Matrix.diag B)) := by
    rw [dotProduct_comm, hvw]
  simp only [add_dotProduct, dotProduct_add, huu, hvv, huv, hvu, huw, hwu, hvw, hwv]
  ring

/-- Substituting `s = (1 / 4) * ‖x‖ ^ 2` into `qcqpObjective5 P B dm x s` yields
`quarticObjective P B dm x`. -/
theorem qcqpObjective5_quartic_subst {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (dm : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin r)) :
    qcqpObjective5 P B dm x ((1 / 4 : ℝ) * ‖x‖ ^ 2) = quarticObjective P B dm x := by
  rw [qcqpObjective5_def, quarticObjective_def]
  have hneg : Matrix.diag B - dm.ofLp = - (dm.ofLp - Matrix.diag B) := by
    ext i; simp only [Pi.sub_apply, Pi.neg_apply]; ring
  rw [hneg, Matrix.mulVec_neg, dotProduct_neg, dotProduct_neg]
  ring

/-- Squared residual identity `‖quarticOptimalY P B x - dm‖² = quarticObjective P B dm x + C` for
an origin-centered affinely spanning configuration `p`. -/
theorem norm_quarticOptimalY_sub_sq {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    (dm : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin r)) :
    ‖quarticOptimalY (configMatrix p) (gramMatrix p) x - dm‖ ^ 2 =
      quarticObjective (configMatrix p) (gramMatrix p) dm x +
        ‖WithLp.toLp 2 (Matrix.diag (gramMatrix p)) - dm‖ ^ 2 := by
  have hy : (quarticOptimalY (configMatrix p) (gramMatrix p) x).ofLp -
      Matrix.diag (gramMatrix p) =
      configMatrix p *ᵥ x.ofLp + ((1 / 4 : ℝ) * ‖x‖ ^ 2) • onesVec n := by
    ext i; simp [ofLp_quarticOptimalY]
  rw [norm_sub_sq_eq_qcqpObjective5_add hp dm hy, qcqpObjective5_quartic_subst]

/-- For every `x : EuclideanSpace ℝ (Fin r)`, `quarticOptimalY (configMatrix p) (gramMatrix p) x`
is self-consistent for `(distMatrix p, r)`. -/
theorem isSelfConsistent_quarticOptimalY {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    (x : EuclideanSpace ℝ (Fin r)) :
    IsSelfConsistent (distMatrix p) r (quarticOptimalY (configMatrix p) (gramMatrix p) x) := by
  obtain ⟨Z, hZ⟩ := exists_isGaleMatrix hp
  have hy : (quarticOptimalY (configMatrix p) (gramMatrix p) x).ofLp -
      Matrix.diag (gramMatrix p) =
      configMatrix p *ᵥ x.ofLp + ((1 / 4 : ℝ) * ‖x‖ ^ 2) • onesVec n := by
    ext i; simp [ofLp_quarticOptimalY]
  rw [isSelfConsistent_iff_gale_and_kappa hp hZ]
  refine ⟨(hZ.transpose_mulVec_eq_zero_iff _).mpr ⟨x.ofLp, (1 / 4 : ℝ) * ‖x‖ ^ 2, hy⟩, ?_⟩
  rw [kappa_eq_of_sub_diag_eq_configMatrix_add_smul hp hy]
  ring

private lemma exists_quarticOptimalY_of_isSelfConsistent {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    {y : EuclideanSpace ℝ (Fin n)} (hy : IsSelfConsistent (distMatrix p) r y) :
    ∃ x : EuclideanSpace ℝ (Fin r), y = quarticOptimalY (configMatrix p) (gramMatrix p) x := by
  obtain ⟨Z, hZ⟩ := exists_isGaleMatrix hp
  obtain ⟨hZy, hky⟩ := (isSelfConsistent_iff_gale_and_kappa hp hZ y).mp hy
  obtain ⟨x₀, s, hxs⟩ := (hZ.transpose_mulVec_eq_zero_iff _).mp hZy
  let x : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 x₀
  have hxs' : y.ofLp - Matrix.diag (gramMatrix p) = configMatrix p *ᵥ x.ofLp + s • onesVec n := hxs
  have hs : s = (1 / 4 : ℝ) * ‖x‖ ^ 2 := by
    have hk := kappa_eq_of_sub_diag_eq_configMatrix_add_smul hp hxs'
    linarith
  refine ⟨x, ?_⟩
  ext i
  have hi := congr_fun hxs' i
  simp only [ofLp_quarticOptimalY, Pi.add_apply, Pi.sub_apply] at hi ⊢
  rw [hs] at hi
  linarith

/-- **Equivalence of unconstrained quartic minimization and EDM-constrained GPS localization.** -/
theorem isOptimalQuartic_iff_isOptimalGPS {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    (dm : EuclideanSpace ℝ (Fin n)) (xStar : EuclideanSpace ℝ (Fin r)) :
    IsOptimalQuartic (configMatrix p) (gramMatrix p) dm xStar ↔
      IsOptimalGPS (distMatrix p) r dm
        (quarticOptimalY (configMatrix p) (gramMatrix p) xStar) := by
  rw [isOptimalQuartic_iff, isOptimalGPS_iff]
  refine ⟨fun hQ ↦ ⟨isSelfConsistent_quarticOptimalY hp xStar, fun y hy ↦ ?_⟩,
    fun ⟨_, hGPS⟩ x ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := exists_quarticOptimalY_of_isSelfConsistent hp hy
    rw [gpsObjective_def, gpsObjective_def, norm_quarticOptimalY_sub_sq hp,
      norm_quarticOptimalY_sub_sq hp]
    linarith [hQ x]
  · have hy := isSelfConsistent_quarticOptimalY hp x
    have hle := hGPS _ hy
    rw [gpsObjective_def, gpsObjective_def, norm_quarticOptimalY_sub_sq hp,
      norm_quarticOptimalY_sub_sq hp] at hle
    linarith

private lemma toLp_norm_sub_sq_eq_quarticOptimalY {n r : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin r)) (q : EuclideanSpace ℝ (Fin r)) :
    WithLp.toLp 2 (fun i ↦ ‖p i - q‖ ^ 2) =
      quarticOptimalY (configMatrix p) (gramMatrix p) ((-2 : ℝ) • q) := by
  ext i
  simp only [ofLp_quarticOptimalY, Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul,
    mul_one, diag_gramMatrix_apply, norm_sub_sq_real]
  have hPx : (configMatrix p *ᵥ ((-2 : ℝ) • q).ofLp) i = - 2 * ⟪p i, q⟫ := by
    simp only [Matrix.mulVec, dotProduct, configMatrix_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnorm : (1 / 4 : ℝ) * ‖(-2 : ℝ) • q‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [norm_smul]
    norm_num
    ring
  rw [hPx, hnorm]
  ring

/-- Identity relating the unconstrained nonlinear least-squares objective `nlpObjective p dm q` and
the unconstrained quartic objective `quarticObjective P B dm (- (2 : ℝ) • q)`. -/
theorem nlpObjective_eq_quarticObjective_neg_two_smul {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    (dm : EuclideanSpace ℝ (Fin n)) (q : EuclideanSpace ℝ (Fin r)) :
    nlpObjective p dm q =
      quarticObjective (configMatrix p) (gramMatrix p) dm (- (2 : ℝ) • q) +
        ‖WithLp.toLp 2 (Matrix.diag (gramMatrix p)) - dm‖ ^ 2 := by
  have hsmul : (- (2 : ℝ) • q) = (-2 : ℝ) • q := by rw [neg_smul]
  rw [hsmul, ← gpsObjective_toLp_norm_sub_sq_eq_nlpObjective, toLp_norm_sub_sq_eq_quarticOptimalY,
    gpsObjective_def, norm_quarticOptimalY_sub_sq hp]

/-- **Equivalence of nonlinear least squares and unconstrained quartic GPS optimization.** -/
theorem isOptimalNLP_iff_isOptimalQuartic {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    (dm : EuclideanSpace ℝ (Fin n)) (qStar : EuclideanSpace ℝ (Fin r)) :
    IsOptimalNLP p dm qStar ↔
      IsOptimalQuartic (configMatrix p) (gramMatrix p) dm (- (2 : ℝ) • qStar) := by
  have hsmul : (- (2 : ℝ) • qStar) = (-2 : ℝ) • qStar := by rw [neg_smul]
  rw [hsmul, isOptimalNLP_iff_isOptimalGPS (isCenteredSpanningConfig_iff.mp hp).1,
    toLp_norm_sub_sq_eq_quarticOptimalY, ← isOptimalQuartic_iff_isOptimalGPS hp]

/-- Equivalence between the quadratically constrained quadratic program `IsOptimalQCQP5` and the
unconstrained quartic formulation `IsOptimalQuartic`. -/
theorem isOptimalQCQP5_iff_isOptimalQuartic {n r : ℕ}
    (P : Matrix (Fin n) (Fin r) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (dm : EuclideanSpace ℝ (Fin n)) (xStar : EuclideanSpace ℝ (Fin r)) (sStar : ℝ) :
    IsOptimalQCQP5 P B dm xStar sStar ↔
      ‖xStar‖ ^ 2 - 4 * sStar = 0 ∧ IsOptimalQuartic P B dm xStar := by
  rw [isOptimalQCQP5_iff, isOptimalQuartic_iff]
  refine ⟨fun ⟨hc, hopt⟩ ↦ ⟨hc, fun x ↦ ?_⟩, fun ⟨hc, hopt⟩ ↦ ⟨hc, fun x s hxs ↦ ?_⟩⟩
  · have hsStar : sStar = (1 / 4 : ℝ) * ‖xStar‖ ^ 2 := by linarith
    have hle := hopt x ((1 / 4 : ℝ) * ‖x‖ ^ 2) (by ring)
    rwa [hsStar, qcqpObjective5_quartic_subst, qcqpObjective5_quartic_subst] at hle
  · have hsStar : sStar = (1 / 4 : ℝ) * ‖xStar‖ ^ 2 := by linarith
    have hs : s = (1 / 4 : ℝ) * ‖x‖ ^ 2 := by linarith
    rw [hsStar, hs, qcqpObjective5_quartic_subst, qcqpObjective5_quartic_subst]
    exact hopt x

/-- **Equivalence of the multi-satellite QCQP and EDM-constrained GPS localization.** -/
theorem isOptimalQCQP5_iff_isOptimalGPS {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    (dm : EuclideanSpace ℝ (Fin n)) (xStar : EuclideanSpace ℝ (Fin r)) (sStar : ℝ) :
    IsOptimalQCQP5 (configMatrix p) (gramMatrix p) dm xStar sStar ↔
      ‖xStar‖ ^ 2 - 4 * sStar = 0 ∧
        IsOptimalGPS (distMatrix p) r dm
          (WithLp.toLp 2
            (configMatrix p *ᵥ xStar.ofLp + sStar • onesVec n + Matrix.diag (gramMatrix p))) := by
  rw [isOptimalQCQP5_iff_isOptimalQuartic, isOptimalQuartic_iff_isOptimalGPS hp]
  refine and_congr_right fun hc ↦ ?_
  have hsStar : sStar = (1 / 4 : ℝ) * ‖xStar‖ ^ 2 := by linarith
  rw [hsStar, ← quarticOptimalY_def]

end Papers.arxiv_2507_04358
