module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Vu Anh, Mehmet Dik, Nguyen Viet Anh,
   "Lipschitz Bounds for Persistent Laplacian Eigenvalues under One-Simplex Insertions",
   arXiv:2506.21352 (v1), https://arxiv.org/abs/2506.21352. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2506_21352.MatrixPerturbation
public import Papers.arxiv_2506_21352.PerturbationBounds

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Matrix and Four-Simplex Counterexamples for `arXiv:2506.21352v1`

Compiling counterexamples on genuine `Matrix` and `AbstractSimplicialComplex` carriers for
statement discrepancies in `main.tex` (`arXiv:2506.21352v1`):

1. **Lemma 3.5 (`\label{lem:two-sided}`, lines 533–615) — Missing square root on the left-hand
   side**:
   - Matrix counterexample (`erratum_lem_two_sided_counterexample`): for `m = 1`, `M = diag ![9]`,
     `A = zeroPadMatrix M = diag ![9, 0]`, and `u = ![0, 3]` (`‖u‖₂ = 3`),
     `B = A + u uᵀ = diag ![9, 9]` has ascending eigenvalues `(9, 9)` while `A` has `(0, 9)`,
     giving `|λ₀(B) - λ₀(A)| = 9 > 6 = 2 ‖u‖₂` (ascending alignment) and
     `|λ₁(B) - 0| = 9 > 3 = ‖u‖₂` (trailing-zero alignment).
   - Simplicial realization (`erratum_lem_two_sided_simplicial_counterexample`): on
     `K = ∂Δ⁴_{\{0..4\}} ⊔ Δ⁴_{\{5..9\}}` over `Fin 10`, inserting `σ = \{0, 1, 2, 3, 4\}` (`k = 3`)
     gives `dim U_3(K) = 1` with `Δ_3^K = (5)`, `dim U_3(K') = 2` with eigenvalues `(5, 5)`, and
     `‖∂_4 σ‖₂ = √5`, so `|λ₀(Δ_3^{K'}) - 0| = 5 > 2 √5` and `|λ₁(Δ_3^{K'}) - 0| = 5 > √5`.
2. **Theorem 3.1 (`\label{thm:lipschitz}`, lines 257–270) — Failure of `2 ‖∂σ‖₂` for
   `4`-simplex insertions (`erratum_thm_lipschitz_four_simplex_counterexample`)**:
   on `K = ∂Δ⁴_{\{0..4\}} ⊔ Δ⁴_{\{5..9\}}` over `Fin 10` (`k = 3`, `σ = \{0, 1, 2, 3, 4\}`),
   `‖∂_4 σ‖₂ = √5 > 2`, and under both ascending (leading-zero) alignment and trailing-zero
   alignment the eigenvalue shift is `5 > 2 √5 = 2 ‖∂_4 σ‖₂`.

## Main declarations

- `Papers.arxiv_2506_21352.erratum_lem_two_sided_counterexample`,
- `Papers.arxiv_2506_21352.erratum_lem_two_sided_simplicial_counterexample`,
- `Papers.arxiv_2506_21352.erratum_thm_lipschitz_four_simplex_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2506.21352v1`):
  - Lemma 3.5 (`\label{lem:two-sided}`, lines 533–615):
    `erratum_lem_two_sided_counterexample`, `erratum_lem_two_sided_simplicial_counterexample`.
  - Theorem 3.1 (`\label{thm:lipschitz}`, lines 257–270 & 618–654):
    `erratum_thm_lipschitz_four_simplex_counterexample`.

## Formalization Notes

All items above document and refute literal claims in `arXiv:2506.21352v1` on genuine carriers;
see `README.md#formalization-notes` for full details.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_21352

open scoped BigOperators InnerProductSpace Matrix
open AbstractSimplicialComplex Matrix

/-! ### 1. Matrix Counterexample to Lemma 3.5 (`lem:two-sided`) -/

section LemmaTwoSidedCounterexample

private lemma mono_nine_nine : Monotone (![9, 9] : Fin 2 → ℝ) := fun i j _ ↦ by
  fin_cases i <;> fin_cases j <;> simp

/-- **Matrix counterexample to the un-square-rooted two-sided inequality**: for `m = 1`,
`M = diag ![9]`, `A = zeroPadMatrix M = diag ![9, 0]`, and `u = ![0, 3]` (`‖u‖₂ = 3`),
the matrix `B = A + u uᵀ = diag ![9, 9]` satisfies `|λ₀(B) - λ₀(A)| = 9 > 6 = 2 ‖u‖₂`
(under ascending order) and `|λ₁(B) - 0| = 9 > 3 = ‖u‖₂` (under trailing-zero order). -/
theorem erratum_lem_two_sided_counterexample :
    ∃ (M : Matrix (Fin 1) (Fin 1) ℝ) (hM : M.PosSemidef) (u : Fin 2 → ℝ),
      let hA := isHermitian_zeroPadMatrix hM.isHermitian
      let hB := hA.add (isHermitian_vecMulVec_self u)
      2 * Real.sqrt (u ⬝ᵥ u) < |hB.eigenvaluesInc 0 - hA.eigenvaluesInc 0| ∧
      Real.sqrt (u ⬝ᵥ u) < |hB.eigenvaluesInc 1 - 0| := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (![9] : Fin 1 → ℝ)
  have hM : M.PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_diagonal _) fun x ↦ by
      have h : star x ⬝ᵥ M *ᵥ x = 9 * (x 0) ^ 2 := by
        simp [M, dotProduct, Matrix.mulVec_diagonal]
        ring
      rw [h]
      positivity
  let u : Fin 2 → ℝ := ![0, 3]
  have hu_dot : u ⬝ᵥ u = 9 := by
    simp [u, dotProduct, Fin.sum_univ_two]
    norm_num
  have hu_sqrt : Real.sqrt (u ⬝ᵥ u) = 3 := by
    rw [hu_dot, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let A := zeroPadMatrix M
  have hA_eq : A = Matrix.diagonal (![9, 0] : Fin 2 → ℝ) := by
    ext i j
    have h0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 :=
      finSumFinEquiv.symm_apply_eq.mpr rfl
    have h1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 :=
      finSumFinEquiv.symm_apply_eq.mpr rfl
    fin_cases i <;> fin_cases j <;> simp [A, M, zeroPadMatrix_def, h0, h1]
  have hA0 : (isHermitian_zeroPadMatrix hM.isHermitian).eigenvaluesInc 0 = 0 :=
    eigenvaluesInc_zeroPadMatrix_zero hM
  let B := A + Matrix.vecMulVec u u
  have hB_eq : B = Matrix.diagonal (![9, 9] : Fin 2 → ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, hA_eq, u]
    norm_num
  let hB := (isHermitian_zeroPadMatrix hM.isHermitian).add (isHermitian_vecMulVec_self u)
  let hD : (Matrix.diagonal (![9, 9] : Fin 2 → ℝ)).IsHermitian := Matrix.isHermitian_diagonal _
  have hB0 : hB.eigenvaluesInc 0 = 9 := by
    rw [Matrix.IsHermitian.eigenvaluesInc_congr hB_eq hB hD,
      hD.eigenvaluesInc_diagonal (𝕜 := ℝ) mono_nine_nine 0]
    rfl
  have hB1 : hB.eigenvaluesInc 1 = 9 := by
    rw [Matrix.IsHermitian.eigenvaluesInc_congr hB_eq hB hD,
      hD.eigenvaluesInc_diagonal (𝕜 := ℝ) mono_nine_nine 1]
    rfl
  refine ⟨M, hM, u, ?_, ?_⟩
  · change 2 * Real.sqrt (u ⬝ᵥ u) < |hB.eigenvaluesInc 0 -
      (isHermitian_zeroPadMatrix hM.isHermitian).eigenvaluesInc 0|
    rw [hu_sqrt, hB0, hA0]
    norm_num
  · change Real.sqrt (u ⬝ᵥ u) < |hB.eigenvaluesInc 1 - 0|
    rw [hu_sqrt, hB1]
    norm_num

end LemmaTwoSidedCounterexample

/-! ### 2. Four-Simplex Counterexample to Theorem 3.1 (`thm:lipschitz`) and Lemma 3.5 -/

section FourSimplexCounterexample

private def blockA0 : Finset (Fin 10) := Finset.Iio 5

private def blockB0 : Finset (Fin 10) := Finset.Ici 5

private lemma blockA0_card : blockA0.card = 5 := by decide

private lemma blockB0_card : blockB0.card = 5 := by decide

private lemma disjoint_blockA0_blockB0 : Disjoint blockA0 blockB0 := by decide

/-- Disjoint union `∂Δ⁴_{\{0..4\}} ⊔ Δ⁴_{\{5..9\}}` on `Fin 10`. -/
private def splitFourComplex : AbstractSimplicialComplex (Fin 10) where
  faces := {τ : Finset (Fin 10) | τ.Nonempty ∧ (τ ⊂ blockA0 ∨ τ ⊆ blockB0)}
  isRelLowerSet_faces := by
    rintro ρ ⟨hρ, hsub⟩
    refine ⟨hρ, fun τ hτσ hτ ↦ ?_⟩
    rcases hsub with hA | hB
    · exact ⟨hτ, Or.inl (hτσ.trans_ssubset hA)⟩
    · exact ⟨hτ, Or.inr (hτσ.trans hB)⟩
  singleton_mem v := by
    refine ⟨Finset.singleton_nonempty v, ?_⟩
    by_cases hv : v < 5
    · refine Or.inl (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.singleton_subset_iff.mpr (Finset.mem_Iio.mpr hv), fun h ↦ ?_⟩)
      have hc := congrArg Finset.card h
      rw [Finset.card_singleton, blockA0_card] at hc
      omega
    · exact Or.inr (Finset.singleton_subset_iff.mpr (Finset.mem_Ici.mpr (by omega)))

private lemma mem_splitFourComplex_iff {τ : Finset (Fin 10)} :
    τ ∈ splitFourComplex ↔ τ.Nonempty ∧ (τ ⊂ blockA0 ∨ τ ⊆ blockB0) := Iff.rfl

private lemma finite_face_splitFourComplex :
    Finite (TauCeti.SetLike.Face splitFourComplex) := by
  have hfin : splitFourComplex.faces.Finite := Set.toFinite _
  exact hfin

private lemma norm_sq_chainBoundary_hilbertBasis {V : Type*} [LinearOrder V]
    (K : AbstractSimplicialComplex V) [Finite (TauCeti.SetLike.Face K)] (k : ℕ)
    (c : K.RealizationCell (k + 1)) :
    ‖chainBoundary K k (K.hilbertBasis (k + 1) c)‖ ^ 2 = (k + 2 : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, chainBoundary_hilbertBasis K k c, inner_sum]
  have hterm : ∀ j : Fin (k + 2),
      ⟪∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) • K.hilbertBasis k (c.face i),
        (-1 : ℝ) ^ (j : ℕ) • K.hilbertBasis k (c.face j)⟫_ℝ = 1 := fun j ↦ by
    rw [sum_inner, Finset.sum_eq_single j]
    · rw [real_inner_smul_left, real_inner_smul_right, K.inner_hilbertBasis_left,
        K.hilbertBasis_apply_self, mul_one, ← pow_add, ← two_mul, pow_mul]
      norm_num
    · intro i _ hij
      have hne : c.face j ≠ c.face i := fun h ↦ hij (c.face_injective h.symm)
      rw [real_inner_smul_left, real_inner_smul_right, K.inner_hilbertBasis_right,
        K.hilbertBasis_apply_of_ne k hne]
      ring
    · simp
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_fin]
  ring

private lemma inner_chainBoundary_hilbertBasis_of_disjoint {V : Type*} [LinearOrder V]
    (K : AbstractSimplicialComplex V) [Finite (TauCeti.SetLike.Face K)] (k : ℕ)
    (c₁ c₂ : K.RealizationCell (k + 1)) (hdisj : Disjoint c₁.1.1 c₂.1.1) :
    ⟪chainBoundary K k (K.hilbertBasis (k + 1) c₁),
      chainBoundary K k (K.hilbertBasis (k + 1) c₂)⟫_ℝ = 0 := by
  rw [chainBoundary_hilbertBasis K k c₁, chainBoundary_hilbertBasis K k c₂, sum_inner]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : c₁.face i ≠ c₂.face j := by
    intro heq
    have hmem1 : (c₁.face i).vertexEmbedding 0 ∈ c₁.1.1 :=
      c₁.face_val_subset i ((c₁.face i).vertexEmbedding_mem 0)
    have hmem2 : (c₁.face i).vertexEmbedding 0 ∈ c₂.1.1 := by
      rw [heq]
      exact c₂.face_val_subset j ((c₂.face j).vertexEmbedding_mem 0)
    exact Finset.disjoint_left.mp hdisj hmem1 hmem2
  rw [real_inner_smul_left, real_inner_smul_right, K.inner_hilbertBasis_left,
    K.hilbertBasis_apply_of_ne k hne]
  ring

/-- **Four-simplex counterexample to the unconditioned linear bound**: on `V = Fin 10`, let
`K = ∂Δ⁴_{\{0..4\}} ⊔ Δ⁴_{\{5..9\}}` and insert the single `4`-simplex `σ = \{0, 1, 2, 3, 4\} ∉ K`
(`k = 3`). Then `dim U_3(K) = 1` with `λ₀(Δ_3^K) = 5`, `dim U_3(K') = 2` with
`λ₀(Δ_3^{K'}) = λ₁(Δ_3^{K'}) = 5`, and `‖∂_4 σ‖₂ = √5`. Under both ascending (leading-zero)
alignment and trailing-zero alignment, the eigenvalue shift equals `5 > 2 √5 = 2 ‖∂_4 σ‖₂`. -/
theorem erratum_thm_lipschitz_four_simplex_counterexample :
    ∃ (K : AbstractSimplicialComplex (Fin 10))
      (_ : Finite (TauCeti.SetLike.Face K))
      (σ : Finset (Fin 10)) (hcard : σ.card = 3 + 2)
      (hfaces : ∀ τ, τ.Nonempty → τ ⊂ σ → τ ∈ K),
      let K' := insertSimplex K σ (Finset.card_pos.mp (by omega)) hfaces
      σ ∉ K ∧ upDim K 3 = 1 ∧
      ∃ hdimK' : upDim K' 3 = 2,
        2 * ‖boundaryChain K σ hcard hfaces‖ <
          |upEigenvalues K' 3 (Fin.cast hdimK'.symm 0) -
            zeroPadUpEigenvalues K 3 (0 : Fin (upDim K 3 + 1))| ∧
        2 * ‖boundaryChain K σ hcard hfaces‖ <
          |upEigenvalues K' 3 (Fin.cast hdimK'.symm 1) - 0| := by
  let := finite_face_splitFourComplex
  have hcard : blockA0.card = 3 + 2 := blockA0_card
  have hnotMem : blockA0 ∉ splitFourComplex := by
    rw [mem_splitFourComplex_iff]
    rintro ⟨_, hss | hsub⟩
    · exact ssubset_irrefl blockA0 hss
    · have h0A : (0 : Fin 10) ∈ blockA0 := by decide
      have h0B : (0 : Fin 10) ∈ blockB0 := hsub h0A
      exact Finset.disjoint_left.mp disjoint_blockA0_blockB0 h0A h0B
  have hfaces : ∀ τ : Finset (Fin 10), τ.Nonempty → τ ⊂ blockA0 → τ ∈ splitFourComplex :=
    fun τ hτne hτss ↦ ⟨hτne, Or.inl hτss⟩
  let hσ : blockA0.Nonempty := Finset.card_pos.mp (by omega)
  let K' := insertSimplex splitFourComplex blockA0 hσ hfaces
  have hB0_mem : blockB0 ∈ splitFourComplex :=
    ⟨Finset.card_pos.mp (by decide : 0 < blockB0.card), Or.inr Finset.Subset.rfl⟩
  let cB : splitFourComplex.RealizationCell 4 := ⟨⟨blockB0, hB0_mem⟩, blockB0_card⟩
  have hcB_uniq : ∀ c : splitFourComplex.RealizationCell 4, c = cB := by
    intro c
    have hmem := c.1.2
    rw [mem_splitFourComplex_iff] at hmem
    rcases hmem.2 with hA | hB
    · have hlt := Finset.card_lt_card hA
      rw [c.2, blockA0_card] at hlt
      omega
    · exact RealizationCell.ext (Finset.eq_of_subset_of_card_le hB (by rw [c.2, blockB0_card]))
  let uB : splitFourComplex.HilbertChain 3 :=
    chainBoundary splitFourComplex 3 (splitFourComplex.hilbertBasis 4 cB)
  have huB_sq : ‖uB‖ ^ 2 = 5 := by
    simpa [uB] using
      (norm_sq_chainBoundary_hilbertBasis splitFourComplex 3 cB).trans (by norm_num)
  have huB_norm : ‖uB‖ = Real.sqrt 5 := by
    rw [← Real.sqrt_sq (norm_nonneg uB), huB_sq]
  have huB_ne : uB ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at huB_sq
    norm_num at huB_sq
  have hUK_eq : upImageSubmodule splitFourComplex 3 = Submodule.span ℝ {uB} := by
    apply le_antisymm
    · rintro z ⟨y, rfl⟩
      have hy : y = y cB • splitFourComplex.hilbertBasis 4 cB := by
        ext c
        rw [hcB_uniq c, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          splitFourComplex.hilbertBasis_apply_self, mul_one]
      rw [ContinuousLinearMap.coe_coe, hy, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self uB)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨splitFourComplex.hilbertBasis 4 cB, rfl⟩
  have hdimK : upDim splitFourComplex 3 = 1 := by
    rw [upDim_def, hUK_eq, finrank_span_singleton huB_ne]
  let eK : upImageSubmodule splitFourComplex 3 :=
    (Real.sqrt 5)⁻¹ • ⟨uB, ⟨splitFourComplex.hilbertBasis 4 cB, rfl⟩⟩
  have heK_ortho : Orthonormal ℝ (fun _ : Fin 1 ↦ eK) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i
    fin_cases j
    simp only [↓reduceIte, real_inner_self_eq_norm_sq]
    change ‖(Real.sqrt 5)⁻¹ • uB‖ ^ 2 = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg 5), huB_norm,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), one_pow]
  have heK_span : Submodule.span ℝ (Set.range (fun _ : Fin 1 ↦ eK)) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    have hz' : z ∈ Submodule.span ℝ {uB} := hUK_eq ▸ hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz'
    have heq : (⟨c • uB, hz⟩ : upImageSubmodule splitFourComplex 3) =
        (c * Real.sqrt 5) • eK := by
      ext1
      change c • uB = (c * Real.sqrt 5) • ((Real.sqrt 5)⁻¹ • uB)
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), mul_one]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  let bK : OrthonormalBasis (Fin 1) ℝ (upImageSubmodule splitFourComplex 3) :=
    OrthonormalBasis.mk heK_ortho (top_le_iff.mpr heK_span)
  have huB_lap : ambientUpLaplacian splitFourComplex 3 uB = (5 : ℝ) • uB := by
    rw [ambientUpLaplacian_apply]
    have hadj : ContinuousLinearMap.adjoint (chainBoundary splitFourComplex 3) uB =
        (5 : ℝ) • splitFourComplex.hilbertBasis 4 cB := by
      ext c
      rw [hcB_uniq c, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        splitFourComplex.hilbertBasis_apply_self, mul_one,
        ← splitFourComplex.inner_hilbertBasis_left 4 cB,
        ContinuousLinearMap.adjoint_inner_right]
      change ⟪uB, uB⟫_ℝ = 5
      rw [real_inner_self_eq_norm_sq, huB_sq]
    rw [hadj, map_smul]
  have hmatK : upLaplacianMatrix splitFourComplex 3 bK =
      Matrix.diagonal (fun _ : Fin 1 ↦ (5 : ℝ)) := by
    ext p q
    have hbp : bK p = eK := congrFun (OrthonormalBasis.coe_mk heK_ortho _) p
    have hbq : bK q = eK := congrFun (OrthonormalBasis.coe_mk heK_ortho _) q
    simp only [upLaplacianMatrix_apply, hbp, hbq]
    fin_cases p
    fin_cases q
    rw [Matrix.diagonal_apply_eq]
    change ⟪ambientUpLaplacian splitFourComplex 3 ((Real.sqrt 5)⁻¹ • uB),
      (Real.sqrt 5)⁻¹ • uB⟫_ℝ = 5
    rw [map_smul, huB_lap, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, huB_sq]
    have hsq5 : (Real.sqrt 5)⁻¹ * ((Real.sqrt 5)⁻¹ * (5 : ℝ)) = 1 := by
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    linarith
  have heigK0 : upEigenvalues splitFourComplex 3 ⟨0, by rw [hdimK]; simp⟩ = 5 := by
    have heig := eigenvaluesInc_upLaplacianMatrix splitFourComplex 3 bK 0
    have hD : (Matrix.diagonal (fun _ : Fin 1 ↦ (5 : ℝ))).IsHermitian :=
      Matrix.isHermitian_diagonal _
    have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr hmatK
      (isHermitian_upLaplacianMatrix splitFourComplex 3 bK) hD
    have hdiag := hD.eigenvaluesInc_diagonal (𝕜 := ℝ) (fun _ _ _ ↦ le_rfl) 0
    have hcast1 : ∀ h : 1 = upDim splitFourComplex 3,
        Fin.cast h (0 : Fin 1) = ⟨0, by rw [hdimK]; simp⟩ := fun _ ↦ Fin.ext rfl
    have hcast2 : (Fin.cast (Fintype.card_fin 1).symm (0 : Fin 1)) = 0 := Fin.ext rfl
    rw [hcast1 _] at heig
    rw [← heig, hcongr, hcast2]
    exact hdiag
  let cB' : K'.RealizationCell 4 := ⟨⟨blockB0, Or.inr hB0_mem⟩, blockB0_card⟩
  let cA' : K'.RealizationCell 4 := ⟨⟨blockA0, Or.inl rfl⟩, blockA0_card⟩
  have hc'_cases : ∀ c : K'.RealizationCell 4, c = cB' ∨ c = cA' := by
    intro c
    rcases c.1.2 with hA | hB
    · exact Or.inr (RealizationCell.ext hA)
    · have hc_eq := hcB_uniq ⟨⟨c.1.1, hB⟩, c.2⟩
      exact Or.inl (RealizationCell.ext (congrArg (fun d : splitFourComplex.RealizationCell 4 ↦
        d.1.1) hc_eq))
  have hcAB_ne : cB' ≠ cA' := fun h ↦ by
    have h0B : (0 : Fin 10) ∈ blockB0 := by
      have := congrArg (fun d : K'.RealizationCell 4 ↦ d.1.1) h
      change blockB0 = blockA0 at this
      rw [this]
      decide
    exact Finset.disjoint_left.mp disjoint_blockA0_blockB0 (by decide) h0B
  let uB' : K'.HilbertChain 3 := chainBoundary K' 3 (K'.hilbertBasis 4 cB')
  let uA' : K'.HilbertChain 3 := chainBoundary K' 3 (K'.hilbertBasis 4 cA')
  have huB'_sq : ‖uB'‖ ^ 2 = 5 := by
    simpa [uB'] using (norm_sq_chainBoundary_hilbertBasis K' 3 cB').trans (by norm_num)
  have huA'_sq : ‖uA'‖ ^ 2 = 5 := by
    simpa [uA'] using (norm_sq_chainBoundary_hilbertBasis K' 3 cA').trans (by norm_num)
  have huB'_norm : ‖uB'‖ = Real.sqrt 5 := by rw [← Real.sqrt_sq (norm_nonneg uB'), huB'_sq]
  have huA'_norm : ‖uA'‖ = Real.sqrt 5 := by rw [← Real.sqrt_sq (norm_nonneg uA'), huA'_sq]
  have horth_BA : ⟪uB', uA'⟫_ℝ = 0 :=
    inner_chainBoundary_hilbertBasis_of_disjoint K' 3 cB' cA' disjoint_blockA0_blockB0.symm
  have horth_AB : ⟪uA', uB'⟫_ℝ = 0 := by rw [real_inner_comm, horth_BA]
  let e0' : upImageSubmodule K' 3 :=
    (Real.sqrt 5)⁻¹ • ⟨uB', ⟨K'.hilbertBasis 4 cB', rfl⟩⟩
  let e1' : upImageSubmodule K' 3 :=
    (Real.sqrt 5)⁻¹ • ⟨uA', ⟨K'.hilbertBasis 4 cA', rfl⟩⟩
  let vK' : Fin 2 → upImageSubmodule K' 3 := ![e0', e1']
  have hvK'_ortho : Orthonormal ℝ vK' := by
    rw [orthonormal_iff_ite]
    intro p q
    fin_cases p <;> fin_cases q
    · simp only [↓reduceIte, real_inner_self_eq_norm_sq]
      change ‖(Real.sqrt 5)⁻¹ • uB'‖ ^ 2 = 1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg 5), huB'_norm,
        inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), one_pow]
    · rw [ite_eq_right (by decide)]
      change ⟪(Real.sqrt 5)⁻¹ • uB', (Real.sqrt 5)⁻¹ • uA'⟫_ℝ = 0
      rw [real_inner_smul_left, real_inner_smul_right, horth_BA, mul_zero, mul_zero]
    · rw [ite_eq_right (by decide)]
      change ⟪(Real.sqrt 5)⁻¹ • uA', (Real.sqrt 5)⁻¹ • uB'⟫_ℝ = 0
      rw [real_inner_smul_left, real_inner_smul_right, horth_AB, mul_zero, mul_zero]
    · simp only [↓reduceIte, real_inner_self_eq_norm_sq]
      change ‖(Real.sqrt 5)⁻¹ • uA'‖ ^ 2 = 1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg 5), huA'_norm,
        inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), one_pow]
  have hvK'_span : Submodule.span ℝ (Set.range vK') = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    obtain ⟨y', rfl⟩ := hz
    have hy' : y' = y' cB' • K'.hilbertBasis 4 cB' + y' cA' • K'.hilbertBasis 4 cA' := by
      ext c
      rw [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      rcases hc'_cases c with rfl | rfl
      · rw [K'.hilbertBasis_apply_self, K'.hilbertBasis_apply_of_ne 4 hcAB_ne, mul_one, mul_zero,
          add_zero]
      · rw [K'.hilbertBasis_apply_of_ne 4 hcAB_ne.symm, K'.hilbertBasis_apply_self, mul_zero,
          mul_one, zero_add]
    have hz_eq : (⟨(chainBoundary K' 3).toLinearMap y', ⟨y', rfl⟩⟩ :
        upImageSubmodule K' 3) =
        (y' cB' * Real.sqrt 5) • vK' 0 + (y' cA' * Real.sqrt 5) • vK' 1 := by
      ext1
      change chainBoundary K' 3 y' =
        (y' cB' * Real.sqrt 5) • ((Real.sqrt 5)⁻¹ • uB') +
          (y' cA' * Real.sqrt 5) • ((Real.sqrt 5)⁻¹ • uA')
      conv_lhs => rw [hy']
      rw [map_add, map_smul, map_smul]
      change y' cB' • uB' + y' cA' • uA' = _
      have hsq5 : Real.sqrt 5 * (Real.sqrt 5)⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))
      rw [smul_smul, smul_smul, mul_assoc, mul_assoc, hsq5, mul_one, mul_one]
    rw [hz_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let bK' : OrthonormalBasis (Fin 2) ℝ (upImageSubmodule K' 3) :=
    OrthonormalBasis.mk hvK'_ortho (top_le_iff.mpr hvK'_span)
  have hdimK' : upDim K' 3 = 2 := by
    rw [upDim_def, Module.finrank_eq_card_basis bK'.toBasis, Fintype.card_fin]
  have hadj_B' : ContinuousLinearMap.adjoint (chainBoundary K' 3) uB' =
      (5 : ℝ) • K'.hilbertBasis 4 cB' := by
    ext c
    rcases hc'_cases c with rfl | rfl
    · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, K'.hilbertBasis_apply_self, mul_one,
        ← K'.inner_hilbertBasis_left 4 cB', ContinuousLinearMap.adjoint_inner_right]
      change ⟪uB', uB'⟫_ℝ = 5
      rw [real_inner_self_eq_norm_sq, huB'_sq]
    · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, K'.hilbertBasis_apply_of_ne 4 hcAB_ne.symm,
        mul_zero, ← K'.inner_hilbertBasis_left 4 cA', ContinuousLinearMap.adjoint_inner_right]
      exact horth_AB
  have hadj_A' : ContinuousLinearMap.adjoint (chainBoundary K' 3) uA' =
      (5 : ℝ) • K'.hilbertBasis 4 cA' := by
    ext c
    rcases hc'_cases c with rfl | rfl
    · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, K'.hilbertBasis_apply_of_ne 4 hcAB_ne,
        mul_zero, ← K'.inner_hilbertBasis_left 4 cB', ContinuousLinearMap.adjoint_inner_right]
      exact horth_BA
    · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, K'.hilbertBasis_apply_self, mul_one,
        ← K'.inner_hilbertBasis_left 4 cA', ContinuousLinearMap.adjoint_inner_right]
      change ⟪uA', uA'⟫_ℝ = 5
      rw [real_inner_self_eq_norm_sq, huA'_sq]
  have hmatK' : upLaplacianMatrix K' 3 bK' =
      Matrix.diagonal (fun _ : Fin 2 ↦ (5 : ℝ)) := by
    have hinv5 : (Real.sqrt 5)⁻¹ * ((Real.sqrt 5)⁻¹ * (5 : ℝ)) = 1 := by
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    ext p q
    have hbp : bK' p = vK' p := congrFun (OrthonormalBasis.coe_mk hvK'_ortho _) p
    have hbq : bK' q = vK' q := congrFun (OrthonormalBasis.coe_mk hvK'_ortho _) q
    simp only [upLaplacianMatrix_apply, hbp, hbq]
    fin_cases p <;> fin_cases q
    · rw [Matrix.diagonal_apply_eq]
      change ⟪chainBoundary K' 3 (ContinuousLinearMap.adjoint (chainBoundary K' 3)
        ((Real.sqrt 5)⁻¹ • uB')), (Real.sqrt 5)⁻¹ • uB'⟫_ℝ = 5
      rw [map_smul, hadj_B', map_smul, map_smul, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, huB'_sq]
      linarith
    · rw [Matrix.diagonal_apply_ne _ (by decide)]
      change ⟪chainBoundary K' 3 (ContinuousLinearMap.adjoint (chainBoundary K' 3)
        ((Real.sqrt 5)⁻¹ • uA')), (Real.sqrt 5)⁻¹ • uB'⟫_ℝ = 0
      rw [map_smul, hadj_A', map_smul, map_smul, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, horth_AB, mul_zero, mul_zero, mul_zero]
    · rw [Matrix.diagonal_apply_ne _ (by decide)]
      change ⟪chainBoundary K' 3 (ContinuousLinearMap.adjoint (chainBoundary K' 3)
        ((Real.sqrt 5)⁻¹ • uB')), (Real.sqrt 5)⁻¹ • uA'⟫_ℝ = 0
      rw [map_smul, hadj_B', map_smul, map_smul, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, horth_BA, mul_zero, mul_zero, mul_zero]
    · rw [Matrix.diagonal_apply_eq]
      change ⟪chainBoundary K' 3 (ContinuousLinearMap.adjoint (chainBoundary K' 3)
        ((Real.sqrt 5)⁻¹ • uA')), (Real.sqrt 5)⁻¹ • uA'⟫_ℝ = 5
      rw [map_smul, hadj_A', map_smul, map_smul, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, huA'_sq]
      linarith
  have hD2 : (Matrix.diagonal (fun _ : Fin 2 ↦ (5 : ℝ))).IsHermitian :=
    Matrix.isHermitian_diagonal _
  have hmono5 : Monotone (fun _ : Fin 2 ↦ (5 : ℝ)) := fun _ _ _ ↦ le_rfl
  have heigK'0 : upEigenvalues K' 3 (Fin.cast hdimK'.symm 0) = 5 := by
    have heig := eigenvaluesInc_upLaplacianMatrix K' 3 bK' 0
    have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr hmatK'
      (isHermitian_upLaplacianMatrix K' 3 bK') hD2
    have hdiag := hD2.eigenvaluesInc_diagonal (𝕜 := ℝ) hmono5 0
    have hcast1 : ∀ h : 2 = upDim K' 3,
        Fin.cast h (0 : Fin 2) = Fin.cast hdimK'.symm 0 := fun _ ↦ Fin.ext rfl
    have hcast2 : (Fin.cast (Fintype.card_fin 2).symm (0 : Fin 2)) = 0 := Fin.ext rfl
    rw [hcast1 _] at heig
    rw [← heig, hcongr, hcast2]
    exact hdiag
  have heigK'1 : upEigenvalues K' 3 (Fin.cast hdimK'.symm 1) = 5 := by
    have heig := eigenvaluesInc_upLaplacianMatrix K' 3 bK' 1
    have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr hmatK'
      (isHermitian_upLaplacianMatrix K' 3 bK') hD2
    have hdiag := hD2.eigenvaluesInc_diagonal (𝕜 := ℝ) hmono5 1
    have hcast1 : ∀ h : 2 = upDim K' 3,
        Fin.cast h (1 : Fin 2) = Fin.cast hdimK'.symm 1 := fun _ ↦ Fin.ext rfl
    have hcast2 : (Fin.cast (Fintype.card_fin 2).symm (1 : Fin 2)) = 1 := Fin.ext rfl
    rw [hcast1 _] at heig
    rw [← heig, hcongr, hcast2]
    exact hdiag
  have hnorm_bd : ‖boundaryChain splitFourComplex blockA0 hcard hfaces‖ = Real.sqrt 5 := by
    rw [norm_boundaryChain splitFourComplex blockA0 hcard hfaces]
    norm_num
  have hlt : 2 * Real.sqrt 5 < 5 := by
    refine (sq_lt_sq₀ (by positivity) (by norm_num)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨splitFourComplex, finite_face_splitFourComplex, blockA0, hcard, hfaces, hnotMem,
    hdimK, hdimK', ?_, ?_⟩
  · change 2 * ‖boundaryChain splitFourComplex blockA0 hcard hfaces‖ <
      |upEigenvalues K' 3 (Fin.cast hdimK'.symm 0) -
        zeroPadUpEigenvalues splitFourComplex 3 (0 : Fin (upDim splitFourComplex 3 + 1))|
    rw [hnorm_bd, heigK'0, zeroPadUpEigenvalues_zero]
    simpa using hlt
  · change 2 * ‖boundaryChain splitFourComplex blockA0 hcard hfaces‖ <
      |upEigenvalues K' 3 (Fin.cast hdimK'.symm 1) - 0|
    rw [hnorm_bd, heigK'1]
    simpa using hlt

/-- **Simplicial complex realization of the un-square-rooted two-sided counterexample**: on
`splitFourComplex` (`dim U_3(K) = 1`), inserting the `4`-simplex `σ = {0, 1, 2, 3, 4}` yields
`|λ₀(Δ_3^{K'}) - 0| = 5 > 2 ‖∂_4 σ‖₂` and `|λ₁(Δ_3^{K'}) - 0| = 5 > ‖∂_4 σ‖₂`. -/
theorem erratum_lem_two_sided_simplicial_counterexample :
    ∃ (K : AbstractSimplicialComplex (Fin 10))
      (_ : Finite (TauCeti.SetLike.Face K))
      (σ : Finset (Fin 10)) (hcard : σ.card = 3 + 2)
      (hfaces : ∀ τ, τ.Nonempty → τ ⊂ σ → τ ∈ K),
      let K' := insertSimplex K σ (Finset.card_pos.mp (by omega)) hfaces
      σ ∉ K ∧ upDim K 3 = 1 ∧
      ∃ hdimK' : upDim K' 3 = 2,
        2 * ‖boundaryChain K σ hcard hfaces‖ <
          |upEigenvalues K' 3 (Fin.cast hdimK'.symm 0) -
            zeroPadUpEigenvalues K 3 (0 : Fin (upDim K 3 + 1))| ∧
        ‖boundaryChain K σ hcard hfaces‖ <
          |upEigenvalues K' 3 (Fin.cast hdimK'.symm 1) - 0| := by
  obtain ⟨K, hfin, σ, hcard, hfaces, hnotMem, hdimK, hdimK', h0, h1⟩ :=
    erratum_thm_lipschitz_four_simplex_counterexample
  refine ⟨K, hfin, σ, hcard, hfaces, hnotMem, hdimK, hdimK', h0, ?_⟩
  have hnorm_pos : 0 < ‖boundaryChain K σ hcard hfaces‖ := by
    rw [norm_boundaryChain K σ hcard hfaces]
    positivity
  linarith

end FourSimplexCounterexample

end Papers.arxiv_2506_21352
