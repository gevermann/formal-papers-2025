module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Eising, Jorge Cortes, "Set-valued
   regression and cautious suboptimization: From noisy data to optimality", arXiv:2506.07622,
   https://arxiv.org/abs/2506.07622v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2506_07622.SetValuedRegression

import PaperLib.Optimization.Conic.SProcedure

/-!
# Parameter Nonnegativity, Spectral Inertia, and Convexity Criteria for Cautious Suboptimization

This module formalizes Section III-C of Jaap Eising and Jorge Cortés, *Set-valued regression and
cautious suboptimization: From noisy data to optimality* (`arXiv:2506.07622v1`), under standard
Lean axioms:

1. **Elementwise positivity and positive-eigenvalue inertia**: strict orthant predicate `IsElemPos`,
   spectral quadratic-form diagonalization, and the Haynsworth positive-eigenvalue criterion.
2. **Data-driven test for parameter nonnegativity**: origin membership tests, coordinatewise infima
   over `quadSet N`, full-row-rank necessity, and the spectral/Schur orthant characterization.
3. **Convexity and strict convexity of candidate functions and upper bounds**: nonnegative/nonzero
   combinations of convex and strictly convex basis functions and compactness-based supremum
   preservation for `phiUpper`.
4. **LSE + uncertainty decomposition and convexity of the uncertainty**: convexity and strict
   convexity of `phiUpper` from `phiLSE` and `uncertainty`, weighted cautious objectives, and
   uncertainty convexity under `-N₂₂⁻¹ φ(z) ≥ 0`.
5. **Non-vacuity and sharpness benchmarks**: two-parameter quadratic regression benchmarks for both
   noiseless (`N ≤ 0`) and noisy (`1` positive eigenvalue) orthant tests, plus convexity of
   `uncertainty` and strict convexity of `phiUpper` strictly beyond nonnegative parameters.

## Main declarations

- `Papers.arxiv_2506_07622.IsElemPos`, `Papers.arxiv_2506_07622.card_pos_eigenvalues_le_one`,
  `Papers.arxiv_2506_07622.card_pos_eigenvalues_eq_one_iff_schurComp_pos`.
- `Papers.arxiv_2506_07622.zero_mem_consistentParams_iff`,
  `Papers.arxiv_2506_07622.rank_eq_of_consistentParams_subset_nonneg`,
  `Papers.arxiv_2506_07622.quadSet_subset_nonneg_iff`,
  `Papers.arxiv_2506_07622.consistentParams_subset_nonneg_iff`.
- `Papers.arxiv_2506_07622.convexOn_paramFun`,
  `Papers.arxiv_2506_07622.strictConvexOn_paramFun`,
  `Papers.arxiv_2506_07622.strictConvexOn_phiUpper_of_isCompact`,
  `Papers.arxiv_2506_07622.convexOn_phiUpper_consistentParams`,
  `Papers.arxiv_2506_07622.strictConvexOn_phiUpper_consistentParams`.
- `Papers.arxiv_2506_07622.convexOn_phiUpper_quadSet_of_phiLSE_and_uncertainty`,
  `Papers.arxiv_2506_07622.strictConvexOn_phiUpper_quadSet_of_phiLSE_or_uncertainty`,
  `Papers.arxiv_2506_07622.convexOn_uncertainty_quadSet`,
  `Papers.arxiv_2506_07622.convexOn_uncertainty_consistentParams`.
- `Papers.arxiv_2506_07622.exists_noiseless_nonneg_strictConvex_benchmark`,
  `Papers.arxiv_2506_07622.exists_noisy_posEig_nonneg_strictConvex_benchmark`,
  `Papers.arxiv_2506_07622.exists_uncertainty_convex_beyond_nonneg_params_benchmark`.

## Source correspondence

In `main.tex` (`arXiv:2506.07622v1`):
- Section II, lines 290–296 (`ℝ^k_{≥0}` and `ℝ^k_{>0}`): `IsElemPos`.
- Section III-C, lines 800–898 (Lemma III.4 `\label{lem:gam positive}`, Corollary III.5
  `\label{cor:convexity}`, origin test `0 ∈ Γ ↔ Yᵀ ∈ Z(Π)`):
  `card_pos_eigenvalues_eq_one_iff_schurComp_pos`, `consistentParams_subset_nonneg_iff`,
  `zero_mem_consistentParams_iff`, `convexOn_paramFun_and_phiUpper_consistentParams`,
  `strictConvexOn_paramFun_and_phiUpper_consistentParams`.
- Section III-C, lines 907–975 (LSE + uncertainty decomposition, Corollary III.6
  `\label{cor:conv uncert}`): `convexOn_phiUpper_quadSet_of_phiLSE_and_uncertainty`,
  `strictConvexOn_phiUpper_quadSet_of_phiLSE_or_uncertainty`, `convexOn_uncertainty_quadSet`,
  `convexOn_uncertainty_consistentParams`, `convexOn_phiUpper_weightedMatrix`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Set
open scoped Matrix MatrixOrder

namespace Papers.arxiv_2506_07622

/-! ### Elementwise Positivity and Positive-Eigenvalue Inertia -/

section OrthantAndInertia
variable {k : ℕ}

/-- Elementwise strict positivity `v ∈ ℝ^k_{>0}`, meaning `0 < v i` for every coordinate `i`. -/
def IsElemPos (v : Fin k → ℝ) : Prop := ∀ i, 0 < v i
/-- Definitional expansion of `IsElemPos`. -/
lemma isElemPos_def (v : Fin k → ℝ) : IsElemPos v = ∀ i, 0 < v i := by rfl
/-- Coordinatewise characterization of `IsElemPos`. -/
@[simp, grind =] lemma isElemPos_iff {v : Fin k → ℝ} : IsElemPos v ↔ ∀ i, 0 < v i := by rfl
/-- Every elementwise strictly positive vector is elementwise nonnegative (`0 ≤ v`). -/
lemma IsElemPos.nonneg {v : Fin k → ℝ} (hv : IsElemPos v) : 0 ≤ v := fun i ↦ (hv i).le
/-- For `0 < k`, an elementwise strictly positive vector is nonzero. -/
lemma IsElemPos.ne_zero {v : Fin k → ℝ} (hk : 0 < k) (hv : IsElemPos v) : v ≠ 0 := fun h0 ↦ by
  simpa [h0] using hv ⟨0, hk⟩
/-- Elementwise strict positivity is closed under addition. -/
lemma IsElemPos.add {u v : Fin k → ℝ} (hu : IsElemPos u) (hv : IsElemPos v) :
    IsElemPos (u + v) := fun i ↦ add_pos (hu i) (hv i)
/-- Adding an elementwise nonnegative vector preserves `IsElemPos`. -/
lemma IsElemPos.add_nonneg {u v : Fin k → ℝ} (hu : IsElemPos u) (hv : 0 ≤ v) :
    IsElemPos (u + v) := fun i ↦ add_pos_of_pos_of_nonneg (hu i) (hv i)
/-- Positive scalar multiplication preserves `IsElemPos`. -/
lemma IsElemPos.smul {c : ℝ} {v : Fin k → ℝ} (hc : 0 < c) (hv : IsElemPos v) :
    IsElemPos (c • v) := fun i ↦ mul_pos hc (hv i)
/-- On `Fin 0 → ℝ`, elementwise strict positivity holds vacuously. -/
lemma isElemPos_fin_zero (v : Fin 0 → ℝ) : IsElemPos v := fun i ↦ Fin.elim0 i

private lemma quadForm_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hH : M.IsHermitian) (x : ι → ℝ) :
    x ⬝ᵥ M *ᵥ x =
      ∑ i : ι, hH.eigenvalues i * (((hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ x) i) ^ 2 := by
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  have hspec : M = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  conv_lhs => rw [hspec]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma quadForm_eigenvectorUnitary_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hH : M.IsHermitian) (c : ι → ℝ) :
    ((hH.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ c) ⬝ᵥ
        M *ᵥ ((hH.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ c) =
      ∑ i : ι, hH.eigenvalues i * (c i) ^ 2 := by
  have hunit : (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *
      (hH.eigenvectorUnitary : Matrix ι ι ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  rw [quadForm_eq_sum_eigenvalues hH, Matrix.mulVec_mulVec, hunit, Matrix.one_mulVec]

private lemma le_zero_iff_eigenvalues_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hSymm : M.IsSymm) :
    M ≤ 0 ↔ ∀ i : ι, (Matrix.isHermitian_iff_isSymm.mpr hSymm).eigenvalues i ≤ 0 := by
  let hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  rw [Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
  refine ⟨fun ⟨_, hall⟩ i ↦ ?_, fun heig ↦ ⟨hSymm, fun x ↦ ?_⟩⟩
  · have h := hall ((hH.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ Pi.single i (1 : ℝ))
    rw [quadForm_eigenvectorUnitary_mulVec hH] at h
    simpa [Pi.single_apply] using h
  · rw [quadForm_eq_sum_eigenvalues hH]
    exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (heig i) (sq_nonneg _)

private lemma card_pos_eigenvalues_eq_zero_iff_le_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hSymm : M.IsSymm) :
    Finset.card {i : ι | 0 < (Matrix.isHermitian_iff_isSymm.mpr hSymm).eigenvalues i} = 0 ↔
      M ≤ 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff, le_zero_iff_eigenvalues_nonpos hSymm]
  simp only [Finset.mem_univ, forall_true_left, not_lt]

/-- If `N` is symmetric and `-block22 N` is positive definite, then `N` has at most one strictly
positive eigenvalue. -/
theorem card_pos_eigenvalues_le_one {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ}
    (hSymm : N.IsSymm) (h22 : (-block22 N).PosDef) :
    Finset.card {u : Unit ⊕ Fin k |
      0 < (Matrix.isHermitian_iff_isSymm.mpr hSymm).eigenvalues u} ≤ 1 := by
  let hH : N.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  let U : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ := hH.eigenvectorUnitary
  by_contra hgt
  rw [not_le, Finset.one_lt_card_iff] at hgt
  obtain ⟨u₁, u₂, hu₁, hu₂, hne⟩ := hgt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
  set α₁ : ℝ := U (Sum.inl ()) u₁; set α₂ : ℝ := U (Sum.inl ()) u₂
  set β₁ : ℝ := if α₁ = 0 then 1 else α₂; set β₂ : ℝ := if α₁ = 0 then 0 else -α₁
  set c : Unit ⊕ Fin k → ℝ := β₁ • Pi.single u₁ (1 : ℝ) + β₂ • Pi.single u₂ (1 : ℝ)
  have hc_u₁ : c u₁ = β₁ := by simp [c, hne]
  have hc_u₂ : c u₂ = β₂ := by simp [c, Ne.symm hne]
  have hc_other : ∀ u, u ≠ u₁ → u ≠ u₂ → c u = 0 := fun u h1 h2 ↦ by simp [c, h1, h2]
  set x : Unit ⊕ Fin k → ℝ := U *ᵥ c
  have hx_inl : x (Sum.inl ()) = 0 := by
    have hmul : x (Sum.inl ()) = β₁ * α₁ + β₂ * α₂ := by
      simp [x, c, Matrix.mulVec_add, Matrix.mulVec_smul, α₁, α₂]
    rw [hmul]; by_cases hα₁ : α₁ = 0
    · simp [β₁, β₂, hα₁]
    · simp [β₁, β₂, hα₁]; ring
  have hpos_quad : 0 < x ⬝ᵥ N *ᵥ x := by
    rw [quadForm_eigenvectorUnitary_mulVec hH,
      ← Finset.sum_subset (Finset.subset_univ ({u₁, u₂} : Finset (Unit ⊕ Fin k)))]
    · rw [Finset.sum_pair hne, hc_u₁, hc_u₂]
      by_cases hα₁ : α₁ = 0
      · simp only [β₁, β₂, hα₁, ↓reduceIte, one_pow, mul_one, zero_pow two_ne_zero,
          mul_zero, add_zero]
        exact hu₁
      · simp only [β₁, β₂, hα₁, ↓reduceIte]
        linarith [mul_pos hu₂ (sq_pos_of_ne_zero (neg_ne_zero.mpr hα₁)),
          mul_nonneg hu₁.le (sq_nonneg α₂)]
    · intro u _ hu_not
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
      rw [hc_other u hu_not.1 hu_not.2, zero_pow two_ne_zero, mul_zero]
  set y : Fin k → ℝ := fun i ↦ x (Sum.inr i)
  have hx_eq : x = Sum.elim (fun _ : Unit ↦ (0 : ℝ)) y := by
    ext (⟨⟩ | i)
    · exact hx_inl
    · rfl
  have hnonpos_quad : x ⬝ᵥ N *ᵥ x ≤ 0 := by
    have hq : x ⬝ᵥ N *ᵥ x = -(y ⬝ᵥ (-block22 N) *ᵥ y) := by
      rw [hx_eq]
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
        Sum.elim_inl, Sum.elim_inr, zero_mul, mul_zero, zero_add, Matrix.neg_apply, block22_apply]
      simp [mul_neg, Finset.sum_neg_distrib]
    rw [hq, neg_nonpos]
    simpa only [star_trivial] using h22.posSemidef.dotProduct_mulVec_nonneg y
  linarith

/-- For symmetric `N` with `(-block22 N).PosDef`, `N` has exactly one positive eigenvalue if and
only if `¬ N ≤ 0`. -/
theorem card_pos_eigenvalues_eq_one_iff_not_le_zero
    {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ}
    (hSymm : N.IsSymm) (h22 : (-block22 N).PosDef) :
    Finset.card {u : Unit ⊕ Fin k |
      0 < (Matrix.isHermitian_iff_isSymm.mpr hSymm).eigenvalues u} = 1 ↔ ¬ N ≤ 0 := by
  have hle := card_pos_eigenvalues_le_one hSymm h22
  rw [← card_pos_eigenvalues_eq_zero_iff_le_zero hSymm]; omega

/-- Haynsworth positive-eigenvalue criterion: for symmetric `N` with `(-block22 N).PosDef`, `N` has
exactly one strictly positive eigenvalue if and only if `0 < schurComp N`. -/
theorem card_pos_eigenvalues_eq_one_iff_schurComp_pos
    {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ}
    (hSymm : N.IsSymm) (h22 : (-block22 N).PosDef) :
    Finset.card {u : Unit ⊕ Fin k |
      0 < (Matrix.isHermitian_iff_isSymm.mpr hSymm).eigenvalues u} = 1 ↔ 0 < schurComp N := by
  rw [card_pos_eigenvalues_eq_one_iff_not_le_zero hSymm h22,
    le_zero_iff_schurComp_nonpos hSymm h22, not_le]

/-- When `N` is symmetric, `(-block22 N).PosDef`, and `quadSet N` is nonempty, `N ≤ 0` holds if and
only if `schurComp N = 0`. -/
theorem le_zero_iff_schurComp_eq_zero_of_nonempty
    {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ}
    (hSymm : N.IsSymm) (h22 : (-block22 N).PosDef) (hne : (quadSet N).Nonempty) :
    N ≤ 0 ↔ schurComp N = 0 := by
  have hs : 0 ≤ schurComp N := (quadSet_nonempty_iff_schurComp_nonneg hSymm h22).mp hne
  rw [le_zero_iff_schurComp_nonpos hSymm h22]
  exact ⟨fun h ↦ le_antisymm h hs, fun h ↦ h.le⟩

/-- Spectral dichotomy for nonempty `quadSet N` under `N.IsSymm` and `(-block22 N).PosDef`: either
`N ≤ 0` (with `schurComp N = 0`) or `N` has exactly one positive eigenvalue (with
`0 < schurComp N`). -/
theorem le_zero_or_card_pos_eigenvalues_eq_one
    {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ}
    (hSymm : N.IsSymm) (h22 : (-block22 N).PosDef) (hne : (quadSet N).Nonempty) :
    (N ≤ 0 ∧ schurComp N = 0) ∨
      (Finset.card {u : Unit ⊕ Fin k |
        0 < (Matrix.isHermitian_iff_isSymm.mpr hSymm).eigenvalues u} = 1 ∧ 0 < schurComp N) := by
  have hs : 0 ≤ schurComp N := (quadSet_nonempty_iff_schurComp_nonneg hSymm h22).mp hne
  rcases hs.eq_or_lt with hs0 | hs_pos
  · exact Or.inl ⟨(le_zero_iff_schurComp_nonpos hSymm h22).mpr hs0.symm.le, hs0.symm⟩
  · exact Or.inr ⟨(card_pos_eigenvalues_eq_one_iff_schurComp_pos hSymm h22).mpr hs_pos, hs_pos⟩

end OrthantAndInertia

/-! ### Data-Driven Test for Parameter Nonnegativity -/

section ParameterNonnegativity
variable {k T : ℕ}

/-- Origin membership in `quadSet N`: `0 ∈ quadSet N` if and only if `0 ≤ block11 N`. -/
theorem zero_mem_quadSet_iff {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ} :
    (0 : Fin k → ℝ) ∈ quadSet N ↔ 0 ≤ block11 N := by
  rw [mem_quadSet_iff, quadForm_eq_blocks]
  simp [dotProduct_zero, zero_dotProduct, Matrix.mulVec_zero]
/-- Data-driven origin test: `0 ∈ consistentParams P Y Φ` if and only if `Y ∈ quadSet P`. -/
theorem zero_mem_consistentParams_iff {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ} :
    (0 : Fin k → ℝ) ∈ consistentParams P Y Φ ↔ Y ∈ quadSet P := by
  rw [mem_consistentParams_iff, Matrix.zero_vecMul, sub_zero]

/-- Exact coordinatewise minimum of `γ ↦ γ i` over a nonempty ellipsoidal `quadSet N`. -/
theorem sInf_coord_quadSet {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ}
    (hSymm : N.IsSymm) (h22 : (-block22 N).PosDef) (hne : (quadSet N).Nonempty) (i : Fin k) :
    sInf ((fun γ : Fin k → ℝ ↦ γ i) '' quadSet N) =
      (-(block22 N)⁻¹ *ᵥ block21 N) i -
        Real.sqrt (schurComp N *
          ((Pi.single i (1 : ℝ)) ⬝ᵥ (-(block22 N)⁻¹) *ᵥ (Pi.single i (1 : ℝ)))) := by
  let e : Fin k → ℝ := Pi.single i (1 : ℝ)
  let φ_coord : Fin k → EuclideanSpace ℝ (Fin 0) → ℝ := fun j _ ↦ e j
  have hbasis : basisVec φ_coord 0 = e := by ext j; rw [basisVec_apply]
  have hparam : ∀ γ : Fin k → ℝ, paramFun φ_coord γ 0 = γ i := fun γ ↦ by
    rw [paramFun_def, hbasis]; exact dotProduct_single_one γ i
  have himg : ((fun γ : Fin k → ℝ ↦ γ i) '' quadSet N) =
      ((fun γ ↦ paramFun φ_coord γ 0) '' quadSet N) := by simp_rw [hparam]
  have hlse : -(block12 N ⬝ᵥ (block22 N)⁻¹ *ᵥ basisVec φ_coord 0) =
      (-(block22 N)⁻¹ *ᵥ block21 N) i := by
    rw [← phiLSE_eq_neg_dotProduct φ_coord hSymm 0, phiLSE_def, hparam, lseParam_def]
  rw [himg, ← phiLower_def, phiLower_quadSet φ_coord hSymm h22 hne 0, hlse, hbasis]

private lemma forall_coord_nonneg_quadSet_iff_of_schurComp_pos
    {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ}
    (hSymm : N.IsSymm) (h22 : (-block22 N).PosDef) (hs : 0 < schurComp N) (i : Fin k) :
    (∀ γ ∈ quadSet N, 0 ≤ γ i) ↔
      0 < (-(block22 N)⁻¹ *ᵥ block21 N) i ∧
        schurComp N +
          ((Pi.single i (1 : ℝ)) ⬝ᵥ (block22 N)⁻¹ *ᵥ block21 N) ^ 2 /
            ((Pi.single i (1 : ℝ)) ⬝ᵥ (block22 N)⁻¹ *ᵥ (Pi.single i (1 : ℝ))) ≤ 0 := by
  have hne : (quadSet N).Nonempty := (quadSet_nonempty_iff_schurComp_nonneg hSymm h22).mpr hs.le
  have hK_img : IsCompact ((fun γ : Fin k → ℝ ↦ γ i) '' quadSet N) :=
    (isCompact_quadSet hSymm h22).image (continuous_apply i)
  have hle_iff : (∀ γ ∈ quadSet N, 0 ≤ γ i) ↔
      0 ≤ sInf ((fun γ : Fin k → ℝ ↦ γ i) '' quadSet N) := by
    rw [le_csInf_iff hK_img.bddBelow (hne.image _), forall_mem_image]
  rw [hle_iff, sInf_coord_quadSet hSymm h22 hne i, sub_nonneg]
  set e : Fin k → ℝ := Pi.single i (1 : ℝ)
  have he_ne : e ≠ 0 := fun h0 ↦ by simpa [e] using congrFun h0 i
  set d_pos : ℝ := e ⬝ᵥ (-(block22 N)⁻¹) *ᵥ e
  have hQpos : (-(block22 N)⁻¹).PosDef := by rw [← inv_neg_block22 h22]; exact h22.inv
  have hd_pos : 0 < d_pos := by
    simpa only [d_pos, star_trivial] using hQpos.dotProduct_mulVec_pos he_ne
  set d : ℝ := e ⬝ᵥ (block22 N)⁻¹ *ᵥ e
  have hd_eq : d_pos = -d := by simp only [d_pos, d, Matrix.neg_mulVec, dotProduct_neg]
  have hd_neg : d < 0 := by linarith
  have hsd_eq : schurComp N * d = -(schurComp N * d_pos) := by rw [hd_eq]; ring
  set c_i : ℝ := (-(block22 N)⁻¹ *ᵥ block21 N) i
  have hc_sq : (e ⬝ᵥ (block22 N)⁻¹ *ᵥ block21 N) ^ 2 = c_i ^ 2 := by
    have hdot : e ⬝ᵥ (block22 N)⁻¹ *ᵥ block21 N = -c_i := by simp [e, c_i, Matrix.neg_mulVec]
    rw [hdot, neg_sq]
  have hrad_pos : 0 < Real.sqrt (schurComp N * d_pos) := Real.sqrt_pos.mpr (mul_pos hs hd_pos)
  rw [hc_sq]
  refine ⟨fun hle ↦ ?_, fun ⟨hc_pos, hineq⟩ ↦ ?_⟩
  · have hc_pos : 0 < c_i := lt_of_lt_of_le hrad_pos hle
    have hsq_le : schurComp N * d_pos ≤ c_i ^ 2 := by
      have h1 := mul_le_mul hle hle hrad_pos.le hc_pos.le
      rwa [Real.mul_self_sqrt (mul_nonneg hs.le hd_pos.le), ← sq] at h1
    have hsum_eq : schurComp N + c_i ^ 2 / d = (schurComp N * d + c_i ^ 2) / d := by
      rw [add_div, mul_div_cancel_right₀ _ hd_neg.ne]
    refine ⟨hc_pos,
      hsum_eq ▸ div_nonpos_of_nonneg_of_nonpos (by linarith [hsd_eq, hsq_le]) hd_neg.le⟩
  · have hmul_nonneg : 0 ≤ (schurComp N + c_i ^ 2 / d) * d :=
      mul_nonneg_of_nonpos_of_nonpos hineq hd_neg.le
    have hexpand : (schurComp N + c_i ^ 2 / d) * d = schurComp N * d + c_i ^ 2 := by
      rw [add_mul, div_mul_cancel₀ _ hd_neg.ne]
    calc Real.sqrt (schurComp N * d_pos)
        ≤ Real.sqrt (c_i ^ 2) := Real.sqrt_le_sqrt (by linarith [hsd_eq, hexpand, hmul_nonneg])
      _ = c_i := Real.sqrt_sq hc_pos.le

/-- Characterization of `quadSet N ⊆ ℝ^k_{≥0}` for symmetric `N` with `(-block22 N).PosDef` and
nonempty `quadSet N`. -/
theorem quadSet_subset_nonneg_iff {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ}
    (hSymm : N.IsSymm) (h22 : (-block22 N).PosDef) (hne : (quadSet N).Nonempty) :
    let hH : N.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
    (∀ γ ∈ quadSet N, 0 ≤ γ) ↔
      (N ≤ 0 ∧ 0 ≤ -(block22 N)⁻¹ *ᵥ block21 N) ∨
        (Finset.card {u : Unit ⊕ Fin k | 0 < hH.eigenvalues u} = 1 ∧
          IsElemPos (-(block22 N)⁻¹ *ᵥ block21 N) ∧
          ∀ i : Fin k, schurComp N + ((Pi.single i (1 : ℝ)) ⬝ᵥ (block22 N)⁻¹ *ᵥ block21 N) ^ 2 /
            ((Pi.single i (1 : ℝ)) ⬝ᵥ (block22 N)⁻¹ *ᵥ (Pi.single i (1 : ℝ))) ≤ 0) := by
  intro hH
  rcases le_zero_or_card_pos_eigenvalues_eq_one hSymm h22 hne with ⟨hN_le, hs0⟩ | ⟨hcard, hs_pos⟩
  · have hsing := quadSet_eq_singleton_lseParam_of_schurComp_eq_zero hSymm h22 hs0
    have hcard_ne : Finset.card {u : Unit ⊕ Fin k | 0 < hH.eigenvalues u} ≠ 1 := by
      rw [ne_eq, card_pos_eigenvalues_eq_one_iff_schurComp_pos hSymm h22]; linarith
    rw [hsing, lseParam_def]; simp [hN_le, hcard_ne]
  · have hnot_le : ¬ N ≤ 0 := by rw [le_zero_iff_schurComp_nonpos hSymm h22]; linarith
    simp only [hnot_le, false_and, hcard, true_and, false_or]
    have hswap : (∀ γ ∈ quadSet N, 0 ≤ γ) ↔ ∀ i : Fin k, ∀ γ ∈ quadSet N, 0 ≤ γ i :=
      ⟨fun h i γ hγ ↦ h γ hγ i, fun h γ hγ i ↦ h i γ hγ⟩
    rw [hswap, isElemPos_iff, ← forall_and]
    exact forall_congr' fun i ↦ forall_coord_nonneg_quadSet_iff_of_schurComp_pos hSymm h22 hs_pos i

/-- Nonnegativity of all parameters in a nonempty `consistentParams P Y Φ` forces `Φ.vecMul` to be
injective. -/
theorem vecMul_injective_of_consistentParams_subset_nonneg
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hne : (consistentParams P Y Φ).Nonempty) (hnonneg : ∀ γ ∈ consistentParams P Y Φ, 0 ≤ γ) :
    Function.Injective Φ.vecMul := by
  intro γ₁ γ₂ hγ; by_contra hne_γ
  set u : Fin k → ℝ := γ₁ - γ₂
  obtain ⟨i, hui⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hne_γ : u ≠ 0)
  have hu_ker : u ᵥ* Φ = 0 := by simp [u, Matrix.sub_vecMul, hγ]
  obtain ⟨γ₀, hγ₀⟩ := hne; rw [mem_consistentParams_iff] at hγ₀
  set t : ℝ := -(γ₀ i + 1) / u i
  have ht_mem : γ₀ + t • u ∈ consistentParams P Y Φ := by
    rw [mem_consistentParams_iff, Matrix.add_vecMul, Matrix.smul_vecMul, hu_ker, smul_zero,
      add_zero]
    exact hγ₀
  have hi_nonneg : 0 ≤ (γ₀ + t • u) i := hnonneg (γ₀ + t • u) ht_mem i
  have hi_val : (γ₀ + t • u) i = -1 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]; rw [div_mul_cancel₀ _ hui]; ring
  linarith

/-- Containment `consistentParams P Y Φ ⊆ ℝ^k_{≥0}` forces full row rank `Φ.rank = k`. -/
theorem rank_eq_of_consistentParams_subset_nonneg
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hne : (consistentParams P Y Φ).Nonempty)
    (hnonneg : ∀ γ ∈ consistentParams P Y Φ, 0 ≤ γ) : Φ.rank = k := by
  rw [← neg_block22_regressionMatrix_posDef_iff_rank_eq hP.neg_block22_posDef Y Φ,
    neg_block22_regressionMatrix_posDef_iff_vecMul_injective hP.neg_block22_posDef Y Φ]
  exact vecMul_injective_of_consistentParams_subset_nonneg hne hnonneg
/-- Containment `consistentParams P Y Φ ⊆ ℝ^k_{≥0}` implies compactness of `consistentParams`. -/
theorem isCompact_consistentParams_of_subset_nonneg
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hne : (consistentParams P Y Φ).Nonempty)
    (hnonneg : ∀ γ ∈ consistentParams P Y Φ, 0 ≤ γ) : IsCompact (consistentParams P Y Φ) :=
  (isCompact_consistentParams_iff_rank_eq hP hne).mpr
    (rank_eq_of_consistentParams_subset_nonneg hP hne hnonneg)

/-- Data-driven test for nonnegativity of all consistent parameters: under `IsNoiseMatrix P` and
`(consistentParams P Y Φ).Nonempty`, every `γ ∈ consistentParams P Y Φ` satisfies `0 ≤ γ` if and
only if `Φ` has full row rank `k` and either (1) `N ≤ 0` with `-N₂₂⁻¹ N₂₁ ≥ 0`, or (2) `N` has
exactly one positive eigenvalue, `-N₂₂⁻¹ N₂₁ ∈ ℝ^k_{>0}`, and each coordinate Schur-type bound
holds. -/
theorem consistentParams_subset_nonneg_iff
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hne : (consistentParams P Y Φ).Nonempty) :
    let N := regressionMatrix P Y Φ
    let hH : N.IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (regressionMatrix_isSymm hP.isSymm Y Φ)
    (∀ γ ∈ consistentParams P Y Φ, 0 ≤ γ) ↔
      Φ.rank = k ∧
        ((N ≤ 0 ∧ 0 ≤ -(block22 N)⁻¹ *ᵥ block21 N) ∨
          (Finset.card {u : Unit ⊕ Fin k | 0 < hH.eigenvalues u} = 1 ∧
            IsElemPos (-(block22 N)⁻¹ *ᵥ block21 N) ∧
            ∀ i : Fin k, schurComp N +
              ((Pi.single i (1 : ℝ)) ⬝ᵥ (block22 N)⁻¹ *ᵥ block21 N) ^ 2 /
                ((Pi.single i (1 : ℝ)) ⬝ᵥ (block22 N)⁻¹ *ᵥ (Pi.single i (1 : ℝ))) ≤ 0)) := by
  intro N hH
  have hSymm : N.IsSymm := regressionMatrix_isSymm hP.isSymm Y Φ
  have hne_q : (quadSet N).Nonempty := by rwa [← consistentParams_eq_quadSet]
  refine ⟨fun hnonneg ↦ ?_, fun ⟨hrank, hcond⟩ ↦ ?_⟩
  · have hrank : Φ.rank = k := rank_eq_of_consistentParams_subset_nonneg hP hne hnonneg
    have h22 : (-block22 N).PosDef :=
      (neg_block22_regressionMatrix_posDef_iff_rank_eq hP.neg_block22_posDef Y Φ).mpr hrank
    refine ⟨hrank, (quadSet_subset_nonneg_iff hSymm h22 hne_q).mp ?_⟩
    rwa [← consistentParams_eq_quadSet]
  · have h22 : (-block22 N).PosDef :=
      (neg_block22_regressionMatrix_posDef_iff_rank_eq hP.neg_block22_posDef Y Φ).mpr hrank
    rw [consistentParams_eq_quadSet]
    exact (quadSet_subset_nonneg_iff hSymm h22 hne_q).mpr hcond

end ParameterNonnegativity

/-! ### Convexity and Strict Convexity of Candidate Functions and Upper Bounds -/

section CandidateAndUpperConvexity
variable {n k T : ℕ}

private lemma convexOn_finset_sum {ι : Type*} (t : Finset ι)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : Convex ℝ s)
    {g : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ i ∈ t, ConvexOn ℝ s (g i)) :
    ConvexOn ℝ s (fun z ↦ ∑ i ∈ t, g i z) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hs
  | @insert a t' ha ih =>
    have hhead : ConvexOn ℝ s (g a) := hg a (Finset.mem_insert_self a t')
    have htail : ConvexOn ℝ s (fun z ↦ ∑ i ∈ t', g i z) :=
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    exact (hhead.add htail).congr fun z _ ↦ by simp only [Pi.add_apply, Finset.sum_insert ha]

private lemma strictConvexOn_const_mul {s : Set (EuclideanSpace ℝ (Fin n))} {c : ℝ}
    (hc : 0 < c) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrictConvexOn ℝ s f) :
    StrictConvexOn ℝ s (fun z ↦ c * f z) := by
  refine ⟨hf.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simpa only [smul_eq_mul, mul_add, mul_left_comm c] using
    mul_lt_mul_of_pos_left (hf.2 hx hy hxy ha hb hab) hc

/-- Nonnegative linear combinations of convex basis functions are convex on `s`. -/
theorem convexOn_paramFun {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : Convex ℝ s)
    (hφ : ∀ i, ConvexOn ℝ s (φ i)) {γ : Fin k → ℝ} (hγ : 0 ≤ γ) :
    ConvexOn ℝ s (paramFun φ γ) := by
  refine (convexOn_finset_sum Finset.univ hs fun i _ ↦ (hφ i).smul (hγ i)).congr fun z _ ↦ ?_
  simp [paramFun_eq_sum]

/-- Nonzero, nonnegative linear combinations of strictly convex basis functions are strictly convex
on `s`. -/
theorem strictConvexOn_paramFun {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hφ : ∀ i, StrictConvexOn ℝ s (φ i))
    {γ : Fin k → ℝ} (hγ : 0 ≤ γ) (hγ0 : γ ≠ 0) : StrictConvexOn ℝ s (paramFun φ γ) := by
  obtain ⟨i₀, hi₀_ne⟩ := Function.ne_iff.mp hγ0
  have hi₀_pos : 0 < γ i₀ := lt_of_le_of_ne (hγ i₀) (Ne.symm hi₀_ne)
  have hhead := strictConvexOn_const_mul hi₀_pos (hφ i₀)
  have hrest := convexOn_finset_sum (Finset.univ.erase i₀) (hφ i₀).1 fun i _ ↦
    (hφ i).convexOn.smul (hγ i)
  refine (hhead.add_convexOn hrest).congr fun z _ ↦ ?_
  rw [paramFun_eq_sum]
  exact Finset.add_sum_erase Finset.univ (fun i ↦ γ i * φ i z) (Finset.mem_univ i₀)

/-- Pointwise supremum `phiUpper φ Γ` is convex on `s` when `Γ` is bounded and nonempty and every
`paramFun φ γ` (`γ ∈ Γ`) is convex on `s`. -/
theorem convexOn_phiUpper_of_isBounded {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : Convex ℝ s)
    {Γ : Set (Fin k → ℝ)} (hbdd : Bornology.IsBounded Γ) (hne : Γ.Nonempty)
    (hconv : ∀ γ ∈ Γ, ConvexOn ℝ s (paramFun φ γ)) : ConvexOn ℝ s (phiUpper φ Γ) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [phiUpper_le_iff φ hbdd hne]; intro γ hγ
  calc paramFun φ γ (a • x + b • y)
      ≤ a • paramFun φ γ x + b • paramFun φ γ y := (hconv γ hγ).2 hx hy ha hb hab
    _ ≤ a • phiUpper φ Γ x + b • phiUpper φ Γ y :=
      add_le_add (smul_le_smul_of_nonneg_left (paramFun_le_phiUpper φ hbdd hγ x) ha)
        (smul_le_smul_of_nonneg_left (paramFun_le_phiUpper φ hbdd hγ y) hb)
/-- On any nonempty bounded `Γ ⊆ ℝ^k_{≥0}`, convex basis functions yield convex `phiUpper φ Γ`. -/
theorem convexOn_phiUpper_of_nonneg {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : Convex ℝ s)
    (hφ : ∀ i, ConvexOn ℝ s (φ i)) {Γ : Set (Fin k → ℝ)}
    (hbdd : Bornology.IsBounded Γ) (hne : Γ.Nonempty) (hnonneg : ∀ γ ∈ Γ, 0 ≤ γ) :
    ConvexOn ℝ s (phiUpper φ Γ) :=
  convexOn_phiUpper_of_isBounded hs hbdd hne fun _ hγ ↦ convexOn_paramFun hs hφ (hnonneg _ hγ)

/-- Pointwise maximum `phiUpper φ Γ` over a nonempty compact `Γ` is strictly convex on `s` whenever
every `paramFun φ γ` (`γ ∈ Γ`) is strictly convex on `s`. -/
theorem strictConvexOn_phiUpper_of_isCompact {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {Γ : Set (Fin k → ℝ)}
    (hK : IsCompact Γ) (hne : Γ.Nonempty)
    (hstrict : ∀ γ ∈ Γ, StrictConvexOn ℝ s (paramFun φ γ)) : StrictConvexOn ℝ s (phiUpper φ Γ) := by
  obtain ⟨γ₀, hγ₀⟩ := hne
  refine ⟨(hstrict γ₀ hγ₀).1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  obtain ⟨γ_star, hγ_star, heq⟩ := exists_mem_eq_phiUpper φ hK ⟨γ₀, hγ₀⟩ (a • x + b • y)
  calc phiUpper φ Γ (a • x + b • y) = paramFun φ γ_star (a • x + b • y) := heq.symm
    _ < a • paramFun φ γ_star x + b • paramFun φ γ_star y :=
      (hstrict γ_star hγ_star).2 hx hy hxy ha hb hab
    _ ≤ a • phiUpper φ Γ x + b • phiUpper φ Γ y :=
      add_le_add (smul_le_smul_of_nonneg_left (paramFun_le_phiUpper φ hK.isBounded hγ_star x) ha.le)
        (smul_le_smul_of_nonneg_left (paramFun_le_phiUpper φ hK.isBounded hγ_star y) hb.le)
/-- On any nonempty compact `Γ ⊆ ℝ^k_{≥0}` with `0 ∉ Γ`, strictly convex basis functions yield
strictly convex `phiUpper φ Γ`. -/
theorem strictConvexOn_phiUpper_of_isCompact_nonneg {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hφ : ∀ i, StrictConvexOn ℝ s (φ i))
    {Γ : Set (Fin k → ℝ)} (hK : IsCompact Γ) (hne : Γ.Nonempty)
    (hnonneg : ∀ γ ∈ Γ, 0 ≤ γ) (h0 : (0 : Fin k → ℝ) ∉ Γ) : StrictConvexOn ℝ s (phiUpper φ Γ) :=
  strictConvexOn_phiUpper_of_isCompact hK hne fun γ hγ ↦
    strictConvexOn_paramFun hφ (hnonneg γ hγ) (fun h_eq ↦ h0 (h_eq ▸ hγ))

/-- Finite-valuedness (`BddAbove`) of consistent evaluations at `z` under `Γ ⊆ ℝ^k_{≥0}`. -/
theorem bddAbove_image_paramFun_consistentParams_of_subset_nonneg
    (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hne : (consistentParams P Y Φ).Nonempty)
    (hnonneg : ∀ γ ∈ consistentParams P Y Φ, 0 ≤ γ) (z : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun γ ↦ paramFun φ γ z) '' consistentParams P Y Φ) :=
  bddAbove_image_paramFun φ (isCompact_consistentParams_of_subset_nonneg hP hne hnonneg).isBounded z
/-- Convexity of all consistent candidate functions when `φ i` are convex and `Γ ⊆ ℝ^k_{≥0}`. -/
theorem convexOn_paramFun_consistentParams {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hφ : ∀ i, ConvexOn ℝ Set.univ (φ i)) (hnonneg : ∀ γ ∈ consistentParams P Y Φ, 0 ≤ γ) :
    ∀ γ ∈ consistentParams P Y Φ, ConvexOn ℝ Set.univ (paramFun φ γ) :=
  fun _ hγ ↦ convexOn_paramFun convex_univ hφ (hnonneg _ hγ)
/-- Global convexity of `phiUpper φ (consistentParams P Y Φ)` under convex `φ i` and
`consistentParams P Y Φ ⊆ ℝ^k_{≥0}`. -/
theorem convexOn_phiUpper_consistentParams {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hne : (consistentParams P Y Φ).Nonempty)
    (hφ : ∀ i, ConvexOn ℝ Set.univ (φ i)) (hnonneg : ∀ γ ∈ consistentParams P Y Φ, 0 ≤ γ) :
    ConvexOn ℝ Set.univ (phiUpper φ (consistentParams P Y Φ)) :=
  convexOn_phiUpper_of_nonneg convex_univ hφ
    (isCompact_consistentParams_of_subset_nonneg hP hne hnonneg).isBounded hne hnonneg
/-- Combined convexity and finite-valuedness guarantee for consistent functions and `phiUpper`. -/
theorem convexOn_paramFun_and_phiUpper_consistentParams {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hne : (consistentParams P Y Φ).Nonempty)
    (hφ : ∀ i, ConvexOn ℝ Set.univ (φ i)) (hnonneg : ∀ γ ∈ consistentParams P Y Φ, 0 ≤ γ) :
    (∀ γ ∈ consistentParams P Y Φ, ConvexOn ℝ Set.univ (paramFun φ γ)) ∧
      (∀ z, BddAbove ((fun γ ↦ paramFun φ γ z) '' consistentParams P Y Φ)) ∧
      ConvexOn ℝ Set.univ (phiUpper φ (consistentParams P Y Φ)) :=
  ⟨convexOn_paramFun_consistentParams hφ hnonneg,
    bddAbove_image_paramFun_consistentParams_of_subset_nonneg φ hP hne hnonneg,
    convexOn_phiUpper_consistentParams hP hne hφ hnonneg⟩

/-- Strict convexity of all consistent candidate functions under strictly convex `φ i`,
`consistentParams P Y Φ ⊆ ℝ^k_{≥0}`, and `0 ∉ consistentParams P Y Φ`. -/
theorem strictConvexOn_paramFun_consistentParams {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hφ : ∀ i, StrictConvexOn ℝ Set.univ (φ i)) (hnonneg : ∀ γ ∈ consistentParams P Y Φ, 0 ≤ γ)
    (h0 : (0 : Fin k → ℝ) ∉ consistentParams P Y Φ) :
    ∀ γ ∈ consistentParams P Y Φ, StrictConvexOn ℝ Set.univ (paramFun φ γ) :=
  fun γ hγ ↦ strictConvexOn_paramFun hφ (hnonneg γ hγ) (fun h_eq ↦ h0 (h_eq ▸ hγ))
/-- Global strict convexity of `phiUpper φ (consistentParams P Y Φ)` under strictly convex `φ i`,
`consistentParams P Y Φ ⊆ ℝ^k_{≥0}`, and `0 ∉ consistentParams P Y Φ`. -/
theorem strictConvexOn_phiUpper_consistentParams {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hne : (consistentParams P Y Φ).Nonempty)
    (hφ : ∀ i, StrictConvexOn ℝ Set.univ (φ i)) (hnonneg : ∀ γ ∈ consistentParams P Y Φ, 0 ≤ γ)
    (h0 : (0 : Fin k → ℝ) ∉ consistentParams P Y Φ) :
    StrictConvexOn ℝ Set.univ (phiUpper φ (consistentParams P Y Φ)) :=
  strictConvexOn_phiUpper_of_isCompact_nonneg hφ
    (isCompact_consistentParams_of_subset_nonneg hP hne hnonneg) hne hnonneg h0
/-- Combined strict-convexity guarantee for all consistent functions and `phiUpper`. -/
theorem strictConvexOn_paramFun_and_phiUpper_consistentParams
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hne : (consistentParams P Y Φ).Nonempty)
    (hφ : ∀ i, StrictConvexOn ℝ Set.univ (φ i)) (hnonneg : ∀ γ ∈ consistentParams P Y Φ, 0 ≤ γ)
    (h0 : (0 : Fin k → ℝ) ∉ consistentParams P Y Φ) :
    (∀ γ ∈ consistentParams P Y Φ, StrictConvexOn ℝ Set.univ (paramFun φ γ)) ∧
      StrictConvexOn ℝ Set.univ (phiUpper φ (consistentParams P Y Φ)) :=
  ⟨strictConvexOn_paramFun_consistentParams hφ hnonneg h0,
    strictConvexOn_phiUpper_consistentParams hP hne hφ hnonneg h0⟩
/-- Data-driven strict convexity of `phiUpper` using `Y ∉ quadSet P` in place of `0 ∉ Γ`. -/
theorem strictConvexOn_phiUpper_consistentParams_of_notMem_quadSet
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hne : (consistentParams P Y Φ).Nonempty)
    (hφ : ∀ i, StrictConvexOn ℝ Set.univ (φ i))
    (hnonneg : ∀ γ ∈ consistentParams P Y Φ, 0 ≤ γ) (hY : Y ∉ quadSet P) :
    StrictConvexOn ℝ Set.univ (phiUpper φ (consistentParams P Y Φ)) :=
  strictConvexOn_phiUpper_consistentParams hP hne hφ hnonneg
    (mt zero_mem_consistentParams_iff.mp hY)

end CandidateAndUpperConvexity

/-! ### LSE + Uncertainty Decomposition and Convexity of the Uncertainty -/

section UncertaintyConvexity
variable {n k T : ℕ}

/-- Convexity of `phiLSE φ N` on `s` when each `φ i` is convex on `s` and `0 ≤ lseParam N`. -/
theorem convexOn_phiLSE_of_nonneg {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : Convex ℝ s) (hφ : ∀ i, ConvexOn ℝ s (φ i))
    {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ} (hlse : 0 ≤ lseParam N) :
    ConvexOn ℝ s (phiLSE φ N) := by
  rw [show phiLSE φ N = paramFun φ (lseParam N) from funext fun z ↦ phiLSE_def φ N z]
  exact convexOn_paramFun hs hφ hlse
/-- Strict convexity of `phiLSE φ N` on `s` when each `φ i` is strictly convex on `s`,
`0 ≤ lseParam N`, and `lseParam N ≠ 0`. -/
theorem strictConvexOn_phiLSE_of_nonneg_ne_zero {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hφ : ∀ i, StrictConvexOn ℝ s (φ i))
    {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ} (hlse : 0 ≤ lseParam N) (hne : lseParam N ≠ 0) :
    StrictConvexOn ℝ s (phiLSE φ N) := by
  rw [show phiLSE φ N = paramFun φ (lseParam N) from funext fun z ↦ phiLSE_def φ N z]
  exact strictConvexOn_paramFun hφ hlse hne

/-- Decomposition convexity criterion for `phiUpper φ (quadSet N)` via `phiLSE` and
`uncertainty`. -/
theorem convexOn_phiUpper_quadSet_of_phiLSE_and_uncertainty
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {s : Set (EuclideanSpace ℝ (Fin n))}
    {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ} (hSymm : N.IsSymm) (h22 : (-block22 N).PosDef)
    (hne : (quadSet N).Nonempty) (hLSE : ConvexOn ℝ s (phiLSE φ N))
    (hU : ConvexOn ℝ s (uncertainty φ (quadSet N))) : ConvexOn ℝ s (phiUpper φ (quadSet N)) :=
  (hLSE.add (hU.smul (by positivity : (0 : ℝ) ≤ 1 / 2))).congr fun z _ ↦
    (phiUpper_eq_phiLSE_add_half_uncertainty φ hSymm h22 hne z).symm
/-- Decomposition strict-convexity criterion for `phiUpper φ (quadSet N)`: holds when both `phiLSE`
and `uncertainty` are convex and at least one is strictly convex. -/
theorem strictConvexOn_phiUpper_quadSet_of_phiLSE_or_uncertainty
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {s : Set (EuclideanSpace ℝ (Fin n))}
    {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ} (hSymm : N.IsSymm) (h22 : (-block22 N).PosDef)
    (hne : (quadSet N).Nonempty) (hLSE : ConvexOn ℝ s (phiLSE φ N))
    (hU : ConvexOn ℝ s (uncertainty φ (quadSet N)))
    (hstrict : StrictConvexOn ℝ s (phiLSE φ N) ∨ StrictConvexOn ℝ s (uncertainty φ (quadSet N))) :
    StrictConvexOn ℝ s (phiUpper φ (quadSet N)) := by
  rcases hstrict with hLSE_s | hU_s
  · exact (hLSE_s.add_convexOn (hU.smul (by positivity : (0 : ℝ) ≤ 1 / 2))).congr fun z _ ↦
      (phiUpper_eq_phiLSE_add_half_uncertainty φ hSymm h22 hne z).symm
  · exact (hLSE.add_strictConvexOn
      (strictConvexOn_const_mul (by positivity : (0 : ℝ) < 1 / 2) hU_s)).congr fun z _ ↦
      (phiUpper_eq_phiLSE_add_half_uncertainty φ hSymm h22 hne z).symm
/-- Regression specialization of `convexOn_phiUpper_quadSet_of_phiLSE_and_uncertainty`. -/
theorem convexOn_phiUpper_consistentParams_of_phiLSE_and_uncertainty
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {s : Set (EuclideanSpace ℝ (Fin n))}
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hP : P.IsSymm) (hne : (consistentParams P Y Φ).Nonempty)
    (h22 : (-block22 (regressionMatrix P Y Φ)).PosDef)
    (hLSE : ConvexOn ℝ s (phiLSE φ (regressionMatrix P Y Φ)))
    (hU : ConvexOn ℝ s (uncertainty φ (consistentParams P Y Φ))) :
    ConvexOn ℝ s (phiUpper φ (consistentParams P Y Φ)) := by
  rw [consistentParams_eq_quadSet] at hne hU ⊢
  exact convexOn_phiUpper_quadSet_of_phiLSE_and_uncertainty
    (regressionMatrix_isSymm hP Y Φ) h22 hne hLSE hU
/-- Regression specialization of `strictConvexOn_phiUpper_quadSet_of_phiLSE_or_uncertainty`. -/
theorem strictConvexOn_phiUpper_consistentParams_of_phiLSE_or_uncertainty
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {s : Set (EuclideanSpace ℝ (Fin n))}
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hP : P.IsSymm) (hne : (consistentParams P Y Φ).Nonempty)
    (h22 : (-block22 (regressionMatrix P Y Φ)).PosDef)
    (hLSE : ConvexOn ℝ s (phiLSE φ (regressionMatrix P Y Φ)))
    (hU : ConvexOn ℝ s (uncertainty φ (consistentParams P Y Φ)))
    (hstrict : StrictConvexOn ℝ s (phiLSE φ (regressionMatrix P Y Φ)) ∨
      StrictConvexOn ℝ s (uncertainty φ (consistentParams P Y Φ))) :
    StrictConvexOn ℝ s (phiUpper φ (consistentParams P Y Φ)) := by
  rw [consistentParams_eq_quadSet] at hne hU hstrict ⊢
  exact strictConvexOn_phiUpper_quadSet_of_phiLSE_or_uncertainty
    (regressionMatrix_isSymm hP Y Φ) h22 hne hLSE hU hstrict
/-- Convexity of the weighted cautious suboptimization objective for `0 ≤ lam`. -/
theorem convexOn_phiUpper_weightedMatrix {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ}
    (hSymm : N.IsSymm) (h22 : (-block22 N).PosDef) (hne : (quadSet N).Nonempty)
    {lam : ℝ} (hlam : 0 ≤ lam) (hUp : ConvexOn ℝ s (phiUpper φ (quadSet N)))
    (hU : ConvexOn ℝ s (uncertainty φ (quadSet N))) :
    ConvexOn ℝ s (phiUpper φ (quadSet (weightedMatrix N lam))) :=
  (hUp.add (hU.smul hlam)).congr fun z _ ↦ phiUpper_add_mul_uncertainty φ hSymm h22 hne hlam z

private lemma sq_dotProduct_mulVec_le {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef)
    (u v : Fin k → ℝ) : (u ⬝ᵥ M *ᵥ v) ^ 2 ≤ (u ⬝ᵥ M *ᵥ u) * (v ⬝ᵥ M *ᵥ v) := by
  by_cases hv : v = 0
  · simp [hv]
  · have hMsymm : M.IsSymm := hM.isHermitian.isSymm
    set d : ℝ := v ⬝ᵥ M *ᵥ v
    have hd_pos : 0 < d := by simpa only [d, star_trivial] using hM.dotProduct_mulVec_pos hv
    set t : ℝ := (u ⬝ᵥ M *ᵥ v) / d; set w : Fin k → ℝ := u - t • v
    have hw_nn : 0 ≤ w ⬝ᵥ M *ᵥ w := by
      simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg w
    have hw_exp : w ⬝ᵥ M *ᵥ w = u ⬝ᵥ M *ᵥ u - 2 * t * (u ⬝ᵥ M *ᵥ v) + t ^ 2 * d := by
      simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hMsymm.dotProduct_mulVec_comm, d]; ring
    rw [hw_exp] at hw_nn
    have hmul := mul_nonneg hw_nn hd_pos.le
    have htd : t * d = u ⬝ᵥ M *ᵥ v := div_mul_cancel₀ _ hd_pos.ne'
    have ht2d : t ^ 2 * d * d = (u ⬝ᵥ M *ᵥ v) ^ 2 := by
      rw [show t ^ 2 * d * d = (t * d) ^ 2 by ring, htd]
    nlinarith

private lemma sqrt_quadForm_add_le {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef)
    (u v : Fin k → ℝ) :
    Real.sqrt ((u + v) ⬝ᵥ M *ᵥ (u + v)) ≤ Real.sqrt (u ⬝ᵥ M *ᵥ u) + Real.sqrt (v ⬝ᵥ M *ᵥ v) := by
  have hMsymm : M.IsSymm := hM.isHermitian.isSymm
  have hu_nn : 0 ≤ u ⬝ᵥ M *ᵥ u := by
    simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg u
  have hv_nn : 0 ≤ v ⬝ᵥ M *ᵥ v := by
    simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg v
  set nu : ℝ := Real.sqrt (u ⬝ᵥ M *ᵥ u); set nv : ℝ := Real.sqrt (v ⬝ᵥ M *ᵥ v)
  have hcross : u ⬝ᵥ M *ᵥ v ≤ nu * nv := by
    calc u ⬝ᵥ M *ᵥ v ≤ |u ⬝ᵥ M *ᵥ v| := le_abs_self _
      _ = Real.sqrt ((u ⬝ᵥ M *ᵥ v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((u ⬝ᵥ M *ᵥ u) * (v ⬝ᵥ M *ᵥ v)) :=
        Real.sqrt_le_sqrt (sq_dotProduct_mulVec_le hM u v)
      _ = nu * nv := Real.sqrt_mul hu_nn _
  have hexp : (u + v) ⬝ᵥ M *ᵥ (u + v) ≤ (nu + nv) ^ 2 := by
    have hsum : (u + v) ⬝ᵥ M *ᵥ (u + v) = u ⬝ᵥ M *ᵥ u + 2 * (u ⬝ᵥ M *ᵥ v) + v ⬝ᵥ M *ᵥ v := by
      simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, hMsymm.dotProduct_mulVec_comm]
      ring
    linarith [Real.sq_sqrt hu_nn, Real.sq_sqrt hv_nn]
  exact (Real.sqrt_le_sqrt hexp).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

private lemma sqrt_quadForm_smul {M : Matrix (Fin k) (Fin k) ℝ} {t : ℝ} (ht : 0 ≤ t)
    (v : Fin k → ℝ) : Real.sqrt ((t • v) ⬝ᵥ M *ᵥ (t • v)) = t * Real.sqrt (v ⬝ᵥ M *ᵥ v) := by
  have hsmul : (t • v) ⬝ᵥ M *ᵥ (t • v) = t ^ 2 * (v ⬝ᵥ M *ᵥ v) := by
    simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  rw [hsmul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

private lemma sqrt_quadForm_mono_of_mulVec_nonneg {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef)
    {b w : Fin k → ℝ} (hbw : b ≤ w) (hMb : 0 ≤ M *ᵥ b) :
    Real.sqrt (b ⬝ᵥ M *ᵥ b) ≤ Real.sqrt (w ⬝ᵥ M *ᵥ w) := by
  have hMsymm : M.IsSymm := hM.isHermitian.isSymm
  set d : Fin k → ℝ := w - b
  have hcross_nn : 0 ≤ d ⬝ᵥ M *ᵥ b :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hbw i)) (hMb i)
  have hdd_nn : 0 ≤ d ⬝ᵥ M *ᵥ d := by
    simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg d
  have hle : b ⬝ᵥ M *ᵥ b ≤ w ⬝ᵥ M *ᵥ w := by
    rw [show w = b + d from (add_sub_cancel b w).symm]
    have hexp : (b + d) ⬝ᵥ M *ᵥ (b + d) = b ⬝ᵥ M *ᵥ b + 2 * (d ⬝ᵥ M *ᵥ b) + d ⬝ᵥ M *ᵥ d := by
      simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, hMsymm.dotProduct_mulVec_comm]
      ring
    linarith
  exact Real.sqrt_le_sqrt hle

/-- Convexity of `uncertainty φ (quadSet N)` on a convex domain `s` when each `φ i` is convex on
`s` and `0 ≤ -(block22 N)⁻¹ *ᵥ basisVec φ z` for all `z ∈ s`. -/
theorem convexOn_uncertainty_quadSet_on {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : Convex ℝ s)
    {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ} (hSymm : N.IsSymm) (h22 : (-block22 N).PosDef)
    (hne : (quadSet N).Nonempty) (hφ : ∀ i, ConvexOn ℝ s (φ i))
    (hinv : ∀ z ∈ s, 0 ≤ -(block22 N)⁻¹ *ᵥ basisVec φ z) :
    ConvexOn ℝ s (uncertainty φ (quadSet N)) := by
  have hsc_nn : 0 ≤ schurComp N := (quadSet_nonempty_iff_schurComp_nonneg hSymm h22).mp hne
  set M : Matrix (Fin k) (Fin k) ℝ := -(block22 N)⁻¹
  have hM : M.PosDef := by
    rw [show M = (-block22 N)⁻¹ from (inv_neg_block22 h22).symm]; exact h22.inv
  have hbase : ConvexOn ℝ s (fun z ↦ Real.sqrt (basisVec φ z ⬝ᵥ M *ᵥ basisVec φ z)) := by
    refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
    set z : EuclideanSpace ℝ (Fin n) := a • x + b • y
    set w : Fin k → ℝ := a • basisVec φ x + b • basisVec φ y
    have hbw : basisVec φ z ≤ w := fun i ↦ by
      simpa only [basisVec_apply, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        (hφ i).2 hx hy ha hb hab
    have hMz : 0 ≤ M *ᵥ basisVec φ z := by
      simpa only [M, Matrix.neg_mulVec] using hinv z (hs hx hy ha hb hab)
    calc Real.sqrt (basisVec φ z ⬝ᵥ M *ᵥ basisVec φ z)
        ≤ Real.sqrt (w ⬝ᵥ M *ᵥ w) := sqrt_quadForm_mono_of_mulVec_nonneg hM hbw hMz
      _ ≤ Real.sqrt ((a • basisVec φ x) ⬝ᵥ M *ᵥ (a • basisVec φ x)) +
            Real.sqrt ((b • basisVec φ y) ⬝ᵥ M *ᵥ (b • basisVec φ y)) :=
        sqrt_quadForm_add_le hM (a • basisVec φ x) (b • basisVec φ y)
      _ = a • Real.sqrt (basisVec φ x ⬝ᵥ M *ᵥ basisVec φ x) +
            b • Real.sqrt (basisVec φ y ⬝ᵥ M *ᵥ basisVec φ y) := by
        rw [sqrt_quadForm_smul ha, sqrt_quadForm_smul hb, smul_eq_mul, smul_eq_mul]
  refine (hbase.smul (mul_nonneg zero_le_two (Real.sqrt_nonneg (schurComp N)))).congr fun z _ ↦ ?_
  rw [uncertainty_eq_closedForm φ hSymm h22 hne z, Real.sqrt_mul hsc_nn]; simp [M, mul_assoc]
/-- Global convexity of `uncertainty φ (quadSet N)` when each `φ i` is convex and
`0 ≤ -(block22 N)⁻¹ *ᵥ basisVec φ z` for all `z`. -/
theorem convexOn_uncertainty_quadSet {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ} (hSymm : N.IsSymm) (h22 : (-block22 N).PosDef)
    (hne : (quadSet N).Nonempty) (hφ : ∀ i, ConvexOn ℝ Set.univ (φ i))
    (hinv : ∀ z : EuclideanSpace ℝ (Fin n), 0 ≤ -(block22 N)⁻¹ *ᵥ basisVec φ z) :
    ConvexOn ℝ Set.univ (uncertainty φ (quadSet N)) :=
  convexOn_uncertainty_quadSet_on convex_univ hSymm h22 hne hφ fun z _ ↦ hinv z
/-- Convexity of `uncertainty φ (consistentParams P Y Φ)` on a convex set `s`. -/
theorem convexOn_uncertainty_consistentParams_on {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : Convex ℝ s)
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hP : P.IsSymm) (hne : (consistentParams P Y Φ).Nonempty)
    (h22 : (-block22 (regressionMatrix P Y Φ)).PosDef) (hφ : ∀ i, ConvexOn ℝ s (φ i))
    (hinv : ∀ z ∈ s, 0 ≤ -(block22 (regressionMatrix P Y Φ))⁻¹ *ᵥ basisVec φ z) :
    ConvexOn ℝ s (uncertainty φ (consistentParams P Y Φ)) := by
  rw [consistentParams_eq_quadSet] at hne ⊢
  exact convexOn_uncertainty_quadSet_on hs (regressionMatrix_isSymm hP Y Φ) h22 hne hφ hinv
/-- Global convexity of `uncertainty φ (consistentParams P Y Φ)` when each `φ i` is convex and
`0 ≤ -(block22 N)⁻¹ *ᵥ basisVec φ z` for all `z`. -/
theorem convexOn_uncertainty_consistentParams {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hP : P.IsSymm) (hne : (consistentParams P Y Φ).Nonempty)
    (h22 : (-block22 (regressionMatrix P Y Φ)).PosDef) (hφ : ∀ i, ConvexOn ℝ Set.univ (φ i))
    (hinv : ∀ z : EuclideanSpace ℝ (Fin n),
      0 ≤ -(block22 (regressionMatrix P Y Φ))⁻¹ *ᵥ basisVec φ z) :
    ConvexOn ℝ Set.univ (uncertainty φ (consistentParams P Y Φ)) :=
  convexOn_uncertainty_consistentParams_on convex_univ hP hne h22 hφ fun z _ ↦ hinv z

end UncertaintyConvexity

/-! ### Non-Vacuity and Sharpness Benchmarks on Quadratic Regression -/

section Benchmarks

private lemma strictConvexOn_shifted_sq (c : ℝ) :
    StrictConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0 - c) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hx0 : x 0 ≠ y 0 := fun h0 ↦ hxy (by ext i; fin_cases i; exact h0)
  have hab_pos : 0 < a * b * (x 0 - y 0) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx0))
  have hid : (a * x 0 + b * y 0 - c) ^ 2 =
      a * (x 0 - c) ^ 2 + b * (y 0 - c) ^ 2 - a * b * (x 0 - y 0) ^ 2 := by
    obtain rfl : b = 1 - a := by linarith
    ring
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith

private def quadBenchBasis : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
  ![fun z ↦ (z 0 - 1) ^ 2, fun z ↦ (z 0) ^ 2]
private def quadBenchSamples : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, WithLp.toLp 2 ![1]]
private lemma strictConvexOn_quadBenchBasis (i : Fin 2) :
    StrictConvexOn ℝ Set.univ (quadBenchBasis i) := by
  fin_cases i
  · exact strictConvexOn_shifted_sq 1
  · simpa [quadBenchBasis] using strictConvexOn_shifted_sq 0
private lemma featureMatrix_quadBench :
    featureMatrix quadBenchBasis quadBenchSamples = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [featureMatrix_apply, quadBenchBasis, quadBenchSamples]

private lemma regression_blocks_quadBench {q : ℝ} (hq : 0 ≤ q) (Y : Fin 2 → ℝ) :
    let P := energyNoiseMatrix 2 q; let Φ := featureMatrix quadBenchBasis quadBenchSamples
    let N := regressionMatrix P Y Φ
    IsNoiseMatrix P ∧ Φ.rank = 2 ∧ (-block22 N).PosDef ∧ block21 N = Y ∧
      (block22 N)⁻¹ = (-1 : Matrix (Fin 2) (Fin 2) ℝ) ∧ schurComp N = q := by
  intro P Φ N
  have hP : IsNoiseMatrix P := isNoiseMatrix_energyNoiseMatrix hq
  have hΦ : Φ = 1 := featureMatrix_quadBench
  have h11 : block11 N = q - (Y 0 ^ 2 + Y 1 ^ 2) := by
    rw [block11_regressionMatrix, quadForm_eq_blocks]
    simp only [P, block11_energyNoiseMatrix, block12_energyNoiseMatrix, block21_energyNoiseMatrix,
      block22_energyNoiseMatrix, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct,
      Fin.sum_univ_two, Pi.zero_apply, Pi.neg_apply]; ring
  have h22 : block22 N = -1 := by rw [block22_regressionMatrix, hΦ, block22_energyNoiseMatrix]; simp
  have h22_pos : (-block22 N).PosDef := by rw [h22, neg_neg]; exact Matrix.PosDef.one
  have hrank : Φ.rank = 2 :=
    (neg_block22_regressionMatrix_posDef_iff_rank_eq hP.neg_block22_posDef Y Φ).mp h22_pos
  have h22_inv : (block22 N)⁻¹ = -1 := by rw [h22]; exact Matrix.inv_eq_right_inv (by simp)
  have h12 : block12 N = Y := by
    ext i; change block12 (regressionMatrix P Y Φ) i = Y i
    rw [block12_apply, regressionMatrix_def, hΦ]
    fin_cases i <;>
      simp [P, energyNoiseMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  have h21 : block21 N = Y := by
    rw [← block12_eq_block21_of_isSymm (regressionMatrix_isSymm hP.isSymm Y Φ), h12]
  have hsc : schurComp N = q := by
    rw [schurComp_def, h11, h12, h21, h22_inv]
    simp only [Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.neg_apply]
    ring
  exact ⟨hP, hrank, h22_pos, h21, h22_inv, hsc⟩

/-- Benchmark witnessing Case 1 (`N ≤ 0` noiseless singleton) of the parameter-nonnegativity test
and strict convexity of `phiUpper` on two-parameter quadratic regression (`n = 1, k = 2, T = 2`). -/
theorem exists_noiseless_nonneg_strictConvex_benchmark :
    ∃ (φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ) (P : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ)
      (Y : Fin 2 → ℝ) (zSamp : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      let Φ := featureMatrix φ zSamp; let N := regressionMatrix P Y Φ
      IsNoiseMatrix P ∧ (consistentParams P Y Φ).Nonempty ∧ Φ.rank = 2 ∧
        N ≤ 0 ∧ 0 ≤ -(block22 N)⁻¹ *ᵥ block21 N ∧
        (∀ γ ∈ consistentParams P Y Φ, 0 ≤ γ) ∧ (0 : Fin 2 → ℝ) ∉ consistentParams P Y Φ ∧
        (∀ γ ∈ consistentParams P Y Φ, StrictConvexOn ℝ Set.univ (paramFun φ γ)) ∧
        StrictConvexOn ℝ Set.univ (phiUpper φ (consistentParams P Y Φ)) := by
  let Y : Fin 2 → ℝ := ![1, 2]; let Φ := featureMatrix quadBenchBasis quadBenchSamples
  obtain ⟨hP, hrank, h22_pos, h21, h22_inv, hsc⟩ := regression_blocks_quadBench (le_refl 0) Y
  have hne : (consistentParams (energyNoiseMatrix 2 0) Y Φ).Nonempty := by
    refine ⟨![1, 2], trueParam_mem_consistentParams (w := 0)
      (mem_quadSet_energyNoiseMatrix_iff.mpr (by simp)) ?_⟩
    rw [show Φ = 1 from featureMatrix_quadBench]; simp [Y]
  have hN_le := (le_zero_iff_schurComp_nonpos
    (regressionMatrix_isSymm hP.isSymm Y Φ) h22_pos).mpr hsc.le
  have hlse_nn : 0 ≤ -(block22 (regressionMatrix (energyNoiseMatrix 2 0) Y Φ))⁻¹ *ᵥ
      block21 (regressionMatrix (energyNoiseMatrix 2 0) Y Φ) := by
    rw [h22_inv, h21, neg_neg, Matrix.one_mulVec]; intro i; fin_cases i <;> simp [Y]
  have hnonneg := (consistentParams_subset_nonneg_iff hP hne).mpr ⟨hrank, Or.inl ⟨hN_le, hlse_nn⟩⟩
  have h0_not : (0 : Fin 2 → ℝ) ∉ consistentParams (energyNoiseMatrix 2 0) Y Φ := by
    rw [zero_mem_consistentParams_iff, mem_quadSet_energyNoiseMatrix_iff]
    simp [Y, dotProduct, Fin.sum_univ_two]; norm_num
  have hstrict := strictConvexOn_paramFun_and_phiUpper_consistentParams
    hP hne strictConvexOn_quadBenchBasis hnonneg h0_not
  exact ⟨quadBenchBasis, energyNoiseMatrix 2 0, Y, quadBenchSamples,
    hP, hne, hrank, hN_le, hlse_nn, hnonneg, h0_not, hstrict.1, hstrict.2⟩

/-- Benchmark witnessing Case 2 (`1` positive eigenvalue, noisy ellipsoid) of the
parameter-nonnegativity test and strict convexity of `phiUpper` (`n = 1, k = 2, T = 2`). -/
theorem exists_noisy_posEig_nonneg_strictConvex_benchmark :
    ∃ (φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ) (P : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ)
      (Y : Fin 2 → ℝ) (zSamp : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      let Φ := featureMatrix φ zSamp; let N := regressionMatrix P Y Φ
      IsNoiseMatrix P ∧ (consistentParams P Y Φ).Nonempty ∧ Φ.rank = 2 ∧
        (∃ hH : N.IsHermitian, Finset.card {u : Unit ⊕ Fin 2 | 0 < hH.eigenvalues u} = 1) ∧
        IsElemPos (-(block22 N)⁻¹ *ᵥ block21 N) ∧
        (∀ γ ∈ consistentParams P Y Φ, 0 ≤ γ) ∧ (0 : Fin 2 → ℝ) ∉ consistentParams P Y Φ ∧
        (∀ γ ∈ consistentParams P Y Φ, StrictConvexOn ℝ Set.univ (paramFun φ γ)) ∧
        StrictConvexOn ℝ Set.univ (phiUpper φ (consistentParams P Y Φ)) := by
  let Y : Fin 2 → ℝ := ![2, 2]; let Φ := featureMatrix quadBenchBasis quadBenchSamples
  let N := regressionMatrix (energyNoiseMatrix 2 1) Y Φ
  obtain ⟨hP, hrank, h22_pos, h21, h22_inv, hsc⟩ :=
    regression_blocks_quadBench (zero_le_one : (0 : ℝ) ≤ 1) Y
  have hSymm : N.IsSymm := regressionMatrix_isSymm hP.isSymm Y Φ
  let hH : N.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  have hne : (consistentParams (energyNoiseMatrix 2 1) Y Φ).Nonempty := by
    refine ⟨![2, 2], trueParam_mem_consistentParams (w := 0)
      (mem_quadSet_energyNoiseMatrix_iff.mpr (by norm_num)) ?_⟩
    rw [show Φ = 1 from featureMatrix_quadBench]; simp [Y]
  have hcard : Finset.card {u : Unit ⊕ Fin 2 | 0 < hH.eigenvalues u} = 1 :=
    (card_pos_eigenvalues_eq_one_iff_schurComp_pos hSymm h22_pos).mpr (by linarith)
  have helem : IsElemPos (-(block22 N)⁻¹ *ᵥ block21 N) := by
    rw [h22_inv, h21, neg_neg, Matrix.one_mulVec, isElemPos_iff]; intro i; fin_cases i <;> simp [Y]
  have hcoord : ∀ i : Fin 2, schurComp N +
      ((Pi.single i (1 : ℝ)) ⬝ᵥ (block22 N)⁻¹ *ᵥ block21 N) ^ 2 /
        ((Pi.single i (1 : ℝ)) ⬝ᵥ (block22 N)⁻¹ *ᵥ (Pi.single i (1 : ℝ))) ≤ 0 := fun i ↦ by
    rw [hsc, h22_inv, h21]
    fin_cases i <;>
      simp [Y, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hnonneg :=
    (consistentParams_subset_nonneg_iff hP hne).mpr ⟨hrank, Or.inr ⟨hcard, helem, hcoord⟩⟩
  have h0_not : (0 : Fin 2 → ℝ) ∉ consistentParams (energyNoiseMatrix 2 1) Y Φ := by
    rw [zero_mem_consistentParams_iff, mem_quadSet_energyNoiseMatrix_iff]
    simp [Y, dotProduct, Fin.sum_univ_two]; norm_num
  have hstrict := strictConvexOn_paramFun_and_phiUpper_consistentParams
    hP hne strictConvexOn_quadBenchBasis hnonneg h0_not
  exact ⟨quadBenchBasis, energyNoiseMatrix 2 1, Y, quadBenchSamples,
    hP, hne, hrank, ⟨hH, hcard⟩, helem, hnonneg, h0_not, hstrict.1, hstrict.2⟩

/-- Scope-extension benchmark (`q = 9`, `Y = (1, 1)`): `consistentParams P Y Φ` contains negative
parameters whose `paramFun φ γ` is nonconvex, yet `uncertainty` is convex and `phiUpper` is
strictly convex via the LSE + uncertainty decomposition. -/
theorem exists_uncertainty_convex_beyond_nonneg_params_benchmark :
    ∃ (φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ) (P : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ)
      (Y : Fin 2 → ℝ) (zSamp : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      let Φ := featureMatrix φ zSamp
      IsNoiseMatrix P ∧ (consistentParams P Y Φ).Nonempty ∧ Φ.rank = 2 ∧
        (∀ i, StrictConvexOn ℝ Set.univ (φ i)) ∧ ¬ (∀ γ ∈ consistentParams P Y Φ, 0 ≤ γ) ∧
        (∃ γ ∈ consistentParams P Y Φ, ¬ ConvexOn ℝ Set.univ (paramFun φ γ)) ∧
        ConvexOn ℝ Set.univ (uncertainty φ (consistentParams P Y Φ)) ∧
        StrictConvexOn ℝ Set.univ (phiUpper φ (consistentParams P Y Φ)) := by
  let Y : Fin 2 → ℝ := ![1, 1]; let Φ := featureMatrix quadBenchBasis quadBenchSamples
  let N := regressionMatrix (energyNoiseMatrix 2 9) Y Φ
  obtain ⟨hP, hrank, h22_pos, h21, h22_inv, _⟩ :=
    regression_blocks_quadBench (by norm_num : (0 : ℝ) ≤ 9) Y
  have hγ_conc_mem : (![-2, 1] : Fin 2 → ℝ) ∈ consistentParams (energyNoiseMatrix 2 9) Y Φ := by
    rw [mem_consistentParams_iff, show Φ = 1 from featureMatrix_quadBench, Matrix.vecMul_one,
      mem_quadSet_energyNoiseMatrix_iff]
    simp [Y, dotProduct, Fin.sum_univ_two]; norm_num
  have hne : (consistentParams (energyNoiseMatrix 2 9) Y Φ).Nonempty := ⟨![-2, 1], hγ_conc_mem⟩
  have hnot_nn : ¬ (∀ γ ∈ consistentParams (energyNoiseMatrix 2 9) Y Φ, 0 ≤ γ) := fun hall ↦ by
    have h0 := hall ![-2, 1] hγ_conc_mem 0; norm_num at h0
  have hnot_conv : ¬ ConvexOn ℝ Set.univ (paramFun quadBenchBasis ![-2, 1]) := fun hconv ↦ by
    let x : EuclideanSpace ℝ (Fin 1) := 0; let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    have hineq := hconv.2 (mem_univ x) (mem_univ y)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [paramFun_eq_sum, Fin.sum_univ_two, quadBenchBasis, x, y, smul_eq_mul] at hineq
    norm_num at hineq
  have hinv_nn : ∀ z : EuclideanSpace ℝ (Fin 1),
      0 ≤ -(block22 N)⁻¹ *ᵥ basisVec quadBenchBasis z := fun z ↦ by
    rw [h22_inv, neg_neg, Matrix.one_mulVec]
    intro i; fin_cases i <;> simp [basisVec_apply, quadBenchBasis, sq_nonneg]
  have hU_conv := convexOn_uncertainty_consistentParams hP.isSymm hne h22_pos
    (fun i ↦ (strictConvexOn_quadBenchBasis i).convexOn) hinv_nn
  have hlse_eq : lseParam N = ![1, 1] := by
    rw [lseParam_def, h22_inv, h21, neg_neg, Matrix.one_mulVec]
  have hlse_strict : StrictConvexOn ℝ Set.univ (phiLSE quadBenchBasis N) := by
    apply strictConvexOn_phiLSE_of_nonneg_ne_zero strictConvexOn_quadBenchBasis
    · rw [hlse_eq]; intro i; fin_cases i <;> norm_num
    · rw [hlse_eq]; intro h0; simpa using congrFun h0 0
  have hUp_strict := strictConvexOn_phiUpper_consistentParams_of_phiLSE_or_uncertainty
    hP.isSymm hne h22_pos hlse_strict.convexOn hU_conv (Or.inl hlse_strict)
  exact ⟨quadBenchBasis, energyNoiseMatrix 2 9, Y, quadBenchSamples,
    hP, hne, hrank, strictConvexOn_quadBenchBasis, hnot_nn,
    ⟨![-2, 1], hγ_conc_mem, hnot_conv⟩, hU_conv, hUp_strict⟩

end Benchmarks

end Papers.arxiv_2506_07622
