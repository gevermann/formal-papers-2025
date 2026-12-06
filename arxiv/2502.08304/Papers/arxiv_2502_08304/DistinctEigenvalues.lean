module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sopan Bansode, Sharad Barde, Ganesh Mundhe,
   "On Euler-Sombor Energy of Graphs", arXiv:2502.08304v1, https://arxiv.org/abs/2502.08304v1.
   Original paper copyright (c) 2025 Sopan Bansode, Sharad Barde, Ganesh Mundhe, licensed under
   Creative Commons Attribution 4.0 International (CC BY 4.0)
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Papers.arxiv_2502_08304.Defs
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

/-!
# Perron–Frobenius Preliminaries and Distinct-Eigenvalue Product Characterizations

This module formalizes the Perron–Frobenius eigenvector properties and the polynomial rank-one
distinct-eigenvalue characterizations for symmetric irreducible nonnegative matrices and $ES(G)$
(along with $K_3$ counterexamples showing the unguarded converse fails for $s \ge 3$) from
Section 3 of Sopan Bansode, Sharad Barde, and Ganesh Mundhe, *On Euler-Sombor Energy of Graphs*
(`arXiv:2502.08304v1`).

## Main declarations

* **Perron–Frobenius theorems (`main.tex` lines 219–220, 230)**:
  `Papers.arxiv_2502_08304.perronFrobenius_pos`,
  `Papers.arxiv_2502_08304.perronFrobenius_isSymm_isIrreducible`,
  `Papers.arxiv_2502_08304.perronFrobenius_esMatrix`.
* **Distinct matrix eigenvalues and Lemma 3.8 (lines 222–228)**:
  `Papers.arxiv_2502_08304.distinctMatrixEigenvalues`,
  `Papers.arxiv_2502_08304.distinctMatrixEigenvalues_eq_image_eigenvalues₀`,
  `Papers.arxiv_2502_08304.two_le_card_distinctMatrixEigenvalues`,
  `Papers.arxiv_2502_08304.lemma_3_8_forward_of_enum`,
  `Papers.arxiv_2502_08304.lemma_3_8_forward`,
  `Papers.arxiv_2502_08304.lemma_3_8_card_le_of_prod_eq`,
  `Papers.arxiv_2502_08304.lemma_3_8_card_eq_two_iff`,
  `Papers.arxiv_2502_08304.lemma_3_8_iff_repaired`,
  `Papers.arxiv_2502_08304.counterexample_lemma_30_completeGraph_three`.
* **Euler-Sombor specialization Lemma 3.9 (lines 231–237)**:
  `Papers.arxiv_2502_08304.lemma_3_9_forward`,
  `Papers.arxiv_2502_08304.lemma_3_9_card_le_of_prod_eq`,
  `Papers.arxiv_2502_08304.lemma_3_9_card_eq_two_iff`,
  `Papers.arxiv_2502_08304.lemma_3_9_iff_repaired`,
  `Papers.arxiv_2502_08304.counterexample_lemma_31_completeGraph_three`.

## Source correspondence

* `main.tex`, Section 3 (lines 219–237).

## Formalization Notes

* The converse direction of Lemmas 3.8 and 3.9 (`main.tex` lines 222–237) fails as stated for
  $s \ge 3$ unless the chosen numbers $\alpha_i$ are required to lie in the spectrum (as shown by
  `counterexample_lemma_30_completeGraph_three` and `counterexample_lemma_31_completeGraph_three`
  on $K_3$; see `README.md#formalization-notes` §2).
-/

public section

namespace Papers.arxiv_2502_08304

open Matrix SimpleGraph
open scoped BigOperators

/-! ### Private algebraic and spectral helpers -/

private lemma vecMulVec_mulVec {V : Type*} [Fintype V] (x y z : V → ℝ) :
    Matrix.vecMulVec x y *ᵥ z = (y ⬝ᵥ z) • x := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mul_vecMulVec {V : Type*} [Fintype V] (M : Matrix V V ℝ) (x y : V → ℝ) :
    M * Matrix.vecMulVec x y = Matrix.vecMulVec (M *ᵥ x) y := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec, Matrix.of_apply,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vecMulVec_mul {V : Type*} [Fintype V] (x y : V → ℝ) (M : Matrix V V ℝ) :
    Matrix.vecMulVec x y * M = Matrix.vecMulVec x (Mᵀ *ᵥ y) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec, Matrix.of_apply,
    Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma aeval_mulVec_of_mulVec_eq_smul {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (p : Polynomial ℝ) {w : V → ℝ} {μ : ℝ} (hw : A *ᵥ w = μ • w) :
    Polynomial.aeval A p *ᵥ w = (p.eval μ) • w := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.add_mulVec, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mulVec, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, mul_smul]
    congr 1
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hw, smul_smul, ← pow_succ]

private lemma prod_list_sub_smul_one {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    ∀ {m : ℕ} (c : Fin m → ℝ),
      (List.ofFn fun i : Fin m ↦ A - c i • (1 : Matrix V V ℝ)).prod =
        Polynomial.aeval A (∏ i : Fin m, (Polynomial.X - Polynomial.C (c i)))
  | 0, _ => by simp
  | m + 1, c => by
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, map_mul, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, prod_list_sub_smul_one A]

private lemma eq_of_mulVec_eigenvectorBasis_eq {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hH : A.IsHermitian) {M₁ M₂ : Matrix V V ℝ}
    (h : ∀ k : V, M₁ *ᵥ ⇑(hH.eigenvectorBasis k) = M₂ *ᵥ ⇑(hH.eigenvectorBasis k)) :
    M₁ = M₂ := by
  have hvec : ∀ y : V → ℝ, M₁ *ᵥ y = M₂ *ᵥ y := fun y ↦ by
    let yE : EuclideanSpace ℝ V := WithLp.toLp 2 y
    have hy : y = ∑ k : V, inner ℝ (hH.eigenvectorBasis k) yE • ⇑(hH.eigenvectorBasis k) := by
      ext i
      simpa only [yE, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] using congrArg (fun v : EuclideanSpace ℝ V ↦ v i)
        (hH.eigenvectorBasis.sum_repr' yE).symm
    rw [hy]; simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [h k]
  ext i j
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun (hvec (Pi.single j 1)) i

private lemma unitize_pos_eigenvector {V : Type*} [Fintype V] [Nonempty V]
    {A : Matrix V V ℝ} {r : ℝ} {v : V → ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v) :
    ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ x ⬝ᵥ x = 1 ∧ A *ᵥ x = r • x := by
  have hvv_pos : 0 < v ⬝ᵥ v :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hv i) (hv i)) Finset.univ_nonempty
  let nrm : ℝ := Real.sqrt (v ⬝ᵥ v)
  have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr hvv_pos
  let x : V → ℝ := (1 / nrm) • v
  refine ⟨x, fun i ↦ mul_pos (one_div_pos.mpr hnrm_pos) (hv i), ?_, ?_⟩
  · have hx : x ⬝ᵥ x = (v ⬝ᵥ v) / nrm ^ 2 := by
      simp [x, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
    rw [hx, Real.sq_sqrt hvv_pos.le, div_self hvv_pos.ne']
  · simp only [x]; rw [Matrix.mulVec_smul, hAv, smul_comm]

private lemma eigenvalues₀_zero_eq_of_pos_mulVec_eq_smul {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {A : Matrix V V ℝ} (hAs : A.IsSymm) (hAnn : ∀ i j, 0 ≤ A i j)
    {x : V → ℝ} (hx_pos : ∀ i, 0 < x i) {r : ℝ} (hAx : A *ᵥ x = r • x) :
    (isHermitian_iff_isSymm.mpr hAs).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = r := by
  rw [← hAs.maxEigenvalue_eq_eigenvalues₀_zero,
    ← hAs.realSpectralRadius_eq_maxEigenvalue_of_nonneg hAnn,
    Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hAnn hx_pos hAx]

private lemma roots_charpoly_of_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hH : A.IsHermitian) :
    A.charpoly.roots = Multiset.map hH.eigenvalues₀ Finset.univ.val := by
  have hchar : A.charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (hH.eigenvalues₀ i)) := by
    rw [hH.charpoly_eq]
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      (Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun i ↦ by
        rw [hH.eigenvalues_apply_equivOfCardEq]).symm
  have hmap : Multiset.map (fun i : Fin (Fintype.card V) ↦
      Polynomial.X - Polynomial.C (hH.eigenvalues₀ i)) Finset.univ.val =
      (Finset.univ.val.map hH.eigenvalues₀).map fun r : ℝ ↦ Polynomial.X - Polynomial.C r := by
    rw [Multiset.map_map]; rfl
  rw [hchar, Finset.prod_eq_multiset_prod, hmap, Polynomial.roots_multiset_prod_X_sub_C]

private lemma exists_strictAnti_enum (S : Finset ℝ) :
    ∃ α : Fin S.card → ℝ, StrictAnti α ∧ Finset.univ.image α = S := by
  let iso := S.orderIsoOfFin rfl
  refine ⟨fun i ↦ (iso (Fin.rev i)).1, fun _ _ hij ↦ iso.strictMono (Fin.rev_lt_rev.mpr hij), ?_⟩
  ext μ; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (iso (Fin.rev i)).2, fun hμ ↦ ⟨Fin.rev (iso.symm ⟨μ, hμ⟩), by simp⟩⟩

private lemma prod_list_fin_one {M : Type*} [Monoid M] {n : ℕ} (hn : n = 1) (f : Fin n → M) :
    (List.ofFn f).prod = f ⟨0, hn ▸ Nat.zero_lt_one⟩ := by subst hn; simp

private lemma prod_fin_one {M : Type*} [CommMonoid M] {n : ℕ} (hn : n = 1) (f : Fin n → M) :
    (∏ i : Fin n, f i) = f ⟨0, hn ▸ Nat.zero_lt_one⟩ := by subst hn; simp

/-! ### 1. Perron-Frobenius Results (`main.tex` lines 219-220, 230) -/

/-- Perron-Frobenius theorem for a matrix with strictly positive entries: existence of a simple
positive dominant eigenvalue with a positive unit eigenvector. -/
theorem perronFrobenius_pos {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : ∀ i j, 0 < A i j) :
    ∃ r : ℝ, 0 < r ∧ ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ x ⬝ᵥ x = 1 ∧ A *ᵥ x = r • x ∧
      A.charpoly.rootMultiplicity r = 1 ∧
      ∀ (μ : ℂ) (z : V → ℂ), z ≠ 0 → A.map (↑) *ᵥ z = μ • z → ‖μ‖ ≤ r := by
  obtain ⟨r, hr, v, hv, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_pos hA
  obtain ⟨x, hx_pos, hx_unit, hAx⟩ := unitize_pos_eigenvector hv hAv
  have hAi : A.IsIrreducible :=
    (Matrix.isIrreducible_iff_exists_pow_pos (fun i j ↦ (hA i j).le)).mpr
      fun i j ↦ ⟨1, one_pos, by simpa using hA i j⟩
  refine ⟨r, hr, x, hx_pos, hx_unit, hAx, hAi.rootMultiplicity_charpoly_eq_one hx_pos hAx, ?_⟩
  exact fun _ _ hz hAz ↦
    Matrix.norm_le_of_mulVec_le_smul (fun i j ↦ (hA i j).le) hx_pos hAx.le hz hAz

/-- Perron-Frobenius theorem for a real symmetric irreducible matrix on at least two vertices:
its largest eigenvalue is strictly positive, simple, and admits a unique positive unit eigenvector.
-/
theorem perronFrobenius_isSymm_isIrreducible {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {A : Matrix V V ℝ} (hAs : A.IsSymm) (hAi : A.IsIrreducible) :
    let hH := isHermitian_iff_isSymm.mpr hAs
    let α₁ := hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    0 < α₁ ∧ ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ x ⬝ᵥ x = 1 ∧ A *ᵥ x = α₁ • x ∧
      A.charpoly.rootMultiplicity α₁ = 1 ∧
      ∀ w : V → ℝ, A *ᵥ w = α₁ • w → ∃ c : ℝ, w = c • x := by
  intro hH α₁
  obtain ⟨r, hr, v, hv, hAv⟩ := hAi.exists_mulVec_eq_smul
  obtain ⟨x, hx_pos, hx_unit, hAx⟩ := unitize_pos_eigenvector hv hAv
  have hr_eq : r = α₁ :=
    (eigenvalues₀_zero_eq_of_pos_mulVec_eq_smul hAs hAi.nonneg hx_pos hAx).symm
  rw [← hr_eq]
  refine ⟨hr, x, hx_pos, hx_unit, hAx, hAi.rootMultiplicity_charpoly_eq_one hx_pos hAx, ?_⟩
  exact fun _ hw ↦ hAi.exists_eq_smul_of_mulVec_eq_smul hx_pos hAx hw

/-- Perron-Frobenius specialization for the Euler-Sombor matrix `esMatrix G` of a connected
graph on at least two vertices. -/
theorem perronFrobenius_esMatrix {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    0 < esEigenvalues G ⟨0, Fintype.card_pos⟩ ∧
      ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ x ⬝ᵥ x = 1 ∧
        esMatrix G *ᵥ x = esEigenvalues G ⟨0, Fintype.card_pos⟩ • x ∧
        (esMatrix G).charpoly.rootMultiplicity (esEigenvalues G ⟨0, Fintype.card_pos⟩) = 1 ∧
        ∀ w : V → ℝ, esMatrix G *ᵥ w = esEigenvalues G ⟨0, Fintype.card_pos⟩ • w →
          ∃ c : ℝ, w = c • x := by
  simpa only [← esEigenvalues_eq_eigenvalues₀ G] using perronFrobenius_isSymm_isIrreducible
    (isSymm_esMatrix G) (isIrreducible_esMatrix_of_connected hG)

/-! ### 2. Distinct Eigenvalues and Product Characterizations (`main.tex` lines 222-237) -/

/-- The finite set of distinct real eigenvalues of a square real matrix `A`, defined as the
distinct roots of its characteristic polynomial. -/
@[nolint defsWithUnderscore]
noncomputable def distinctMatrixEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) : Finset ℝ :=
  A.charpoly.roots.toFinset

theorem distinctMatrixEigenvalues_def {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) :
    distinctMatrixEigenvalues A = A.charpoly.roots.toFinset := by rfl

@[simp]
theorem mem_distinctMatrixEigenvalues_iff {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (μ : ℝ) :
    μ ∈ distinctMatrixEigenvalues A ↔ μ ∈ A.charpoly.roots :=
  Multiset.mem_toFinset

/-- For a real Hermitian matrix `A`, `distinctMatrixEigenvalues A` is the image of
`hA.eigenvalues₀`. -/
theorem distinctMatrixEigenvalues_eq_image_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    distinctMatrixEigenvalues A = Finset.univ.image hA.eigenvalues₀ := by
  rw [distinctMatrixEigenvalues_def, roots_charpoly_of_isHermitian hA]; ext μ; simp

@[simp]
theorem distinctMatrixEigenvalues_esMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    distinctMatrixEigenvalues (esMatrix G) = distinctEsEigenvalues G := by
  rw [distinctMatrixEigenvalues_eq_image_eigenvalues₀ (isHermitian_esMatrix G),
    ← esEigenvalues_eq_eigenvalues₀ G, distinctEsEigenvalues_def]

/-- An irreducible symmetric real matrix on at least two vertices has at least two distinct
eigenvalues. -/
theorem two_le_card_distinctMatrixEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {A : Matrix V V ℝ} (hAs : A.IsSymm) (hAi : A.IsIrreducible) :
    2 ≤ (distinctMatrixEigenvalues A).card := by
  have hH := isHermitian_iff_isSymm.mpr hAs
  let α₁ := hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  obtain ⟨_, _, _, _, _, hmult, _⟩ := perronFrobenius_isSymm_isIrreducible hAs hAi
  have hroots_card : A.charpoly.roots.card = Fintype.card V := by
    rw [roots_charpoly_of_isHermitian hH, Multiset.card_map, Finset.card_val, Finset.card_univ,
      Fintype.card_fin]
  have hcount : A.charpoly.roots.count α₁ = 1 := by rw [Polynomial.count_roots]; exact hmult
  have hα₁_mem : α₁ ∈ distinctMatrixEigenvalues A := by
    rw [distinctMatrixEigenvalues_eq_image_eigenvalues₀ hH]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  by_contra hle
  have hsame : ∀ r ∈ A.charpoly.roots, r = α₁ := fun r hr ↦ Finset.card_le_one.mp (by omega)
    r ((mem_distinctMatrixEigenvalues_iff A r).mpr hr) α₁ hα₁_mem
  have hle_count : A.charpoly.roots.card ≤ A.charpoly.roots.count α₁ := by
    conv_rhs =>
      rw [Multiset.eq_replicate.mpr ⟨rfl, hsame⟩, Multiset.count_replicate,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  omega

/-- Product identity for any strictly antitone enumeration of the distinct eigenvalues of a
symmetric irreducible real matrix. -/
theorem lemma_3_8_forward_of_enum {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {A : Matrix V V ℝ} (hAs : A.IsSymm) (hAi : A.IsIrreducible) {x : V → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_unit : x ⬝ᵥ x = 1)
    (hAx : A *ᵥ x = (isHermitian_iff_isSymm.mpr hAs).eigenvalues₀ ⟨0, Fintype.card_pos⟩ • x)
    {s : ℕ} (hs : 2 ≤ s) {α : Fin s → ℝ} (hanti : StrictAnti α)
    (hrange : Finset.univ.image α = distinctMatrixEigenvalues A) :
    let hH := isHermitian_iff_isSymm.mpr hAs
    let α₁ := hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    α ⟨0, by omega⟩ = α₁ ∧
      (List.ofFn fun i : Fin (s - 1) ↦
        A - α ⟨i.1 + 1, by omega⟩ • (1 : Matrix V V ℝ)).prod =
        (∏ i : Fin (s - 1), (α₁ - α ⟨i.1 + 1, by omega⟩)) • Matrix.vecMulVec x x := by
  intro hH α₁
  have hα₁_mem : α₁ ∈ distinctMatrixEigenvalues A := by
    rw [distinctMatrixEigenvalues_eq_image_eigenvalues₀ hH]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hmax : ∀ μ ∈ distinctMatrixEigenvalues A, μ ≤ α₁ := fun μ hμ ↦ by
    rw [distinctMatrixEigenvalues_eq_image_eigenvalues₀ hH, Finset.mem_image] at hμ
    obtain ⟨k, _, rfl⟩ := hμ; exact hH.eigenvalues₀_antitone (Fin.zero_le k)
  obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp (hrange.symm ▸ hα₁_mem)
  have h0_eq : α ⟨0, by omega⟩ = α₁ :=
    le_antisymm (hmax _ (hrange ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      (hi₁ ▸ hanti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le i₁.1)))
  refine ⟨h0_eq, ?_⟩
  let p : Polynomial ℝ :=
    ∏ i : Fin (s - 1), (Polynomial.X - Polynomial.C (α ⟨i.1 + 1, by omega⟩))
  let c : ℝ := ∏ i : Fin (s - 1), (α₁ - α ⟨i.1 + 1, by omega⟩)
  rw [prod_list_sub_smul_one A (fun i : Fin (s - 1) ↦ α ⟨i.1 + 1, by omega⟩)]
  change Polynomial.aeval A p = c • Matrix.vecMulVec x x
  refine eq_of_mulVec_eigenvectorBasis_eq hH fun k ↦ ?_
  have hAk : A *ᵥ ⇑(hH.eigenvectorBasis k) = hH.eigenvalues k • ⇑(hH.eigenvectorBasis k) := by
    simpa using hH.mulVec_eigenvectorBasis k
  rw [aeval_mulVec_of_mulVec_eq_smul A p hAk, Matrix.smul_mulVec, vecMulVec_mulVec]
  by_cases hk : hH.eigenvalues k = α₁
  · obtain ⟨_, _, _, _, _, _, hspan⟩ := perronFrobenius_isSymm_isIrreducible hAs hAi
    obtain ⟨d₁, hd₁⟩ := hspan _ (hk ▸ hAk)
    obtain ⟨d₂, hd₂⟩ := hspan x hAx
    have hd₂_ne : d₂ ≠ 0 := fun h0 ↦ by
      have hx0 : x = 0 := by simpa [h0] using hd₂
      have hpos := hx_pos (Classical.arbitrary V); simp [hx0] at hpos
    have hd : ⇑(hH.eigenvectorBasis k) = (d₁ / d₂) • x := by
      rw [hd₁, hd₂, smul_smul, div_mul_cancel₀ _ hd₂_ne]
    have hpeval : p.eval (hH.eigenvalues k) = c := by
      rw [hk]; simp [p, c, Polynomial.eval_prod]
    rw [hpeval, hd, dotProduct_smul, smul_eq_mul, hx_unit, mul_one, smul_comm]
  · have hμ_mem : hH.eigenvalues k ∈ distinctMatrixEigenvalues A := by
      rw [distinctMatrixEigenvalues_eq_image_eigenvalues₀ hH, Finset.mem_image]
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
      exact ⟨e.symm k, Finset.mem_univ _,
        by rw [← hH.eigenvalues_apply_equivOfCardEq, Equiv.apply_symm_apply]⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hrange.symm ▸ hμ_mem)
    have hj_ne : j.1 ≠ 0 := fun hj0 ↦
      hk (by rw [← hj, show j = ⟨0, by omega⟩ from Fin.ext hj0, h0_eq])
    let j' : Fin (s - 1) := ⟨j.1 - 1, by omega⟩
    have hj'_eq : α ⟨j'.1 + 1, by omega⟩ = hH.eigenvalues k := by
      rw [show (⟨j'.1 + 1, by omega⟩ : Fin s) = j from Fin.ext (by dsimp [j']; omega), hj]
    have hpeval : p.eval (hH.eigenvalues k) = 0 := by
      simp only [p, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ j') (by rw [hj'_eq, sub_self])
    have horth : x ⬝ᵥ ⇑(hH.eigenvectorBasis k) = 0 := by
      have h1 : α₁ * (x ⬝ᵥ ⇑(hH.eigenvectorBasis k)) =
          hH.eigenvalues k * (x ⬝ᵥ ⇑(hH.eigenvectorBasis k)) := by
        rw [← smul_eq_mul, ← smul_dotProduct, ← hAx, ← Matrix.vecMul_transpose,
          ← Matrix.dotProduct_mulVec, hAs.eq, hAk, dotProduct_smul, smul_eq_mul]
      exact (mul_eq_zero.mp (by linarith : (α₁ - hH.eigenvalues k) * _ = 0)).resolve_left
        (sub_ne_zero.mpr (Ne.symm hk))
    rw [hpeval, zero_smul, horth, zero_smul, smul_zero]

/-- Forward implication of the distinct-eigenvalue product characterization for a symmetric
irreducible real matrix. -/
theorem lemma_3_8_forward {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {A : Matrix V V ℝ} (hAs : A.IsSymm) (hAi : A.IsIrreducible) {x : V → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_unit : x ⬝ᵥ x = 1)
    (hAx : A *ᵥ x = (isHermitian_iff_isSymm.mpr hAs).eigenvalues₀ ⟨0, Fintype.card_pos⟩ • x) :
    let hH := isHermitian_iff_isSymm.mpr hAs
    let α₁ := hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let s := (distinctMatrixEigenvalues A).card
    2 ≤ s ∧ s ≤ Fintype.card V ∧
      ∃ α : Fin s → ℝ, StrictAnti α ∧
        α ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two
          (two_le_card_distinctMatrixEigenvalues hAs hAi)⟩ = α₁ ∧
        Set.range α = (distinctMatrixEigenvalues A : Set ℝ) ∧
        (List.ofFn fun i : Fin (s - 1) ↦
          A - α ⟨i.1 + 1, by omega⟩ • (1 : Matrix V V ℝ)).prod =
          (∏ i : Fin (s - 1), (α₁ - α ⟨i.1 + 1, by omega⟩)) • Matrix.vecMulVec x x := by
  intro hH α₁ s
  have hs2 : 2 ≤ s := two_le_card_distinctMatrixEigenvalues hAs hAi
  have hs_le : s ≤ Fintype.card V := by
    rw [show s = (distinctMatrixEigenvalues A).card from rfl,
      distinctMatrixEigenvalues_eq_image_eigenvalues₀ hH]
    exact Finset.card_image_le.trans (by simp)
  obtain ⟨α, hanti, hrange_fin⟩ := exists_strictAnti_enum (distinctMatrixEigenvalues A)
  obtain ⟨h0, hprod⟩ := lemma_3_8_forward_of_enum hAs hAi hx_pos hx_unit hAx hs2 hanti hrange_fin
  refine ⟨hs2, hs_le, α, hanti, h0, ?_, hprod⟩
  rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, hrange_fin]

/-- Partial converse of the distinct-eigenvalue product identity: the product relation implies
that every eigenvalue belongs to the chosen list and there are at most `s` distinct eigenvalues. -/
theorem lemma_3_8_card_le_of_prod_eq {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hAs : A.IsSymm) {x : V → ℝ} {α₁ : ℝ} (hAx : A *ᵥ x = α₁ • x)
    {s : ℕ} (hs : 2 ≤ s) {α : Fin s → ℝ} (h0 : α ⟨0, by omega⟩ = α₁)
    (hprod :
      (List.ofFn fun i : Fin (s - 1) ↦
        A - α ⟨i.1 + 1, by omega⟩ • (1 : Matrix V V ℝ)).prod =
        (∏ i : Fin (s - 1), (α₁ - α ⟨i.1 + 1, by omega⟩)) • Matrix.vecMulVec x x) :
    (distinctMatrixEigenvalues A).card ≤ s ∧
      distinctMatrixEigenvalues A ⊆ Finset.univ.image α := by
  have hH := isHermitian_iff_isSymm.mpr hAs
  let p : Polynomial ℝ :=
    ∏ i : Fin (s - 1), (Polynomial.X - Polynomial.C (α ⟨i.1 + 1, by omega⟩))
  let q : Polynomial ℝ := ∏ i : Fin s, (Polynomial.X - Polynomial.C (α i))
  have hq_eq : q = (Polynomial.X - Polynomial.C α₁) * p := by
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    dsimp [q, p]; rw [Fin.prod_univ_succ]; congr 1
    exact congrArg (Polynomial.X - Polynomial.C ·) h0
  have haeval_p : Polynomial.aeval A p =
      (∏ i : Fin (s - 1), (α₁ - α ⟨i.1 + 1, by omega⟩)) • Matrix.vecMulVec x x := by
    rw [← prod_list_sub_smul_one A (fun i : Fin (s - 1) ↦ α ⟨i.1 + 1, by omega⟩)]; exact hprod
  have haeval_q : Polynomial.aeval A q = 0 := by
    rw [hq_eq, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, haeval_p, Matrix.mul_smul, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.one_mul, mul_vecMulVec, hAx]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.vecMulVec,
      Matrix.of_apply, Pi.smul_apply, Matrix.zero_apply]
    ring
  have hsub : distinctMatrixEigenvalues A ⊆ Finset.univ.image α := fun μ hμ ↦ by
    rw [distinctMatrixEigenvalues_eq_image_eigenvalues₀ hH, Finset.mem_image] at hμ
    obtain ⟨k, _, rfl⟩ := hμ
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let v : V → ℝ := ⇑(hH.eigenvectorBasis (e k))
    have hv_ne : v ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero (e k))
    have hAv : A *ᵥ v = hH.eigenvalues₀ k • v := by
      have h := hH.mulVec_eigenvectorBasis (e k)
      rwa [hH.eigenvalues_apply_equivOfCardEq] at h
    have hzero : (q.eval (hH.eigenvalues₀ k)) • v = 0 := by
      rw [← aeval_mulVec_of_mulVec_eq_smul A q hAv, haeval_q, Matrix.zero_mulVec]
    have hq_eval : q.eval (hH.eigenvalues₀ k) = 0 :=
      by_contra fun hne ↦ hv_ne ((smul_eq_zero.mp hzero).resolve_left hne)
    simp only [q, Polynomial.eval_prod, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq_eval
    obtain ⟨i, hi⟩ := hq_eval
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩
  exact ⟨(Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp)), hsub⟩

/-- Exact two-eigenvalue product equivalence for a symmetric irreducible real matrix. -/
theorem lemma_3_8_card_eq_two_iff {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {A : Matrix V V ℝ} (hAs : A.IsSymm) (hAi : A.IsIrreducible) {x : V → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_unit : x ⬝ᵥ x = 1)
    (hAx : A *ᵥ x = (isHermitian_iff_isSymm.mpr hAs).eigenvalues₀ ⟨0, Fintype.card_pos⟩ • x) :
    let hH := isHermitian_iff_isSymm.mpr hAs
    let α₁ := hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    (distinctMatrixEigenvalues A).card = 2 ↔
      ∃ α₂ : ℝ, α₂ < α₁ ∧
        A - α₂ • (1 : Matrix V V ℝ) = (α₁ - α₂) • Matrix.vecMulVec x x := by
  intro hH α₁
  constructor
  · intro hcard
    obtain ⟨_, _, α, hanti, h0, _, hprod⟩ := lemma_3_8_forward hAs hAi hx_pos hx_unit hAx
    have hs1 : (distinctMatrixEigenvalues A).card - 1 = 1 := by omega
    have hlt : α ⟨1, by omega⟩ < α₁ := by
      dsimp only [α₁]; rw [← h0]; exact hanti (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
    refine ⟨α ⟨1, by omega⟩, hlt, ?_⟩
    rw [prod_list_fin_one hs1, prod_fin_one hs1] at hprod; exact hprod
  · rintro ⟨α₂, _, heq⟩
    let α : Fin 2 → ℝ := ![α₁, α₂]
    have hprod : (List.ofFn fun i : Fin (2 - 1) ↦
        A - α ⟨i.1 + 1, by omega⟩ • (1 : Matrix V V ℝ)).prod =
        (∏ i : Fin (2 - 1), (α₁ - α ⟨i.1 + 1, by omega⟩)) • Matrix.vecMulVec x x := by
      simpa [α] using heq
    have hle := (lemma_3_8_card_le_of_prod_eq hAs hAx (by omega : 2 ≤ 2) rfl hprod).1
    have hge := two_le_card_distinctMatrixEigenvalues hAs hAi
    omega

/-- Sharp repaired equivalence for the number of distinct eigenvalues of a symmetric irreducible
real matrix: requiring every `α i` to belong to the spectrum makes the product characterization
exact for all `s ≥ 2`. -/
theorem lemma_3_8_iff_repaired {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {A : Matrix V V ℝ} (hAs : A.IsSymm) (hAi : A.IsIrreducible) {x : V → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_unit : x ⬝ᵥ x = 1)
    (hAx : A *ᵥ x = (isHermitian_iff_isSymm.mpr hAs).eigenvalues₀ ⟨0, Fintype.card_pos⟩ • x)
    {s : ℕ} (hs : 2 ≤ s) :
    let hH := isHermitian_iff_isSymm.mpr hAs
    let α₁ := hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    (distinctMatrixEigenvalues A).card = s ↔
      ∃ α : Fin s → ℝ, StrictAnti α ∧ α ⟨0, by omega⟩ = α₁ ∧
        (∀ i, α i ∈ distinctMatrixEigenvalues A) ∧
        (List.ofFn fun i : Fin (s - 1) ↦
          A - α ⟨i.1 + 1, by omega⟩ • (1 : Matrix V V ℝ)).prod =
          (∏ i : Fin (s - 1), (α₁ - α ⟨i.1 + 1, by omega⟩)) • Matrix.vecMulVec x x := by
  intro hH α₁
  constructor
  · intro hcard; subst s
    obtain ⟨_, _, α, hanti, h0, hrange, hprod⟩ := lemma_3_8_forward hAs hAi hx_pos hx_unit hAx
    exact ⟨α, hanti, h0, fun i ↦ by rw [← Finset.mem_coe, ← hrange]; exact Set.mem_range_self i,
      hprod⟩
  · rintro ⟨α, hanti, h0, hmem, hprod⟩
    have hle := (lemma_3_8_card_le_of_prod_eq hAs hAx hs h0 hprod).1
    have hsub : Finset.univ.image α ⊆ distinctMatrixEigenvalues A := fun μ hμ ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hμ; exact hmem i
    have hge : s ≤ (distinctMatrixEigenvalues A).card := by
      calc s = (Finset.univ : Finset (Fin s)).card := by simp
        _ = (Finset.univ.image α).card := (Finset.card_image_of_injective _ hanti.injective).symm
        _ ≤ (distinctMatrixEigenvalues A).card := Finset.card_le_card hsub
    omega

/-- Counterexample on `K_3` showing that without requiring every factor to be an eigenvalue,
the distinct-eigenvalue product identity holds for `s = 3` (`α = ![2, -1, -2]`) even though
`A(K_3)` has only `2` distinct eigenvalues (`2` and `-1`, with `-2` outside the spectrum). -/
theorem counterexample_lemma_30_completeGraph_three :
    let A : Matrix (Fin 3) (Fin 3) ℝ := (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ
    let x : Fin 3 → ℝ := fun _ ↦ 1 / Real.sqrt 3
    A.IsSymm ∧ A.IsIrreducible ∧ (∀ i, 0 < x i) ∧ x ⬝ᵥ x = 1 ∧ A *ᵥ x = (2 : ℝ) • x ∧
      (isHermitian_iff_isSymm.mpr
        ((⊤ : SimpleGraph (Fin 3)).isSymm_adjMatrix : A.IsSymm)).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ = 2 ∧
      StrictAnti ![2, -1, -2] ∧
      (A - (-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
        (A - (-2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
        ((2 - (-1 : ℝ)) * (2 - (-2 : ℝ))) • Matrix.vecMulVec x x ∧
      (distinctMatrixEigenvalues A).card ≠ 3 ∧
      (distinctMatrixEigenvalues A).card = 2 ∧
      (-2 : ℝ) ∉ distinctMatrixEigenvalues A := by
  intro A x
  have hAs : A.IsSymm := (⊤ : SimpleGraph (Fin 3)).isSymm_adjMatrix
  have hAi : A.IsIrreducible := (connected_top (V := Fin 3)).isIrreducible_adjMatrix
  have hx_pos : ∀ i : Fin 3, 0 < x i := fun _ ↦ by positivity
  have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hx_unit : x ⬝ᵥ x = 1 := by
    simp only [dotProduct, Fin.sum_univ_three, x]; rw [one_div_mul_one_div, ← sq, hsqrt]; norm_num
  have hAx : A *ᵥ x = (2 : ℝ) • x := by
    ext i; fin_cases i <;> simp [A, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have heig0 :
      (isHermitian_iff_isSymm.mpr
        ((⊤ : SimpleGraph (Fin 3)).isSymm_adjMatrix : A.IsSymm)).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ = 2 :=
    eigenvalues₀_zero_eq_of_pos_mulVec_eq_smul hAs hAi.nonneg hx_pos hAx
  have hanti : StrictAnti ![2, -1, -2] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hxx : ∀ i j : Fin 3, (3 : ℝ) * (x i * x j) = 1 := fun _ _ ↦ by
    dsimp [x]; rw [one_div_mul_one_div, ← sq, hsqrt]; norm_num
  have hA1 : A - (-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = (3 : ℝ) • Matrix.vecMulVec x x := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec,
      Matrix.of_apply, hxx i j]
    fin_cases i <;> fin_cases j <;> simp [A]
  have hprod :
      (A - (-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
        (A - (-2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
        ((2 - (-1 : ℝ)) * (2 - (-2 : ℝ))) • Matrix.vecMulVec x x := by
    have hvm : Matrix.vecMulVec x x * (A - (-2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
        (4 : ℝ) • Matrix.vecMulVec x x := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, vecMulVec_mul, hAs.eq, hAx]
      ext i j; simp [Matrix.vecMulVec]; ring
    rw [hA1, Matrix.smul_mul, hvm, smul_smul]; norm_num
  let α2 : Fin 2 → ℝ := ![2, -1]
  have hprod_2 : (List.ofFn fun i : Fin (2 - 1) ↦
      A - α2 ⟨i.1 + 1, by omega⟩ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).prod =
      (∏ i : Fin (2 - 1), (2 - α2 ⟨i.1 + 1, by omega⟩)) • Matrix.vecMulVec x x := by
    rw [prod_list_fin_one rfl, prod_fin_one rfl]
    simpa [α2, show (2 : ℝ) - (-1) = 3 by norm_num] using hA1
  obtain ⟨hle, hsub⟩ := lemma_3_8_card_le_of_prod_eq hAs hAx (by omega : 2 ≤ 2) rfl hprod_2
  have hge := two_le_card_distinctMatrixEigenvalues hAs hAi
  have hcard : (distinctMatrixEigenvalues A).card = 2 := by omega
  have hnot : (-2 : ℝ) ∉ distinctMatrixEigenvalues A := fun hm ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hsub hm)
    fin_cases i <;> simp [α2] at hi; norm_num at hi
  exact ⟨hAs, hAi, hx_pos, hx_unit, hAx, heig0, hanti, hprod, by omega, hcard, hnot⟩

/-- Forward implication of the distinct-eigenvalue product characterization specialized to
`esMatrix G` for a connected graph on at least two vertices. -/
theorem lemma_3_9_forward {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {x : V → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_unit : x ⬝ᵥ x = 1)
    (hGx : esMatrix G *ᵥ x = esEigenvalues G ⟨0, Fintype.card_pos⟩ • x) :
    let ν₁ := esEigenvalues G ⟨0, Fintype.card_pos⟩
    let m := (distinctEsEigenvalues G).card
    2 ≤ m ∧ m ≤ Fintype.card V ∧
      ∃ ν : Fin m → ℝ, StrictAnti ν ∧
        ν ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two
          (by
            dsimp only [m]
            rw [← distinctMatrixEigenvalues_esMatrix G]
            exact two_le_card_distinctMatrixEigenvalues (isSymm_esMatrix G)
              (isIrreducible_esMatrix_of_connected hG))⟩ = ν₁ ∧
        Set.range ν = (distinctEsEigenvalues G : Set ℝ) ∧
        (List.ofFn fun i : Fin (m - 1) ↦
          esMatrix G - ν ⟨i.1 + 1, by omega⟩ • (1 : Matrix V V ℝ)).prod =
          (∏ i : Fin (m - 1), (ν₁ - ν ⟨i.1 + 1, by omega⟩)) • Matrix.vecMulVec x x := by
  intro ν₁ m
  have hGx' : esMatrix G *ᵥ x = (isHermitian_esMatrix G).eigenvalues₀ ⟨0, Fintype.card_pos⟩ • x :=
    by simpa only [← esEigenvalues_eq_eigenvalues₀ G] using hGx
  have hm2 : 2 ≤ m := by
    dsimp only [m]; rw [← distinctMatrixEigenvalues_esMatrix G]
    exact two_le_card_distinctMatrixEigenvalues (isSymm_esMatrix G)
      (isIrreducible_esMatrix_of_connected hG)
  have hm_le : m ≤ Fintype.card V := by
    dsimp only [m]; rw [distinctEsEigenvalues_def]; exact Finset.card_image_le.trans (by simp)
  obtain ⟨ν, hanti, hrange_fin⟩ := exists_strictAnti_enum (distinctEsEigenvalues G)
  obtain ⟨h0, hprod⟩ := lemma_3_8_forward_of_enum (isSymm_esMatrix G)
    (isIrreducible_esMatrix_of_connected hG) hx_pos hx_unit hGx' hm2 hanti
    (hrange_fin.trans (distinctMatrixEigenvalues_esMatrix G).symm)
  simp only [← esEigenvalues_eq_eigenvalues₀ G] at h0 hprod
  refine ⟨hm2, hm_le, ν, hanti, h0, ?_, hprod⟩
  rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, hrange_fin]

/-- Partial converse of the distinct-eigenvalue product identity for `esMatrix G`: the product
relation implies that every Euler-Sombor eigenvalue belongs to the chosen list and there are at
most `m` distinct eigenvalues. -/
theorem lemma_3_9_card_le_of_prod_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} {ν₁ : ℝ}
    (hGx : esMatrix G *ᵥ x = ν₁ • x) {m : ℕ} (hm : 2 ≤ m) {ν : Fin m → ℝ}
    (h0 : ν ⟨0, by omega⟩ = ν₁)
    (hprod :
      (List.ofFn fun i : Fin (m - 1) ↦
        esMatrix G - ν ⟨i.1 + 1, by omega⟩ • (1 : Matrix V V ℝ)).prod =
        (∏ i : Fin (m - 1), (ν₁ - ν ⟨i.1 + 1, by omega⟩)) • Matrix.vecMulVec x x) :
    (distinctEsEigenvalues G).card ≤ m ∧ distinctEsEigenvalues G ⊆ Finset.univ.image ν := by
  simpa only [distinctMatrixEigenvalues_esMatrix G] using
    lemma_3_8_card_le_of_prod_eq (isSymm_esMatrix G) hGx hm h0 hprod

/-- Exact two-eigenvalue product equivalence for `esMatrix G` of a connected graph on at least
two vertices. -/
theorem lemma_3_9_card_eq_two_iff {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {x : V → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_unit : x ⬝ᵥ x = 1)
    (hGx : esMatrix G *ᵥ x = esEigenvalues G ⟨0, Fintype.card_pos⟩ • x) :
    let ν₁ := esEigenvalues G ⟨0, Fintype.card_pos⟩
    (distinctEsEigenvalues G).card = 2 ↔
      ∃ ν₂ : ℝ, ν₂ < ν₁ ∧
        esMatrix G - ν₂ • (1 : Matrix V V ℝ) = (ν₁ - ν₂) • Matrix.vecMulVec x x := by
  have hGx' : esMatrix G *ᵥ x = (isHermitian_esMatrix G).eigenvalues₀ ⟨0, Fintype.card_pos⟩ • x :=
    by simpa only [← esEigenvalues_eq_eigenvalues₀ G] using hGx
  simpa only [← esEigenvalues_eq_eigenvalues₀ G, distinctMatrixEigenvalues_esMatrix G] using
    lemma_3_8_card_eq_two_iff (isSymm_esMatrix G) (isIrreducible_esMatrix_of_connected hG)
      hx_pos hx_unit hGx'

/-- Sharp repaired equivalence for the number of distinct Euler-Sombor eigenvalues of a connected
graph on at least two vertices. -/
theorem lemma_3_9_iff_repaired {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {x : V → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_unit : x ⬝ᵥ x = 1)
    (hGx : esMatrix G *ᵥ x = esEigenvalues G ⟨0, Fintype.card_pos⟩ • x)
    {m : ℕ} (hm : 2 ≤ m) :
    let ν₁ := esEigenvalues G ⟨0, Fintype.card_pos⟩
    (distinctEsEigenvalues G).card = m ↔
      ∃ ν : Fin m → ℝ, StrictAnti ν ∧ ν ⟨0, by omega⟩ = ν₁ ∧
        (∀ i, ν i ∈ distinctEsEigenvalues G) ∧
        (List.ofFn fun i : Fin (m - 1) ↦
          esMatrix G - ν ⟨i.1 + 1, by omega⟩ • (1 : Matrix V V ℝ)).prod =
          (∏ i : Fin (m - 1), (ν₁ - ν ⟨i.1 + 1, by omega⟩)) • Matrix.vecMulVec x x := by
  have hGx' : esMatrix G *ᵥ x = (isHermitian_esMatrix G).eigenvalues₀ ⟨0, Fintype.card_pos⟩ • x :=
    by simpa only [← esEigenvalues_eq_eigenvalues₀ G] using hGx
  simpa only [← esEigenvalues_eq_eigenvalues₀ G, distinctMatrixEigenvalues_esMatrix G] using
    lemma_3_8_iff_repaired (isSymm_esMatrix G) (isIrreducible_esMatrix_of_connected hG)
      hx_pos hx_unit hGx' hm

/-- Counterexample on `K_3` showing that without requiring every factor to belong to the
Euler-Sombor spectrum, the product identity holds for `m = 3` with
`ν = ![4 * √3, -2 * √3, -3 * √3]` even though `ES(K_3)` has only `2` distinct eigenvalues. -/
theorem counterexample_lemma_31_completeGraph_three :
    let G : SimpleGraph (Fin 3) := ⊤
    let x : Fin 3 → ℝ := fun _ ↦ 1 / Real.sqrt 3
    G.Connected ∧ (∀ i, 0 < x i) ∧ x ⬝ᵥ x = 1 ∧
      esMatrix G *ᵥ x = (4 * Real.sqrt 3) • x ∧
      esEigenvalues G ⟨0, Fintype.card_pos⟩ = 4 * Real.sqrt 3 ∧
      StrictAnti ![4 * Real.sqrt 3, -(2 * Real.sqrt 3), -(3 * Real.sqrt 3)] ∧
      (esMatrix G - (-(2 * Real.sqrt 3)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
        (esMatrix G - (-(3 * Real.sqrt 3)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
        ((4 * Real.sqrt 3 - -(2 * Real.sqrt 3)) *
          (4 * Real.sqrt 3 - -(3 * Real.sqrt 3))) • Matrix.vecMulVec x x ∧
      (distinctEsEigenvalues G).card ≠ 3 ∧
      (distinctEsEigenvalues G).card = 2 ∧
      -(3 * Real.sqrt 3) ∉ distinctEsEigenvalues G := by
  intro G x
  have hG : G.Connected := connected_top
  obtain ⟨_, _, hx_pos, hx_unit, hAx, _, _, _, _, _, _⟩ :=
    counterexample_lemma_30_completeGraph_three
  have hreg : G.IsRegularOfDegree 2 := by simpa using (IsRegularOfDegree.top (V := Fin 3))
  have hes : esMatrix G = (2 * Real.sqrt 3) • G.adjMatrix ℝ := by
    simpa using esMatrix_of_isRegularOfDegree hreg
  have hGx : esMatrix G *ᵥ x = (4 * Real.sqrt 3) • x := by
    rw [hes, Matrix.smul_mulVec, hAx, smul_smul]; congr 1; ring
  have hν₀ : esEigenvalues G ⟨0, Fintype.card_pos⟩ = 4 * Real.sqrt 3 := by
    rw [esEigenvalues_eq_eigenvalues₀]
    exact eigenvalues₀_zero_eq_of_pos_mulVec_eq_smul (isSymm_esMatrix G) (esMatrix_nonneg G)
      hx_pos hGx
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hanti : StrictAnti ![4 * Real.sqrt 3, -(2 * Real.sqrt 3), -(3 * Real.sqrt 3)] :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith [hs3]
  have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hxx : ∀ i j : Fin 3, (3 : ℝ) * (x i * x j) = 1 := fun _ _ ↦ by
    dsimp [x]; rw [one_div_mul_one_div, ← sq, hsqrt]; norm_num
  have hG1 : esMatrix G - (-(2 * Real.sqrt 3)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      (6 * Real.sqrt 3) • Matrix.vecMulVec x x := by
    ext i j
    simp only [hes, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec,
      Matrix.of_apply]
    have hmul : (6 * Real.sqrt 3) * (x i * x j) = 2 * Real.sqrt 3 := by
      calc (6 * Real.sqrt 3) * (x i * x j) = (2 * Real.sqrt 3) * ((3 : ℝ) * (x i * x j)) := by
            ring
        _ = 2 * Real.sqrt 3 := by rw [hxx i j, mul_one]
    rw [hmul]; fin_cases i <;> fin_cases j <;> simp [G]
  have hprod :
      (esMatrix G - (-(2 * Real.sqrt 3)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
        (esMatrix G - (-(3 * Real.sqrt 3)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
        ((4 * Real.sqrt 3 - -(2 * Real.sqrt 3)) *
          (4 * Real.sqrt 3 - -(3 * Real.sqrt 3))) • Matrix.vecMulVec x x := by
    have hvm : Matrix.vecMulVec x x *
        (esMatrix G - (-(3 * Real.sqrt 3)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
        (7 * Real.sqrt 3) • Matrix.vecMulVec x x := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, vecMulVec_mul,
        (isSymm_esMatrix G).eq, hGx]
      ext i j; simp [Matrix.vecMulVec]; ring
    rw [hG1, Matrix.smul_mul, hvm, smul_smul]; congr 1; ring
  let ν2 : Fin 2 → ℝ := ![4 * Real.sqrt 3, -(2 * Real.sqrt 3)]
  have hprod_2 : (List.ofFn fun i : Fin (2 - 1) ↦
      esMatrix G - ν2 ⟨i.1 + 1, by omega⟩ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).prod =
      (∏ i : Fin (2 - 1), (4 * Real.sqrt 3 - ν2 ⟨i.1 + 1, by omega⟩)) •
        Matrix.vecMulVec x x := by
    rw [prod_list_fin_one rfl, prod_fin_one rfl]
    rw [show 4 * Real.sqrt 3 - ν2 ⟨1, by omega⟩ = 6 * Real.sqrt 3 by simp [ν2]; ring]
    simpa [ν2] using hG1
  obtain ⟨hle, hsub⟩ := lemma_3_9_card_le_of_prod_eq hGx (by omega : 2 ≤ 2) rfl hprod_2
  have hge : 2 ≤ (distinctEsEigenvalues G).card := by
    rw [← distinctMatrixEigenvalues_esMatrix G]
    exact two_le_card_distinctMatrixEigenvalues (isSymm_esMatrix G)
      (isIrreducible_esMatrix_of_connected hG)
  have hcard : (distinctEsEigenvalues G).card = 2 := by omega
  have hnot : -(3 * Real.sqrt 3) ∉ distinctEsEigenvalues G := fun hm ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hsub hm)
    fin_cases i <;> simp [ν2] at hi; linarith [hs3]
  exact ⟨hG, hx_pos, hx_unit, hGx, hν₀, hanti, hprod, by omega, hcard, hnot⟩

end Papers.arxiv_2502_08304
