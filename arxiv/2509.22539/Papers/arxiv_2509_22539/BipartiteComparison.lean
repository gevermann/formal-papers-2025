module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idweep J. Gogoi, J. Buragohain, A. Bharali,
   E. Devi, "On Randić energy of a vertex", arXiv:2509.22539, https://arxiv.org/abs/2509.22539v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2509_22539.BipartiteCharpoly
public import Papers.arxiv_2509_22539.Coulson
public import Papers.arxiv_2509_22539.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Bipartite Quasi-Order Comparison for Randić Vertex Energy (Theorems 5.3–5.4)

This module formalizes the bipartite quasi-order and Theorems 5.3–5.4 of Idweep J. Gogoi,
J. Buragohain, A. Bharali, and E. Devi, *"On Randić energy of a vertex"* (`arXiv:2509.22539v1`),
Section 5 (lines 597–629):

1. **Bipartite quasi-order**: `charpolyEvenCoeff`, `matrixCharpolyQuasiLE`, and
   `randicQuasiLE` comparing the nonnegative alternating even-codimension coefficients
   $b_{2k} = (-1)^k a_{2k}$ of bipartite characteristic polynomials.
2. **Same-graph vertex comparison (Theorem 5.3)**: for a bipartite graph $G$ and vertices
   $v, w \in V(G)$, if $R(G)_{(w)} \succeq R(G)_{(v)}$ in the quasi-order, then
   $\mathcal{RE}_G(w) \le \mathcal{RE}_G(v)$, with equality if and only if the vertex-deleted
   principal submatrices $R(G)_{(w)}$ and $R(G)_{(v)}$ are cospectral (equivalently, have equal
   characteristic polynomials or equal sorted eigenvalue lists).
3. **Disjoint-union comparison (Theorem 5.4)**: for bipartite graphs $G_1, G_2$ with
   $v \in V(G_1)$ and $w \in V(G_2)$, if $R(G_1) \oplus R(G_2)_{(w)} \succeq R(G_1)_{(v)} \oplus
   R(G_2)$, then $\mathcal{RE}_{G_2}(w) \le \mathcal{RE}_{G_1}(v)$.
4. **Counterexamples to the induced-subgraph reading**: on the 4-vertex path $P_4$, the induced
   subgraphs $P_4 - 0 \cong P_3$ and $P_4 - 1 \cong K_1 \sqcup K_2$ have identical Randić
   characteristic polynomial $x^3 - x$ under recomputed subgraph degrees, whereas
   $\mathcal{RE}_{P_4}(0) = 2/3 < 5/6 = \mathcal{RE}_{P_4}(1)$, falsifying both Theorems 5.3
   and 5.4 if $G - v$ is interpreted as the induced subgraph's Randić matrix $R(G - v)$ rather
   than the vertex-deleted principal submatrix $R(G)_{(v)}$.

## Main declarations

- `charpolyEvenCoeff`, `charpolyEvenCoeff_def`, `matrixCharpolyQuasiLE`,
  `matrixCharpolyQuasiLE_def`, `randicQuasiLE`, `randicQuasiLE_def`.
- `isHermitian_charpoly_eq_iff_eigenvalues₀_list_eq`, `isSymm_randicVertexDeletedSubmatrix`.
- `randicVertexEnergy_le_of_matrixCharpolyQuasiLE`,
  `randicVertexEnergy_eq_iff_cospectral_of_matrixCharpolyQuasiLE` (Theorem 5.3).
- `randicVertexEnergy_sum_le_of_matrixCharpolyQuasiLE`,
  `randicVertexEnergy_le_of_disjointUnion_quasiLE` (Theorem 5.4).
- `pathFour_counterexample_thm53`, `pathFour_counterexample_thm54`.

## Source correspondence

Corresponds to `Randic_energy_of_a_vertex.tex`
(`arXiv:2509.22539v1`), Section 5, lines 597–629 (quasi-order definition, Theorem 5.3, and
Theorem 5.4).

## Formalization Notes

See `README.md#formalization-notes` regarding Theorems 5.3 and 5.4: consistently with
Theorem 5.2, the vertex-deleted objects compared in the quasi-order and cospectrality criterion
must be the vertex-deleted principal submatrices $R(G)_{(v)}$ rather than the Randić matrices
$R(G - v)$ of the induced subgraphs (witnessed on $P_4$ by `pathFour_counterexample_thm53` and
`pathFour_counterexample_thm54`).
-/

public section

open scoped Matrix Polynomial BigOperators Finset
open Filter MeasureTheory

namespace Papers.arxiv_2509_22539

/-! ### 1. Bipartite Quasi-Order and Characteristic Polynomial Coefficients -/

section QuasiOrder

/-- The nonnegative alternating even-codimension coefficient `(-1)^k * M.charpoly.coeff (n - 2k)`
of a matrix characteristic polynomial (`0` when `2 * k > Fintype.card ι`). -/
noncomputable def charpolyEvenCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (k : ℕ) : ℝ :=
  if 2 * k ≤ Fintype.card ι then
    (-1 : ℝ) ^ k * M.charpoly.coeff (Fintype.card ι - 2 * k)
  else 0

/-- Definitional expansion of `charpolyEvenCoeff`. -/
theorem charpolyEvenCoeff_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (k : ℕ) :
    charpolyEvenCoeff M k =
      if 2 * k ≤ Fintype.card ι then
        (-1 : ℝ) ^ k * M.charpoly.coeff (Fintype.card ι - 2 * k)
      else 0 := by rfl

/-- Evaluation of `charpolyEvenCoeff` when `2 * k ≤ Fintype.card ι`. -/
theorem charpolyEvenCoeff_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {k : ℕ} (hk : 2 * k ≤ Fintype.card ι) :
    charpolyEvenCoeff M k = (-1 : ℝ) ^ k * M.charpoly.coeff (Fintype.card ι - 2 * k) := by
  simp [charpolyEvenCoeff, hk]

/-- Evaluation of `charpolyEvenCoeff` when `Fintype.card ι < 2 * k`. -/
theorem charpolyEvenCoeff_of_gt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {k : ℕ} (hk : Fintype.card ι < 2 * k) :
    charpolyEvenCoeff M k = 0 := by
  simp [charpolyEvenCoeff, not_le_of_gt hk]

/-- The leading even coefficient `charpolyEvenCoeff M 0` equals `1`. -/
@[simp]
theorem charpolyEvenCoeff_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : charpolyEvenCoeff M 0 = 1 := by
  have hlead : M.charpoly.coeff (Fintype.card ι) = 1 := by
    rw [← Matrix.charpoly_natDegree_eq_dim M]
    exact (Matrix.charpoly_monic M).leadingCoeff
  rw [charpolyEvenCoeff_of_le M (Nat.zero_le _), pow_zero, one_mul, Nat.sub_zero, hlead]

/-- Reindexing a square matrix preserves `charpolyEvenCoeff`. -/
theorem charpolyEvenCoeff_reindex {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (e : ι₁ ≃ ι₂) (M : Matrix ι₁ ι₁ ℝ) (k : ℕ) :
    charpolyEvenCoeff (Matrix.reindex e e M) k = charpolyEvenCoeff M k := by
  simp only [charpolyEvenCoeff_def, Matrix.charpoly_reindex, Fintype.card_congr e]

/-- The bipartite quasi-order `M₁ ⪯ M₂` on square real matrices, defined by coefficientwise
inequality `charpolyEvenCoeff M₁ k ≤ charpolyEvenCoeff M₂ k` for all `k`. -/
def matrixCharpolyQuasiLE {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (M₁ : Matrix ι₁ ι₁ ℝ) (M₂ : Matrix ι₂ ι₂ ℝ) : Prop :=
  ∀ k : ℕ, charpolyEvenCoeff M₁ k ≤ charpolyEvenCoeff M₂ k

/-- Definitional expansion of `matrixCharpolyQuasiLE`. -/
theorem matrixCharpolyQuasiLE_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (M₁ : Matrix ι₁ ι₁ ℝ) (M₂ : Matrix ι₂ ι₂ ℝ) :
    matrixCharpolyQuasiLE M₁ M₂ =
      (∀ k : ℕ, charpolyEvenCoeff M₁ k ≤ charpolyEvenCoeff M₂ k) := by rfl

/-- Characterization of `matrixCharpolyQuasiLE`. -/
@[simp]
theorem matrixCharpolyQuasiLE_iff {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {M₁ : Matrix ι₁ ι₁ ℝ} {M₂ : Matrix ι₂ ι₂ ℝ} :
    matrixCharpolyQuasiLE M₁ M₂ ↔
      ∀ k : ℕ, charpolyEvenCoeff M₁ k ≤ charpolyEvenCoeff M₂ k := Iff.rfl

/-- The bipartite Randić quasi-order `G₁ ⪯ G₂` comparing `randicMatrix G₁` and `randicMatrix G₂`.
-/
def randicQuasiLE {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    Prop :=
  matrixCharpolyQuasiLE (randicMatrix G₁) (randicMatrix G₂)

/-- Definitional expansion of `randicQuasiLE`. -/
theorem randicQuasiLE_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    randicQuasiLE G₁ G₂ = matrixCharpolyQuasiLE (randicMatrix G₁) (randicMatrix G₂) := by rfl

private lemma isHermitian_charpoly_eq_prod_eigenvalues₀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    M.charpoly =
      ((List.ofFn hM.eigenvalues₀).map fun μ : ℝ ↦ Polynomial.X - Polynomial.C μ).prod := by
  rw [hM.charpoly_eq]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have h1 : (∏ i : ι, (Polynomial.X - Polynomial.C (hM.eigenvalues i))) =
      ∏ r : Fin (Fintype.card ι), (Polynomial.X - Polynomial.C (hM.eigenvalues₀ r)) :=
    Fintype.prod_bijective e.symm e.symm.bijective
      (fun i ↦ Polynomial.X - Polynomial.C (hM.eigenvalues i))
      (fun r ↦ Polynomial.X - Polynomial.C (hM.eigenvalues₀ r)) fun _ ↦ rfl
  rw [h1, ← List.prod_ofFn]
  simp [List.map_ofFn, Function.comp_def]

/-- Two real Hermitian matrices have equal characteristic polynomials if and only if their sorted
eigenvalue lists `List.ofFn hM.eigenvalues₀` are equal. -/
theorem isHermitian_charpoly_eq_iff_eigenvalues₀_list_eq {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {M₁ : Matrix ι₁ ι₁ ℝ} {M₂ : Matrix ι₂ ι₂ ℝ}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) :
    M₁.charpoly = M₂.charpoly ↔ List.ofFn hM₁.eigenvalues₀ = List.ofFn hM₂.eigenvalues₀ := by
  constructor
  · intro hcp
    rw [← hM₁.sort_roots_charpoly_eq_eigenvalues₀, ← hM₂.sort_roots_charpoly_eq_eigenvalues₀, hcp]
  · intro hlist
    rw [isHermitian_charpoly_eq_prod_eigenvalues₀ hM₁,
      isHermitian_charpoly_eq_prod_eigenvalues₀ hM₂, hlist]

end QuasiOrder

/-! ### 2. Same-Graph Bipartite Comparison (Theorem 5.3) -/

section Theorem53

/-- The vertex-deleted principal submatrix `randicVertexDeletedSubmatrix G v` is symmetric (hence
real Hermitian). -/
theorem isSymm_randicVertexDeletedSubmatrix {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (randicVertexDeletedSubmatrix G v).IsSymm := by
  rw [Matrix.IsSymm]
  ext i j
  simpa [Matrix.transpose_apply, randicVertexDeletedSubmatrix_apply] using
    congrFun (congrFun (isSymm_randicMatrix G).eq i.1) j.1

private lemma card_subtype_ne_eq {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {u : V // u ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype_compl (fun u : V ↦ u = v), Fintype.card_subtype_eq]

private lemma exists_bipartite_sign_randicVertexDeletedSubmatrix {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) (v : V) :
    ∃ s : {u : V // u ≠ v} → ℝ, (∀ u, s u ^ 2 = 1) ∧
      Matrix.diagonal s * randicVertexDeletedSubmatrix G v * Matrix.diagonal s =
        -randicVertexDeletedSubmatrix G v := by
  obtain ⟨s, hs, hSMS⟩ := exists_bipartite_sign_randicMatrix hbip
  refine ⟨fun u ↦ s u.1, fun u ↦ hs u.1, ?_⟩
  ext i j
  have hij := congrFun (congrFun hSMS i.1) j.1
  simpa only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.neg_apply,
    randicVertexDeletedSubmatrix_apply, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hij

private noncomputable def evalEvenSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (Fintype.card ι / 2 + 1), charpolyEvenCoeff M k * (x ^ (2 * k))⁻¹

private lemma evalEvenSum_pos_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hnn : ∀ k : ℕ, 0 ≤ charpolyEvenCoeff M k) (x : ℝ) :
    1 ≤ evalEvenSum M x := by
  have hmem : (0 : ℕ) ∈ Finset.range (Fintype.card ι / 2 + 1) :=
    Finset.mem_range.mpr (Nat.zero_lt_succ _)
  have h0 : charpolyEvenCoeff M 0 * (x ^ (2 * 0))⁻¹ = 1 := by
    rw [charpolyEvenCoeff_zero]
    simp
  rw [evalEvenSum, ← h0]
  refine Finset.single_le_sum (f := fun k : ℕ ↦ charpolyEvenCoeff M k * (x ^ (2 * k))⁻¹)
    (fun k _ ↦ mul_nonneg (hnn k)
      (inv_nonneg.mpr (by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) k)))
    hmem

private lemma charpolyEvenCoeff_nonneg_of_sign {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (s : ι → ℝ) (hs : ∀ i : ι, s i ^ 2 = 1)
    (hSMS : Matrix.diagonal s * M * Matrix.diagonal s = -M) (k : ℕ) :
    0 ≤ charpolyEvenCoeff M k := by
  by_cases hk : 2 * k ≤ Fintype.card ι
  · rw [charpolyEvenCoeff_of_le M hk]
    exact isSymm_signed_charpoly_coeff_even_nonneg hM s hs hSMS k hk
  · rw [charpolyEvenCoeff_of_gt M (Nat.lt_of_not_le hk)]

private lemma eval₂_charpoly_eq_evalEvenSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (s : ι → ℝ) (hs : ∀ i : ι, s i ^ 2 = 1)
    (hSMS : Matrix.diagonal s * M * Matrix.diagonal s = -M) {x : ℝ} (hx : x ≠ 0) :
    M.charpoly.eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) =
      (Complex.I * (x : ℂ)) ^ Fintype.card ι * (evalEvenSum M x : ℂ) := by
  rw [signed_charpoly_eval_I_mul s hs hSMS hx]
  congr 1
  simp only [evalEvenSum, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : 2 * k ≤ Fintype.card ι := by
    have := Finset.mem_range.mp hk
    omega
  rw [charpolyEvenCoeff_of_le M hle]
  push_cast
  rfl

private lemma re_coulson_integrand_eq_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) (v : V)
    {x : ℝ} (hx : x ≠ 0) :
    (1 - (Complex.I * (x : ℂ) *
      (randicPrincipalSubmatrixCharpoly G v).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) /
      (randicCharpoly G).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)))).re =
    1 - evalEvenSum (randicVertexDeletedSubmatrix G v) x / evalEvenSum (randicMatrix G) x := by
  obtain ⟨s, hs, hSMS⟩ := exists_bipartite_sign_randicMatrix hbip
  obtain ⟨sv, hsv, hSMSv⟩ := exists_bipartite_sign_randicVertexDeletedSubmatrix hbip v
  have hQ_pos : 1 ≤ evalEvenSum (randicMatrix G) x :=
    evalEvenSum_pos_of_nonneg
      (charpolyEvenCoeff_nonneg_of_sign (isSymm_randicMatrix G) s hs hSMS) x
  have hQ_ne : (evalEvenSum (randicMatrix G) x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith)
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hcard_sub : Fintype.card {u : V // u ≠ v} + 1 = Fintype.card V := by
    rw [card_subtype_ne_eq v]
    omega
  have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hz_ne : (Complex.I * (x : ℂ)) ^ Fintype.card {u : V // u ≠ v} ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero Complex.I_ne_zero hx_c)
  have heval_num :
      (randicPrincipalSubmatrixCharpoly G v).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) =
        (Complex.I * (x : ℂ)) ^ Fintype.card {u : V // u ≠ v} *
          (evalEvenSum (randicVertexDeletedSubmatrix G v) x : ℂ) := by
    rw [randicPrincipalSubmatrixCharpoly_def]
    exact eval₂_charpoly_eq_evalEvenSum sv hsv hSMSv hx
  have heval_den :
      (randicCharpoly G).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) =
        (Complex.I * (x : ℂ)) ^ Fintype.card V * (evalEvenSum (randicMatrix G) x : ℂ) := by
    rw [randicCharpoly_def]
    exact eval₂_charpoly_eq_evalEvenSum s hs hSMS hx
  have hratio :
      Complex.I * (x : ℂ) *
        (randicPrincipalSubmatrixCharpoly G v).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) /
        (randicCharpoly G).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) =
      ((evalEvenSum (randicVertexDeletedSubmatrix G v) x /
        evalEvenSum (randicMatrix G) x : ℝ) : ℂ) := by
    rw [heval_num, heval_den, ← hcard_sub, pow_add, pow_one]
    have hIx_ne : Complex.I * (x : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hx_c
    push_cast
    field_simp [hz_ne, hIx_ne, hQ_ne, hx_c]
  rw [hratio]
  change ((1 - evalEvenSum (randicVertexDeletedSubmatrix G v) x /
    evalEvenSum (randicMatrix G) x : ℝ) : ℂ).re = _
  simp

private lemma ae_ne_zero_real : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
  rw [ae_iff]
  simp

private lemma ae_le_coulson_integrand_of_quasiLE {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) {v w : V}
    (hle : matrixCharpolyQuasiLE
      (randicVertexDeletedSubmatrix G v) (randicVertexDeletedSubmatrix G w)) :
    (fun x : ℝ ↦
      (1 - (Complex.I * (x : ℂ) *
        (randicPrincipalSubmatrixCharpoly G w).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) /
        (randicCharpoly G).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)))).re) ≤ᵐ[volume]
    fun x : ℝ ↦
      (1 - (Complex.I * (x : ℂ) *
        (randicPrincipalSubmatrixCharpoly G v).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) /
        (randicCharpoly G).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)))).re := by
  obtain ⟨s, hs, hSMS⟩ := exists_bipartite_sign_randicMatrix hbip
  filter_upwards [ae_ne_zero_real] with x hx0
  rw [re_coulson_integrand_eq_of_isBipartite hbip w hx0,
    re_coulson_integrand_eq_of_isBipartite hbip v hx0]
  have hQ_pos : 0 < evalEvenSum (randicMatrix G) x := by
    have h1 := evalEvenSum_pos_of_nonneg
      (charpolyEvenCoeff_nonneg_of_sign (isSymm_randicMatrix G) s hs hSMS) x
    linarith
  have hP_le :
      evalEvenSum (randicVertexDeletedSubmatrix G v) x ≤
        evalEvenSum (randicVertexDeletedSubmatrix G w) x := by
    have hcard_eq : Fintype.card {u : V // u ≠ v} = Fintype.card {u : V // u ≠ w} := by
      rw [card_subtype_ne_eq v, card_subtype_ne_eq w]
    simp only [evalEvenSum, hcard_eq]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hle k) ?_
    rw [inv_nonneg, pow_mul]
    exact pow_nonneg (sq_nonneg x) k
  linarith [div_le_div_of_nonneg_right hP_le hQ_pos.le]

/-- **Bipartite quasi-order inequality**: Let `G` be a bipartite graph and `v, w : V` be vertices
such that the vertex-deleted principal submatrices satisfy
$R(G)_{(w)} \succeq R(G)_{(v)}$ (`matrixCharpolyQuasiLE`). Then
$\mathcal{RE}_G(w) \le \mathcal{RE}_G(v)$. -/
theorem randicVertexEnergy_le_of_matrixCharpolyQuasiLE {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) {v w : V}
    (hle : matrixCharpolyQuasiLE
      (randicVertexDeletedSubmatrix G v) (randicVertexDeletedSubmatrix G w)) :
    randicVertexEnergy G w ≤ randicVertexEnergy G v := by
  rw [randicVertexEnergy_eq_coulson_integral G w, randicVertexEnergy_eq_coulson_integral G v]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact integral_mono_ae (integrable_coulsonVertexIntegrand G w)
    (integrable_coulsonVertexIntegrand G v) (ae_le_coulson_integrand_of_quasiLE hbip hle)

/-- **Bipartite quasi-order equality characterization**: For a bipartite graph `G` and vertices
`v, w : V` satisfying $R(G)_{(w)} \succeq R(G)_{(v)}$, equality
$\mathcal{RE}_G(w) = \mathcal{RE}_G(v)$ holds if and only if $R(G)_{(w)}$ and $R(G)_{(v)}$
are cospectral (i.e. `randicPrincipalSubmatrixCharpoly G w = randicPrincipalSubmatrixCharpoly G v`,
equivalently equal sorted eigenvalue lists). -/
theorem randicVertexEnergy_eq_iff_cospectral_of_matrixCharpolyQuasiLE {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) {v w : V}
    (hle : matrixCharpolyQuasiLE
      (randicVertexDeletedSubmatrix G v) (randicVertexDeletedSubmatrix G w)) :
    randicVertexEnergy G w = randicVertexEnergy G v ↔
      randicPrincipalSubmatrixCharpoly G w = randicPrincipalSubmatrixCharpoly G v := by
  constructor
  · intro heq
    have hint_eq :
        (∫ x : ℝ,
          (1 - (Complex.I * (x : ℂ) *
            (randicPrincipalSubmatrixCharpoly G w).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) /
            (randicCharpoly G).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)))).re) =
        ∫ x : ℝ,
          (1 - (Complex.I * (x : ℂ) *
            (randicPrincipalSubmatrixCharpoly G v).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) /
            (randicCharpoly G).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)))).re := by
      rw [randicVertexEnergy_eq_coulson_integral G w,
        randicVertexEnergy_eq_coulson_integral G v] at heq
      exact mul_left_cancel₀ (one_div_ne_zero Real.pi_ne_zero) heq
    have hae_eq := (integral_eq_iff_of_ae_le (integrable_coulsonVertexIntegrand G w)
      (integrable_coulsonVertexIntegrand G v) (ae_le_coulson_integrand_of_quasiLE hbip hle)).mp
      hint_eq
    have hae_pt : ∀ᵐ x : ℝ ∂volume,
        x ≠ 0 ∧
          evalEvenSum (randicVertexDeletedSubmatrix G w) x =
            evalEvenSum (randicVertexDeletedSubmatrix G v) x := by
      obtain ⟨s, hs, hSMS⟩ := exists_bipartite_sign_randicMatrix hbip
      filter_upwards [ae_ne_zero_real, hae_eq] with x hx0 hfx
      refine ⟨hx0, ?_⟩
      rw [re_coulson_integrand_eq_of_isBipartite hbip w hx0,
        re_coulson_integrand_eq_of_isBipartite hbip v hx0] at hfx
      have hQ_pos : 0 < evalEvenSum (randicMatrix G) x := by
        have h1 := evalEvenSum_pos_of_nonneg
          (charpolyEvenCoeff_nonneg_of_sign (isSymm_randicMatrix G) s hs hSMS) x
        linarith
      have hdiv :
          evalEvenSum (randicVertexDeletedSubmatrix G w) x / evalEvenSum (randicMatrix G) x =
            evalEvenSum (randicVertexDeletedSubmatrix G v) x / evalEvenSum (randicMatrix G) x := by
        linarith
      exact div_left_inj₀ hQ_pos.ne' |>.mp hdiv
    obtain ⟨x₀, hx₀_ne, hx₀_eq⟩ := hae_pt.exists
    have hcard_eq : Fintype.card {u : V // u ≠ v} = Fintype.card {u : V // u ≠ w} := by
      rw [card_subtype_ne_eq v, card_subtype_ne_eq w]
    have hdiff_sum :
        ∑ k ∈ Finset.range (Fintype.card {u : V // u ≠ w} / 2 + 1),
          (charpolyEvenCoeff (randicVertexDeletedSubmatrix G w) k -
            charpolyEvenCoeff (randicVertexDeletedSubmatrix G v) k) *
            (x₀ ^ (2 * k))⁻¹ = 0 := by
      have hx₀' :
          evalEvenSum (randicVertexDeletedSubmatrix G w) x₀ -
            evalEvenSum (randicVertexDeletedSubmatrix G v) x₀ = 0 := sub_eq_zero.mpr hx₀_eq
      simp only [evalEvenSum, hcard_eq, ← Finset.sum_sub_distrib, ← sub_mul] at hx₀'
      exact hx₀'
    have hterm_eq :
        ∀ k ∈ Finset.range (Fintype.card {u : V // u ≠ w} / 2 + 1),
          charpolyEvenCoeff (randicVertexDeletedSubmatrix G w) k =
            charpolyEvenCoeff (randicVertexDeletedSubmatrix G v) k := by
      have hnn :
          ∀ k ∈ Finset.range (Fintype.card {u : V // u ≠ w} / 2 + 1),
            0 ≤ (charpolyEvenCoeff (randicVertexDeletedSubmatrix G w) k -
              charpolyEvenCoeff (randicVertexDeletedSubmatrix G v) k) *
              (x₀ ^ (2 * k))⁻¹ := fun k _ ↦ by
        refine mul_nonneg (sub_nonneg.mpr (hle k)) ?_
        rw [inv_nonneg, pow_mul]
        exact pow_nonneg (sq_nonneg x₀) k
      intro k hk
      have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff_sum k hk
      have hpow_ne : (x₀ ^ (2 * k))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hx₀_ne)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hk0).resolve_right hpow_ne)
    obtain ⟨sw, hsw, hSMSw⟩ := exists_bipartite_sign_randicVertexDeletedSubmatrix hbip w
    obtain ⟨sv, hsv, hSMSv⟩ := exists_bipartite_sign_randicVertexDeletedSubmatrix hbip v
    rw [randicPrincipalSubmatrixCharpoly_def, randicPrincipalSubmatrixCharpoly_def]
    ext d
    have hdegw :
        (randicVertexDeletedSubmatrix G w).charpoly.natDegree = Fintype.card {u : V // u ≠ w} :=
      Matrix.charpoly_natDegree_eq_dim _
    have hdegv :
        (randicVertexDeletedSubmatrix G v).charpoly.natDegree = Fintype.card {u : V // u ≠ v} :=
      Matrix.charpoly_natDegree_eq_dim _
    by_cases hd : d ≤ Fintype.card {u : V // u ≠ w}
    · set r : ℕ := Fintype.card {u : V // u ≠ w} - d with hr
      have hr_le : r ≤ Fintype.card {u : V // u ≠ w} := Nat.sub_le _ _
      have hd_eq_w : d = Fintype.card {u : V // u ≠ w} - r := (Nat.sub_sub_self hd).symm
      rcases Nat.even_or_odd r with ⟨k, hk2⟩ | hodd
      · have hr2 : r = 2 * k := by omega
        have hk_mem : k ∈ Finset.range (Fintype.card {u : V // u ≠ w} / 2 + 1) :=
          Finset.mem_range.mpr (by omega)
        have hev := hterm_eq k hk_mem
        rw [charpolyEvenCoeff_of_le _ (by omega), charpolyEvenCoeff_of_le _ (by omega),
          hcard_eq] at hev
        have hsub_eq : Fintype.card {u : V // u ≠ w} - r =
            Fintype.card {u : V // u ≠ w} - 2 * k := by omega
        rw [hd_eq_w, hsub_eq]
        have hm1 : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
        exact mul_left_cancel₀ hm1 hev
      · rw [hd_eq_w,
          signed_charpoly_coeff_odd_eq_zero sw hsw hSMSw hodd hr_le,
          ← hcard_eq,
          signed_charpoly_coeff_odd_eq_zero sv hsv hSMSv hodd (by omega)]
    · have hgt : Fintype.card {u : V // u ≠ w} < d := Nat.lt_of_not_le hd
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega :
          (randicVertexDeletedSubmatrix G w).charpoly.natDegree < d),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega :
          (randicVertexDeletedSubmatrix G v).charpoly.natDegree < d)]
  · intro heq
    rw [randicVertexEnergy_eq_coulson_integral G w, randicVertexEnergy_eq_coulson_integral G v, heq]

/-- **Cospectral eigenvalue-list formulation**: For a bipartite graph `G` and vertices `v, w : V`
satisfying $R(G)_{(w)} \succeq R(G)_{(v)}$, equality $\mathcal{RE}_G(w) = \mathcal{RE}_G(v)$ holds
if and only if the vertex-deleted principal submatrices $R(G)_{(w)}$ and $R(G)_{(v)}$ have
identical sorted eigenvalue lists. -/
theorem randicVertexEnergy_eq_iff_eigenvalues₀_list_eq_of_matrixCharpolyQuasiLE {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite)
    {v w : V}
    (hle : matrixCharpolyQuasiLE
      (randicVertexDeletedSubmatrix G v) (randicVertexDeletedSubmatrix G w)) :
    randicVertexEnergy G w = randicVertexEnergy G v ↔
      List.ofFn (Matrix.IsHermitian.eigenvalues₀ (isSymm_randicVertexDeletedSubmatrix G w)) =
        List.ofFn (Matrix.IsHermitian.eigenvalues₀ (isSymm_randicVertexDeletedSubmatrix G v)) := by
  rw [randicVertexEnergy_eq_iff_cospectral_of_matrixCharpolyQuasiLE hbip hle,
    randicPrincipalSubmatrixCharpoly_def, randicPrincipalSubmatrixCharpoly_def,
    isHermitian_charpoly_eq_iff_eigenvalues₀_list_eq
      (isSymm_randicVertexDeletedSubmatrix G w) (isSymm_randicVertexDeletedSubmatrix G v)]

end Theorem53

/-! ### 3. Disjoint-Union Comparison (Theorem 5.4) -/

section Theorem54

private lemma isBipartite_sum {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.IsBipartite) (h₂ : G₂.IsBipartite) : (G₁ ⊕g G₂).IsBipartite := by
  obtain ⟨s₁, t₁, hst₁⟩ := h₁.exists_isBipartiteWith
  obtain ⟨s₂, t₂, hst₂⟩ := h₂.exists_isBipartiteWith
  refine SimpleGraph.IsBipartiteWith.isBipartite
    (s := Sum.inl '' s₁ ∪ Sum.inr '' s₂) (t := Sum.inl '' t₁ ∪ Sum.inr '' t₂) ⟨?_, ?_⟩
  · refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩
    · refine Set.disjoint_union_right.mpr ⟨?_, ?_⟩
      · exact Set.disjoint_image_of_injective Sum.inl_injective hst₁.disjoint
      · exact Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm)
    · refine Set.disjoint_union_right.mpr ⟨?_, ?_⟩
      · exact Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ Sum.inr_ne_inl (h1.trans h2.symm)
      · exact Set.disjoint_image_of_injective Sum.inr_injective hst₂.disjoint
  · intro u v hadj
    rcases u with u₁ | u₂ <;> rcases v with v₁ | v₂
    · have hadj₁ : G₁.Adj u₁ v₁ := (SimpleGraph.sum_adj_inl (H := G₂)).mp hadj
      rcases hst₁.mem_of_adj hadj₁ with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨Or.inl ⟨u₁, hu, rfl⟩, Or.inl ⟨v₁, hv, rfl⟩⟩
      · exact Or.inr ⟨Or.inl ⟨u₁, hu, rfl⟩, Or.inl ⟨v₁, hv, rfl⟩⟩
    · exact False.elim (SimpleGraph.not_adj_sum_inl_inr u₁ v₂ hadj)
    · exact False.elim (SimpleGraph.not_adj_sum_inl_inr v₁ u₂ hadj.symm)
    · have hadj₂ : G₂.Adj u₂ v₂ := (SimpleGraph.sum_adj_inr (G := G₁)).mp hadj
      rcases hst₂.mem_of_adj hadj₂ with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨Or.inr ⟨u₂, hu, rfl⟩, Or.inr ⟨v₂, hv, rfl⟩⟩
      · exact Or.inr ⟨Or.inr ⟨u₂, hu, rfl⟩, Or.inr ⟨v₂, hv, rfl⟩⟩

private lemma degree_sum_inl' {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel (G₁ ⊕g G₂).Adj]
    (v : V₁) : (G₁ ⊕g G₂).degree (.inl v) = G₁.degree v := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl u => ⟨u, (SimpleGraph.sum_adj_inl (H := G₂)).mp hx⟩
        | .inr w => False.elim (SimpleGraph.not_adj_sum_inl_inr (G := G₁) (H := G₂) v w hx)
      invFun := fun ⟨u, hu⟩ ↦ ⟨.inl u, (SimpleGraph.sum_adj_inl (H := G₂)).mpr hu⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with
        | inl _ => rfl
        | inr w => exact False.elim (SimpleGraph.not_adj_sum_inl_inr (G := G₁) (H := G₂) v w hx)
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma degree_sum_inr' {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    [DecidableRel (G₁ ⊕g G₂).Adj] (w : V₂) :
    (G₁ ⊕g G₂).degree (.inr w) = G₂.degree w := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl v => False.elim (SimpleGraph.not_adj_sum_inl_inr (G := G₁) (H := G₂) v w hx.symm)
        | .inr z => ⟨z, (SimpleGraph.sum_adj_inr (G := G₁)).mp hx⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨.inr z, (SimpleGraph.sum_adj_inr (G := G₁)).mpr hz⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with
        | inl v =>
          exact False.elim (SimpleGraph.not_adj_sum_inl_inr (G := G₁) (H := G₂) v w hx.symm)
        | inr _ => rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma randicMatrix_sum_eq_fromBlocks' {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (G₁ ⊕g G₂).Adj] :
    randicMatrix (G₁ ⊕g G₂) = Matrix.fromBlocks (randicMatrix G₁) 0 0 (randicMatrix G₂) := by
  ext x y
  rcases x with u | u <;> rcases y with v | v
  · simp [randicMatrix_apply, degree_sum_inl']
  · simp [randicMatrix_apply]
  · simp [randicMatrix_apply]
  · simp [randicMatrix_apply, degree_sum_inr']

private def sumNeInrEquiv {V₁ V₂ : Type*} (w : V₂) :
    {x : V₁ ⊕ V₂ // x ≠ .inr w} ≃ V₁ ⊕ {y : V₂ // y ≠ w} where
  toFun x := match x.1, x.2 with
    | .inl v, _ => .inl v
    | .inr y, h => .inr ⟨y, fun hy ↦ h (congrArg Sum.inr hy)⟩
  invFun z := match z with
    | .inl v => ⟨.inl v, Sum.inl_ne_inr⟩
    | .inr y => ⟨.inr y.1, fun h ↦ y.2 (Sum.inr.inj h)⟩
  left_inv x := by
    rcases x with ⟨v | y, h⟩ <;> rfl
  right_inv z := by
    rcases z with v | ⟨y, hy⟩ <;> rfl

private def sumNeInlEquiv {V₁ V₂ : Type*} (v : V₁) :
    {x : V₁ ⊕ V₂ // x ≠ .inl v} ≃ {u : V₁ // u ≠ v} ⊕ V₂ where
  toFun x := match x.1, x.2 with
    | .inl u, h => .inl ⟨u, fun hu ↦ h (congrArg Sum.inl hu)⟩
    | .inr y, _ => .inr y
  invFun z := match z with
    | .inl u => ⟨.inl u.1, fun h ↦ u.2 (Sum.inl.inj h)⟩
    | .inr y => ⟨.inr y, Sum.inr_ne_inl⟩
  left_inv x := by
    rcases x with ⟨u | y, h⟩ <;> rfl
  right_inv z := by
    rcases z with ⟨u, hu⟩ | y <;> rfl

private lemma reindex_randicVertexDeletedSubmatrix_sum_inr {V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] [DecidableRel (G₁ ⊕g G₂).Adj] (w : V₂) :
    Matrix.reindex (sumNeInrEquiv w) (sumNeInrEquiv w)
        (randicVertexDeletedSubmatrix (G₁ ⊕g G₂) (.inr w)) =
      Matrix.fromBlocks (randicMatrix G₁) 0 0 (randicVertexDeletedSubmatrix G₂ w) := by
  ext x y
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, randicVertexDeletedSubmatrix_apply,
    randicMatrix_sum_eq_fromBlocks']
  rcases x with v₁ | ⟨y₁, hy₁⟩ <;> rcases y with v₂ | ⟨y₂, hy₂⟩ <;>
    simp [sumNeInrEquiv, randicVertexDeletedSubmatrix_apply]

private lemma reindex_randicVertexDeletedSubmatrix_sum_inl {V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] [DecidableRel (G₁ ⊕g G₂).Adj] (v : V₁) :
    Matrix.reindex (sumNeInlEquiv v) (sumNeInlEquiv v)
        (randicVertexDeletedSubmatrix (G₁ ⊕g G₂) (.inl v)) =
      Matrix.fromBlocks (randicVertexDeletedSubmatrix G₁ v) 0 0 (randicMatrix G₂) := by
  ext x y
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, randicVertexDeletedSubmatrix_apply,
    randicMatrix_sum_eq_fromBlocks']
  rcases x with ⟨u₁, hu₁⟩ | y₁ <;> rcases y with ⟨u₂, hu₂⟩ | y₂ <;>
    simp [sumNeInlEquiv, randicVertexDeletedSubmatrix_apply]

/-- Factoring the principal-submatrix characteristic polynomial of a disjoint union `G₁ ⊕g G₂`
at `.inr w`: $\psi_R((G_1 \oplus G_2)_{(w)}) = \psi_R(G_1) \psi_R((G_2)_{(w)})$. -/
theorem randicPrincipalSubmatrixCharpoly_sum_inr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁ ⊕g G₂).Adj] (w : V₂) :
    randicPrincipalSubmatrixCharpoly (G₁ ⊕g G₂) (.inr w) =
      randicCharpoly G₁ * randicPrincipalSubmatrixCharpoly G₂ w := by
  rw [randicPrincipalSubmatrixCharpoly_def, randicCharpoly_def,
    randicPrincipalSubmatrixCharpoly_def, ← Matrix.charpoly_reindex (sumNeInrEquiv w),
    reindex_randicVertexDeletedSubmatrix_sum_inr, Matrix.charpoly_fromBlocks_zero₁₂]

/-- Factoring the principal-submatrix characteristic polynomial of a disjoint union `G₁ ⊕g G₂`
at `.inl v`: $\psi_R((G_1 \oplus G_2)_{(v)}) = \psi_R((G_1)_{(v)}) \psi_R(G_2)$. -/
theorem randicPrincipalSubmatrixCharpoly_sum_inl {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁ ⊕g G₂).Adj] (v : V₁) :
    randicPrincipalSubmatrixCharpoly (G₁ ⊕g G₂) (.inl v) =
      randicPrincipalSubmatrixCharpoly G₁ v * randicCharpoly G₂ := by
  rw [randicPrincipalSubmatrixCharpoly_def, randicCharpoly_def,
    randicPrincipalSubmatrixCharpoly_def, ← Matrix.charpoly_reindex (sumNeInlEquiv v),
    reindex_randicVertexDeletedSubmatrix_sum_inl, Matrix.charpoly_fromBlocks_zero₁₂]

/-- **Principal-submatrix disjoint-union comparison**: Let `G₁` and `G₂` be bipartite graphs with
`v : V₁` and `w : V₂`. If the vertex-deleted principal submatrix blocks satisfy
$R(G_1) \oplus R(G_2)_{(w)} \succeq R(G_1)_{(v)} \oplus R(G_2)$, then
$\mathcal{RE}_{G_2}(w) \le \mathcal{RE}_{G_1}(v)$. -/
theorem randicVertexEnergy_le_of_disjointUnion_quasiLE {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hbip₁ : G₁.IsBipartite) (hbip₂ : G₂.IsBipartite) {v : V₁} {w : V₂}
    (hle : matrixCharpolyQuasiLE
      (Matrix.fromBlocks (randicVertexDeletedSubmatrix G₁ v) 0 0 (randicMatrix G₂))
      (Matrix.fromBlocks (randicMatrix G₁) 0 0 (randicVertexDeletedSubmatrix G₂ w))) :
    randicVertexEnergy G₂ w ≤ randicVertexEnergy G₁ v := by
  classical
  have hle_sum :
      matrixCharpolyQuasiLE
        (randicVertexDeletedSubmatrix (G₁ ⊕g G₂) (.inl v))
        (randicVertexDeletedSubmatrix (G₁ ⊕g G₂) (.inr w)) := by
    intro k
    have hL := hle k
    rw [← reindex_randicVertexDeletedSubmatrix_sum_inl G₁ G₂ v,
      ← reindex_randicVertexDeletedSubmatrix_sum_inr G₁ G₂ w,
      charpolyEvenCoeff_reindex, charpolyEvenCoeff_reindex] at hL
    exact hL
  have hmain :=
    randicVertexEnergy_le_of_matrixCharpolyQuasiLE (isBipartite_sum hbip₁ hbip₂) hle_sum
  rwa [randicVertexEnergy_sum_inr, randicVertexEnergy_sum_inl] at hmain

/-- **Direct `(G₁ ⊕g G₂)` disjoint-union comparison**: Under the quasi-order comparison on
`randicVertexDeletedSubmatrix (G₁ ⊕g G₂)`, $\mathcal{RE}_{G_2}(w) \le \mathcal{RE}_{G_1}(v)$. -/
theorem randicVertexEnergy_sum_le_of_matrixCharpolyQuasiLE {V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁ ⊕g G₂).Adj]
    (hbip₁ : G₁.IsBipartite) (hbip₂ : G₂.IsBipartite) {v : V₁} {w : V₂}
    (hle : matrixCharpolyQuasiLE
      (randicVertexDeletedSubmatrix (G₁ ⊕g G₂) (.inl v))
      (randicVertexDeletedSubmatrix (G₁ ⊕g G₂) (.inr w))) :
    randicVertexEnergy G₂ w ≤ randicVertexEnergy G₁ v := by
  have hmain :=
    randicVertexEnergy_le_of_matrixCharpolyQuasiLE (isBipartite_sum hbip₁ hbip₂) hle
  rwa [randicVertexEnergy_sum_inr, randicVertexEnergy_sum_inl] at hmain

end Theorem54

/-! ### 4. Counterexamples on $P_4$ to the Induced-Subgraph Reading of Theorems 5.3–5.4 -/

section PathFourCounterexamples

private lemma pathFour_isBipartite : (SimpleGraph.pathGraph 4).IsBipartite := by
  refine SimpleGraph.IsBipartiteWith.isBipartite
    (s := {i : Fin 4 | i.val % 2 = 0}) (t := {i : Fin 4 | i.val % 2 = 1}) ⟨?_, ?_⟩
  · refine Set.disjoint_left.mpr fun i hi1 hi2 ↦ ?_
    simp only [Set.mem_ofPred_eq] at hi1 hi2
    omega
  · intro u v hadj
    rw [SimpleGraph.pathGraph_adj] at hadj
    fin_cases u <;> fin_cases v <;> simp_all

private lemma pathFour_degrees :
    (SimpleGraph.pathGraph 4).degree 0 = 1 ∧
      (SimpleGraph.pathGraph 4).degree 1 = 2 ∧
      (SimpleGraph.pathGraph 4).degree 2 = 2 ∧
      (SimpleGraph.pathGraph 4).degree 3 = 1 := by
  decide

private noncomputable def p4R0 (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, 1 | 1, 0 | 2, 3 | 3, 2 => a
  | 1, 2 | 2, 1 => 1 / 2
  | _, _ => 0

private noncomputable def p4R2 (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, 0 | 3, 3 => 1 / 2
  | 1, 1 | 2, 2 => 3 / 4
  | 0, 2 | 2, 0 | 1, 3 | 3, 1 => a / 2
  | _, _ => 0

private lemma p4R0_sq {a : ℝ} (ha : a ^ 2 = 1 / 2) : p4R0 a ^ 2 = p4R2 a := by
  ext i j
  simp only [sq, Matrix.mul_apply, Fin.sum_univ_four, p4R0, p4R2, Matrix.of_apply]
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;> simp <;> nlinarith [ha]

private lemma p4R2_ann {a : ℝ} (ha : a ^ 2 = 1 / 2) :
    (4 : ℝ) • p4R2 a ^ 2 - (5 : ℝ) • p4R2 a + 1 = 0 := by
  ext i j
  simp only [sq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.mul_apply, smul_eq_mul, Fin.sum_univ_four, p4R2, Matrix.of_apply, Matrix.zero_apply]
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;> simp [Fin.ext_iff] <;> nlinarith [ha]

private lemma pathFour_vertex_energies :
    randicVertexEnergy (SimpleGraph.pathGraph 4) 0 = 2 / 3 ∧
      randicVertexEnergy (SimpleGraph.pathGraph 4) 1 = 5 / 6 := by
  classical
  let P4 : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4
  rcases pathFour_degrees with ⟨hd0, hd1, hd2, hd3⟩
  let a : ℝ := 1 / Real.sqrt 2
  have ha_sq : a ^ 2 = 1 / 2 := by simp [a, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hR : randicMatrix P4 = p4R0 a := by
    ext i j
    rw [randicMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp [P4, p4R0, SimpleGraph.pathGraph_adj, hd0, hd1, hd2, hd3] <;>
      simp [a, SimpleGraph.randicWeight_def]
  have hR2 : (randicMatrix P4) ^ 2 = p4R2 a := by rw [hR, p4R0_sq ha_sq]
  have hR4 : (4 : ℝ) • (randicMatrix P4) ^ 4 - (5 : ℝ) • (randicMatrix P4) ^ 2 + 1 = 0 := by
    rw [show (randicMatrix P4) ^ 4 = ((randicMatrix P4) ^ 2) ^ 2 by rw [← pow_mul], hR2]
    exact p4R2_ann ha_sq
  let p : ℝ[X] := Polynomial.C 4 * Polynomial.X ^ 4 - Polynomial.C 5 * Polynomial.X ^ 2 + 1
  have hp_ann : Polynomial.aeval (randicMatrix P4) p = 0 := by
    simp only [p, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      map_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact hR4
  let s : Finset ℝ := {1, -1, 1 / 2, -1 / 2}
  let q : ℝ[X] := Polynomial.C (2 / 3 : ℝ) * Polynomial.X ^ 2 + Polynomial.C (1 / 3 : ℝ)
  have hH := isHermitian_randicMatrix P4
  have hspec : spectrum ℝ (randicMatrix P4) ⊆ (s : Set ℝ) := by
    intro μ hμ
    rw [hH.spectrum_real_eq_range_eigenvalues] at hμ
    obtain ⟨u, rfl⟩ := hμ
    have hmul := hH.mulVec_eigenvectorBasis u
    have hpow : ∀ k : ℕ, (randicMatrix P4) ^ k *ᵥ (hH.eigenvectorBasis u).ofLp =
        (hH.eigenvalues u ^ k) • (hH.eigenvectorBasis u).ofLp := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hmul, smul_smul, ← pow_succ]
    have haeval : ∀ r : ℝ[X], Polynomial.aeval (randicMatrix P4) r *ᵥ (hH.eigenvectorBasis u).ofLp =
        (r.eval (hH.eigenvalues u)) • (hH.eigenvectorBasis u).ofLp := by
      intro r
      induction r using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add, Polynomial.eval_add, Matrix.add_mulVec, add_smul, hp₁, hp₂]
      | monomial k c =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          Matrix.one_mul, Matrix.smul_mulVec, hpow k, smul_smul, Polynomial.eval_monomial]
    have hp0 := haeval p
    rw [hp_ann, Matrix.zero_mulVec] at hp0
    have hev : p.eval (hH.eigenvalues u) = 0 := by
      by_contra hne
      have h0 := congrArg ((p.eval (hH.eigenvalues u))⁻¹ • ·) hp0.symm
      rw [smul_zero, smul_smul, inv_mul_cancel₀ hne, one_smul] at h0
      have hb0 : hH.eigenvectorBasis u = 0 := WithLp.ofLp_injective (p := 2) h0
      have hnorm := hH.eigenvectorBasis.norm_eq_one u
      simp [hb0] at hnorm
    simp only [p, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hev
    have hfac : (hH.eigenvalues u - 1) * (hH.eigenvalues u + 1) *
        (2 * hH.eigenvalues u - 1) * (2 * hH.eigenvalues u + 1) = 0 := by linarith
    simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rcases mul_eq_zero.mp hfac with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · left; linarith
        · right; left; linarith
      · right; right; left; linarith
    · right; right; right; linarith
  have habs : absRandicMatrix P4 = Polynomial.aeval (randicMatrix P4) q := by
    rw [absRandicMatrix_def, ← cfc_polynomial q (randicMatrix P4) hH.isSelfAdjoint]
    refine cfc_congr fun x hx ↦ ?_
    have hmem := hspec hx
    simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> norm_num [q]
  have hR2_00 : ((randicMatrix P4) ^ 2) 0 0 = 1 / 2 := by rw [hR2]; simp [p4R2]
  have hR2_11 : ((randicMatrix P4) ^ 2) 1 1 = 3 / 4 := by rw [hR2]; simp [p4R2]
  constructor
  · rw [randicVertexEnergy_def, habs]
    simp only [q, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, ↓reduceIte, smul_eq_mul, hR2_00]
    norm_num
  · rw [randicVertexEnergy_def, habs]
    simp only [q, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, ↓reduceIte, smul_eq_mul, hR2_11]
    norm_num

private lemma pathFour_induce_zero_charpoly :
    randicCharpoly ((SimpleGraph.pathGraph 4).induce {u : Fin 4 | u ≠ 0}) =
      Polynomial.X ^ 3 - Polynomial.X := by
  classical
  let P4 : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4
  let H0 := P4.induce {u : Fin 4 | u ≠ 0}
  let e : Fin 3 ≃ {u : Fin 4 | u ≠ 0} :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun u ↦ ⟨u.1.val - 1, by have := u.2; omega⟩
      left_inv := fun i ↦ by ext; simp
      right_inv := fun ⟨u, hu⟩ ↦ by
        ext; simp; have : u.val ≠ 0 := fun h0 ↦ hu (Fin.ext h0); omega }
  have hd1 : H0.degree ⟨1, by decide⟩ = 1 := by decide
  have hd2 : H0.degree ⟨2, by decide⟩ = 2 := by decide
  have hd3 : H0.degree ⟨3, by decide⟩ = 1 := by decide
  let b : ℝ := 1 / Real.sqrt 2
  have hb_sq : b ^ 2 = 1 / 2 := by simp [b, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 1 | 1, 0 | 1, 2 | 2, 1 => b
      | _, _ => 0
  have hM : Matrix.reindex e.symm e.symm (randicMatrix H0) = M := by
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, randicMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp [e, M, H0, P4, SimpleGraph.pathGraph_adj, hd1, hd2, hd3] <;>
      simp [b, SimpleGraph.randicWeight_def]
  rw [randicCharpoly_def, ← Matrix.charpoly_reindex e.symm, hM, Matrix.charpoly]
  have hdet1 :
      M.charmatrix.det = Polynomial.X ^ 3 - 2 * Polynomial.C b ^ 2 * Polynomial.X := by
    rw [Matrix.det_fin_three]
    simp [M]
    ring
  have hbC : Polynomial.C b ^ 2 = Polynomial.C (1 / 2 : ℝ) := by
    rw [← Polynomial.C_pow, hb_sq]
  rw [hdet1, hbC, ← Polynomial.C_ofNat 2, ← Polynomial.C_mul]
  norm_num

private lemma pathFour_induce_one_charpoly :
    randicCharpoly ((SimpleGraph.pathGraph 4).induce {u : Fin 4 | u ≠ 1}) =
      Polynomial.X ^ 3 - Polynomial.X := by
  classical
  let P4 : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4
  let H1 := P4.induce {u : Fin 4 | u ≠ 1}
  let e : Fin 3 ≃ {u : Fin 4 | u ≠ 1} :=
    { toFun := fun i ↦
        if i = 0 then ⟨0, by decide⟩
        else if i = 1 then ⟨2, by decide⟩
        else ⟨3, by decide⟩
      invFun := fun u ↦ if u.1 = 0 then 0 else if u.1 = 2 then 1 else 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨u, hu⟩ ↦ by fin_cases u <;> simp at hu ⊢ }
  have hd2 : H1.degree ⟨2, by decide⟩ = 1 := by decide
  have hd3 : H1.degree ⟨3, by decide⟩ = 1 := by decide
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      match i.val, j.val with
      | 1, 2 | 2, 1 => 1
      | _, _ => 0
  have hM : Matrix.reindex e.symm e.symm (randicMatrix H1) = M := by
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, randicMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp [e, M, H1, P4, SimpleGraph.pathGraph_adj, hd2, hd3, SimpleGraph.randicWeight_def]
  rw [randicCharpoly_def, ← Matrix.charpoly_reindex e.symm, hM, Matrix.charpoly,
    Matrix.det_fin_three]
  simp [M]
  ring

/-- **Counterexample to the induced-subgraph reading of same-graph comparison on $P_4$**:
the induced vertex-deleted subgraphs $P_4 - 0 \cong P_3$ and $P_4 - 1 \cong K_1 \sqcup K_2$ are
both bipartite and have identical induced-subgraph Randić characteristic polynomial
$x^3 - x$ (hence are cospectral and satisfy $R(P_4 - 1) \succeq R(P_4 - 0)$), yet
$\mathcal{RE}_{P_4}(0) = 2/3 < 5/6 = \mathcal{RE}_{P_4}(1)$, falsifying both
$\mathcal{RE}_{P_4}(1) \le \mathcal{RE}_{P_4}(0)$ and the equality-iff-cospectral claim. -/
theorem pathFour_counterexample_thm53 :
    let P4 : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4
    let H0 := P4.induce {u : Fin 4 | u ≠ 0}
    let H1 := P4.induce {u : Fin 4 | u ≠ 1}
    P4.Connected ∧
      P4.IsBipartite ∧
      H0.IsBipartite ∧
      H1.IsBipartite ∧
      randicCharpoly H0 = randicCharpoly H1 ∧
      matrixCharpolyQuasiLE (randicMatrix H0) (randicMatrix H1) ∧
      ¬ (randicVertexEnergy P4 1 ≤ randicVertexEnergy P4 0) := by
  classical
  dsimp only
  let P4 : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4
  let H0 := P4.induce {u : Fin 4 | u ≠ 0}
  let H1 := P4.induce {u : Fin 4 | u ≠ 1}
  have hcp : randicCharpoly H0 = randicCharpoly H1 := by
    rw [pathFour_induce_zero_charpoly, pathFour_induce_one_charpoly]
  have hle : matrixCharpolyQuasiLE (randicMatrix H0) (randicMatrix H1) := by
    intro k
    have hcard : Fintype.card {u : Fin 4 | u ≠ 0} = Fintype.card {u : Fin 4 | u ≠ 1} := by decide
    simp only [charpolyEvenCoeff_def, hcard]
    rw [← randicCharpoly_def, ← randicCharpoly_def, hcp]
  have hE := pathFour_vertex_energies
  refine ⟨SimpleGraph.connected_pathGraph.mpr (by decide), pathFour_isBipartite, ?_, ?_, hcp,
    hle, by linarith⟩
  · obtain ⟨s, t, hst⟩ := pathFour_isBipartite.exists_isBipartiteWith
    refine SimpleGraph.IsBipartiteWith.isBipartite
      (s := Subtype.val ⁻¹' s) (t := Subtype.val ⁻¹' t) ⟨?_, ?_⟩
    · exact hst.disjoint.preimage Subtype.val
    · intro a b hab; exact hst.mem_of_adj hab
  · obtain ⟨s, t, hst⟩ := pathFour_isBipartite.exists_isBipartiteWith
    refine SimpleGraph.IsBipartiteWith.isBipartite
      (s := Subtype.val ⁻¹' s) (t := Subtype.val ⁻¹' t) ⟨?_, ?_⟩
    · exact hst.disjoint.preimage Subtype.val
    · intro a b hab; exact hst.mem_of_adj hab

/-- **Counterexample to the induced-subgraph reading of disjoint-union comparison on
$P_4 \sqcup P_4$**: taking $G_1 = G_2 = P_4$, $v = 0$, $w = 1$, the induced-subgraph disjoint
unions $G_1 \oplus_g (G_2 - 1)$ and $G_2 \oplus_g (G_1 - 0)$ have identical Randić characteristic
polynomials (hence $G_1 \cup (G_2 - w) \succeq G_2 \cup (G_1 - v)$ holds under the induced-subgraph
reading), yet $\mathcal{RE}_{P_4}(1) = 5/6 > 2/3 = \mathcal{RE}_{P_4}(0)$, falsifying
$\mathcal{RE}_{G_2}(w) \le \mathcal{RE}_{G_1}(v)$. -/
theorem pathFour_counterexample_thm54 :
    let P4 : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4
    let U₁ := P4 ⊕g (P4.induce {u : Fin 4 | u ≠ 1})
    let U₂ := P4 ⊕g (P4.induce {u : Fin 4 | u ≠ 0})
    have : DecidableRel U₁.Adj := Classical.decRel U₁.Adj
    have : DecidableRel U₂.Adj := Classical.decRel U₂.Adj
    P4.Connected ∧
      P4.IsBipartite ∧
      U₁.IsBipartite ∧
      U₂.IsBipartite ∧
      randicCharpoly U₁ = randicCharpoly U₂ ∧
      matrixCharpolyQuasiLE (randicMatrix U₂) (randicMatrix U₁) ∧
      ¬ (randicVertexEnergy P4 1 ≤ randicVertexEnergy P4 0) := by
  intro P4 U₁ U₂ inst₁ inst₂
  have : DecidableRel U₁.Adj := inst₁
  have : DecidableRel U₂.Adj := inst₂
  have hb₁ : U₁.IsBipartite := by
    obtain ⟨s, t, hst⟩ := pathFour_isBipartite.exists_isBipartiteWith
    refine SimpleGraph.IsBipartiteWith.isBipartite
      (s := {x | Sum.elim (· ∈ s) (fun y ↦ y.1 ∈ s) x})
      (t := {x | Sum.elim (· ∈ t) (fun y ↦ y.1 ∈ t) x}) ⟨?_, ?_⟩
    · refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
      rcases x with a | b <;> exact hst.disjoint.le_bot ⟨hx, hy⟩
    · rintro (a | a) (b | b) hab
      · exact hst.mem_of_adj hab
      · exact (SimpleGraph.sum_adj .. |>.mp hab).elim
      · exact (SimpleGraph.sum_adj .. |>.mp hab).elim
      · exact hst.mem_of_adj hab
  have hb₂ : U₂.IsBipartite := by
    obtain ⟨s, t, hst⟩ := pathFour_isBipartite.exists_isBipartiteWith
    refine SimpleGraph.IsBipartiteWith.isBipartite
      (s := {x | Sum.elim (· ∈ s) (fun y ↦ y.1 ∈ s) x})
      (t := {x | Sum.elim (· ∈ t) (fun y ↦ y.1 ∈ t) x}) ⟨?_, ?_⟩
    · refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
      rcases x with a | b <;> exact hst.disjoint.le_bot ⟨hx, hy⟩
    · rintro (a | a) (b | b) hab
      · exact hst.mem_of_adj hab
      · exact (SimpleGraph.sum_adj .. |>.mp hab).elim
      · exact (SimpleGraph.sum_adj .. |>.mp hab).elim
      · exact hst.mem_of_adj hab
  have hcp : randicCharpoly U₁ = randicCharpoly U₂ := by
    rw [randicCharpoly_def, randicCharpoly_def, randicMatrix_sum_eq_fromBlocks',
      randicMatrix_sum_eq_fromBlocks', Matrix.charpoly_fromBlocks_zero₁₂,
      Matrix.charpoly_fromBlocks_zero₁₂, ← randicCharpoly_def, ← randicCharpoly_def,
      ← randicCharpoly_def]
    dsimp only [P4]
    rw [pathFour_induce_one_charpoly, pathFour_induce_zero_charpoly]
  have hle : matrixCharpolyQuasiLE (randicMatrix U₂) (randicMatrix U₁) := by
    intro k
    have hcard : Fintype.card (Fin 4 ⊕ {u : Fin 4 | u ≠ 0}) =
        Fintype.card (Fin 4 ⊕ {u : Fin 4 | u ≠ 1}) := by decide
    simp only [charpolyEvenCoeff_def, hcard]
    rw [← randicCharpoly_def, ← randicCharpoly_def, hcp]
  have hE := pathFour_vertex_energies
  exact ⟨SimpleGraph.connected_pathGraph.mpr (by decide), pathFour_isBipartite, hb₁, hb₂,
    by convert hcp, by convert hle, by linarith⟩

end PathFourCounterexamples

end Papers.arxiv_2509_22539
