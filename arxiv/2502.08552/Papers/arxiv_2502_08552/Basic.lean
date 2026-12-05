module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Nazerian, Sahand Tangerami,
   Malbor Asllani, David Phillips, Hernan Makse, Francesco Sorrentino, "Extreme vulnerability to
   intruder attacks destabilizes network dynamics", arXiv:2502.08552 (v5),
   https://arxiv.org/abs/2502.08552. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Algebraic Connectivity, Transverse Bases, and Rayleigh Perturbation Bounds

This module defines the foundational objects for the formalization of Nazerian et al.,
*Extreme vulnerability to intruder attacks destabilizes network dynamics* (`arXiv:2502.08552v5`):

- The symmetric part `symPart`, zero-row-sum Laplacian condition `IsZeroRowSum`, and weight-balanced
  Laplacian condition `IsBalanced`, bridged to `Matrix.outLaplacian` and `SimpleGraph.lapMatrix`.
- Transverse orthonormal bases `IsTransverseBasis` of $\mathbf{1}^\perp \subset \mathbb{R}^N$,
  their existence `exists_isTransverseBasis`, and the projection identity
  $V V^\top = P_{\mathrm{center}}$ (`Matrix.centeringProj`).
- The directed algebraic connectivity `algConn` (Eq. (2)), its equivalence with the Rayleigh
  quotient infimum and with $\lambda_{\min}(V^\top ((L + L^\top)/2) V)$, attainment by a unit
  zero-sum vector, superadditivity, invariance under relabeling, and bridge to
  `SimpleGraph.algebraicConnectivity`.
-/

public section

namespace Papers.arxiv_2502_08552

open Matrix
open scoped BigOperators InnerProductSpace

section SymPartAndBalance

variable {ι : Type*}

/-- The symmetric part $\frac{1}{2}(M + M^\top)$ of a real square matrix `M`. -/
noncomputable def symPart (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (2 : ℝ)⁻¹ • (M + Mᵀ)

lemma symPart_def (M : Matrix ι ι ℝ) : symPart M = (2 : ℝ)⁻¹ • (M + Mᵀ) := by rfl

@[simp]
lemma symPart_apply (M : Matrix ι ι ℝ) (i j : ι) :
    symPart M i j = (2 : ℝ)⁻¹ * (M i j + M j i) := by rfl

lemma isSymm_symPart (M : Matrix ι ι ℝ) : (symPart M).IsSymm := by
  ext i j
  simp [symPart_apply, add_comm]

lemma isHermitian_symPart (M : Matrix ι ι ℝ) : (symPart M).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, symPart_apply, add_comm]

@[simp]
lemma symPart_zero : symPart (0 : Matrix ι ι ℝ) = 0 := by
  ext i j
  simp [symPart_apply]

@[simp]
lemma symPart_one [DecidableEq ι] : symPart (1 : Matrix ι ι ℝ) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [symPart_apply]
    ring
  · have hji : j ≠ i := Ne.symm h
    simp [symPart_apply, h, hji]

@[simp]
lemma symPart_add (M N : Matrix ι ι ℝ) : symPart (M + N) = symPart M + symPart N := by
  ext i j
  simp [symPart_apply]
  ring

@[simp]
lemma symPart_neg (M : Matrix ι ι ℝ) : symPart (-M) = -symPart M := by
  ext i j
  simp [symPart_apply]
  ring

@[simp]
lemma symPart_sub (M N : Matrix ι ι ℝ) : symPart (M - N) = symPart M - symPart N := by
  ext i j
  simp [symPart_apply]
  ring

@[simp]
lemma symPart_smul (c : ℝ) (M : Matrix ι ι ℝ) : symPart (c • M) = c • symPart M := by
  ext i j
  simp [symPart_apply]
  ring

@[simp]
lemma symPart_transpose (M : Matrix ι ι ℝ) : symPart Mᵀ = symPart M := by
  ext i j
  simp [symPart_apply, add_comm]

lemma symPart_eq_self_of_isSymm {M : Matrix ι ι ℝ} (hM : M.IsSymm) : symPart M = M := by
  ext i j
  have h : M j i = M i j := congr_fun (congr_fun hM i) j
  simp [symPart_apply, h]
  ring

lemma symPart_conj {m : Type*} [Fintype ι] (V : Matrix ι m ℝ) (M : Matrix ι ι ℝ) :
    Vᵀ * symPart M * V = symPart (Vᵀ * M * V) := by
  simp only [symPart_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

lemma isHermitian_conj_symPart {m : Type*} [Fintype ι] (V : Matrix ι m ℝ) (M : Matrix ι ι ℝ) :
    (Vᵀ * symPart M * V).IsHermitian := by
  rw [symPart_conj]
  exact isHermitian_symPart _

lemma dotProduct_symPart_mulVec [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (symPart M *ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
  have hT : x ⬝ᵥ (Mᵀ *ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [symPart_def, Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec, dotProduct_add, hT]
  simp only [smul_eq_mul]
  ring

/-- A square matrix `L` has zero row sums ($\sum_j L_{ij} = 0$ for all $i$), the defining property
of a directed graph Laplacian matrix. -/
def IsZeroRowSum [Fintype ι] (L : Matrix ι ι ℝ) : Prop :=
  ∀ i : ι, ∑ j : ι, L i j = 0

lemma isZeroRowSum_def [Fintype ι] (L : Matrix ι ι ℝ) :
    IsZeroRowSum L ↔ ∀ i : ι, ∑ j : ι, L i j = 0 := by rfl

lemma isZeroRowSum_iff_mulVec_one [Fintype ι] (L : Matrix ι ι ℝ) :
    IsZeroRowSum L ↔ L *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  constructor
  · intro h
    ext i
    simp [Matrix.mulVec, dotProduct, h i]
  · intro h i
    have hi := congr_fun h i
    simpa [Matrix.mulVec, dotProduct] using hi

lemma IsZeroRowSum.mulVec_const [Fintype ι] {L : Matrix ι ι ℝ} (hL : IsZeroRowSum L) (c : ℝ) :
    L *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, ← Finset.sum_mul, hL i, zero_mul]

lemma isZeroRowSum_outLaplacian [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    IsZeroRowSum A.outLaplacian :=
  (isZeroRowSum_iff_mulVec_one _).mpr (Matrix.outLaplacian_mulVec_const A 1)

lemma isZeroRowSum_lapMatrix [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι)
    [DecidableRel G.Adj] : IsZeroRowSum (G.lapMatrix ℝ) := by
  intro i
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_boole]
  have hcard : (Finset.univ.filter fun j ↦ G.Adj i j).card = G.degree i := by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    congr 1
    ext j
    simp [SimpleGraph.mem_neighborSet]
  rw [hcard, sub_self]

/-- A Laplacian matrix `L` is balanced when both its row sums and its column sums vanish
($d_i^{\mathrm{in}} = d_i^{\mathrm{out}}$ for every node $i$). -/
def IsBalanced [Fintype ι] (L : Matrix ι ι ℝ) : Prop :=
  IsZeroRowSum L ∧ ∀ j : ι, ∑ i : ι, L i j = 0

lemma isBalanced_def [Fintype ι] (L : Matrix ι ι ℝ) :
    IsBalanced L ↔ IsZeroRowSum L ∧ ∀ j : ι, ∑ i : ι, L i j = 0 := by rfl

lemma isBalanced_iff_mulVec_vecMul_one [Fintype ι] (L : Matrix ι ι ℝ) :
    IsBalanced L ↔ L *ᵥ (fun _ ↦ (1 : ℝ)) = 0 ∧ (fun _ ↦ (1 : ℝ)) ᵥ* L = 0 := by
  rw [isBalanced_def, isZeroRowSum_iff_mulVec_one]
  refine and_congr Iff.rfl ⟨fun h ↦ ?_, fun h j ↦ ?_⟩
  · ext j
    simp [Matrix.vecMul, dotProduct, h j]
  · have hj := congr_fun h j
    simpa [Matrix.vecMul, dotProduct] using hj

lemma IsBalanced.symPart_mulVec_const [Fintype ι] {L : Matrix ι ι ℝ} (hL : IsBalanced L) (c : ℝ) :
    symPart L *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  simp only [symPart_def, Matrix.smul_mulVec, Matrix.add_mulVec, Pi.smul_apply, Pi.add_apply,
    Pi.zero_apply, smul_eq_mul]
  have h1 : (L *ᵥ fun _ ↦ c) i = 0 := congr_fun (hL.1.mulVec_const c) i
  have h2 : (Lᵀ *ᵥ fun _ ↦ c) i = 0 := by
    simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hL.2 i]
  rw [h1, h2]
  ring

lemma isBalanced_of_isSymm [Fintype ι] {L : Matrix ι ι ℝ} (hSymm : L.IsSymm)
    (hRow : IsZeroRowSum L) : IsBalanced L := by
  refine ⟨hRow, fun j ↦ ?_⟩
  simpa only [show ∀ i, L i j = L j i from fun i ↦ congr_fun (congr_fun hSymm j) i] using hRow j

lemma isBalanced_outLaplacian_iff [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    IsBalanced A.outLaplacian ↔ A.IsWeightBalanced := by
  rw [isBalanced_iff_mulVec_vecMul_one, Matrix.isWeightBalanced_iff_vecMul_one_outLaplacian]
  simp [Matrix.outLaplacian_mulVec_const]

end SymPartAndBalance

section TransverseBasis

variable {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]

/-- `V : Matrix ι m ℝ` is an orthonormal basis for the transverse subspace $\mathbf{1}^\perp$:
its columns are orthonormal ($V^\top V = I$), have zero sum ($\mathbf{1}^\top V = 0$), and
satisfy $|m| + 1 = |\iota|$. -/
def IsTransverseBasis (V : Matrix ι m ℝ) : Prop :=
  Vᵀ * V = 1 ∧ (∀ j : m, ∑ i : ι, V i j = 0) ∧ Fintype.card m + 1 = Fintype.card ι

lemma isTransverseBasis_def (V : Matrix ι m ℝ) :
    IsTransverseBasis V ↔
      Vᵀ * V = 1 ∧ (∀ j : m, ∑ i : ι, V i j = 0) ∧ Fintype.card m + 1 = Fintype.card ι := by
  rfl

lemma IsTransverseBasis.dotProduct_mulVec {V : Matrix ι m ℝ} (hV : IsTransverseBasis V)
    (z w : m → ℝ) : (V *ᵥ z) ⬝ᵥ (V *ᵥ w) = z ⬝ᵥ w := by
  calc
    (V *ᵥ z) ⬝ᵥ (V *ᵥ w) = ((V *ᵥ z) ᵥ* V) ⬝ᵥ w := Matrix.dotProduct_mulVec _ _ _
    _ = (Vᵀ *ᵥ (V *ᵥ z)) ⬝ᵥ w := by rw [← Matrix.mulVec_transpose]
    _ = ((Vᵀ * V) *ᵥ z) ⬝ᵥ w := by rw [Matrix.mulVec_mulVec]
    _ = z ⬝ᵥ w := by rw [hV.1, Matrix.one_mulVec]

lemma IsTransverseBasis.sum_mulVec {V : Matrix ι m ℝ} (hV : IsTransverseBasis V) (z : m → ℝ) :
    ∑ i : ι, (V *ᵥ z) i = 0 := by
  calc
    ∑ i : ι, (V *ᵥ z) i = ∑ i : ι, ∑ j : m, V i j * z j := rfl
    _ = ∑ j : m, (∑ i : ι, V i j) * z j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
    _ = 0 := by simp [hV.2.1]

/-- Any transverse orthonormal basis `V` satisfies $V V^\top = P_{\mathrm{center}}$
(`Matrix.centeringProj`). -/
theorem IsTransverseBasis.mul_transpose_eq_centeringProj [DecidableEq ι] {V : Matrix ι m ℝ}
    (hV : IsTransverseBasis V) : V * Vᵀ = Matrix.centeringProj ι := by
  have hcard_pos : 0 < Fintype.card ι := by
    have h := hV.2.2
    omega
  let N : ℝ := Fintype.card ι
  have hN_pos : 0 < N := Nat.cast_pos.mpr hcard_pos
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ : ι ↦ (Real.sqrt N)⁻¹)
  let cols : m ⊕ Unit → EuclideanSpace ℝ ι :=
    Sum.elim (fun j ↦ WithLp.toLp 2 (fun i ↦ V i j)) (fun _ ↦ u)
  have hcols_ortho : Orthonormal ℝ cols := by
    rw [orthonormal_iff_ite]
    intro a b
    cases a with
    | inl j =>
      cases b with
      | inl k =>
        have hjk : (Vᵀ * V) j k = (1 : Matrix m m ℝ) j k :=
          congr_fun (congr_fun hV.1 j) k
        simp only [Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply] at hjk
        simp only [cols, Sum.elim_inl, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          Sum.inl.injEq, dotProduct]
        simpa [mul_comm] using hjk
      | inr _ =>
        simp only [cols, Sum.elim_inl, Sum.elim_inr, u, EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial, dotProduct, reduceCtorEq, ↓reduceIte]
        rw [← Finset.mul_sum, hV.2.1 j, mul_zero]
    | inr _ =>
      cases b with
      | inl k =>
        simp only [cols, Sum.elim_inl, Sum.elim_inr, u, EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial, dotProduct, reduceCtorEq, ↓reduceIte]
        rw [← Finset.sum_mul, hV.2.1 k, zero_mul]
      | inr _ =>
        simp only [cols, Sum.elim_inr, u, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          dotProduct, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hsq : (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ = N⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hN_pos.le]
        rw [hsq]
        exact mul_inv_cancel₀ hN_pos.ne'
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card (m ⊕ Unit) := by
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_unit, hV.2.2]
  let b := basisOfOrthonormalOfCardEqFinrank hcols_ortho hfinrank.symm
  have hparseval : ∀ x : ι → ℝ,
      (V * Vᵀ) *ᵥ x = Matrix.centeringProj ι *ᵥ x := by
    intro x
    let xe : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hsum : ∑ k : m ⊕ Unit, b.repr xe k • cols k = xe := by
      simpa [b, coe_basisOfOrthonormalOfCardEqFinrank] using b.sum_repr xe
    have hrepr : ∀ k : m ⊕ Unit, b.repr xe k = ⟪cols k, xe⟫_ℝ := by
      intro k
      have hinner : ⟪cols k, ∑ r : m ⊕ Unit, b.repr xe r • cols r⟫_ℝ = ⟪cols k, xe⟫_ℝ :=
        congrArg (fun v ↦ ⟪cols k, v⟫_ℝ) hsum
      rw [inner_sum] at hinner
      have hsimp : ∑ r : m ⊕ Unit, ⟪cols k, b.repr xe r • cols r⟫_ℝ = b.repr xe k := by
        rw [Finset.sum_eq_single k]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq, hcols_ortho.1 k, one_pow, mul_one]
        · intro r _ hrk
          rw [inner_smul_right, hcols_ortho.2 (Ne.symm hrk), mul_zero]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hsimp] at hinner
      exact hinner
    ext i
    have hi := congr_arg (fun v : EuclideanSpace ℝ ι ↦ v i) hsum
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, hrepr,
      WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hi
    have hterm1 :
        ∑ j : m, ⟪cols (Sum.inl j), xe⟫_ℝ * cols (Sum.inl j) i = ((V * Vᵀ) *ᵥ x) i := by
      rw [← Matrix.mulVec_mulVec]
      simp only [cols, Sum.elim_inl, xe, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm (V i j)]
      congr 1
      exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    have hterm2 :
        ⟪cols (Sum.inr ()), xe⟫_ℝ * cols (Sum.inr ()) i = N⁻¹ * ∑ r : ι, x r := by
      simp only [cols, Sum.elim_inr, u, xe, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct]
      rw [← Finset.sum_mul, mul_assoc, ← mul_inv, Real.mul_self_sqrt hN_pos.le, mul_comm]
    rw [hterm1, hterm2] at hi
    rw [Matrix.centeringProj_mulVec_apply]
    linarith
  ext i j
  have hcol := congr_fun (hparseval (Pi.single j 1)) i
  simpa [Matrix.mulVec_single, Matrix.mul_one] using hcol

lemma IsTransverseBasis.mulVec_transpose_mulVec_of_sum_zero {V : Matrix ι m ℝ}
    (hV : IsTransverseBasis V) {x : ι → ℝ} (hx : ∑ i : ι, x i = 0) :
    V *ᵥ (Vᵀ *ᵥ x) = x := by
  classical
  rw [Matrix.mulVec_mulVec, hV.mul_transpose_eq_centeringProj,
    Matrix.centeringProj_mulVec_eq_self_of_sum_eq_zero ι hx]

lemma IsTransverseBasis.dotProduct_transpose_mulVec_of_sum_zero {V : Matrix ι m ℝ}
    (hV : IsTransverseBasis V) {x : ι → ℝ} (hx : ∑ i : ι, x i = 0) :
    (Vᵀ *ᵥ x) ⬝ᵥ (Vᵀ *ᵥ x) = x ⬝ᵥ x := by
  rw [← hV.dotProduct_mulVec, hV.mulVec_transpose_mulVec_of_sum_zero hx]

/-- Every pair of finite types `(ι, m)` with `|m| + 1 = |ι|` admits a transverse orthonormal
basis `V : Matrix ι m ℝ` of $\mathbf{1}^\perp$. -/
theorem exists_isTransverseBasis (hcard : Fintype.card m + 1 = Fintype.card ι) :
    ∃ V : Matrix ι m ℝ, IsTransverseBasis V := by
  classical
  have hcard_pos : 0 < Fintype.card ι := by omega
  have : Nonempty ι := Fintype.card_pos_iff.mp hcard_pos
  let ones : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ))
  let L₁ : Submodule ℝ (EuclideanSpace ℝ ι) := Submodule.span ℝ {ones}
  have hones_ne : ones ≠ 0 := by
    intro h0
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have := congr_arg (fun v : EuclideanSpace ℝ ι ↦ v i₀) h0
    simp [ones] at this
  have hfin_L₁ : Module.finrank ℝ L₁ = 1 := finrank_span_singleton hones_ne
  have hfin_orth : Module.finrank ℝ (L₁ᗮ) = Fintype.card m := by
    have hsum := Submodule.finrank_add_finrank_orthogonal L₁
    rw [hfin_L₁, finrank_euclideanSpace] at hsum
    omega
  let e : Fin (Module.finrank ℝ (L₁ᗮ)) ≃ m :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hfin_orth])
  let b : OrthonormalBasis m ℝ (L₁ᗮ) := (stdOrthonormalBasis ℝ (L₁ᗮ)).reindex e
  refine ⟨Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ ι) i, ?_, ?_, hcard⟩
  · ext j k
    have horth := b.orthonormal
    rw [orthonormal_iff_ite] at horth
    have hjk : ⟪(b j : EuclideanSpace ℝ ι), (b k : EuclideanSpace ℝ ι)⟫_ℝ =
        if j = k then 1 else 0 := by
      simpa [Submodule.coe_inner] using horth j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hjk
    simp only [star_trivial, dotProduct] at hjk
    rw [← hjk]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · intro j
    have hmem : (b j : EuclideanSpace ℝ ι) ∈ L₁ᗮ := (b j).property
    have h0 : ⟪ones, (b j : EuclideanSpace ℝ ι)⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span rfl) hmem
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
    simpa [ones, star_trivial, dotProduct] using h0

end TransverseBasis

section AlgebraicConnectivity

variable {ι : Type*} [Fintype ι]

/-- The algebraic connectivity $f(L)$ of a real square matrix `L` (Eq. (6), Wu 2007 Def. 2.32):
$f(L) := \inf \{\, x^\top L x \mid x^\top x = 1,\; \mathbf{1}^\top x = 0 \,\}$. -/
noncomputable def algConn (L : Matrix ι ι ℝ) : ℝ :=
  sInf ((fun x : ι → ℝ ↦ x ⬝ᵥ (L *ᵥ x)) '' {x : ι → ℝ | x ⬝ᵥ x = 1 ∧ ∑ i : ι, x i = 0})

lemma algConn_def (L : Matrix ι ι ℝ) :
    algConn L =
      sInf ((fun x : ι → ℝ ↦ x ⬝ᵥ (L *ᵥ x)) '' {x : ι → ℝ | x ⬝ᵥ x = 1 ∧ ∑ i : ι, x i = 0}) := by
  rfl

@[simp]
lemma algConn_symPart (L : Matrix ι ι ℝ) : algConn (symPart L) = algConn L := by
  simp only [algConn_def, dotProduct_symPart_mulVec]

/-- Characterization of `IsHermitian.minEigenvalue` as the infimum of unit Rayleigh quotients. -/
private lemma isHermitian_minEigenvalue_eq_sInf {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    hA.minEigenvalue = sInf ((fun z : m → ℝ ↦ z ⬝ᵥ (A *ᵥ z)) '' {z : m → ℝ | z ⬝ᵥ z = 1}) := by
  have hne : ((fun z : m → ℝ ↦ z ⬝ᵥ (A *ᵥ z)) '' {z : m → ℝ | z ⬝ᵥ z = 1}).Nonempty := by
    obtain ⟨j₀⟩ := ‹Nonempty m›
    refine ⟨_, Pi.single j₀ 1, ?_, rfl⟩
    simp [dotProduct, Pi.single_apply]
  have hbdd : BddBelow ((fun z : m → ℝ ↦ z ⬝ᵥ (A *ᵥ z)) '' {z : m → ℝ | z ⬝ᵥ z = 1}) := by
    refine ⟨hA.minEigenvalue, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have h := hA.minEigenvalue_mul_dotProduct_le z
    rwa [hz, mul_one] at h
  apply le_antisymm
  · refine le_csInf hne ?_
    rintro _ ⟨z, hz, rfl⟩
    have h := hA.minEigenvalue_mul_dotProduct_le z
    rwa [hz, mul_one] at h
  · obtain ⟨k, hk⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
    let z : m → ℝ := (hA.eigenvectorBasis k : EuclideanSpace ℝ m)
    have hz1 : z ⬝ᵥ z = 1 := by
      have hnorm : ‖hA.eigenvectorBasis k‖ = 1 := hA.eigenvectorBasis.orthonormal.1 k
      have hinner : ⟪hA.eigenvectorBasis k, hA.eigenvectorBasis k⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
      simpa [z, star_trivial] using hinner
    have hz_val : z ⬝ᵥ (A *ᵥ z) = hA.minEigenvalue := by
      have heig : A *ᵥ z = hA.eigenvalues k • z := by
        simpa [z] using hA.mulVec_eigenvectorBasis k
      rw [heig, dotProduct_smul, smul_eq_mul, hz1, mul_one, hk]
    exact csInf_le hbdd ⟨z, hz1, hz_val⟩

private lemma dotProduct_conj_mulVec {m : Type*} [Fintype m]
    (V : Matrix ι m ℝ) (M : Matrix ι ι ℝ) (z : m → ℝ) :
    z ⬝ᵥ ((Vᵀ * M * V) *ᵥ z) = (V *ᵥ z) ⬝ᵥ (M *ᵥ (V *ᵥ z)) := by
  calc
    z ⬝ᵥ ((Vᵀ * M * V) *ᵥ z) = z ⬝ᵥ (Vᵀ *ᵥ (M *ᵥ (V *ᵥ z))) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = (z ᵥ* Vᵀ) ⬝ᵥ (M *ᵥ (V *ᵥ z)) := Matrix.dotProduct_mulVec _ _ _
    _ = (V *ᵥ z) ⬝ᵥ (M *ᵥ (V *ᵥ z)) := by rw [Matrix.vecMul_transpose]

/-- Eq. (6): For any transverse orthonormal basis $V \in \mathbb{R}^{N \times (N-1)}$ of
$\mathbf{1}^\perp$, $f(L) = \lambda_{\min}(V^\top \frac{L + L^\top}{2} V)$. -/
theorem algConn_eq_minEigenvalue {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (L : Matrix ι ι ℝ) {V : Matrix ι m ℝ} (hV : IsTransverseBasis V) :
    algConn L = (isHermitian_conj_symPart V L).minEigenvalue := by
  rw [algConn_def, isHermitian_minEigenvalue_eq_sInf]
  congr 1
  ext r
  constructor
  · rintro ⟨x, ⟨hx1, hx0⟩, rfl⟩
    refine ⟨Vᵀ *ᵥ x, hV.dotProduct_transpose_mulVec_of_sum_zero hx0 |>.trans hx1, ?_⟩
    dsimp only
    rw [dotProduct_conj_mulVec, hV.mulVec_transpose_mulVec_of_sum_zero hx0,
      dotProduct_symPart_mulVec]
  · rintro ⟨z, hz1, rfl⟩
    refine ⟨V *ᵥ z, ⟨(hV.dotProduct_mulVec z z).trans hz1, hV.sum_mulVec z⟩, ?_⟩
    dsimp only
    rw [← dotProduct_symPart_mulVec L (V *ᵥ z), dotProduct_conj_mulVec]

/-- For every unit zero-sum vector `x`, $f(L) \le x^\top L x$. -/
theorem algConn_le_dotProduct (L : Matrix ι ι ℝ) {x : ι → ℝ} (hx1 : x ⬝ᵥ x = 1)
    (hx0 : ∑ i : ι, x i = 0) : algConn L ≤ x ⬝ᵥ (L *ᵥ x) := by
  have hcard : 2 ≤ Fintype.card ι := by
    by_contra hlt
    have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      have hu : Finset.univ = ({i₀} : Finset ι) := by
        ext i; simp [Subsingleton.elim i i₀]
      rw [hu, Finset.sum_singleton] at hx0
      simp [dotProduct, hu, hx0] at hx1
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      simp [dotProduct] at hx1
  have hm_pos : 0 < Fintype.card ι - 1 := by omega
  have : Nonempty (Fin (Fintype.card ι - 1)) := ⟨⟨0, hm_pos⟩⟩
  obtain ⟨V, hV⟩ := exists_isTransverseBasis (ι := ι) (m := Fin (Fintype.card ι - 1)) (by
    rw [Fintype.card_fin]; omega)
  rw [algConn_eq_minEigenvalue L hV]
  have hle := (isHermitian_conj_symPart V L).minEigenvalue_mul_dotProduct_le (Vᵀ *ᵥ x)
  rw [hV.dotProduct_transpose_mulVec_of_sum_zero hx0, hx1, mul_one, dotProduct_conj_mulVec,
    hV.mulVec_transpose_mulVec_of_sum_zero hx0, dotProduct_symPart_mulVec] at hle
  exact hle

/-- Quadratic-form lower bound: for every zero-sum vector `x`, $f(L) (x^\top x) \le x^\top L x$. -/
theorem algConn_mul_dotProduct_le (L : Matrix ι ι ℝ) {x : ι → ℝ} (hx0 : ∑ i : ι, x i = 0) :
    algConn L * (x ⬝ᵥ x) ≤ x ⬝ᵥ (L *ᵥ x) := by
  have hnn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  by_cases h0 : x ⬝ᵥ x = 0
  · have hx_zero : x = 0 := by
      ext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ mul_self_nonneg (x j))).mp h0 i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
    simp [hx_zero]
  · have hpos : 0 < x ⬝ᵥ x := lt_of_le_of_ne hnn (Ne.symm h0)
    let c : ℝ := (Real.sqrt (x ⬝ᵥ x))⁻¹
    let u : ι → ℝ := c • x
    have hc2 : c ^ 2 = (x ⬝ᵥ x)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hnn]
    have hu1 : u ⬝ᵥ u = 1 := by
      simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      calc
        c * (c * (x ⬝ᵥ x)) = c ^ 2 * (x ⬝ᵥ x) := by ring
        _ = (x ⬝ᵥ x)⁻¹ * (x ⬝ᵥ x) := by rw [hc2]
        _ = 1 := inv_mul_cancel₀ h0
    have hu0 : ∑ i : ι, u i = 0 := by
      simp only [u, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx0, mul_zero]
    have hle := algConn_le_dotProduct L hu1 hu0
    have hquad : u ⬝ᵥ (L *ᵥ u) = (x ⬝ᵥ x)⁻¹ * (x ⬝ᵥ (L *ᵥ x)) := by
      simp only [u, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      calc
        c * (c * (x ⬝ᵥ (L *ᵥ x))) = c ^ 2 * (x ⬝ᵥ (L *ᵥ x)) := by ring
        _ = (x ⬝ᵥ x)⁻¹ * (x ⬝ᵥ (L *ᵥ x)) := by rw [hc2]
    rw [hquad] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hpos.le
    calc
      algConn L * (x ⬝ᵥ x) ≤ (x ⬝ᵥ x)⁻¹ * (x ⬝ᵥ (L *ᵥ x)) * (x ⬝ᵥ x) := hmul
      _ = x ⬝ᵥ (L *ᵥ x) := by field_simp

/-- On any nontrivial finite vertex set, `algConn L` is attained by a unit zero-sum vector. -/
theorem exists_unit_zeroSum_eq_algConn [Nontrivial ι] (L : Matrix ι ι ℝ) :
    ∃ x : ι → ℝ, x ⬝ᵥ x = 1 ∧ ∑ i : ι, x i = 0 ∧ x ⬝ᵥ (L *ᵥ x) = algConn L := by
  have h2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have : Nonempty (Fin (Fintype.card ι - 1)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨V, hV⟩ := exists_isTransverseBasis (ι := ι) (m := Fin (Fintype.card ι - 1)) (by
    rw [Fintype.card_fin]; omega)
  rw [algConn_eq_minEigenvalue L hV]
  set hS := isHermitian_conj_symPart V L
  obtain ⟨k, hk⟩ := hS.isLeast_range_eigenvalues_minEigenvalue.1
  let z : Fin (Fintype.card ι - 1) → ℝ := (hS.eigenvectorBasis k : EuclideanSpace ℝ _)
  have hz1 : z ⬝ᵥ z = 1 := by
    have hnorm : ‖hS.eigenvectorBasis k‖ = 1 := hS.eigenvectorBasis.orthonormal.1 k
    have hinner : ⟪hS.eigenvectorBasis k, hS.eigenvectorBasis k⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simpa [z, star_trivial] using hinner
  refine ⟨V *ᵥ z, (hV.dotProduct_mulVec z z).trans hz1, hV.sum_mulVec z, ?_⟩
  have heig : (Vᵀ * symPart L * V) *ᵥ z = hS.eigenvalues k • z := by
    simpa [z] using hS.mulVec_eigenvectorBasis k
  calc
    (V *ᵥ z) ⬝ᵥ (L *ᵥ (V *ᵥ z)) = (V *ᵥ z) ⬝ᵥ (symPart L *ᵥ (V *ᵥ z)) :=
      (dotProduct_symPart_mulVec L (V *ᵥ z)).symm
    _ = z ⬝ᵥ ((Vᵀ * symPart L * V) *ᵥ z) := (dotProduct_conj_mulVec V (symPart L) z).symm
    _ = hS.minEigenvalue := by rw [heig, dotProduct_smul, smul_eq_mul, hz1, mul_one, hk]

/-- Equivalence with the unnormalized Rayleigh-quotient infimum in Eq. (6). -/
theorem algConn_eq_sInf_rayleigh [Nontrivial ι] (L : Matrix ι ι ℝ) :
    algConn L =
      sInf ((fun x : ι → ℝ ↦ (x ⬝ᵥ (L *ᵥ x)) / (x ⬝ᵥ x)) ''
        {x : ι → ℝ | x ≠ 0 ∧ ∑ i : ι, x i = 0}) := by
  obtain ⟨x₀, hx₀1, hx₀0, hx₀val⟩ := exists_unit_zeroSum_eq_algConn L
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0; simp [h0] at hx₀1
  have hne : ((fun x : ι → ℝ ↦ (x ⬝ᵥ (L *ᵥ x)) / (x ⬝ᵥ x)) ''
      {x : ι → ℝ | x ≠ 0 ∧ ∑ i : ι, x i = 0}).Nonempty :=
    ⟨_, x₀, ⟨hx₀_ne, hx₀0⟩, rfl⟩
  have hbdd : BddBelow ((fun x : ι → ℝ ↦ (x ⬝ᵥ (L *ᵥ x)) / (x ⬝ᵥ x)) ''
      {x : ι → ℝ | x ≠ 0 ∧ ∑ i : ι, x i = 0}) := by
    refine ⟨algConn L, ?_⟩
    rintro _ ⟨x, ⟨hxne, hx0⟩, rfl⟩
    have hpos : 0 < x ⬝ᵥ x := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)) fun h0 ↦ hxne ?_
      ext i
      exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ mul_self_nonneg (x j))).mp h0.symm i (Finset.mem_univ i))
    rw [le_div_iff₀ hpos]
    exact algConn_mul_dotProduct_le L hx0
  apply le_antisymm
  · refine le_csInf hne ?_
    rintro _ ⟨x, ⟨hxne, hx0⟩, rfl⟩
    have hpos : 0 < x ⬝ᵥ x := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)) fun h0 ↦ hxne ?_
      ext i
      exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ mul_self_nonneg (x j))).mp h0.symm i (Finset.mem_univ i))
    rw [le_div_iff₀ hpos]
    exact algConn_mul_dotProduct_le L hx0
  · refine csInf_le hbdd ⟨x₀, ⟨hx₀_ne, hx₀0⟩, ?_⟩
    dsimp only
    rw [hx₀val, hx₀1, div_one]

/-- Bridge to `SimpleGraph.algebraicConnectivity`: for any finite simple graph `G`,
`algConn (G.lapMatrix ℝ) = G.algebraicConnectivity`. -/
theorem algConn_lapMatrix_eq_simpleGraph [DecidableEq ι] (G : SimpleGraph ι)
    [DecidableRel G.Adj] :
    algConn (G.lapMatrix ℝ) = G.algebraicConnectivity := by
  rw [algConn_def, SimpleGraph.algebraicConnectivity_eq_sInf_lapMatrix]
  congr 1
  ext r
  constructor
  · rintro ⟨u, ⟨hu1, hu0⟩, rfl⟩
    exact ⟨u, by simpa [dotProduct, sq] using hu1, hu0, rfl⟩
  · rintro ⟨u, hu1, hu0, rfl⟩
    exact ⟨u, ⟨by simpa [dotProduct, sq] using hu1, hu0⟩, rfl⟩

theorem algConn_lapMatrix_nonneg [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj] :
    0 ≤ algConn (G.lapMatrix ℝ) := by
  rw [algConn_lapMatrix_eq_simpleGraph]
  exact G.algebraicConnectivity_nonneg

theorem algConn_lapMatrix_pos_iff_connected [DecidableEq ι] [Nontrivial ι] (G : SimpleGraph ι)
    [DecidableRel G.Adj] : 0 < algConn (G.lapMatrix ℝ) ↔ G.Connected := by
  rw [algConn_lapMatrix_eq_simpleGraph]
  exact G.algebraicConnectivity_pos_iff_connected

/-- Algebraic connectivity is invariant under vertex relabeling. -/
theorem algConn_submatrix_equiv {κ : Type*} [Fintype κ]
    (L : Matrix ι ι ℝ) (e : κ ≃ ι) :
    algConn (L.submatrix e e) = algConn L := by
  simp only [algConn_def]
  congr 1
  ext r
  constructor
  · rintro ⟨x, ⟨hx1, hx0⟩, rfl⟩
    refine ⟨x ∘ e.symm, ⟨?_, ?_⟩, ?_⟩
    · simpa [dotProduct] using e.symm.sum_comp (fun i ↦ x i * x i) |>.trans hx1
    · simpa using e.symm.sum_comp x |>.trans hx0
    · simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply]
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Equiv.symm_apply_apply]
      congr 1
      rw [← e.sum_comp]
      exact Finset.sum_congr rfl fun j _ ↦ by simp
  · rintro ⟨y, ⟨hy1, hy0⟩, rfl⟩
    refine ⟨y ∘ e, ⟨?_, ?_⟩, ?_⟩
    · simpa [dotProduct] using e.sum_comp (fun i ↦ y i * y i) |>.trans hy1
    · simpa using e.sum_comp y |>.trans hy0
    · simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply]
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      rw [← e.sum_comp]

theorem algConn_smul_of_nonneg [Nontrivial ι] (L : Matrix ι ι ℝ) {c : ℝ} (hc : 0 ≤ c) :
    algConn (c • L) = c * algConn L := by
  obtain ⟨x₀, hx₀1, hx₀0, hx₀val⟩ := exists_unit_zeroSum_eq_algConn L
  obtain ⟨y₀, hy₀1, hy₀0, hy₀val⟩ := exists_unit_zeroSum_eq_algConn (c • L)
  apply le_antisymm
  · have h := algConn_le_dotProduct (c • L) hx₀1 hx₀0
    simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hx₀val] using h
  · have h := algConn_le_dotProduct L hy₀1 hy₀0
    have hmul := mul_le_mul_of_nonneg_left h hc
    have hval' : c * (y₀ ⬝ᵥ (L *ᵥ y₀)) = algConn (c • L) := by
      simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hy₀val
    linarith

theorem algConn_add_ge [Nontrivial ι] (L₁ L₂ : Matrix ι ι ℝ) :
    algConn L₁ + algConn L₂ ≤ algConn (L₁ + L₂) := by
  obtain ⟨x, hx1, hx0, hval⟩ := exists_unit_zeroSum_eq_algConn (L₁ + L₂)
  rw [← hval, Matrix.add_mulVec, dotProduct_add]
  exact add_le_add (algConn_le_dotProduct L₁ hx1 hx0) (algConn_le_dotProduct L₂ hx1 hx0)

end AlgebraicConnectivity

end Papers.arxiv_2502_08552
