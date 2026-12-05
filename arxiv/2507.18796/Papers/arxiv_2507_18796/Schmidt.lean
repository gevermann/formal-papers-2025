module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Ghosh, Sathyawageeswar Subramanian,
   Wei Zhan, "Unconditional Pseudorandomness against Shallow Quantum Circuits",
   arXiv:2507.18796, https://arxiv.org/abs/2507.18796. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2507_18796.QuantumDefs
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Schmidt decomposition, Schmidt rank, and entanglement entropy

This module formalizes the Schmidt decomposition properties (`eq:tensorprod`, Lemma `schmidt rank`)
for finite-dimensional bipartite quantum states.

## Main definitions

* `Papers.arxiv_2507_18796.bipartiteMatrix`: reshape a bipartite state `ℂ^{ι × κ}` into a matrix.
* `Papers.arxiv_2507_18796.schmidtRank`: Schmidt rank of a bipartite vector.
* `Papers.arxiv_2507_18796.IsTensorProductDecomp`, `Papers.arxiv_2507_18796.IsSchmidtDecomp`:
  tensor product and Schmidt decompositions (`eq:tensorprod`).

## Main results

* `Papers.arxiv_2507_18796.exists_schmidtDecomp`: existence of a Schmidt decomposition of size
  `schmidtRank x`.
* `Papers.arxiv_2507_18796.schmidtRank_le_of_isTensorProductDecomp`: Lemma `schmidt rank` (1).
* `Papers.arxiv_2507_18796.schmidtRank_eq_rank_of_orthonormalBasis`: Lemma `schmidt rank` (2).
* `Papers.arxiv_2507_18796.vonNeumannEntropy_le_logb_schmidtRank`: Lemma `schmidt rank` (3).

## References

* S. Ghosh, S. Subramanian, W. Zhan, *Unconditional Pseudorandomness against Shallow Quantum
  Circuits*, arXiv:2507.18796.
-/

public section

namespace Papers.arxiv_2507_18796

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Bipartite matrix, Schmidt rank, and Schmidt decomposition -/

/-- Reshape a bipartite vector `x ∈ ℂ^{ι × κ}` into an `ι × κ` complex matrix. -/
def bipartiteMatrix {ι κ : Type*} (x : EuclideanSpace ℂ (ι × κ)) : Matrix ι κ ℂ :=
  Matrix.of fun i j => x.ofLp (i, j)

@[simp] theorem bipartiteMatrix_apply {ι κ : Type*} (x : EuclideanSpace ℂ (ι × κ))
    (i : ι) (j : κ) : bipartiteMatrix x i j = x.ofLp (i, j) := by
  rfl

/-- The **Schmidt rank** of a bipartite vector `x ∈ ℂ^{ι × κ}`, defined as the rank of its
coefficient matrix `bipartiteMatrix x` (proved below to equal the length of every Schmidt
decomposition). -/
noncomputable def schmidtRank {ι κ : Type*} [Fintype κ]
    (x : EuclideanSpace ℂ (ι × κ)) : ℕ :=
  (bipartiteMatrix x).rank

/-- `schmidtRank x` equals `(bipartiteMatrix x).rank`. -/
theorem schmidtRank_eq_rank {ι κ : Type*} [Fintype κ]
    (x : EuclideanSpace ℂ (ι × κ)) :
    schmidtRank x = (bipartiteMatrix x).rank := by
  rfl

/-- `schmidtRank x` is bounded above by the left Hilbert space dimension `|ι|`. -/
theorem schmidtRank_le_card_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : EuclideanSpace ℂ (ι × κ)) :
    schmidtRank x ≤ Fintype.card ι :=
  Matrix.rank_le_card_height (bipartiteMatrix x)

/-- A **tensor product decomposition** (`eq:tensorprod`) of `x ∈ ℂ^{ι × κ}` into `r` terms:
`x = ∑ i : Fin r, α i • (v i ⊗ w i)`. -/
def IsTensorProductDecomp {ι κ : Type*} (x : EuclideanSpace ℂ (ι × κ)) (r : ℕ)
    (α : Fin r → ℂ) (v : Fin r → EuclideanSpace ℂ ι) (w : Fin r → EuclideanSpace ℂ κ) : Prop :=
  x = ∑ i : Fin r, α i • Cslib.Quantum.prodState (v i) (w i)

/-- Characterization of `IsTensorProductDecomp`. -/
theorem isTensorProductDecomp_iff {ι κ : Type*} (x : EuclideanSpace ℂ (ι × κ)) (r : ℕ)
    (α : Fin r → ℂ) (v : Fin r → EuclideanSpace ℂ ι) (w : Fin r → EuclideanSpace ℂ κ) :
    IsTensorProductDecomp x r α v w ↔
      x = ∑ i : Fin r, α i • Cslib.Quantum.prodState (v i) (w i) := by
  rfl

/-- A **Schmidt decomposition** (`eq:tensorprod`) of `x ∈ ℂ^{ι × κ}`: a tensor product
decomposition with orthonormal `v`, orthonormal `w`, and all coefficients `α i` nonzero. -/
def IsSchmidtDecomp {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : EuclideanSpace ℂ (ι × κ)) (r : ℕ)
    (α : Fin r → ℂ) (v : Fin r → EuclideanSpace ℂ ι) (w : Fin r → EuclideanSpace ℂ κ) : Prop :=
  IsTensorProductDecomp x r α v w ∧ Orthonormal ℂ v ∧ Orthonormal ℂ w ∧ ∀ i, α i ≠ 0

/-- Characterization of `IsSchmidtDecomp`. -/
theorem isSchmidtDecomp_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : EuclideanSpace ℂ (ι × κ)) (r : ℕ)
    (α : Fin r → ℂ) (v : Fin r → EuclideanSpace ℂ ι) (w : Fin r → EuclideanSpace ℂ κ) :
    IsSchmidtDecomp x r α v w ↔
      IsTensorProductDecomp x r α v w ∧ Orthonormal ℂ v ∧ Orthonormal ℂ w ∧ ∀ i, α i ≠ 0 := by
  rfl

/-- The reduced density matrix `Tr_κ(|x⟩⟨x|)` equals `A * Aᴴ` for `A = bipartiteMatrix x`. -/
theorem partialTraceRight_pureState_eq_bipartiteMatrix_mul_conj {ι κ : Type*} [Fintype κ]
    (x : EuclideanSpace ℂ (ι × κ)) :
    Cslib.Quantum.partialTraceRight (Cslib.Quantum.pureState x) =
      bipartiteMatrix x * (bipartiteMatrix x)ᴴ := by
  ext i₁ i₂
  simp [Cslib.Quantum.partialTraceRight_apply, Cslib.Quantum.pureState_apply, Matrix.mul_apply,
    conjTranspose_apply, bipartiteMatrix]

private theorem rank_conjTranspose_mul_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) :
    (Aᴴ * A).rank = A.rank := by
  classical
  have hker : LinearMap.ker (Aᴴ * A).mulVecLin = LinearMap.ker A.mulVecLin := by
    ext z
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro h
      have h0 : star z ⬝ᵥ ((Aᴴ * A) *ᵥ z) = 0 := by rw [h, dotProduct_zero]
      have hsum : (star z ⬝ᵥ ((Aᴴ * A) *ᵥ z)).re = ∑ i : ι, ‖(A *ᵥ z) i‖ ^ 2 := by
        have heq : star z ⬝ᵥ ((Aᴴ * A) *ᵥ z) = star (A *ᵥ z) ⬝ᵥ (A *ᵥ z) := by
          rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
        rw [heq, dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re]
      rw [h0, Complex.zero_re] at hsum
      funext i
      have hi : ‖(A *ᵥ z) i‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hsum.symm i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    · intro h
      rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  have hr1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hr2 := LinearMap.finrank_range_add_finrank_ker (Aᴴ * A).mulVecLin
  change A.rank + Module.finrank ℂ (LinearMap.ker A.mulVecLin) = _ at hr1
  change (Aᴴ * A).rank + Module.finrank ℂ (LinearMap.ker (Aᴴ * A).mulVecLin) = _ at hr2
  rw [hker] at hr2
  omega

private theorem rank_self_mul_conjTranspose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) :
    (A * Aᴴ).rank = A.rank := by
  have h1 : (A * Aᴴ).rank = ((A * Aᴴ)ᴴ * (A * Aᴴ)).rank :=
    (rank_conjTranspose_mul_self (A * Aᴴ)).symm
  have h2 : (A * Aᴴ)ᴴ * (A * Aᴴ) = A * (Aᴴ * A) * Aᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hle1 : (A * Aᴴ).rank ≤ (Aᴴ * A).rank := by
    rw [h1, h2]
    exact (Matrix.rank_mul_le_left (A * (Aᴴ * A)) Aᴴ).trans
      (Matrix.rank_mul_le_right A (Aᴴ * A))
  have h3 : (Aᴴ * A).rank = ((Aᴴ * A)ᴴ * (Aᴴ * A)).rank :=
    (rank_conjTranspose_mul_self (Aᴴ * A)).symm
  have h4 : (Aᴴ * A)ᴴ * (Aᴴ * A) = Aᴴ * (A * Aᴴ) * A := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hle2 : (Aᴴ * A).rank ≤ (A * Aᴴ).rank := by
    rw [h3, h4]
    exact (Matrix.rank_mul_le_left (Aᴴ * (A * Aᴴ)) A).trans
      (Matrix.rank_mul_le_right Aᴴ (A * Aᴴ))
  have h5 := rank_conjTranspose_mul_self A
  omega

private theorem rank_diagonal_eq_card_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) :
    (Matrix.diagonal d).rank = #{i : ι | d i ≠ 0} := by
  rw [Matrix.rank_eq_finrank_span_cols]
  let S : Finset ι := Finset.univ.filter fun i => d i ≠ 0
  have hspan : Submodule.span ℂ (Set.range (Matrix.diagonal d).col) =
      Submodule.span ℂ (Set.range fun i : ↥S => Pi.single (M := fun _ => ℂ) i.1 (1 : ℂ)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : d j = 0
      · have hcol : (Matrix.diagonal d).col j = 0 := by
          ext i
          by_cases hij : i = j
          · subst hij; simp [Matrix.col, Matrix.diagonal, hj]
          · simp [Matrix.col, Matrix.diagonal, hij]
        rw [hcol]
        exact Submodule.zero_mem _
      · have hcol : (Matrix.diagonal d).col j = d j • Pi.single (M := fun _ => ℂ) j (1 : ℂ) := by
          ext i
          by_cases hij : i = j
          · subst hij; simp [Matrix.col, Matrix.diagonal]
          · simp [Matrix.col, Matrix.diagonal, hij]
        rw [hcol]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hj⟩⟩, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      have hjne : d j ≠ 0 := (Finset.mem_filter.mp hj).2
      have hcol : Pi.single (M := fun _ => ℂ) j (1 : ℂ) = (d j)⁻¹ • (Matrix.diagonal d).col j := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [Matrix.col, Matrix.diagonal, hjne]
        · simp [Matrix.col, Matrix.diagonal, hij]
      dsimp only
      rw [hcol]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [hspan]
  have hli : LinearIndependent ℂ (fun i : ↥S => Pi.single (M := fun _ => ℂ) i.1 (1 : ℂ)) := by
    have hstd := (Pi.basisFun ℂ ι).linearIndependent.comp (fun i : ↥S => i.1) Subtype.val_injective
    simpa [Function.comp_def, Pi.basisFun_apply] using hstd
  rw [finrank_span_eq_card hli, Fintype.card_coe]

private theorem rank_eq_card_eigenvalues_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    H.rank = #{i : ι | hH.eigenvalues i ≠ 0} := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let D : Matrix ι ι ℂ := Matrix.diagonal (Complex.ofReal ∘ hH.eigenvalues)
  have hspec : H = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hH.spectral_theorem
  have hU1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hD : D = Uᴴ * H * U := by
    rw [hspec]
    simp only [← Matrix.mul_assoc, hU1, Matrix.one_mul]
    rw [Matrix.mul_assoc, hU1, Matrix.mul_one]
  have hle1 : H.rank ≤ D.rank := by
    rw [hspec]
    exact (Matrix.rank_mul_le_left (U * D) Uᴴ).trans (Matrix.rank_mul_le_right U D)
  have hle2 : D.rank ≤ H.rank := by
    rw [hD]
    exact (Matrix.rank_mul_le_left (Uᴴ * H) U).trans (Matrix.rank_mul_le_right Uᴴ H)
  have hrank : H.rank = D.rank := le_antisymm hle1 hle2
  rw [hrank, rank_diagonal_eq_card_ne_zero]
  congr 1
  ext i
  simp [Complex.ofReal_eq_zero]

/-- **Lemma `schmidt rank` (Part 1)**: every tensor product decomposition of `x` has at least
`schmidtRank x` terms. -/
theorem schmidtRank_le_of_isTensorProductDecomp {ι κ : Type*} [Fintype κ]
    {x : EuclideanSpace ℂ (ι × κ)} {r : ℕ} {α : Fin r → ℂ}
    {v : Fin r → EuclideanSpace ℂ ι} {w : Fin r → EuclideanSpace ℂ κ}
    (hx : IsTensorProductDecomp x r α v w) :
    schmidtRank x ≤ r := by
  classical
  unfold schmidtRank
  rw [Matrix.rank_eq_finrank_span_cols]
  have hsub : Submodule.span ℂ (Set.range (bipartiteMatrix x).col) ≤
      Submodule.span ℂ (Set.range fun j : Fin r => (v j).ofLp) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hcol : (bipartiteMatrix x).col k =
        ∑ j : Fin r, (α j * (w j).ofLp k) • (v j).ofLp := by
      ext i
      have hxi : x.ofLp (i, k) =
          ∑ j : Fin r, α j * ((v j).ofLp i * (w j).ofLp k) := by
        rw [hx]
        simp [WithLp.ofLp_sum, Finset.sum_apply, Cslib.Quantum.prodState_apply]
      simp only [Matrix.col_apply, bipartiteMatrix_apply, hxi, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hcol]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hrange : Set.range (fun j : Fin r => (v j).ofLp) =
      ↑(Finset.univ.image fun j : Fin r => (v j).ofLp) := by
    ext y; simp
  have : Module.Finite ℂ ↥(Submodule.span ℂ (Set.range fun j : Fin r => (v j).ofLp)) :=
    Module.Finite.span_of_finite ℂ (Set.finite_range _)
  refine (Submodule.finrank_mono hsub).trans ?_
  rw [hrange]
  refine (finrank_span_le_card _).trans ?_
  have hto : (↑(Finset.univ.image fun j : Fin r => (v j).ofLp) : Set (ι → ℂ)).toFinset =
      Finset.univ.image fun j : Fin r => (v j).ofLp := by
    ext y; simp
  rw [hto]
  exact Finset.card_image_le.trans (by simp)

/-- **Lemma `schmidt rank` (Part 2)**: if `{v_a}` and `{w_b}` are orthonormal bases of `ℂ^ι` and
`ℂ^κ` and `x = ∑_{a, b} M_{a, b} (v_a ⊗ w_b)`, then `schmidtRank x = M.rank`. -/
theorem schmidtRank_eq_rank_of_orthonormalBasis {ι κ α β : Type*}
    [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
    (v : OrthonormalBasis α ℂ (EuclideanSpace ℂ ι))
    (w : OrthonormalBasis β ℂ (EuclideanSpace ℂ κ))
    (M : Matrix α β ℂ) (x : EuclideanSpace ℂ (ι × κ))
    (hx : x = ∑ a : α, ∑ b : β, M a b • Cslib.Quantum.prodState (v a) (w b)) :
    schmidtRank x = M.rank := by
  classical
  let Uv : Matrix ι α ℂ := Matrix.of fun i a => (v a).ofLp i
  let Uw : Matrix κ β ℂ := Matrix.of fun k b => (w b).ofLp k
  have hUv : Uvᴴ * Uv = 1 := by
    ext a₁ a₂
    have horth := (orthonormal_iff_ite.mp v.orthonormal) a₁ a₂
    simpa [Uv, Matrix.mul_apply, conjTranspose_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Matrix.one_apply, mul_comm] using horth
  have hUw : Uwᵀ * (Uwᴴ)ᵀ = 1 := by
    have hUw' : Uwᴴ * Uw = 1 := by
      ext b₁ b₂
      have horth := (orthonormal_iff_ite.mp w.orthonormal) b₁ b₂
      simpa [Uw, Matrix.mul_apply, conjTranspose_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Matrix.one_apply, mul_comm] using horth
    rw [← Matrix.transpose_mul, hUw', Matrix.transpose_one]
  have hmat : bipartiteMatrix x = Uv * M * Uwᵀ := by
    ext i k
    have hxi : x.ofLp (i, k) = ∑ a : α, ∑ b : β, M a b * ((v a).ofLp i * (w b).ofLp k) := by
      rw [hx]
      simp [WithLp.ofLp_sum, Finset.sum_apply, Cslib.Quantum.prodState_apply]
    simp only [bipartiteMatrix_apply, hxi, Matrix.mul_apply, transpose_apply, Uv, Uw,
      Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hM : M = Uvᴴ * bipartiteMatrix x * (Uwᴴ)ᵀ := by
    rw [hmat]
    simp only [← Matrix.mul_assoc, hUv, Matrix.one_mul]
    rw [Matrix.mul_assoc, hUw, Matrix.mul_one]
  unfold schmidtRank
  apply le_antisymm
  · rw [hmat]
    exact (Matrix.rank_mul_le_left (Uv * M) Uwᵀ).trans (Matrix.rank_mul_le_right Uv M)
  · rw [hM]
    exact (Matrix.rank_mul_le_left (Uvᴴ * bipartiteMatrix x) (Uwᴴ)ᵀ).trans
      (Matrix.rank_mul_le_right Uvᴴ (bipartiteMatrix x))

/-- **Existence of a Schmidt decomposition** (`eq:tensorprod`): every bipartite vector `x` admits
a Schmidt decomposition of length `schmidtRank x` with strictly positive real coefficients. -/
theorem exists_schmidtDecomp {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : EuclideanSpace ℂ (ι × κ)) :
    ∃ (α : Fin (schmidtRank x) → ℂ)
      (v : Fin (schmidtRank x) → EuclideanSpace ℂ ι)
      (w : Fin (schmidtRank x) → EuclideanSpace ℂ κ),
      IsSchmidtDecomp x (schmidtRank x) α v w ∧
      (∀ i, 0 < (α i).re ∧ (α i).im = 0) := by
  classical
  let A : Matrix ι κ ℂ := bipartiteMatrix x
  have hAA_psd : (A * Aᴴ).PosSemidef := posSemidef_self_mul_conjTranspose A
  have hAA_herm : (A * Aᴴ).IsHermitian := hAA_psd.isHermitian
  let u := hAA_herm.eigenvectorBasis
  let ev := hAA_herm.eigenvalues
  let S : Finset ι := Finset.univ.filter fun a => ev a ≠ 0
  have hcard : #S = schmidtRank x := by
    unfold schmidtRank
    rw [← rank_self_mul_conjTranspose A, rank_eq_card_eigenvalues_ne_zero hAA_herm]
  let e : Fin (schmidtRank x) ≃ ↥S := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  have hev_pos : ∀ a : ↥S, 0 < ev a.1 := fun a =>
    lt_of_le_of_ne (hAA_psd.eigenvalues_nonneg a.1) (Ne.symm (Finset.mem_filter.mp a.2).2)
  let σ : Fin (schmidtRank x) → ℝ := fun j => Real.sqrt (ev (e j).1)
  have hσ_pos : ∀ j, 0 < σ j := fun j => Real.sqrt_pos.mpr (hev_pos (e j))
  let α : Fin (schmidtRank x) → ℂ := fun j => (σ j : ℂ)
  let v : Fin (schmidtRank x) → EuclideanSpace ℂ ι := fun j => u (e j).1
  let w : Fin (schmidtRank x) → EuclideanSpace ℂ κ := fun j =>
    ((σ j)⁻¹ : ℂ) • WithLp.toLp 2 fun k => star ((Aᴴ *ᵥ (u (e j).1).ofLp) k)
  have hv_orth : Orthonormal ℂ v :=
    u.orthonormal.comp (fun j => (e j).1) fun j₁ j₂ h => e.injective (Subtype.ext h)
  have hinner_Au : ∀ a b : ι,
      inner ℂ (WithLp.toLp 2 (Aᴴ *ᵥ (u a).ofLp)) (WithLp.toLp 2 (Aᴴ *ᵥ (u b).ofLp)) =
        (ev b : ℂ) * inner ℂ (u a) (u b) := fun a b => by
    have heig := hAA_herm.mulVec_eigenvectorBasis b
    have hmul : (A * Aᴴ) *ᵥ (u b).ofLp = (ev b : ℂ) • (u b).ofLp := by
      simpa [u, ev] using heig
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
    have hstar : star (Aᴴ *ᵥ (u a).ofLp) = star (u a).ofLp ᵥ* A := by
      ext k
      simp [Matrix.mulVec, Matrix.vecMul, dotProduct, conjTranspose_apply, mul_comm]
    have h1 : ∑ k : κ, (Aᴴ *ᵥ (u b).ofLp) k * star ((Aᴴ *ᵥ (u a).ofLp) k) =
        star (u a).ofLp ⬝ᵥ ((A * Aᴴ) *ᵥ (u b).ofLp) := by
      have hvec : star (Aᴴ *ᵥ (u a).ofLp) ⬝ᵥ (Aᴴ *ᵥ (u b).ofLp) =
          star (u a).ofLp ⬝ᵥ ((A * Aᴴ) *ᵥ (u b).ofLp) := by
        rw [hstar, ← dotProduct_mulVec, Matrix.mulVec_mulVec]
      rw [← hvec]
      simp only [dotProduct, Pi.star_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [h1, hmul]
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hw_orth : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    have hconj_inner : inner ℂ (w j₁) (w j₂) =
        ((σ j₁)⁻¹ : ℂ) * ((σ j₂)⁻¹ : ℂ) *
          star (inner ℂ (WithLp.toLp 2 (Aᴴ *ᵥ (u (e j₁).1).ofLp))
            (WithLp.toLp 2 (Aᴴ *ᵥ (u (e j₂).1).ofLp))) := by
      change inner ℂ
          (((σ j₁)⁻¹ : ℂ) • WithLp.toLp 2 fun k => star ((Aᴴ *ᵥ (u (e j₁).1).ofLp) k))
          (((σ j₂)⁻¹ : ℂ) • WithLp.toLp 2 fun k => star ((Aᴴ *ᵥ (u (e j₂).1).ofLp) k)) = _
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_inv₀,
        Complex.star_def, Complex.conj_ofReal, ← mul_assoc]
      congr 1
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
        Complex.star_def, map_sum, map_mul]
    rw [hconj_inner, hinner_Au, (orthonormal_iff_ite.mp u.orthonormal)]
    by_cases h : j₁ = j₂
    · subst h
      have hne : (σ j₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hσ_pos j₁).ne'
      have hsq : (ev (e j₁).1 : ℂ) = (σ j₁ : ℂ) * (σ j₁ : ℂ) := by
        dsimp only [σ]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hev_pos (e j₁)).le]
      simp only [↓reduceIte, mul_one, Complex.star_def, hsq]
      rw [map_mul, Complex.conj_ofReal]
      field_simp [hne]
    · have hne : (e j₁).1 ≠ (e j₂).1 := fun heq => h (e.injective (Subtype.ext heq))
      simp [h, hne]
  have hzero_out : ∀ a : ι, a ∉ S → ∀ k : κ, (Aᴴ *ᵥ (u a).ofLp) k = 0 := by
    intro a ha
    have hev0 : ev a = 0 := by
      by_contra hne
      exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have hnorm0 : ‖WithLp.toLp 2 (Aᴴ *ᵥ (u a).ofLp)‖ ^ 2 = 0 := by
      have hinner := hinner_Au a a
      rw [hev0, Complex.ofReal_zero, zero_mul, inner_self_eq_norm_sq_to_K] at hinner
      exact Complex.ofReal_eq_zero.mp (by simpa [Complex.ofReal_pow] using hinner)
    intro k
    have hvec0 : WithLp.toLp 2 (Aᴴ *ᵥ (u a).ofLp) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    exact congrFun (congrArg WithLp.ofLp hvec0) k
  have hdecomp : IsTensorProductDecomp x (schmidtRank x) α v w := by
    ext ⟨i, k⟩
    let colk : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i' => A i' k
    have hexp := u.sum_repr' colk
    have hcol_i : x.ofLp (i, k) = ∑ a : ι, inner ℂ (u a) colk * (u a).ofLp i := by
      have h1 := congrArg (fun z : EuclideanSpace ℂ ι => z.ofLp i) hexp.symm
      simpa [colk, WithLp.ofLp_sum, Finset.sum_apply, A] using h1
    have hinner_col : ∀ a : ι, inner ℂ (u a) colk = star ((Aᴴ *ᵥ (u a).ofLp) k) := fun a => by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, colk,
        Matrix.mulVec, conjTranspose_apply, star_sum, star_mul', star_star]
    rw [hcol_i]
    simp_rw [hinner_col]
    have hsum_S : ∑ a : ι, star ((Aᴴ *ᵥ (u a).ofLp) k) * (u a).ofLp i =
        ∑ a ∈ S, star ((Aᴴ *ᵥ (u a).ofLp) k) * (u a).ofLp i := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun a _ ha => ?_).symm
      rw [hzero_out a ha k, star_zero, zero_mul]
    rw [hsum_S, ← Finset.sum_coe_sort S, ← e.sum_comp]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Cslib.Quantum.prodState_apply, α, v, w]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hσ_pos j).ne'
    field_simp [hne]
  refine ⟨α, v, w, ⟨hdecomp, hv_orth, hw_orth, fun j => ?_⟩, fun j => ?_⟩
  · exact Complex.ofReal_ne_zero.mpr (hσ_pos j).ne'
  · exact ⟨hσ_pos j, rfl⟩

/-- Every Schmidt decomposition of `x` has length exactly `schmidtRank x`. -/
theorem isSchmidtDecomp_card_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x : EuclideanSpace ℂ (ι × κ)} {r : ℕ} {α : Fin r → ℂ}
    {v : Fin r → EuclideanSpace ℂ ι} {w : Fin r → EuclideanSpace ℂ κ}
    (h : IsSchmidtDecomp x r α v w) :
    r = schmidtRank x := by
  obtain ⟨hdec, hv, hw, hα⟩ := h
  apply le_antisymm _ (schmidtRank_le_of_isTensorProductDecomp hdec)
  unfold schmidtRank
  rw [Matrix.rank_eq_finrank_span_cols]
  have hsub : Submodule.span ℂ (Set.range fun j : Fin r => (v j).ofLp) ≤
      Submodule.span ℂ (Set.range (bipartiteMatrix x).col) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hmul : (bipartiteMatrix x) *ᵥ (star (w j).ofLp) = α j • (v j).ofLp := by
      ext i
      have hxi : ∀ k, (bipartiteMatrix x) i k =
          ∑ l : Fin r, α l * ((v l).ofLp i * (w l).ofLp k) := fun k => by
        rw [bipartiteMatrix_apply, hdec]
        simp [WithLp.ofLp_sum, Finset.sum_apply, Cslib.Quantum.prodState_apply]
      simp only [Matrix.mulVec, dotProduct, hxi, Pi.star_apply, Finset.sum_mul, Pi.smul_apply,
        smul_eq_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ l : Fin r,
          ∑ k : κ, α l * ((v l).ofLp i * (w l).ofLp k) * star ((w j).ofLp k) =
            α l * (v l).ofLp i * inner ℂ (w j) (w l) := fun l => by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by simp only [Pi.star_apply]; ring
      calc
        ∑ l : Fin r, ∑ k : κ, α l * ((v l).ofLp i * (w l).ofLp k) * star ((w j).ofLp k)
            = ∑ l : Fin r, α l * (v l).ofLp i * (if j = l then (1 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hterm l, (orthonormal_iff_ite.mp hw) j l]
        _ = α j * (v j).ofLp i := by simp
    have hmem : (bipartiteMatrix x) *ᵥ (star (w j).ofLp) ∈
        Submodule.span ℂ (Set.range (bipartiteMatrix x).col) := by
      have hexp : (bipartiteMatrix x) *ᵥ (star (w j).ofLp) =
          ∑ k : κ, star ((w j).ofLp k) • (bipartiteMatrix x).col k := by
        ext i; simp [Matrix.mulVec, dotProduct, Matrix.col, mul_comm]
      rw [hexp]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [hmul] at hmem
    have hinv := Submodule.smul_mem _ (α j)⁻¹ hmem
    rwa [inv_smul_smul₀ (hα j)] at hinv
  have hli : LinearIndependent ℂ (fun j : Fin r => (v j).ofLp) := by
    have hliE := hv.linearIndependent
    rw [Fintype.linearIndependent_iff] at hliE ⊢
    intro g hg
    apply hliE g
    ext i
    simpa [WithLp.ofLp_sum, Finset.sum_apply] using congrFun hg i
  have hfin := finrank_span_eq_card hli
  rw [Fintype.card_fin] at hfin
  exact hfin ▸ Submodule.finrank_mono hsub

/-- **Lemma `schmidt rank` (Part 3)**: the von Neumann entanglement entropy of a unit bipartite
state `x` is at most `log₂ (schmidtRank x)`. -/
theorem vonNeumannEntropy_le_logb_schmidtRank {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {x : EuclideanSpace ℂ (ι × κ)} (hx : ‖x‖ = 1) :
    vonNeumannEntropy (Cslib.Quantum.partialTraceRight (Cslib.Quantum.pureState x)) ≤
      Real.logb 2 (schmidtRank x) := by
  classical
  let ρ := Cslib.Quantum.partialTraceRight (Cslib.Quantum.pureState x)
  have hρ_dm : Cslib.Quantum.IsDensityMatrix ρ :=
    (Cslib.Quantum.isDensityMatrix_pureState hx).partialTraceRight
  have hρ_herm : ρ.IsHermitian := hρ_dm.posSemidef.isHermitian
  let ev := hρ_herm.eigenvalues
  let S : Finset ι := Finset.univ.filter fun a => ev a ≠ 0
  have hS_card : #S = schmidtRank x := by
    unfold schmidtRank
    have hρeq : ρ = bipartiteMatrix x * (bipartiteMatrix x)ᴴ :=
      partialTraceRight_pureState_eq_bipartiteMatrix_mul_conj x
    rw [← rank_self_mul_conjTranspose (bipartiteMatrix x), ← hρeq,
      rank_eq_card_eigenvalues_ne_zero hρ_herm]
  have hsum_ev : ∑ a : ι, ev a = 1 := by
    have ht := hρ_herm.trace_eq_sum_eigenvalues
    rw [hρ_dm.trace_eq_one] at ht
    have hre := congrArg Complex.re ht
    simpa [Complex.re_sum] using hre.symm
  have hsum_S : ∑ a ∈ S, ev a = 1 := by
    rw [← hsum_ev]
    refine Finset.sum_subset (Finset.subset_univ S) fun a _ ha => ?_
    by_contra hne
    exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  have hS_pos : 0 < #S := by
    by_contra h0
    have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
    rw [hSe, Finset.sum_empty] at hsum_S
    norm_num at hsum_S
  have hr_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS_pos
  have hterm : ∀ a ∈ S, -(ev a * Real.log (ev a)) ≤
      ev a * Real.log (#S : ℝ) + (1 / (#S : ℝ) - ev a) := by
    intro a ha
    have hev_pos : 0 < ev a :=
      lt_of_le_of_ne (hρ_dm.posSemidef.eigenvalues_nonneg a) (Ne.symm (Finset.mem_filter.mp ha).2)
    have hratio_pos : 0 < (1 / (#S : ℝ)) / ev a := div_pos (div_pos one_pos hr_pos) hev_pos
    have hlog := Real.log_le_sub_one_of_pos hratio_pos
    rw [Real.log_div (div_pos one_pos hr_pos).ne' hev_pos.ne', one_div, Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hev_pos.le
    have hcancel : ev a * ((#S : ℝ)⁻¹ / ev a - 1) = 1 / (#S : ℝ) - ev a := by
      field_simp [hev_pos.ne']
    rw [hcancel] at hmul
    linarith
  have hsum_log : -(∑ a : ι, ev a * Real.log (ev a)) ≤ Real.log (#S : ℝ) := by
    have hsum_eq : ∑ a : ι, ev a * Real.log (ev a) = ∑ a ∈ S, ev a * Real.log (ev a) := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun a _ ha => ?_).symm
      have h0 : ev a = 0 := by
        by_contra hne; exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp [h0]
    rw [hsum_eq, ← Finset.sum_neg_distrib]
    calc
      ∑ a ∈ S, -(ev a * Real.log (ev a))
          ≤ ∑ a ∈ S, (ev a * Real.log (#S : ℝ) + (1 / (#S : ℝ) - ev a)) :=
        Finset.sum_le_sum hterm
      _ = (∑ a ∈ S, ev a) * Real.log (#S : ℝ) + (#S : ℝ) * (1 / (#S : ℝ)) - ∑ a ∈ S, ev a := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          Finset.sum_const, nsmul_eq_mul]
        ring
      _ = Real.log (#S : ℝ) := by
        rw [hsum_S]
        field_simp [hr_pos.ne']
        ring
  rw [vonNeumannEntropy_eq_neg_sum_eigenvalues hρ_herm]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrew : -∑ a : ι, ev a * Real.logb 2 (ev a) =
      (-(∑ a : ι, ev a * Real.log (ev a))) / Real.log 2 := by
    simp only [Real.logb, ← mul_div_assoc, ← Finset.sum_div, neg_div]
  rw [hrew, Real.logb, ← hS_card]
  exact div_le_div_of_nonneg_right hsum_log hlog2.le

/-- **Qubit-cut von Neumann entropy bound**: for any unit `n`-qubit state `ψ` and any subset of
qubits `S`, `vonNeumannEntropy (reducedState S (pureState ψ)) ≤ log₂ (schmidtRank ψ_S)`. -/
theorem vonNeumannEntropy_reducedState_le_logb_of_decomp {n r : ℕ} (S : Finset (Fin n))
    {ψ : Cslib.Quantum.Qubits n} (hψ : ‖ψ‖ = 1)
    {α : Fin r → ℂ}
    {v : Fin r → EuclideanSpace ℂ ({i : Fin n // i ∈ S} → Bool)}
    {w : Fin r → EuclideanSpace ℂ ({i : Fin n // i ∉ S} → Bool)}
    (hdec : IsTensorProductDecomp
      (WithLp.toLp 2 fun p => ψ.ofLp ((qubitSplitEquiv S).symm p)) r α v w) :
    vonNeumannEntropy (reducedState S (Cslib.Quantum.pureState ψ)) ≤ Real.logb 2 r := by
  let x : EuclideanSpace ℂ (({i : Fin n // i ∈ S} → Bool) × ({i : Fin n // i ∉ S} → Bool)) :=
    WithLp.toLp 2 fun p => ψ.ofLp ((qubitSplitEquiv S).symm p)
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact (qubitSplitEquiv S).symm.sum_comp fun y => ‖ψ.ofLp y‖ ^ 2
    rw [hψ, one_pow] at hsq
    nlinarith [norm_nonneg x]
  have hred : reducedState S (Cslib.Quantum.pureState ψ) =
      Cslib.Quantum.partialTraceRight (Cslib.Quantum.pureState x) := by
    ext a₁ a₂
    simp [reducedState_apply, Cslib.Quantum.partialTraceRight_apply, Cslib.Quantum.pureState_apply,
      x]
  have hle := schmidtRank_le_of_isTensorProductDecomp hdec
  have hpos : 0 < schmidtRank x := by
    by_contra h0
    have hr0 : schmidtRank x = 0 := Nat.eq_zero_of_not_pos h0
    obtain ⟨α', v', w', ⟨hd', -, -, -⟩, -⟩ := exists_schmidtDecomp x
    have hx0 : x = 0 := by
      rw [hd']
      exact Finset.sum_eq_zero fun i _ => (hr0 ▸ i).elim0
    rw [hx0, norm_zero] at hx_norm
    norm_num at hx_norm
  rw [hred]
  refine (vonNeumannEntropy_le_logb_schmidtRank hx_norm).trans ?_
  exact Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hle)


end Papers.arxiv_2507_18796
