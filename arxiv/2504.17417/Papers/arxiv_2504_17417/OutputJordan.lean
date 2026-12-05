module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Peruzzo, Giacomo Baggio, Francesco
   Ticozzi, "Obtaining Structural Network Controllability with Higher-Order Local Dynamics",
   arXiv:2504.17417 (v1), https://arxiv.org/abs/2504.17417. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17417.Defs
public import PaperLib.Optimization.Control.Controllability.Hautus
public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import TauCeti.LinearAlgebra.End.JordanChain.Basic

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Primary Uncontrollable Decomposition and Nontrivial Jordan-Chain Eigenvectors

This module develops the spectral duality, primary uncontrollable subspace decomposition, and
nontrivial Jordan-chain eigenvector subspace machinery from the first half of Appendix A of
Marco Peruzzo, Giacomo Baggio, and Francesco Ticozzi, *"Obtaining Structural Network
Controllability with Higher-Order Local Dynamics"* (`arXiv:2504.17417`):

1. **Duality and primary decomposition of unobservability**:
   characterizing `IsOutputControllable A B C` via trivial intersection of
   `LinearMap.range Cᵀ.mulVecLin` with `Matrix.unobservableSubmodule Aᵀ Bᵀ`, constructing kernel
   basis matrices `K_C`, decomposing `Matrix.unobservableSubmodule Aᵀ Bᵀ` over algebraically
   closed fields as an internal direct sum of minimal-polynomial primary uncontrollable subspaces
   `primaryUncontrollableSubspace A B μ`, and deriving the Danhane–Lohéac–Jungers spectral
   criterion.
2. **Nontrivial Jordan-chain eigenvector subspace**:
   defining `nontrivialJordanEigenvectorSubspace A`, establishing its equivalence with generalized
   eigenvector top images and length-`≥ 2` `Module.End.JordanChainBasis` eigenvectors of `Aᵀ`,
   and proving it vanishes if and only if `A` is semisimple (diagonalizable over algebraically
   closed fields, and preserved under field extensions of perfect fields).

## Main declarations

- `Papers.arxiv_2504_17417.isOutputControllable_iff_inf_unobservableSubmodule_eq_bot`,
  `Papers.arxiv_2504_17417.exists_matrix_range_eq_ker`,
  `Papers.arxiv_2504_17417.range_transpose_eq_ker_transpose_of_range_eq_ker`.
- `Papers.arxiv_2504_17417.eigSet`, `Papers.arxiv_2504_17417.minpolyMult`,
  `Papers.arxiv_2504_17417.primaryUncontrollableSubspace`,
  `Papers.arxiv_2504_17417.unobservableSubmodule_eq_iSup_primaryUncontrollableSubspace`,
  `Papers.arxiv_2504_17417.isOutputControllable_iff_inf_iSup_primaryUncontrollable_eq_bot`.
- `Papers.arxiv_2504_17417.nontrivialJordanEigenvectorSubspace`,
  `Papers.arxiv_2504_17417.nontrivialJordanEigenvectorSubspace_eq_span_pow_mulVec`,
  `Papers.arxiv_2504_17417.ker_inf_range_sub_eq_map_jordanChainBasis`,
  `Papers.arxiv_2504_17417.nontrivialJordanEigenvectorSubspace_eq_bot_of_isSemisimple`,
  `Papers.arxiv_2504_17417.nontrivialJordanEigenvectorSubspace_eq_bot_iff_isSemisimple`.

## Source correspondence

- Appendix A, preamble and Danhane–Lohéac–Jungers criterion:
  `nontrivialJordanEigenvectorSubspace`,
  `nontrivialJordanEigenvectorSubspace_eq_span_pow_mulVec`,
  `ker_inf_range_sub_eq_map_jordanChainBasis`,
  `isOutputControllable_iff_inf_iSup_primaryUncontrollable_eq_bot`,
  `nontrivialJordanEigenvectorSubspace_eq_bot_of_isSemisimple`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_17417

open scoped Matrix Polynomial

/-! ### 1. Duality, Kernel Matrices, and Primary Decomposition of Unobservability -/

section DualityAndKernel

variable {K L V U P Q : Type*} [Field K] [Field L] [Fintype V]

private lemma ker_comp_eq_bot_iff_range_inf_ker_eq_bot {M₁ M₂ M₃ : Type*}
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    [AddCommGroup M₃] [Module K M₃] (f : M₂ →ₗ[K] M₃) (g : M₁ →ₗ[K] M₂)
    (hg : Function.Injective g) :
    LinearMap.ker (f.comp g) = ⊥ ↔ LinearMap.range g ⊓ LinearMap.ker f = ⊥ := by
  constructor
  · intro h; rw [eq_bot_iff]; rintro y ⟨⟨x, rfl⟩, hyf⟩
    have hx : x ∈ LinearMap.ker (f.comp g) := hyf; rw [h, Submodule.mem_bot] at hx; simp [hx]
  · intro h; rw [eq_bot_iff]; intro x hx
    have hy : g x ∈ LinearMap.range g ⊓ LinearMap.ker f := ⟨⟨x, rfl⟩, hx⟩
    rw [h, Submodule.mem_bot] at hy
    exact (Submodule.mem_bot K).mpr (hg (hy.trans (map_zero g).symm))

/-- Over any field, for `M : Matrix V Q K` and a full row-rank matrix `C : Matrix P V K`
(`C.rank = |P|`), `C * M` has full row rank `|P|` iff `Im Cᵀ ∩ ker Mᵀ = {0}`. -/
theorem rank_mul_eq_card_iff_range_transpose_inf_ker_transpose_eq_bot [Fintype P] [Fintype Q]
    {C : Matrix P V K} (hC : C.rank = Fintype.card P) (M : Matrix V Q K) :
    (C * M).rank = Fintype.card P ↔
      LinearMap.range C.transpose.mulVecLin ⊓ LinearMap.ker M.transpose.mulVecLin = ⊥ := by
  have hC_inj : Function.Injective C.transpose.mulVec := by
    rw [← Matrix.rank_eq_card_iff_mulVec_injective, Matrix.rank_transpose, hC]
  rw [← Matrix.rank_transpose, Matrix.transpose_mul, Matrix.rank_eq_card_iff_mulVec_injective]
  change Function.Injective (M.transpose * C.transpose).mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot, Matrix.mulVecLin_mul]
  exact ker_comp_eq_bot_iff_range_inf_ker_eq_bot M.transpose.mulVecLin C.transpose.mulVecLin hC_inj

/-- Over any field, when `C` has full row rank `|P|`, `(A, B, C)` is output controllable iff
`Im Cᵀ` intersects the unobservable subspace of `(Aᵀ, Bᵀ)` trivially. -/
theorem isOutputControllable_iff_inf_unobservableSubmodule_eq_bot [DecidableEq V] [Fintype U]
    [Fintype P] {A : Matrix V V K} {B : Matrix V U K} {C : Matrix P V K}
    (hC : C.rank = Fintype.card P) :
    IsOutputControllable A B C ↔
      LinearMap.range C.transpose.mulVecLin ⊓
        Matrix.unobservableSubmodule A.transpose B.transpose = ⊥ := by
  rw [isOutputControllable_iff, outputControllabilityMatrix_def,
    rank_mul_eq_card_iff_range_transpose_inf_ker_transpose_eq_bot hC,
    Matrix.transpose_controllabilityMatrix, Matrix.unobservableSubmodule_eq_ker_observabilityMatrix]

/-- For any full row-rank matrix `C : Matrix P V K`, there exists
`K_C : Matrix V (Fin (|V| - |P|)) K` with `Im K_C = ker C`. -/
theorem exists_matrix_range_eq_ker [Fintype P] {C : Matrix P V K} (hC : C.rank = Fintype.card P) :
    ∃ K_C : Matrix V (Fin (Fintype.card V - Fintype.card P)) K,
      LinearMap.range K_C.mulVecLin = LinearMap.ker C.mulVecLin := by
  have hrk : Module.finrank K (LinearMap.ker C.mulVecLin) = Fintype.card V - Fintype.card P := by
    have hsum := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at hsum
    change C.rank + Module.finrank K (LinearMap.ker C.mulVecLin) = Fintype.card V at hsum; omega
  let b := (Module.finBasis K (LinearMap.ker C.mulVecLin)).reindex (finCongr hrk)
  let K_C : Matrix V (Fin (Fintype.card V - Fintype.card P)) K :=
    Matrix.of fun i j ↦ (b j : V → K) i
  refine ⟨K_C, le_antisymm ?_ ?_⟩
  · rintro _ ⟨u, rfl⟩
    have hu : K_C *ᵥ u = ∑ j, u j • (b j : V → K) := by
      ext i; simp [K_C, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [Matrix.mulVecLin_apply, hu]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (b j).property
  · intro x hx
    have hw : ∑ j, b.repr ⟨x, hx⟩ j • (b j : V → K) = x := by
      simpa only [map_sum, map_smul, Submodule.coe_subtype] using
        congrArg (LinearMap.ker C.mulVecLin).subtype (b.sum_repr ⟨x, hx⟩)
    refine ⟨fun j ↦ b.repr ⟨x, hx⟩ j, ?_⟩
    rw [Matrix.mulVecLin_apply]; ext i
    simpa [K_C, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using congrFun hw i

private lemma mul_eq_zero_of_range_le_ker [Fintype Q] {C : Matrix P V K} {K_C : Matrix V Q K}
    (hle : LinearMap.range K_C.mulVecLin ≤ LinearMap.ker C.mulVecLin) : C * K_C = 0 := by
  classical
  ext p q
  have hp := congrFun (LinearMap.mem_ker.mp (hle ⟨Pi.single q 1, rfl⟩)) p
  have hmul : (C *ᵥ (K_C *ᵥ Pi.single q (1 : K))) p = (C * K_C) p q := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl
  rwa [← hmul]

/-- If `C` has full row rank and `Im K_C = ker C`, then `Im Cᵀ = ker K_Cᵀ`. -/
theorem range_transpose_eq_ker_transpose_of_range_eq_ker [Fintype P] [Fintype Q]
    {C : Matrix P V K} {K_C : Matrix V Q K} (hC : C.rank = Fintype.card P)
    (hKC : LinearMap.range K_C.mulVecLin = LinearMap.ker C.mulVecLin) :
    LinearMap.range C.transpose.mulVecLin = LinearMap.ker K_C.transpose.mulVecLin := by
  have hCK : C * K_C = 0 := mul_eq_zero_of_range_le_ker hKC.le
  have hle : LinearMap.range C.transpose.mulVecLin ≤ LinearMap.ker K_C.transpose.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      ← Matrix.transpose_mul, hCK, Matrix.transpose_zero, Matrix.zero_mulVec]
  have hPV : Fintype.card P ≤ Fintype.card V := hC ▸ C.rank_le_card_width
  have hdim_KC : Module.finrank K (LinearMap.range K_C.transpose.mulVecLin) =
      Fintype.card V - Fintype.card P := by
    change K_C.transpose.rank = Fintype.card V - Fintype.card P; rw [Matrix.rank_transpose]
    change Module.finrank K (LinearMap.range K_C.mulVecLin) = Fintype.card V - Fintype.card P
    rw [hKC]; have hsum := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at hsum
    change C.rank + Module.finrank K (LinearMap.ker C.mulVecLin) = Fintype.card V at hsum; omega
  have hdim_ker : Module.finrank K (LinearMap.ker K_C.transpose.mulVecLin) = Fintype.card P := by
    have hsum := LinearMap.finrank_range_add_finrank_ker K_C.transpose.mulVecLin
    rw [hdim_KC, Module.finrank_fintype_fun_eq_card] at hsum; omega
  have hdim_range : Module.finrank K (LinearMap.range C.transpose.mulVecLin) = Fintype.card P := by
    change C.transpose.rank = Fintype.card P; rw [Matrix.rank_transpose, hC]
  exact Submodule.eq_of_le_of_finrank_eq hle (hdim_range.trans hdim_ker.symm)

/-- Kernel-matrix membership `Im K_C = ker C` is preserved under field extensions `φ : K →+* L`. -/
theorem range_map_eq_ker_map_of_range_eq_ker [Finite P] [Fintype Q] (φ : K →+* L)
    {C : Matrix P V K} {K_C : Matrix V Q K}
    (hKC : LinearMap.range K_C.mulVecLin = LinearMap.ker C.mulVecLin) :
    LinearMap.range (K_C.map φ).mulVecLin = LinearMap.ker (C.map φ).mulVecLin := by
  have hCK : C * K_C = 0 := mul_eq_zero_of_range_le_ker hKC.le
  have hCK_map : C.map φ * K_C.map φ = 0 := by
    ext i j; simpa [Matrix.mul_apply, map_sum, map_mul] using
      congrArg φ (congrFun (congrFun hCK i) j)
  have hle : LinearMap.range (K_C.map φ).mulVecLin ≤ LinearMap.ker (C.map φ).mulVecLin := by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      hCK_map, Matrix.zero_mulVec]
  have hCV : C.rank ≤ Fintype.card V := C.rank_le_card_width
  have hdim_KC : Module.finrank L (LinearMap.range (K_C.map φ).mulVecLin) =
      Fintype.card V - C.rank := by
    change (K_C.map φ).rank = Fintype.card V - C.rank; rw [Matrix.rank_map]
    change Module.finrank K (LinearMap.range K_C.mulVecLin) = Fintype.card V - C.rank; rw [hKC]
    have hsum := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at hsum
    change C.rank + Module.finrank K (LinearMap.ker C.mulVecLin) = Fintype.card V at hsum; omega
  have hdim_ker : Module.finrank L (LinearMap.ker (C.map φ).mulVecLin) =
      Fintype.card V - C.rank := by
    have hsum := LinearMap.finrank_range_add_finrank_ker (C.map φ).mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at hsum
    change (C.map φ).rank + Module.finrank L (LinearMap.ker (C.map φ).mulVecLin) =
      Fintype.card V at hsum
    rw [Matrix.rank_map] at hsum; omega
  exact Submodule.eq_of_le_of_finrank_eq hle (hdim_KC.trans hdim_ker.symm)

end DualityAndKernel

section PrimaryDecomposition

variable {K V U P : Type*} [Field K] [Fintype V] [DecidableEq V]

/-- The finite set of eigenvalues of `A : Matrix V V K` (roots of `A.charpoly` in `K`). -/
noncomputable def eigSet (A : Matrix V V K) : Finset K :=
  let _ := Classical.decEq K
  A.charpoly.roots.toFinset

/-- Definitional expansion of `eigSet`. -/
theorem eigSet_def (A : Matrix V V K) :
    eigSet A = @Multiset.toFinset K (Classical.decEq K) A.charpoly.roots :=
  rfl

/-- `A.transpose` and `A` have the same eigenvalue finset. -/
@[simp]
theorem eigSet_transpose (A : Matrix V V K) : eigSet A.transpose = eigSet A := by
  simp [eigSet, Matrix.charpoly_transpose]

/-- Evaluating a polynomial on `A.transpose` equals the transpose of evaluating it on `A`. -/
theorem aeval_transpose (A : Matrix V V K) (p : K[X]) :
    Polynomial.aeval A.transpose p = (Polynomial.aeval A p).transpose := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, Matrix.transpose_add]
  | monomial n a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.transpose_smul, Matrix.transpose_pow]

/-- Over any field, `A` and `A.transpose` have identical minimal polynomials. -/
@[simp]
theorem minpoly_transpose (A : Matrix V V K) : minpoly K A.transpose = minpoly K A := by
  refine Polynomial.eq_of_monic_of_associated
    (minpoly.monic (Matrix.isIntegral A.transpose)) (minpoly.monic (Matrix.isIntegral A))
    (associated_of_dvd_dvd (minpoly.dvd K A.transpose ?_) (minpoly.dvd K A ?_))
  · rw [aeval_transpose, minpoly.aeval K A, Matrix.transpose_zero]
  · have h0 := minpoly.aeval K A.transpose
    rw [aeval_transpose] at h0; exact Matrix.transpose_eq_zero.mp h0

/-- Membership in `eigSet A` is equivalent to `Module.End.HasEigenvalue A.mulVecLin`. -/
theorem mem_eigSet_iff (A : Matrix V V K) (μ : K) :
    μ ∈ eigSet A ↔ Module.End.HasEigenvalue A.mulVecLin μ := by
  let _ := Classical.decEq K
  rw [eigSet_def, Multiset.mem_toFinset, Polynomial.mem_roots (A.charpoly_monic.ne_zero),
    Polynomial.IsRoot.def, ← Polynomial.IsRoot, ← Matrix.mem_spectrum_iff_isRoot_charpoly]
  have hspec : spectrum K A = spectrum K A.mulVecLin :=
    (AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv' : Matrix V V K ≃ₐ[K] _) A).symm
  rw [hspec, Module.End.hasEigenvalue_iff_mem_spectrum]

/-- Membership in `eigSet A` is equivalent to `Module.End.HasEigenvalue A.transpose.mulVecLin`. -/
theorem mem_eigSet_transpose_iff (A : Matrix V V K) (μ : K) :
    μ ∈ eigSet A ↔ Module.End.HasEigenvalue A.transpose.mulVecLin μ := by
  rw [← eigSet_transpose, mem_eigSet_iff]

/-- Membership in `eigSet A` is equivalent to being a root of `minpoly K A`. -/
theorem mem_eigSet_iff_isRoot_minpoly (A : Matrix V V K) (μ : K) :
    μ ∈ eigSet A ↔ (minpoly K A).IsRoot μ := by
  rw [mem_eigSet_iff]
  change Module.End.HasEigenvalue (Matrix.toLin' A) μ ↔ _
  rw [Module.End.hasEigenvalue_iff_isRoot, Matrix.minpoly_toLin']

/-- Algebraic multiplicity `ν(μ)` of `μ` as a root of `minpoly K A`. -/
noncomputable def minpolyMult (A : Matrix V V K) (μ : K) : ℕ :=
  (minpoly K A).rootMultiplicity μ

/-- Definitional expansion of `minpolyMult`. -/
theorem minpolyMult_def (A : Matrix V V K) (μ : K) :
    minpolyMult A μ = (minpoly K A).rootMultiplicity μ :=
  rfl

/-- `A.transpose` and `A` have identical minimal-polynomial root multiplicities. -/
@[simp]
theorem minpolyMult_transpose (A : Matrix V V K) (μ : K) :
    minpolyMult A.transpose μ = minpolyMult A μ := by
  simp [minpolyMult]

/-- `0 < minpolyMult A μ` iff `μ ∈ eigSet A`. -/
theorem minpolyMult_pos_iff_mem_eigSet (A : Matrix V V K) (μ : K) :
    0 < minpolyMult A μ ↔ μ ∈ eigSet A := by
  rw [minpolyMult_def, mem_eigSet_iff_isRoot_minpoly,
    Polynomial.rootMultiplicity_pos (minpoly.ne_zero (Matrix.isIntegral A))]

private lemma coprime_X_sub_C_of_not_dvd {q : K[X]} {μ : K}
    (hndvd : ¬ (Polynomial.X - Polynomial.C μ) ∣ q) :
    IsCoprime (Polynomial.X - Polynomial.C μ) q := by
  have hev : q.eval μ ≠ 0 := fun h0 ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  have hmod := Polynomial.modByMonic_add_div q (Polynomial.X - Polynomial.C μ)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hmod
  refine ⟨-Polynomial.C (q.eval μ)⁻¹ * (q /ₘ (Polynomial.X - Polynomial.C μ)),
    Polynomial.C (q.eval μ)⁻¹, ?_⟩
  calc
    (-Polynomial.C (q.eval μ)⁻¹ * (q /ₘ (Polynomial.X - Polynomial.C μ))) *
          (Polynomial.X - Polynomial.C μ) + Polynomial.C (q.eval μ)⁻¹ * q
      = Polynomial.C (q.eval μ)⁻¹ *
          (q - (Polynomial.X - Polynomial.C μ) * (q /ₘ (Polynomial.X - Polynomial.C μ))) := by ring
    _ = Polynomial.C (q.eval μ)⁻¹ * Polynomial.C (q.eval μ) := by
        conv_lhs => rhs; lhs; rw [← hmod]
        rw [add_sub_cancel_right]
    _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hev, Polynomial.C_1]

/-- Over any field, the maximal generalized `μ`-eigenspace of `Aᵀ` stabilizes at exponent
`minpolyMult A μ`. -/
theorem maxGenEigenspace_eq_genEigenspace_minpolyMult (A : Matrix V V K) (μ : K) :
    Module.End.maxGenEigenspace A.transpose.mulVecLin μ =
      Module.End.genEigenspace A.transpose.mulVecLin μ (minpolyMult A μ) := by
  refine le_antisymm ?_ ((Module.End.genEigenspace A.transpose.mulVecLin μ).monotone le_top)
  let f : Module.End K (V → K) := A.transpose.mulVecLin
  let m : K[X] := minpoly K A
  have hm_ne : m ≠ 0 := minpoly.ne_zero (Matrix.isIntegral A)
  have hfm : Polynomial.aeval f m = 0 := by
    dsimp only [f, m]
    change Polynomial.aeval (Matrix.toLin' A.transpose) (minpoly K A) = 0
    rw [← minpoly_transpose A, ← Matrix.minpoly_toLin' A.transpose]
    exact minpoly.aeval K (Matrix.toLin' A.transpose)
  obtain ⟨q, hm_eq, hndvd⟩ := m.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hm_ne μ
  have hcop : IsCoprime (Polynomial.X - Polynomial.C μ) q := coprime_X_sub_C_of_not_dvd hndvd
  intro x hx
  rw [Module.End.mem_maxGenEigenspace] at hx; obtain ⟨k, hk⟩ := hx
  obtain ⟨u, v, huv⟩ := hcop.pow_left (m := k)
  have hpowk : Polynomial.aeval f ((Polynomial.X - Polynomial.C μ) ^ k) x = 0 := by
    simpa only [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] using hk
  have hx_eq : x = Polynomial.aeval f v (Polynomial.aeval f q x) := by
    have h1 := congrArg (fun p : K[X] ↦ Polynomial.aeval f p x) huv
    simp only [map_add, map_mul, LinearMap.add_apply, mul_apply_eq_comp,
      hpowk, map_zero, zero_add, map_one, one_apply_eq_self] at h1
    exact h1.symm
  rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
  calc
    ((f - μ • (1 : Module.End K (V → K))) ^ minpolyMult A μ) x
      = Polynomial.aeval f ((Polynomial.X - Polynomial.C μ) ^ minpolyMult A μ) x := by
        simp only [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
          Algebra.algebraMap_eq_smul_one]
    _ = Polynomial.aeval f ((Polynomial.X - Polynomial.C μ) ^ minpolyMult A μ * (v * q)) x := by
        nth_rw 1 [hx_eq]; simp only [map_mul, mul_apply_eq_comp]
    _ = Polynomial.aeval f (v * m) x := by congr 2; rw [hm_eq, minpolyMult_def]; ring
    _ = Polynomial.aeval f v (Polynomial.aeval f m x) := by simp only [map_mul, mul_apply_eq_comp]
    _ = 0 := by rw [hfm, LinearMap.zero_apply, map_zero]

private lemma sub_mulVec_pow_eq (A : Matrix V V K) (μ : K) (k : ℕ) (x : V → K) :
    ((A.transpose.mulVecLin - μ • (1 : Module.End K (V → K))) ^ k) x =
      (-1 : K) ^ k • (((μ • (1 : Matrix V V K) - A.transpose) ^ k) *ᵥ x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hstep : (A.transpose.mulVecLin - μ • (1 : Module.End K (V → K)))
          (((μ • (1 : Matrix V V K) - A.transpose) ^ k) *ᵥ x) =
        (-1 : K) • ((μ • (1 : Matrix V V K) - A.transpose) *ᵥ
          (((μ • (1 : Matrix V V K) - A.transpose) ^ k) *ᵥ x)) := by
      simp only [LinearMap.sub_apply, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, LinearMap.smul_apply, one_apply_eq_self, one_smul,
        neg_smul, neg_sub]
    have hpow : ((μ • (1 : Matrix V V K) - A.transpose) ^ (k + 1)) *ᵥ x =
        (μ • (1 : Matrix V V K) - A.transpose) *ᵥ
          (((μ • (1 : Matrix V V K) - A.transpose) ^ k) *ᵥ x) := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hstep, smul_smul, pow_succ, hpow]

private lemma pow_sub_mulVec_eq_zero_iff (A : Matrix V V K) (μ : K) (k : ℕ) (x : V → K) :
    ((A.transpose.mulVecLin - μ • (1 : Module.End K (V → K))) ^ k) x = 0 ↔
      ((μ • (1 : Matrix V V K) - A.transpose) ^ k) *ᵥ x = 0 := by
  rw [sub_mulVec_pow_eq, smul_eq_zero, or_iff_right (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero))]

/-- The primary uncontrollable subspace `E(μ)` at scalar `μ`: vectors annihilated by
`(μ I - Aᵀ)^{ν(μ)}` whose products under `Bᵀ (μ I - Aᵀ)^k` vanish for all `k < ν(μ)`. -/
noncomputable def primaryUncontrollableSubspace (A : Matrix V V K) (B : Matrix V U K) (μ : K) :
    Submodule K (V → K) :=
  LinearMap.ker (((μ • (1 : Matrix V V K) - A.transpose) ^ minpolyMult A μ).mulVecLin) ⊓
    ⨅ k : Fin (minpolyMult A μ),
      LinearMap.ker ((B.transpose * (μ • (1 : Matrix V V K) - A.transpose) ^ (k : ℕ)).mulVecLin)

/-- Definitional expansion of `primaryUncontrollableSubspace`. -/
theorem primaryUncontrollableSubspace_def (A : Matrix V V K) (B : Matrix V U K) (μ : K) :
    primaryUncontrollableSubspace A B μ =
      LinearMap.ker (((μ • (1 : Matrix V V K) - A.transpose) ^ minpolyMult A μ).mulVecLin) ⊓
        ⨅ k : Fin (minpolyMult A μ),
          LinearMap.ker
            ((B.transpose * (μ • (1 : Matrix V V K) - A.transpose) ^ (k : ℕ)).mulVecLin) := rfl

/-- Elementwise characterization of `primaryUncontrollableSubspace A B μ`. -/
theorem mem_primaryUncontrollableSubspace_iff {A : Matrix V V K} {B : Matrix V U K} {μ : K}
    {x : V → K} :
    x ∈ primaryUncontrollableSubspace A B μ ↔
      ((μ • (1 : Matrix V V K) - A.transpose) ^ minpolyMult A μ) *ᵥ x = 0 ∧
        ∀ k < minpolyMult A μ,
          (B.transpose * (μ • (1 : Matrix V V K) - A.transpose) ^ k) *ᵥ x = 0 := by
  simp only [primaryUncontrollableSubspace_def, Submodule.mem_inf, LinearMap.mem_ker,
    Matrix.mulVecLin_apply, Submodule.mem_iInf, Fin.forall_iff]

/-- Every vector in `ker(μ I - Aᵀ) ∩ ker Bᵀ` belongs to `primaryUncontrollableSubspace A B μ`. -/
theorem ker_inf_ker_le_primaryUncontrollableSubspace (A : Matrix V V K) (B : Matrix V U K)
    (μ : K) :
    LinearMap.ker (μ • (1 : Matrix V V K) - A.transpose).mulVecLin ⊓
        LinearMap.ker B.transpose.mulVecLin ≤
      primaryUncontrollableSubspace A B μ := by
  intro x hx
  rcases eq_or_ne x 0 with rfl | hx0
  · exact Submodule.zero_mem _
  obtain ⟨hxA, hxB⟩ := Submodule.mem_inf.mp hx
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hxA hxB
  have hxEig : A.transpose *ᵥ x = μ • x := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hxA
    exact hxA.symm
  have hpos : 0 < minpolyMult A μ :=
    (minpolyMult_pos_iff_mem_eigSet A μ).mpr ((mem_eigSet_transpose_iff A μ).mpr
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hxEig, hx0⟩))
  have hpow : ∀ k : ℕ, 1 ≤ k → ((μ • (1 : Matrix V V K) - A.transpose) ^ k) *ᵥ x = 0 := by
    intro k hk
    rw [← Nat.sub_add_cancel hk, pow_add, pow_one, ← Matrix.mulVec_mulVec, hxA, Matrix.mulVec_zero]
  rw [mem_primaryUncontrollableSubspace_iff]
  refine ⟨hpow _ hpos, fun k _ ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa using hxB
  · rw [← Matrix.mulVec_mulVec, hpow k (Nat.pos_of_ne_zero hk0), Matrix.mulVec_zero]

private lemma mul_aeval_transpose_mulVec_eq_zero {A : Matrix V V K} {B : Matrix V U K} {x : V → K}
    (hx : x ∈ Matrix.unobservableSubmodule A.transpose B.transpose) (p : K[X]) :
    (B.transpose * Polynomial.aeval A.transpose p) *ᵥ x = 0 := by
  rw [Matrix.mem_unobservableSubmodule_iff] at hx
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.mul_add, Matrix.add_mulVec, hp, hq, add_zero]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mulVec, hx n, smul_zero]

/-- `primaryUncontrollableSubspace A B μ` equals the intersection of the unobservable subspace of
`(Aᵀ, Bᵀ)` with the maximal generalized `μ`-eigenspace of `Aᵀ`. -/
theorem primaryUncontrollableSubspace_eq_inf_maxGenEigenspace (A : Matrix V V K)
    (B : Matrix V U K) (μ : K) :
    primaryUncontrollableSubspace A B μ =
      Matrix.unobservableSubmodule A.transpose B.transpose ⊓
        Module.End.maxGenEigenspace A.transpose.mulVecLin μ := by
  ext x
  rw [mem_primaryUncontrollableSubspace_iff, Submodule.mem_inf,
    maxGenEigenspace_eq_genEigenspace_minpolyMult A μ, Module.End.mem_genEigenspace_nat,
    LinearMap.mem_ker, pow_sub_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨hν, hk⟩; refine ⟨?_, hν⟩
    have hk_all : ∀ k : ℕ, (B.transpose * (μ • (1 : Matrix V V K) - A.transpose) ^ k) *ᵥ x = 0 := by
      intro k; by_cases hlt : k < minpolyMult A μ
      · exact hk k hlt
      · rw [← Nat.sub_add_cancel (Nat.le_of_not_lt hlt), pow_add, ← Matrix.mul_assoc,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hν, Matrix.mulVec_zero,
          Matrix.mulVec_zero]
    rw [Matrix.mem_unobservableSubmodule_iff]; intro t
    let S : Matrix V V K := μ • (1 : Matrix V V K)
    let N : Matrix V V K := -(μ • (1 : Matrix V V K) - A.transpose)
    have hcomm : Commute S N := by ext i j; simp [S, Matrix.mul_apply, Matrix.one_apply, mul_comm]
    have hpow : A.transpose ^ t =
        ∑ j ∈ Finset.range (t + 1), t.choose j • (S ^ (t - j) * N ^ j) := by
      rw [show A.transpose = S + N by simp [S, N], hcomm.add_pow',
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ t.choose a • (S ^ a * N ^ b)),
        ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [Nat.succ_sub_one]; rw [Nat.sub_sub_self hj_le, Nat.choose_symm hj_le]
    rw [hpow, Matrix.mul_sum, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hS : S ^ (t - j) = (μ ^ (t - j)) • (1 : Matrix V V K) := by simp [S, smul_pow, one_pow]
    have hN : N ^ j = (-1 : K) ^ j • (μ • (1 : Matrix V V K) - A.transpose) ^ j := by
      rw [show N = (-1 : K) • (μ • (1 : Matrix V V K) - A.transpose) by simp [N], smul_pow]
    rw [Matrix.mul_smul, Matrix.smul_mulVec, hS, Matrix.smul_mul, Matrix.one_mul, hN,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mulVec, Matrix.smul_mulVec, hk_all j,
      smul_zero, smul_zero, smul_zero]
  · rintro ⟨hxU, hν⟩; refine ⟨hν, fun k _ ↦ ?_⟩
    have haeval := mul_aeval_transpose_mulVec_eq_zero hxU ((Polynomial.C μ - Polynomial.X) ^ k)
    simpa only [map_pow, map_sub, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one] using haeval

/-- The primary uncontrollable subspaces `{E(μ) | μ : K}` form an independent family. -/
theorem iSupIndep_primaryUncontrollableSubspace (A : Matrix V V K) (B : Matrix V U K) :
    iSupIndep (fun μ : K ↦ primaryUncontrollableSubspace A B μ) := by
  refine (Module.End.independent_maxGenEigenspace A.transpose.mulVecLin).mono fun μ ↦ ?_
  rw [primaryUncontrollableSubspace_eq_inf_maxGenEigenspace]; exact inf_le_right

/-- Over an algebraically closed field, `unobservableSubmodule Aᵀ Bᵀ` decomposes as the supremum
(internal direct sum) of `primaryUncontrollableSubspace A B μ` over `μ ∈ eigSet A`. -/
theorem unobservableSubmodule_eq_iSup_primaryUncontrollableSubspace [IsAlgClosed K]
    (A : Matrix V V K) (B : Matrix V U K) :
    Matrix.unobservableSubmodule A.transpose B.transpose =
      ⨆ μ ∈ eigSet A, primaryUncontrollableSubspace A B μ := by
  have hinv : ∀ x ∈ Matrix.unobservableSubmodule A.transpose B.transpose,
      A.transpose.mulVecLin x ∈ Matrix.unobservableSubmodule A.transpose B.transpose :=
    fun x hx ↦ Matrix.map_mulVecLin_unobservableSubmodule_le A.transpose B.transpose ⟨x, hx, rfl⟩
  rw [Submodule.eq_iSup_inf_genEigenspace (k := ⊤) hinv
    (Module.End.iSup_maxGenEigenspace_eq_top A.transpose.mulVecLin)]
  refine le_antisymm (iSup_le fun μ ↦ ?_) (iSup₂_le fun μ _ ↦ ?_)
  · rw [← primaryUncontrollableSubspace_eq_inf_maxGenEigenspace]
    by_cases hμ : μ ∈ eigSet A
    · exact le_biSup (fun ν ↦ primaryUncontrollableSubspace A B ν) hμ
    · have h0 : minpolyMult A μ = 0 := by
        by_contra hne; exact hμ ((minpolyMult_pos_iff_mem_eigSet A μ).mp (Nat.pos_of_ne_zero hne))
      have hbot : primaryUncontrollableSubspace A B μ = ⊥ := by
        rw [eq_bot_iff]; intro x hx
        rw [mem_primaryUncontrollableSubspace_iff, h0, pow_zero, Matrix.one_mulVec] at hx
        exact (Submodule.mem_bot K).mpr hx.1
      rw [hbot]; exact bot_le
  · rw [primaryUncontrollableSubspace_eq_inf_maxGenEigenspace]
    exact le_iSup (fun ν ↦ Matrix.unobservableSubmodule A.transpose B.transpose ⊓
      Module.End.maxGenEigenspace A.transpose.mulVecLin ν) μ

/-- Over an algebraically closed field, when `C` has full row rank, `(A, B, C)` is output
controllable iff `Im Cᵀ` intersects the direct sum of the primary uncontrollable subspaces
trivially. -/
theorem isOutputControllable_iff_inf_iSup_primaryUncontrollable_eq_bot [IsAlgClosed K]
    [Fintype U] [Fintype P] {A : Matrix V V K} {B : Matrix V U K} {C : Matrix P V K}
    (hC : C.rank = Fintype.card P) :
    IsOutputControllable A B C ↔
      LinearMap.range C.transpose.mulVecLin ⊓
        (⨆ μ ∈ eigSet A, primaryUncontrollableSubspace A B μ) = ⊥ := by
  rw [isOutputControllable_iff_inf_unobservableSubmodule_eq_bot hC,
    unobservableSubmodule_eq_iSup_primaryUncontrollableSubspace]

end PrimaryDecomposition

/-! ### 2. Nontrivial Jordan-Chain Eigenvector Subspace -/

section NontrivialJordanSubspace

variable {K V : Type*} [Field K] [Fintype V]

/-- Subspace `N` spanned by the ordinary eigenvectors of `Aᵀ` belonging to Jordan chains of
length `≥ 2`, defined intrinsically as `⨆ μ, ker (μ I - Aᵀ) ⊓ range (μ I - Aᵀ)`. -/
noncomputable def nontrivialJordanEigenvectorSubspace [DecidableEq V] (A : Matrix V V K) :
    Submodule K (V → K) :=
  ⨆ μ : K,
    LinearMap.ker (μ • (1 : Matrix V V K) - A.transpose).mulVecLin ⊓
      LinearMap.range (μ • (1 : Matrix V V K) - A.transpose).mulVecLin

/-- Definitional expansion of `nontrivialJordanEigenvectorSubspace`. -/
theorem nontrivialJordanEigenvectorSubspace_def [DecidableEq V] (A : Matrix V V K) :
    nontrivialJordanEigenvectorSubspace A =
      ⨆ μ : K,
        LinearMap.ker (μ • (1 : Matrix V V K) - A.transpose).mulVecLin ⊓
          LinearMap.range (μ • (1 : Matrix V V K) - A.transpose).mulVecLin :=
  rfl

/-- `nontrivialJordanEigenvectorSubspace A` equals the span of all top vectors `(μ I - Aᵀ)^q x`
of generalized eigenvectors `(μ I - Aᵀ)^{q+1} x = 0` with `1 ≤ q`. -/
theorem nontrivialJordanEigenvectorSubspace_eq_span_pow_mulVec [DecidableEq V] (A : Matrix V V K) :
    nontrivialJordanEigenvectorSubspace A =
      Submodule.span K {y : V → K | ∃ (μ : K) (q : ℕ), 1 ≤ q ∧ ∃ x : V → K,
        ((μ • (1 : Matrix V V K) - A.transpose) ^ (q + 1)) *ᵥ x = 0 ∧
          ((μ • (1 : Matrix V V K) - A.transpose) ^ q) *ᵥ x = y} := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun μ ↦ ?_
    rintro y ⟨hy_ker, x, hy_rng⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hy_ker
    rw [Matrix.mulVecLin_apply] at hy_rng
    refine Submodule.subset_span ⟨μ, 1, le_rfl, x, ?_, by simpa using hy_rng⟩
    rw [pow_two, ← Matrix.mulVec_mulVec, hy_rng, hy_ker]
  · rw [Submodule.span_le]
    rintro y ⟨μ, q, hq, x, hkill, rfl⟩
    refine Submodule.mem_iSup_of_mem μ (Submodule.mem_inf.mpr ⟨?_, ?_⟩)
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← pow_succ', hkill]
    · refine ⟨((μ • (1 : Matrix V V K) - A.transpose) ^ (q - 1)) *ᵥ x, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← pow_succ', Nat.sub_add_cancel hq]

/-- Any image `(μ I - Aᵀ)^q x` with `1 ≤ q` and `(μ I - Aᵀ)^{q+1} x = 0` lies in
`nontrivialJordanEigenvectorSubspace A`. -/
theorem pow_mulVec_mem_nontrivialJordanEigenvectorSubspace [DecidableEq V] {A : Matrix V V K}
    {μ : K} {q : ℕ} (hq : 1 ≤ q) {x : V → K}
    (hkill : ((μ • (1 : Matrix V V K) - A.transpose) ^ (q + 1)) *ᵥ x = 0) :
    ((μ • (1 : Matrix V V K) - A.transpose) ^ q) *ᵥ x ∈ nontrivialJordanEigenvectorSubspace A := by
  rw [nontrivialJordanEigenvectorSubspace_eq_span_pow_mulVec]
  exact Submodule.subset_span ⟨μ, q, hq, x, hkill, rfl⟩

/-- For any nilpotent endomorphism `g` with a `JordanChainBasis`, `ker g ⊓ range g` is spanned
by the ordinary eigenvectors at the end of chains of length `≥ 2`. -/
theorem ker_inf_range_eq_span_jordanChainBasis {M ι : Type*} [AddCommGroup M] [Module K M]
    {g : Module.End K M} (c : g.JordanChainBasis ι) :
    LinearMap.ker g ⊓ LinearMap.range g =
      Submodule.span K (Set.range fun i : {i : ι // 2 ≤ c.len i} ↦
        (g ^ (c.len i.1 - 1)) (c.head i.1)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨hx_ker, y, rfl⟩
    rw [← c.basis.linearCombination_repr (g y), Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun ⟨i, j⟩ _ ↦ ?_
    by_cases hj0 : (j : ℕ) = 0
    · have hk : (⟨i, j⟩ : Σ i, Fin (c.len i)).2.1 < 1 := by simp [hj0]
      have hzero : c.basis.repr (g y) ⟨i, j⟩ = 0 := by
        simpa using LinearMap.congr_fun (c.basis_coord_comp_pow_eq_zero hk) y
      simp [hzero]
    · by_cases hj_next : (j : ℕ) + 1 < c.len i
      · have hrep : c.basis.repr (g (g y)) ⟨i, ⟨j + 1, hj_next⟩⟩ = c.basis.repr (g y) ⟨i, j⟩ := by
          have hsum :
              c.basis.repr (g (g y)) ⟨i, ⟨j + 1, hj_next⟩⟩ =
                ∑ x ∈ (c.basis.repr (g y)).support,
                  (c.basis.repr (g y) x) *
                    (c.basis.repr (g (c.basis x)) ⟨i, ⟨j + 1, hj_next⟩⟩) := by
            let ev := Finsupp.lapply (R := K) (α := Σ k : ι, Fin (c.len k)) (M := K)
              ⟨i, ⟨j + 1, hj_next⟩⟩
            change ev (c.basis.repr (g (g y))) = _
            conv_lhs => rw [← c.basis.linearCombination_repr (g y)]
            rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum, map_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp [ev]
          rw [hsum, Finset.sum_eq_single ⟨i, j⟩]
          · rw [c.apply_basis, dite_eq_left_of_eq_true (eq_true hj_next), c.basis.repr_self,
              Finsupp.single_eq_same, mul_one]
          · rintro ⟨i', j'⟩ _ hne
            rw [c.apply_basis]
            split_ifs with h'
            · rw [c.basis.repr_self, Finsupp.single_eq_of_ne, mul_zero]
              intro hsig; apply hne
              have hi : i' = i := (congrArg Sigma.fst hsig).symm
              subst hi
              have hval : (j' : ℕ) + 1 = (j : ℕ) + 1 := by
                simpa using (congrArg (fun z : Σ k : ι, Fin (c.len k) ↦ (z.2 : ℕ)) hsig).symm
              exact Sigma.ext rfl (heq_of_eq (Fin.ext (by change (j' : ℕ) = (j : ℕ); omega)))
            · rw [map_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
          · intro hmem; simp [Finsupp.notMem_support_iff.mp hmem]
        have hzero : c.basis.repr (g y) ⟨i, j⟩ = 0 := by
          rw [← hrep, LinearMap.mem_ker.mp hx_ker, map_zero, Finsupp.coe_zero, Pi.zero_apply]
        simp [hzero]
      · have hlen2 : 2 ≤ c.len i := by have := j.isLt; omega
        have hj_last : j = ⟨c.len i - 1, Nat.sub_lt (c.len_pos i) Nat.zero_lt_one⟩ :=
          Fin.ext (by have := j.isLt; change (j : ℕ) = c.len i - 1; omega)
        rw [hj_last, c.basis_apply]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hlen2⟩, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨⟨i, hi⟩, rfl⟩
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ',
        Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hi))]
      exact c.pow_len_apply_head i
    · have hlen : c.len i - 2 + 1 = c.len i - 1 := by omega
      refine ⟨(g ^ (c.len i - 2)) (c.head i), ?_⟩
      rw [← mul_apply_eq_comp, ← pow_succ', hlen]

private lemma ker_inf_range_sub_eq_map_restrict [DecidableEq V] (A : Matrix V V K) (μ : K) :
    let f : Module.End K (V → K) := A.transpose.mulVecLin
    let W := Module.End.maxGenEigenspace f μ
    let hW : ∀ v ∈ W, (f - algebraMap K (Module.End K (V → K)) μ) v ∈ W := fun _ hv ↦
      Module.End.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f μ) μ hv
    LinearMap.ker (μ • (1 : Matrix V V K) - A.transpose).mulVecLin ⊓
        LinearMap.range (μ • (1 : Matrix V V K) - A.transpose).mulVecLin =
      (LinearMap.ker ((f - algebraMap K (Module.End K (V → K)) μ).restrict hW) ⊓
        LinearMap.range ((f - algebraMap K (Module.End K (V → K)) μ).restrict hW)).map
          W.subtype := by
  intro f W hW
  have hdiff (v : V → K) :
      (μ • (1 : Matrix V V K) - A.transpose) *ᵥ v =
        -((f - algebraMap K (Module.End K (V → K)) μ) v) := by
    simp only [f, LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      one_apply_eq_self, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, neg_sub]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨hx_ker, y, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx_ker
    have hyW : y ∈ W := by
      rw [Module.End.mem_maxGenEigenspace]
      exact ⟨2, by rw [pow_sub_mulVec_eq_zero_iff, pow_two, ← Matrix.mulVec_mulVec]; exact hx_ker⟩
    have hxW : (μ • (1 : Matrix V V K) - A.transpose) *ᵥ y ∈ W := by
      refine Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr ?_)
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hx_ker
      exact hx_ker.symm
    refine ⟨⟨(μ • (1 : Matrix V V K) - A.transpose) *ᵥ y, hxW⟩, ⟨?_, ⟨-⟨y, hyW⟩, ?_⟩⟩, rfl⟩
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, Subtype.ext_iff, LinearMap.restrict_apply,
        ZeroMemClass.coe_zero]
      have h2 := hdiff ((μ • (1 : Matrix V V K) - A.transpose) *ᵥ y)
      rw [hx_ker] at h2; exact neg_eq_zero.mp h2.symm
    · simp only [Subtype.ext_iff, map_neg, LinearMap.restrict_apply, NegMemClass.coe_neg]
      rw [hdiff y]
  · rintro _ ⟨⟨x, hxW⟩, ⟨hx_ker, ⟨⟨y, hyW⟩, hy_eq⟩⟩, rfl⟩
    have hx_sub : (f - algebraMap K (Module.End K (V → K)) μ) x = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hx_ker)
    have hy_sub : (f - algebraMap K (Module.End K (V → K)) μ) y = x := congrArg Subtype.val hy_eq
    refine Submodule.mem_inf.mpr ⟨?_, ⟨-y, ?_⟩⟩
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.coe_subtype, hdiff, hx_sub, neg_zero]
    · rw [Matrix.mulVecLin_apply, Matrix.mulVec_neg, hdiff, neg_neg, hy_sub, Submodule.coe_subtype]

/-- Characterization of each `μ`-component of `nontrivialJordanEigenvectorSubspace A` via any
`JordanChainBasis` for `(Aᵀ - μ I)` on `maxGenEigenspace Aᵀ μ`. -/
theorem ker_inf_range_sub_eq_map_jordanChainBasis [DecidableEq V] (A : Matrix V V K) (μ : K)
    {ι : Type*}
    (hW : ∀ v ∈ Module.End.maxGenEigenspace A.transpose.mulVecLin μ,
      (A.transpose.mulVecLin - algebraMap K (Module.End K (V → K)) μ) v ∈
        Module.End.maxGenEigenspace A.transpose.mulVecLin μ := fun _ hv ↦
      Module.End.mapsTo_maxGenEigenspace_of_comm
        (Algebra.mul_sub_algebraMap_commutes A.transpose.mulVecLin μ) μ hv)
    (c : Module.End.JordanChainBasis
      ((A.transpose.mulVecLin - algebraMap K (Module.End K (V → K)) μ).restrict hW) ι) :
    LinearMap.ker (μ • (1 : Matrix V V K) - A.transpose).mulVecLin ⊓
        LinearMap.range (μ • (1 : Matrix V V K) - A.transpose).mulVecLin =
      (Submodule.span K (Set.range fun i : {i : ι // 2 ≤ c.len i} ↦
        (((A.transpose.mulVecLin - algebraMap K (Module.End K (V → K)) μ).restrict hW ^
          (c.len i.1 - 1)) (c.head i.1) :
            Module.End.maxGenEigenspace A.transpose.mulVecLin μ))).map
        (Module.End.maxGenEigenspace A.transpose.mulVecLin μ).subtype := by
  rw [ker_inf_range_sub_eq_map_restrict A μ, ker_inf_range_eq_span_jordanChainBasis c]

/-- The transpose of a matrix is semisimple iff the matrix itself is semisimple. -/
theorem isSemisimple_transpose_iff (A : Matrix V V K) :
    Module.End.IsSemisimple A.transpose.mulVecLin ↔ Module.End.IsSemisimple A.mulVecLin := by
  classical
  have hmin : minpoly K A.transpose.mulVecLin = minpoly K A.mulVecLin := by
    change minpoly K (Matrix.toLin' A.transpose) = minpoly K (Matrix.toLin' A)
    rw [Matrix.minpoly_toLin', Matrix.minpoly_toLin', minpoly_transpose]
  constructor <;> intro h
  · exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero (hmin ▸ h.minpoly_squarefree)
      (minpoly.aeval K A.mulVecLin)
  · exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero (hmin ▸ h.minpoly_squarefree)
      (minpoly.aeval K A.transpose.mulVecLin)

/-- When `A` is semisimple (diagonalizable), `nontrivialJordanEigenvectorSubspace A = ⊥`. -/
theorem nontrivialJordanEigenvectorSubspace_eq_bot_of_isSemisimple [DecidableEq V]
    {A : Matrix V V K} (hss : Module.End.IsSemisimple A.mulVecLin) :
    nontrivialJordanEigenvectorSubspace A = ⊥ := by
  have hssT := (isSemisimple_transpose_iff A).mpr hss
  rw [nontrivialJordanEigenvectorSubspace_def, iSup_eq_bot]; intro μ; rw [eq_bot_iff]
  rintro _ ⟨hx_ker, y, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx_ker
  have hy_mem : y ∈ Module.End.maxGenEigenspace A.transpose.mulVecLin μ := by
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨2, by rw [pow_sub_mulVec_eq_zero_iff, pow_two, ← Matrix.mulVec_mulVec]; exact hx_ker⟩
  rw [hssT.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ,
    Module.End.mem_eigenspace_iff] at hy_mem
  change A.transpose *ᵥ y = μ • y at hy_mem
  rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hy_mem,
    sub_self]
  exact (Submodule.mem_bot K).mpr rfl

/-- Over an algebraically closed field, `nontrivialJordanEigenvectorSubspace A = ⊥` iff `A` is
semisimple (diagonalizable). -/
theorem nontrivialJordanEigenvectorSubspace_eq_bot_iff_isSemisimple [DecidableEq V] [IsAlgClosed K]
    (A : Matrix V V K) :
    nontrivialJordanEigenvectorSubspace A = ⊥ ↔ Module.End.IsSemisimple A.mulVecLin := by
  classical
  refine ⟨fun hbot ↦ ?_, nontrivialJordanEigenvectorSubspace_eq_bot_of_isSemisimple⟩
  rw [← isSemisimple_transpose_iff]
  let f : Module.End K (V → K) := A.transpose.mulVecLin
  have heig : ∀ μ : K, Module.End.maxGenEigenspace f μ = Module.End.eigenspace f μ := by
    intro μ; refine le_antisymm ?_ Module.End.eigenspace_le_maxGenEigenspace
    intro x hx; rw [Module.End.mem_maxGenEigenspace] at hx; obtain ⟨k, hk⟩ := hx
    rw [pow_sub_mulVec_eq_zero_iff] at hk
    have hstep : ∀ n : ℕ, ∀ z : V → K,
        ((μ • (1 : Matrix V V K) - A.transpose) ^ (n + 1)) *ᵥ z = 0 →
        (μ • (1 : Matrix V V K) - A.transpose) *ᵥ z = 0 := by
      intro n; induction n with
      | zero => intro z hz; simpa using hz
      | succ n ih =>
        intro z hz; rw [pow_succ, ← Matrix.mulVec_mulVec] at hz
        have h1 : (μ • (1 : Matrix V V K) - A.transpose) *ᵥ
            ((μ • (1 : Matrix V V K) - A.transpose) *ᵥ z) = 0 := ih _ hz
        have hmem : (μ • (1 : Matrix V V K) - A.transpose) *ᵥ z ∈
            nontrivialJordanEigenvectorSubspace A := Submodule.mem_iSup_of_mem μ ⟨h1, ⟨z, rfl⟩⟩
        rwa [hbot, Submodule.mem_bot] at hmem
    rcases k with _ | k
    · simp only [pow_zero, Matrix.one_mulVec] at hk; subst hk; exact Submodule.zero_mem _
    · have hk1 := hstep k x hk
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hk1
      exact Module.End.mem_eigenspace_iff.mpr hk1.symm
  have htop : ⨆ μ : K, Module.End.eigenspace f μ = ⊤ := by
    simpa [heig] using Module.End.iSup_maxGenEigenspace_eq_top f
  let p : K[X] := ∏ μ ∈ eigSet A, (Polynomial.X - Polynomial.C μ)
  have hp_sep : p.Separable := Polynomial.separable_prod'
    (fun x _ y _ hxy ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hxy).isUnit)
    (fun _ _ ↦ Polynomial.separable_X_sub_C)
  have hp_aeval : Polynomial.aeval f p = 0 := by
    refine LinearMap.ext fun v ↦ ?_
    have hv : v ∈ ⨆ μ ∈ eigSet A, Module.End.eigenspace f μ := by
      have hle : (⨆ μ : K, Module.End.eigenspace f μ) ≤
          ⨆ μ ∈ eigSet A, Module.End.eigenspace f μ := by
        refine iSup_le fun μ ↦ ?_
        by_cases hμ : μ ∈ eigSet A
        · exact le_biSup (fun ν ↦ Module.End.eigenspace f ν) hμ
        · have hbotμ : Module.End.eigenspace f μ = ⊥ := by
            by_contra hne; exact hμ ((mem_eigSet_transpose_iff A μ).mpr hne)
          rw [hbotμ]; exact bot_le
      exact hle (htop ▸ Submodule.mem_top)
    obtain ⟨w, hw⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hv
    rw [← hw, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    have hprod : p = (∏ ν ∈ (eigSet A).erase μ, (Polynomial.X - Polynomial.C ν)) *
        (Polynomial.X - Polynomial.C μ) := by
      rw [mul_comm]; exact (Finset.mul_prod_erase (eigSet A) _ hμ).symm
    rw [hprod, map_mul, mul_apply_eq_comp]
    have hkill : Polynomial.aeval f (Polynomial.X - Polynomial.C μ) (w μ : V → K) = 0 := by
      have hwm := Module.End.mem_eigenspace_iff.mp (w μ).property
      simp [Algebra.algebraMap_eq_smul_one, hwm]
    rw [hkill, map_zero]
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp_sep.squarefree hp_aeval

/-- Every matrix similar to a diagonal matrix has a semisimple `mulVecLin` endomorphism. -/
theorem isSemisimple_of_isSimilar_diagonal [DecidableEq V] {A : Matrix V V K} {d : V → K}
    (hsim : Matrix.IsSimilar A (Matrix.diagonal d)) :
    Module.End.IsSemisimple A.mulVecLin := by
  classical
  let D : Matrix V V K := Matrix.diagonal d
  let S : Finset K := Finset.univ.image d
  let p : K[X] := ∏ μ ∈ S, (Polynomial.X - Polynomial.C μ)
  have hp_sep : p.Separable := Polynomial.separable_prod'
    (fun x _ y _ hxy ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hxy).isUnit)
    (fun _ _ ↦ Polynomial.separable_X_sub_C)
  have hdiag : ∀ (q : K[X]) (w : V → K) (j : V),
      Polynomial.aeval D.mulVecLin q w j = q.eval (d j) * w j := by
    intro q w j
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => simp [h₁, h₂, add_mul]
    | monomial n a =>
      have hpow : ∀ m : ℕ, (D.mulVecLin ^ m) w j = (d j) ^ m * w j := by
        intro m; induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ', mul_apply_eq_comp, Matrix.mulVecLin_apply]
          dsimp only [D]; rw [Matrix.mulVec_diagonal, ihm, pow_succ', mul_assoc]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, one_apply_eq_self, Pi.smul_apply, smul_eq_mul, hpow n,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_assoc]
  have hp_aeval : Polynomial.aeval D.mulVecLin p = 0 := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    rw [hdiag p v i, LinearMap.zero_apply, Pi.zero_apply]
    have hev : p.eval (d i) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i)) (by simp)
    rw [hev, zero_mul]
  have hssD : Module.End.IsSemisimple D.mulVecLin :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp_sep.squarefree hp_aeval
  obtain ⟨e, he⟩ := Matrix.IsSimilar.linearEquiv_conj.mp hsim
  have hcomm : e.toLinearMap ∘ₗ A.mulVecLin = D.mulVecLin ∘ₗ e.toLinearMap := by
    refine LinearMap.ext fun v ↦ ?_
    simpa [LinearEquiv.conj_apply] using congrArg (fun f ↦ f (e v)) he
  exact (e.isSemisimple_iff A.mulVecLin D.mulVecLin hcomm).mpr hssD

/-- If `A` is similar to a diagonal matrix, then `nontrivialJordanEigenvectorSubspace A = ⊥`. -/
theorem nontrivialJordanEigenvectorSubspace_eq_bot_of_isSimilar_diagonal [DecidableEq V]
    {A : Matrix V V K} {d : V → K} (hsim : Matrix.IsSimilar A (Matrix.diagonal d)) :
    nontrivialJordanEigenvectorSubspace A = ⊥ :=
  nontrivialJordanEigenvectorSubspace_eq_bot_of_isSemisimple
    (isSemisimple_of_isSimilar_diagonal hsim)

/-- Over a perfect field (such as `ℝ` or `ℚ`), semisimplicity passes to `A.map φ`. -/
theorem isSemisimple_map_of_isSemisimple {L : Type*} [Field L] [PerfectField K]
    (φ : K →+* L) {A : Matrix V V K} (hss : Module.End.IsSemisimple A.mulVecLin) :
    Module.End.IsSemisimple (A.map φ).mulVecLin := by
  classical
  have hsq : Squarefree (minpoly K A) := by
    rw [← Matrix.minpoly_toLin' A]; exact hss.minpoly_squarefree
  have hsep_map : ((minpoly K A).map φ).Separable :=
    (PerfectField.separable_iff_squarefree.mpr hsq).map
  have hmap : ∀ q : K[X], Polynomial.aeval (A.map φ) (q.map φ) = (Polynomial.aeval A q).map φ := by
    intro q; induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.map_add, map_add, map_add, hp, hq]; ext i j; simp
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, map_mul, map_mul, map_pow, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul]
      have hpow : (A.map φ) ^ n = (A ^ n).map φ := by
        rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply]
      rw [hpow]; ext i j; simp
  have haeval : Polynomial.aeval (A.map φ) ((minpoly K A).map φ) = 0 := by
    rw [hmap, minpoly.aeval K A]; ext i j; simp
  have hsq_map : Squarefree (minpoly L (A.map φ)) :=
    hsep_map.squarefree.squarefree_of_dvd (minpoly.dvd L (A.map φ) haeval)
  rw [← Matrix.minpoly_toLin'] at hsq_map
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq_map
    (minpoly.aeval L (A.map φ).mulVecLin)

/-- Over a perfect field (such as `ℝ`), semisimplicity of `A` implies
`nontrivialJordanEigenvectorSubspace (A.map φ) = ⊥` for any `φ : K →+* L`. -/
theorem nontrivialJordanEigenvectorSubspace_map_eq_bot_of_isSemisimple [DecidableEq V]
    {L : Type*} [Field L] [PerfectField K] (φ : K →+* L) {A : Matrix V V K}
    (hss : Module.End.IsSemisimple A.mulVecLin) :
    nontrivialJordanEigenvectorSubspace (A.map φ) = ⊥ :=
  nontrivialJordanEigenvectorSubspace_eq_bot_of_isSemisimple
    (isSemisimple_map_of_isSemisimple φ hss)

end NontrivialJordanSubspace

end Papers.arxiv_2504_17417
