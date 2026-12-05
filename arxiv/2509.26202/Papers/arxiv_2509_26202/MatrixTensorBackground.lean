module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjiang Bu, Yue Chu, Qingying Zhang,
   Jiang Zhou, "Perron-Frobenius theorem for dual tensors and its applications",
   arXiv:2509.26202, https://arxiv.org/abs/2509.26202. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.GroupInverse
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.NonnegativeTensor.Digraph
public import Mathlib.Algebra.DualNumber

import PaperLib.Algebra.DualNumber.Basic
import PaperLib.LinearAlgebra.Matrix.MMatrixInverse
import PaperLib.LinearAlgebra.NonnegativeTensor.WeaklyIrreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Preliminaries for Dual Tensors, Generalized Inverses, and Irreducible Singular M-Matrices

This module formalizes Sections 1–2 of Changjiang Bu, Yue Chu, Qingying Zhang, and Jiang Zhou,
"Perron-Frobenius theorem for dual tensors and its applications" (`arXiv:2509.26202`):

1. **Dual vectors, dual tensors, positivity, and eigenpairs**: standard/dual parts of vectors
   `V → ℝ[ε]` and order-`m` hypermatrices `Hypermatrix m V ℝ[ε]`, positivity predicates (`λ_s > 0`
   and `x_s > 0`), and dual eigenpairs `IsDualEigenvector` / `IsDualEigenvalue`.
2. **Matrix and generalized-inverse preliminaries**: Lemma 2.1 (`lem2_1`) on quadratic forms
   with the group inverse vs. any `{1}`-inverse; Lemma 2.2 (`lem2_2`) characterizing irreducible
   Z-matrices with positive nullvectors as irreducible singular M-matrices; Lemma 2.3 (`lem2_3`)
   on rank `n - 1` and nonsingular M-matrix proper principal submatrices; plus uniqueness of
   normalized positive left nullvectors, group invertibility, and exact range characterizations
   via orthogonality.
3. **Associated digraph and tensor Perron–Frobenius**: the paper's associated digraph
   `assocDigraph A`, equivalence of its strong connectivity with `Hypermatrix.IsWeaklyIrreducible`,
   and Lemma 2.4 (`lem2_4`, Friedland–Gaubert–Han Perron–Frobenius existence and spectral radius
   identification for weakly irreducible nonnegative tensors).

## Main declarations

* `Papers.arxiv_2509_26202.IsPosDualNumber`, `Papers.arxiv_2509_26202.IsPosDualVec`
* `Papers.arxiv_2509_26202.stdPartVec`, `Papers.arxiv_2509_26202.dualPartVec`,
  `Papers.arxiv_2509_26202.stdPartTensor`, `Papers.arxiv_2509_26202.dualPartTensor`,
  `Papers.arxiv_2509_26202.mkDualTensor`
* `Papers.arxiv_2509_26202.IsDualEigenvector`, `Papers.arxiv_2509_26202.IsDualEigenvalue`
* `Papers.arxiv_2509_26202.lem2_1`, `Papers.arxiv_2509_26202.lem2_2`,
  `Papers.arxiv_2509_26202.lem2_3`
* `Papers.arxiv_2509_26202.exists_pos_mulVec_eq_zero_of_isSingularMMatrix`,
  `Papers.arxiv_2509_26202.existsUnique_pos_unit_vecMul_eq_zero_of_isSingularMMatrix`,
  `Papers.arxiv_2509_26202.isGroupInvertible_of_isIrreducible_isSingularMMatrix`,
  `Papers.arxiv_2509_26202.range_mulVec_eq_orthogonal_left_nullvector`,
  `Papers.arxiv_2509_26202.range_vecMul_eq_orthogonal_right_nullvector`
* `Papers.arxiv_2509_26202.assocDigraph`,
  `Papers.arxiv_2509_26202.isStronglyConnected_assocDigraph_iff_isWeaklyIrreducible`,
  `Papers.arxiv_2509_26202.lem2_4`, `Papers.arxiv_2509_26202.lem2_4_of_isWeaklyIrreducible`

## Source correspondence

* `0928.tex:62`, `0928.tex:122-128`: dual number/vector positivity, standard/dual split,
  `IsDualEigenvector`, `IsDualEigenvalue`.
* `\label{lem2.1}` (`0928.tex:87-100`): `lem2_1`.
* `\label{lem2.2}` (`0928.tex:102-104`): `lem2_2`.
* `\label{lem2.3}` (`0928.tex:106-108`): `lem2_3`.
* `0928.tex:116`: `assocDigraph`, `isStronglyConnected_assocDigraph_iff_isWeaklyIrreducible`.
* `\label{lem2.4}` (`0928.tex:117-119`): `lem2_4`, `lem2_4_of_isWeaklyIrreducible`.

## Formalization Notes

None in Section 2 (`0928.tex:118` presupposes `[Nontrivial V]` (`n ≥ 2`) and `2 ≤ m` so that
every weakly irreducible nonnegative tensor has strictly positive spectral radius; on `n = 1`, the
zero tensor has trivially strongly connected digraph and eigenvalue `0`).
-/

@[expose] public section

namespace Papers.arxiv_2509_26202

open DualNumber TrivSqZeroExt Matrix

/-! ### 1. Dual vectors, dual tensors, positivity, and eigenpairs -/

section DualCarriers

variable {m : ℕ} {V R : Type*}

/-- A real dual number `λ = λ_s + λ_d ε : ℝ[ε]` is *positive* if its standard part satisfies
`0 < λ.fst`. -/
def IsPosDualNumber (lam : ℝ[ε]) : Prop :=
  0 < lam.fst

theorem isPosDualNumber_def (lam : ℝ[ε]) :
    IsPosDualNumber lam ↔ 0 < lam.fst :=
  Iff.rfl

@[simp]
theorem isPosDualNumber_iff {lam : ℝ[ε]} :
    IsPosDualNumber lam ↔ 0 < lam.fst :=
  Iff.rfl

/-- A dual vector `x : V → ℝ[ε]` is *positive* if every coordinate has strictly positive standard
part `0 < (x i).fst`. -/
def IsPosDualVec (x : V → ℝ[ε]) : Prop :=
  ∀ i : V, 0 < (x i).fst

theorem isPosDualVec_def (x : V → ℝ[ε]) :
    IsPosDualVec x ↔ ∀ i : V, 0 < (x i).fst :=
  Iff.rfl

@[simp]
theorem isPosDualVec_iff {x : V → ℝ[ε]} :
    IsPosDualVec x ↔ ∀ i : V, 0 < (x i).fst :=
  Iff.rfl

/-- Standard (real) part `x_s : V → R` of a dual vector `x : V → R[ε]`. -/
def stdPartVec (x : V → R[ε]) : V → R :=
  fun i ↦ (x i).fst

theorem stdPartVec_def (x : V → R[ε]) :
    stdPartVec x = fun i ↦ (x i).fst :=
  rfl

@[simp]
theorem stdPartVec_apply (x : V → R[ε]) (i : V) :
    stdPartVec x i = (x i).fst :=
  rfl

/-- Dual (infinitesimal) part `x_d : V → R` of a dual vector `x : V → R[ε]`. -/
def dualPartVec (x : V → R[ε]) : V → R :=
  fun i ↦ (x i).snd

theorem dualPartVec_def (x : V → R[ε]) :
    dualPartVec x = fun i ↦ (x i).snd :=
  rfl

@[simp]
theorem dualPartVec_apply (x : V → R[ε]) (i : V) :
    dualPartVec x i = (x i).snd :=
  rfl

/-- Construct a dual vector `x_s + x_d ε : V → R[ε]` from standard and dual parts. -/
def mkDualVec [AddMonoid R] (xs xd : V → R) : V → R[ε] :=
  fun i ↦ inl (xs i) + inr (xd i)

theorem mkDualVec_def [AddMonoid R] (xs xd : V → R) :
    mkDualVec xs xd = fun i ↦ inl (xs i) + inr (xd i) :=
  rfl

@[simp]
theorem mkDualVec_apply [AddMonoid R] (xs xd : V → R) (i : V) :
    mkDualVec xs xd i = inl (xs i) + inr (xd i) :=
  rfl

@[simp]
theorem stdPartVec_mkDualVec [AddMonoid R] (xs xd : V → R) :
    stdPartVec (mkDualVec xs xd) = xs := by
  ext i
  simp [stdPartVec_apply, mkDualVec_apply]

@[simp]
theorem dualPartVec_mkDualVec [AddMonoid R] (xs xd : V → R) :
    dualPartVec (mkDualVec xs xd) = xd := by
  ext i
  simp [dualPartVec_apply, mkDualVec_apply]

theorem mkDualVec_stdPart_dualPart [AddMonoid R] (x : V → R[ε]) :
    mkDualVec (stdPartVec x) (dualPartVec x) = x := by
  ext i <;> simp

theorem stdPartVec_ne_zero_of_isPosDualVec [Nonempty V] {x : V → ℝ[ε]}
    (hx : IsPosDualVec x) : stdPartVec x ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty V›
  exact Function.ne_iff.mpr ⟨i, (hx i).ne'⟩

theorem isPosDualVec_mkDualVec {xs xd : V → ℝ} :
    IsPosDualVec (mkDualVec xs xd) ↔ ∀ i : V, 0 < xs i := by
  simp [isPosDualVec_iff, mkDualVec_apply]

/-- Standard part `𝒜_s : Hypermatrix m V R` of a dual tensor `A : Hypermatrix m V R[ε]`. -/
def stdPartTensor (A : Hypermatrix m V R[ε]) : Hypermatrix m V R :=
  fun idx ↦ (A idx).fst

theorem stdPartTensor_def (A : Hypermatrix m V R[ε]) :
    stdPartTensor A = fun idx ↦ (A idx).fst :=
  rfl

@[simp]
theorem stdPartTensor_apply (A : Hypermatrix m V R[ε]) (idx : Fin m → V) :
    stdPartTensor A idx = (A idx).fst :=
  rfl

/-- Dual part `𝒜_d : Hypermatrix m V R` of a dual tensor `A : Hypermatrix m V R[ε]`. -/
def dualPartTensor (A : Hypermatrix m V R[ε]) : Hypermatrix m V R :=
  fun idx ↦ (A idx).snd

theorem dualPartTensor_def (A : Hypermatrix m V R[ε]) :
    dualPartTensor A = fun idx ↦ (A idx).snd :=
  rfl

@[simp]
theorem dualPartTensor_apply (A : Hypermatrix m V R[ε]) (idx : Fin m → V) :
    dualPartTensor A idx = (A idx).snd :=
  rfl

/-- Construct a dual tensor `𝒜_s + 𝒜_d ε : Hypermatrix m V R[ε]` from real tensors
`As Ad : Hypermatrix m V R`. -/
def mkDualTensor [AddMonoid R] (As Ad : Hypermatrix m V R) : Hypermatrix m V R[ε] :=
  fun idx ↦ inl (As idx) + inr (Ad idx)

theorem mkDualTensor_def [AddMonoid R] (As Ad : Hypermatrix m V R) :
    mkDualTensor As Ad = fun idx ↦ inl (As idx) + inr (Ad idx) :=
  rfl

@[simp]
theorem mkDualTensor_apply [AddMonoid R] (As Ad : Hypermatrix m V R) (idx : Fin m → V) :
    mkDualTensor As Ad idx = inl (As idx) + inr (Ad idx) :=
  rfl

@[simp]
theorem stdPartTensor_mkDualTensor [AddMonoid R] (As Ad : Hypermatrix m V R) :
    stdPartTensor (mkDualTensor As Ad) = As := by
  ext idx
  simp [stdPartTensor_apply, mkDualTensor_apply]

@[simp]
theorem dualPartTensor_mkDualTensor [AddMonoid R] (As Ad : Hypermatrix m V R) :
    dualPartTensor (mkDualTensor As Ad) = Ad := by
  ext idx
  simp [dualPartTensor_apply, mkDualTensor_apply]

theorem mkDualTensor_stdPart_dualPart [AddMonoid R] (A : Hypermatrix m V R[ε]) :
    mkDualTensor (stdPartTensor A) (dualPartTensor A) = A := by
  ext idx <;> simp

/-- Dual tensor eigenpair (`0928.tex:128`): `x = x_s + x_d ε` has `x_s ≠ 0` and satisfies
`𝒜 x^{m-1} = λ x^{[m-1]}`. -/
def IsDualEigenvector [Fintype V] [CommSemiring R] (A : Hypermatrix m V R[ε])
    (lam : R[ε]) (x : V → R[ε]) : Prop :=
  stdPartVec x ≠ 0 ∧ Hypermatrix.contract A x = lam • Hypermatrix.powVec (m - 1) x

theorem isDualEigenvector_def [Fintype V] [CommSemiring R] (A : Hypermatrix m V R[ε])
    (lam : R[ε]) (x : V → R[ε]) :
    IsDualEigenvector A lam x ↔
      stdPartVec x ≠ 0 ∧ Hypermatrix.contract A x = lam • Hypermatrix.powVec (m - 1) x :=
  Iff.rfl

@[simp]
theorem isDualEigenvector_iff [Fintype V] [CommSemiring R] {A : Hypermatrix m V R[ε]}
    {lam : R[ε]} {x : V → R[ε]} :
    IsDualEigenvector A lam x ↔
      stdPartVec x ≠ 0 ∧ Hypermatrix.contract A x = lam • Hypermatrix.powVec (m - 1) x :=
  Iff.rfl

/-- Every dual eigenvector satisfies `Hypermatrix.IsEigenvector` over `R[ε]`. -/
theorem IsDualEigenvector.isEigenvector [Fintype V] [CommSemiring R]
    {A : Hypermatrix m V R[ε]} {lam : R[ε]} {x : V → R[ε]}
    (hx : IsDualEigenvector A lam x) : A.IsEigenvector lam x := by
  refine ⟨fun h0 ↦ hx.1 ?_, hx.2⟩
  ext i
  exact congrArg TrivSqZeroExt.fst (congrFun h0 i)

/-- `lam : R[ε]` is a dual eigenvalue of `A` if it admits a dual eigenvector `x` (`x_s ≠ 0`). -/
def IsDualEigenvalue [Fintype V] [CommSemiring R] (A : Hypermatrix m V R[ε])
    (lam : R[ε]) : Prop :=
  ∃ x : V → R[ε], IsDualEigenvector A lam x

theorem isDualEigenvalue_def [Fintype V] [CommSemiring R] (A : Hypermatrix m V R[ε])
    (lam : R[ε]) :
    IsDualEigenvalue A lam ↔ ∃ x : V → R[ε], IsDualEigenvector A lam x :=
  Iff.rfl

@[simp]
theorem isDualEigenvalue_iff [Fintype V] [CommSemiring R] {A : Hypermatrix m V R[ε]}
    {lam : R[ε]} :
    IsDualEigenvalue A lam ↔ ∃ x : V → R[ε], IsDualEigenvector A lam x :=
  Iff.rfl

end DualCarriers

/-! ### 2. Matrix and generalized-inverse preliminaries (Lemmas 2.1–2.3) -/

section MatrixLemmas

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Lemma 2.1** (`\label{lem2.1}`, `0928.tex:87-100`): for a real square matrix `M` with
`M.rank = (M ^ 2).rank`, if `x ∈ R(M)` and `y ∈ R(Mᵀ)`, then `yᵀ M^\# x = yᵀ M^{(1)} x` for
any `{1}`-inverse `M^{(1)}` of `M`. -/
theorem lem2_1 {M M1 : Matrix n n ℝ} (hrank : M.rank = (M ^ 2).rank)
    {x y : n → ℝ} (hx : x ∈ Set.range M.mulVec) (hy : y ∈ Set.range Mᵀ.mulVec)
    (hM1 : M.IsInnerInverse M1) :
    y ⬝ᵥ (drazinInverse M *ᵥ x) = y ⬝ᵥ (M1 *ᵥ x) := by
  have hGrp : IsGroupInvertible M :=
    isGroupInvertible_iff_rank_eq_rank_pow_two.mpr hrank
  have hDrazinInner : M.IsInnerInverse (drazinInverse M) :=
    hGrp.isReflexiveInverse_drazinInverse.isInnerInverse
  obtain ⟨z1, rfl⟩ := hy
  obtain ⟨z2, rfl⟩ := hx
  have hstep : ∀ G : Matrix n n ℝ, M.IsInnerInverse G →
      (Mᵀ *ᵥ z1) ⬝ᵥ (G *ᵥ (M *ᵥ z2)) = z1 ⬝ᵥ (M *ᵥ z2) := by
    intro G hG
    calc
      (Mᵀ *ᵥ z1) ⬝ᵥ (G *ᵥ (M *ᵥ z2)) = (z1 ᵥ* M) ⬝ᵥ (G *ᵥ (M *ᵥ z2)) := by
        rw [mulVec_transpose]
      _ = z1 ⬝ᵥ (M *ᵥ (G *ᵥ (M *ᵥ z2))) := by
        rw [← Matrix.dotProduct_mulVec z1 M (G *ᵥ (M *ᵥ z2))]
      _ = z1 ⬝ᵥ ((M * G * M) *ᵥ z2) := by
        rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
      _ = z1 ⬝ᵥ (M *ᵥ z2) := by
        rw [hG.mul_mul_eq_self]
  exact (hstep (drazinInverse M) hDrazinInner).trans (hstep M1 hM1).symm

/-- **Lemma 2.2** (`\label{lem2.2}`, `0928.tex:102-104`): if `A` is an irreducible Z-matrix and
`A x = 0` for a strictly positive real vector `x`, then `A` is an irreducible singular M-matrix. -/
theorem lem2_2 {A : Matrix n n ℝ} (hZ : A.IsZMatrix) (hIrr : A.IsBlockIrreducible)
    {x : n → ℝ} (hx : ∀ i, 0 < x i) (hAx : A *ᵥ x = 0) :
    A.IsBlockIrreducible ∧ A.IsSingularMMatrix :=
  ⟨hIrr, have _ := hIrr.nonempty; hZ.isSingularMMatrix_of_exists_pos_mulVec_eq_zero ⟨x, hx, hAx⟩⟩

/-- Every irreducible singular M-matrix `A` annihilates some strictly positive real vector `v`. -/
theorem exists_pos_mulVec_eq_zero_of_isSingularMMatrix {A : Matrix n n ℝ}
    (hIrr : A.IsBlockIrreducible) (hSing : A.IsSingularMMatrix) :
    ∃ v : n → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = 0 := by
  have _ : Nonempty n := hIrr.nonempty
  obtain ⟨⟨α, N, hα0, hN, hρN, hEq⟩, hdet⟩ := hSing
  have hM : A.IsMMatrix := ⟨α, N, hα0, hN, hρN, hEq⟩
  have hZ : A.IsZMatrix := hM.isZMatrix
  let β : ℝ := α + 1
  have hlt : ∀ i : n, A i i < β := fun i ↦ by
    have hAii : A i i = α - N i i := by
      have h := congrFun (congrFun hEq i) i
      simpa [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq] using h
    linarith [hN.apply i i]
  let B : Matrix n n ℝ := β • (1 : Matrix n n ℝ) - A
  have hBirr : B.IsIrreducible := hIrr.isIrreducible_smul_one_sub hZ hlt
  have hB_eq : B = (1 : Matrix n n ℝ) + N := by
    rw [show B = β • (1 : Matrix n n ℝ) - A from rfl, hEq]
    ext i j
    simp [β, add_smul]
  obtain ⟨rB, hrB_pos, v, hv_pos, hBv⟩ := hBirr.exists_mulVec_eq_smul
  have hNv : N *ᵥ v = (rB - 1) • v := by
    have h := congrArg (fun w : n → ℝ ↦ w - v) hBv
    have hsub : (B *ᵥ v) - v = N *ᵥ v := by
      rw [hB_eq, add_mulVec, one_mulVec]
      ext i
      simp
    rw [hsub] at h
    ext i
    have hi := congrFun h i
    simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul] using hi
  have hN_nonneg : ∀ i j : n, 0 ≤ N i j := fun i j ↦ hN.apply i j
  have hv_ne : v ≠ 0 := by
    obtain ⟨i₀⟩ := hIrr.nonempty
    exact Function.ne_iff.mpr ⟨i₀, (hv_pos i₀).ne'⟩
  have hspec_le : ENNReal.ofReal (rB - 1) ≤ spectralRadius ℂ (N.map Complex.ofReal) := by
    refine Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hN_nonneg
      (fun i ↦ (hv_pos i).le) hv_ne (fun i ↦ ?_)
    rw [hNv]
  have hrB_sub : rB - 1 ≤ perronRoot N := by
    have htop : spectralRadius ℂ (N.map Complex.ofReal) ≠ ⊤ := by
      rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot N]
      exact ENNReal.ofReal_ne_top
    have hle := ENNReal.toReal_mono htop hspec_le
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot N,
      ENNReal.toReal_ofReal (perronRoot_nonneg N)] at hle
    by_cases hnonneg : 0 ≤ rB - 1
    · rwa [ENNReal.toReal_ofReal hnonneg] at hle
    · exact (not_le.mp hnonneg).le.trans (perronRoot_nonneg N)
  have hrB_le_β : rB ≤ β := by linarith
  have hperr_B : perronRoot B = rB :=
    perronRoot_eq_of_isIrreducible_mulVec hBirr hrB_pos.le hv_pos hBv
  have hrB_eq_β : rB = β := by
    refine le_antisymm hrB_le_β (by_contra fun hnot ↦ ?_)
    have hlt' : rB < β := lt_of_le_of_ne hrB_le_β (fun h ↦ hnot h.ge)
    have hns : A.IsNonsingularMMatrix :=
      ⟨β, B, by linarith, fun i j ↦ hBirr.nonneg i j, hperr_B.symm ▸ hlt', by simp [B]⟩
    exact hns.det_ne_zero hdet
  refine ⟨v, hv_pos, ?_⟩
  have hAv : A *ᵥ v = (β - rB) • v := by
    have hAB : A = β • (1 : Matrix n n ℝ) - B := by simp [B]
    rw [hAB, sub_mulVec, smul_mulVec, one_mulVec, hBv]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hAv, hrB_eq_β, sub_self, zero_smul]

/-- Rank part of Lemma 2.3: an irreducible singular M-matrix `A` of order `n` has
`A.rank = Fintype.card n - 1`. -/
theorem lem2_3_rank {A : Matrix n n ℝ} (hIrr : A.IsBlockIrreducible)
    (hSing : A.IsSingularMMatrix) :
    A.rank = Fintype.card n - 1 := by
  obtain ⟨v, hv_pos, hAv⟩ := exists_pos_mulVec_eq_zero_of_isSingularMMatrix hIrr hSing
  exact hSing.isZMatrix.rank_of_isBlockIrreducible_of_mulVec_eq_zero hIrr hv_pos hAv

/-- Proper principal submatrix part of Lemma 2.3: every proper principal
submatrix along a non-surjective injection `f : κ → n` is a nonsingular M-matrix. -/
theorem lem2_3_submatrix {A : Matrix n n ℝ} (hIrr : A.IsBlockIrreducible)
    (hSing : A.IsSingularMMatrix) {κ : Type*} [Fintype κ] [DecidableEq κ] (f : κ → n)
    (hf : Function.Injective f) (hnsurj : ¬ Function.Surjective f) :
    (A.submatrix f f).IsNonsingularMMatrix := by
  have hZ : A.IsZMatrix := hSing.isZMatrix
  obtain ⟨v, hv_pos, hAv⟩ := exists_pos_mulVec_eq_zero_of_isSingularMMatrix hIrr hSing
  have hAlmost : A.IsAlmostNonsingularMMatrix :=
    (hZ.isAlmostNonsingularMMatrix_and_det_eq_zero_iff.mpr ⟨hIrr, v, hv_pos, hAv⟩).1
  refine isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨hZ.submatrix_of_injective hf, fun s hs ↦ ?_⟩
  let emb : κ ↪ n := ⟨f, hf⟩
  have hmap_ne : (s.map emb).Nonempty := hs.map
  have hmap_nu : s.map emb ≠ Finset.univ := fun huniv ↦ by
    apply hnsurj
    intro y
    have hy : y ∈ s.map emb := huniv ▸ Finset.mem_univ y
    rcases Finset.mem_map.mp hy with ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  change 0 < (A.submatrix emb emb).principalMinor s
  rw [Matrix.principalMinor_submatrix A emb s]
  exact hAlmost.principalMinor_pos hmap_ne hmap_nu

/-- **Lemma 2.3** (`\label{lem2.3}`, `0928.tex:106-108`): if `A` is an irreducible singular M-matrix
of order `n`, then `rank(A) = n - 1` and every `k × k` (`k < n`) principal submatrix of `A` is
a nonsingular M-matrix. -/
theorem lem2_3 {A : Matrix n n ℝ} (hIrr : A.IsBlockIrreducible) (hSing : A.IsSingularMMatrix) :
    A.rank = Fintype.card n - 1 ∧
      ∀ {k : ℕ}, k < Fintype.card n → ∀ (f : Fin k → n),
        Function.Injective f → (A.submatrix f f).IsNonsingularMMatrix := by
  refine ⟨lem2_3_rank hIrr hSing, fun {k} hk f hf ↦ lem2_3_submatrix hIrr hSing f hf ?_⟩
  intro hsurj
  have hcard := Fintype.card_le_of_surjective f hsurj
  simp only [Fintype.card_fin] at hcard
  omega

/-- In an irreducible singular M-matrix `A` with positive right nullvector `x`, `ker(A)` equals
`{c • x | c : ℝ}`. -/
theorem irreducibleSingularMMatrix_ker_eq_span {A : Matrix n n ℝ}
    (hIrr : A.IsBlockIrreducible) (hSing : A.IsSingularMMatrix) {x : n → ℝ}
    (hx : ∀ i, 0 < x i) (hAx : A *ᵥ x = 0) (z : n → ℝ) :
    A *ᵥ z = 0 ↔ ∃ c : ℝ, z = c • x :=
  hSing.isZMatrix.mulVec_eq_zero_iff_exists_smul_of_isBlockIrreducible hIrr hx hAx z

/-- An irreducible singular M-matrix `A` has a unique positive Euclidean-unit left
nullvector `y`. -/
theorem existsUnique_pos_unit_vecMul_eq_zero_of_isSingularMMatrix {A : Matrix n n ℝ}
    (hIrr : A.IsBlockIrreducible) (hSing : A.IsSingularMMatrix) :
    ∃! y : n → ℝ, (∀ i, 0 < y i) ∧ (∑ i : n, y i ^ 2 = 1) ∧ y ᵥ* A = 0 := by
  have hIrrT : Aᵀ.IsBlockIrreducible := isBlockIrreducible_transpose_iff.mpr hIrr
  have hSingT : Aᵀ.IsSingularMMatrix :=
    ⟨hSing.isMMatrix.transpose, by rw [det_transpose, hSing.det_eq_zero]⟩
  obtain ⟨w, hw_pos, hAw⟩ := exists_pos_mulVec_eq_zero_of_isSingularMMatrix hIrrT hSingT
  have _ : Nonempty n := hIrr.nonempty
  obtain ⟨i₀⟩ := hIrr.nonempty
  have hS_pos : 0 < ∑ i : n, w i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg (w i))
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (hw_pos i₀)⟩
  let c : ℝ := (Real.sqrt (∑ i : n, w i ^ 2))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hS_pos)
  let y : n → ℝ := c • w
  have hy_pos : ∀ i, 0 < y i := fun i ↦ mul_pos hc_pos (hw_pos i)
  have hy_unit : ∑ i : n, y i ^ 2 = 1 := by
    have hsq : Real.sqrt (∑ i : n, w i ^ 2) ^ 2 = ∑ i : n, w i ^ 2 := Real.sq_sqrt hS_pos.le
    calc
      ∑ i : n, y i ^ 2 = ∑ i : n, c ^ 2 * w i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [y, mul_pow]
      _ = c ^ 2 * ∑ i : n, w i ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = 1 := by
        rw [show c ^ 2 = (Real.sqrt (∑ i : n, w i ^ 2) ^ 2)⁻¹ by simp [c, inv_pow], hsq]
        exact inv_mul_cancel₀ hS_pos.ne'
  have hyA : y ᵥ* A = 0 := by
    rw [← mulVec_transpose, show y = c • w from rfl, mulVec_smul, hAw, smul_zero]
  refine ⟨y, ⟨hy_pos, hy_unit, hyA⟩, fun y' ⟨hy'_pos, hy'_unit, hy'A⟩ ↦ ?_⟩
  have hATy' : Aᵀ *ᵥ y' = 0 := by rwa [mulVec_transpose]
  have hATy : Aᵀ *ᵥ y = 0 := by rwa [mulVec_transpose]
  obtain ⟨d, rfl⟩ :=
    (irreducibleSingularMMatrix_ker_eq_span hIrrT hSingT hy_pos hATy y').mp hATy'
  have hd_pos : 0 < d := by
    have h1 : 0 < (d • y) i₀ := hy'_pos i₀
    rw [Pi.smul_apply, smul_eq_mul] at h1
    exact pos_of_mul_pos_left h1 (hy_pos i₀).le
  have hd_sq : d ^ 2 = 1 := by
    have hsum : ∑ i : n, (d * y i) ^ 2 = 1 := by
      simpa only [Pi.smul_apply, smul_eq_mul] using hy'_unit
    calc
      d ^ 2 = d ^ 2 * ∑ i : n, y i ^ 2 := by rw [hy_unit, mul_one]
      _ = ∑ i : n, (d * y i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      _ = 1 := hsum
  have hd1 : d = 1 := (sq_eq_one_iff.mp hd_sq).resolve_right (by linarith)
  simp [hd1]

/-- Every irreducible singular M-matrix `A` is group invertible (`rank(A) = rank(A^2)`). -/
theorem isGroupInvertible_of_isIrreducible_isSingularMMatrix {A : Matrix n n ℝ}
    (hIrr : A.IsBlockIrreducible) (hSing : A.IsSingularMMatrix) :
    IsGroupInvertible A := by
  have _ : Nonempty n := hIrr.nonempty
  obtain ⟨x, hx_pos, hAx⟩ := exists_pos_mulVec_eq_zero_of_isSingularMMatrix hIrr hSing
  obtain ⟨y, ⟨hy_pos, -, hyA⟩, -⟩ :=
    existsUnique_pos_unit_vecMul_eq_zero_of_isSingularMMatrix hIrr hSing
  have hker : LinearMap.ker (A * A).mulVecLin = LinearMap.ker A.mulVecLin := by
    apply le_antisymm
    · intro z hz
      rw [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec] at hz
      obtain ⟨c, hc⟩ :=
        (irreducibleSingularMMatrix_ker_eq_span hIrr hSing hx_pos hAx (A *ᵥ z)).mp hz
      have hdot0 : y ⬝ᵥ (A *ᵥ z) = 0 := by
        rw [Matrix.dotProduct_mulVec, hyA, zero_dotProduct]
      have hdotc : y ⬝ᵥ (A *ᵥ z) = c * (y ⬝ᵥ x) := by
        rw [hc, dotProduct_smul, smul_eq_mul]
      have hyx_pos : 0 < y ⬝ᵥ x := by
        obtain ⟨i₀⟩ := hIrr.nonempty
        exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hy_pos i).le (hx_pos i).le)
          ⟨i₀, Finset.mem_univ i₀, mul_pos (hy_pos i₀) (hx_pos i₀)⟩
      have hc0 : c = 0 := (mul_eq_zero.mp (hdotc.symm.trans hdot0)).resolve_right hyx_pos.ne'
      rw [LinearMap.mem_ker, mulVecLin_apply, hc, hc0, zero_smul]
    · intro z hz
      rw [LinearMap.mem_ker, mulVecLin_apply] at hz ⊢
      rw [← mulVec_mulVec, hz, mulVec_zero]
  have hnullA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hnullAA := LinearMap.finrank_range_add_finrank_ker (A * A).mulVecLin
  rw [hker] at hnullAA
  change A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Module.finrank ℝ (n → ℝ) at hnullA
  change (A * A).rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) =
    Module.finrank ℝ (n → ℝ) at hnullAA
  exact isGroupInvertible_iff_rank_eq_rank_sq.mpr (by omega)

/-- For an irreducible singular M-matrix `A` with positive left nullvector `y`, a vector `b`
lies in `R(A)` if and only if `y ⬝ᵥ b = 0`. -/
theorem range_mulVec_eq_orthogonal_left_nullvector {A : Matrix n n ℝ}
    (hIrr : A.IsBlockIrreducible) (hSing : A.IsSingularMMatrix) {y : n → ℝ}
    (hy_pos : ∀ i, 0 < y i) (hyA : y ᵥ* A = 0) (b : n → ℝ) :
    b ∈ Set.range A.mulVec ↔ y ⬝ᵥ b = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [Matrix.dotProduct_mulVec, hyA, zero_dotProduct]
  · intro hyb
    let φ : (n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ y ⬝ᵥ v
        map_add' := fun u v ↦ dotProduct_add y u v
        map_smul' := fun c v ↦ by simp [dotProduct_smul] }
    have hle : LinearMap.range A.mulVecLin ≤ LinearMap.ker φ := by
      rintro v ⟨z, rfl⟩
      rw [LinearMap.mem_ker]
      change y ⬝ᵥ (A *ᵥ z) = 0
      rw [Matrix.dotProduct_mulVec, hyA, zero_dotProduct]
    have hsurj : Function.Surjective φ := by
      obtain ⟨i₀⟩ := hIrr.nonempty
      intro r
      refine ⟨(r / y i₀) • Pi.single i₀ (1 : ℝ), ?_⟩
      change y ⬝ᵥ ((r / y i₀) • Pi.single i₀ (1 : ℝ)) = r
      rw [dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one,
        div_mul_cancel₀ _ (hy_pos i₀).ne']
    have hfinφ : Module.finrank ℝ (LinearMap.range φ) = 1 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
    have hnullφ := LinearMap.finrank_range_add_finrank_ker φ
    rw [hfinφ] at hnullφ
    have hrankA : A.rank = Fintype.card n - 1 := lem2_3_rank hIrr hSing
    have hfindom : Module.finrank ℝ (n → ℝ) = Fintype.card n := Module.finrank_pi ℝ
    have hfinEq : Module.finrank ℝ (LinearMap.range A.mulVecLin) =
        Module.finrank ℝ (LinearMap.ker φ) := by
      change A.rank = Module.finrank ℝ (LinearMap.ker φ)
      omega
    have hEq := Submodule.eq_of_le_of_finrank_eq hle hfinEq
    have hb_ker : b ∈ LinearMap.ker φ := hyb
    rw [← hEq, LinearMap.mem_range] at hb_ker
    exact hb_ker

/-- For an irreducible singular M-matrix `A` with positive right nullvector `x`, a vector `b`
lies in `R(Aᵀ)` if and only if `b ⬝ᵥ x = 0`. -/
theorem range_vecMul_eq_orthogonal_right_nullvector {A : Matrix n n ℝ}
    (hIrr : A.IsBlockIrreducible) (hSing : A.IsSingularMMatrix) {x : n → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hAx : A *ᵥ x = 0) (b : n → ℝ) :
    b ∈ Set.range Aᵀ.mulVec ↔ b ⬝ᵥ x = 0 := by
  have hIrrT : Aᵀ.IsBlockIrreducible := isBlockIrreducible_transpose_iff.mpr hIrr
  have hSingT : Aᵀ.IsSingularMMatrix :=
    ⟨hSing.isMMatrix.transpose, by rw [det_transpose, hSing.det_eq_zero]⟩
  have hxAT : x ᵥ* Aᵀ = 0 := by
    rwa [← mulVec_transpose, transpose_transpose]
  simpa only [dotProduct_comm b x] using
    range_mulVec_eq_orthogonal_left_nullvector hIrrT hSingT hx_pos hxAT b

end MatrixLemmas

/-! ### 3. Associated digraph and tensor Perron–Frobenius (Lemma 2.4) -/

section TensorLemmas

/-- The paper's associated digraph `Γ_𝒜` (`0928.tex:116`): there is an arc `(i, j)` iff some
nonzero entry `A idx ≠ 0` has head `idx 0 = i`, some tail coordinate `idx k = j` (`1 ≤ k`), and
not all tail coordinates equal `i`. -/
def assocDigraph {m : ℕ} {V R : Type*} [Zero R] (A : Hypermatrix m V R) : Digraph V where
  Adj i j :=
    ∃ idx : Fin m → V, A idx ≠ 0 ∧ (∃ h : 0 < m, idx ⟨0, h⟩ = i) ∧
      (∃ k : Fin m, 1 ≤ k.val ∧ idx k = j) ∧
      ∃ k : Fin m, 1 ≤ k.val ∧ idx k ≠ i

theorem assocDigraph_def {m : ℕ} {V R : Type*} [Zero R] (A : Hypermatrix m V R) :
    assocDigraph A =
      ⟨fun i j ↦
        ∃ idx : Fin m → V, A idx ≠ 0 ∧ (∃ h : 0 < m, idx ⟨0, h⟩ = i) ∧
          (∃ k : Fin m, 1 ≤ k.val ∧ idx k = j) ∧
          ∃ k : Fin m, 1 ≤ k.val ∧ idx k ≠ i⟩ :=
  rfl

@[simp]
theorem assocDigraph_adj {m : ℕ} {V R : Type*} [Zero R] (A : Hypermatrix m V R) (i j : V) :
    (assocDigraph A).Adj i j ↔
      ∃ idx : Fin m → V, A idx ≠ 0 ∧ (∃ h : 0 < m, idx ⟨0, h⟩ = i) ∧
        (∃ k : Fin m, 1 ≤ k.val ∧ idx k = j) ∧
        ∃ k : Fin m, 1 ≤ k.val ∧ idx k ≠ i :=
  Iff.rfl

private lemma assocDigraph_adj_of_ne {m : ℕ} {V R : Type*} [Zero R] {A : Hypermatrix m V R}
    {i j : V} (hij : i ≠ j) (hadj : A.digraph.Adj i j) : (assocDigraph A).Adj i j := by
  obtain ⟨idx, hA, h0, ⟨k, hk1, hkj⟩⟩ := hadj
  exact ⟨idx, hA, h0, ⟨k, hk1, hkj⟩, ⟨k, hk1, hkj.symm ▸ hij.symm⟩⟩

private lemma reflTransGen_digraph_of_assocDigraph {m : ℕ} {V R : Type*} [Zero R]
    {A : Hypermatrix m V R} {u v : V}
    (h : Relation.ReflTransGen (assocDigraph A).Adj u v) :
    Relation.ReflTransGen A.digraph.Adj u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    obtain ⟨idx, hA, h0, h1, -⟩ := hbc
    exact ih.tail ⟨idx, hA, h0, h1⟩

private lemma reflTransGen_assocDigraph_of_digraph {m : ℕ} {V R : Type*} [Zero R]
    {A : Hypermatrix m V R} {u v : V}
    (h : Relation.ReflTransGen A.digraph.Adj u v) :
    Relation.ReflTransGen (assocDigraph A).Adj u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    by_cases heq : b = c
    · subst heq; exact ih
    · exact ih.tail (assocDigraph_adj_of_ne heq hbc)

/-- Strong connectivity of the paper's digraph `assocDigraph A` is equivalent to strong
connectivity of `A.digraph`. -/
theorem isStronglyConnected_assocDigraph_iff_digraph {m : ℕ} {V R : Type*} [Zero R]
    (A : Hypermatrix m V R) :
    (assocDigraph A).IsStronglyConnected ↔ A.digraph.IsStronglyConnected := by
  constructor <;> intro h u v
  · exact reflTransGen_digraph_of_assocDigraph (h u v)
  · exact reflTransGen_assocDigraph_of_digraph (h u v)

/-- For a nonnegative tensor of order `2 ≤ m`, strong connectivity of the paper's digraph
`assocDigraph A` coincides with `Hypermatrix.IsWeaklyIrreducible`. -/
theorem isStronglyConnected_assocDigraph_iff_isWeaklyIrreducible {m : ℕ} {V R : Type*}
    [Zero R] [PartialOrder R] (hm : 2 ≤ m) {A : Hypermatrix m V R} (hA : A.IsNonneg) :
    (assocDigraph A).IsStronglyConnected ↔ A.IsWeaklyIrreducible := by
  rw [isStronglyConnected_assocDigraph_iff_digraph,
    Hypermatrix.isStronglyConnected_digraph_iff_isWeaklyIrreducible hm hA]

/-- **Lemma 2.4** (`\label{lem2.4}`, `0928.tex:117-119`, weakly irreducible form): every
nonnegative weakly irreducible tensor `A` of order `2 ≤ m` on `[Nontrivial V]` has a positive
eigenvalue `λ = ρ(A) > 0` with a strictly positive eigenvector `x`. -/
theorem lem2_4_of_isWeaklyIrreducible {m : ℕ} {V : Type*} [Fintype V] [Nontrivial V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) (hIrr : A.IsWeaklyIrreducible) :
    ∃ (lam : ℝ) (x : V → ℝ),
      0 < lam ∧ (∀ i : V, 0 < x i) ∧ A.IsEigenvector lam x ∧ lam = A.spectralRadius := by
  obtain ⟨x, hx_pos, hx_eig⟩ :=
    Hypermatrix.exists_isEigenvector_spectralRadius_mem_posOrthant hm hA hIrr
  exact ⟨A.spectralRadius, x, hIrr.spectralRadius_pos hm hA,
    Hypermatrix.mem_posOrthant.mp hx_pos, hx_eig, rfl⟩

/-- **Lemma 2.4** (`\label{lem2.4}`, `0928.tex:117-119`, digraph form): restated using strong
connectivity of the paper's associated digraph `assocDigraph A`. -/
theorem lem2_4 {m : ℕ} {V : Type*} [Fintype V] [Nontrivial V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) (hIrr : (assocDigraph A).IsStronglyConnected) :
    ∃ (lam : ℝ) (x : V → ℝ),
      0 < lam ∧ (∀ i : V, 0 < x i) ∧ A.IsEigenvector lam x ∧ lam = A.spectralRadius :=
  lem2_4_of_isWeaklyIrreducible hm hA
    ((isStronglyConnected_assocDigraph_iff_isWeaklyIrreducible hm hA).mp hIrr)

end TensorLemmas

end Papers.arxiv_2509_26202
