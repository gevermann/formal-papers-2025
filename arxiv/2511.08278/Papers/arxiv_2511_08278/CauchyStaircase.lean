module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Zhao, Haobo Jia, Zhuqing Jia, "Robust
   Dynamic Coded Distributed Storage with Partially Storage Constrained Servers",
   arXiv:2511.08278 (v1), https://arxiv.org/abs/2511.08278v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_08278/README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import Papers.arxiv_2511_08278.Model

/-!
# Cauchy Matrices and Generic Staircase Coding for RDCDS

Cauchy evaluation matrices, linear subsystem solving, and the generic staircase block generator
(`SCGen`) and successive interference cancellation decoder (`scDecode`) for Robust Dynamic Coded
Distributed Storage (`arXiv:2511.08278v1`, `rdcds.tex`).

## Main declarations

- **Cauchy nodes and linear subsystem solving**:
  `CauchyNodes`, `CauchyNodes.exists_of_card_le`, `cauchyC`, `cauchyC_def`, `cauchyC_apply`,
  `isUnit_cauchyC_submatrix`, `isUnit_cauchyC_castLE_submatrix`, `mulVec_eq_iff_eq_inv_mulVec`,
  `mul_eq_iff_eq_inv_mul`, `matrix_mul_split_rows`, `solve_submatrix_rows`, `reconstructRows`,
  `reconstructRows_eq`, `solve_submatrix_partition`.
- **Reshape/concatenation and general staircase generator**:
  `reshapeMat`, `reshapeMat_smul`, `flattenMat`, `concatVec`, `concatVec_smul`, `extractVec`,
  `StaircaseSpec`, `assembleBlock`, `assembleBlock_def`, `assembleBlock_apply`,
  `assembleBlock_add`, `assembleBlock_zero`, `assembleBlock_smul`, `scGen`, `scGen_zero_rows`,
  `scGen_add`, `scGen_zero`, `scGen_rep_eq`, `scDecode`, `scGen_decode`.

## Source correspondence

In `rdcds.tex` (`arXiv:2511.08278v1`):
- Section V-B (`General Scheme`, Algorithm `alg:scgen` and successive interference cancellation
  decoding): `CauchyNodes`, `cauchyC`, `StaircaseSpec`, `assembleBlock`, `scGen`, `scDecode`,
  `scGen_decode`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2511_08278

/-! ### 1. Cauchy Nodes, Evaluation Matrices, and Linear Subsystem Solving -/

section CauchyLinear

/-- Disjoint evaluation nodes `x : Fin N → F` and `f : Fin B → F` over a field `F`. -/
structure CauchyNodes (N B : ℕ) (F : Type*) [Field F] where
  /-- Server evaluation nodes `x₁, ..., x_N`. -/
  x : Fin N → F
  /-- Column evaluation nodes `f₁, ..., f_B`. -/
  f : Fin B → F
  /-- Server nodes are pairwise distinct. -/
  hx : Function.Injective x
  /-- Column nodes are pairwise distinct. -/
  hf : Function.Injective f
  /-- Server and column nodes are disjoint (`x i - f j ≠ 0`). -/
  hxf : ∀ i j, x i - f j ≠ 0

/-- Existence of `CauchyNodes N B F` over any finite field `F` with `N + B ≤ Fintype.card F`. -/
theorem CauchyNodes.exists_of_card_le {N B : ℕ} {F : Type*} [Field F] [Fintype F]
    (hcard : N + B ≤ Fintype.card F) : Nonempty (CauchyNodes N B F) := by
  let e : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  let x : Fin N → F := fun i ↦ e.symm ⟨i.1, by omega⟩
  let f : Fin B → F := fun j ↦ e.symm ⟨N + j.1, by omega⟩
  refine ⟨⟨x, f, ?_, ?_, ?_⟩⟩
  · intro i₁ i₂ h
    have hv := congrArg Fin.val (e.symm.injective h)
    exact Fin.ext hv
  · intro j₁ j₂ h
    have hv := congrArg Fin.val (e.symm.injective h)
    exact Fin.ext (by dsimp at hv; omega)
  · intro i j hsub
    have hv := congrArg Fin.val (e.symm.injective (sub_eq_zero.mp hsub))
    dsimp at hv; omega

/-- The `N × B` Cauchy evaluation matrix `C(i, j) = (x i - f j)⁻¹`. -/
def cauchyC {N B : ℕ} {F : Type*} [Field F] (cn : CauchyNodes N B F) :
    Matrix (Fin N) (Fin B) F :=
  Matrix.of fun i j ↦ (cn.x i - cn.f j)⁻¹

/-- Definitional unfolding of `cauchyC`. -/
lemma cauchyC_def {N B : ℕ} {F : Type*} [Field F] (cn : CauchyNodes N B F) :
    cauchyC cn = Matrix.of fun i j ↦ (cn.x i - cn.f j)⁻¹ := rfl

/-- Entrywise evaluation of `cauchyC`. -/
@[simp, grind =]
lemma cauchyC_apply {N B : ℕ} {F : Type*} [Field F] (cn : CauchyNodes N B F)
    (i : Fin N) (j : Fin B) : cauchyC cn i j = (cn.x i - cn.f j)⁻¹ := rfl

/-- Any square submatrix of `cauchyC cn` indexed by injective row and column maps is invertible. -/
theorem isUnit_cauchyC_submatrix {m N B : ℕ} {F : Type*} [Field F] (cn : CauchyNodes N B F)
    {r : Fin m → Fin N} {c : Fin m → Fin B}
    (hr : Function.Injective r) (hc : Function.Injective c) :
    IsUnit ((cauchyC cn).submatrix r c) := by
  change IsUnit (Matrix.cauchySubMatrix (cn.x ∘ r) (cn.f ∘ c))
  exact (Matrix.isUnit_cauchySubMatrix_iff (x := cn.x ∘ r) (y := cn.f ∘ c)
    (fun i j ↦ cn.hxf (r i) (c j))).mpr ⟨cn.hx.comp hr, cn.hf.comp hc⟩

/-- Any square submatrix of `(cauchyC cn).submatrix id (Fin.castLE hB)` is invertible. -/
theorem isUnit_cauchyC_castLE_submatrix {m N R_rows B : ℕ} {F : Type*} [Field F]
    (cn : CauchyNodes N B F) (hB : R_rows ≤ B)
    {r : Fin m → Fin N} {c : Fin m → Fin R_rows}
    (hr : Function.Injective r) (hc : Function.Injective c) :
    IsUnit (((cauchyC cn).submatrix id (Fin.castLE hB)).submatrix r c) := by
  rw [Matrix.submatrix_submatrix]
  exact isUnit_cauchyC_submatrix cn hr ((Fin.castLE_injective hB).comp hc)

/-- Equivalence for solving `A *ᵥ v = y` when `IsUnit A`. -/
theorem mulVec_eq_iff_eq_inv_mulVec {m : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin m) (Fin m) F} (hA : IsUnit A) (v y : Fin m → F) :
    A *ᵥ v = y ↔ v = A⁻¹ *ᵥ y := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det (A := A)).mp hA
  constructor
  · intro h; rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  · intro h; rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]

/-- Equivalence for solving `A * M = B` when `IsUnit A`. -/
theorem mul_eq_iff_eq_inv_mul {m γ : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin m) (Fin m) F} (hA : IsUnit A) (M B : Matrix (Fin m) (Fin γ) F) :
    A * M = B ↔ M = A⁻¹ * B := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det (A := A)).mp hA
  constructor
  · intro h; rw [← h, Matrix.nonsing_inv_mul_cancel_left A M hdet]
  · intro h; rw [h, Matrix.mul_nonsing_inv_cancel_left A B hdet]

/-- Splits `C * M` into unknown rows indexed by injective `c` plus `C * M_kn`. -/
theorem matrix_mul_split_rows {m R_rows γ : ℕ} {F : Type*} [CommRing F]
    (C : Matrix (Fin m) (Fin R_rows) F) (M M_kn : Matrix (Fin R_rows) (Fin γ) F)
    {c : Fin m → Fin R_rows} (hc : Function.Injective c)
    (hzero : ∀ i : Fin m, M_kn (c i) = 0)
    (heq : ∀ r : Fin R_rows, r ∉ Set.range c → M r = M_kn r) :
    C * M = (C.submatrix id c) * (M.submatrix c id) + C * M_kn := by
  classical
  ext a b
  have hdiff : (C * (M - M_kn)) a b = ((C.submatrix id c) * (M.submatrix c id)) a b := by
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.submatrix_apply, id_eq]
    have hsub_zero : ∀ r ∈ (Finset.univ : Finset (Fin R_rows)),
        r ∉ Finset.image c Finset.univ → C a r * (M r b - M_kn r b) = 0 := by
      intro r _ hr
      have hnr : r ∉ Set.range c := fun ⟨i, hi⟩ ↦
        hr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
      simp [congrFun (heq r hnr) b]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image c Finset.univ)) hsub_zero,
      Finset.sum_image (fun i _ j _ hij ↦ hc hij)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [congrFun (hzero i) b]
  have hmul : C * M = C * (M - M_kn) + C * M_kn := by rw [Matrix.mul_sub, sub_add_cancel]
  simpa [Matrix.add_apply, hdiff] using congrFun (congrFun hmul a) b

/-- Solves `C * M = Y` for `M.submatrix c id` in terms of `Y` and `M_kn`. -/
theorem solve_submatrix_rows {m R_rows γ : ℕ} {F : Type*} [Field F]
    {C : Matrix (Fin m) (Fin R_rows) F} {M M_kn : Matrix (Fin R_rows) (Fin γ) F}
    {Y : Matrix (Fin m) (Fin γ) F} {c : Fin m → Fin R_rows}
    (hc : Function.Injective c) (hA : IsUnit (C.submatrix id c))
    (hzero : ∀ i : Fin m, M_kn (c i) = 0)
    (heq : ∀ r : Fin R_rows, r ∉ Set.range c → M r = M_kn r) :
    C * M = Y ↔ M.submatrix c id = (C.submatrix id c)⁻¹ * (Y - C * M_kn) := by
  rw [matrix_mul_split_rows C M M_kn hc hzero heq, ← eq_sub_iff_add_eq, mul_eq_iff_eq_inv_mul hA]

/-- Reconstructs a matrix from unknown rows `U` on `R_unknown` and `M_kn` elsewhere. -/
def reconstructRows {m R_rows γ : ℕ} {F : Type*} (R_unknown : Finset (Fin R_rows))
    (hunk : R_unknown.card = m) (U : Matrix (Fin m) (Fin γ) F)
    (M_kn : Matrix (Fin R_rows) (Fin γ) F) : Matrix (Fin R_rows) (Fin γ) F :=
  Matrix.of fun r col ↦
    if hr : r ∈ R_unknown then U ((R_unknown.orderIsoOfFin hunk).symm ⟨r, hr⟩) col
    else M_kn r col

/-- Definitional unfolding of `reconstructRows`. -/
lemma reconstructRows_def {m R_rows γ : ℕ} {F : Type*} (R_unknown : Finset (Fin R_rows))
    (hunk : R_unknown.card = m) (U : Matrix (Fin m) (Fin γ) F)
    (M_kn : Matrix (Fin R_rows) (Fin γ) F) :
    reconstructRows R_unknown hunk U M_kn = Matrix.of fun r col ↦
      if hr : r ∈ R_unknown then U ((R_unknown.orderIsoOfFin hunk).symm ⟨r, hr⟩) col
      else M_kn r col := rfl

/-- Exactness of `reconstructRows` when `U = M.submatrix (R_unknown.orderEmbOfFin hunk) id`. -/
theorem reconstructRows_eq {m R_rows γ : ℕ} {F : Type*} (R_unknown : Finset (Fin R_rows))
    (hunk : R_unknown.card = m) {M M_kn : Matrix (Fin R_rows) (Fin γ) F}
    {U : Matrix (Fin m) (Fin γ) F}
    (hU : U = M.submatrix (R_unknown.orderEmbOfFin hunk) id)
    (heq : ∀ r : Fin R_rows, r ∉ R_unknown → M r = M_kn r) :
    reconstructRows R_unknown hunk U M_kn = M := by
  ext r col; dsimp [reconstructRows]; split_ifs with hr
  · rw [hU, Matrix.submatrix_apply, id_eq]
    have hidx : R_unknown.orderEmbOfFin hunk ((R_unknown.orderIsoOfFin hunk).symm ⟨r, hr⟩) = r := by
      change ((R_unknown.orderIsoOfFin hunk ((R_unknown.orderIsoOfFin hunk).symm ⟨r, hr⟩) :
        R_unknown) : Fin R_rows) = r
      simp
    rw [hidx]
  · exact (congrFun (heq r hr) col).symm

/-- Partitioned row-splitting solver for `C(Avail, :) * M = Y`. -/
theorem solve_submatrix_partition {m M_srv R_rows γ : ℕ} {F : Type*} [Field F]
    {C : Matrix (Fin M_srv) (Fin R_rows) F} {M M_knownVal : Matrix (Fin R_rows) (Fin γ) F}
    {Y : Matrix (Fin m) (Fin γ) F} (R_known R_unknown : Finset (Fin R_rows))
    (hdisj : Disjoint R_known R_unknown) (huniv : R_known ∪ R_unknown = Finset.univ)
    (hunk : R_unknown.card = m) (Avail : Finset (Fin M_srv)) (hAvail : Avail.card = m)
    (hUnit : IsUnit (((C.submatrix (Avail.orderEmbOfFin hAvail) id).submatrix id
      (R_unknown.orderEmbOfFin hunk))))
    (hknown : ∀ r ∈ R_known, M r = M_knownVal r)
    (hY : (C.submatrix (Avail.orderEmbOfFin hAvail) id) * M = Y) :
    let C_av := C.submatrix (Avail.orderEmbOfFin hAvail) id
    let M_kn : Matrix (Fin R_rows) (Fin γ) F :=
      Matrix.of fun r col ↦ if r ∈ R_known then M_knownVal r col else 0
    M = reconstructRows R_unknown hunk
      ((C_av.submatrix id (R_unknown.orderEmbOfFin hunk))⁻¹ * (Y - C_av * M_kn)) M_kn := by
  intro C_av M_kn
  let c := R_unknown.orderEmbOfFin hunk
  have hzero : ∀ i : Fin m, M_kn (c i) = 0 := fun i ↦ by
    ext col
    have hn : c i ∉ R_known :=
      Finset.disjoint_right.mp hdisj (Finset.orderEmbOfFin_mem R_unknown hunk i)
    simp [M_kn, hn]
  have heq : ∀ r : Fin R_rows, r ∉ Set.range c → M r = M_kn r := fun r hr ↦ by
    have hr_not_unk : r ∉ R_unknown := by
      rwa [← Finset.mem_coe, ← Finset.range_orderEmbOfFin R_unknown hunk]
    have hr_kn : r ∈ R_known :=
      (Finset.mem_union.mp (by rw [huniv]; exact Finset.mem_univ r)).resolve_right hr_not_unk
    ext col; simp [M_kn, hr_kn, congrFun (hknown r hr_kn) col]
  have hU := (solve_submatrix_rows c.injective hUnit hzero heq).mp hY
  refine (reconstructRows_eq R_unknown hunk hU.symm ?_).symm
  intro r hr_not_unk; refine heq r ?_
  rwa [Finset.range_orderEmbOfFin R_unknown hunk, Finset.mem_coe]

end CauchyLinear

/-! ### 2. Reshaping, Concatenation, `StaircaseSpec`, `scGen`, and `scDecode` -/

section Staircase

/-- Row-major reshaping of `v : Fin L → F` into `Matrix (Fin m) (Fin n) F`. -/
def reshapeMat {m n L : ℕ} (h : m * n = L) {F : Type*} (v : Fin L → F) :
    Matrix (Fin m) (Fin n) F :=
  Matrix.of fun i j ↦ v (Fin.cast h (finProdFinEquiv (i, j)))

/-- Definitional unfolding of `reshapeMat`. -/
lemma reshapeMat_def {m n L : ℕ} (h : m * n = L) {F : Type*} (v : Fin L → F) :
    reshapeMat h v = Matrix.of fun i j ↦ v (Fin.cast h (finProdFinEquiv (i, j))) := rfl

/-- Entrywise evaluation of `reshapeMat`. -/
@[simp, grind =]
lemma reshapeMat_apply {m n L : ℕ} (h : m * n = L) {F : Type*} (v : Fin L → F)
    (i : Fin m) (j : Fin n) :
    reshapeMat h v i j = v (Fin.cast h (finProdFinEquiv (i, j))) := rfl

/-- Row-major flattening of `M : Matrix (Fin m) (Fin n) F` into `Fin L → F`. -/
def flattenMat {m n L : ℕ} (h : m * n = L) {F : Type*} (M : Matrix (Fin m) (Fin n) F) :
    Fin L → F := fun idx ↦
  let ij := finProdFinEquiv.symm (Fin.cast h.symm idx); M ij.1 ij.2

/-- Definitional unfolding of `flattenMat`. -/
lemma flattenMat_def {m n L : ℕ} (h : m * n = L) {F : Type*} (M : Matrix (Fin m) (Fin n) F) :
    flattenMat h M = fun idx ↦
      let ij := finProdFinEquiv.symm (Fin.cast h.symm idx); M ij.1 ij.2 := rfl

/-- Flattening after reshaping recovers the original vector. -/
@[simp]
lemma flattenMat_reshapeMat {m n L : ℕ} (h : m * n = L) {F : Type*} (v : Fin L → F) :
    flattenMat h (reshapeMat h v) = v := by
  ext idx; dsimp [flattenMat, reshapeMat]; rw [finProdFinEquiv.apply_symm_apply]; rfl

/-- Reshaping after flattening recovers the original matrix. -/
@[simp]
lemma reshapeMat_flattenMat {m n L : ℕ} (h : m * n = L) {F : Type*}
    (M : Matrix (Fin m) (Fin n) F) : reshapeMat h (flattenMat h M) = M := by
  ext i j; dsimp [flattenMat, reshapeMat]; rw [finProdFinEquiv.symm_apply_apply]

/-- Additivity of `reshapeMat`. -/
@[simp]
lemma reshapeMat_add {m n L : ℕ} (h : m * n = L) {F : Type*} [Add F] (v₁ v₂ : Fin L → F) :
    reshapeMat h (v₁ + v₂) = reshapeMat h v₁ + reshapeMat h v₂ := rfl

/-- `reshapeMat` maps zero to zero. -/
@[simp]
lemma reshapeMat_zero {m n L : ℕ} (h : m * n = L) {F : Type*} [Zero F] :
    reshapeMat h (0 : Fin L → F) = 0 := rfl

/-- Scalar-multiplication linearity of `reshapeMat`. -/
@[simp]
lemma reshapeMat_smul {m n L : ℕ} (h : m * n = L) {F : Type*} [Mul F] (a : F) (v : Fin L → F) :
    reshapeMat h (a • v) = a • reshapeMat h v := rfl

/-- Concatenation of dependent vectors `v r : Fin (len r) → F` into `Fin (∑ r, len r) → F`. -/
def concatVec {k : ℕ} {len : Fin k → ℕ} {F : Type*}
    (v : ∀ r : Fin k, Fin (len r) → F) : Fin (∑ r : Fin k, len r) → F := fun idx ↦
  let rc := finSigmaFinEquiv.symm idx; v rc.1 rc.2

/-- Definitional unfolding of `concatVec`. -/
lemma concatVec_def {k : ℕ} {len : Fin k → ℕ} {F : Type*}
    (v : ∀ r : Fin k, Fin (len r) → F) :
    concatVec v = fun idx ↦ let rc := finSigmaFinEquiv.symm idx; v rc.1 rc.2 := rfl

/-- Extraction of the `r`-th constituent vector from a concatenated vector. -/
def extractVec {k : ℕ} {len : Fin k → ℕ} {F : Type*}
    (w : Fin (∑ r : Fin k, len r) → F) (r : Fin k) : Fin (len r) → F :=
  fun c ↦ w (finSigmaFinEquiv ⟨r, c⟩)

/-- Definitional unfolding of `extractVec`. -/
lemma extractVec_def {k : ℕ} {len : Fin k → ℕ} {F : Type*}
    (w : Fin (∑ r : Fin k, len r) → F) (r : Fin k) :
    extractVec w r = fun c ↦ w (finSigmaFinEquiv ⟨r, c⟩) := rfl

/-- Extracting the `r`-th component from `concatVec v` recovers `v r`. -/
@[simp]
lemma extractVec_concatVec {k : ℕ} {len : Fin k → ℕ} {F : Type*}
    (v : ∀ r : Fin k, Fin (len r) → F) (r : Fin k) :
    extractVec (concatVec v) r = v r := by
  ext c; dsimp [extractVec, concatVec]; rw [finSigmaFinEquiv.symm_apply_apply]

/-- Additivity of `concatVec`. -/
@[simp]
lemma concatVec_add {k : ℕ} {len : Fin k → ℕ} {F : Type*} [Add F]
    (v₁ v₂ : ∀ r : Fin k, Fin (len r) → F) :
    concatVec (v₁ + v₂) = concatVec v₁ + concatVec v₂ := rfl

/-- `concatVec` maps zero to zero. -/
@[simp]
lemma concatVec_zero {k : ℕ} {len : Fin k → ℕ} {F : Type*} [Zero F] :
    concatVec (0 : ∀ r : Fin k, Fin (len r) → F) = 0 := rfl

/-- Scalar-multiplication linearity of `concatVec`. -/
@[simp]
lemma concatVec_smul {k : ℕ} {len : Fin k → ℕ} {F : Type*} [Mul F] (a : F)
    (v : ∀ r : Fin k, Fin (len r) → F) : concatVec (a • v) = a • concatVec v := rfl

/-- Dimension and replication-bound specification for the general staircase code generator. -/
structure StaircaseSpec where
  /-- Total number of rows in every staircase block matrix. -/
  R_rows : ℕ
  /-- Zero-indexed start row for replicated rows. -/
  R_thresh : ℕ
  /-- Number of staircase blocks (`G ≥ 1`). -/
  G : ℕ
  /-- Total message length reshaped into the top `α 0` rows of block `0`. -/
  L_msg : ℕ
  /-- Number of systematic/replicated top rows in each block. -/
  α : Fin G → ℕ
  /-- Number of columns in each block. -/
  γ : Fin G → ℕ
  /-- Total number of active (non-zero-padded) rows in each block. -/
  β : Fin G → ℕ
  /-- At least one block exists. -/
  hG_pos : 0 < G
  /-- Every block has positive top row count. -/
  hα_pos : ∀ j, 0 < α j
  /-- Active rows of each block fit inside `R_rows`. -/
  hβ_le : ∀ j, β j ≤ R_rows
  /-- Top row count does not exceed active row count. -/
  hα_le_β : ∀ j, α j ≤ β j
  /-- Block `0` top submatrix dimensions multiply to `L_msg`. -/
  hblock_zero : α ⟨0, hG_pos⟩ * γ ⟨0, hG_pos⟩ = L_msg
  /-- Block `k + 1` top submatrix size equals total column count of blocks `0..k`. -/
  hblock_succ : ∀ k (hk : k + 1 < G),
    α ⟨k + 1, hk⟩ * γ ⟨k + 1, hk⟩ = ∑ r : Fin (k + 1), γ ⟨r.1, r.isLt.trans hk⟩
  /-- Replicated row indices `R_thresh + k - r` fit strictly inside `Fin R_rows`. -/
  hrep_bounds : ∀ k, k + 1 < G → ∀ r : Fin (k + 1), R_thresh + k - r.1 < R_rows

/-- Assembles one staircase block from top rows, noise rows, and zero-padded tail. -/
def assembleBlock (sp : StaircaseSpec) {F : Type*} [Zero F] (j : Fin sp.G)
    (top : Matrix (Fin (sp.α j)) (Fin (sp.γ j)) F)
    (noise : Matrix (Fin (sp.β j - sp.α j)) (Fin (sp.γ j)) F) :
    Matrix (Fin sp.R_rows) (Fin (sp.γ j)) F :=
  Matrix.of fun row col ↦
    if h1 : row.1 < sp.α j then top ⟨row.1, h1⟩ col
    else if h2 : row.1 < sp.β j then
      noise ⟨row.1 - sp.α j, by have := sp.hα_le_β j; omega⟩ col
    else 0

/-- Definitional unfolding of `assembleBlock`. -/
lemma assembleBlock_def (sp : StaircaseSpec) {F : Type*} [Zero F] (j : Fin sp.G)
    (top : Matrix (Fin (sp.α j)) (Fin (sp.γ j)) F)
    (noise : Matrix (Fin (sp.β j - sp.α j)) (Fin (sp.γ j)) F) :
    assembleBlock sp j top noise = Matrix.of fun row col ↦
      if h1 : row.1 < sp.α j then top ⟨row.1, h1⟩ col
      else if h2 : row.1 < sp.β j then
        noise ⟨row.1 - sp.α j, by have := sp.hα_le_β j; omega⟩ col
      else 0 := rfl

/-- Entrywise evaluation of `assembleBlock`. -/
@[simp, grind =]
lemma assembleBlock_apply (sp : StaircaseSpec) {F : Type*} [Zero F] (j : Fin sp.G)
    (top : Matrix (Fin (sp.α j)) (Fin (sp.γ j)) F)
    (noise : Matrix (Fin (sp.β j - sp.α j)) (Fin (sp.γ j)) F)
    (row : Fin sp.R_rows) (col : Fin (sp.γ j)) :
    assembleBlock sp j top noise row col =
      if h1 : row.1 < sp.α j then top ⟨row.1, h1⟩ col
      else if h2 : row.1 < sp.β j then
        noise ⟨row.1 - sp.α j, by have := sp.hα_le_β j; omega⟩ col
      else 0 := rfl

/-- Additivity of `assembleBlock`. -/
lemma assembleBlock_add (sp : StaircaseSpec) {F : Type*} [AddZeroClass F] (j : Fin sp.G)
    (t₁ t₂ : Matrix (Fin (sp.α j)) (Fin (sp.γ j)) F)
    (n₁ n₂ : Matrix (Fin (sp.β j - sp.α j)) (Fin (sp.γ j)) F) :
    assembleBlock sp j (t₁ + t₂) (n₁ + n₂) =
      assembleBlock sp j t₁ n₁ + assembleBlock sp j t₂ n₂ := by
  ext row col; dsimp [assembleBlock]; split_ifs <;> simp

/-- `assembleBlock` maps zero inputs to the zero matrix. -/
lemma assembleBlock_zero (sp : StaircaseSpec) {F : Type*} [Zero F] (j : Fin sp.G) :
    assembleBlock sp j (0 : Matrix (Fin (sp.α j)) (Fin (sp.γ j)) F) 0 = 0 := by
  ext row col; dsimp [assembleBlock]; split_ifs <;> rfl

/-- Scalar-multiplication linearity of `assembleBlock`. -/
lemma assembleBlock_smul (sp : StaircaseSpec) {F : Type*} [Semiring F] (j : Fin sp.G) (a : F)
    (top : Matrix (Fin (sp.α j)) (Fin (sp.γ j)) F)
    (noise : Matrix (Fin (sp.β j - sp.α j)) (Fin (sp.γ j)) F) :
    assembleBlock sp j (a • top) (a • noise) = a • assembleBlock sp j top noise := by
  ext row col
  simp only [assembleBlock_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- Strong-recursion kernel for `scGen`. -/
def scGenAux (sp : StaircaseSpec) {F : Type*} [Zero F] (W : Fin sp.L_msg → F)
    (Z : ∀ j : Fin sp.G, Matrix (Fin (sp.β j - sp.α j)) (Fin (sp.γ j)) F) :
    ∀ (j : ℕ) (hj : j < sp.G), Matrix (Fin sp.R_rows) (Fin (sp.γ ⟨j, hj⟩)) F
  | 0, hj => assembleBlock sp ⟨0, hj⟩ (reshapeMat sp.hblock_zero W) (Z ⟨0, hj⟩)
  | k + 1, hk =>
    let rep : ∀ r : Fin (k + 1), Fin (sp.γ ⟨r.1, r.isLt.trans hk⟩) → F := fun r col ↦
      scGenAux sp W Z r.1 (r.isLt.trans hk) ⟨sp.R_thresh + k - r.1, sp.hrep_bounds k hk r⟩ col
    assembleBlock sp ⟨k + 1, hk⟩ (reshapeMat (sp.hblock_succ k hk) (concatVec rep)) (Z ⟨k + 1, hk⟩)
termination_by j => j
decreasing_by exact r.isLt

/-- General staircase block generator `SCGen`. -/
def scGen (sp : StaircaseSpec) {F : Type*} [Zero F] (W : Fin sp.L_msg → F)
    (Z : ∀ j : Fin sp.G, Matrix (Fin (sp.β j - sp.α j)) (Fin (sp.γ j)) F)
    (j : Fin sp.G) : Matrix (Fin sp.R_rows) (Fin (sp.γ j)) F :=
  scGenAux sp W Z j.1 j.2

/-- Unfolding of `scGen` at block `0`. -/
lemma scGen_def_zero (sp : StaircaseSpec) {F : Type*} [Zero F] (W : Fin sp.L_msg → F)
    (Z : ∀ j : Fin sp.G, Matrix (Fin (sp.β j - sp.α j)) (Fin (sp.γ j)) F) :
    scGen sp W Z ⟨0, sp.hG_pos⟩ =
      assembleBlock sp ⟨0, sp.hG_pos⟩ (reshapeMat sp.hblock_zero W) (Z ⟨0, sp.hG_pos⟩) := by
  simp [scGen, scGenAux]

/-- Unfolding of `scGen` at block `k + 1`. -/
lemma scGen_def_succ (sp : StaircaseSpec) {F : Type*} [Zero F] (W : Fin sp.L_msg → F)
    (Z : ∀ j : Fin sp.G, Matrix (Fin (sp.β j - sp.α j)) (Fin (sp.γ j)) F)
    (k : ℕ) (hk : k + 1 < sp.G) :
    scGen sp W Z ⟨k + 1, hk⟩ =
      assembleBlock sp ⟨k + 1, hk⟩ (reshapeMat (sp.hblock_succ k hk)
        (concatVec fun r : Fin (k + 1) ↦ fun col ↦
          scGen sp W Z ⟨r.1, r.isLt.trans hk⟩ ⟨sp.R_thresh + k - r.1, sp.hrep_bounds k hk r⟩ col))
        (Z ⟨k + 1, hk⟩) := by
  simp [scGen, scGenAux]

/-- Rows at index `row.1 ≥ sp.β j` in `scGen sp W Z j` are identically zero. -/
theorem scGen_zero_rows (sp : StaircaseSpec) {F : Type*} [Zero F] (W : Fin sp.L_msg → F)
    (Z : ∀ j : Fin sp.G, Matrix (Fin (sp.β j - sp.α j)) (Fin (sp.γ j)) F)
    (j : Fin sp.G) {row : Fin sp.R_rows} (hrow : sp.β j ≤ row.1) (col : Fin (sp.γ j)) :
    scGen sp W Z j row col = 0 := by
  rcases j with ⟨_ | k, hj⟩
  · rw [scGen_def_zero]; dsimp [assembleBlock]
    have hα : ¬ row.1 < sp.α ⟨0, sp.hG_pos⟩ := not_lt_of_ge ((sp.hα_le_β _).trans hrow)
    simp [hα, not_lt_of_ge hrow]
  · rw [scGen_def_succ]; dsimp [assembleBlock]
    have hα : ¬ row.1 < sp.α ⟨k + 1, hj⟩ := not_lt_of_ge ((sp.hα_le_β _).trans hrow)
    simp [hα, not_lt_of_ge hrow]

/-- Top `sp.α ⟨0, _⟩` rows of block `0` equal `reshapeMat sp.hblock_zero W`. -/
lemma scGen_top_zero (sp : StaircaseSpec) {F : Type*} [Zero F] (W : Fin sp.L_msg → F)
    (Z : ∀ j : Fin sp.G, Matrix (Fin (sp.β j - sp.α j)) (Fin (sp.γ j)) F)
    (i : Fin (sp.α ⟨0, sp.hG_pos⟩)) (col : Fin (sp.γ ⟨0, sp.hG_pos⟩)) :
    scGen sp W Z ⟨0, sp.hG_pos⟩
      ⟨i.1, lt_of_lt_of_le i.2 ((sp.hα_le_β _).trans (sp.hβ_le _))⟩ col =
      reshapeMat sp.hblock_zero W i col := by
  rw [scGen_def_zero]; dsimp [assembleBlock]; simp [i.2]

/-- Additivity of `scGen` in `(W, Z)`. -/
theorem scGen_add (sp : StaircaseSpec) {F : Type*} [AddCommGroup F]
    (W₁ W₂ : Fin sp.L_msg → F)
    (Z₁ Z₂ : ∀ j : Fin sp.G, Matrix (Fin (sp.β j - sp.α j)) (Fin (sp.γ j)) F)
    (j : Fin sp.G) :
    scGen sp (W₁ + W₂) (Z₁ + Z₂) j = scGen sp W₁ Z₁ j + scGen sp W₂ Z₂ j := by
  rcases j with ⟨jVal, hj⟩
  induction jVal using Nat.strong_induction_on with
  | ind jVal ih =>
    cases jVal with
    | zero =>
      rw [scGen_def_zero, scGen_def_zero, scGen_def_zero, reshapeMat_add]
      exact assembleBlock_add sp ⟨0, sp.hG_pos⟩ _ _ (Z₁ _) (Z₂ _)
    | succ k =>
      rw [scGen_def_succ, scGen_def_succ, scGen_def_succ]
      have hrep_eq :
          (fun r : Fin (k + 1) ↦ fun col ↦
            scGen sp (W₁ + W₂) (Z₁ + Z₂) ⟨r.1, r.isLt.trans hj⟩
              ⟨sp.R_thresh + k - r.1, sp.hrep_bounds k hj r⟩ col) =
          (fun r : Fin (k + 1) ↦ fun col ↦
            scGen sp W₁ Z₁ ⟨r.1, r.isLt.trans hj⟩
              ⟨sp.R_thresh + k - r.1, sp.hrep_bounds k hj r⟩ col) +
          (fun r : Fin (k + 1) ↦ fun col ↦
            scGen sp W₂ Z₂ ⟨r.1, r.isLt.trans hj⟩
              ⟨sp.R_thresh + k - r.1, sp.hrep_bounds k hj r⟩ col) := by
        ext r col; exact congrFun (congrFun (ih r.1 r.2 (r.isLt.trans hj)) _) col
      rw [hrep_eq, concatVec_add, reshapeMat_add]
      exact assembleBlock_add sp ⟨k + 1, hj⟩ _ _ (Z₁ _) (Z₂ _)

/-- `scGen` maps zero inputs `(0, 0)` to `0`. -/
theorem scGen_zero (sp : StaircaseSpec) {F : Type*} [Zero F] (j : Fin sp.G) :
    scGen sp (0 : Fin sp.L_msg → F) 0 j = 0 := by
  rcases j with ⟨jVal, hj⟩
  induction jVal using Nat.strong_induction_on with
  | ind jVal ih =>
    cases jVal with
    | zero => rw [scGen_def_zero, reshapeMat_zero]; exact assembleBlock_zero sp ⟨0, sp.hG_pos⟩
    | succ k =>
      rw [scGen_def_succ]
      have hrep_eq :
          (fun r : Fin (k + 1) ↦ fun col ↦
            scGen sp (0 : Fin sp.L_msg → F) 0 ⟨r.1, r.isLt.trans hj⟩
              ⟨sp.R_thresh + k - r.1, sp.hrep_bounds k hj r⟩ col) = 0 := by
        ext r col; exact congrFun (congrFun (ih r.1 r.2 (r.isLt.trans hj)) _) col
      rw [hrep_eq, concatVec_zero, reshapeMat_zero]
      exact assembleBlock_zero sp ⟨k + 1, hj⟩

/-- Replication property: extracting slice `r` from the top `α (k + 1)` rows of block `k + 1`
recovers row `R_thresh + k - r.1` of block `r`. -/
theorem scGen_rep_eq (sp : StaircaseSpec) {F : Type*} [Zero F] (W : Fin sp.L_msg → F)
    (Z : ∀ j : Fin sp.G, Matrix (Fin (sp.β j - sp.α j)) (Fin (sp.γ j)) F)
    (k : ℕ) (hk : k + 1 < sp.G) (r : Fin (k + 1)) :
    extractVec (flattenMat (sp.hblock_succ k hk)
      (Matrix.of fun (i : Fin (sp.α ⟨k + 1, hk⟩)) col ↦
        scGen sp W Z ⟨k + 1, hk⟩
          ⟨i.1, lt_of_lt_of_le i.2 ((sp.hα_le_β _).trans (sp.hβ_le _))⟩ col)) r =
      fun col ↦ scGen sp W Z ⟨r.1, r.isLt.trans hk⟩
        ⟨sp.R_thresh + k - r.1, sp.hrep_bounds k hk r⟩ col := by
  have htop :
      (Matrix.of fun (i : Fin (sp.α ⟨k + 1, hk⟩)) col ↦
        scGen sp W Z ⟨k + 1, hk⟩
          ⟨i.1, lt_of_lt_of_le i.2 ((sp.hα_le_β _).trans (sp.hβ_le _))⟩ col) =
        reshapeMat (sp.hblock_succ k hk)
          (concatVec fun r' : Fin (k + 1) ↦ fun col ↦
            scGen sp W Z ⟨r'.1, r'.isLt.trans hk⟩
              ⟨sp.R_thresh + k - r'.1, sp.hrep_bounds k hk r'⟩ col) := by
    ext i col; rw [scGen_def_succ]; dsimp [assembleBlock]; simp [i.2]
  rw [htop, flattenMat_reshapeMat, extractVec_concatVec]

/-- Extracts replicated slice `j` from block `k` (`j.1 < k.1`). -/
def extractRepRow (sp : StaircaseSpec) {F : Type*} (k : Fin sp.G) (hk : 0 < k.1)
    (M : Matrix (Fin sp.R_rows) (Fin (sp.γ k)) F) (j : Fin sp.G) (hjk : j.1 < k.1) :
    Fin (sp.γ j) → F := by
  rcases k with ⟨_ | k', hk'⟩
  · exact False.elim (Nat.not_lt_zero _ hk)
  · exact extractVec (flattenMat (sp.hblock_succ k' hk')
      (Matrix.of fun i col ↦
        M ⟨i.1, lt_of_lt_of_le i.2 ((sp.hα_le_β _).trans (sp.hβ_le _))⟩ col)) ⟨j.1, hjk⟩

private lemma extractRepRow_scGen (sp : StaircaseSpec) {F : Type*} [Zero F]
    (W : Fin sp.L_msg → F)
    (Z : ∀ j : Fin sp.G, Matrix (Fin (sp.β j - sp.α j)) (Fin (sp.γ j)) F)
    (k : Fin sp.G) (hk : 0 < k.1) (j : Fin sp.G) (hjk : j.1 < k.1) :
    extractRepRow sp k hk (scGen sp W Z k) j hjk =
      fun col ↦ scGen sp W Z j ⟨sp.R_thresh + (k.1 - 1) - j.1,
        sp.hrep_bounds (k.1 - 1) (by omega) ⟨j.1, by omega⟩⟩ col := by
  rcases k with ⟨_ | k', hk'⟩
  · exact False.elim (Nat.not_lt_zero _ hk)
  · exact scGen_rep_eq sp W Z k' hk' ⟨j.1, hjk⟩

/-- Finset of unknown active rows in block `j` during SIC decoding. -/
def unknownRows (sp : StaircaseSpec) (J J₁ : ℕ) (hJ_le : J ≤ sp.G)
    (j : Fin J) : Finset (Fin sp.R_rows) :=
  Finset.univ.filter fun r : Fin sp.R_rows ↦
    r.1 < sp.β ⟨j.1, j.2.trans_le hJ_le⟩ ∧
      ¬ (sp.R_thresh ≤ r.1 ∧ r.1 < sp.R_thresh + (J - 1 - j.1) + J₁)

private lemma unknownRows_card (sp : StaircaseSpec) (J J₁ : ℕ) (hJ_le : J ≤ sp.G)
    (j : Fin J) (hK_bound : sp.R_thresh + (J - 1 - j.1) + J₁ ≤ sp.β ⟨j.1, j.2.trans_le hJ_le⟩) :
    (unknownRows sp J J₁ hJ_le j).card =
      sp.β ⟨j.1, j.2.trans_le hJ_le⟩ - (J - 1 - j.1 + J₁) := by
  classical
  let jG : Fin sp.G := ⟨j.1, j.2.trans_le hJ_le⟩
  let A : Finset (Fin sp.R_rows) := Finset.univ.filter fun r : Fin sp.R_rows ↦ r.1 < sp.β jG
  let K : Finset (Fin sp.R_rows) := Finset.univ.filter fun r : Fin sp.R_rows ↦
    sp.R_thresh ≤ r.1 ∧ r.1 < sp.R_thresh + (J - 1 - j.1) + J₁
  have hsub : K ⊆ A := fun r hr ↦ by
    simp only [K, A, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hr.2.trans_le hK_bound
  have hunk_eq : unknownRows sp J J₁ hJ_le j = A \ K := by
    ext r; simp only [unknownRows, A, K, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and]; rfl
  have hA_card : A.card = sp.β jG := by
    rw [← Fintype.card_fin (sp.β jG), ← Finset.card_univ]
    refine (Finset.card_bij (fun (i : Fin (sp.β jG)) _ ↦
        (⟨i.1, i.2.trans_le (sp.hβ_le jG)⟩ : Fin sp.R_rows))
      (fun i _ ↦ by simp [A, i.2])
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun x : Fin sp.R_rows ↦ x.1) h))
      (fun r hr ↦ ?_)).symm
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact ⟨⟨r.1, hr⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hK_card : K.card = J - 1 - j.1 + J₁ := by
    rw [← Fintype.card_fin (J - 1 - j.1 + J₁), ← Finset.card_univ]
    refine (Finset.card_bij (fun (t : Fin (J - 1 - j.1 + J₁)) _ ↦
        (⟨sp.R_thresh + t.1, by
          have hβR : sp.β jG ≤ sp.R_rows := sp.hβ_le jG
          dsimp [jG] at hβR; omega⟩ : Fin sp.R_rows))
      (fun t _ ↦ by simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun t₁ _ t₂ _ h ↦ by
        have hv : sp.R_thresh + t₁.1 = sp.R_thresh + t₂.1 := congrArg Fin.val h
        exact Fin.ext (by omega))
      (fun r hr ↦ ?_)).symm
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact ⟨⟨r.1 - sp.R_thresh, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  rw [hunk_eq, Finset.card_sdiff_of_subset hsub, hA_card, hK_card]

/-- Known-row matrix assembled from previously decoded blocks and `extRows` at step `d`. -/
noncomputable def scKnownMat (sp : StaircaseSpec) {F : Type*} [Field F]
    (J J₁ : ℕ) (hJ_le : J ≤ sp.G)
    (extRows : ∀ j : Fin J, Fin J₁ → Fin (sp.γ ⟨j.1, j.2.trans_le hJ_le⟩) → F)
    (d : ℕ) (hd : d < J)
    (prev : ∀ d' : ℕ, d' < d → Matrix (Fin sp.R_rows) (Fin (sp.γ ⟨J - 1 - d', by omega⟩)) F) :
    Matrix (Fin sp.R_rows) (Fin (sp.γ ⟨J - 1 - d, by omega⟩)) F :=
  let jFin : Fin J := ⟨J - 1 - d, by omega⟩
  let jG : Fin sp.G := ⟨J - 1 - d, jFin.2.trans_le hJ_le⟩
  Matrix.of fun r col ↦
    if h1 : sp.R_thresh ≤ r.1 ∧ r.1 < sp.R_thresh + d then
      let d' := d - 1 - (r.1 - sp.R_thresh)
      have hd' : d' < d := by omega
      let kG : Fin sp.G := ⟨J - 1 - d', by omega⟩
      extractRepRow sp kG (by dsimp [kG]; omega) (prev d' hd') jG (by dsimp [kG, jG]; omega) col
    else if h2 : sp.R_thresh + d ≤ r.1 ∧ r.1 < sp.R_thresh + d + J₁ then
      extRows jFin ⟨r.1 - (sp.R_thresh + d), by omega⟩ col
    else 0

/-- Recursive SIC decoder reconstructing each block `J - 1 - d` from top to bottom. -/
noncomputable def scDecodeStep (sp : StaircaseSpec) {M_srv : ℕ} {F : Type*} [Field F]
    (C : Matrix (Fin M_srv) (Fin sp.R_rows) F) (Avail : Finset (Fin M_srv))
    (J J₁ : ℕ) (hJ_le : J ≤ sp.G)
    (hUnknown_card : ∀ j : Fin J,
      sp.β ⟨j.1, j.2.trans_le hJ_le⟩ - (J - 1 - j.1 + J₁) = Avail.card)
    (hK_bound : ∀ j : Fin J,
      sp.R_thresh + (J - 1 - j.1) + J₁ ≤ sp.β ⟨j.1, j.2.trans_le hJ_le⟩)
    (Y : ∀ j : Fin J, Matrix (Fin Avail.card) (Fin (sp.γ ⟨j.1, j.2.trans_le hJ_le⟩)) F)
    (extRows : ∀ j : Fin J, Fin J₁ → Fin (sp.γ ⟨j.1, j.2.trans_le hJ_le⟩) → F) :
    ∀ (d : ℕ) (hd : d < J), Matrix (Fin sp.R_rows) (Fin (sp.γ ⟨J - 1 - d, by omega⟩)) F
  | d, hd =>
    let jFin : Fin J := ⟨J - 1 - d, by omega⟩
    let M_kn := scKnownMat sp J J₁ hJ_le extRows d hd
      (fun d' hd' ↦ scDecodeStep sp C Avail J J₁ hJ_le hUnknown_card hK_bound Y extRows d'
        (hd'.trans hd))
    let R_unk := unknownRows sp J J₁ hJ_le jFin
    have hunk : R_unk.card = Avail.card := by
      rw [unknownRows_card sp J J₁ hJ_le jFin (hK_bound jFin), hUnknown_card jFin]
    let C_av := C.submatrix (Avail.orderEmbOfFin rfl) id
    let U := (C_av.submatrix id (R_unk.orderEmbOfFin hunk))⁻¹ * (Y jFin - C_av * M_kn)
    reconstructRows R_unk hunk U M_kn
termination_by d => d

private lemma scDecodeStep_eq (sp : StaircaseSpec) {M_srv : ℕ} {F : Type*} [Field F]
    (C : Matrix (Fin M_srv) (Fin sp.R_rows) F)
    (hC : ∀ {m : ℕ} {r : Fin m → Fin M_srv} {c : Fin m → Fin sp.R_rows},
      Function.Injective r → Function.Injective c → IsUnit (C.submatrix r c))
    (Avail : Finset (Fin M_srv)) (J J₁ : ℕ) (hJ_le : J ≤ sp.G)
    (hUnknown_card : ∀ j : Fin J,
      sp.β ⟨j.1, j.2.trans_le hJ_le⟩ - (J - 1 - j.1 + J₁) = Avail.card)
    (hK_bound : ∀ j : Fin J,
      sp.R_thresh + (J - 1 - j.1) + J₁ ≤ sp.β ⟨j.1, j.2.trans_le hJ_le⟩)
    (W : Fin sp.L_msg → F)
    (Z : ∀ j : Fin sp.G, Matrix (Fin (sp.β j - sp.α j)) (Fin (sp.γ j)) F)
    (Y : ∀ j : Fin J, Matrix (Fin Avail.card) (Fin (sp.γ ⟨j.1, j.2.trans_le hJ_le⟩)) F)
    (extRows : ∀ j : Fin J, Fin J₁ → Fin (sp.γ ⟨j.1, j.2.trans_le hJ_le⟩) → F)
    (hY : ∀ j : Fin J, Y j = (C.submatrix (Avail.orderEmbOfFin rfl) id) *
      scGen sp W Z ⟨j.1, j.2.trans_le hJ_le⟩)
    (hext : ∀ (j : Fin J) (s : Fin J₁),
      extRows j s = fun col ↦ scGen sp W Z ⟨j.1, j.2.trans_le hJ_le⟩
        ⟨sp.R_thresh + (J - 1 - j.1) + s.1,
          lt_of_lt_of_le (by have := hK_bound j; omega)
            (sp.hβ_le ⟨j.1, j.2.trans_le hJ_le⟩)⟩ col) :
    ∀ (d : ℕ) (hd : d < J),
      scDecodeStep sp C Avail J J₁ hJ_le hUnknown_card hK_bound Y extRows d hd =
        scGen sp W Z ⟨J - 1 - d, by omega⟩ := by
  classical
  intro d hd
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    let jFin : Fin J := ⟨J - 1 - d, by omega⟩
    let jG : Fin sp.G := ⟨J - 1 - d, jFin.2.trans_le hJ_le⟩
    let M_kn := scKnownMat sp J J₁ hJ_le extRows d hd
      (fun d' hd' ↦ scDecodeStep sp C Avail J J₁ hJ_le hUnknown_card hK_bound Y extRows d'
        (hd'.trans hd))
    let R_unk := unknownRows sp J J₁ hJ_le jFin
    have hunk : R_unk.card = Avail.card := by
      rw [unknownRows_card sp J J₁ hJ_le jFin (hK_bound jFin), hUnknown_card jFin]
    let C_av := C.submatrix (Avail.orderEmbOfFin rfl) id
    let c := R_unk.orderEmbOfFin hunk
    have hA : IsUnit (C_av.submatrix id c) := by
      rw [Matrix.submatrix_submatrix]; exact hC (Avail.orderEmbOfFin rfl).injective c.injective
    have hzero : ∀ i : Fin Avail.card, M_kn (c i) = 0 := fun i ↦ by
      have hmem : (c i).1 < sp.β ⟨jFin.1, jFin.2.trans_le hJ_le⟩ ∧
          ¬ (sp.R_thresh ≤ (c i).1 ∧ (c i).1 < sp.R_thresh + (J - 1 - jFin.1) + J₁) :=
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem R_unk hunk i)).2
      have hd_eq : J - 1 - jFin.1 = d := by dsimp [jFin]; omega
      ext col; dsimp [M_kn, scKnownMat]; split_ifs with h1 h2
      · omega
      · omega
      · rfl
    have heq_rows : ∀ r : Fin sp.R_rows, r ∉ R_unk → scGen sp W Z jG r = M_kn r := fun r hr ↦ by
      have hr' : r.1 < sp.β ⟨jFin.1, jFin.2.trans_le hJ_le⟩ →
          sp.R_thresh ≤ r.1 ∧ r.1 < sp.R_thresh + (J - 1 - jFin.1) + J₁ := by
        simpa [R_unk, unknownRows, not_and] using hr
      have hd_eq : J - 1 - jFin.1 = d := by dsimp [jFin]; omega
      ext col
      by_cases hrβ : r.1 < sp.β jG
      · obtain ⟨hr1, hr2⟩ := hr' hrβ
        dsimp [M_kn, scKnownMat]; split_ifs with h1 h2
        · let d' := d - 1 - (r.1 - sp.R_thresh)
          have hd' : d' < d := by omega
          let kG : Fin sp.G := ⟨J - 1 - d', by omega⟩
          rw [ih d' hd' (hd'.trans hd), extractRepRow_scGen]
          congr 1; exact Fin.ext (by dsimp [kG, jG, d']; omega)
        · have hex := congrFun (hext jFin ⟨r.1 - (sp.R_thresh + d), by omega⟩) col
          dsimp at hex; rw [hex]; congr 1; exact Fin.ext (by dsimp [jFin]; omega)
        · omega
      · have hβle : sp.β jG ≤ r.1 := Nat.le_of_not_lt hrβ
        have hK := hK_bound jFin
        dsimp [M_kn, scKnownMat]; split_ifs with h1 h2
        · exfalso; dsimp [jFin, jG] at *; omega
        · exfalso; dsimp [jFin, jG] at *; omega
        · exact scGen_zero_rows sp W Z jG hβle col
    have heq_range : ∀ r : Fin sp.R_rows, r ∉ Set.range c → scGen sp W Z jG r = M_kn r :=
      fun r hr ↦ heq_rows r (by rwa [← Finset.mem_coe, ← Finset.range_orderEmbOfFin R_unk hunk])
    have hU : (C_av.submatrix id c)⁻¹ * (Y jFin - C_av * M_kn) =
        (scGen sp W Z jG).submatrix c id :=
      ((solve_submatrix_rows c.injective hA hzero heq_range).mp (hY jFin).symm).symm
    rw [scDecodeStep]; exact reconstructRows_eq R_unk hunk hU heq_rows

private lemma scGen_submatrix_cast (sp : StaircaseSpec) {F : Type*} [Zero F]
    (W : Fin sp.L_msg → F) (Z : ∀ j : Fin sp.G, Matrix (Fin (sp.β j - sp.α j)) (Fin (sp.γ j)) F)
    {j₁ j₂ : Fin sp.G} (h : j₁ = j₂) :
    (scGen sp W Z j₂).submatrix id (Fin.cast (congrArg sp.γ h)) = scGen sp W Z j₁ := by
  subst h; rfl

/-- Successive interference cancellation (SIC) decoder for `scGen`. -/
noncomputable def scDecode (sp : StaircaseSpec) {M_srv : ℕ} {F : Type*} [Field F]
    (C : Matrix (Fin M_srv) (Fin sp.R_rows) F) (Avail : Finset (Fin M_srv))
    (J J₁ : ℕ) (hJ_pos : 0 < J) (hJ_le : J ≤ sp.G)
    (hUnknown_card : ∀ j : Fin J,
      sp.β ⟨j.1, j.2.trans_le hJ_le⟩ - (J - 1 - j.1 + J₁) = Avail.card)
    (hK_bound : ∀ j : Fin J,
      sp.R_thresh + (J - 1 - j.1) + J₁ ≤ sp.β ⟨j.1, j.2.trans_le hJ_le⟩)
    (Y : ∀ j : Fin J, Matrix (Fin Avail.card) (Fin (sp.γ ⟨j.1, j.2.trans_le hJ_le⟩)) F)
    (extRows : ∀ j : Fin J, Fin J₁ → Fin (sp.γ ⟨j.1, j.2.trans_le hJ_le⟩) → F) :
    Fin sp.L_msg → F :=
  let hlast : J - 1 < J := Nat.sub_lt hJ_pos Nat.one_pos
  have hzero_eq : (⟨0, sp.hG_pos⟩ : Fin sp.G) = ⟨J - 1 - (J - 1), by omega⟩ :=
    Fin.ext (Nat.sub_self _).symm
  let M0 := (scDecodeStep sp C Avail J J₁ hJ_le hUnknown_card hK_bound Y extRows (J - 1)
    hlast).submatrix id (Fin.cast (congrArg sp.γ hzero_eq))
  flattenMat sp.hblock_zero <| Matrix.of fun i col ↦
    M0 ⟨i.1, lt_of_lt_of_le i.2 ((sp.hα_le_β _).trans (sp.hβ_le _))⟩ col

/-- Definitional unfolding of `scDecode`. -/
lemma scDecode_def (sp : StaircaseSpec) {M_srv : ℕ} {F : Type*} [Field F]
    (C : Matrix (Fin M_srv) (Fin sp.R_rows) F) (Avail : Finset (Fin M_srv))
    (J J₁ : ℕ) (hJ_pos : 0 < J) (hJ_le : J ≤ sp.G)
    (hUnknown_card : ∀ j : Fin J,
      sp.β ⟨j.1, j.2.trans_le hJ_le⟩ - (J - 1 - j.1 + J₁) = Avail.card)
    (hK_bound : ∀ j : Fin J,
      sp.R_thresh + (J - 1 - j.1) + J₁ ≤ sp.β ⟨j.1, j.2.trans_le hJ_le⟩)
    (Y : ∀ j : Fin J, Matrix (Fin Avail.card) (Fin (sp.γ ⟨j.1, j.2.trans_le hJ_le⟩)) F)
    (extRows : ∀ j : Fin J, Fin J₁ → Fin (sp.γ ⟨j.1, j.2.trans_le hJ_le⟩) → F) :
    scDecode sp C Avail J J₁ hJ_pos hJ_le hUnknown_card hK_bound Y extRows =
      let hlast : J - 1 < J := Nat.sub_lt hJ_pos Nat.one_pos
      have hzero_eq : (⟨0, sp.hG_pos⟩ : Fin sp.G) = ⟨J - 1 - (J - 1), by omega⟩ :=
        Fin.ext (Nat.sub_self _).symm
      let M0 := (scDecodeStep sp C Avail J J₁ hJ_le hUnknown_card hK_bound Y extRows (J - 1)
        hlast).submatrix id (Fin.cast (congrArg sp.γ hzero_eq))
      flattenMat sp.hblock_zero (Matrix.of fun i col ↦
        M0 ⟨i.1, lt_of_lt_of_le i.2 ((sp.hα_le_β _).trans (sp.hβ_le _))⟩ col) := rfl

/-- Correctness of the SIC decoder `scDecode` for `scGen`. -/
theorem scGen_decode (sp : StaircaseSpec) {M_srv : ℕ} {F : Type*} [Field F]
    (C : Matrix (Fin M_srv) (Fin sp.R_rows) F)
    (hC : ∀ {m : ℕ} {r : Fin m → Fin M_srv} {c : Fin m → Fin sp.R_rows},
      Function.Injective r → Function.Injective c → IsUnit (C.submatrix r c))
    (Avail : Finset (Fin M_srv)) (J J₁ : ℕ) (hJ_pos : 0 < J) (hJ_le : J ≤ sp.G)
    (hUnknown_card : ∀ j : Fin J,
      sp.β ⟨j.1, j.2.trans_le hJ_le⟩ - (J - 1 - j.1 + J₁) = Avail.card)
    (hK_bound : ∀ j : Fin J,
      sp.R_thresh + (J - 1 - j.1) + J₁ ≤ sp.β ⟨j.1, j.2.trans_le hJ_le⟩)
    (W : Fin sp.L_msg → F)
    (Z : ∀ j : Fin sp.G, Matrix (Fin (sp.β j - sp.α j)) (Fin (sp.γ j)) F)
    (Y : ∀ j : Fin J, Matrix (Fin Avail.card) (Fin (sp.γ ⟨j.1, j.2.trans_le hJ_le⟩)) F)
    (extRows : ∀ j : Fin J, Fin J₁ → Fin (sp.γ ⟨j.1, j.2.trans_le hJ_le⟩) → F)
    (hY : ∀ j : Fin J, Y j = (C.submatrix (Avail.orderEmbOfFin rfl) id) *
      scGen sp W Z ⟨j.1, j.2.trans_le hJ_le⟩)
    (hext : ∀ (j : Fin J) (s : Fin J₁),
      extRows j s = fun col ↦ scGen sp W Z ⟨j.1, j.2.trans_le hJ_le⟩
        ⟨sp.R_thresh + (J - 1 - j.1) + s.1,
          lt_of_lt_of_le (by have := hK_bound j; omega)
            (sp.hβ_le ⟨j.1, j.2.trans_le hJ_le⟩)⟩ col) :
    scDecode sp C Avail J J₁ hJ_pos hJ_le hUnknown_card hK_bound Y extRows = W := by
  rw [scDecode_def]
  have hlast : J - 1 < J := Nat.sub_lt hJ_pos Nat.one_pos
  have hzero_eq : (⟨0, sp.hG_pos⟩ : Fin sp.G) = ⟨J - 1 - (J - 1), by omega⟩ :=
    Fin.ext (Nat.sub_self _).symm
  have hM0_raw := scDecodeStep_eq sp C hC Avail J J₁ hJ_le hUnknown_card hK_bound W Z Y extRows
    hY hext (J - 1) hlast
  dsimp only
  rw [hM0_raw, scGen_submatrix_cast sp W Z hzero_eq]
  have htop : (Matrix.of fun (i : Fin (sp.α ⟨0, sp.hG_pos⟩)) col ↦
      scGen sp W Z ⟨0, sp.hG_pos⟩
        ⟨i.1, lt_of_lt_of_le i.2 ((sp.hα_le_β _).trans (sp.hβ_le _))⟩ col) =
      reshapeMat sp.hblock_zero W := by
    ext i col; exact scGen_top_zero sp W Z i col
  rw [htop, flattenMat_reshapeMat]

end Staircase

end Papers.arxiv_2511_08278
