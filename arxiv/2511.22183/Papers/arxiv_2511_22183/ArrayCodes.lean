module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwei Zhu, Xuantai Wu, Jingjie Lv,
   Qinshan Zhang, Shu-Tao Xia, "Constructions of block MDS LDPC codes from punctured circulant
   matrices", arXiv:2511.22183 (v1), https://arxiv.org/abs/2511.22183. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_22183/README.md.
-/

public import PaperLib.InformationTheory.Coding.ArrayCode
public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import PaperLib.InformationTheory.Coding.CyclicIdempotent
public import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Array Codes, Quasi-Cyclic Codes, Generalized Schur's Formula, and Punctured Circulant Matrices

This module formalizes Sections 2.1–2.3 of Hongwei Zhu, Xuantai Wu, Jingjie Lv, Qinshan Zhang, and
Shu-Tao Xia, *"Constructions of block MDS LDPC codes from punctured circulant matrices"*
(`arXiv:2511.22183v1`) under standard Lean axioms:

1. **Array codes, the Singleton bound, and block parity-check characterizations (Section 2.1)**:
   array weight (`arrayWeight`), array distance (`arrayDist`, `arrayDist_eq_arrayWeight_sub`),
   minimum array distance (`minArrayDist`), the cardinality, base-`q` logarithmic, finite-field,
   and linear-dimension Singleton bounds (`singleton_bound_card`, `singleton_bound_logb`,
   `singleton_bound_logb_of_field`, `singleton_bound_finrank`), block parity-check matrices
   (`blockParityCheckMatrix`, `blockColumn`, `blockArrayCode`, `blockSubmatrix`), and the
   column-independence and block-submatrix invertibility criteria for MDS array codes
   (`isMDSArrayCode_blockArrayCode_iff_linearIndependent`,
   `isMDSArrayCode_blockArrayCode_iff_isUnit_blockSubmatrix`,
   `isMDSArrayCode_blockArrayCode_iff_isUnit_det_blockSubmatrix`,
   `isMDSArrayCode_blockArrayCode_iff_isUnit_blockSubmatrix_strictMono`).
2. **Cyclic and quasi-cyclic codes (Section 2.2)**:
   index-`n₁` quasi-cyclic linear codes (`TauCeti.IsQuasiCyclicCode`), coordinate interleaving
   (`qcInterleaveEquiv`), blockwise cyclic shift (`blockCyclicShift`), the blockwise polynomial
   quotient-ring representation (`qcPolyEquiv`, `qcPolyEquiv_blockCyclicShift`), and quasi-cyclicity
   of row-circulant block array codes (`blockCyclicShift_mem_blockArrayCode_rowCirculant`,
   `isQuasiCyclicCode_qcInterleaveEquiv_blockArrayCode_rowCirculant`).
3. **Generalized Schur's formula, circulant shift matrices, and punctured circulant matrices
   (Section 2.3)**:
   generalized Schur's block-determinant formula for pairwise commuting blocks
   (`det_blockSubmatrix_of_mem_subring`, `det_blockSubmatrix_of_pairwise_commute`,
   `det_blockSubmatrix_rowCirculant`), the basic circulant shift permutation matrix
   (`circulantShiftMatrix`) and its power expansion (`circulantShiftMatrix_pow`,
   `rowCirculant_eq_sum_circulantShiftMatrix_pow`), circulant weight (`IsCirculantWeight`), and the
   puncturing operator (`punctureMatrix`).

## Main declarations

* `Papers.arxiv-2511.22183.arrayWeight`, `Papers.arxiv-2511.22183.arrayDist`,
  `Papers.arxiv-2511.22183.arrayDist_eq_arrayWeight_sub`, `Papers.arxiv-2511.22183.minArrayDist`
* `Papers.arxiv-2511.22183.singleton_bound_card`, `Papers.arxiv-2511.22183.singleton_bound_logb`,
  `Papers.arxiv-2511.22183.singleton_bound_logb_of_field`,
  `Papers.arxiv-2511.22183.singleton_bound_finrank`
* `Papers.arxiv-2511.22183.blockParityCheckMatrix`, `Papers.arxiv-2511.22183.blockColumn`,
  `Papers.arxiv-2511.22183.blockArrayCode`, `Papers.arxiv-2511.22183.mem_blockArrayCode_iff`,
  `Papers.arxiv-2511.22183.blockSubmatrix`
* `Papers.arxiv-2511.22183.isMDSArrayCode_blockArrayCode_iff_linearIndependent`,
  `Papers.arxiv-2511.22183.isMDSArrayCode_blockArrayCode_iff_isUnit_blockSubmatrix`,
  `Papers.arxiv-2511.22183.isMDSArrayCode_blockArrayCode_iff_isUnit_det_blockSubmatrix`,
  `Papers.arxiv-2511.22183.isMDSArrayCode_blockArrayCode_iff_isUnit_blockSubmatrix_strictMono`
* `Papers.arxiv-2511.22183.blockCyclicShift`, `Papers.arxiv-2511.22183.qcInterleaveEquiv`,
  `Papers.arxiv-2511.22183.qcPolyEquiv`, `Papers.arxiv-2511.22183.qcPolyEquiv_blockCyclicShift`,
  `Papers.arxiv-2511.22183.blockCyclicShift_mem_blockArrayCode_rowCirculant`,
  `Papers.arxiv-2511.22183.isQuasiCyclicCode_qcInterleaveEquiv_blockArrayCode_rowCirculant`
* `Papers.arxiv-2511.22183.det_blockSubmatrix_of_mem_subring`,
  `Papers.arxiv-2511.22183.det_blockSubmatrix_of_pairwise_commute`,
  `Papers.arxiv-2511.22183.det_blockSubmatrix_rowCirculant`
* `Papers.arxiv-2511.22183.circulantShiftMatrix`,
  `Papers.arxiv-2511.22183.circulantShiftMatrix_pow`,
  `Papers.arxiv-2511.22183.rowCirculant_eq_sum_circulantShiftMatrix_pow`,
  `Papers.arxiv-2511.22183.IsCirculantWeight`, `Papers.arxiv-2511.22183.punctureMatrix`

## Source correspondence

* `2025-09-01-Block-MDS-LDPC-cdoes-from-PUCM.tex`, lines 200–336:
  * Section 2.1 (Array codes): Theorem 1 (`\label{Singletonbound}`, Eq. `\label{Singleton2}`),
    Eq. `\label{arrayparity-checkform}`, Eq. `\label{H2}`, Proposition 2.
  * Section 2.2 (Cyclic codes and quasi-cyclic codes): `TauCeti.IsQuasiCyclicCode`, `qcPolyEquiv`,
    `qcPolyEquiv_blockCyclicShift`.
  * Section 2.3 (Block matrices, circulant matrices and punctured circulant matrices):
    Lemma 3, Eq. `\label{CM1}`, `circulantShiftMatrix`, `IsCirculantWeight`,
    `punctureMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2511_22183

/-! ### 1. Array Codes, the Singleton Bound, and Block Parity-Check Characterizations -/

section ArrayCodes

/-- The array weight $w_A(\Gamma) = \#\{j \in \mathrm{Fin}\ n \mid \Gamma_j \neq 0\}$ of an
$N \times n$ array $\Gamma$ (modeled in column-major node-first form `Fin n → Fin N → α`), equal
to the node-level Hamming weight `hammingNorm Γ`. -/
def arrayWeight {n N : ℕ} {α : Type*} [Zero α] [DecidableEq α] (Γ : Fin n → Fin N → α) : ℕ :=
  hammingNorm Γ

/-- Defining equation for `arrayWeight`. -/
theorem arrayWeight_def {n N : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (Γ : Fin n → Fin N → α) : arrayWeight Γ = hammingNorm Γ := rfl

/-- Explicit filter-cardinality formula for `arrayWeight`. -/
@[simp, grind =]
theorem arrayWeight_eq_card_filter {n N : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (Γ : Fin n → Fin N → α) :
    arrayWeight Γ = (Finset.univ.filter fun j : Fin n ↦ Γ j ≠ 0).card := rfl

/-- The zero array has array weight `0`. -/
theorem arrayWeight_zero {n N : ℕ} {α : Type*} [Zero α] [DecidableEq α] :
    arrayWeight (0 : Fin n → Fin N → α) = 0 := hammingNorm_zero

/-- The array distance $d_A(c_1, c_2) = \#\{j \in \mathrm{Fin}\ n \mid c_{1, j} \neq c_{2, j}\}$
between two $N \times n$ arrays, equal to the node-level Hamming distance `hammingDist c₁ c₂`. -/
def arrayDist {n N : ℕ} {α : Type*} [DecidableEq α] (c₁ c₂ : Fin n → Fin N → α) : ℕ :=
  hammingDist c₁ c₂

/-- Defining equation for `arrayDist`. -/
theorem arrayDist_def {n N : ℕ} {α : Type*} [DecidableEq α] (c₁ c₂ : Fin n → Fin N → α) :
    arrayDist c₁ c₂ = hammingDist c₁ c₂ := rfl

/-- Explicit filter-cardinality formula for `arrayDist`. -/
@[simp, grind =]
theorem arrayDist_eq_card_filter {n N : ℕ} {α : Type*} [DecidableEq α]
    (c₁ c₂ : Fin n → Fin N → α) :
    arrayDist c₁ c₂ = (Finset.univ.filter fun j : Fin n ↦ c₁ j ≠ c₂ j).card := rfl

/-- Over an additive group alphabet, the array distance between two arrays equals the array weight
of their difference. -/
theorem arrayDist_eq_arrayWeight_sub {n N : ℕ} {α : Type*} [AddGroup α] [DecidableEq α]
    (c₁ c₂ : Fin n → Fin N → α) :
    arrayDist c₁ c₂ = arrayWeight (c₁ - c₂) := by
  simp [arrayDist_eq_card_filter, arrayWeight_eq_card_filter, sub_ne_zero]

/-- The minimum array distance $d_A(\mathcal{C})$ of an array code
$\mathcal{C} \subseteq (\Sigma^N)^n$, defined as its node-level minimum Hamming distance
`C.hammingMinDist`. -/
noncomputable def minArrayDist {n N : ℕ} {α : Type*} [DecidableEq α]
    (C : Set (Fin n → Fin N → α)) : ℕ := C.hammingMinDist

/-- Defining equation for `minArrayDist`. -/
theorem minArrayDist_def {n N : ℕ} {α : Type*} [DecidableEq α]
    (C : Set (Fin n → Fin N → α)) : minArrayDist C = C.hammingMinDist := rfl

/-- Unfolding `minArrayDist` to `Set.hammingMinDist`. -/
@[simp, grind =]
theorem minArrayDist_eq_hammingMinDist {n N : ℕ} {α : Type*} [DecidableEq α]
    (C : Set (Fin n → Fin N → α)) : minArrayDist C = C.hammingMinDist := rfl

/-- **Singleton bound for array codes (cardinality form)**: every nontrivial array code
$\mathcal{C} \subseteq (\mathbb{F}_q^N)^n$ with at least two distinct codewords satisfies
$|\mathcal{C}| \le q^{N(n + 1 - d_A(\mathcal{C}))}$. -/
theorem singleton_bound_card {n N : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {C : Set (Fin n → Fin N → F)} (hC : C.Nontrivial) :
    C.ncard ≤ (Fintype.card F) ^ (N * (n + 1 - minArrayDist C)) := by
  have hbound := Set.natCard_le_pow_card_sub_hammingMinDist_add_one hC
  have hd_le : C.hammingMinDist ≤ n := by
    simpa [Fintype.card_fin] using (Set.hammingMinDist_le_card (C := C))
  have hexp : Fintype.card (Fin n) - C.hammingMinDist + 1 = n + 1 - minArrayDist C := by
    rw [Fintype.card_fin, minArrayDist_def]; omega
  rw [Set.ncard_def]
  calc
    Nat.card C ≤ Fintype.card (Fin N → F) ^ (Fintype.card (Fin n) - C.hammingMinDist + 1) := hbound
    _ = ((Fintype.card F) ^ N) ^ (n + 1 - minArrayDist C) := by
      rw [Fintype.card_fun, Fintype.card_fin, hexp]
    _ = (Fintype.card F) ^ (N * (n + 1 - minArrayDist C)) := by rw [← pow_mul]

/-- **Singleton bound for array codes (base-$q$ logarithmic form)**: every nontrivial array code
$\mathcal{C} \subseteq (\Sigma^N)^n$ over a finite alphabet $F$ of size $q = |F| > 1$ satisfies
$\log_q |\mathcal{C}| \le N(n + 1 - d_A(\mathcal{C}))$. -/
theorem singleton_bound_logb {n N : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {C : Set (Fin n → Fin N → F)} (hq : 1 < Fintype.card F) (hC : C.Nontrivial) :
    Real.logb (Fintype.card F) (C.ncard : ℝ) ≤
      (N : ℝ) * ((n : ℝ) + 1 - (minArrayDist C : ℝ)) := by
  have hq_real : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hq
  have hC_pos : 0 < C.ncard := (Set.ncard_pos (Set.toFinite C)).mpr hC.nonempty
  have hC_real_pos : (0 : ℝ) < (C.ncard : ℝ) := by exact_mod_cast hC_pos
  have hcard : (C.ncard : ℝ) ≤ ((Fintype.card F : ℝ) ^ (N * (n + 1 - minArrayDist C))) := by
    exact_mod_cast singleton_bound_card hC
  have hlog := Real.logb_le_logb_of_le hq_real hC_real_pos hcard
  rw [← Real.rpow_natCast, Real.logb_rpow (by linarith) (ne_of_gt hq_real)] at hlog
  have hd_le : minArrayDist C ≤ n + 1 := by
    have h1 : C.hammingMinDist ≤ n := by
      simpa [Fintype.card_fin] using (Set.hammingMinDist_le_card (C := C))
    rw [minArrayDist_def]; omega
  have hcast : ((N * (n + 1 - minArrayDist C) : ℕ) : ℝ) =
      (N : ℝ) * ((n : ℝ) + 1 - (minArrayDist C : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_sub hd_le, Nat.cast_add, Nat.cast_one]
  rwa [hcast] at hlog

/-- **Singleton bound for array codes over a finite field**: every nontrivial array code
$\mathcal{C} \subseteq (F^N)^n$ over a finite field $F$ satisfies
$\log_{|F|} |\mathcal{C}| \le N(n + 1 - d_A(\mathcal{C}))$. -/
theorem singleton_bound_logb_of_field {n N : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {C : Set (Fin n → Fin N → F)} (hC : C.Nontrivial) :
    Real.logb (Fintype.card F) (C.ncard : ℝ) ≤
      (N : ℝ) * ((n : ℝ) + 1 - (minArrayDist C : ℝ)) :=
  singleton_bound_logb Fintype.one_lt_card hC

/-- **Linear Singleton bound for array codes**: over any field $F$, every nonzero linear array code
$\mathcal{C} \le (F^N)^n$ satisfies $\dim_F \mathcal{C} \le N(n + 1 - d_A(\mathcal{C}))$. -/
theorem singleton_bound_finrank {n N : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {C : TauCeti.LinearArrayCode F (Fin n) (Fin N)} (hC : C ≠ ⊥) :
    Module.finrank F C ≤ N * (n + 1 - minArrayDist (C : Set (Fin n → Fin N → F))) := by
  classical
  have hnt : (C : Set (Fin n → Fin N → F)).Nontrivial := by
    obtain ⟨c, hcC, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
    exact ⟨0, C.zero_mem, c, hcC, hc0.symm⟩
  have hd_pos : 0 < (C : Set (Fin n → Fin N → F)).hammingMinDist :=
    Set.hammingMinDist_pos_iff.mpr hnt
  have hd_le : (C : Set (Fin n → Fin N → F)).hammingMinDist ≤ n := by
    simpa [Fintype.card_fin] using
      (Set.hammingMinDist_le_card (C := (C : Set (Fin n → Fin N → F))))
  have hk : n + 1 - minArrayDist (C : Set (Fin n → Fin N → F)) ≤
      (Set.univ : Set (Fin n)).ncard := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, minArrayDist_def]; omega
  obtain ⟨s, -, hs_card⟩ := Set.exists_subset_card_eq hk
  have hsc : sᶜ.ncard < (C : Set (Fin n → Fin N → F)).hammingMinDist := by
    have hsum := Set.ncard_add_ncard_compl s
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, hs_card, minArrayDist_def] at hsum; omega
  let _ : Fintype s := Fintype.ofFinite s
  let f : C →ₗ[F] (s → Fin N → F) :=
    (LinearMap.funLeft F (Fin N → F) (Subtype.val : s → Fin n)).domRestrict C
  have hf_inj : Function.Injective f :=
    Set.injective_restrict_of_ncard_compl_lt_hammingMinDist hsc
  have hfin_s : Module.finrank F (s → Fin N → F) =
      N * (n + 1 - minArrayDist (C : Set (Fin n → Fin N → F))) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Set.fintypeCard_eq_ncard,
      hs_card, mul_comm]
  rw [← hfin_s]
  exact LinearMap.finrank_le_finrank_of_injective hf_inj

/-- The flattened $r N \times n N$ parity-check matrix $H = (A_{i, j})_{i \in \mathrm{Fin}\ r,\,
j \in \mathrm{Fin}\ n}$ assembled from an $r \times n$ grid of $N \times N$ square blocks
$A_{i, j}$. -/
def blockParityCheckMatrix {r n N : ℕ} {F : Type*}
    (A : Fin r → Fin n → Matrix (Fin N) (Fin N) F) : Matrix (Fin r × Fin N) (Fin n × Fin N) F :=
  Matrix.of fun p q ↦ A p.1 q.1 p.2 q.2

/-- Defining equation for `blockParityCheckMatrix`. -/
theorem blockParityCheckMatrix_def {r n N : ℕ} {F : Type*}
    (A : Fin r → Fin n → Matrix (Fin N) (Fin N) F) :
    blockParityCheckMatrix A = Matrix.of fun p q ↦ A p.1 q.1 p.2 q.2 := rfl

/-- Entrywise evaluation of `blockParityCheckMatrix`. -/
@[simp, grind =]
theorem blockParityCheckMatrix_apply {r n N : ℕ} {F : Type*}
    (A : Fin r → Fin n → Matrix (Fin N) (Fin N) F) (p : Fin r × Fin N) (q : Fin n × Fin N) :
    blockParityCheckMatrix A p q = A p.1 q.1 p.2 q.2 := rfl

/-- `blockParityCheckMatrix A` coincides with `Matrix.comp` applied to `Matrix.of A`. -/
theorem blockParityCheckMatrix_eq_comp {r n N : ℕ} {F : Type*}
    (A : Fin r → Fin n → Matrix (Fin N) (Fin N) F) :
    blockParityCheckMatrix A =
      Matrix.comp (Fin r) (Fin n) (Fin N) (Fin N) F (Matrix.of A) := rfl

/-- The $j$-th block column $H_j = (A_{1, j}^\top, \dots, A_{r, j}^\top)^\top$ of size
$r N \times N$ in the block parity-check matrix $H$. -/
def blockColumn {r n N : ℕ} {F : Type*}
    (A : Fin r → Fin n → Matrix (Fin N) (Fin N) F) (j : Fin n) : Matrix (Fin r × Fin N) (Fin N) F :=
  Matrix.of fun p b ↦ A p.1 j p.2 b

/-- Defining equation for `blockColumn`. -/
theorem blockColumn_def {r n N : ℕ} {F : Type*}
    (A : Fin r → Fin n → Matrix (Fin N) (Fin N) F) (j : Fin n) :
    blockColumn A j = Matrix.of fun p b ↦ A p.1 j p.2 b := rfl

/-- Entrywise evaluation of `blockColumn`. -/
@[simp, grind =]
theorem blockColumn_apply {r n N : ℕ} {F : Type*}
    (A : Fin r → Fin n → Matrix (Fin N) (Fin N) F) (j : Fin n) (p : Fin r × Fin N) (b : Fin N) :
    blockColumn A j p b = A p.1 j p.2 b := rfl

/-- The linear array code $\mathcal{C} \le (F^N)^n$ with sub-packetization level $N$ checked by the
block parity-check matrix $H = (A_{i, j})$. -/
def blockArrayCode {r n N : ℕ} {F : Type*} [Field F]
    (A : Fin r → Fin n → Matrix (Fin N) (Fin N) F) : TauCeti.LinearArrayCode F (Fin n) (Fin N) :=
  TauCeti.arrayCheckedBy (blockParityCheckMatrix A)

/-- Defining equation for `blockArrayCode`. -/
theorem blockArrayCode_def {r n N : ℕ} {F : Type*} [Field F]
    (A : Fin r → Fin n → Matrix (Fin N) (Fin N) F) :
    blockArrayCode A = TauCeti.arrayCheckedBy (blockParityCheckMatrix A) := rfl

/-- Block parity-check equation characterization of `blockArrayCode A`: an array
$c = (C_j)_{j \in \mathrm{Fin}\ n}$ belongs to `blockArrayCode A` if and only if
$\sum_{j=0}^{n-1} A_{i, j} C_j = 0$ for every block row $i \in \mathrm{Fin}\ r$. -/
@[simp, grind =]
theorem mem_blockArrayCode_iff {r n N : ℕ} {F : Type*} [Field F]
    {A : Fin r → Fin n → Matrix (Fin N) (Fin N) F} {c : Fin n → Fin N → F} :
    c ∈ blockArrayCode A ↔ ∀ i : Fin r, ∑ j : Fin n, (A i j) *ᵥ (c j) = 0 := by
  rw [blockArrayCode_def, TauCeti.mem_arrayCheckedBy_iff]
  refine ⟨fun h i ↦ funext fun a ↦ ?_, fun h ↦ funext fun ⟨i, a⟩ ↦ ?_⟩
  · have ha := congrFun h (i, a)
    simp only [Matrix.mulVec, dotProduct, blockParityCheckMatrix_apply,
      TauCeti.arrayFlattenLinearEquiv_apply, Pi.zero_apply, Fintype.sum_prod_type] at ha
    simpa only [Finset.sum_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] using ha
  · have ha := congrFun (h i) a
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at ha
    simpa only [Matrix.mulVec, dotProduct, blockParityCheckMatrix_apply,
      TauCeti.arrayFlattenLinearEquiv_apply, Pi.zero_apply, Fintype.sum_prod_type] using ha

/-- The $r \times r$ block submatrix
$M_{(t_1, \dots, t_r)} = (A_{i, t_j})_{i, j \in \mathrm{Fin}\ r}$ of size $r N \times r N$
selected by column indices $t : \mathrm{Fin}\ r \to \mathrm{Fin}\ n$. -/
def blockSubmatrix {r n N : ℕ} {F : Type*}
    (A : Fin r → Fin n → Matrix (Fin N) (Fin N) F) (t : Fin r → Fin n) :
    Matrix (Fin r × Fin N) (Fin r × Fin N) F :=
  Matrix.comp (Fin r) (Fin r) (Fin N) (Fin N) F (Matrix.of fun i j ↦ A i (t j))

/-- Defining equation for `blockSubmatrix`. -/
theorem blockSubmatrix_def {r n N : ℕ} {F : Type*}
    (A : Fin r → Fin n → Matrix (Fin N) (Fin N) F) (t : Fin r → Fin n) :
    blockSubmatrix A t =
      Matrix.comp (Fin r) (Fin r) (Fin N) (Fin N) F (Matrix.of fun i j ↦ A i (t j)) := rfl

/-- Entrywise evaluation of `blockSubmatrix`. -/
@[simp, grind =]
theorem blockSubmatrix_apply {r n N : ℕ} {F : Type*}
    (A : Fin r → Fin n → Matrix (Fin N) (Fin N) F) (t : Fin r → Fin n) (p q : Fin r × Fin N) :
    blockSubmatrix A t p q = A p.1 (t q.1) p.2 q.2 := rfl

/-- `blockSubmatrix A t` is the column submatrix of `blockParityCheckMatrix A` along
`Prod.map t id`. -/
theorem blockSubmatrix_eq_submatrix_blockParityCheckMatrix {r n N : ℕ} {F : Type*}
    (A : Fin r → Fin n → Matrix (Fin N) (Fin N) F) (t : Fin r → Fin n) :
    blockSubmatrix A t = (blockParityCheckMatrix A).submatrix id (Prod.map t id) := rfl

private lemma mulVecLin_injective_iff_linearIndependent_col
    {ρ ι F : Type*} [Field F] [Fintype ι] (M : Matrix ρ ι F) :
    Function.Injective M.mulVecLin ↔ LinearIndependent F M.col := by
  rw [← LinearMap.ker_eq_bot, Fintype.linearIndependent_iff]
  constructor
  · intro hker g hg i
    have hmul : M.mulVecLin g = 0 := funext fun r ↦ by
      simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
        Pi.smul_apply, Matrix.col_apply, smul_eq_mul, mul_comm, Pi.zero_apply] using congrFun hg r
    exact congrFun ((Submodule.eq_bot_iff _).mp hker g hmul) i
  · intro hli
    rw [Submodule.eq_bot_iff]
    intro g hg
    refine funext fun i ↦ hli g (funext fun r ↦ ?_) i
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
      Pi.smul_apply, Matrix.col_apply, smul_eq_mul, mul_comm, Pi.zero_apply] using congrFun hg r

private lemma mulVecLin_injective_iff_isUnit
    {ι F : Type*} [Field F] [Fintype ι] [DecidableEq ι] (M : Matrix ι ι F) :
    Function.Injective M.mulVecLin ↔ IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  constructor
  · intro hinj hdet
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hv0 (hinj (hMv.trans (map_zero M.mulVecLin).symm))
  · intro hdet
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hv⟩)

/-- **Block column independence criterion for MDS array codes**: for $k \le n$ and $r = n - k$,
the linear array code `blockArrayCode A` is an $(n, k)$ MDS array code if and only if for every
$(n - k)$-element subset $S \subseteq \mathrm{Fin}\ n$ of nodes, the $(n - k) N$ columns of the
block columns $H_j = \mathrm{blockColumn}\ A\ j$ ($j \in S$) are linearly independent over $F$. -/
theorem isMDSArrayCode_blockArrayCode_iff_linearIndependent
    {r n N : ℕ} {F : Type*} [Field F]
    (A : Fin r → Fin n → Matrix (Fin N) (Fin N) F) {k : ℕ} (hk : k ≤ n) (hr : r = n - k) :
    TauCeti.IsMDSArrayCode (blockArrayCode A) k ↔
      ∀ Fset : Finset (Fin n), Fset.card = n - k →
        LinearIndependent F (fun q : Fset × Fin N ↦ (blockColumn A q.1.1).col q.2) := by
  have hk' : k ≤ Fintype.card (Fin n) := by simpa [Fintype.card_fin] using hk
  have hρ : Fintype.card (Fin r × Fin N) =
      (Fintype.card (Fin n) - k) * Fintype.card (Fin N) := by
    simp [Fintype.card_prod, Fintype.card_fin, hr]
  rw [blockArrayCode_def,
    TauCeti.isMDSArrayCode_iff_arrayCheckedBy_submatrix_injective
      (blockParityCheckMatrix A) k hk' hρ]
  refine forall_congr' fun Fset ↦ imp_congr (by simp [Fintype.card_fin]) ?_
  rw [mulVecLin_injective_iff_linearIndependent_col]; rfl

/-- **Block submatrix invertibility criterion for MDS array codes (strictly increasing indices)**:
for $r \le n$, `blockArrayCode A` is an $(n, n - r)$ MDS array code if and only if for every
strictly increasing map $t : \mathrm{Fin}\ r \to \mathrm{Fin}\ n$, the $r \times r$ block
submatrix `blockSubmatrix A t` is invertible. -/
theorem isMDSArrayCode_blockArrayCode_iff_isUnit_blockSubmatrix_strictMono
    {r n N : ℕ} {F : Type*} [Field F]
    (A : Fin r → Fin n → Matrix (Fin N) (Fin N) F) (hr : r ≤ n) :
    TauCeti.IsMDSArrayCode (blockArrayCode A) (n - r) ↔
      ∀ t : Fin r → Fin n, StrictMono t → IsUnit (blockSubmatrix A t) := by
  have hk : n - r ≤ Fintype.card (Fin n) := by simp [Fintype.card_fin]
  have hρ : Fintype.card (Fin r × Fin N) =
      (Fintype.card (Fin n) - (n - r)) * Fintype.card (Fin N) := by
    simp [Fintype.card_prod, Fintype.card_fin]; omega
  rw [blockArrayCode_def,
    TauCeti.isMDSArrayCode_iff_arrayCheckedBy_submatrix_injective
      (blockParityCheckMatrix A) (n - r) hk hρ]
  have hsub : Fintype.card (Fin n) - (n - r) = r := by rw [Fintype.card_fin]; omega
  simp_rw [hsub]
  constructor
  · intro h t ht
    rw [← mulVecLin_injective_iff_isUnit]
    let Fset : Finset (Fin n) := Finset.univ.map ⟨t, ht.injective⟩
    have hFset : Fset.card = r := by simp [Fset]
    have hinj := h Fset hFset
    have hbij : Function.Bijective
        (fun j : Fin r ↦ (⟨t j, Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩ : Fset)) :=
      ⟨fun i j hij ↦ ht.injective (congrArg Subtype.val hij),
       fun x ↦ by obtain ⟨j, -, hj⟩ := Finset.mem_map.mp x.2; exact ⟨j, Subtype.ext hj⟩⟩
    let eF : Fin r ≃ Fset := Equiv.ofBijective _ hbij
    let e : (Fin r × Fin N) ≃ (Fset × Fin N) := eF.prodCongr (Equiv.refl (Fin N))
    intro x y hxy
    have hsub_eq : ∀ v : Fin r × Fin N → F,
        (blockSubmatrix A t).mulVecLin v =
          ((blockParityCheckMatrix A).submatrix id
            (fun p : Fset × Fin N ↦ (p.1.1, p.2))).mulVecLin (v ∘ e.symm) :=
      fun v ↦ funext fun p ↦ by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, blockSubmatrix_apply,
        Matrix.submatrix_apply, id_eq, Function.comp_apply]
      refine Fintype.sum_equiv e _ _ fun q ↦ ?_
      change A p.1 (t q.1) p.2 q.2 * v q = A p.1 (eF q.1).1 p.2 q.2 * v (e.symm (e q))
      rw [Equiv.symm_apply_apply]; rfl
    have heq : x ∘ e.symm = y ∘ e.symm := hinj (by rw [← hsub_eq x, ← hsub_eq y, hxy])
    exact funext fun q ↦ by simpa using congrFun heq (e q)
  · intro h Fset hFset
    let t := Fset.orderEmbOfFin hFset
    have hinj : Function.Injective (blockSubmatrix A t).mulVecLin :=
      (mulVecLin_injective_iff_isUnit _).mpr (h t t.strictMono)
    let eF : Fin r ≃ Fset := (Fset.orderIsoOfFin hFset).toEquiv
    let e : (Fin r × Fin N) ≃ (Fset × Fin N) := eF.prodCongr (Equiv.refl (Fin N))
    intro x y hxy
    have hsub_eq : ∀ v : Fset × Fin N → F,
        ((blockParityCheckMatrix A).submatrix id
          (fun p : Fset × Fin N ↦ (p.1.1, p.2))).mulVecLin v =
          (blockSubmatrix A t).mulVecLin (v ∘ e) := fun v ↦ funext fun p ↦ by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, blockSubmatrix_apply,
        Matrix.submatrix_apply, id_eq, Function.comp_apply]
      exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
    have heq : x ∘ e = y ∘ e := hinj (by rw [← hsub_eq x, ← hsub_eq y, hxy])
    exact funext fun q ↦ by simpa using congrFun heq (e.symm q)

/-- **Block submatrix invertibility criterion for MDS array codes (injective embeddings)**:
for $r \le n$, `blockArrayCode A` is an $(n, n - r)$ MDS array code if and only if for every
embedding $t : \mathrm{Fin}\ r \hookrightarrow \mathrm{Fin}\ n$, `blockSubmatrix A t` is
invertible. -/
theorem isMDSArrayCode_blockArrayCode_iff_isUnit_blockSubmatrix
    {r n N : ℕ} {F : Type*} [Field F]
    (A : Fin r → Fin n → Matrix (Fin N) (Fin N) F) (hr : r ≤ n) :
    TauCeti.IsMDSArrayCode (blockArrayCode A) (n - r) ↔
      ∀ t : Fin r ↪ Fin n, IsUnit (blockSubmatrix A t) := by
  rw [isMDSArrayCode_blockArrayCode_iff_isUnit_blockSubmatrix_strictMono A hr]
  refine ⟨fun h t ↦ ?_, fun h t ht ↦ h ⟨t, ht.injective⟩⟩
  let Fset : Finset (Fin n) := Finset.univ.map t
  have hFset : Fset.card = r := by simp [Fset]
  let t₀ := Fset.orderEmbOfFin hFset
  have hunit₀ : IsUnit (blockSubmatrix A t₀) := h t₀ t₀.strictMono
  have hbij : Function.Bijective
      (fun j : Fin r ↦ (⟨t j, Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩ : Fset)) :=
    ⟨fun i j hij ↦ t.injective (congrArg Subtype.val hij),
     fun x ↦ by obtain ⟨j, -, hj⟩ := Finset.mem_map.mp x.2; exact ⟨j, Subtype.ext hj⟩⟩
  let eFset : Fin r ≃ Fset := Equiv.ofBijective _ hbij
  let eFset₀ : Fin r ≃ Fset := (Fset.orderIsoOfFin hFset).toEquiv
  let σ : Equiv.Perm (Fin r) := eFset.trans eFset₀.symm
  have ht_eq : ∀ j : Fin r, t j = t₀ (σ j) := fun j ↦ by
    change (eFset j).1 = (eFset₀ (eFset₀.symm (eFset j))).1; rw [Equiv.apply_symm_apply]
  have hsub : blockSubmatrix A t =
      (blockSubmatrix A t₀).submatrix (Equiv.refl _) (σ.prodCongr (Equiv.refl (Fin N))) := by
    ext p q; simp [blockSubmatrix_apply, ht_eq]
  rw [hsub, Matrix.isUnit_submatrix_equiv]
  exact hunit₀

/-- **Block submatrix determinant criterion for MDS array codes**: for $r \le n$, `blockArrayCode A`
is an $(n, n - r)$ MDS array code if and only if for every embedding
$t : \mathrm{Fin}\ r \hookrightarrow \mathrm{Fin}\ n$, `(blockSubmatrix A t).det` is a unit. -/
theorem isMDSArrayCode_blockArrayCode_iff_isUnit_det_blockSubmatrix
    {r n N : ℕ} {F : Type*} [Field F]
    (A : Fin r → Fin n → Matrix (Fin N) (Fin N) F) (hr : r ≤ n) :
    TauCeti.IsMDSArrayCode (blockArrayCode A) (n - r) ↔
      ∀ t : Fin r ↪ Fin n, IsUnit (blockSubmatrix A t).det := by
  rw [isMDSArrayCode_blockArrayCode_iff_isUnit_blockSubmatrix A hr]
  exact forall_congr' fun _ ↦ Matrix.isUnit_iff_isUnit_det _

end ArrayCodes

/-! ### 2. Cyclic Codes and Quasi-Cyclic Codes -/

section QuasiCyclicCodes

/-- The blockwise cyclic-shift linear endomorphism on `(Fin n₁ → Fin N → F)` applying
`TauCeti.cyclicShift F N` independently to each of the $n_1$ node blocks of length $N$. -/
def blockCyclicShift (F : Type*) [Semiring F] (n₁ N : ℕ) :
    (Fin n₁ → Fin N → F) →ₗ[F] (Fin n₁ → Fin N → F) :=
  LinearMap.pi fun i ↦ (TauCeti.cyclicShift F N).comp (LinearMap.proj i)

/-- Defining equation for `blockCyclicShift`. -/
theorem blockCyclicShift_def (F : Type*) [Semiring F] (n₁ N : ℕ) :
    blockCyclicShift F n₁ N =
      LinearMap.pi fun i ↦ (TauCeti.cyclicShift F N).comp (LinearMap.proj i) := rfl

/-- Evaluation of `blockCyclicShift` on block `i`. -/
@[simp, grind =]
theorem blockCyclicShift_apply {F : Type*} [Semiring F] {n₁ N : ℕ}
    (c : Fin n₁ → Fin N → F) (i : Fin n₁) :
    blockCyclicShift F n₁ N c i = TauCeti.cyclicShift F N (c i) := rfl

/-- Coordinate bijection `Fin (n₁ * N) ≃ Fin n₁ × Fin N` sending `k` to `(k mod n₁, k / n₁)`. -/
def qcInterleaveIndexEquiv (n₁ N : ℕ) [NeZero n₁] : Fin (n₁ * N) ≃ Fin n₁ × Fin N where
  toFun k :=
    (⟨k.1 % n₁, Nat.mod_lt k.1 (NeZero.pos n₁)⟩,
     ⟨k.1 / n₁, (Nat.div_lt_iff_lt_mul (NeZero.pos n₁)).mpr (lt_of_lt_of_eq k.2 (mul_comm n₁ N))⟩)
  invFun p :=
    ⟨p.2.1 * n₁ + p.1.1, by
      calc p.2.1 * n₁ + p.1.1 < p.2.1 * n₁ + n₁ := Nat.add_lt_add_left p.1.2 _
        _ = (p.2.1 + 1) * n₁ := by ring
        _ ≤ N * n₁ := Nat.mul_le_mul_right n₁ (Nat.succ_le_of_lt p.2.2)
        _ = n₁ * N := mul_comm N n₁⟩
  left_inv k := Fin.ext (by
    dsimp only
    rw [mul_comm _ n₁, Nat.div_add_mod])
  right_inv p := by
    ext
    · dsimp only
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.1.2]
    · dsimp only
      rw [mul_comm p.2.1 n₁, Nat.mul_add_div (NeZero.pos n₁),
        Nat.div_eq_zero_iff.mpr (Or.inr p.1.2), add_zero]

/-- The coordinate-interleaving $F$-linear equivalence `(Fin n₁ → Fin N → F) ≃ₗ[F]
(Fin (n₁ * N) → F)` sending `c` to `k ↦ c (k mod n₁) (k / n₁)`, under which the $n_1$-step cyclic
shift `(TauCeti.cyclicShift F (n₁ * N)) ^ n₁` acts as `blockCyclicShift F n₁ N`. -/
def qcInterleaveEquiv (F : Type*) [Semiring F] (n₁ N : ℕ) [NeZero n₁] :
    (Fin n₁ → Fin N → F) ≃ₗ[F] (Fin (n₁ * N) → F) :=
  (TauCeti.arrayFlattenLinearEquiv F (Fin n₁) (Fin N)).trans
    (LinearEquiv.funCongrLeft F F (qcInterleaveIndexEquiv n₁ N))

/-- Defining equation for `qcInterleaveEquiv`. -/
theorem qcInterleaveEquiv_def (F : Type*) [Semiring F] (n₁ N : ℕ) [NeZero n₁] :
    qcInterleaveEquiv F n₁ N =
      (TauCeti.arrayFlattenLinearEquiv F (Fin n₁) (Fin N)).trans
        (LinearEquiv.funCongrLeft F F (qcInterleaveIndexEquiv n₁ N)) := rfl

private lemma cyclicShiftPerm_symm_pow_val {m : ℕ} [NeZero m] (t : ℕ) (k : Fin m) :
    ((((TauCeti.cyclicShiftPerm m).symm) ^ t) k : ℕ) =
      (k.1 + t * (m - 1)) % m := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt k.2]
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_symm_apply_val, ih,
      Nat.mod_add_mod, Nat.succ_mul, Nat.add_assoc]

private lemma cyclicShift_pow_apply {F : Type*} [Semiring F] {m : ℕ} (t : ℕ)
    (v : Fin m → F) (k : Fin m) :
    (((TauCeti.cyclicShift F m) ^ t) v) k = v ((((TauCeti.cyclicShiftPerm m).symm) ^ t) k) := by
  induction t generalizing k with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (((TauCeti.cyclicShift F m) ^ t) v) ((TauCeti.cyclicShiftPerm m).symm k) = _
    rw [ih ((TauCeti.cyclicShiftPerm m).symm k), pow_succ, Equiv.Perm.mul_apply]

/-- `qcInterleaveEquiv` intertwines `blockCyclicShift F n₁ N` with the $n_1$-step cyclic shift
`(TauCeti.cyclicShift F (n₁ * N)) ^ n₁`. -/
theorem qcInterleaveEquiv_blockCyclicShift {F : Type*} [Semiring F] (n₁ N : ℕ) [NeZero n₁]
    [NeZero N] (c : Fin n₁ → Fin N → F) :
    qcInterleaveEquiv F n₁ N (blockCyclicShift F n₁ N c) =
      ((TauCeti.cyclicShift F (n₁ * N)) ^ n₁) (qcInterleaveEquiv F n₁ N c) := by
  have hm_pos : 0 < n₁ * N := Nat.mul_pos (NeZero.pos n₁) (NeZero.pos N)
  have : NeZero (n₁ * N) := ⟨hm_pos.ne'⟩
  ext k
  rw [cyclicShift_pow_apply]
  change TauCeti.cyclicShift F N
      (c ⟨k.1 % n₁, Nat.mod_lt k.1 (NeZero.pos n₁)⟩)
      ⟨k.1 / n₁,
        (Nat.div_lt_iff_lt_mul (NeZero.pos n₁)).mpr (lt_of_lt_of_eq k.2 (mul_comm n₁ N))⟩ =
    c ⟨((((TauCeti.cyclicShiftPerm (n₁ * N)).symm ^ n₁) k) : ℕ) % n₁, _⟩
      ⟨((((TauCeti.cyclicShiftPerm (n₁ * N)).symm ^ n₁) k) : ℕ) / n₁, _⟩
  change c ⟨k.1 % n₁, _⟩
      ((TauCeti.cyclicShiftPerm N).symm ⟨k.1 / n₁, _⟩) = _
  have hval := cyclicShiftPerm_symm_pow_val n₁ k
  have hsub : n₁ * (n₁ * N - 1) = n₁ * (N - 1) + n₁ * ((n₁ - 1) * N) := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n₁)
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
    have hm : (a + 1) * (b + 1) - 1 = a * b + a + b := by
      have h1 : (a + 1) * (b + 1) = a * b + a + b + 1 := by ring
      rw [h1, Nat.add_sub_cancel]
    rw [ha, hb, Nat.succ_sub_one, Nat.succ_sub_one, Nat.succ_eq_add_one, Nat.succ_eq_add_one, hm]
    ring
  have hmod_m : (k.1 + n₁ * (n₁ * N - 1)) % (n₁ * N) =
      (k.1 + n₁ * (N - 1)) % (n₁ * N) := by
    rw [hsub, ← Nat.add_assoc, show n₁ * ((n₁ - 1) * N) = (n₁ - 1) * (n₁ * N) by ring,
      Nat.add_mul_mod_self_right]
  have hlt : k.1 % n₁ + n₁ * ((k.1 / n₁ + (N - 1)) % N) < n₁ * N := by
    have hrm := Nat.mod_lt k.1 (NeZero.pos n₁)
    have hqm := Nat.mod_lt (k.1 / n₁ + (N - 1)) (NeZero.pos N)
    calc k.1 % n₁ + n₁ * ((k.1 / n₁ + (N - 1)) % N)
        < n₁ + n₁ * ((k.1 / n₁ + (N - 1)) % N) := Nat.add_lt_add_right hrm _
      _ = n₁ * (((k.1 / n₁ + (N - 1)) % N) + 1) := by ring
      _ ≤ n₁ * N := Nat.mul_le_mul_left n₁ (Nat.succ_le_of_lt hqm)
  have hdecomp : (k.1 + n₁ * (N - 1)) % (n₁ * N) =
      k.1 % n₁ + n₁ * ((k.1 / n₁ + (N - 1)) % N) := by
    have hk_eq : k.1 + n₁ * (N - 1) =
        k.1 % n₁ + n₁ * ((k.1 / n₁ + (N - 1)) % N) +
          ((k.1 / n₁ + (N - 1)) / N) * (n₁ * N) := by
      have hdiv1 := (Nat.div_add_mod k.1 n₁).symm
      have hdiv2 := (Nat.div_add_mod (k.1 / n₁ + (N - 1)) N).symm
      calc k.1 + n₁ * (N - 1)
          = (n₁ * (k.1 / n₁) + k.1 % n₁) + n₁ * (N - 1) := by rw [← hdiv1]
        _ = k.1 % n₁ + n₁ * (k.1 / n₁ + (N - 1)) := by ring
        _ = k.1 % n₁ + n₁ * (N * ((k.1 / n₁ + (N - 1)) / N) +
              (k.1 / n₁ + (N - 1)) % N) := by rw [← hdiv2]
        _ = k.1 % n₁ + n₁ * ((k.1 / n₁ + (N - 1)) % N) +
              ((k.1 / n₁ + (N - 1)) / N) * (n₁ * N) := by ring
    rw [hk_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  have htot : ((((TauCeti.cyclicShiftPerm (n₁ * N)).symm ^ n₁) k) : ℕ) =
      k.1 % n₁ + n₁ * ((k.1 / n₁ + (N - 1)) % N) := by
    rw [hval, hmod_m, hdecomp]
  congr 1
  · apply Fin.ext
    dsimp only
    rw [htot, Nat.add_mul_mod_self_left, Nat.mod_mod]
  · apply Fin.ext
    rw [TauCeti.cyclicShiftPerm_symm_apply_val]
    dsimp only
    rw [htot, add_comm (k.1 % n₁), Nat.mul_add_div (NeZero.pos n₁),
      Nat.div_eq_zero_iff.mpr (Or.inr (Nat.mod_lt k.1 (NeZero.pos n₁))), add_zero]

/-- The blockwise $F$-linear isomorphism
$\phi : (\mathrm{Fin}\ n_1 \to \mathrm{Fin}\ N \to F) \simeq_F
(\mathrm{Fin}\ n_1 \to F[X]/(X^N - 1))$ sending each node block $c_i \in F^N$ to its polynomial
residue class in $F[X]/(X^N - 1)$. -/
noncomputable def qcPolyEquiv (F : Type*) [CommRing F] (n₁ N : ℕ) [NeZero N] :
    (Fin n₁ → Fin N → F) ≃ₗ[F]
      (Fin n₁ → (Polynomial F ⧸ Ideal.span ({Polynomial.X ^ N - 1} : Set (Polynomial F)))) :=
  LinearEquiv.piCongrRight fun _ ↦ TauCeti.cyclicQuotLinearEquiv F N

/-- Defining equation for `qcPolyEquiv`. -/
theorem qcPolyEquiv_def (F : Type*) [CommRing F] (n₁ N : ℕ) [NeZero N] :
    qcPolyEquiv F n₁ N =
      LinearEquiv.piCongrRight fun _ ↦ TauCeti.cyclicQuotLinearEquiv F N := rfl

/-- Forward evaluation of `qcPolyEquiv`. -/
@[simp, grind =]
theorem qcPolyEquiv_apply {F : Type*} [CommRing F] {n₁ N : ℕ} [NeZero N]
    (c : Fin n₁ → Fin N → F) (i : Fin n₁) :
    qcPolyEquiv F n₁ N c i = TauCeti.cyclicQuotLinearEquiv F N (c i) := rfl

/-- Inverse evaluation of `qcPolyEquiv`. -/
@[simp, grind =]
theorem qcPolyEquiv_symm_apply {F : Type*} [CommRing F] {n₁ N : ℕ} [NeZero N]
    (p : Fin n₁ → (Polynomial F ⧸ Ideal.span ({Polynomial.X ^ N - 1} : Set (Polynomial F))))
    (i : Fin n₁) :
    (qcPolyEquiv F n₁ N).symm p i = (TauCeti.cyclicQuotLinearEquiv F N).symm (p i) := rfl

/-- `qcPolyEquiv` intertwines `blockCyclicShift F n₁ N` with coordinatewise multiplication by the
monomial residue class $\overline{X} \in F[X]/(X^N - 1)$. -/
theorem qcPolyEquiv_blockCyclicShift {F : Type*} [CommRing F] {n₁ N : ℕ} [NeZero N]
    (c : Fin n₁ → Fin N → F) (i : Fin n₁) :
    qcPolyEquiv F n₁ N (blockCyclicShift F n₁ N c) i =
      Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ N - 1} : Set F[X])) Polynomial.X *
        qcPolyEquiv F n₁ N c i := by
  rw [qcPolyEquiv_apply, blockCyclicShift_apply, TauCeti.cyclicQuotLinearEquiv_cyclicShift,
    qcPolyEquiv_apply]

private lemma rowCirculant_mulVec_cyclicShift {F : Type*} [CommSemiring F] {N : ℕ} [NeZero N]
    (a v : Fin N → F) :
    (Matrix.rowCirculant a) *ᵥ (TauCeti.cyclicShift F N v) =
      TauCeti.cyclicShift F N ((Matrix.rowCirculant a) *ᵥ v) := by
  have symm_eq_sub_one : ∀ u : Fin N, (TauCeti.cyclicShiftPerm N).symm u = u - 1 := fun u ↦ by
    apply Fin.ext
    rw [TauCeti.cyclicShiftPerm_symm_apply_val]
    cases N with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ m =>
      by_cases hu : u.1 = 0
      · have hu0 : u = 0 := Fin.ext hu
        subst hu0
        simp [Nat.mod_eq_of_lt (Nat.lt_succ_self m)]
      · have h1 : 1 ≤ u.1 := Nat.pos_of_ne_zero hu
        rw [Fin.val_sub_one_of_ne_zero (Fin.ne_of_val_ne hu),
          show u.1 + (m + 1 - 1) = (u.1 - 1) + (m + 1) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
  ext r
  change ∑ c : Fin N, a (c - r) * v ((TauCeti.cyclicShiftPerm N).symm c) =
    ∑ c : Fin N, a (c - (TauCeti.cyclicShiftPerm N).symm r) * v c
  simp_rw [symm_eq_sub_one]
  refine Fintype.sum_equiv (Equiv.subRight (1 : Fin N)) _ _ fun c ↦ ?_
  change a (c - r) * v (c - 1) = a (c - 1 - (r - 1)) * v (c - 1)
  congr 2
  abel

/-- Every array code checked by an $r \times n_1$ block matrix of $N \times N$ row-circulant blocks
is invariant under `blockCyclicShift F n₁ N`. -/
theorem blockCyclicShift_mem_blockArrayCode_rowCirculant {r n₁ N : ℕ} [NeZero N]
    {F : Type*} [Field F] (a : Fin r → Fin n₁ → Fin N → F) {c : Fin n₁ → Fin N → F}
    (hc : c ∈ blockArrayCode (fun i j ↦ Matrix.rowCirculant (a i j))) :
    blockCyclicShift F n₁ N c ∈ blockArrayCode (fun i j ↦ Matrix.rowCirculant (a i j)) := by
  rw [mem_blockArrayCode_iff] at hc ⊢
  intro i
  simp_rw [blockCyclicShift_apply, rowCirculant_mulVec_cyclicShift, ← map_sum, hc i, map_zero]

private lemma cyclicShiftEquiv_pow_apply {F : Type*} [Semiring F] (n k : ℕ) (v : Fin n → F) :
    ((TauCeti.cyclicShiftEquiv F n) ^ k) v = ((TauCeti.cyclicShift F n) ^ k) v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih,
      TauCeti.cyclicShift_def]
    rfl

/-- Under `qcInterleaveEquiv`, every array code checked by an $r \times n_1$ block matrix of
$N \times N$ row-circulant blocks is an index-$n_1$ quasi-cyclic linear code
(`TauCeti.IsQuasiCyclicCode n₁`). -/
theorem isQuasiCyclicCode_qcInterleaveEquiv_blockArrayCode_rowCirculant
    {r n₁ N : ℕ} [NeZero n₁] [NeZero N] {F : Type*} [Field F]
    (a : Fin r → Fin n₁ → Fin N → F) :
    TauCeti.IsQuasiCyclicCode n₁
      ((blockArrayCode (fun i j ↦ Matrix.rowCirculant (a i j))).map
        (qcInterleaveEquiv F n₁ N).toLinearMap) := by
  rw [TauCeti.isQuasiCyclicCode_iff]
  rintro _ ⟨c, hc, rfl⟩
  rw [cyclicShiftEquiv_pow_apply]
  exact ⟨blockCyclicShift F n₁ N c, blockCyclicShift_mem_blockArrayCode_rowCirculant a hc,
    qcInterleaveEquiv_blockCyclicShift n₁ N c⟩

end QuasiCyclicCodes

/-! ### 3. Generalized Schur's Formula, Circulant Matrices, and Punctured Circulant Matrices -/

section SchurAndCirculant

open scoped IsMulCommutative

/-- **Generalized Schur's formula (commutative subring form)**: if all blocks $A_{i, t_j}$ of the
$r \times r$ block submatrix $M_{(t_1, \dots, t_r)}$ belong to a commutative subring
$S \le \mathrm{Matrix}(\mathrm{Fin}\ N, \mathrm{Fin}\ N, R)$, then
$\det(M_{(t_1, \dots, t_r)}) =
\det\left(\sum_{\sigma \in S_r} \mathrm{sgn}(\sigma)
\prod_{i=0}^{r-1} A_{i, t_{\sigma(i)}}\right)$. -/
theorem det_blockSubmatrix_of_mem_subring {r n N : ℕ} {R : Type*} [CommRing R]
    (A : Fin r → Fin n → Matrix (Fin N) (Fin N) R) (t : Fin r → Fin n)
    (S : Subring (Matrix (Fin N) (Fin N) R)) [IsMulCommutative S]
    (hS : ∀ i j : Fin r, A i (t j) ∈ S) :
    (blockSubmatrix A t).det =
      (∑ σ : Equiv.Perm (Fin r),
        Equiv.Perm.sign σ • (List.ofFn fun i : Fin r ↦ A i (t (σ i))).prod).det := by
  let M : Matrix (Fin r) (Fin r) S := Matrix.of fun i j ↦ ⟨A i (t j), hS i j⟩
  have hmap : M.map Subtype.val = Matrix.of fun i j ↦ A i (t j) := rfl
  rw [blockSubmatrix_def, ← hmap, Matrix.det_comp_map_subring S M]
  congr 1
  rw [← Matrix.det_transpose M, Matrix.det_apply]
  change S.subtype
      (∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ i : Fin r, Mᵀ (σ i) i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, Fin.prod_univ_def, map_list_prod,
    List.map_map, List.ofFn_eq_map]
  rfl

private lemma isMulCommutative_subring_closure {α : Type*} [Ring α] {s : Set α}
    (hs : ∀ x ∈ s, ∀ y ∈ s, Commute x y) :
    IsMulCommutative (Subring.closure s) := by
  have h1 : ∀ x ∈ Subring.closure s, ∀ y ∈ s, Commute x y := fun x hx y hy ↦ by
    induction hx using Subring.closure_induction with
    | mem z hz => exact hs z hz y hy
    | zero => exact Commute.zero_left y
    | one => exact Commute.one_left y
    | add a b _ _ ha hb => exact ha.add_left hb
    | neg a _ ha => exact ha.neg_left
    | mul a b _ _ ha hb => exact ha.mul_left hb
  have h2 : ∀ x ∈ Subring.closure s, ∀ y ∈ Subring.closure s, Commute x y := fun x hx y hy ↦ by
    induction hy using Subring.closure_induction with
    | mem z hz => exact h1 x hx z hz
    | zero => exact Commute.zero_right x
    | one => exact Commute.one_right x
    | add a b _ _ ha hb => exact ha.add_right hb
    | neg a _ ha => exact ha.neg_right
    | mul a b _ _ ha hb => exact ha.mul_right hb
  exact ⟨⟨fun a b ↦ Subtype.ext (h2 a.1 a.2 b.1 b.2).eq⟩⟩

/-- **Generalized Schur's formula (pairwise commuting blocks)**: over any commutative ring $R$, if
all blocks $A_{i, t_j}$ ($i, j \in \mathrm{Fin}\ r$) of $M_{(t_1, \dots, t_r)}$ pairwise commute,
then $\det(M_{(t_1, \dots, t_r)}) =
\det\left(\sum_{\sigma \in S_r} \mathrm{sgn}(\sigma)
\prod_{i=0}^{r-1} A_{i, t_{\sigma(i)}}\right)$. -/
theorem det_blockSubmatrix_of_pairwise_commute {r n N : ℕ} {R : Type*} [CommRing R]
    (A : Fin r → Fin n → Matrix (Fin N) (Fin N) R) (t : Fin r → Fin n)
    (hcomm : ∀ i₁ j₁ i₂ j₂ : Fin r, Commute (A i₁ (t j₁)) (A i₂ (t j₂))) :
    (blockSubmatrix A t).det =
      (∑ σ : Equiv.Perm (Fin r),
        Equiv.Perm.sign σ • (List.ofFn fun i : Fin r ↦ A i (t (σ i))).prod).det := by
  let s : Set (Matrix (Fin N) (Fin N) R) := {B | ∃ i j : Fin r, B = A i (t j)}
  have hs : ∀ x ∈ s, ∀ y ∈ s, Commute x y := by
    rintro _ ⟨i₁, j₁, rfl⟩ _ ⟨i₂, j₂, rfl⟩; exact hcomm i₁ j₁ i₂ j₂
  let _ : IsMulCommutative (Subring.closure s) := isMulCommutative_subring_closure hs
  exact det_blockSubmatrix_of_mem_subring A t (Subring.closure s) fun i j ↦
    Subring.subset_closure ⟨i, j, rfl⟩

/-- **Generalized Schur's formula for row-circulant blocks**: when every block $A_{i, j} =
\mathrm{rowCirculant}(a_{i, j})$ is an $N \times N$ row-circulant matrix over a commutative ring
$R$, all blocks automatically commute and $\det(M_{(t_1, \dots, t_r)}) =
\det\left(\sum_{\sigma \in S_r} \mathrm{sgn}(\sigma)
\prod_{i=0}^{r-1} \mathrm{rowCirculant}(a_{i, t_{\sigma(i)}})\right)$. -/
theorem det_blockSubmatrix_rowCirculant {r n N : ℕ} {R : Type*} [CommRing R]
    (a : Fin r → Fin n → Fin N → R) (t : Fin r → Fin n) :
    (blockSubmatrix (fun i j ↦ Matrix.rowCirculant (a i j)) t).det =
      (∑ σ : Equiv.Perm (Fin r),
        Equiv.Perm.sign σ •
          (List.ofFn fun i : Fin r ↦ Matrix.rowCirculant (a i (t (σ i)))).prod).det :=
  det_blockSubmatrix_of_pairwise_commute _ t fun _ _ _ _ ↦ Matrix.rowCirculant_mul_comm _ _

/-- The basic $N \times N$ circulant shift permutation matrix $P_N$ having $1$ at column
$(s + 1) \bmod N$ for row $s$ and $0$ elsewhere, represented as the row-circulant matrix with
first row $e_1 = \mathrm{Pi.single}\ 1\ 1$. -/
def circulantShiftMatrix (N : ℕ) [NeZero N] (R : Type*) [Zero R] [One R] :
    Matrix (Fin N) (Fin N) R :=
  Matrix.rowCirculant (Pi.single (1 : Fin N) (1 : R))

/-- Defining equation for `circulantShiftMatrix`. -/
theorem circulantShiftMatrix_def (N : ℕ) [NeZero N] (R : Type*) [Zero R] [One R] :
    circulantShiftMatrix N R = Matrix.rowCirculant (Pi.single (1 : Fin N) (1 : R)) := rfl

/-- Entrywise evaluation of `circulantShiftMatrix N R`. -/
@[simp, grind =]
theorem circulantShiftMatrix_apply (N : ℕ) [NeZero N] (R : Type*) [Zero R] [One R]
    (i j : Fin N) :
    circulantShiftMatrix N R i j = (Pi.single (1 : Fin N) (1 : R) : Fin N → R) (j - i) := rfl

private lemma rowCirculant_single_mul_rowCirculant_single {N : ℕ} [NeZero N] {R : Type*}
    [Semiring R] (u v : Fin N) :
    Matrix.rowCirculant (Pi.single u (1 : R)) *
        Matrix.rowCirculant (Pi.single v (1 : R)) =
      Matrix.rowCirculant (Pi.single (u + v) (1 : R)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.rowCirculant_apply]
  rw [Finset.sum_eq_single (i + u)]
  · have h1 : i + u - i = u := add_sub_cancel_left i u
    have h2 : j - (i + u) = j - i - u := sub_add_eq_sub_sub j i u
    rw [h1, Pi.single_eq_same, one_mul, h2]
    by_cases huv : j - i = u + v
    · have hv : j - i - u = v := by rw [huv, add_sub_cancel_left]
      rw [hv, huv, Pi.single_eq_same, Pi.single_eq_same]
    · have hv : j - i - u ≠ v := fun h ↦ huv (by rw [← h, add_sub_cancel])
      rw [Pi.single_eq_of_ne hv, Pi.single_eq_of_ne huv]
  · intro k _ hk
    have hku : k - i ≠ u := fun h ↦ hk (by rw [← h, add_sub_cancel])
    rw [Pi.single_eq_of_ne hku, zero_mul]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

/-- The $k$-th power of the circulant shift permutation matrix $P_N$ is the row-circulant
permutation matrix with first row
$e_{k \bmod N} = \mathrm{Pi.single}\ (\mathrm{Fin.ofNat}\ N\ k)\ 1$. -/
theorem circulantShiftMatrix_pow (N : ℕ) [NeZero N] (R : Type*) [Semiring R] (k : ℕ) :
    (circulantShiftMatrix N R) ^ k =
      Matrix.rowCirculant (Pi.single (Fin.ofNat N k) (1 : R)) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact Matrix.rowCirculant_single_one.symm
  | succ k ih =>
    rw [pow_succ, ih, circulantShiftMatrix_def, rowCirculant_single_mul_rowCirculant_single]
    have hk1 : Fin.ofNat N k + 1 = Fin.ofNat N (k + 1) :=
      Fin.ext (Nat.add_mod k 1 N).symm
    rw [hk1]

/-- Power-basis expansion of a row-circulant matrix in powers of $P_N$:
$\mathrm{rowCirculant}(a) = \sum_{k=0}^{N-1} a_k P_N^k$. -/
theorem rowCirculant_eq_sum_circulantShiftMatrix_pow {N : ℕ} [NeZero N] {R : Type*} [Semiring R]
    (a : Fin N → R) :
    Matrix.rowCirculant a =
      ∑ k : Fin N, a k • (circulantShiftMatrix N R) ^ (k : ℕ) := by
  ext i j
  simp only [Matrix.rowCirculant_apply, Matrix.sum_apply, Matrix.smul_apply,
    circulantShiftMatrix_pow, smul_eq_mul]
  rw [Finset.sum_eq_single (j - i)]
  · simp
  · intro k _ hk
    have hne : j - i ≠ Fin.ofNat N (k : ℕ) := by simpa using Ne.symm hk
    rw [Pi.single_eq_of_ne hne, mul_zero]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

/-- Predicate $\mathrm{CM}(t)$ stating that a circulant matrix with first row $a : \mathrm{Fin}\ N
\to F$ has column (and row) weight $t$, i.e., precisely $t$ nonzero coefficients among
$a_0, \dots, a_{N-1}$. -/
def IsCirculantWeight {N : ℕ} {F : Type*} [Zero F] [DecidableEq F] (t : ℕ) (a : Fin N → F) : Prop :=
  (Finset.univ.filter fun k : Fin N ↦ a k ≠ 0).card = t

/-- Defining equation for `IsCirculantWeight`. -/
theorem isCirculantWeight_def {N : ℕ} {F : Type*} [Zero F] [DecidableEq F] (t : ℕ) (a : Fin N → F) :
    IsCirculantWeight t a ↔ (Finset.univ.filter fun k : Fin N ↦ a k ≠ 0).card = t := Iff.rfl

/-- Unfolding `IsCirculantWeight`. -/
@[simp, grind =]
theorem isCirculantWeight_iff {N : ℕ} {F : Type*} [Zero F] [DecidableEq F] {t : ℕ} {a : Fin N → F} :
    IsCirculantWeight t a ↔ (Finset.univ.filter fun k : Fin N ↦ a k ≠ 0).card = t := Iff.rfl

/-- The punctured $(N - \tau) \times (N - \tau)$ matrix $\mathrm{Pu}(A, \tau)$ obtained by deleting
the last $\tau$ rows and the last $\tau$ columns of an $N \times N$ matrix $A$. -/
def punctureMatrix {N : ℕ} {R : Type*} (A : Matrix (Fin N) (Fin N) R) (τ : ℕ) :
    Matrix (Fin (N - τ)) (Fin (N - τ)) R :=
  A.submatrix (Fin.castLE (Nat.sub_le N τ)) (Fin.castLE (Nat.sub_le N τ))

/-- Defining equation for `punctureMatrix`. -/
theorem punctureMatrix_def {N : ℕ} {R : Type*} (A : Matrix (Fin N) (Fin N) R) (τ : ℕ) :
    punctureMatrix A τ =
      A.submatrix (Fin.castLE (Nat.sub_le N τ)) (Fin.castLE (Nat.sub_le N τ)) := rfl

/-- Entrywise evaluation of `punctureMatrix`. -/
@[simp, grind =]
theorem punctureMatrix_apply {N : ℕ} {R : Type*} (A : Matrix (Fin N) (Fin N) R) (τ : ℕ)
    (i j : Fin (N - τ)) :
    punctureMatrix A τ i j =
      A (Fin.castLE (Nat.sub_le N τ) i) (Fin.castLE (Nat.sub_le N τ) j) := rfl

/-- Puncturing commutes with matrix addition. -/
@[simp]
theorem punctureMatrix_add {N : ℕ} {R : Type*} [Add R] (A B : Matrix (Fin N) (Fin N) R) (τ : ℕ) :
    punctureMatrix (A + B) τ = punctureMatrix A τ + punctureMatrix B τ := rfl

/-- Puncturing commutes with matrix subtraction. -/
@[simp]
theorem punctureMatrix_sub {N : ℕ} {R : Type*} [Sub R] (A B : Matrix (Fin N) (Fin N) R) (τ : ℕ) :
    punctureMatrix (A - B) τ = punctureMatrix A τ - punctureMatrix B τ := rfl

/-- Puncturing commutes with scalar multiplication. -/
@[simp]
theorem punctureMatrix_smul {N : ℕ} {S R : Type*} [SMul S R] (c : S)
    (A : Matrix (Fin N) (Fin N) R) (τ : ℕ) :
    punctureMatrix (c • A) τ = c • punctureMatrix A τ := rfl

/-- Puncturing the zero matrix gives the zero matrix. -/
@[simp]
theorem punctureMatrix_zero {N : ℕ} {R : Type*} [Zero R] (τ : ℕ) :
    punctureMatrix (0 : Matrix (Fin N) (Fin N) R) τ = 0 := rfl

/-- Puncturing the $N \times N$ identity matrix yields the $(N - \tau) \times (N - \tau)$ identity
matrix. -/
@[simp]
theorem punctureMatrix_one {N : ℕ} {R : Type*} [Zero R] [One R] (τ : ℕ) :
    punctureMatrix (1 : Matrix (Fin N) (Fin N) R) τ = 1 := by
  ext i j; simp [Matrix.one_apply, Fin.ext_iff]

end SchurAndCirculant

end Papers.arxiv_2511_22183

end
