module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daizhan Cheng, "Universal Solution to
   Kronecker Product Decomposition", arXiv:2509.22373, https://arxiv.org/abs/2509.22373.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22373.Preliminaries

/-!
# Kronecker Products of Hypermatrices

Formalization of Section 6 of Daizhan Cheng, *Universal Solution to Kronecker Product
Decomposition* (`arXiv:2509.22373v1`), covering:

1. **Form-based Kronecker product and cubic normal form**: general form-based Kronecker products
   from mode bipartitions (`formKron`) and the canonical `(s * m) × n` cubic normal form
   `cubicNormalForm` with slice blocks `cubicSlice`.
2. **Outer, partition-based, and paired Kronecker products**: the Kronecker hypermatrix set
   (`kroneckerHypermatrixSet`), outer Kronecker product (`outerKron`) and its vectorization law
   (`vectorForm_outerKron`), partition-based Kronecker product (`partitionKron`) and its
   matricization identity (`matricize_partitionKron`), paired Kronecker product (`pairedKron`)
   with dummy-mode padding (`pairedKron_insertDummy`), and both the counterexample
   (`erratum_pkd_3_2_7_counterexample`) and sharp order-2 prefix-matricization characterization
   (`pairedKron_eq_iff_two_mode`).

## Source correspondence

Corresponds to `kronpd-v1.tex`, Section 6 (`arXiv:2509.22373v1`):
* `\label{kd.3.1.0}`–`\label{kd.3.1.1}`: `formKron`, `cubicBipartition`, `cubicNormalForm`,
  `cubicSlice`, `cubicNormalForm_apply`.
* `\label{dkd.3.2.1}`–`\label{kd.3.2.2}`: `kroneckerHypermatrixSet`,
  `kroneckerHypermatrixEntries`.
* `\label{dkd.3.2.2}`, `\label{kd.3.2.3}`–`\label{kd.3.2.4}`:
  `appendDims`, `appendMultiIdx`, `outerKron`, `vectorForm_outerKron`.
* `\label{dkd.3.2.4}`, `\label{kd.3.2.5}`: `partitionKronDims`, `partitionBipartition`,
  `partitionKron`, `matricize_partitionKron`.
* `\label{dkd.3.2.5}`, `\label{kd.3.2.6}`–`\label{kd.3.2.8}`:
  `pairedKron`, `pairedKron_encode`, `one_based_pairedKron_index`,
  `insertNth_one_mul_insertNth_one`, `prod_insertNth_one_mul_eq`, `insertNth_one_mul_same`,
  `pairedKron_insertDummy`.
* `\label{pkd.3.2.7}`: `prefixEquiv`, `erratum_pkd_3_2_7_counterexample`,
  `pairedKron_eq_iff_two_mode`.

## Formalization Notes

* In `\label{kd.3.2.4}` of Remark `\label{rkd.3.2.3}`, `V(A ⊘ B) := V(A) ⊗ V(A)` has a typo in
  the second factor; `vectorForm_outerKron` proves `V(A ⊘ B) = V(A) ⊗ V(B)`.
* Proposition `\label{pkd.3.2.7}` is false as stated because prefix matricization concatenates
  `A`-modes before `B`-modes on both rows and columns, whereas `pairedKron` interleaves them;
  `erratum_pkd_3_2_7_counterexample` proves explicit counterexamples (`d = 2, k = 0` and
  `d = 3, k = 1`), and `pairedKron_eq_iff_two_mode` (together with
  `pairedKron_eq_iff_prefix_perm` in `HypermatrixNormalForm.lean`) gives the sharp repairs.
-/

public section

namespace Papers.arxiv_2509_22373

open Matrix

/-! ### 1. Form-Based Kronecker Product and Cubic Normal Form -/

section FormBasedAndCubic

/-- Form-based Kronecker product of two hypermatrices `A` and `B` relative to mode bipartitions
`eA : Fin a₁ ⊕ Fin b₁ ≃ Fin r` and `eB : Fin a₂ ⊕ Fin b₂ ≃ Fin s`. -/
def formKron {r s a₁ b₁ a₂ b₂ : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ} {R : Type*} [Semiring R]
    (eA : Fin a₁ ⊕ Fin b₁ ≃ Fin r) (eB : Fin a₂ ⊕ Fin b₂ ≃ Fin s)
    (A : Hypermatrix m R) (B : Hypermatrix n R) :
    Matrix (Fin ((∏ i : Fin a₁, m (eA (.inl i))) * (∏ i : Fin a₂, n (eB (.inl i)))))
      (Fin ((∏ j : Fin b₁, m (eA (.inr j))) * (∏ j : Fin b₂, n (eB (.inr j))))) R :=
  kroneckerReindex (matricize eA A) (matricize eB B)

/-- Definitional expansion of `formKron`. -/
theorem formKron_def {r s a₁ b₁ a₂ b₂ : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ} {R : Type*}
    [Semiring R] (eA : Fin a₁ ⊕ Fin b₁ ≃ Fin r) (eB : Fin a₂ ⊕ Fin b₂ ≃ Fin s)
    (A : Hypermatrix m R) (B : Hypermatrix n R) :
    formKron eA eB A B = kroneckerReindex (matricize eA A) (matricize eB B) := by rfl

/-- Entrywise evaluation of `formKron`. -/
@[simp, grind =] theorem formKron_apply {r s a₁ b₁ a₂ b₂ : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ}
    {R : Type*} [Semiring R] (eA : Fin a₁ ⊕ Fin b₁ ≃ Fin r) (eB : Fin a₂ ⊕ Fin b₂ ≃ Fin s)
    (A : Hypermatrix m R) (B : Hypermatrix n R)
    (i : Fin ((∏ i : Fin a₁, m (eA (.inl i))) * (∏ i : Fin a₂, n (eB (.inl i)))))
    (j : Fin ((∏ j : Fin b₁, m (eA (.inr j))) * (∏ j : Fin b₂, n (eB (.inr j))))) :
    formKron eA eB A B i j =
      matricize eA A i.divNat j.divNat * matricize eB B i.modNat j.modNat :=
  kroneckerReindex_apply (matricize eA A) (matricize eB B) i j

/-- Evaluation of `formKron` on paired row and column indices. -/
@[grind =] theorem formKron_finProdFinEquiv {r s a₁ b₁ a₂ b₂ : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ}
    {R : Type*} [Semiring R] (eA : Fin a₁ ⊕ Fin b₁ ≃ Fin r) (eB : Fin a₂ ⊕ Fin b₂ ≃ Fin s)
    (A : Hypermatrix m R) (B : Hypermatrix n R)
    (i₁ : Fin (∏ i : Fin a₁, m (eA (.inl i)))) (i₂ : Fin (∏ i : Fin a₂, n (eB (.inl i))))
    (j₁ : Fin (∏ j : Fin b₁, m (eA (.inr j)))) (j₂ : Fin (∏ j : Fin b₂, n (eB (.inr j)))) :
    formKron eA eB A B (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) =
      matricize eA A i₁ j₁ * matricize eB B i₂ j₂ :=
  kroneckerReindex_apply_finProdFinEquiv (matricize eA A) (matricize eB B) i₁ i₂ j₁ j₂

/-- Canonical mode bipartition `{0, 1} ⊔ {2} ≃ Fin 3` defining the cubic normal form. -/
def cubicBipartition : Fin 2 ⊕ Fin 1 ≃ Fin 3 where
  toFun := Sum.elim ![0, 1] ![2]
  invFun := ![.inl 0, .inl 1, .inr 0]
  left_inv x := by rcases x with i | j <;> [fin_cases i; fin_cases j] <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- Definitional expansion of `cubicBipartition`. -/
theorem cubicBipartition_def :
    cubicBipartition =
      ⟨Sum.elim ![0, 1] ![2], ![.inl 0, .inl 1, .inr 0],
        fun x ↦ by rcases x with i | j <;> [fin_cases i; fin_cases j] <;> rfl,
        fun k ↦ by fin_cases k <;> rfl⟩ := by rfl

@[simp, grind =] theorem cubicBipartition_inl_zero : cubicBipartition (.inl 0) = 0 := by rfl
@[simp, grind =] theorem cubicBipartition_inl_one : cubicBipartition (.inl 1) = 1 := by rfl
@[simp, grind =] theorem cubicBipartition_inr_zero : cubicBipartition (.inr 0) = 2 := by rfl

/-- Row product dimension `s * m` of the cubic bipartition for shape `![s, m, n]`. -/
theorem prod_cubicBipartition_inl (s m n : ℕ) :
    (∏ i : Fin 2, (![s, m, n] : Fin 3 → ℕ) (cubicBipartition (.inl i))) = s * m := by
  rw [Fin.prod_univ_two]; rfl

/-- Column dimension `n` of the cubic bipartition for shape `![s, m, n]`. -/
theorem prod_cubicBipartition_inr (s m n : ℕ) :
    (∏ j : Fin 1, (![s, m, n] : Fin 3 → ℕ) (cubicBipartition (.inr j))) = n := by
  rw [Fin.prod_univ_one]; rfl

/-- Normal matrix form of a cubic hypermatrix `A : Hypermatrix ![s, m, n] R`, stacking the `s`
horizontal `m × n` frontal slices into an `(s * m) × n` matrix. -/
def cubicNormalForm {s m n : ℕ} {R : Type*} [Semiring R]
    (A : Hypermatrix ![s, m, n] R) : Matrix (Fin (s * m)) (Fin n) R :=
  Matrix.reindex (finCongr (prod_cubicBipartition_inl s m n))
    (finCongr (prod_cubicBipartition_inr s m n)) (matricize cubicBipartition A)

/-- Definitional expansion of `cubicNormalForm`. -/
theorem cubicNormalForm_def {s m n : ℕ} {R : Type*} [Semiring R]
    (A : Hypermatrix ![s, m, n] R) :
    cubicNormalForm A =
      Matrix.reindex (finCongr (prod_cubicBipartition_inl s m n))
        (finCongr (prod_cubicBipartition_inr s m n)) (matricize cubicBipartition A) := by rfl

/-- Entrywise evaluation of `cubicNormalForm` at arbitrary row and column indices. -/
@[simp, grind =] theorem cubicNormalForm_entry {s m n : ℕ} {R : Type*} [Semiring R]
    (A : Hypermatrix ![s, m, n] R) (r : Fin (s * m)) (c : Fin n) :
    cubicNormalForm A r c =
      A (idx3 (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 c) := by
  let k := (finProdFinEquiv.symm r).1
  let i := (finProdFinEquiv.symm r).2
  have hm := matricize_apply_split cubicBipartition A (idx3 k i c)
  have hrow : indexEncode (fun a : Fin 2 ↦ (![s, m, n] : Fin 3 → ℕ) (cubicBipartition (.inl a)))
      (fun a : Fin 2 ↦ idx3 k i c (cubicBipartition (.inl a))) =
      (finCongr (prod_cubicBipartition_inl s m n)).symm r := by
    ext; simp only [indexEncode_apply, lexMultiIndexEquiv_val, Fin.sum_univ_two, finCongr_symm,
      finCongr_apply, Fin.val_cast]
    have hst0 : lexStride (fun a : Fin 2 ↦ (![s, m, n] : Fin 3 → ℕ) (cubicBipartition (.inl a)))
        0 = m := by rw [lexStride_zero, Fin.prod_univ_one]; rfl
    have hst1 : lexStride (fun a : Fin 2 ↦ (![s, m, n] : Fin 3 → ℕ) (cubicBipartition (.inl a)))
        1 = 1 := lexStride_last _
    rw [hst0, hst1]
    have hr := congrArg Fin.val (finProdFinEquiv.apply_symm_apply r)
    rw [finProdFinEquiv_apply_val] at hr
    change (idx3 k i c (cubicBipartition (.inl 0))).val * m +
      (idx3 k i c (cubicBipartition (.inl 1))).val * 1 = r.val
    have h0 : (idx3 k i c (cubicBipartition (.inl 0))).val = k.val :=
      (congrArg (fun t ↦ (idx3 k i c t).val) cubicBipartition_inl_zero).trans
        (congrArg Fin.val (idx3_zero k i c))
    have h1 : (idx3 k i c (cubicBipartition (.inl 1))).val = i.val :=
      (congrArg (fun t ↦ (idx3 k i c t).val) cubicBipartition_inl_one).trans
        (congrArg Fin.val (idx3_one k i c))
    rw [h0, h1, ← hr]; ring
  have hcol : indexEncode (fun b : Fin 1 ↦ (![s, m, n] : Fin 3 → ℕ) (cubicBipartition (.inr b)))
      (fun b : Fin 1 ↦ idx3 k i c (cubicBipartition (.inr b))) =
      (finCongr (prod_cubicBipartition_inr s m n)).symm c := by
    ext; simp only [indexEncode_apply, lexMultiIndexEquiv_val, Fin.sum_univ_one, finCongr_symm,
      finCongr_apply, Fin.val_cast]
    have hst : lexStride (fun b : Fin 1 ↦ (![s, m, n] : Fin 3 → ℕ) (cubicBipartition (.inr b)))
        0 = 1 := lexStride_last _
    change (idx3 k i c (cubicBipartition (.inr 0))).val *
      lexStride (fun b : Fin 1 ↦ (![s, m, n] : Fin 3 → ℕ) (cubicBipartition (.inr b))) 0 = c.val
    rw [hst, mul_one]
    exact (congrArg (fun t ↦ (idx3 k i c t).val) cubicBipartition_inr_zero).trans
      (congrArg Fin.val (idx3_two k i c))
  rw [cubicNormalForm_def, Matrix.reindex_apply, Matrix.submatrix_apply, ← hrow, ← hcol]
  exact hm

/-- Entrywise evaluation of `cubicNormalForm` at `finProdFinEquiv (k, i)` and `j`. -/
@[grind =] theorem cubicNormalForm_apply {s m n : ℕ} {R : Type*} [Semiring R]
    (A : Hypermatrix ![s, m, n] R) (k : Fin s) (i : Fin m) (j : Fin n) :
    cubicNormalForm A (finProdFinEquiv (k, i)) j = A (idx3 k i j) := by
  rw [cubicNormalForm_entry, Equiv.symm_apply_apply]

/-- The `k`-th frontal `m × n` slice `A^{(k)}` of a cubic hypermatrix `A`. -/
def cubicSlice {s m n : ℕ} {R : Type*} (A : Hypermatrix ![s, m, n] R) (k : Fin s) :
    Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦ A (idx3 k i j)

/-- Definitional expansion of `cubicSlice`. -/
theorem cubicSlice_def {s m n : ℕ} {R : Type*} (A : Hypermatrix ![s, m, n] R) (k : Fin s) :
    cubicSlice A k = Matrix.of fun i j ↦ A (idx3 k i j) := by rfl

/-- Entrywise evaluation of `cubicSlice`. -/
@[simp, grind =] theorem cubicSlice_apply {s m n : ℕ} {R : Type*}
    (A : Hypermatrix ![s, m, n] R) (k : Fin s) (i : Fin m) (j : Fin n) :
    cubicSlice A k i j = A (idx3 k i j) := by rfl

/-- Block-row relation identifying the `(k, i)` row of `cubicNormalForm A` with the `i`-th row of
the `k`-th slice `cubicSlice A k`. -/
theorem cubicNormalForm_eq_cubicSlice {s m n : ℕ} {R : Type*} [Semiring R]
    (A : Hypermatrix ![s, m, n] R) (k : Fin s) (i : Fin m) (j : Fin n) :
    cubicNormalForm A (finProdFinEquiv (k, i)) j = cubicSlice A k i j := by
  rw [cubicNormalForm_apply, cubicSlice_apply]

end FormBasedAndCubic

/-! ### 2. Outer and Partition-Based Kronecker Products -/

section OuterAndPartition

/-- The Kronecker hypermatrix data family `(p, q) ↦ A p * B q` induced by two hypermatrices `A`
and `B`, canonically indexed by the product of their multi-index spaces. -/
def kroneckerHypermatrixSet {r s : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ} {R : Type*} [Mul R]
    (A : Hypermatrix m R) (B : Hypermatrix n R) :
    (((i : Fin r) → Fin (m i)) × ((j : Fin s) → Fin (n j))) → R :=
  fun pq ↦ A pq.1 * B pq.2

/-- Definitional expansion of `kroneckerHypermatrixSet`. -/
theorem kroneckerHypermatrixSet_def {r s : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ} {R : Type*} [Mul R]
    (A : Hypermatrix m R) (B : Hypermatrix n R) :
    kroneckerHypermatrixSet A B = fun pq ↦ A pq.1 * B pq.2 := by rfl

/-- Entrywise evaluation of `kroneckerHypermatrixSet`. -/
@[simp, grind =] theorem kroneckerHypermatrixSet_apply {r s : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ}
    {R : Type*} [Mul R] (A : Hypermatrix m R) (B : Hypermatrix n R)
    (p : (i : Fin r) → Fin (m i)) (q : (j : Fin s) → Fin (n j)) :
    kroneckerHypermatrixSet A B (p, q) = A p * B q := by rfl

/-- Equivalence between `kroneckerHypermatrixSet A B` and the outer product indexed over the sum
type `Fin r ⊕ Fin s`. -/
theorem kroneckerHypermatrixSet_eq_sumOuter {r s : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ} {R : Type*}
    [Mul R] (A : Hypermatrix m R) (B : Hypermatrix n R)
    (idx : (k : Fin r ⊕ Fin s) → Fin (Sum.elim m n k)) :
    A (fun i ↦ idx (.inl i)) * B (fun j ↦ idx (.inr j)) =
      kroneckerHypermatrixSet A B
        (Equiv.sumPiEquivProdPi (fun k ↦ Fin (Sum.elim m n k)) idx) := by
  rfl

/-- Underlying set of scalar entries `{ A p * B q | p, q }` of `kroneckerHypermatrixSet A B`. -/
def kroneckerHypermatrixEntries {r s : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ} {R : Type*} [Mul R]
    (A : Hypermatrix m R) (B : Hypermatrix n R) : Set R :=
  Set.range (kroneckerHypermatrixSet A B)

/-- Definitional expansion of `kroneckerHypermatrixEntries`. -/
theorem kroneckerHypermatrixEntries_def {r s : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ} {R : Type*}
    [Mul R] (A : Hypermatrix m R) (B : Hypermatrix n R) :
    kroneckerHypermatrixEntries A B = Set.range (kroneckerHypermatrixSet A B) := by rfl

/-- Membership characterization for `kroneckerHypermatrixEntries`. -/
@[simp, grind =] theorem mem_kroneckerHypermatrixEntries_iff {r s : ℕ} {m : Fin r → ℕ}
    {n : Fin s → ℕ} {R : Type*} [Mul R] (A : Hypermatrix m R) (B : Hypermatrix n R) (x : R) :
    x ∈ kroneckerHypermatrixEntries A B ↔ ∃ p q, A p * B q = x := by
  simp [kroneckerHypermatrixEntries_def]

/-- Concatenated mode dimension function `m ⧺ n` on `Fin (r + s)` for outer Kronecker products. -/
def appendDims {r s : ℕ} (m : Fin r → ℕ) (n : Fin s → ℕ) : Fin (r + s) → ℕ :=
  Fin.append m n

/-- Definitional expansion of `appendDims`. -/
theorem appendDims_def {r s : ℕ} (m : Fin r → ℕ) (n : Fin s → ℕ) :
    appendDims m n = Fin.append m n := by rfl

@[simp, grind =] theorem appendDims_castAdd {r s : ℕ} (m : Fin r → ℕ) (n : Fin s → ℕ)
    (i : Fin r) : appendDims m n (Fin.castAdd s i) = m i := Fin.append_left m n i

@[simp, grind =] theorem appendDims_natAdd {r s : ℕ} (m : Fin r → ℕ) (n : Fin s → ℕ)
    (j : Fin s) : appendDims m n (Fin.natAdd r j) = n j := Fin.append_right m n j

/-- Total product dimension of `appendDims m n`. -/
theorem prod_appendDims {r s : ℕ} (m : Fin r → ℕ) (n : Fin s → ℕ) :
    (∏ k : Fin (r + s), appendDims m n k) = (∏ i : Fin r, m i) * (∏ j : Fin s, n j) := by
  rw [Fin.prod_univ_add]; congr 1 <;> exact Finset.prod_congr rfl fun _ _ ↦ by simp

/-- Concatenation of two dependent multi-indices `(p, q)` into a multi-index of shape
`appendDims m n`, built via `Fin.addCases`. -/
def appendMultiIdx {r s : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ}
    (p : (i : Fin r) → Fin (m i)) (q : (j : Fin s) → Fin (n j)) :
    (k : Fin (r + s)) → Fin (appendDims m n k) :=
  Fin.addCases (motive := fun k ↦ Fin (appendDims m n k))
    (fun i ↦ finCongr (appendDims_castAdd m n i).symm (p i))
    (fun j ↦ finCongr (appendDims_natAdd m n j).symm (q j))

/-- Definitional expansion of `appendMultiIdx`. -/
theorem appendMultiIdx_def {r s : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ}
    (p : (i : Fin r) → Fin (m i)) (q : (j : Fin s) → Fin (n j)) :
    appendMultiIdx p q =
      Fin.addCases (motive := fun k ↦ Fin (appendDims m n k))
        (fun i ↦ finCongr (appendDims_castAdd m n i).symm (p i))
        (fun j ↦ finCongr (appendDims_natAdd m n j).symm (q j)) := by rfl

@[simp, grind =] theorem appendMultiIdx_castAdd {r s : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ}
    (p : (i : Fin r) → Fin (m i)) (q : (j : Fin s) → Fin (n j)) (i : Fin r) :
    appendMultiIdx p q (Fin.castAdd s i) = finCongr (appendDims_castAdd m n i).symm (p i) := by
  rw [appendMultiIdx_def, Fin.addCases_left]

@[simp, grind =] theorem appendMultiIdx_natAdd {r s : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ}
    (p : (i : Fin r) → Fin (m i)) (q : (j : Fin s) → Fin (n j)) (j : Fin s) :
    appendMultiIdx p q (Fin.natAdd r j) = finCongr (appendDims_natAdd m n j).symm (q j) := by
  rw [appendMultiIdx_def, Fin.addCases_right]

/-- Outer Kronecker product `A ⊘ B` of two hypermatrices `A : Hypermatrix m R` and
`B : Hypermatrix n R` of orders `r` and `s`, returning a hypermatrix of order `r + s`. -/
def outerKron {r s : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ} {R : Type*} [Mul R]
    (A : Hypermatrix m R) (B : Hypermatrix n R) : Hypermatrix (appendDims m n) R :=
  fun idx ↦
    A (fun i ↦ finCongr (appendDims_castAdd m n i) (idx (Fin.castAdd s i))) *
      B (fun j ↦ finCongr (appendDims_natAdd m n j) (idx (Fin.natAdd r j)))

/-- Definitional expansion of `outerKron`. -/
theorem outerKron_def {r s : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ} {R : Type*} [Mul R]
    (A : Hypermatrix m R) (B : Hypermatrix n R) :
    outerKron A B = fun idx ↦
      A (fun i ↦ finCongr (appendDims_castAdd m n i) (idx (Fin.castAdd s i))) *
        B (fun j ↦ finCongr (appendDims_natAdd m n j) (idx (Fin.natAdd r j))) := by rfl

/-- Entrywise evaluation of `outerKron` at an arbitrary multi-index. -/
@[simp, grind =] theorem outerKron_apply {r s : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ} {R : Type*}
    [Mul R] (A : Hypermatrix m R) (B : Hypermatrix n R)
    (idx : (k : Fin (r + s)) → Fin (appendDims m n k)) :
    outerKron A B idx =
      A (fun i ↦ finCongr (appendDims_castAdd m n i) (idx (Fin.castAdd s i))) *
        B (fun j ↦ finCongr (appendDims_natAdd m n j) (idx (Fin.natAdd r j))) := by rfl

/-- Evaluation of `outerKron` on a concatenated multi-index `appendMultiIdx p q`. -/
@[grind =] theorem outerKron_appendMultiIdx {r s : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ} {R : Type*}
    [Mul R] (A : Hypermatrix m R) (B : Hypermatrix n R)
    (p : (i : Fin r) → Fin (m i)) (q : (j : Fin s) → Fin (n j)) :
    outerKron A B (appendMultiIdx p q) = A p * B q := by
  simp only [outerKron_apply, appendMultiIdx_castAdd, appendMultiIdx_natAdd, finCongr_apply,
    Fin.cast_cast, Fin.cast_refl]
  rfl

private lemma appendMultiIdx_surjective {r s : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ}
    (idx : (k : Fin (r + s)) → Fin (appendDims m n k)) :
    ∃ p q, appendMultiIdx p q = idx := by
  refine ⟨fun i ↦ finCongr (appendDims_castAdd m n i) (idx (Fin.castAdd s i)),
    fun j ↦ finCongr (appendDims_natAdd m n j) (idx (Fin.natAdd r j)), funext fun k ↦ ?_⟩
  exact Fin.addCases (motive := fun k ↦ appendMultiIdx _ _ k = idx k)
    (fun i ↦ by simp) (fun j ↦ by simp) k

private lemma lexStride_appendDims_castAdd {r s : ℕ} (m : Fin r → ℕ) (n : Fin s → ℕ)
    (i : Fin r) :
    lexStride (appendDims m n) (Fin.castAdd s i) = lexStride m i * (∏ j : Fin s, n j) := by
  rw [lexStride_def, lexStride_def, Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i' _ ↦ ?_
    simp only [Fin.lt_def, Fin.val_castAdd, appendDims_castAdd]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hlt : Fin.castAdd s i < Fin.natAdd r j := by
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
    simp only [hlt, ↓reduceIte, appendDims_natAdd]

private lemma lexStride_appendDims_natAdd {r s : ℕ} (m : Fin r → ℕ) (n : Fin s → ℕ)
    (j : Fin s) :
    lexStride (appendDims m n) (Fin.natAdd r j) = lexStride n j := by
  rw [lexStride_def, lexStride_def, Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_add]
  have hl : (∏ i : Fin r, if Fin.natAdd r j < Fin.castAdd s i then
      appendDims m n (Fin.castAdd s i) else 1) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      have hnot : ¬ Fin.natAdd r j < Fin.castAdd s i := by
        simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega
      simp only [hnot, ↓reduceIte]
  rw [hl, one_mul]
  refine Finset.prod_congr rfl fun j' _ ↦ ?_
  have hlt : Fin.natAdd r j < Fin.natAdd r j' ↔ j < j' := by
    simp only [Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left]
  simp only [hlt, appendDims_natAdd]

private lemma finCongr_indexEncode_appendMultiIdx {r s : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ}
    (p : (i : Fin r) → Fin (m i)) (q : (j : Fin s) → Fin (n j)) :
    finCongr (prod_appendDims m n) (indexEncode (appendDims m n) (appendMultiIdx p q)) =
      finProdFinEquiv (indexEncode m p, indexEncode n q) := by
  ext
  simp only [finCongr_apply, Fin.val_cast, indexEncode_apply, lexMultiIndexEquiv_val,
    Fin.sum_univ_add, finProdFinEquiv_apply_val]
  rw [show (∑ i : Fin r, (appendMultiIdx p q (Fin.castAdd s i)).val *
      lexStride (appendDims m n) (Fin.castAdd s i)) =
      ∑ i : Fin r, (p i).val * lexStride m i * ∏ j : Fin s, n j from
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [appendMultiIdx_castAdd, finCongr_apply, Fin.val_cast,
        lexStride_appendDims_castAdd]; ring]
  rw [show (∑ j : Fin s, (appendMultiIdx p q (Fin.natAdd r j)).val *
      lexStride (appendDims m n) (Fin.natAdd r j)) =
      ∑ j : Fin s, (q j).val * lexStride n j from
    Finset.sum_congr rfl fun j _ ↦ by
      simp only [appendMultiIdx_natAdd, finCongr_apply, Fin.val_cast,
        lexStride_appendDims_natAdd]]
  rw [← Finset.sum_mul, mul_comm, add_comm]

/-- Vector form of the outer Kronecker product: `V(A ⊘ B) = V(A) ⊗ V(B)` up to the canonical
product-dimension cast `prod_appendDims`. -/
theorem vectorForm_outerKron {r s : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ} {R : Type*} [Semiring R]
    (A : Hypermatrix m R) (B : Hypermatrix n R) :
    vectorForm (outerKron A B) =
      vecKronecker (vectorForm A) (vectorForm B) ∘ finCongr (prod_appendDims m n) := by
  funext k
  obtain ⟨idx, rfl⟩ := (indexEncode (appendDims m n)).surjective k
  obtain ⟨p, q, rfl⟩ := appendMultiIdx_surjective idx
  rw [Function.comp_apply, finCongr_indexEncode_appendMultiIdx, vectorForm_indexEncode,
    outerKron_appendMultiIdx, vecKronecker_finProdFinEquiv, vectorForm_indexEncode,
    vectorForm_indexEncode]

/-- Concatenated mode dimensions `Fin ((a₁ + a₂) + (b₁ + b₂)) → ℕ` for the partition-based
Kronecker product along bipartitions `eA` and `eB`. -/
def partitionKronDims {r s a₁ b₁ a₂ b₂ : ℕ} (eA : Fin a₁ ⊕ Fin b₁ ≃ Fin r)
    (eB : Fin a₂ ⊕ Fin b₂ ≃ Fin s) (m : Fin r → ℕ) (n : Fin s → ℕ) :
    Fin ((a₁ + a₂) + (b₁ + b₂)) → ℕ :=
  appendDims
    (appendDims (fun i ↦ m (eA (.inl i))) (fun i ↦ n (eB (.inl i))))
    (appendDims (fun j ↦ m (eA (.inr j))) (fun j ↦ n (eB (.inr j))))

/-- Definitional expansion of `partitionKronDims`. -/
theorem partitionKronDims_def {r s a₁ b₁ a₂ b₂ : ℕ} (eA : Fin a₁ ⊕ Fin b₁ ≃ Fin r)
    (eB : Fin a₂ ⊕ Fin b₂ ≃ Fin s) (m : Fin r → ℕ) (n : Fin s → ℕ) :
    partitionKronDims eA eB m n =
      appendDims
        (appendDims (fun i ↦ m (eA (.inl i))) (fun i ↦ n (eB (.inl i))))
        (appendDims (fun j ↦ m (eA (.inr j))) (fun j ↦ n (eB (.inr j)))) := by rfl

@[simp, grind =] theorem partitionKronDims_castAdd {r s a₁ b₁ a₂ b₂ : ℕ}
    (eA : Fin a₁ ⊕ Fin b₁ ≃ Fin r) (eB : Fin a₂ ⊕ Fin b₂ ≃ Fin s)
    (m : Fin r → ℕ) (n : Fin s → ℕ) (i : Fin (a₁ + a₂)) :
    partitionKronDims eA eB m n (Fin.castAdd (b₁ + b₂) i) =
      appendDims (fun k ↦ m (eA (.inl k))) (fun k ↦ n (eB (.inl k))) i :=
  appendDims_castAdd _ _ i

@[simp, grind =] theorem partitionKronDims_natAdd {r s a₁ b₁ a₂ b₂ : ℕ}
    (eA : Fin a₁ ⊕ Fin b₁ ≃ Fin r) (eB : Fin a₂ ⊕ Fin b₂ ≃ Fin s)
    (m : Fin r → ℕ) (n : Fin s → ℕ) (j : Fin (b₁ + b₂)) :
    partitionKronDims eA eB m n (Fin.natAdd (a₁ + a₂) j) =
      appendDims (fun k ↦ m (eA (.inr k))) (fun k ↦ n (eB (.inr k))) j :=
  appendDims_natAdd _ _ j

/-- Canonical `(a₁ + a₂) × (b₁ + b₂)` bipartition `Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ≃
Fin ((a₁ + a₂) + (b₁ + b₂))` for `partitionKron`. -/
def partitionBipartition (a₁ a₂ b₁ b₂ : ℕ) :
    Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ≃ Fin ((a₁ + a₂) + (b₁ + b₂)) :=
  finSumFinEquiv

/-- Definitional expansion of `partitionBipartition`. -/
theorem partitionBipartition_def (a₁ a₂ b₁ b₂ : ℕ) :
    partitionBipartition a₁ a₂ b₁ b₂ = finSumFinEquiv := by rfl

@[simp, grind =] theorem partitionBipartition_inl (a₁ a₂ b₁ b₂ : ℕ) (i : Fin (a₁ + a₂)) :
    partitionBipartition a₁ a₂ b₁ b₂ (.inl i) = Fin.castAdd (b₁ + b₂) i := by rfl

@[simp, grind =] theorem partitionBipartition_inr (a₁ a₂ b₁ b₂ : ℕ) (j : Fin (b₁ + b₂)) :
    partitionBipartition a₁ a₂ b₁ b₂ (.inr j) = Fin.natAdd (a₁ + a₂) j := by rfl

/-- Row product identity for `partitionKronDims` along `partitionBipartition`. -/
theorem prod_partitionKronDims_inl {r s a₁ b₁ a₂ b₂ : ℕ} (eA : Fin a₁ ⊕ Fin b₁ ≃ Fin r)
    (eB : Fin a₂ ⊕ Fin b₂ ≃ Fin s) (m : Fin r → ℕ) (n : Fin s → ℕ) :
    (∏ i : Fin (a₁ + a₂),
        partitionKronDims eA eB m n (partitionBipartition a₁ a₂ b₁ b₂ (.inl i))) =
      (∏ i : Fin a₁, m (eA (.inl i))) * (∏ i : Fin a₂, n (eB (.inl i))) := by
  simpa only [partitionBipartition_inl, partitionKronDims_castAdd] using
    prod_appendDims (fun k ↦ m (eA (.inl k))) (fun k ↦ n (eB (.inl k)))

/-- Column product identity for `partitionKronDims` along `partitionBipartition`. -/
theorem prod_partitionKronDims_inr {r s a₁ b₁ a₂ b₂ : ℕ} (eA : Fin a₁ ⊕ Fin b₁ ≃ Fin r)
    (eB : Fin a₂ ⊕ Fin b₂ ≃ Fin s) (m : Fin r → ℕ) (n : Fin s → ℕ) :
    (∏ j : Fin (b₁ + b₂),
        partitionKronDims eA eB m n (partitionBipartition a₁ a₂ b₁ b₂ (.inr j))) =
      (∏ j : Fin b₁, m (eA (.inr j))) * (∏ j : Fin b₂, n (eB (.inr j))) := by
  simpa only [partitionBipartition_inr, partitionKronDims_natAdd] using
    prod_appendDims (fun k ↦ m (eA (.inr k))) (fun k ↦ n (eB (.inr k)))

private lemma sum_casesOn_val {α β : Type*} {d : α ⊕ β → ℕ}
    (f : ∀ a, Fin (d (.inl a))) (g : ∀ b, Fin (d (.inr b))) {x y : α ⊕ β} (h : x = y) :
    (Sum.casesOn (motive := fun z ↦ Fin (d z)) x f g).val =
      (Sum.casesOn (motive := fun z ↦ Fin (d z)) y f g).val := by
  subst h; rfl

/-- Multi-index projection onto the first factor `A` for `partitionKron`. -/
def splitPartitionIdxA {r s a₁ b₁ a₂ b₂ : ℕ} (eA : Fin a₁ ⊕ Fin b₁ ≃ Fin r)
    (eB : Fin a₂ ⊕ Fin b₂ ≃ Fin s) {m : Fin r → ℕ} {n : Fin s → ℕ}
    (idx : (t : Fin ((a₁ + a₂) + (b₁ + b₂))) → Fin (partitionKronDims eA eB m n t)) :
    (t : Fin r) → Fin (m t) := fun t ↦
  finCongr (congrArg m (eA.apply_symm_apply t)) <|
    Sum.casesOn (motive := fun x ↦ Fin (m (eA x))) (eA.symm t)
      (fun i ↦ finCongr (by simp) (idx (Fin.castAdd (b₁ + b₂) (Fin.castAdd a₂ i))))
      (fun j ↦ finCongr (by simp) (idx (Fin.natAdd (a₁ + a₂) (Fin.castAdd b₂ j))))

/-- Multi-index projection onto the second factor `B` for `partitionKron`. -/
def splitPartitionIdxB {r s a₁ b₁ a₂ b₂ : ℕ} (eA : Fin a₁ ⊕ Fin b₁ ≃ Fin r)
    (eB : Fin a₂ ⊕ Fin b₂ ≃ Fin s) {m : Fin r → ℕ} {n : Fin s → ℕ}
    (idx : (t : Fin ((a₁ + a₂) + (b₁ + b₂))) → Fin (partitionKronDims eA eB m n t)) :
    (t : Fin s) → Fin (n t) := fun t ↦
  finCongr (congrArg n (eB.apply_symm_apply t)) <|
    Sum.casesOn (motive := fun x ↦ Fin (n (eB x))) (eB.symm t)
      (fun i ↦ finCongr (by simp) (idx (Fin.castAdd (b₁ + b₂) (Fin.natAdd a₁ i))))
      (fun j ↦ finCongr (by simp) (idx (Fin.natAdd (a₁ + a₂) (Fin.natAdd b₁ j))))

/-- Partition-based Kronecker product `A ⊠ B` of two hypermatrices `A` and `B` along
bipartitions `eA` and `eB`, arranged in row group `(a₁, a₂)` and column group `(b₁, b₂)`. -/
def partitionKron {r s a₁ b₁ a₂ b₂ : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ} {R : Type*} [Mul R]
    (eA : Fin a₁ ⊕ Fin b₁ ≃ Fin r) (eB : Fin a₂ ⊕ Fin b₂ ≃ Fin s)
    (A : Hypermatrix m R) (B : Hypermatrix n R) :
    Hypermatrix (partitionKronDims eA eB m n) R :=
  fun idx ↦ A (splitPartitionIdxA eA eB idx) * B (splitPartitionIdxB eA eB idx)

/-- Definitional expansion of `partitionKron`. -/
theorem partitionKron_def {r s a₁ b₁ a₂ b₂ : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ} {R : Type*}
    [Mul R] (eA : Fin a₁ ⊕ Fin b₁ ≃ Fin r) (eB : Fin a₂ ⊕ Fin b₂ ≃ Fin s)
    (A : Hypermatrix m R) (B : Hypermatrix n R) :
    partitionKron eA eB A B =
      fun idx ↦ A (splitPartitionIdxA eA eB idx) * B (splitPartitionIdxB eA eB idx) := by rfl

/-- Entrywise evaluation of `partitionKron`. -/
@[simp, grind =] theorem partitionKron_apply {r s a₁ b₁ a₂ b₂ : ℕ} {m : Fin r → ℕ}
    {n : Fin s → ℕ} {R : Type*} [Mul R] (eA : Fin a₁ ⊕ Fin b₁ ≃ Fin r)
    (eB : Fin a₂ ⊕ Fin b₂ ≃ Fin s) (A : Hypermatrix m R) (B : Hypermatrix n R)
    (idx : (t : Fin ((a₁ + a₂) + (b₁ + b₂))) → Fin (partitionKronDims eA eB m n t)) :
    partitionKron eA eB A B idx =
      A (splitPartitionIdxA eA eB idx) * B (splitPartitionIdxB eA eB idx) := by rfl

private lemma fin_val_eq_indexEncode {d : ℕ} {n₁ n₂ : Fin d → ℕ} (h : n₁ = n₂)
    (a : (s : Fin d) → Fin (n₁ s)) (b : (s : Fin d) → Fin (n₂ s))
    (hab : ∀ s, (a s).val = (b s).val) :
    (indexEncode n₁ a).val = (indexEncode n₂ b).val := by
  subst h; congr 1; exact congrArg (indexEncode n₁) (funext fun s ↦ Fin.ext (hab s))

private lemma matricize_recombine {d a b : ℕ} {n : Fin d → ℕ} {R : Type*} [Semiring R]
    (e : Fin a ⊕ Fin b ≃ Fin d) (A : Hypermatrix n R)
    (r : Fin (∏ i : Fin a, n (e (.inl i)))) (c : Fin (∏ j : Fin b, n (e (.inr j)))) :
    matricize e A r c = A (fun t ↦
      finCongr (congrArg n (e.apply_symm_apply t)) <|
        Sum.casesOn (motive := fun x ↦ Fin (n (e x))) (e.symm t)
          (fun i ↦ indexDecode _ r i) (fun j ↦ indexDecode _ c j)) := by
  set idx : (t : Fin d) → Fin (n t) := fun t ↦
    finCongr (congrArg n (e.apply_symm_apply t)) <|
      Sum.casesOn (motive := fun x ↦ Fin (n (e x))) (e.symm t)
        (fun i ↦ indexDecode _ r i) (fun j ↦ indexDecode _ c j)
  have h := matricize_apply_split e A idx
  have h1 : indexEncode _ (fun i ↦ idx (e (.inl i))) = r := by
    rw [← indexEncode_indexDecode _ r]; congr 1; funext i; ext
    simp only [idx, finCongr_apply, Fin.val_cast]
    exact congrArg (fun x : Fin a ⊕ Fin b ↦
      (Sum.casesOn (motive := fun z ↦ Fin (n (e z))) x
        (fun i' ↦ indexDecode _ r i') (fun j' ↦ indexDecode _ c j')).val)
      (e.symm_apply_apply (.inl i))
  have h2 : indexEncode _ (fun j ↦ idx (e (.inr j))) = c := by
    rw [← indexEncode_indexDecode _ c]; congr 1; funext j; ext
    simp only [idx, finCongr_apply, Fin.val_cast]
    exact congrArg (fun x : Fin a ⊕ Fin b ↦
      (Sum.casesOn (motive := fun z ↦ Fin (n (e z))) x
        (fun i' ↦ indexDecode _ r i') (fun j' ↦ indexDecode _ c j')).val)
      (e.symm_apply_apply (.inr j))
  rwa [h1, h2] at h

/-- Matricizing `partitionKron eA eB A B` along `partitionBipartition` equals the form-based
Kronecker product `kroneckerReindex (matricize eA A) (matricize eB B)` up to canonical dimension
casts. -/
theorem matricize_partitionKron {r s a₁ b₁ a₂ b₂ : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ}
    {R : Type*} [Semiring R] (eA : Fin a₁ ⊕ Fin b₁ ≃ Fin r) (eB : Fin a₂ ⊕ Fin b₂ ≃ Fin s)
    (A : Hypermatrix m R) (B : Hypermatrix n R) :
    Matrix.reindex (finCongr (prod_partitionKronDims_inl eA eB m n))
        (finCongr (prod_partitionKronDims_inr eA eB m n))
        (matricize (partitionBipartition a₁ a₂ b₁ b₂) (partitionKron eA eB A B)) =
      kroneckerReindex (matricize eA A) (matricize eB B) := by
  ext row col
  obtain ⟨⟨rA, rB⟩, rfl⟩ := finProdFinEquiv.surjective row
  obtain ⟨⟨cA, cB⟩, rfl⟩ := finProdFinEquiv.surjective col
  let pRow := appendMultiIdx (indexDecode (fun k ↦ m (eA (.inl k))) rA)
    (indexDecode (fun k ↦ n (eB (.inl k))) rB)
  let pCol := appendMultiIdx (indexDecode (fun k ↦ m (eA (.inr k))) cA)
    (indexDecode (fun k ↦ n (eB (.inr k))) cB)
  let idxC : (t : Fin ((a₁ + a₂) + (b₁ + b₂))) → Fin (partitionKronDims eA eB m n t) :=
    appendMultiIdx pRow pCol
  have hrow : indexEncode _ (fun i ↦ idxC (partitionBipartition a₁ a₂ b₁ b₂ (.inl i))) =
      (finCongr (prod_partitionKronDims_inl eA eB m n)).symm (finProdFinEquiv (rA, rB)) := by
    have h1 := finCongr_indexEncode_appendMultiIdx
      (indexDecode (fun k ↦ m (eA (.inl k))) rA) (indexDecode (fun k ↦ n (eB (.inl k))) rB)
    simp only [indexEncode_indexDecode] at h1
    ext
    refine (fin_val_eq_indexEncode
      (funext fun i ↦ partitionKronDims_castAdd eA eB m n (i := i))
      _ pRow (fun i ↦ by
        change (appendMultiIdx pRow pCol (Fin.castAdd (b₁ + b₂) i)).val = (pRow i).val
        rw [appendMultiIdx_castAdd]; rfl)).trans ?_
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast]
    exact congrArg Fin.val h1
  have hcol : indexEncode _ (fun j ↦ idxC (partitionBipartition a₁ a₂ b₁ b₂ (.inr j))) =
      (finCongr (prod_partitionKronDims_inr eA eB m n)).symm (finProdFinEquiv (cA, cB)) := by
    have h1 := finCongr_indexEncode_appendMultiIdx
      (indexDecode (fun k ↦ m (eA (.inr k))) cA) (indexDecode (fun k ↦ n (eB (.inr k))) cB)
    simp only [indexEncode_indexDecode] at h1
    ext
    refine (fin_val_eq_indexEncode
      (funext fun j ↦ partitionKronDims_natAdd eA eB m n (j := j))
      _ pCol (fun j ↦ by
        change (appendMultiIdx pRow pCol (Fin.natAdd (a₁ + a₂) j)).val = (pCol j).val
        rw [appendMultiIdx_natAdd]; rfl)).trans ?_
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast]
    exact congrArg Fin.val h1
  have hC := matricize_apply_split (partitionBipartition a₁ a₂ b₁ b₂) (partitionKron eA eB A B) idxC
  rw [hrow, hcol] at hC
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, hC, partitionKron_apply,
    kroneckerReindex_apply_finProdFinEquiv, matricize_recombine, matricize_recombine]
  congr 1
  · congr 1; funext t; obtain ⟨ab, rfl⟩ := eA.surjective t; ext
    simp only [splitPartitionIdxA, finCongr_apply, Fin.val_cast]
    generalize hx : eA.symm (eA ab) = x; rw [eA.symm_apply_apply] at hx; subst hx
    rcases ab with i | j <;>
      · simp [idxC, pRow, pCol, appendMultiIdx_castAdd, appendMultiIdx_natAdd]; rfl
  · congr 1; funext t; obtain ⟨ab, rfl⟩ := eB.surjective t; ext
    simp only [splitPartitionIdxB, finCongr_apply, Fin.val_cast]
    generalize hx : eB.symm (eB ab) = x; rw [eB.symm_apply_apply] at hx; subst hx
    rcases ab with i | j <;>
      · simp [idxC, pRow, pCol, appendMultiIdx_castAdd, appendMultiIdx_natAdd]; rfl

end OuterAndPartition

/-! ### 3. Paired Kronecker Product, Dummy-Mode Padding, and Prefix-Matricization Erratum -/

section PairedAndErratum

/-- Paired Kronecker product `A ⊗_d B` of two order-`d` hypermatrices `A : Hypermatrix m R` and
`B : Hypermatrix n R`, yielding a hypermatrix of shape `fun k ↦ m k * n k`. -/
def pairedKron {d : ℕ} {m n : Fin d → ℕ} {R : Type*} [Mul R]
    (A : Hypermatrix m R) (B : Hypermatrix n R) : Hypermatrix (fun k ↦ m k * n k) R :=
  fun idx ↦
    A (fun k ↦ (doubleIndexDecode (m k) (n k) (idx k)).1) *
      B (fun k ↦ (doubleIndexDecode (m k) (n k) (idx k)).2)

/-- Definitional expansion of `pairedKron`. -/
theorem pairedKron_def {d : ℕ} {m n : Fin d → ℕ} {R : Type*} [Mul R]
    (A : Hypermatrix m R) (B : Hypermatrix n R) :
    pairedKron A B = fun idx ↦
      A (fun k ↦ (doubleIndexDecode (m k) (n k) (idx k)).1) *
        B (fun k ↦ (doubleIndexDecode (m k) (n k) (idx k)).2) := by rfl

/-- Entrywise evaluation of `pairedKron`. -/
@[simp, grind =] theorem pairedKron_apply {d : ℕ} {m n : Fin d → ℕ} {R : Type*} [Mul R]
    (A : Hypermatrix m R) (B : Hypermatrix n R) (idx : (k : Fin d) → Fin (m k * n k)) :
    pairedKron A B idx =
      A (fun k ↦ (doubleIndexDecode (m k) (n k) (idx k)).1) *
        B (fun k ↦ (doubleIndexDecode (m k) (n k) (idx k)).2) := by rfl

/-- Evaluation of `pairedKron A B` on modewise double-encoded multi-indices `(i k, j k)`. -/
theorem pairedKron_encode {d : ℕ} {m n : Fin d → ℕ} {R : Type*} [Mul R]
    (A : Hypermatrix m R) (B : Hypermatrix n R)
    (i : (k : Fin d) → Fin (m k)) (j : (k : Fin d) → Fin (n k)) :
    pairedKron A B (fun k ↦ doubleIndexEncode (m k) (n k) (i k, j k)) = A i * B j := by
  simp only [pairedKron_apply, doubleIndexDecode_apply, doubleIndexEncode_apply,
    Equiv.symm_apply_apply]

/-- One-based modewise index conversion `k_s = (i_s - 1) * n_s + j_s` for `pairedKron`. -/
theorem one_based_pairedKron_index {d : ℕ} {m n : Fin d → ℕ}
    (i : (k : Fin d) → Fin (m k)) (j : (k : Fin d) → Fin (n k)) (s : Fin d) :
    (doubleIndexEncode (m s) (n s) (i s, j s)).val + 1 =
      ((i s).val + 1 - 1) * n s + (j s).val + 1 := by
  rw [one_based_doubleIndexEncode]; omega

/-- Pointwise product of dummy-inserted dimension profiles equals dummy-inserted product. -/
theorem insertNth_one_mul_insertNth_one {d : ℕ} (m n : Fin d → ℕ) (p : Fin (d + 1)) :
    (fun k : Fin (d + 1) ↦
        p.insertNth (α := fun _ ↦ ℕ) 1 m k * p.insertNth (α := fun _ ↦ ℕ) 1 n k) =
      p.insertNth (α := fun _ ↦ ℕ) 1 (fun j ↦ m j * n j) := by
  funext k; refine p.succAboveCases ?_ (fun j ↦ ?_) k <;> simp

private lemma doubleDecode_congr_1 {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {x : Fin (a₁ * b₁)} {y : Fin (a₂ * b₂)} (hxy : x.val = y.val) :
    (doubleIndexDecode a₁ b₁ x).1.val = (doubleIndexDecode a₂ b₂ y).1.val := by
  subst ha hb; simp [Fin.ext hxy]

private lemma doubleDecode_congr_2 {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {x : Fin (a₁ * b₁)} {y : Fin (a₂ * b₂)} (hxy : x.val = y.val) :
    (doubleIndexDecode a₁ b₁ x).2.val = (doubleIndexDecode a₂ b₂ y).2.val := by
  subst ha hb; simp [Fin.ext hxy]

/-- Inserting a dummy mode of dimension `1` at position `p` into both factors commutes with
`pairedKron` up to `castDimTensor`. -/
theorem pairedKron_dummyModeInsertEquiv_both {d : ℕ} {m n : Fin d → ℕ} {R : Type*} [Semiring R]
    (p : Fin (d + 1)) (A : Hypermatrix m R) (B : Hypermatrix n R) :
    castDimTensor (insertNth_one_mul_insertNth_one m n p)
        (pairedKron (dummyModeInsertEquiv m p R A) (dummyModeInsertEquiv n p R B)) =
      dummyModeInsertEquiv (fun j ↦ m j * n j) p R (pairedKron A B) := by
  funext idx
  rw [castDimTensor_apply, pairedKron_apply, dummyModeInsertEquiv_apply,
    dummyModeInsertEquiv_apply, dummyModeInsertEquiv_apply, pairedKron_apply]
  congr 1
  · congr 1; funext j; ext
    refine doubleDecode_congr_1 (Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) p 1 m j)
      (Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) p 1 n j) ?_
    simp [finCongr_apply]
  · congr 1; funext j; ext
    refine doubleDecode_congr_2 (Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) p 1 m j)
      (Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) p 1 n j) ?_
    simp [finCongr_apply]

/-- Dimension identity away from the inserted dummy mode `p`. -/
theorem prod_insertNth_one_mul_eq {d : ℕ} (m : Fin d → ℕ) (n : Fin (d + 1) → ℕ)
    (p : Fin (d + 1)) (j : Fin d) :
    p.insertNth (α := fun _ ↦ ℕ) 1 m (p.succAbove j) * n (p.succAbove j) =
      m j * n (p.succAbove j) := by
  rw [Fin.insertNth_apply_succAbove]

/-- Dimension identity at the inserted dummy mode `p`. -/
theorem insertNth_one_mul_same {d : ℕ} (m : Fin d → ℕ) (n : Fin (d + 1) → ℕ)
    (p : Fin (d + 1)) : p.insertNth (α := fun _ ↦ ℕ) 1 m p * n p = n p := by
  rw [Fin.insertNth_apply_same, one_mul]

/-- Pairing a lower-order hypermatrix `A : Hypermatrix m R` (order `d`) with a higher-order
hypermatrix `B : Hypermatrix n R` (order `d + 1`) by inserting a dummy mode of dimension `1` at
position `p` via `dummyModeInsertEquiv`. -/
theorem pairedKron_insertDummy {d : ℕ} {m : Fin d → ℕ} {n : Fin (d + 1) → ℕ} {R : Type*}
    [Semiring R] (p : Fin (d + 1)) (A : Hypermatrix m R) (B : Hypermatrix n R)
    (idx : (k : Fin (d + 1)) → Fin (p.insertNth (α := fun _ ↦ ℕ) 1 m k * n k)) :
    pairedKron (dummyModeInsertEquiv m p R A) B idx =
      A (fun j ↦ (doubleIndexDecode (m j) (n (p.succAbove j))
          (finCongr (prod_insertNth_one_mul_eq m n p j) (idx (p.succAbove j)))).1) *
        B (p.insertNth (α := fun s ↦ Fin (n s))
          (finCongr (insertNth_one_mul_same m n p) (idx p))
          (fun j ↦ (doubleIndexDecode (m j) (n (p.succAbove j))
            (finCongr (prod_insertNth_one_mul_eq m n p j) (idx (p.succAbove j)))).2)) := by
  rw [pairedKron_apply, dummyModeInsertEquiv_apply]
  congr 1
  · congr 1; funext j; ext
    refine doubleDecode_congr_1 (Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) p 1 m j)
      rfl ?_
    simp [finCongr_apply]
  · congr 1; funext s
    refine p.succAboveCases ?_ (fun j ↦ ?_) s
    · ext; rw [Fin.insertNth_apply_same (α := fun s ↦ Fin (n s))]
      simp only [doubleIndexDecode_apply, finProdFinEquiv_symm_apply, Fin.modNat, finCongr_apply,
        Fin.val_cast]
      exact Nat.mod_eq_of_lt (by simpa [Fin.insertNth_apply_same] using (idx p).isLt)
    · ext; rw [Fin.insertNth_apply_succAbove (α := fun s ↦ Fin (n s))]
      refine doubleDecode_congr_2 (Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) p 1 m j)
        rfl ?_
      simp [finCongr_apply]

/-- Prefix-suffix mode bipartition `Fin k ⊕ Fin (d - k) ≃ Fin d` for `k ≤ d`. -/
def prefixEquiv {d : ℕ} (k : ℕ) (hk : k ≤ d) : Fin k ⊕ Fin (d - k) ≃ Fin d :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))

/-- Definitional expansion of `prefixEquiv`. -/
theorem prefixEquiv_def {d : ℕ} (k : ℕ) (hk : k ≤ d) :
    prefixEquiv k hk = finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk)) := by rfl

@[grind =] theorem prefixEquiv_inl {d : ℕ} (k : ℕ) (hk : k ≤ d) (i : Fin k) :
    (prefixEquiv k hk (.inl i)).val = i.val := by rfl

@[grind =] theorem prefixEquiv_inr {d : ℕ} (k : ℕ) (hk : k ≤ d) (j : Fin (d - k)) :
    (prefixEquiv k hk (.inr j)).val = k + j.val := by rfl

@[simp] theorem prefixEquiv_inl_eq {d : ℕ} (k : ℕ) (hk : k ≤ d) (i : Fin k) :
    prefixEquiv k hk (.inl i) = ⟨i.val, by omega⟩ := Fin.ext rfl

@[simp] theorem prefixEquiv_inr_eq {d : ℕ} (k : ℕ) (hk : k ≤ d) (j : Fin (d - k)) :
    prefixEquiv k hk (.inr j) = ⟨k + j.val, by omega⟩ := Fin.ext rfl

/-- Product dimension identity for `prefixEquiv k hk`. -/
theorem prod_prefixEquiv {d : ℕ} (n : Fin d → ℕ) (k : ℕ) (hk : k ≤ d) :
    (∏ i : Fin k, n (prefixEquiv k hk (.inl i))) *
        (∏ j : Fin (d - k), n (prefixEquiv k hk (.inr j))) =
      ∏ s : Fin d, n s := by
  rw [← Fintype.prod_sum_type (fun x : Fin k ⊕ Fin (d - k) ↦ n (prefixEquiv k hk x))]
  exact Fintype.prod_equiv (prefixEquiv k hk) _ n fun _ ↦ rfl

private lemma indexEncode_fin_two_val {n : Fin 2 → ℕ} (i : (j : Fin 2) → Fin (n j)) :
    (indexEncode n i).val = (i 0).val * n 1 + (i 1).val := by
  simp only [indexEncode_apply, lexMultiIndexEquiv_val, Fin.sum_univ_two]
  have hs0 : lexStride n 0 = n 1 := by rw [lexStride_zero, Fin.prod_univ_one]; rfl
  have hs1 : lexStride n 1 = 1 := lexStride_last n
  rw [hs0, hs1, mul_one]

private lemma indexEncode_fin_two_of_eq {k : ℕ} (hk : k = 2) {n : Fin k → ℕ}
    (i : (j : Fin k) → Fin (n j)) :
    (indexEncode n i).val =
      (i ⟨0, by omega⟩).val * n ⟨1, by omega⟩ + (i ⟨1, by omega⟩).val := by
  subst hk; exact indexEncode_fin_two_val i

private lemma fin_val_congr {d : ℕ} {n : Fin d → ℕ} (idx : (t : Fin d) → Fin (n t))
    {a b : Fin d} (h : a = b) : (idx a).val = (idx b).val := by
  subst h; rfl

/-- Counterexamples showing that prefix matricization does not commute with `pairedKron` in
general (`d = 2, k = 0` and `d = 3, k = 1`). -/
theorem erratum_pkd_3_2_7_counterexample :
    (let m : Fin 2 → ℕ := ![2, 2]
     let n : Fin 2 → ℕ := ![2, 2]
     let A : Hypermatrix m ℝ :=
       fun idx ↦ (![![(1 : ℝ), 2], ![3, 4]] : Fin 2 → Fin 2 → ℝ) (idx 0) (idx 1)
     let B : Hypermatrix n ℝ :=
       fun idx ↦ (![![(1 : ℝ), 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) (idx 0) (idx 1)
     let C := pairedKron A B
     Matrix.reindex (finCongr Finset.prod_mul_distrib) (finCongr Finset.prod_mul_distrib)
         (matricize (prefixEquiv 0 (by decide)) C) ≠
       kroneckerReindex (matricize (prefixEquiv 0 (by decide)) A)
         (matricize (prefixEquiv 0 (by decide)) B)) ∧
    (let m : Fin 3 → ℕ := ![2, 2, 2]
     let n : Fin 3 → ℕ := ![2, 2, 2]
     let A : Hypermatrix m ℝ := fun idx ↦ if idx = idx3 0 0 1 then 1 else 0
     let B : Hypermatrix n ℝ := fun idx ↦ if idx = idx3 0 0 0 then 1 else 0
     let C := pairedKron A B
     Matrix.reindex (finCongr Finset.prod_mul_distrib) (finCongr Finset.prod_mul_distrib)
         (matricize (prefixEquiv 1 (by decide)) C) ≠
       kroneckerReindex (matricize (prefixEquiv 1 (by decide)) A)
         (matricize (prefixEquiv 1 (by decide)) B)) := by
  constructor
  · intro m n A B C heq
    have h4 := congrFun (congrFun heq ⟨0, by decide⟩)
      (finProdFinEquiv (⟨1, by decide⟩, ⟨0, by decide⟩))
    have hL : Matrix.reindex (finCongr Finset.prod_mul_distrib) (finCongr Finset.prod_mul_distrib)
        (matricize (prefixEquiv 0 (by decide)) C) ⟨0, by decide⟩
        (finProdFinEquiv (⟨1, by decide⟩, ⟨0, by decide⟩)) = 0 := by
      let idxC : (t : Fin 2) → Fin (m t * n t) := fun t ↦
        match t with | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩
      have hc := matricize_apply_split (prefixEquiv 0 (by decide)) C idxC
      have hrow : indexEncode _ (fun i ↦ idxC (prefixEquiv 0 (by decide) (.inl i))) =
          (finCongr Finset.prod_mul_distrib).symm ⟨0, by decide⟩ := by
        ext; simp [finCongr_symm]
      have hcol : indexEncode _ (fun j ↦ idxC (prefixEquiv 0 (by decide) (.inr j))) =
          (finCongr Finset.prod_mul_distrib).symm
            (finProdFinEquiv (⟨1, by decide⟩, ⟨0, by decide⟩)) := by
        ext; rw [indexEncode_fin_two_val]; rfl
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, ← hrow, ← hcol, hc]
      simp only [C, pairedKron_apply, idxC, A, B, doubleIndexDecode_apply,
        finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat, n]
      change (1 : ℝ) * 0 = 0; norm_num
    have hR : kroneckerReindex (matricize (prefixEquiv 0 (by decide)) A)
        (matricize (prefixEquiv 0 (by decide)) B) ⟨0, by decide⟩
        (finProdFinEquiv (⟨1, by decide⟩, ⟨0, by decide⟩)) = 2 := by
      have h0 : (⟨0, by decide⟩ : Fin ((∏ i : Fin 0, m (prefixEquiv 0 (by decide) (.inl i))) *
          (∏ i : Fin 0, n (prefixEquiv 0 (by decide) (.inl i))))) =
          finProdFinEquiv (⟨0, by decide⟩, ⟨0, by decide⟩) := by
        ext; simp [finProdFinEquiv_apply_val]
      rw [h0, kroneckerReindex_apply_finProdFinEquiv]
      let idxA : (t : Fin 2) → Fin (m t) := fun t ↦
        match t with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩
      let idxB : (t : Fin 2) → Fin (n t) := fun t ↦
        match t with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩
      have hmA := matricize_apply_split (prefixEquiv 0 (by decide)) A idxA
      have hmB := matricize_apply_split (prefixEquiv 0 (by decide)) B idxB
      have hAr : indexEncode _ (fun i ↦ idxA (prefixEquiv 0 (by decide) (.inl i))) =
          ⟨0, by decide⟩ := by ext; simp
      have hAc : indexEncode _ (fun j ↦ idxA (prefixEquiv 0 (by decide) (.inr j))) =
          ⟨1, by decide⟩ := by ext; rw [indexEncode_fin_two_val]; rfl
      have hBr : indexEncode _ (fun i ↦ idxB (prefixEquiv 0 (by decide) (.inl i))) =
          ⟨0, by decide⟩ := by ext; simp
      have hBc : indexEncode _ (fun j ↦ idxB (prefixEquiv 0 (by decide) (.inr j))) =
          ⟨0, by decide⟩ := by ext; rw [indexEncode_fin_two_val]; rfl
      rw [hAr, hAc] at hmA; rw [hBr, hBc] at hmB; rw [hmA, hmB]
      simp only [A, B, idxA, idxB]
      change (2 : ℝ) * 1 = 2; norm_num
    rw [hL, hR] at h4; norm_num at h4
  · intro m n A B C heq
    have h4 := congrFun (congrFun heq ⟨0, by decide⟩)
      (finProdFinEquiv (⟨1, by decide⟩, ⟨0, by decide⟩))
    have hL : Matrix.reindex (finCongr Finset.prod_mul_distrib) (finCongr Finset.prod_mul_distrib)
        (matricize (prefixEquiv 1 (by decide)) C) ⟨0, by decide⟩
        (finProdFinEquiv (⟨1, by decide⟩, ⟨0, by decide⟩)) = 0 := by
      let idxC : (t : Fin 3) → Fin (m t * n t) := fun t ↦
        match t with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩
      have hc := matricize_apply_split (prefixEquiv 1 (by decide)) C idxC
      have hp0 : ∀ hk, prefixEquiv 1 hk (.inl 0) = (0 : Fin 3) := fun _ ↦ rfl
      have hp1 : ∀ hk, prefixEquiv 1 hk (.inr 0) = (1 : Fin 3) := fun _ ↦ rfl
      have hp2 : ∀ hk, prefixEquiv 1 hk (.inr 1) = (2 : Fin 3) := fun _ ↦ rfl
      have hrow : indexEncode _ (fun i ↦ idxC (prefixEquiv 1 (by decide) (.inl i))) =
          (finCongr Finset.prod_mul_distrib).symm ⟨0, by decide⟩ := by
        ext; simp only [indexEncode_apply, lexMultiIndexEquiv_val, Fin.sum_univ_one]
        rw [hp0]; simp [idxC]
      have hcol : indexEncode _ (fun j ↦ idxC (prefixEquiv 1 (by decide) (.inr j))) =
          (finCongr Finset.prod_mul_distrib).symm
            (finProdFinEquiv (⟨1, by decide⟩, ⟨0, by decide⟩)) := by
        ext; rw [indexEncode_fin_two_val, hp1, hp2]; rfl
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, ← hrow, ← hcol, hc]
      by_cases hA : (fun k ↦ (idxC k).divNat) = idx3 0 0 1
      · have h2 := congrArg Fin.val (congrFun hA 2); simp [idxC, Fin.divNat, n] at h2
      · simp only [C, pairedKron_apply, A, doubleIndexDecode_apply]
        rw [ite_eq_right]; · simp
        · exact hA
    have hR : kroneckerReindex (matricize (prefixEquiv 1 (by decide)) A)
        (matricize (prefixEquiv 1 (by decide)) B) ⟨0, by decide⟩
        (finProdFinEquiv (⟨1, by decide⟩, ⟨0, by decide⟩)) = 1 := by
      have h0 : (⟨0, by decide⟩ : Fin ((∏ i : Fin 1, m (prefixEquiv 1 (by decide) (.inl i))) *
          (∏ i : Fin 1, n (prefixEquiv 1 (by decide) (.inl i))))) =
          finProdFinEquiv (⟨0, by decide⟩, ⟨0, by decide⟩) := by
        ext; simp [finProdFinEquiv_apply_val]
      rw [h0, kroneckerReindex_apply_finProdFinEquiv]
      let idxA : (t : Fin 3) → Fin (m t) := idx3 (n₀ := 2) (n₁ := 2) (n₂ := 2) 0 0 1
      let idxB : (t : Fin 3) → Fin (n t) := idx3 (n₀ := 2) (n₁ := 2) (n₂ := 2) 0 0 0
      have hmA := matricize_apply_split (prefixEquiv 1 (by decide)) A idxA
      have hmB := matricize_apply_split (prefixEquiv 1 (by decide)) B idxB
      have hp0 : ∀ hk, prefixEquiv 1 hk (.inl 0) = (0 : Fin 3) := fun _ ↦ rfl
      have hp1 : ∀ hk, prefixEquiv 1 hk (.inr 0) = (1 : Fin 3) := fun _ ↦ rfl
      have hp2 : ∀ hk, prefixEquiv 1 hk (.inr 1) = (2 : Fin 3) := fun _ ↦ rfl
      have hAr : indexEncode _ (fun i ↦ idxA (prefixEquiv 1 (by decide) (.inl i))) =
          ⟨0, by decide⟩ := by
        ext; simp only [indexEncode_apply, lexMultiIndexEquiv_val, Fin.sum_univ_one]
        rw [hp0]; simp [idxA]
      have hAc : indexEncode _ (fun j ↦ idxA (prefixEquiv 1 (by decide) (.inr j))) =
          ⟨1, by decide⟩ := by ext; rw [indexEncode_fin_two_val, hp1, hp2]; simp [idxA]
      have hBr : indexEncode _ (fun i ↦ idxB (prefixEquiv 1 (by decide) (.inl i))) =
          ⟨0, by decide⟩ := by
        ext; simp only [indexEncode_apply, lexMultiIndexEquiv_val, Fin.sum_univ_one]
        rw [hp0]; simp [idxB]
      have hBc : indexEncode _ (fun j ↦ idxB (prefixEquiv 1 (by decide) (.inr j))) =
          ⟨0, by decide⟩ := by ext; rw [indexEncode_fin_two_val, hp1, hp2]; simp [idxB]
      rw [hAr, hAc] at hmA; rw [hBr, hBc] at hmB; rw [hmA, hmB]; simp [A, B, idxA, idxB]
    rw [hL, hR] at h4; norm_num at h4

private def idx2 {n : Fin 2 → ℕ} (a : Fin (n 0)) (b : Fin (n 1)) : (k : Fin 2) → Fin (n k)
  | 0 => a
  | 1 => b

private lemma prod_prefix_one_inl (f : Fin 2 → ℕ) :
    (∏ i : Fin 1, f (prefixEquiv 1 (by decide) (.inl i))) = f 0 := by
  rw [Fin.prod_univ_one]; exact congrArg f (Fin.ext rfl)

private lemma prod_prefix_one_inr (f : Fin 2 → ℕ) :
    (∏ j : Fin 1, f (prefixEquiv 1 (by decide) (.inr j))) = f 1 := by
  rw [Fin.prod_univ_one]; exact congrArg f (Fin.ext rfl)

private lemma matricize_prefix_fin_two {n : Fin 2 → ℕ} {R : Type*} [Semiring R]
    (A : Hypermatrix n R) (r : Fin (n 0)) (c : Fin (n 1)) :
    matricize (prefixEquiv 1 (by decide)) A
        (finCongr (prod_prefix_one_inl n).symm r)
        (finCongr (prod_prefix_one_inr n).symm c) =
      A (idx2 r c) := by
  have h := matricize_apply_split (prefixEquiv 1 (by decide)) A (idx2 r c)
  have hs : ∀ f : Fin 1 → ℕ, lexStride f 0 = 1 := fun _ ↦ by rw [lexStride_zero]; rfl
  have hr : indexEncode _ (fun i ↦ idx2 r c (prefixEquiv 1 (by decide) (.inl i))) =
      finCongr (prod_prefix_one_inl n).symm r := by
    ext; simp only [indexEncode_apply, lexMultiIndexEquiv_val, Fin.sum_univ_one, finCongr_apply,
      Fin.val_cast]
    rw [hs, mul_one]; exact congrArg (fun k ↦ (idx2 r c k).val) (Fin.ext rfl)
  have hc : indexEncode _ (fun j ↦ idx2 r c (prefixEquiv 1 (by decide) (.inr j))) =
      finCongr (prod_prefix_one_inr n).symm c := by
    ext; simp only [indexEncode_apply, lexMultiIndexEquiv_val, finCongr_apply, Fin.val_cast]
    change ∑ s : Fin 1, _ = _
    rw [Fin.sum_univ_one, hs, mul_one]; exact congrArg (fun k ↦ (idx2 r c k).val) (Fin.ext rfl)
  rwa [hr, hc] at h

/-- For order `d = 2` and prefix split `k = 1`, `C = pairedKron A B` holds if and only if
their `(1 × 1)`-matricizations satisfy `M(C) = M(A) ⊗ₗ M(B)`. -/
theorem pairedKron_eq_iff_two_mode {m n : Fin 2 → ℕ} {R : Type*} [Semiring R]
    (A : Hypermatrix m R) (B : Hypermatrix n R) (C : Hypermatrix (fun k ↦ m k * n k) R) :
    C = pairedKron A B ↔
      Matrix.reindex (finCongr Finset.prod_mul_distrib) (finCongr Finset.prod_mul_distrib)
          (matricize (prefixEquiv 1 (by decide)) C) =
        kroneckerReindex (matricize (prefixEquiv 1 (by decide)) A)
          (matricize (prefixEquiv 1 (by decide)) B) := by
  have heq : ∀ (C' : Hypermatrix (fun k ↦ m k * n k) R)
      (rA : Fin (m 0)) (rB : Fin (n 0)) (cA : Fin (m 1)) (cB : Fin (n 1)),
      Matrix.reindex (finCongr Finset.prod_mul_distrib) (finCongr Finset.prod_mul_distrib)
          (matricize (prefixEquiv 1 (by decide)) C')
          (finProdFinEquiv (finCongr (prod_prefix_one_inl m).symm rA,
            finCongr (prod_prefix_one_inl n).symm rB))
          (finProdFinEquiv (finCongr (prod_prefix_one_inr m).symm cA,
            finCongr (prod_prefix_one_inr n).symm cB)) =
        C' (idx2 (doubleIndexEncode (m 0) (n 0) (rA, rB))
          (doubleIndexEncode (m 1) (n 1) (cA, cB))) := by
    intro C' rA rB cA cB
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    have hr : (finCongr Finset.prod_mul_distrib).symm
        (finProdFinEquiv (finCongr (prod_prefix_one_inl m).symm rA,
          finCongr (prod_prefix_one_inl n).symm rB)) =
        finCongr (prod_prefix_one_inl (fun k ↦ m k * n k)).symm
          (doubleIndexEncode (m 0) (n 0) (rA, rB)) := by
      ext; simp only [finCongr_symm, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val,
        doubleIndexEncode_apply]
      rw [prod_prefix_one_inl]
    have hc : (finCongr Finset.prod_mul_distrib).symm
        (finProdFinEquiv (finCongr (prod_prefix_one_inr m).symm cA,
          finCongr (prod_prefix_one_inr n).symm cB)) =
        finCongr (prod_prefix_one_inr (fun k ↦ m k * n k)).symm
          (doubleIndexEncode (m 1) (n 1) (cA, cB)) := by
      ext; simp only [finCongr_symm, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val,
        doubleIndexEncode_apply]
      rw [prod_prefix_one_inr]
    rw [hr, hc, matricize_prefix_fin_two]
  have hRHS : Matrix.reindex (finCongr Finset.prod_mul_distrib)
      (finCongr Finset.prod_mul_distrib) (matricize (prefixEquiv 1 (by decide)) (pairedKron A B)) =
      kroneckerReindex (matricize (prefixEquiv 1 (by decide)) A)
        (matricize (prefixEquiv 1 (by decide)) B) := by
    ext row col
    obtain ⟨⟨rA', rB'⟩, rfl⟩ := finProdFinEquiv.surjective row
    obtain ⟨⟨cA', cB'⟩, rfl⟩ := finProdFinEquiv.surjective col
    obtain ⟨rA, rfl⟩ := (finCongr (prod_prefix_one_inl m).symm).surjective rA'
    obtain ⟨rB, rfl⟩ := (finCongr (prod_prefix_one_inl n).symm).surjective rB'
    obtain ⟨cA, rfl⟩ := (finCongr (prod_prefix_one_inr m).symm).surjective cA'
    obtain ⟨cB, rfl⟩ := (finCongr (prod_prefix_one_inr n).symm).surjective cB'
    rw [heq, kroneckerReindex_apply_finProdFinEquiv, matricize_prefix_fin_two,
      matricize_prefix_fin_two, pairedKron_apply]
    congr 1
    · congr 1; funext k; fin_cases k <;>
        simp [idx2, doubleIndexDecode_apply, doubleIndexEncode_apply]
    · congr 1; funext k; fin_cases k <;>
        simp [idx2, doubleIndexDecode_apply, doubleIndexEncode_apply]
  rw [← hRHS]
  constructor
  · rintro rfl; rfl
  · intro h
    have hm := (Matrix.reindex (finCongr Finset.prod_mul_distrib)
      (finCongr Finset.prod_mul_distrib)).injective h
    rw [matricize_def] at hm; exact (lexMatricizeEquiv _ _ R).injective hm

end PairedAndErratum

end Papers.arxiv_2509_22373
