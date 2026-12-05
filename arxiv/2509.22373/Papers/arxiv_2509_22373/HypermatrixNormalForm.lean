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

public import Papers.arxiv_2509_22373.HypermatrixKronecker

/-!
# Hypermatrix Normal Forms and Outer/Partition Solvability Reductions

Formalization of Sections 7.1 and 7.2 of Daizhan Cheng, *Universal Solution to Kronecker Product
Decomposition* (`arXiv:2509.22373v1`), covering:

1. **Outer and partition-based KPD solvability**: equivalences reducing outer KPD to 2-factor
   hypervector decomposability (`isOuterKPD_iff_vecDecomp`) and partition-based KPD to matrix
   Kronecker decomposability (`isPartitionKPD_iff_matrixKPD`).
2. **Matrix expression of paired Kronecker products and universal normal form**: cubic normal
   form vectorization (`vectorForm_cubicNormalForm`) and block-Kronecker formula
   (`cubicNormalForm_pairedKron`), general bipartite permutation factorization
   `W_L (A ⊗ B) W_Rᵀ` (`matricize_pairedKron_eq_perm`, `pairedKron_eq_iff_prefix_perm`), the
   universal normal form `halfSplitRows d` with `V(A) = V_r(A)` for all orders `d`
   (`vectorForm_universalNormalForm`), and specialization to order `d = 4`
   (`universalNormalForm_fin_four_apply`, `universalNormalForm_pairedKron_fin_four`).

## Source correspondence

Corresponds to `kronpd-v1.tex`, Sections 7.1 and 7.2
(`arXiv:2509.22373v1`):
* `\label{pkd.4.1.2}`–`\label{pkd.4.1.3}`: `IsOuterKPD`, `isOuterKPD_iff_vecDecomp`,
  `IsPartitionKPD`, `isPartitionKPD_iff_matrixKPD`.
* `\label{pkd.4.2.1}`, `\label{kd.4.2.2}`–`\label{kd.4.2.3}`: `prod_dims_three`,
  `vectorForm_cubicNormalForm`, `cubicNormalForm_pairedKron`.
* `\label{pkd.4.2.2}`, `\label{kd.4.2.9}`–`\label{kd.4.2.11}`: `splitEquiv`, `interleavePerm`,
  `matricize_pairedKron_eq_perm`, `pairedKron_eq_iff_prefix_perm`.
* `\label{kd.4.2.12}`, `\label{kd.4.2.13}`–`\label{kd.4.2.15}`:
  `halfSplitRows`, `universalBipartition`, `universalNormalForm`, `vectorForm_universalNormalForm`,
  `idx4`, `slice4`, `universalNormalForm_fin_four_apply`,
  `vectorForm_universalNormalForm_fin_four`, `universalNormalForm_pairedKron_fin_four`.

## Formalization Notes

* In `\label{kd.4.2.9}`–`\label{kd.4.2.10}`, `σ, μ` are written as the inverse un-shuffling maps
  (`a ↦ 2a`, `s + a ↦ 2a + 1`), whereas `permMatrix dims σ` orders modes by `dims ∘ σ` and
  requires `interleavePerm` (`2a ↦ a`, `2a + 1 ↦ s + a`).
* In `\label{ekd.4.2.3}`, `\label{kd.4.2.13}` displays `(mnc) × e` stacked `c × e` slices
  rather than the `(mn) × (ce)` matrix of `\label{kd.4.2.12}`, and `\label{kd.4.2.15}` groups
  blocks by `((r, s), (r', s'))` rather than `((r, r'), (s, s'))`;
  `universalNormalForm_pairedKron_fin_four` states the exact block-slice relation.
-/

public section

namespace Papers.arxiv_2509_22373

open Matrix

/-! ### 1. Solvability of Outer and Partition-Based KPD -/

section OuterAndPartitionSolvability

/-- A hypermatrix `A : Hypermatrix (appendDims m n) R` is outer Kronecker product decomposable
if `A = outerKron B C` for some `B : Hypermatrix m R` and `C : Hypermatrix n R`. -/
def IsOuterKPD {r s : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ} {R : Type*} [Mul R]
    (A : Hypermatrix (appendDims m n) R) : Prop :=
  ∃ (B : Hypermatrix m R) (C : Hypermatrix n R), A = outerKron B C

theorem isOuterKPD_def {r s : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ} {R : Type*} [Mul R]
    (A : Hypermatrix (appendDims m n) R) :
    IsOuterKPD A = (∃ (B : Hypermatrix m R) (C : Hypermatrix n R), A = outerKron B C) := by rfl

@[grind =] theorem isOuterKPD_iff {r s : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ} {R : Type*} [Mul R]
    {A : Hypermatrix (appendDims m n) R} :
    IsOuterKPD A ↔ ∃ (B : Hypermatrix m R) (C : Hypermatrix n R), A = outerKron B C := by rfl

/-- Outer KPD equivalence: a hypermatrix of concatenated dimensions `appendDims m n` is outer
Kronecker decomposable if and only if its vector form is a 2-factor hypervector of dimensions
`![∏ i, m i, ∏ j, n j]`. -/
theorem isOuterKPD_iff_vecDecomp {r s : ℕ} {m : Fin r → ℕ} {n : Fin s → ℕ} {R : Type*}
    [CommSemiring R] (A : Hypermatrix (appendDims m n) R) :
    IsOuterKPD A ↔
      IsHypervector (n := ![∏ i, m i, ∏ j, n j])
        (vectorForm A ∘ finCongr ((Fin.prod_univ_two ![∏ i, m i, ∏ j, n j]).trans
          (prod_appendDims m n).symm)) := by
  let hdim : (∏ k : Fin 2, (![∏ i, m i, ∏ j, n j] : Fin 2 → ℕ) k) = ∏ t, appendDims m n t :=
    (Fin.prod_univ_two _).trans (prod_appendDims m n).symm
  rw [isOuterKPD_iff, isHypervector_iff]
  constructor
  · rintro ⟨B, C, rfl⟩
    refine ⟨fun k ↦ match k with | 0 => vectorForm B | 1 => vectorForm C, funext fun k ↦ ?_⟩
    rw [Function.comp_apply, vectorForm_outerKron, Function.comp_apply,
      iteratedSemiTensorVec_fin_two]
    congr 1
  · rintro ⟨x, hx⟩
    let B : Hypermatrix m R := (lexVecEquiv m R).symm (x 0)
    let C : Hypermatrix n R := (lexVecEquiv n R).symm (x 1)
    refine ⟨B, C, ?_⟩
    have hvB : vectorForm B = x 0 := by
      rw [vectorForm_def]; exact (lexVecEquiv m R).apply_symm_apply _
    have hvC : vectorForm C = x 1 := by
      rw [vectorForm_def]; exact (lexVecEquiv n R).apply_symm_apply _
    have hv : vectorForm A = vectorForm (outerKron B C) := by
      funext k
      have hk := congrFun hx (finCongr hdim.symm k)
      rw [Function.comp_apply, finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_refl] at hk
      change vectorForm A (id k) = vectorForm (outerKron B C) k
      rw [hk, vectorForm_outerKron, Function.comp_apply, iteratedSemiTensorVec_fin_two, hvB, hvC]
      congr 1
    rw [vectorForm_def] at hv; exact (lexVecEquiv (appendDims m n) R).injective hv

/-- A hypermatrix `A : Hypermatrix q R` with `q k = u k * v k` is partition-based Kronecker
decomposable along a bipartition `e : Fin a ⊕ Fin b ≃ Fin d` if its `e`-matricization equals
`formKron e e B C` for some `B : Hypermatrix u R` and `C : Hypermatrix v R`. -/
def IsPartitionKPD {d a b : ℕ} {q u v : Fin d → ℕ} {R : Type*} [Semiring R]
    (hq : ∀ k, q k = u k * v k) (e : Fin a ⊕ Fin b ≃ Fin d) (A : Hypermatrix q R) : Prop :=
  ∃ (B : Hypermatrix u R) (C : Hypermatrix v R),
    Matrix.reindex
        (finCongr (by simp_rw [hq, Finset.prod_mul_distrib]))
        (finCongr (by simp_rw [hq, Finset.prod_mul_distrib]))
        (matricize e A) =
      formKron e e B C

theorem isPartitionKPD_def {d a b : ℕ} {q u v : Fin d → ℕ} {R : Type*} [Semiring R]
    (hq : ∀ k, q k = u k * v k) (e : Fin a ⊕ Fin b ≃ Fin d) (A : Hypermatrix q R) :
    IsPartitionKPD hq e A =
      (∃ (B : Hypermatrix u R) (C : Hypermatrix v R),
        Matrix.reindex
            (finCongr (by simp_rw [hq, Finset.prod_mul_distrib]))
            (finCongr (by simp_rw [hq, Finset.prod_mul_distrib]))
            (matricize e A) =
          formKron e e B C) := by rfl

@[grind =] theorem isPartitionKPD_iff {d a b : ℕ} {q u v : Fin d → ℕ} {R : Type*} [Semiring R]
    (hq : ∀ k, q k = u k * v k) (e : Fin a ⊕ Fin b ≃ Fin d) (A : Hypermatrix q R) :
    IsPartitionKPD hq e A ↔
      ∃ (B : Hypermatrix u R) (C : Hypermatrix v R),
        Matrix.reindex
            (finCongr (by simp_rw [hq, Finset.prod_mul_distrib]))
            (finCongr (by simp_rw [hq, Finset.prod_mul_distrib]))
            (matricize e A) =
          formKron e e B C := by rfl

/-- Partition-based KPD equivalence: `A` is partition-KPD along `e` if and only if `matricize e A`
factors as `kroneckerReindex B₀ C₀` with factor matrix dimensions `(∏ u_i × ∏ u_j)` and
`(∏ v_i × ∏ v_j)`. -/
theorem isPartitionKPD_iff_matrixKPD {d a b : ℕ} {q u v : Fin d → ℕ} {R : Type*} [Semiring R]
    (hq : ∀ k, q k = u k * v k) (e : Fin a ⊕ Fin b ≃ Fin d) (A : Hypermatrix q R) :
    IsPartitionKPD hq e A ↔
      ∃ (B₀ : Matrix (Fin (∏ i : Fin a, u (e (.inl i))))
          (Fin (∏ j : Fin b, u (e (.inr j)))) R)
        (C₀ : Matrix (Fin (∏ i : Fin a, v (e (.inl i))))
          (Fin (∏ j : Fin b, v (e (.inr j)))) R),
        Matrix.reindex
            (finCongr (by simp_rw [hq, Finset.prod_mul_distrib]))
            (finCongr (by simp_rw [hq, Finset.prod_mul_distrib]))
            (matricize e A) =
          kroneckerReindex B₀ C₀ := by
  rw [isPartitionKPD_iff]
  constructor
  · rintro ⟨B, C, h⟩; rw [formKron_def] at h; exact ⟨matricize e B, matricize e C, h⟩
  · rintro ⟨B₀, C₀, h⟩
    refine ⟨(lexMatricizeEquiv u e R).symm B₀, (lexMatricizeEquiv v e R).symm C₀, ?_⟩
    simpa only [formKron_def, matricize_def, LinearEquiv.apply_symm_apply] using h

end OuterAndPartitionSolvability

/-! ### 2. Matrix Expressions of Paired Kronecker Products and Universal Normal Form -/

section MatrixExpressionAndUniversalNormalForm

private lemma lexStride_prefixEquiv_inl {d k : ℕ} (hk : k ≤ d) (n : Fin d → ℕ) (i : Fin k) :
    lexStride n (prefixEquiv k hk (.inl i)) =
      lexStride (fun i' : Fin k ↦ n (prefixEquiv k hk (.inl i'))) i *
        (∏ j : Fin (d - k), n (prefixEquiv k hk (.inr j))) := by
  rw [lexStride_def, lexStride_def, Finset.prod_filter, Finset.prod_filter,
    ← (prefixEquiv k hk).prod_comp, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i' _ ↦ ?_
    simp only [Fin.lt_def, prefixEquiv_inl]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hlt : prefixEquiv k hk (.inl i) < prefixEquiv k hk (.inr j) := by
      simp only [Fin.lt_def, prefixEquiv_inl, prefixEquiv_inr]; omega
    simp only [hlt, ↓reduceIte]

private lemma lexStride_prefixEquiv_inr {d k : ℕ} (hk : k ≤ d) (n : Fin d → ℕ)
    (j : Fin (d - k)) :
    lexStride n (prefixEquiv k hk (.inr j)) =
      lexStride (fun j' : Fin (d - k) ↦ n (prefixEquiv k hk (.inr j'))) j := by
  rw [lexStride_def, lexStride_def, Finset.prod_filter, Finset.prod_filter,
    ← (prefixEquiv k hk).prod_comp, Fintype.prod_sum_type]
  have hl : (∏ i : Fin k, if prefixEquiv k hk (.inr j) < prefixEquiv k hk (.inl i) then
      n (prefixEquiv k hk (.inl i)) else 1) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      have hnot : ¬ prefixEquiv k hk (.inr j) < prefixEquiv k hk (.inl i) := by
        simp only [Fin.lt_def, prefixEquiv_inr, prefixEquiv_inl]; omega
      simp only [hnot, ↓reduceIte]
  rw [hl, one_mul]
  refine Finset.prod_congr rfl fun j' _ ↦ ?_
  have hlt : prefixEquiv k hk (.inr j) < prefixEquiv k hk (.inr j') ↔ j < j' := by
    simp only [Fin.lt_def, prefixEquiv_inr, Nat.add_lt_add_iff_left]
  simp only [hlt]

/-- General vector-form identity `V(A) = V_r(matricize (prefixEquiv k hk) A)` for any prefix
cut `0 ≤ k ≤ d`. -/
theorem vectorForm_matricize_prefixEquiv {d k : ℕ} (hk : k ≤ d) {n : Fin d → ℕ} {R : Type*}
    [Semiring R] (A : Hypermatrix n R) :
    vectorForm A =
      lexRowMatrixEquiv
          (∏ i : Fin k, n (prefixEquiv k hk (.inl i)))
          (∏ j : Fin (d - k), n (prefixEquiv k hk (.inr j))) R
          (matricize (prefixEquiv k hk) A) ∘
        finCongr (prod_prefixEquiv n k hk).symm := by
  funext t; obtain ⟨idx, rfl⟩ := (indexEncode n).surjective t
  have henc : finCongr (prod_prefixEquiv n k hk).symm (indexEncode n idx) =
      finProdFinEquiv
        (indexEncode _ (fun i ↦ idx (prefixEquiv k hk (.inl i))),
         indexEncode _ (fun j ↦ idx (prefixEquiv k hk (.inr j)))) := by
    ext
    simp only [finCongr_apply, Fin.val_cast, indexEncode_apply, lexMultiIndexEquiv_val,
      finProdFinEquiv_apply_val]
    rw [← (prefixEquiv k hk).sum_comp, Fintype.sum_sum_type, add_comm, Finset.mul_sum]
    rw [show (∑ i : Fin k, (idx (prefixEquiv k hk (.inl i))).val *
        lexStride n (prefixEquiv k hk (.inl i))) =
        ∑ i : Fin k, (idx (prefixEquiv k hk (.inl i))).val *
          lexStride (fun i' ↦ n (prefixEquiv k hk (.inl i'))) i *
          (∏ j : Fin (d - k), n (prefixEquiv k hk (.inr j))) from
      Finset.sum_congr rfl fun i _ ↦ by rw [lexStride_prefixEquiv_inl, mul_assoc]]
    rw [show (∑ j : Fin (d - k), (idx (prefixEquiv k hk (.inr j))).val *
        lexStride n (prefixEquiv k hk (.inr j))) =
        ∑ j : Fin (d - k), (idx (prefixEquiv k hk (.inr j))).val *
          lexStride (fun j' ↦ n (prefixEquiv k hk (.inr j'))) j from
      Finset.sum_congr rfl fun j _ ↦ by rw [lexStride_prefixEquiv_inr]]
    simp_rw [mul_comm (∏ j : Fin (d - k), n (prefixEquiv k hk (.inr j)))]
  rw [Function.comp_apply, henc, lexRowMatrixEquiv_finProdFinEquiv, matricize_apply_split,
    vectorForm_indexEncode]

/-- Product of dimensions of a 3-mode hypermatrix `![s, m, n]`. -/
theorem prod_dims_three (s m n : ℕ) :
    (∏ t : Fin 3, (![s, m, n] : Fin 3 → ℕ) t) = (s * m) * n := by
  rw [Fin.prod_univ_three]; rfl

/-- Vector form of a cubic hypermatrix equals the row-stacking vectorization `V_r` of its cubic
normal form. -/
theorem vectorForm_cubicNormalForm {s m n : ℕ} {R : Type*} [Semiring R]
    (A : Hypermatrix ![s, m, n] R) :
    vectorForm A =
      lexRowMatrixEquiv (s * m) n R (cubicNormalForm A) ∘ finCongr (prod_dims_three s m n) := by
  funext t; obtain ⟨idx, rfl⟩ := (indexEncode ![s, m, n]).surjective t
  have hidx : idx = idx3 (idx 0) (idx 1) (idx 2) := by
    funext a; rw [idx3_def]; fin_cases a <;> rfl
  have henc : finCongr (prod_dims_three s m n) (indexEncode ![s, m, n] idx) =
      finProdFinEquiv (m := s * m) (n := n)
        (finProdFinEquiv (m := s) (n := m) (idx 0, idx 1), idx 2) := by
    ext
    simp only [finCongr_apply, Fin.val_cast, indexEncode_apply, lexMultiIndexEquiv_val,
      Fin.sum_univ_three, finProdFinEquiv_apply_val]
    have hs0 : lexStride (![s, m, n] : Fin 3 → ℕ) 0 = m * n := by
      rw [lexStride_zero, Fin.prod_univ_two]; rfl
    have hs1 : lexStride (![s, m, n] : Fin 3 → ℕ) 1 = n := by
      change lexStride (![s, m, n] : Fin 3 → ℕ) (Fin.succ 0) = n
      rw [lexStride_succ, lexStride_zero, Fin.prod_univ_one]; rfl
    have hs2 : lexStride (![s, m, n] : Fin 3 → ℕ) 2 = 1 := lexStride_last _
    rw [hs0, hs1, hs2]; dsimp; ring
  rw [Function.comp_apply, henc]
  have hlr := lexRowMatrixEquiv_finProdFinEquiv (s * m) n (R := R) (cubicNormalForm A)
    (finProdFinEquiv (m := s) (n := m) (idx 0, idx 1)) (idx 2)
  have hca := cubicNormalForm_apply A (idx 0) (idx 1) (idx 2)
  change vectorForm A (indexEncode ![s, m, n] idx) =
    lexRowMatrixEquiv (s * m) n R (cubicNormalForm A)
      (finProdFinEquiv (m := s * m) (n := n)
        (finProdFinEquiv (m := s) (n := m) (idx 0, idx 1), idx 2))
  rw [hlr, hca, vectorForm_indexEncode]
  exact congrArg A hidx

/-- Block-Kronecker matrix expression of the cubic normal form of `pairedKron A B`. -/
theorem cubicNormalForm_pairedKron {s m n t u v : ℕ} {R : Type*} [Semiring R]
    (A : Hypermatrix ![s, m, n] R) (B : Hypermatrix ![t, u, v] R)
    (k : Fin s) (r : Fin t) (i : Fin m) (p : Fin u) (j : Fin n) (q : Fin v) :
    cubicNormalForm
        (castDimTensor
          (funext fun a : Fin 3 ↦ by fin_cases a <;> rfl :
            (fun a : Fin 3 ↦ ![s, m, n] a * ![t, u, v] a) = ![s * t, m * u, n * v])
          (pairedKron A B))
        (finProdFinEquiv (finProdFinEquiv (k, r), finProdFinEquiv (i, p)))
        (finProdFinEquiv (j, q)) =
      kroneckerReindex (cubicSlice A k) (cubicSlice B r)
        (finProdFinEquiv (i, p)) (finProdFinEquiv (j, q)) := by
  rw [cubicNormalForm_apply, castDimTensor_apply, pairedKron_apply,
    kroneckerReindex_apply_finProdFinEquiv, cubicSlice_apply, cubicSlice_apply]
  congr 1
  · congr 1; funext a; rw [idx3_def, idx3_def]
    fin_cases a <;>
      (simp only [doubleIndexDecode_def]
       exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _))
  · congr 1; funext a; rw [idx3_def, idx3_def]
    fin_cases a <;>
      (simp only [doubleIndexDecode_def]
       exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply _))

/-- Bipartition equivalence `Fin s ⊕ Fin t ≃ Fin d` from an additive split `s + t = d`. -/
def splitEquiv {s t d : ℕ} (hst : s + t = d) : Fin s ⊕ Fin t ≃ Fin d :=
  finSumFinEquiv.trans (finCongr hst)

theorem splitEquiv_def {s t d : ℕ} (hst : s + t = d) :
    splitEquiv hst = finSumFinEquiv.trans (finCongr hst) := by rfl

@[simp, grind =] theorem splitEquiv_inl {s t d : ℕ} (hst : s + t = d) (i : Fin s) :
    (splitEquiv hst (.inl i)).val = i.val := by rfl

@[simp, grind =] theorem splitEquiv_inr {s t d : ℕ} (hst : s + t = d) (j : Fin t) :
    (splitEquiv hst (.inr j)).val = s + j.val := by rfl

/-- Exact mode-interleaving permutation on `Fin (2 * s)` sending `2 * a ↦ a` and
`2 * a + 1 ↦ s + a`, equal to `Matrix.matrixShufflePerm s`. -/
def interleavePerm (s : ℕ) : Equiv.Perm (Fin (2 * s)) := matrixShufflePerm s

theorem interleavePerm_def (s : ℕ) : interleavePerm s = matrixShufflePerm s := by rfl

@[simp, grind =] theorem interleavePerm_apply_val (s : ℕ) (k : Fin (2 * s)) :
    (interleavePerm s k).val = (k.val % 2) * s + k.val / 2 := matrixShufflePerm_apply_val s k

theorem interleavePerm_even (s : ℕ) (a : Fin s) :
    (interleavePerm s ⟨2 * a.val, by omega⟩).val = a.val := by
  rw [interleavePerm_apply_val, Nat.mul_mod_right, Nat.mul_div_right _ Nat.zero_lt_two]
  simp

theorem interleavePerm_odd (s : ℕ) (a : Fin s) :
    (interleavePerm s ⟨2 * a.val + 1, by omega⟩).val = s + a.val := by
  rw [interleavePerm_apply_val, show (2 * a.val + 1) % 2 = 1 by omega,
    show (2 * a.val + 1) / 2 = a.val by omega, one_mul]

/-- Interleaved mode-product identity for `interleavePerm`. -/
theorem prod_matrixModeDims_comp_interleave {s : ℕ} (m u : Fin s → ℕ) :
    (∏ k : Fin (2 * s), matrixModeDims m u (interleavePerm s k)) = ∏ i : Fin s, m i * u i :=
  prod_matrixModeDims_comp_shuffle m u

private lemma lexPermEquiv_interleavePerm {s : ℕ} (m u : Fin s → ℕ)
    (kp : (i : Fin s) → Fin (m i * u i)) :
    finCongr (prod_matrixModeDims m u)
        (lexPermEquiv (matrixModeDims m u) (interleavePerm s)
          ((finCongr (prod_matrixModeDims_comp_interleave m u)).symm
            (indexEncode (fun i ↦ m i * u i) kp))) =
      finProdFinEquiv
        (indexEncode m fun i ↦ (doubleIndexDecode (m i) (u i) (kp i)).1,
         indexEncode u fun i ↦ (doubleIndexDecode (m i) (u i) (kp i)).2) := by
  ext
  simp only [finCongr_apply, Fin.val_cast]
  have hinter : interleavePerm s = matrixShufflePerm s := by ext k; rfl
  let M : Matrix (Fin (∏ i, m i)) (Fin (∏ i, u i)) ℕ :=
    Matrix.of fun a b ↦ (finProdFinEquiv (a, b)).val
  let r := (finCongr (prod_matrixModeDims_comp_shuffle m u)).symm
    (indexEncode (fun i ↦ m i * u i) kp)
  have hr : ((finCongr (prod_matrixModeDims_comp_interleave m u)).symm
      (indexEncode (fun i ↦ m i * u i) kp)).val = r.val := by
    simp only [r, finCongr_symm, finCongr_apply, Fin.val_cast]
  have h := kroneckerPermMatrix_mulVec_lexRowMatrixEquiv m u M r
  rw [kroneckerPermMatrix_mulVec_apply, Function.comp_apply, lexRowMatrixEquiv_apply,
    matrixShuffledVecFlatEquiv_apply, matrixShuffledVecEquiv_apply] at h
  have hkp : (lexMultiIndexEquiv (fun i ↦ m i * u i)).symm
      (finCongr (prod_matrixModeDims_comp_shuffle m u) r) = kp := by
    simp only [r, Equiv.apply_symm_apply, indexEncode_apply, Equiv.symm_apply_apply]
  rw [hkp] at h
  have hL : (lexPermEquiv (matrixModeDims m u) (interleavePerm s)
      ((finCongr (prod_matrixModeDims_comp_interleave m u)).symm
        (indexEncode (fun i ↦ m i * u i) kp))).val =
      M (finProdFinEquiv.symm (finCongr (prod_matrixModeDims m u)
        (lexPermEquiv (matrixModeDims m u) (matrixShufflePerm s) r))).1
        (finProdFinEquiv.symm (finCongr (prod_matrixModeDims m u)
          (lexPermEquiv (matrixModeDims m u) (matrixShufflePerm s) r))).2 := by
    dsimp only [M, of_apply]; rw [finProdFinEquiv.apply_symm_apply]
    simp only [finCongr_apply, Fin.val_cast]
    congr 1
  rw [hL, h, indexEncode_apply, indexEncode_apply]
  simp only [doubleIndexDecode_apply]
  dsimp only [M, of_apply]

/-- Matrix expression of the paired Kronecker product under any contiguous split `s + t = d`:
`matricize (splitEquiv hst) (pairedKron A B) = W_L * (M_A ⊗ₗ M_B) * W_Rᵀ` up to canonical
dimension casts. -/
theorem matricize_pairedKron_eq_perm {s t d : ℕ} (hst : s + t = d) {m u : Fin d → ℕ}
    {R : Type*} [Semiring R] (A : Hypermatrix m R) (B : Hypermatrix u R) :
    let e := splitEquiv hst
    let mL := fun i : Fin s ↦ m (e (.inl i))
    let uL := fun i : Fin s ↦ u (e (.inl i))
    let mR := fun j : Fin t ↦ m (e (.inr j))
    let uR := fun j : Fin t ↦ u (e (.inr j))
    let WL := permMatrix (matrixModeDims mL uL) (interleavePerm s) R
    let WR := permMatrix (matrixModeDims mR uR) (interleavePerm t) R
    Matrix.reindex
        (finCongr (prod_matrixModeDims_comp_interleave mL uL).symm)
        (finCongr (prod_matrixModeDims_comp_interleave mR uR).symm)
        (matricize e (pairedKron A B)) =
      WL *
        Matrix.reindex
          (finCongr (prod_matrixModeDims mL uL).symm)
          (finCongr (prod_matrixModeDims mR uR).symm)
          (kroneckerReindex (matricize e A) (matricize e B)) *
        WRᵀ := by
  intro e mL uL mR uR WL WR
  ext r c
  obtain ⟨kp, hkp⟩ := (indexEncode (fun i : Fin s ↦ mL i * uL i)).surjective
    (finCongr (prod_matrixModeDims_comp_interleave mL uL) r)
  obtain ⟨lq, hlq⟩ := (indexEncode (fun j : Fin t ↦ mR j * uR j)).surjective
    (finCongr (prod_matrixModeDims_comp_interleave mR uR) c)
  have hr : r = (finCongr (prod_matrixModeDims_comp_interleave mL uL)).symm
      (indexEncode (fun i : Fin s ↦ mL i * uL i) kp) := by rw [hkp]; simp
  have hc : c = (finCongr (prod_matrixModeDims_comp_interleave mR uR)).symm
      (indexEncode (fun j : Fin t ↦ mR j * uR j) lq) := by rw [hlq]; simp
  subst hr hc
  have hmul : (WL * Matrix.reindex (finCongr (prod_matrixModeDims mL uL).symm)
        (finCongr (prod_matrixModeDims mR uR).symm)
        (kroneckerReindex (matricize e A) (matricize e B)) * WRᵀ)
      ((finCongr (prod_matrixModeDims_comp_interleave mL uL)).symm
        (indexEncode (fun i : Fin s ↦ mL i * uL i) kp))
      ((finCongr (prod_matrixModeDims_comp_interleave mR uR)).symm
        (indexEncode (fun j : Fin t ↦ mR j * uR j) lq)) =
      kroneckerReindex (matricize e A) (matricize e B)
        (finProdFinEquiv
          (indexEncode mL fun i ↦ (doubleIndexDecode (mL i) (uL i) (kp i)).1,
           indexEncode uL fun i ↦ (doubleIndexDecode (mL i) (uL i) (kp i)).2))
        (finProdFinEquiv
          (indexEncode mR fun j ↦ (doubleIndexDecode (mR j) (uR j) (lq j)).1,
           indexEncode uR fun j ↦ (doubleIndexDecode (mR j) (uR j) (lq j)).2)) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, WL, WR, permMatrix_apply, ite_mul,
      one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    have h1 := lexPermEquiv_interleavePerm mL uL kp
    have h2 := lexPermEquiv_interleavePerm mR uR lq
    have h1' : (finCongr (prod_matrixModeDims mL uL).symm).symm
        (lexPermEquiv (matrixModeDims mL uL) (interleavePerm s)
          ((finCongr (prod_matrixModeDims_comp_interleave mL uL)).symm
            (indexEncode (fun i ↦ mL i * uL i) kp))) =
        finProdFinEquiv
          (indexEncode mL fun i ↦ (doubleIndexDecode (mL i) (uL i) (kp i)).1,
           indexEncode uL fun i ↦ (doubleIndexDecode (mL i) (uL i) (kp i)).2) := by
      simpa only [finCongr_symm] using h1
    have h2' : (finCongr (prod_matrixModeDims mR uR).symm).symm
        (lexPermEquiv (matrixModeDims mR uR) (interleavePerm t)
          ((finCongr (prod_matrixModeDims_comp_interleave mR uR)).symm
            (indexEncode (fun j ↦ mR j * uR j) lq))) =
        finProdFinEquiv
          (indexEncode mR fun j ↦ (doubleIndexDecode (mR j) (uR j) (lq j)).1,
           indexEncode uR fun j ↦ (doubleIndexDecode (mR j) (uR j) (lq j)).2) := by
      simpa only [finCongr_symm] using h2
    rw [h1', h2']
  rw [hmul, kroneckerReindex_apply_finProdFinEquiv]
  let idxC : (k : Fin d) → Fin (m k * u k) := fun k ↦
    finCongr (congrArg (fun k' ↦ m k' * u k') (e.apply_symm_apply k)) <|
      Sum.casesOn (motive := fun x ↦ Fin (m (e x) * u (e x))) (e.symm k) kp lq
  have hidxC_inl : ∀ i : Fin s, (idxC (e (.inl i))).val = (kp i).val := fun i ↦ by
    simp only [idxC, finCongr_apply, Fin.val_cast]
    exact congrArg (fun x : Fin s ⊕ Fin t ↦
      (Sum.casesOn (motive := fun z ↦ Fin (m (e z) * u (e z))) x kp lq).val)
      (e.symm_apply_apply (.inl i))
  have hidxC_inr : ∀ j : Fin t, (idxC (e (.inr j))).val = (lq j).val := fun j ↦ by
    simp only [idxC, finCongr_apply, Fin.val_cast]
    exact congrArg (fun x : Fin s ⊕ Fin t ↦
      (Sum.casesOn (motive := fun z ↦ Fin (m (e z) * u (e z))) x kp lq).val)
      (e.symm_apply_apply (.inr j))
  have hC := matricize_apply_split e (pairedKron A B) idxC
  have hCr : indexEncode (fun i : Fin s ↦ mL i * uL i) (fun i ↦ idxC (e (.inl i))) =
      indexEncode (fun i : Fin s ↦ mL i * uL i) kp :=
    congrArg (indexEncode _) (funext fun i ↦ Fin.ext (hidxC_inl i))
  have hCc : indexEncode (fun j : Fin t ↦ mR j * uR j) (fun j ↦ idxC (e (.inr j))) =
      indexEncode (fun j : Fin t ↦ mR j * uR j) lq :=
    congrArg (indexEncode _) (funext fun j ↦ Fin.ext (hidxC_inr j))
  rw [hCr, hCc] at hC
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  have hrow : (finCongr (prod_matrixModeDims_comp_interleave mL uL).symm).symm
      ((finCongr (prod_matrixModeDims_comp_interleave mL uL)).symm
        (indexEncode (fun i ↦ mL i * uL i) kp)) =
      indexEncode (fun i ↦ mL i * uL i) kp := by simp
  have hcol : (finCongr (prod_matrixModeDims_comp_interleave mR uR).symm).symm
      ((finCongr (prod_matrixModeDims_comp_interleave mR uR)).symm
        (indexEncode (fun j ↦ mR j * uR j) lq)) =
      indexEncode (fun j ↦ mR j * uR j) lq := by simp
  rw [hrow, hcol]
  refine hC.trans (by
    rw [pairedKron_apply]
    let idxA : (k : Fin d) → Fin (m k) := fun k ↦ (doubleIndexDecode (m k) (u k) (idxC k)).1
    let idxB : (k : Fin d) → Fin (u k) := fun k ↦ (doubleIndexDecode (m k) (u k) (idxC k)).2
    have hmA := matricize_apply_split e A idxA
    have hmB := matricize_apply_split e B idxB
    have hAr : (fun i : Fin s ↦ idxA (e (.inl i))) =
        fun i ↦ (doubleIndexDecode (mL i) (uL i) (kp i)).1 :=
      funext fun i ↦ congrArg (fun x ↦ (doubleIndexDecode (mL i) (uL i) x).1)
        (Fin.ext (hidxC_inl i))
    have hAc : (fun j : Fin t ↦ idxA (e (.inr j))) =
        fun j ↦ (doubleIndexDecode (mR j) (uR j) (lq j)).1 :=
      funext fun j ↦ congrArg (fun x ↦ (doubleIndexDecode (mR j) (uR j) x).1)
        (Fin.ext (hidxC_inr j))
    have hBr : (fun i : Fin s ↦ idxB (e (.inl i))) =
        fun i ↦ (doubleIndexDecode (mL i) (uL i) (kp i)).2 :=
      funext fun i ↦ congrArg (fun x ↦ (doubleIndexDecode (mL i) (uL i) x).2)
        (Fin.ext (hidxC_inl i))
    have hBc : (fun j : Fin t ↦ idxB (e (.inr j))) =
        fun j ↦ (doubleIndexDecode (mR j) (uR j) (lq j)).2 :=
      funext fun j ↦ congrArg (fun x ↦ (doubleIndexDecode (mR j) (uR j) x).2)
        (Fin.ext (hidxC_inr j))
    rw [hAr, hAc] at hmA; rw [hBr, hBc] at hmB
    have hmA' : matricize e A
        (indexEncode mL fun i ↦ (doubleIndexDecode (mL i) (uL i) (kp i)).1)
        (indexEncode mR fun j ↦ (doubleIndexDecode (mR j) (uR j) (lq j)).1) = A idxA := hmA
    have hmB' : matricize e B
        (indexEncode uL fun i ↦ (doubleIndexDecode (mL i) (uL i) (kp i)).2)
        (indexEncode uR fun j ↦ (doubleIndexDecode (mR j) (uR j) (lq j)).2) = B idxB := hmB
    rw [← hmA', ← hmB'])

/-- Exact permutation-repaired characterization of `C = pairedKron A B` for any order `d` and
any prefix cut `0 ≤ k ≤ d`. -/
theorem pairedKron_eq_iff_prefix_perm {d k : ℕ} (hk : k ≤ d) {m u : Fin d → ℕ}
    {R : Type*} [Semiring R] (A : Hypermatrix m R) (B : Hypermatrix u R)
    (C : Hypermatrix (fun i ↦ m i * u i) R) :
    let e := prefixEquiv k hk
    let mL := fun i : Fin k ↦ m (e (.inl i))
    let uL := fun i : Fin k ↦ u (e (.inl i))
    let mR := fun j : Fin (d - k) ↦ m (e (.inr j))
    let uR := fun j : Fin (d - k) ↦ u (e (.inr j))
    let WL := permMatrix (matrixModeDims mL uL) (interleavePerm k) R
    let WR := permMatrix (matrixModeDims mR uR) (interleavePerm (d - k)) R
    C = pairedKron A B ↔
      Matrix.reindex
          (finCongr (prod_matrixModeDims_comp_interleave mL uL).symm)
          (finCongr (prod_matrixModeDims_comp_interleave mR uR).symm)
          (matricize e C) =
        WL *
          Matrix.reindex
            (finCongr (prod_matrixModeDims mL uL).symm)
            (finCongr (prod_matrixModeDims mR uR).symm)
            (kroneckerReindex (matricize e A) (matricize e B)) *
          WRᵀ := by
  have hm := matricize_pairedKron_eq_perm (Nat.add_sub_of_le hk) A B
  change _ ↔ _
  rw [← show splitEquiv (Nat.add_sub_of_le hk) = prefixEquiv k hk by
    rw [splitEquiv_def, prefixEquiv_def], ← hm]
  constructor
  · rintro rfl; rfl
  · intro h
    have hi := (Matrix.reindex _ _).injective h
    rw [matricize_def] at hi; exact (lexMatricizeEquiv _ _ R).injective hi

/-- Universal normal-form prefix length `halfSplitRows d = (d + 1) / 2`, equal to `d / 2` for
even `d` and `d / 2 + 1` for odd `d`. -/
def halfSplitRows (d : ℕ) : ℕ := (d + 1) / 2

theorem halfSplitRows_def (d : ℕ) : halfSplitRows d = (d + 1) / 2 := by rfl
theorem halfSplitRows_even (k : ℕ) : halfSplitRows (2 * k) = k := by rw [halfSplitRows_def]; omega
theorem halfSplitRows_odd (k : ℕ) : halfSplitRows (2 * k + 1) = k + 1 := by
  rw [halfSplitRows_def]; omega
theorem halfSplitRows_le (d : ℕ) : halfSplitRows d ≤ d := by rw [halfSplitRows_def]; omega

/-- Canonical mode bipartition defining the universal normal form of an order-`d` hypermatrix. -/
def universalBipartition (d : ℕ) :
    Fin (halfSplitRows d) ⊕ Fin (d - halfSplitRows d) ≃ Fin d :=
  prefixEquiv (halfSplitRows d) (halfSplitRows_le d)

theorem universalBipartition_def (d : ℕ) :
    universalBipartition d = prefixEquiv (halfSplitRows d) (halfSplitRows_le d) := by rfl

@[simp, grind =] theorem universalBipartition_inl (d : ℕ) (i : Fin (halfSplitRows d)) :
    (universalBipartition d (.inl i)).val = i.val := by
  rw [universalBipartition_def, prefixEquiv_inl]

@[simp, grind =] theorem universalBipartition_inr (d : ℕ) (j : Fin (d - halfSplitRows d)) :
    (universalBipartition d (.inr j)).val = halfSplitRows d + j.val := by
  rw [universalBipartition_def, prefixEquiv_inr]

/-- Product dimension identity for `universalBipartition d`. -/
theorem prod_universalBipartition {d : ℕ} (n : Fin d → ℕ) :
    (∏ i : Fin (halfSplitRows d), n (universalBipartition d (.inl i))) *
        (∏ j : Fin (d - halfSplitRows d), n (universalBipartition d (.inr j))) =
      ∏ s : Fin d, n s := by
  rw [universalBipartition_def]; exact prod_prefixEquiv n (halfSplitRows d) (halfSplitRows_le d)

/-- Universal normal matrix form `M^{j × k}(A)` of an arbitrary order-`d` hypermatrix `A`. -/
def universalNormalForm {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Semiring R]
    (A : Hypermatrix n R) :
    Matrix
      (Fin (∏ i : Fin (halfSplitRows d), n (universalBipartition d (.inl i))))
      (Fin (∏ j : Fin (d - halfSplitRows d), n (universalBipartition d (.inr j)))) R :=
  matricize (universalBipartition d) A

theorem universalNormalForm_def {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Semiring R]
    (A : Hypermatrix n R) :
    universalNormalForm A = matricize (universalBipartition d) A := by rfl

@[simp, grind =] theorem universalNormalForm_apply {d : ℕ} {n : Fin d → ℕ} {R : Type*}
    [Semiring R] (A : Hypermatrix n R)
    (r : Fin (∏ i : Fin (halfSplitRows d), n (universalBipartition d (.inl i))))
    (c : Fin (∏ j : Fin (d - halfSplitRows d), n (universalBipartition d (.inr j)))) :
    universalNormalForm A r c = matricize (universalBipartition d) A r c := by rfl

/-- Universal normal form vectorization identity `V(A) = V_r(universalNormalForm A)` valid for all
orders `d : ℕ`. -/
theorem vectorForm_universalNormalForm {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Semiring R]
    (A : Hypermatrix n R) :
    vectorForm A =
      lexRowMatrixEquiv _ _ R (universalNormalForm A) ∘
        finCongr (prod_universalBipartition n).symm := by
  have h := vectorForm_matricize_prefixEquiv (halfSplitRows_le d) A
  rw [universalNormalForm_def]
  exact h

/-- Helper tuple constructor `(r, s, i, j)` for 4-mode hypermatrices of shape `![m, n, c, e]`. -/
def idx4 {m n c e : ℕ} (r : Fin m) (s : Fin n) (i : Fin c) (j : Fin e) :
    (t : Fin 4) → Fin (![m, n, c, e] t)
  | 0 => r
  | 1 => s
  | 2 => i
  | 3 => j

theorem idx4_def {m n c e : ℕ} (r : Fin m) (s : Fin n) (i : Fin c) (j : Fin e) :
    idx4 r s i j = fun t ↦ match t with | 0 => r | 1 => s | 2 => i | 3 => j := by rfl

@[simp, grind =] theorem idx4_zero {m n c e : ℕ} (r : Fin m) (s : Fin n) (i : Fin c)
    (j : Fin e) : idx4 r s i j 0 = r := by rfl
@[simp, grind =] theorem idx4_one {m n c e : ℕ} (r : Fin m) (s : Fin n) (i : Fin c)
    (j : Fin e) : idx4 r s i j 1 = s := by rfl
@[simp, grind =] theorem idx4_two {m n c e : ℕ} (r : Fin m) (s : Fin n) (i : Fin c)
    (j : Fin e) : idx4 r s i j 2 = i := by rfl
@[simp, grind =] theorem idx4_three {m n c e : ℕ} (r : Fin m) (s : Fin n) (i : Fin c)
    (j : Fin e) : idx4 r s i j 3 = j := by rfl

/-- The `(r, s)`-th `c × e` matrix slice `A^{(r, s)}` of a 4-mode hypermatrix
`A : Hypermatrix ![m, n, c, e] R`. -/
def slice4 {m n c e : ℕ} {R : Type*} (A : Hypermatrix ![m, n, c, e] R)
    (r : Fin m) (s : Fin n) : Matrix (Fin c) (Fin e) R :=
  Matrix.of fun i j ↦ A (idx4 r s i j)

theorem slice4_def {m n c e : ℕ} {R : Type*} (A : Hypermatrix ![m, n, c, e] R)
    (r : Fin m) (s : Fin n) : slice4 A r s = Matrix.of fun i j ↦ A (idx4 r s i j) := by rfl

@[simp, grind =] theorem slice4_apply {m n c e : ℕ} {R : Type*} (A : Hypermatrix ![m, n, c, e] R)
    (r : Fin m) (s : Fin n) (i : Fin c) (j : Fin e) :
    slice4 A r s i j = A (idx4 r s i j) := by rfl

/-- Row product dimension `m * n` for `universalNormalForm` in order `d = 4`. -/
theorem prod_univ_four_inl (m n c e : ℕ) :
    (∏ i : Fin (halfSplitRows 4),
        (![m, n, c, e] : Fin 4 → ℕ) (universalBipartition 4 (.inl i))) =
      m * n := by
  have h2 : halfSplitRows 4 = 2 := halfSplitRows_even 2
  rw [Fintype.prod_equiv (finCongr h2)
    (fun i : Fin (halfSplitRows 4) ↦
      (![m, n, c, e] : Fin 4 → ℕ) (universalBipartition 4 (.inl i)))
    (fun j : Fin 2 ↦ (![m, n, c, e] : Fin 4 → ℕ) ⟨j.val, by omega⟩)
    (fun i ↦ congrArg (![m, n, c, e] : Fin 4 → ℕ) (Fin.ext (by simp)))]
  rw [Fin.prod_univ_two]; rfl

/-- Column product dimension `c * e` for `universalNormalForm` in order `d = 4`. -/
theorem prod_univ_four_inr (m n c e : ℕ) :
    (∏ j : Fin (4 - halfSplitRows 4),
        (![m, n, c, e] : Fin 4 → ℕ) (universalBipartition 4 (.inr j))) =
      c * e := by
  have h2 : 4 - halfSplitRows 4 = 2 := by rw [halfSplitRows_even 2]
  rw [Fintype.prod_equiv (finCongr h2)
    (fun j : Fin (4 - halfSplitRows 4) ↦
      (![m, n, c, e] : Fin 4 → ℕ) (universalBipartition 4 (.inr j)))
    (fun j : Fin 2 ↦ (![m, n, c, e] : Fin 4 → ℕ) ⟨2 + j.val, by omega⟩)
    (fun i ↦ congrArg (![m, n, c, e] : Fin 4 → ℕ) (Fin.ext (by simp [halfSplitRows_even 2])))]
  rw [Fin.prod_univ_two]; rfl

private lemma indexEncode_fin_two_of_eq {k : ℕ} (hk : k = 2) {n : Fin k → ℕ}
    (i : (j : Fin k) → Fin (n j)) :
    (indexEncode n i).val =
      (i ⟨0, by omega⟩).val * n ⟨1, by omega⟩ + (i ⟨1, by omega⟩).val := by
  subst hk
  simp only [indexEncode_apply, lexMultiIndexEquiv_val, Fin.sum_univ_two]
  have hs0 : lexStride n 0 = n 1 := by rw [lexStride_zero, Fin.prod_univ_one]; rfl
  have hs1 : lexStride n 1 = 1 := lexStride_last n
  rw [hs0, hs1, mul_one]; rfl

private lemma fin_val_congr {d : ℕ} {n : Fin d → ℕ} (idx : (t : Fin d) → Fin (n t))
    {a b : Fin d} (h : a = b) : (idx a).val = (idx b).val := by
  subst h; rfl

/-- Order-4 specialization: the `(r, s)` row and `(i, j)` column of `universalNormalForm A`
recovers the `(i, j)` entry of the `(r, s)` slice `slice4 A r s`. -/
theorem universalNormalForm_fin_four_apply {m n c e : ℕ} {R : Type*} [Semiring R]
    (A : Hypermatrix ![m, n, c, e] R) (r : Fin m) (s : Fin n) (i : Fin c) (j : Fin e) :
    universalNormalForm A
        (finCongr (prod_univ_four_inl m n c e).symm (finProdFinEquiv (r, s)))
        (finCongr (prod_univ_four_inr m n c e).symm (finProdFinEquiv (i, j))) =
      slice4 A r s i j := by
  have hm := matricize_apply_split (universalBipartition 4) A (idx4 r s i j)
  have h2 : halfSplitRows 4 = 2 := halfSplitRows_even 2
  have h2' : 4 - halfSplitRows 4 = 2 := by rw [h2]
  have hu0 : universalBipartition 4 (.inl ⟨0, by omega⟩) = 0 := Fin.ext (by simp)
  have hu1 : universalBipartition 4 (.inl ⟨1, by omega⟩) = 1 := Fin.ext (by simp)
  have hu2 : universalBipartition 4 (.inr ⟨0, by omega⟩) = 2 := Fin.ext (by simp [h2])
  have hu3 : universalBipartition 4 (.inr ⟨1, by omega⟩) = 3 := Fin.ext (by simp [h2])
  have hrow : indexEncode _ (fun a ↦ idx4 r s i j (universalBipartition 4 (.inl a))) =
      finCongr (prod_univ_four_inl m n c e).symm (finProdFinEquiv (r, s)) := by
    ext
    rw [indexEncode_fin_two_of_eq h2, fin_val_congr (idx4 r s i j) hu0,
      fin_val_congr (idx4 r s i j) hu1, congrArg (![m, n, c, e] : Fin 4 → ℕ) hu1,
      finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
    change r.val * n + s.val = s.val + n * r.val; ring
  have hcol : indexEncode _ (fun b ↦ idx4 r s i j (universalBipartition 4 (.inr b))) =
      finCongr (prod_univ_four_inr m n c e).symm (finProdFinEquiv (i, j)) := by
    ext
    rw [indexEncode_fin_two_of_eq h2', fin_val_congr (idx4 r s i j) hu2,
      fin_val_congr (idx4 r s i j) hu3, congrArg (![m, n, c, e] : Fin 4 → ℕ) hu3,
      finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
    change i.val * e + j.val = j.val + e * i.val; ring
  rw [universalNormalForm_def, ← hrow, ← hcol, hm, slice4_apply]

/-- Order-4 specialization of `V(A) = V_r(universalNormalForm A)`. -/
theorem vectorForm_universalNormalForm_fin_four {m n c e : ℕ} {R : Type*} [Semiring R]
    (A : Hypermatrix ![m, n, c, e] R) :
    vectorForm A =
      lexRowMatrixEquiv _ _ R (universalNormalForm A) ∘
        finCongr (prod_universalBipartition ![m, n, c, e]).symm :=
  vectorForm_universalNormalForm A

/-- Order-4 paired Kronecker slice-block structure: in `universalNormalForm (pairedKron A B)`,
the `(r, r', s, s')` row and `(i, i', j, j')` column equals
`kroneckerReindex (slice4 A r s) (slice4 B r' s')` at `(i, i'), (j, j')`. -/
theorem universalNormalForm_pairedKron_fin_four {m n c e p q g h : ℕ} {R : Type*} [Semiring R]
    (A : Hypermatrix ![m, n, c, e] R) (B : Hypermatrix ![p, q, g, h] R)
    (r : Fin m) (r' : Fin p) (s : Fin n) (s' : Fin q)
    (i : Fin c) (i' : Fin g) (j : Fin e) (j' : Fin h) :
    universalNormalForm
        (castDimTensor
          (funext fun t : Fin 4 ↦ by fin_cases t <;> rfl :
            (fun t : Fin 4 ↦ ![m, n, c, e] t * ![p, q, g, h] t) =
              ![m * p, n * q, c * g, e * h])
          (pairedKron A B))
        (finCongr (prod_univ_four_inl (m * p) (n * q) (c * g) (e * h)).symm
          (finProdFinEquiv (finProdFinEquiv (r, r'), finProdFinEquiv (s, s'))))
        (finCongr (prod_univ_four_inr (m * p) (n * q) (c * g) (e * h)).symm
          (finProdFinEquiv (finProdFinEquiv (i, i'), finProdFinEquiv (j, j')))) =
      kroneckerReindex (slice4 A r s) (slice4 B r' s')
        (finProdFinEquiv (i, i')) (finProdFinEquiv (j, j')) := by
  rw [universalNormalForm_fin_four_apply, slice4_apply, castDimTensor_apply, pairedKron_apply,
    kroneckerReindex_apply_finProdFinEquiv, slice4_apply, slice4_apply]
  congr 1
  · congr 1; funext a; rw [idx4_def, idx4_def]
    fin_cases a <;>
      (simp only [doubleIndexDecode_def]
       exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _))
  · congr 1; funext a; rw [idx4_def, idx4_def]
    fin_cases a <;>
      (simp only [doubleIndexDecode_def]
       exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply _))

end MatrixExpressionAndUniversalNormalForm

end Papers.arxiv_2509_22373
