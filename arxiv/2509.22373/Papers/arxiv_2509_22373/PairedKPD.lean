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

public import Papers.arxiv_2509_22373.HypermatrixNormalForm

/-!
# Solving Paired Kronecker Product Decomposition of Hypermatrices

Formalization of Section 7.3 of Daizhan Cheng, *Universal Solution to Kronecker Product
Decomposition* (`arXiv:2509.22373v1`), covering:

1. **Paired hypermatrix KPD problem**: exact and heterogeneous-dimension formulations
   (`IsPairedHypermatrixKPD`, `IsPairedHypermatrixKPDOver`).
2. **Mode-interleaving permutation matrix `Ψ`**: construction via `interleavePerm`, orthogonality
   `Ψ * Ψᵀ = 1` and `Ψᵀ * Ψ = 1` (`pairedHypermatrixPsi_mul_transpose`,
   `transpose_mul_pairedHypermatrixPsi`), and boundary-identity factorization
   `I_{m₀} ⊗ W^μ ⊗ I_{n_{d-1}}` (`middleInterleavePerm`,
   `pairedHypermatrixPsi_middle_factor`).
3. **Vectorization conversion lemmas**: `V(B ⊗_d C) = Ψ *ᵥ (V(B) ⊗ V(C))` and
   `Ψᵀ *ᵥ V(B ⊗_d C) = V(B) ⊗ V(C)` (`vectorForm_pairedKron`,
   `transpose_mulVec_vectorForm_pairedKron`).
4. **Main solvability & MDA recovery theorems**: reduction of paired hypermatrix KPD to
   2-factor hypervector decomposability (`isPairedHypermatrixKPD_iff_vecDecomp`), constructive
   MDA factor recovery (`mdaHypermatrixLeft`, `mdaHypermatrixRight`,
   `isPairedHypermatrixKPD_iff_mda`, `existsUnique_monic_pairedHypermatrixKPD`), Euclidean
   least-squares error isometry (`pairedKron_sub_dotProduct`), exact finite-sum reconstruction
   (`pairedKron_finiteSum_of_vecSum`), and heterogeneous-order dummy-mode reduction
   (`isPairedHypermatrixKPD_insertDummy`).
5. **Associativity & scalar-product uniqueness**: associativity of `pairedKron`
   (`pairedKron_assoc`), 2-factor scalar uniqueness (`pairedKron_eq_iff_scale`), and `k`-fold
   iterated paired Kronecker uniqueness (`iteratedPairedKron`,
   `existsUnique_monic_iteratedPairedKron`).
6. **Numerical example (`4 × 6 × 4 = (2 × 2 × 2) ⊗_3 (2 × 3 × 2)`)**: exact rational
   tensors (`exCubic464`, `exFactor222`, `exFactor232`) and full verification
   (`example_paired_hypermatrix_kpd`).

## Source correspondence

Corresponds to `kronpd-v1.tex`, Section 7.3
(`arXiv:2509.22373v1`):
* `\label{dkd.4.3.1}`: `IsPairedHypermatrixKPD`, `IsPairedHypermatrixKPDOver`.
* `\label{kd.4.3.101}`, `\label{kd.4.3.201}`–`\label{kd.4.3.202}`:
  `pairedHypermatrixPsi`, `pairedHypermatrixPsi_mul_transpose`,
  `transpose_mul_pairedHypermatrixPsi`, `interleavePerm_succ_succ_zero`,
  `interleavePerm_succ_succ_last`, `middleInterleavePerm`, `interleavePerm_succ_succ_mid`,
  `pairedHypermatrixPsi_middle_factor`.
* `\label{lkd.4.3.2}`, `\label{kd.4.3.3}`–`\label{kd.4.3.4}`: `vectorForm_pairedKron`,
  `transpose_mulVec_vectorForm_pairedKron`.
* `\label{tkd.4.3.3}`, `\label{rkd.4.2.4}` (i):
  `pairedShuffledVec`, `isPairedHypermatrixKPD_iff_vecDecomp`, `mdaHypermatrixLeft`,
  `mdaHypermatrixRight`, `isPairedHypermatrixKPD_iff_mda`,
  `existsUnique_monic_pairedHypermatrixKPD`.
* `\label{rkd.4.2.4}` (ii)–(iii), `\label{rkd.4.3.7}`: `pairedKron_sub_dotProduct`,
  `pairedKron_finiteSum_of_vecSum`, `isPairedHypermatrixKPD_insertDummy`.
* `\label{ckd.4.3.5}` (i)–(ii): `pairedKron_assoc`, `pairedKron_eq_iff_scale`,
  `iteratedPairedKron`, `existsUnique_monic_iteratedPairedKron`.
* `\label{ekd.4.3.6}`, `\label{kd.4.3.8}`: `exCubic464`, `exFactor222`, `exFactor232`,
  `example_paired_hypermatrix_kpd`.

## Formalization Notes

* In `\label{kd.4.3.202}`, the odd-case formula for `μ(i)` is written `d + (i - 1)`, which
  exceeds `2(d - 1)` for `i ≥ d`; the exact middle permutation on `2(d - 1)` modes sends
  odd `1`-based `2r + 1 ↦ (d - 1) + (r + 1)` and even `2r + 2 ↦ r + 1`
  (`middleInterleavePerm`, `interleavePerm_succ_succ_mid`).
-/

public section

namespace Papers.arxiv_2509_22373

open Matrix

/-! ### 1. Paired Hypermatrix KPD Problem and Permutation Matrix `Ψ` -/

section PairedHypermatrixDefAndPsi

/-- A hypermatrix `A : Hypermatrix (fun k ↦ m k * n k) R` is paired Kronecker product
decomposable with respect to `(m, n)` if `A = pairedKron B C` for some `B : Hypermatrix m R`
and `C : Hypermatrix n R`. -/
def IsPairedHypermatrixKPD {d : ℕ} {m n : Fin d → ℕ} {R : Type*} [Mul R]
    (A : Hypermatrix (fun k ↦ m k * n k) R) : Prop :=
  ∃ (B : Hypermatrix m R) (C : Hypermatrix n R), A = pairedKron B C

theorem isPairedHypermatrixKPD_def {d : ℕ} {m n : Fin d → ℕ} {R : Type*} [Mul R]
    (A : Hypermatrix (fun k ↦ m k * n k) R) :
    IsPairedHypermatrixKPD A =
      (∃ (B : Hypermatrix m R) (C : Hypermatrix n R), A = pairedKron B C) := by rfl

@[grind =] theorem isPairedHypermatrixKPD_iff {d : ℕ} {m n : Fin d → ℕ} {R : Type*} [Mul R]
    (A : Hypermatrix (fun k ↦ m k * n k) R) :
    IsPairedHypermatrixKPD A ↔
      ∃ (B : Hypermatrix m R) (C : Hypermatrix n R), A = pairedKron B C := by rfl

/-- Paired KPD for a hypermatrix `A : Hypermatrix q R` with explicit dimension factorization
`hq : ∀ k, q k = m k * n k`. -/
def IsPairedHypermatrixKPDOver {d : ℕ} {q m n : Fin d → ℕ} (hq : ∀ k, q k = m k * n k)
    {R : Type*} [Mul R] (A : Hypermatrix q R) : Prop :=
  IsPairedHypermatrixKPD (castDimTensor (funext hq) A)

theorem isPairedHypermatrixKPDOver_def {d : ℕ} {q m n : Fin d → ℕ} (hq : ∀ k, q k = m k * n k)
    {R : Type*} [Mul R] (A : Hypermatrix q R) :
    IsPairedHypermatrixKPDOver hq A = IsPairedHypermatrixKPD (castDimTensor (funext hq) A) := by
  rfl

@[grind =] theorem isPairedHypermatrixKPDOver_iff {d : ℕ} {q m n : Fin d → ℕ}
    (hq : ∀ k, q k = m k * n k) {R : Type*} [Mul R] (A : Hypermatrix q R) :
    IsPairedHypermatrixKPDOver hq A ↔
      ∃ (B : Hypermatrix m R) (C : Hypermatrix n R),
        castDimTensor (funext hq) A = pairedKron B C := by rfl

/-- Mode-interleaving permutation matrix `Ψ = W^σ_{(m_0, ..., m_{d-1}, n_0, ..., n_{d-1})}`
mapping `V(B) ⊗ V(C)` to `V(B ⊗_d C)`. -/
def pairedHypermatrixPsi {d : ℕ} (m n : Fin d → ℕ) (R : Type*) [Semiring R] :
    Matrix (Fin (∏ k : Fin (2 * d), matrixModeDims m n (interleavePerm d k)))
      (Fin (∏ k : Fin (2 * d), matrixModeDims m n k)) R :=
  permMatrix (matrixModeDims m n) (interleavePerm d) R

theorem pairedHypermatrixPsi_def {d : ℕ} (m n : Fin d → ℕ) (R : Type*) [Semiring R] :
    pairedHypermatrixPsi m n R = permMatrix (matrixModeDims m n) (interleavePerm d) R := by rfl

/-- Row orthogonality `Ψ * Ψᵀ = 1`. -/
@[simp, grind =] theorem pairedHypermatrixPsi_mul_transpose {d : ℕ} (m n : Fin d → ℕ)
    (R : Type*) [Semiring R] :
    pairedHypermatrixPsi m n R * Matrix.transpose (pairedHypermatrixPsi m n R) = 1 :=
  permMatrix_mul_transpose (matrixModeDims m n) (interleavePerm d) R

/-- Column orthogonality `Ψᵀ * Ψ = 1`. -/
@[simp, grind =] theorem transpose_mul_pairedHypermatrixPsi {d : ℕ} (m n : Fin d → ℕ)
    (R : Type*) [Semiring R] :
    Matrix.transpose (pairedHypermatrixPsi m n R) * pairedHypermatrixPsi m n R = 1 :=
  transpose_mul_permMatrix (matrixModeDims m n) (interleavePerm d) R

/-- `interleavePerm (s + 2)` fixes the first mode `0`. -/
theorem interleavePerm_succ_succ_zero (s : ℕ) : interleavePerm (s + 2) 0 = 0 := by
  ext; rw [interleavePerm_apply_val]; simp

/-- `interleavePerm (s + 2)` fixes the last mode `2 * s + 3`. -/
theorem interleavePerm_succ_succ_last (s : ℕ) :
    interleavePerm (s + 2) (Fin.last (2 * s + 3)) = Fin.last (2 * s + 3) := by
  ext
  rw [interleavePerm_apply_val]
  simp only [Fin.val_last]
  have hm : (2 * s + 3) % 2 = 1 := by
    rw [show 2 * s + 3 = 2 * (s + 1) + 1 by ring, Nat.mul_add_mod]
  have hd : (2 * s + 3) / 2 = s + 1 := by omega
  rw [hm, hd]
  omega

/-- Middle permutation `μ ∈ S_{2(s + 1)}` on the interior modes `(m_1, ..., m_{s+1}, n_0, ..., n_s)`
sending `2a ↦ (s + 1) + a` and `2a + 1 ↦ a`. -/
def middleInterleavePerm (s : ℕ) : Equiv.Perm (Fin (2 * (s + 1))) where
  toFun j := ⟨(1 - j.val % 2) * (s + 1) + j.val / 2, by
    have := j.isLt
    by_cases hp : j.val % 2 = 0
    · simp only [hp, Nat.sub_zero, one_mul]; omega
    · have hp1 : j.val % 2 = 1 := by omega
      simp only [hp1, Nat.sub_self, zero_mul, zero_add]; omega⟩
  invFun k :=
    if hk : k.val < s + 1 then ⟨2 * k.val + 1, by omega⟩
    else ⟨2 * (k.val - (s + 1)), by have := k.isLt; omega⟩
  left_inv j := by
    ext
    dsimp only
    by_cases hp : j.val % 2 = 0
    · simp only [hp, Nat.sub_zero, one_mul]
      split_ifs with hlt
      · omega
      · dsimp only; omega
    · have hp1 : j.val % 2 = 1 := by omega
      simp only [hp1, Nat.sub_self, zero_mul, zero_add]
      split_ifs with hlt
      · dsimp only; omega
      · have := j.isLt; omega
  right_inv k := by
    ext
    dsimp only
    split_ifs with hk
    · dsimp only
      have hm : (2 * k.val + 1) % 2 = 1 := Nat.mul_add_mod 2 k.val 1
      have hd : (2 * k.val + 1) / 2 = k.val := by omega
      rw [hm, hd]
      omega
    · dsimp only
      have hm : (2 * (k.val - (s + 1))) % 2 = 0 := Nat.mul_mod_right 2 _
      have hd : (2 * (k.val - (s + 1))) / 2 = k.val - (s + 1) := by omega
      rw [hm, hd]
      have := k.isLt
      omega

@[simp, grind =] theorem middleInterleavePerm_apply_val (s : ℕ) (j : Fin (2 * (s + 1))) :
    (middleInterleavePerm s j).val = (1 - j.val % 2) * (s + 1) + j.val / 2 := by
  dsimp [middleInterleavePerm]

/-- On the middle `2 * (s + 1)` indices `1, ..., 2 * s + 2`, `interleavePerm (s + 2)` shifts
`middleInterleavePerm s` by `1`. -/
theorem interleavePerm_succ_succ_mid (s : ℕ) (j : Fin (2 * (s + 1))) :
    (interleavePerm (s + 2) ⟨j.val + 1, by omega⟩).val = 1 + (middleInterleavePerm s j).val := by
  rw [interleavePerm_apply_val, middleInterleavePerm_apply_val]
  by_cases hpar : j.val % 2 = 0
  · have hmod : (j.val + 1) % 2 = 1 := by omega
    have hdiv : (j.val + 1) / 2 = j.val / 2 := by omega
    rw [hpar, hmod, hdiv]
    omega
  · have hmod1 : j.val % 2 = 1 := by omega
    have hmod2 : (j.val + 1) % 2 = 0 := by omega
    have hdiv : (j.val + 1) / 2 = j.val / 2 + 1 := by omega
    rw [hmod1, hmod2, hdiv]
    omega

private lemma matrixModeDims_even {d : ℕ} (m n : Fin d → ℕ) (s : Fin d) :
    matrixModeDims m n ⟨s.val, by omega⟩ = m s := by
  have h := Matrix.matrixModeDims_finProd (m := m) (n := n) 0 s
  simpa [finProdFinEquiv] using h

private lemma matrixModeDims_odd {d : ℕ} (m n : Fin d → ℕ) (s : Fin d) :
    matrixModeDims m n ⟨d + s.val, by omega⟩ = n s := by
  have h := Matrix.matrixModeDims_finProd (m := m) (n := n) 1 s
  have heq : (finProdFinEquiv (m := 2) (n := d) (1, s)) = ⟨d + s.val, by omega⟩ := by
    ext; simp [finProdFinEquiv]; omega
  rw [heq] at h
  simpa using h

/-- Interior mode dimensions `(m_1, ..., m_{s+1}, n_0, ..., n_s)` for `d = s + 2`. -/
def midDims {s : ℕ} (m n : Fin (s + 2) → ℕ) : Fin (2 * (s + 1)) → ℕ :=
  fun j ↦ matrixModeDims m n ⟨j.val + 1, by omega⟩

/-- Column-product splitting `∏ matrixModeDims = m_0 * ((∏ midDims) * n_{s+1})`. -/
theorem prod_matrixModeDims_succ_succ_col {s : ℕ} (m n : Fin (s + 2) → ℕ) :
    (∏ k : Fin (2 * (s + 2)), matrixModeDims m n k) =
      m 0 * ((∏ j : Fin (2 * (s + 1)), midDims m n j) * n (Fin.last (s + 1))) := by
  have h1 : (∏ k : Fin (2 * (s + 2)), matrixModeDims m n k) =
      matrixModeDims m n 0 * ∏ k : Fin (2 * s + 3), matrixModeDims m n k.succ :=
    Fin.prod_univ_succ (f := matrixModeDims m n)
  have h2 : (∏ k : Fin (2 * s + 3), matrixModeDims m n k.succ) =
      (∏ j : Fin (2 * (s + 1)), midDims m n j) *
        matrixModeDims m n (Fin.last (2 * s + 3)) :=
    Fin.prod_univ_castSucc (f := fun k : Fin (2 * s + 3) ↦ matrixModeDims m n k.succ)
  have hm0 : matrixModeDims m n 0 = m 0 := matrixModeDims_even m n 0
  have hnL : matrixModeDims m n (Fin.last (2 * s + 3)) = n (Fin.last (s + 1)) := by
    have hodd := matrixModeDims_odd m n (Fin.last (s + 1))
    convert hodd using 2
    ext; simp [Fin.val_last]; omega
  rw [h1, h2, hm0, hnL]

private lemma midDims_comp_middle (s : ℕ) (m n : Fin (s + 2) → ℕ) (j : Fin (2 * (s + 1))) :
    midDims m n (middleInterleavePerm s j) =
      matrixModeDims m n (interleavePerm (s + 2) ⟨j.val + 1, by omega⟩) := by
  dsimp only [midDims]
  congr 1
  ext
  exact (Nat.add_comm _ 1).trans (interleavePerm_succ_succ_mid s j).symm

/-- Row-product splitting
`∏ (matrixModeDims ∘ interleavePerm) = m_0 * ((∏ midDims ∘ μ) * n_{s+1})`. -/
theorem prod_matrixModeDims_succ_succ_row {s : ℕ} (m n : Fin (s + 2) → ℕ) :
    (∏ k : Fin (2 * (s + 2)), matrixModeDims m n (interleavePerm (s + 2) k)) =
      m 0 * ((∏ j : Fin (2 * (s + 1)), midDims m n (middleInterleavePerm s j)) *
        n (Fin.last (s + 1))) := by
  have h1 : (∏ k : Fin (2 * (s + 2)), matrixModeDims m n (interleavePerm (s + 2) k)) =
      matrixModeDims m n (interleavePerm (s + 2) 0) *
        ∏ k : Fin (2 * s + 3), matrixModeDims m n (interleavePerm (s + 2) k.succ) :=
    Fin.prod_univ_succ (f := fun k ↦ matrixModeDims m n (interleavePerm (s + 2) k))
  have h2 : (∏ k : Fin (2 * s + 3), matrixModeDims m n (interleavePerm (s + 2) k.succ)) =
      (∏ j : Fin (2 * (s + 1)), matrixModeDims m n (interleavePerm (s + 2) ⟨j.val + 1, by omega⟩)) *
        matrixModeDims m n (interleavePerm (s + 2) (Fin.last (2 * s + 3))) :=
    Fin.prod_univ_castSucc (f := fun k : Fin (2 * s + 3) ↦
      matrixModeDims m n (interleavePerm (s + 2) k.succ))
  have hm0 : matrixModeDims m n (interleavePerm (s + 2) 0) = m 0 := by
    rw [interleavePerm_succ_succ_zero]; exact matrixModeDims_even m n 0
  have hnL : matrixModeDims m n (interleavePerm (s + 2) (Fin.last (2 * s + 3))) =
      n (Fin.last (s + 1)) := by
    rw [interleavePerm_succ_succ_last]
    have hodd := matrixModeDims_odd m n (Fin.last (s + 1))
    convert hodd using 2
    ext; simp [Fin.val_last]; omega
  rw [h1, h2, hm0, hnL]
  simp_rw [midDims_comp_middle]

private lemma lexStride_succ_succ_zero {s : ℕ} (f : Fin (2 * (s + 2)) → ℕ) :
    lexStride f 0 = ∏ k : Fin (2 * s + 3), f k.succ := by
  rw [lexStride_zero]
  rfl

private lemma lexStride_succ_succ_mid {s : ℕ} (f : Fin (2 * (s + 2)) → ℕ)
    (j : Fin (2 * (s + 1))) :
    lexStride f ⟨j.val + 1, by omega⟩ =
      lexStride (fun i : Fin (2 * (s + 1)) ↦ f ⟨i.val + 1, by omega⟩) j *
        f (Fin.last (2 * s + 3)) := by
  rw [lexStride_def, lexStride_def, Finset.prod_filter, Finset.prod_filter]
  have h1 : (∏ i : Fin (2 * (s + 2)), if (⟨j.val + 1, by omega⟩ : Fin (2 * (s + 2))) < i then
      f i else 1) =
      (if (⟨j.val + 1, by omega⟩ : Fin (2 * (s + 2))) < 0 then f 0 else 1) *
        ∏ k : Fin (2 * s + 3),
          if (⟨j.val + 1, by omega⟩ : Fin (2 * (s + 2))) < k.succ then f k.succ else 1 :=
    Fin.prod_univ_succ (f := fun i : Fin (2 * (s + 2)) ↦
      if (⟨j.val + 1, by omega⟩ : Fin (2 * (s + 2))) < i then f i else 1)
  have hnot0 : ¬ (⟨j.val + 1, by omega⟩ : Fin (2 * (s + 2))) < 0 := by
    simp
  rw [h1, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot0), one_mul]
  have h2 : (∏ k : Fin (2 * s + 3),
      if (⟨j.val + 1, by omega⟩ : Fin (2 * (s + 2))) < k.succ then f k.succ else 1) =
      (∏ i : Fin (2 * (s + 1)),
        if (⟨j.val + 1, by omega⟩ : Fin (2 * (s + 2))) < ⟨i.val + 1, by omega⟩ then
          f ⟨i.val + 1, by omega⟩ else 1) *
        (if (⟨j.val + 1, by omega⟩ : Fin (2 * (s + 2))) < Fin.last (2 * s + 3) then
          f (Fin.last (2 * s + 3)) else 1) :=
    Fin.prod_univ_castSucc (f := fun k : Fin (2 * s + 3) ↦
      if (⟨j.val + 1, by omega⟩ : Fin (2 * (s + 2))) < k.succ then f k.succ else 1)
  have hlast : (⟨j.val + 1, by omega⟩ : Fin (2 * (s + 2))) < Fin.last (2 * s + 3) := by
    simp only [Fin.lt_def, Fin.val_last]; omega
  rw [h2, ite_eq_left_iff.mpr (fun h ↦ absurd hlast h)]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hlt : ((⟨j.val + 1, by omega⟩ : Fin (2 * (s + 2))) < ⟨i.val + 1, by omega⟩) ↔ j < i := by
    simp only [Fin.lt_def]; omega
  simp only [hlt]

private lemma lexStride_succ_succ_last {s : ℕ} (f : Fin (2 * (s + 2)) → ℕ) :
    lexStride f (Fin.last (2 * s + 3)) = 1 :=
  lexStride_last f

private lemma indexEncode_succ_succ {s : ℕ} (f : Fin (2 * (s + 2)) → ℕ)
    (idx : (k : Fin (2 * (s + 2))) → Fin (f k)) :
    (indexEncode f idx).val =
      (idx 0).val * ((∏ i : Fin (2 * (s + 1)), f ⟨i.val + 1, by omega⟩) *
        f (Fin.last (2 * s + 3))) +
      ((indexEncode (fun i : Fin (2 * (s + 1)) ↦ f ⟨i.val + 1, by omega⟩)
        (fun i ↦ idx ⟨i.val + 1, by omega⟩)).val * f (Fin.last (2 * s + 3)) +
        (idx (Fin.last (2 * s + 3))).val) := by
  simp only [indexEncode_apply, lexMultiIndexEquiv_val]
  have hsum0 : (∑ s_1 : Fin (2 * (s + 2)), (idx s_1).val * lexStride f s_1) =
      (idx 0).val * lexStride f 0 +
        ∑ k : Fin (2 * s + 3), (idx k.succ).val * lexStride f k.succ :=
    Fin.sum_univ_succ (f := fun s_1 : Fin (2 * (s + 2)) ↦ (idx s_1).val * lexStride f s_1)
  have hlast_eq : (Fin.last (2 * s + 2)).succ = Fin.last (2 * s + 3) := rfl
  have hsum1 : (∑ k : Fin (2 * s + 3), (idx k.succ).val * lexStride f k.succ) =
      (∑ i : Fin (2 * (s + 1)), (idx i.castSucc.succ).val * lexStride f i.castSucc.succ) +
        (idx (Fin.last (2 * s + 3))).val * lexStride f (Fin.last (2 * s + 3)) :=
    Fin.sum_univ_castSucc (n := 2 * (s + 1))
      (f := fun k : Fin (2 * (s + 1) + 1) ↦ (idx k.succ).val * lexStride f k.succ)
  rw [hsum0, hsum1, lexStride_succ_succ_zero, Fin.prod_univ_castSucc,
    lexStride_succ_succ_last, mul_one]
  have hmid : (∑ i : Fin (2 * (s + 1)),
      (idx i.castSucc.succ).val * lexStride f i.castSucc.succ) =
      (∑ i : Fin (2 * (s + 1)),
        (idx ⟨i.val + 1, by omega⟩).val *
          lexStride (fun i' : Fin (2 * (s + 1)) ↦ f ⟨i'.val + 1, by omega⟩) i) *
        f (Fin.last (2 * s + 3)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.castSucc.succ = ⟨i.val + 1, by omega⟩ := rfl
    rw [hi, lexStride_succ_succ_mid, mul_assoc]
  rw [hmid, hlast_eq]
  congr 1

private def idxSuccSucc {s : ℕ} (f : Fin (2 * (s + 2)) → ℕ)
    (x₀ : Fin (f 0))
    (xMid : (i : Fin (2 * (s + 1))) → Fin (f ⟨i.val + 1, by omega⟩))
    (xL : Fin (f (Fin.last (2 * s + 3)))) :
    (k : Fin (2 * (s + 2))) → Fin (f k) := fun k ↦
  if hk0 : k.val = 0 then
    Fin.cast (congrArg f (Fin.ext hk0.symm)) x₀
  else if hkL : k.val = 2 * s + 3 then
    Fin.cast (congrArg f (Fin.ext (by simp [Fin.val_last]; omega))) xL
  else
    Fin.cast (congrArg f (Fin.ext (by simp; omega))) (xMid ⟨k.val - 1, by omega⟩)

private lemma idxSuccSucc_zero {s : ℕ} (f : Fin (2 * (s + 2)) → ℕ)
    (x₀ : Fin (f 0)) (xMid : (i : Fin (2 * (s + 1))) → Fin (f ⟨i.val + 1, by omega⟩))
    (xL : Fin (f (Fin.last (2 * s + 3)))) :
    idxSuccSucc f x₀ xMid xL 0 = x₀ := by
  simp [idxSuccSucc]

private lemma idxSuccSucc_mid {s : ℕ} (f : Fin (2 * (s + 2)) → ℕ)
    (x₀ : Fin (f 0)) (xMid : (i : Fin (2 * (s + 1))) → Fin (f ⟨i.val + 1, by omega⟩))
    (xL : Fin (f (Fin.last (2 * s + 3)))) (i : Fin (2 * (s + 1))) :
    idxSuccSucc f x₀ xMid xL ⟨i.val + 1, by omega⟩ = xMid i := by
  have h1 : (⟨i.val + 1, by omega⟩ : Fin (2 * (s + 2))).val ≠ 0 := by dsimp; omega
  have h2 : (⟨i.val + 1, by omega⟩ : Fin (2 * (s + 2))).val ≠ 2 * s + 3 := by dsimp; omega
  simp only [idxSuccSucc, h1, h2, ↓reduceDIte]
  rfl

private lemma idxSuccSucc_last {s : ℕ} (f : Fin (2 * (s + 2)) → ℕ)
    (x₀ : Fin (f 0)) (xMid : (i : Fin (2 * (s + 1))) → Fin (f ⟨i.val + 1, by omega⟩))
    (xL : Fin (f (Fin.last (2 * s + 3)))) :
    idxSuccSucc f x₀ xMid xL (Fin.last (2 * s + 3)) = xL := by
  have h2 : (Fin.last (2 * s + 3)).val = 2 * s + 3 := Fin.val_last _
  simp only [idxSuccSucc, h2, ↓reduceDIte]
  rfl

/-- Boundary-mode Kronecker factorization `Ψ = I_{m₀} ⊗ W^μ ⊗ I_{n_{d-1}}` for `d = s + 2`. -/
theorem pairedHypermatrixPsi_middle_factor {s : ℕ} (m n : Fin (s + 2) → ℕ) (R : Type*)
    [Semiring R] :
    Matrix.reindex
        (finCongr (prod_matrixModeDims_succ_succ_row m n))
        (finCongr (prod_matrixModeDims_succ_succ_col m n))
        (pairedHypermatrixPsi m n R) =
      kroneckerReindex
        (1 : Matrix (Fin (m 0)) (Fin (m 0)) R)
        (kroneckerReindex
          (permMatrix (midDims m n) (middleInterleavePerm s) R)
          (1 : Matrix (Fin (n (Fin.last (s + 1)))) (Fin (n (Fin.last (s + 1)))) R)) := by
  ext r c
  obtain ⟨⟨r0, rRest⟩, hr⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨rMid, rL⟩, hr'⟩ := finProdFinEquiv.surjective rRest
  subst hr hr'
  obtain ⟨⟨c0, cRest⟩, hc⟩ := finProdFinEquiv.surjective c
  obtain ⟨⟨cMid, cL⟩, hc'⟩ := finProdFinEquiv.surjective cRest
  subst hc hc'
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, pairedHypermatrixPsi_def, permMatrix_apply,
    kroneckerReindex_apply_finProdFinEquiv, kroneckerReindex_apply_finProdFinEquiv,
    permMatrix_apply, Matrix.one_apply, Matrix.one_apply]
  let fRow := fun k : Fin (2 * (s + 2)) ↦ matrixModeDims m n (interleavePerm (s + 2) k)
  let fCol := matrixModeDims m n
  have hm0R : m 0 = fRow 0 := by
    dsimp only [fRow]; rw [interleavePerm_succ_succ_zero]; exact (matrixModeDims_even m n 0).symm
  have hm0C : m 0 = fCol 0 := (matrixModeDims_even m n 0).symm
  have hnLR : n (Fin.last (s + 1)) = fRow (Fin.last (2 * s + 3)) := by
    dsimp only [fRow]; rw [interleavePerm_succ_succ_last]
    have hodd := matrixModeDims_odd m n (Fin.last (s + 1))
    convert hodd.symm using 2; ext; simp [Fin.val_last]; omega
  have hnLC : n (Fin.last (s + 1)) = fCol (Fin.last (2 * s + 3)) := by
    have hodd := matrixModeDims_odd m n (Fin.last (s + 1))
    convert hodd.symm using 2; ext; simp [Fin.val_last]; omega
  have hmidR : (fun i : Fin (2 * (s + 1)) ↦ fRow ⟨i.val + 1, by omega⟩) =
      fun i ↦ midDims m n (middleInterleavePerm s i) :=
    funext fun i ↦ (midDims_comp_middle s m n i).symm
  have hmidC : (fun i : Fin (2 * (s + 1)) ↦ fCol ⟨i.val + 1, by omega⟩) = midDims m n := rfl
  obtain ⟨idxMidR, hidxMidR⟩ :=
    (indexEncode (fun i : Fin (2 * (s + 1)) ↦
      midDims m n (middleInterleavePerm s i))).surjective rMid
  obtain ⟨idxMidC, hidxMidC⟩ := (indexEncode (midDims m n)).surjective cMid
  have hRowEnc : (finCongr (prod_matrixModeDims_succ_succ_row m n)).symm
      (finProdFinEquiv (r0, finProdFinEquiv (rMid, rL))) =
      indexEncode fRow (idxSuccSucc fRow (finCongr hm0R r0)
        (fun i ↦ finCongr (congrFun hmidR i).symm (idxMidR i)) (finCongr hnLR rL)) := by
    ext
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
    rw [indexEncode_succ_succ, idxSuccSucc_zero, idxSuccSucc_last]
    simp only [Fin.val_cast]
    have hencMid : (indexEncode (fun i : Fin (2 * (s + 1)) ↦ fRow ⟨i.val + 1, by omega⟩)
        (fun i ↦ idxSuccSucc fRow (finCongr hm0R r0)
          (fun j ↦ finCongr (congrFun hmidR j).symm (idxMidR j)) (finCongr hnLR rL)
          ⟨i.val + 1, by omega⟩)).val = rMid.val := by
      rw [← hidxMidR]
      simp only [indexEncode_apply, lexMultiIndexEquiv_val, idxSuccSucc_mid, finCongr_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [hmidR]
    simp only [finCongr_apply] at hencMid
    have hprodMid : (∏ i : Fin (2 * (s + 1)), fRow ⟨i.val + 1, by omega⟩) =
        ∏ j : Fin (2 * (s + 1)), midDims m n (middleInterleavePerm s j) :=
      Finset.prod_congr rfl fun i _ ↦ congrFun hmidR i
    rw [hencMid, hprodMid, ← hnLR]
    ring
  have hColEnc : (finCongr (prod_matrixModeDims_succ_succ_col m n)).symm
      (finProdFinEquiv (c0, finProdFinEquiv (cMid, cL))) =
      indexEncode fCol (idxSuccSucc fCol (finCongr hm0C c0)
        (fun i ↦ finCongr (congrFun hmidC i).symm (idxMidC i)) (finCongr hnLC cL)) := by
    ext
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
    rw [indexEncode_succ_succ, idxSuccSucc_zero, idxSuccSucc_last]
    simp only [Fin.val_cast]
    have hencMid : (indexEncode (fun i : Fin (2 * (s + 1)) ↦ fCol ⟨i.val + 1, by omega⟩)
        (fun i ↦ idxSuccSucc fCol (finCongr hm0C c0)
          (fun j ↦ finCongr (congrFun hmidC j).symm (idxMidC j)) (finCongr hnLC cL)
          ⟨i.val + 1, by omega⟩)).val = cMid.val := by
      rw [← hidxMidC]
      simp only [indexEncode_apply, lexMultiIndexEquiv_val, idxSuccSucc_mid, finCongr_apply]
      rfl
    simp only [finCongr_apply] at hencMid
    rw [hencMid, ← hnLC]
    dsimp only [fCol, midDims]
    ring
  rw [hRowEnc, hColEnc]
  suffices hiff :
      (lexPermEquiv (matrixModeDims m n) (interleavePerm (s + 2)))
        (indexEncode fRow (idxSuccSucc fRow (finCongr hm0R r0)
          (fun j ↦ finCongr (congrFun hmidR j).symm (idxMidR j)) (finCongr hnLR rL))) =
      indexEncode fCol (idxSuccSucc fCol (finCongr hm0C c0)
        (fun j ↦ finCongr (congrFun hmidC j).symm (idxMidC j)) (finCongr hnLC cL)) ↔
      (r0 = c0 ∧ lexPermEquiv (midDims m n) (middleInterleavePerm s) rMid = cMid ∧ rL = cL) by
    simp only [hiff]
    by_cases h1 : r0 = c0 <;>
      by_cases h2 : lexPermEquiv (midDims m n) (middleInterleavePerm s) rMid = cMid <;>
      by_cases h3 : rL = cL <;> simp [h1, h2, h3]
  rw [← Equiv.eq_symm_apply, indexEncode_apply, indexEncode_apply,
    Matrix.lexPermEquiv_symm_lexMultiIndexEquiv, (lexMultiIndexEquiv fRow).apply_eq_iff_eq,
    ← hidxMidR, ← hidxMidC, ← Equiv.eq_symm_apply, indexEncode_apply, indexEncode_apply,
    Matrix.lexPermEquiv_symm_lexMultiIndexEquiv, (lexMultiIndexEquiv _).apply_eq_iff_eq]
  have hcol_val : ∀ {a b : Fin (2 * (s + 2))}, a = b →
      (idxSuccSucc fCol (finCongr hm0C c0)
        (fun j ↦ finCongr (congrFun hmidC j).symm (idxMidC j)) (finCongr hnLC cL) a).val =
      (idxSuccSucc fCol (finCongr hm0C c0)
        (fun j ↦ finCongr (congrFun hmidC j).symm (idxMidC j)) (finCongr hnLC cL) b).val := by
    rintro _ _ rfl; rfl
  constructor
  · intro hfun
    refine ⟨?_, ?_, ?_⟩
    · have h0 := congrArg Fin.val (congrFun hfun 0)
      rw [hcol_val (interleavePerm_succ_succ_zero s), idxSuccSucc_zero, idxSuccSucc_zero] at h0
      simp only [finCongr_apply, Fin.val_cast] at h0
      exact Fin.ext h0
    · funext j
      have hj := congrArg Fin.val (congrFun hfun ⟨j.val + 1, by omega⟩)
      have hpermj : interleavePerm (s + 2) ⟨j.val + 1, by omega⟩ =
          ⟨(middleInterleavePerm s j).val + 1, by omega⟩ :=
        Fin.ext ((interleavePerm_succ_succ_mid s j).trans (Nat.add_comm 1 _))
      rw [hcol_val hpermj, idxSuccSucc_mid, idxSuccSucc_mid] at hj
      simp only [finCongr_apply, Fin.val_cast] at hj
      exact Fin.ext hj
    · have hL := congrArg Fin.val (congrFun hfun (Fin.last (2 * s + 3)))
      rw [hcol_val (interleavePerm_succ_succ_last s), idxSuccSucc_last, idxSuccSucc_last] at hL
      simp only [finCongr_apply, Fin.val_cast] at hL
      exact Fin.ext hL
  · rintro ⟨rfl, hmidEq, rfl⟩
    funext k
    ext
    by_cases hk0 : k.val = 0
    · have hk0' : k = 0 := Fin.ext hk0
      subst hk0'
      rw [hcol_val (interleavePerm_succ_succ_zero s), idxSuccSucc_zero, idxSuccSucc_zero]
      rfl
    · by_cases hkL : k.val = 2 * s + 3
      · have hkL' : k = Fin.last (2 * s + 3) := Fin.ext (by simp [Fin.val_last]; omega)
        subst hkL'
        rw [hcol_val (interleavePerm_succ_succ_last s), idxSuccSucc_last, idxSuccSucc_last]
        rfl
      · let j : Fin (2 * (s + 1)) := ⟨k.val - 1, by omega⟩
        have hkj : k = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [hkj]
        have hpermj : interleavePerm (s + 2) ⟨j.val + 1, by omega⟩ =
            ⟨(middleInterleavePerm s j).val + 1, by omega⟩ :=
          Fin.ext ((interleavePerm_succ_succ_mid s j).trans (Nat.add_comm 1 _))
        rw [hcol_val hpermj, idxSuccSucc_mid, idxSuccSucc_mid]
        have hjv := congrArg Fin.val (congrFun hmidEq j)
        simpa [finCongr_apply] using hjv

end PairedHypermatrixDefAndPsi

/-! ### 2. Vectorization Conversion Lemma and Paired KPD Solvability -/

section VectorConversionAndSolvability

/-- Vectorization conversion lemma: `V(B ⊗_d C) = Ψ *ᵥ (V(B) ⊗ V(C))` up to canonical
dimension casts. -/
theorem vectorForm_pairedKron {d : ℕ} {m n : Fin d → ℕ} {R : Type*} [Semiring R]
    (B : Hypermatrix m R) (C : Hypermatrix n R) :
    vectorForm (pairedKron B C) ∘ ⇑(finCongr (prod_matrixModeDims_comp_interleave m n)) =
      (pairedHypermatrixPsi m n R) *ᵥ
        (Matrix.vecKronecker (vectorForm B) (vectorForm C) ∘
          ⇑(finCongr (prod_matrixModeDims m n))) := by
  let M : Matrix (Fin (∏ i, m i)) (Fin (∏ j, n j)) R :=
    Matrix.of fun a b ↦ B ((lexMultiIndexEquiv m).symm a) * C ((lexMultiIndexEquiv n).symm b)
  have hinter : interleavePerm d = matrixShufflePerm d := interleavePerm_def d
  ext r
  let r' : Fin (∏ k, matrixModeDims m n (matrixShufflePerm d k)) :=
    finCongr (by rw [hinter]) r
  have h := Matrix.kroneckerPermMatrix_mulVec_lexRowMatrixEquiv m n M r'
  have hL : (Matrix.matrixShuffledVecFlatEquiv m n R M
      (finCongr (prod_matrixModeDims_comp_shuffle m n) r')) =
      (vectorForm (pairedKron B C) ∘
        ⇑(finCongr (prod_matrixModeDims_comp_interleave m n))) r := by
    rw [Function.comp_apply, matrixShuffledVecFlatEquiv_apply, matrixShuffledVecEquiv_apply,
      vectorForm_apply]
    simp only [M, of_apply, pairedKron_apply, doubleIndexDecode_apply, indexDecode_def,
      Equiv.symm_apply_apply]
    congr 2
  have hpsi_apply : ((pairedHypermatrixPsi m n R) *ᵥ
        (Matrix.vecKronecker (vectorForm B) (vectorForm C) ∘
          ⇑(finCongr (prod_matrixModeDims m n)))) r =
      Matrix.vecKronecker (vectorForm B) (vectorForm C)
        (finCongr (prod_matrixModeDims m n)
          (Matrix.lexPermEquiv (matrixModeDims m n) (interleavePerm d) r)) := by
    rw [pairedHypermatrixPsi_def, permMatrix_def, Matrix.kroneckerPermMatrix_mulVec_apply,
      Function.comp_apply]
  rw [Matrix.kroneckerPermMatrix_mulVec_apply, Function.comp_apply] at h
  have hperm_aux : ∀ (σ : Equiv.Perm (Fin (2 * d))) (hσ : interleavePerm d = σ),
      Matrix.lexPermEquiv (matrixModeDims m n) σ (finCongr (by rw [hσ]) r) =
        Matrix.lexPermEquiv (matrixModeDims m n) (interleavePerm d) r := by
    rintro _ rfl; rfl
  have hperm : Matrix.lexPermEquiv (matrixModeDims m n) (matrixShufflePerm d) r' =
      Matrix.lexPermEquiv (matrixModeDims m n) (interleavePerm d) r :=
    hperm_aux (matrixShufflePerm d) hinter
  rw [hperm] at h
  have hR : Matrix.lexRowMatrixEquiv (∏ i, m i) (∏ j, n j) R M
      (finCongr (prod_matrixModeDims m n)
        (Matrix.lexPermEquiv (matrixModeDims m n) (interleavePerm d) r)) =
      Matrix.vecKronecker (vectorForm B) (vectorForm C)
        (finCongr (prod_matrixModeDims m n)
          (Matrix.lexPermEquiv (matrixModeDims m n) (interleavePerm d) r)) := by
    rw [lexRowMatrixEquiv_apply, Matrix.vecKronecker_apply]
    simp only [M, of_apply, vectorForm_apply, indexDecode_def]
  exact (hL.symm.trans (h.symm.trans hR)).trans hpsi_apply.symm

/-- Transposed vectorization conversion lemma: `Ψᵀ *ᵥ V(B ⊗_d C) = V(B) ⊗ V(C)` up to
canonical dimension casts. -/
theorem transpose_mulVec_vectorForm_pairedKron {d : ℕ} {m n : Fin d → ℕ} {R : Type*} [Semiring R]
    (B : Hypermatrix m R) (C : Hypermatrix n R) :
    Matrix.transpose (pairedHypermatrixPsi m n R) *ᵥ
        (vectorForm (pairedKron B C) ∘
          ⇑(finCongr (prod_matrixModeDims_comp_interleave m n))) =
      Matrix.vecKronecker (vectorForm B) (vectorForm C) ∘
        ⇑(finCongr (prod_matrixModeDims m n)) := by
  rw [vectorForm_pairedKron B C, Matrix.mulVec_mulVec, transpose_mul_pairedHypermatrixPsi,
    Matrix.one_mulVec]

/-- Arithmetic dimension identity `∏ s, ![∏ i, m i, ∏ j, n j] s = ∏ k, matrixModeDims m n k`. -/
theorem psi_paired_cast_eq {d : ℕ} (m n : Fin d → ℕ) :
    (∏ s : Fin 2, (![∏ i, m i, ∏ j, n j] : Fin 2 → ℕ) s) =
      ∏ k : Fin (2 * d), matrixModeDims m n k :=
  (Fin.prod_univ_two ![∏ i, m i, ∏ j, n j]).trans (prod_matrixModeDims m n).symm

/-- Permuted vectorization `Ψᵀ *ᵥ V(A)` cast onto `Fin (∏ s, ![∏ i, m i, ∏ j, n j] s)`. -/
def pairedShuffledVec {d : ℕ} {m n : Fin d → ℕ} {R : Type*} [Semiring R]
    (A : Hypermatrix (fun k ↦ m k * n k) R) :
    Fin (∏ s : Fin 2, (![∏ i, m i, ∏ j, n j] : Fin 2 → ℕ) s) → R :=
  (Matrix.transpose (pairedHypermatrixPsi m n R) *ᵥ
    (vectorForm A ∘ ⇑(finCongr (prod_matrixModeDims_comp_interleave m n)))) ∘
    ⇑(finCongr (psi_paired_cast_eq m n))

theorem pairedShuffledVec_def {d : ℕ} {m n : Fin d → ℕ} {R : Type*} [Semiring R]
    (A : Hypermatrix (fun k ↦ m k * n k) R) :
    pairedShuffledVec A =
      (Matrix.transpose (pairedHypermatrixPsi m n R) *ᵥ
        (vectorForm A ∘ ⇑(finCongr (prod_matrixModeDims_comp_interleave m n)))) ∘
        ⇑(finCongr (psi_paired_cast_eq m n)) := by rfl

@[simp, grind =] theorem pairedShuffledVec_apply {d : ℕ} {m n : Fin d → ℕ} {R : Type*}
    [Semiring R] (A : Hypermatrix (fun k ↦ m k * n k) R)
    (k : Fin (∏ s : Fin 2, (![∏ i, m i, ∏ j, n j] : Fin 2 → ℕ) s)) :
    pairedShuffledVec A k =
      (Matrix.transpose (pairedHypermatrixPsi m n R) *ᵥ
        (vectorForm A ∘ ⇑(finCongr (prod_matrixModeDims_comp_interleave m n))))
        (finCongr (psi_paired_cast_eq m n) k) := by rfl

/-- Injectivity of `pairedShuffledVec`. -/
theorem pairedShuffledVec_injective {d : ℕ} {m n : Fin d → ℕ} {R : Type*} [Semiring R] :
    Function.Injective (pairedShuffledVec (m := m) (n := n) (R := R)) := by
  intro A₁ A₂ h
  have h1 : Matrix.transpose (pairedHypermatrixPsi m n R) *ᵥ
      (vectorForm A₁ ∘ ⇑(finCongr (prod_matrixModeDims_comp_interleave m n))) =
      Matrix.transpose (pairedHypermatrixPsi m n R) *ᵥ
        (vectorForm A₂ ∘ ⇑(finCongr (prod_matrixModeDims_comp_interleave m n))) := by
    ext v
    have hv := congrFun h ((finCongr (psi_paired_cast_eq m n)).symm v)
    simpa [pairedShuffledVec_apply] using hv
  have h2 := congrArg (pairedHypermatrixPsi m n R *ᵥ ·) h1
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, pairedHypermatrixPsi_mul_transpose,
    Matrix.one_mulVec, Matrix.one_mulVec] at h2
  have hv : vectorForm A₁ = vectorForm A₂ := by
    ext u
    have hu := congrFun h2 ((finCongr (prod_matrixModeDims_comp_interleave m n)).symm u)
    simpa using hu
  rw [vectorForm_def] at hv
  exact (lexVecEquiv _ R).injective hv

/-- Nonvanishing of `pairedShuffledVec` for nonzero hypermatrices `A ≠ 0`. -/
theorem pairedShuffledVec_ne_zero {d : ℕ} {m n : Fin d → ℕ} {R : Type*} [Semiring R]
    {A : Hypermatrix (fun k ↦ m k * n k) R} (hA : A ≠ 0) :
    pairedShuffledVec A ≠ 0 := by
  intro h0
  apply hA
  apply pairedShuffledVec_injective
  rw [h0]
  ext k
  simp [pairedShuffledVec_apply, vectorForm_def]

/-- Main solvability theorem for paired hypermatrix KPD: `A` admits a paired KPD with respect
to `(m, n)` if and only if `Ψᵀ *ᵥ V(A)` is a 2-factor hypervector of dimensions
`![∏ i, m i, ∏ j, n j]`. -/
theorem isPairedHypermatrixKPD_iff_vecDecomp {d : ℕ} {m n : Fin d → ℕ} {R : Type*}
    [CommSemiring R] (A : Hypermatrix (fun k ↦ m k * n k) R) :
    IsPairedHypermatrixKPD A ↔
      IsHypervector (n := ![∏ i, m i, ∏ j, n j]) (pairedShuffledVec A) := by
  rw [isPairedHypermatrixKPD_iff, isHypervector_iff]
  constructor
  · rintro ⟨B, C, rfl⟩
    refine ⟨fun s ↦ match s with | 0 => vectorForm B | 1 => vectorForm C, ?_⟩
    ext k
    rw [pairedShuffledVec_apply, transpose_mulVec_vectorForm_pairedKron, Function.comp_apply,
      finCongr_apply, finCongr_apply, Fin.cast_cast, Matrix.iteratedSemiTensorVec_fin_two,
      Matrix.vecKronecker_apply, Matrix.vecKronecker_apply]
    rfl
  · rintro ⟨x, hx⟩
    let B : Hypermatrix m R := (lexVecEquiv m R).symm (x 0)
    let C : Hypermatrix n R := (lexVecEquiv n R).symm (x 1)
    refine ⟨B, C, pairedShuffledVec_injective ?_⟩
    have hB : vectorForm B = x 0 := by
      rw [vectorForm_def]; exact (lexVecEquiv m R).apply_symm_apply _
    have hC : vectorForm C = x 1 := by
      rw [vectorForm_def]; exact (lexVecEquiv n R).apply_symm_apply _
    rw [hx]
    ext k
    rw [pairedShuffledVec_apply, transpose_mulVec_vectorForm_pairedKron, Function.comp_apply,
      finCongr_apply, finCongr_apply, Fin.cast_cast, Matrix.iteratedSemiTensorVec_fin_two,
      Matrix.vecKronecker_apply, Matrix.vecKronecker_apply, hB, hC]
    rfl

/-- Left factor hypermatrix `B : Hypermatrix m K` reconstructed by MDA from
`pairedShuffledVec A`. -/
noncomputable def mdaHypermatrixLeft {d : ℕ} {m n : Fin d → ℕ} {K : Type*} [Field K]
    (A : Hypermatrix (fun k ↦ m k * n k) K) (hA : A ≠ 0) : Hypermatrix m K :=
  (lexVecEquiv m K).symm
    (Matrix.mdaMonicFactors (pairedShuffledVec A) (pairedShuffledVec_ne_zero hA) 0)

theorem mdaHypermatrixLeft_def {d : ℕ} {m n : Fin d → ℕ} {K : Type*} [Field K]
    (A : Hypermatrix (fun k ↦ m k * n k) K) (hA : A ≠ 0) :
    mdaHypermatrixLeft A hA =
      (lexVecEquiv m K).symm
        (Matrix.mdaMonicFactors (pairedShuffledVec A) (pairedShuffledVec_ne_zero hA) 0) := by rfl

/-- Right factor hypermatrix `C : Hypermatrix n K` reconstructed by MDA from
`pairedShuffledVec A`. -/
noncomputable def mdaHypermatrixRight {d : ℕ} {m n : Fin d → ℕ} {K : Type*} [Field K]
    (A : Hypermatrix (fun k ↦ m k * n k) K) (hA : A ≠ 0) : Hypermatrix n K :=
  (lexVecEquiv n K).symm
    (Matrix.mdaMonicFactors (pairedShuffledVec A) (pairedShuffledVec_ne_zero hA) 1)

theorem mdaHypermatrixRight_def {d : ℕ} {m n : Fin d → ℕ} {K : Type*} [Field K]
    (A : Hypermatrix (fun k ↦ m k * n k) K) (hA : A ≠ 0) :
    mdaHypermatrixRight A hA =
      (lexVecEquiv n K).symm
        (Matrix.mdaMonicFactors (pairedShuffledVec A) (pairedShuffledVec_ne_zero hA) 1) := by rfl

private lemma vectorForm_mdaHypermatrixLeft {d : ℕ} {m n : Fin d → ℕ} {K : Type*} [Field K]
    (A : Hypermatrix (fun k ↦ m k * n k) K) (hA : A ≠ 0) :
    vectorForm (mdaHypermatrixLeft A hA) =
      Matrix.mdaMonicFactors (pairedShuffledVec A) (pairedShuffledVec_ne_zero hA) 0 := by
  rw [vectorForm_def, mdaHypermatrixLeft_def]
  exact (lexVecEquiv m K).apply_symm_apply _

private lemma vectorForm_mdaHypermatrixRight {d : ℕ} {m n : Fin d → ℕ} {K : Type*} [Field K]
    (A : Hypermatrix (fun k ↦ m k * n k) K) (hA : A ≠ 0) :
    vectorForm (mdaHypermatrixRight A hA) =
      Matrix.mdaMonicFactors (pairedShuffledVec A) (pairedShuffledVec_ne_zero hA) 1 := by
  rw [vectorForm_def, mdaHypermatrixRight_def]
  exact (lexVecEquiv n K).apply_symm_apply _

private lemma vectorForm_smul {d : ℕ} {q : Fin d → ℕ} {R : Type*} [Semiring R]
    (c : R) (A : Hypermatrix q R) : vectorForm (c • A) = c • vectorForm A := by
  ext k; simp [vectorForm_apply]

private lemma pairedKron_smul_left {d : ℕ} {m n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (c : R) (B : Hypermatrix m R) (C : Hypermatrix n R) :
    pairedKron (c • B) C = c • pairedKron B C := by
  ext idx; simp [pairedKron_apply, mul_assoc]

/-- Constructive MDA criterion for paired hypermatrix KPD over a field `K` (`A ≠ 0`). -/
theorem isPairedHypermatrixKPD_iff_mda {d : ℕ} {m n : Fin d → ℕ} {K : Type*} [Field K]
    {A : Hypermatrix (fun k ↦ m k * n k) K} (hA : A ≠ 0) :
    IsPairedHypermatrixKPD A ↔
      A = headVal (pairedShuffledVec A) (pairedShuffledVec_ne_zero hA) •
        pairedKron (mdaHypermatrixLeft A hA) (mdaHypermatrixRight A hA) := by
  constructor
  · intro hdec
    have hVdec : IsHypervector (n := ![∏ i, m i, ∏ j, n j]) (pairedShuffledVec A) :=
      (isPairedHypermatrixKPD_iff_vecDecomp A).mp hdec
    have hVdec' : Matrix.IsKroneckerDecomposableVec (pairedShuffledVec A) := by
      rwa [← isHypervector_def]
    have hmda := (Matrix.isKroneckerDecomposableVec_iff_mda (by decide : 0 < 2)
      (pairedShuffledVec_ne_zero hA)).mp hVdec'
    rw [← headVal_eq_vecHeadVal] at hmda
    apply pairedShuffledVec_injective
    have hrhs : pairedShuffledVec
        (headVal (pairedShuffledVec A) (pairedShuffledVec_ne_zero hA) •
          pairedKron (mdaHypermatrixLeft A hA) (mdaHypermatrixRight A hA)) =
        headVal (pairedShuffledVec A) (pairedShuffledVec_ne_zero hA) •
          Matrix.iteratedSemiTensorVec
            (Matrix.mdaMonicFactors (pairedShuffledVec A) (pairedShuffledVec_ne_zero hA)) := by
      ext k
      rw [pairedShuffledVec_apply, vectorForm_smul, Pi.smul_apply, smul_eq_mul]
      change (Matrix.transpose (pairedHypermatrixPsi m n K) *ᵥ
          (headVal (pairedShuffledVec A) (pairedShuffledVec_ne_zero hA) •
            (vectorForm (pairedKron (mdaHypermatrixLeft A hA) (mdaHypermatrixRight A hA)) ∘
              ⇑(finCongr (prod_matrixModeDims_comp_interleave m n)))))
          (finCongr (psi_paired_cast_eq m n) k) = _
      rw [Matrix.mulVec_smul, transpose_mulVec_vectorForm_pairedKron, Pi.smul_apply,
        smul_eq_mul, Function.comp_apply, finCongr_apply, finCongr_apply, Fin.cast_cast,
        Matrix.iteratedSemiTensorVec_fin_two, Matrix.vecKronecker_apply,
        Matrix.vecKronecker_apply, vectorForm_mdaHypermatrixLeft,
        vectorForm_mdaHypermatrixRight]
      rfl
    exact hmda.trans hrhs.symm
  · intro h
    rw [h, ← pairedKron_smul_left]
    exact ⟨_, _, rfl⟩

/-- Uniqueness of monic paired hypermatrix KPD over a field `K`: if `A ≠ 0` is paired KPD, there
is a unique pair `(B, C)` whose vector forms are monic such that
`A = headVal (pairedShuffledVec A) _ • pairedKron B C`. -/
theorem existsUnique_monic_pairedHypermatrixKPD {d : ℕ} {m n : Fin d → ℕ} {K : Type*} [Field K]
    {A : Hypermatrix (fun k ↦ m k * n k) K} (hA : A ≠ 0) (hdec : IsPairedHypermatrixKPD A) :
    ∃! pBC : Hypermatrix m K × Hypermatrix n K,
      (∃ hB : vectorForm pBC.1 ≠ 0, IsMonic (vectorForm pBC.1) hB) ∧
      (∃ hC : vectorForm pBC.2 ≠ 0, IsMonic (vectorForm pBC.2) hC) ∧
      A = headVal (pairedShuffledVec A) (pairedShuffledVec_ne_zero hA) •
        pairedKron pBC.1 pBC.2 := by
  have hV := pairedShuffledVec_ne_zero hA
  have hm0 : ∃ h0 : vectorForm (mdaHypermatrixLeft A hA) ≠ 0,
      IsMonic (vectorForm (mdaHypermatrixLeft A hA)) h0 := by
    let f0 : Fin (∏ s, m s) → K := Matrix.mdaMonicFactors (pairedShuffledVec A) hV 0
    have hv0 : vectorForm (mdaHypermatrixLeft A hA) = f0 := vectorForm_mdaHypermatrixLeft A hA
    have hf0_ne : f0 ≠ 0 := Matrix.mdaMonicFactors_ne_zero hV 0
    have hne0 : vectorForm (mdaHypermatrixLeft A hA) ≠ 0 := hv0 ▸ hf0_ne
    refine ⟨hne0, ?_⟩
    rw [isMonic_iff, headVal_eq_vecHeadVal, Matrix.vecHeadVal_def]
    have hm_vec : f0 (Matrix.vecHeadIndex f0 hf0_ne) = 1 :=
      (Matrix.vecHeadVal_def f0 hf0_ne).symm.trans (Matrix.vecHeadVal_mdaMonicFactors hV 0)
    have hhead : Matrix.vecHeadIndex (vectorForm (mdaHypermatrixLeft A hA)) hne0 =
        Matrix.vecHeadIndex f0 hf0_ne := by
      rw [Matrix.vecHeadIndex_eq_iff]
      refine ⟨?_, fun j hj ↦ ?_⟩
      · have hne_val := Matrix.vecHeadVal_ne_zero hf0_ne
        rw [Matrix.vecHeadVal_def] at hne_val
        rw [hv0]; exact hne_val
      · rw [hv0]; exact Matrix.eq_zero_of_lt_vecHeadIndex hf0_ne hj
    rw [hhead]
    exact (congrFun hv0 _).trans hm_vec
  have hm1 : ∃ h1 : vectorForm (mdaHypermatrixRight A hA) ≠ 0,
      IsMonic (vectorForm (mdaHypermatrixRight A hA)) h1 := by
    let f1 : Fin (∏ s, n s) → K := Matrix.mdaMonicFactors (pairedShuffledVec A) hV 1
    have hv1 : vectorForm (mdaHypermatrixRight A hA) = f1 := vectorForm_mdaHypermatrixRight A hA
    have hf1_ne : f1 ≠ 0 := Matrix.mdaMonicFactors_ne_zero hV 1
    have hne1 : vectorForm (mdaHypermatrixRight A hA) ≠ 0 := hv1 ▸ hf1_ne
    refine ⟨hne1, ?_⟩
    rw [isMonic_iff, headVal_eq_vecHeadVal, Matrix.vecHeadVal_def]
    have hm_vec : f1 (Matrix.vecHeadIndex f1 hf1_ne) = 1 :=
      (Matrix.vecHeadVal_def f1 hf1_ne).symm.trans (Matrix.vecHeadVal_mdaMonicFactors hV 1)
    have hhead : Matrix.vecHeadIndex (vectorForm (mdaHypermatrixRight A hA)) hne1 =
        Matrix.vecHeadIndex f1 hf1_ne := by
      rw [Matrix.vecHeadIndex_eq_iff]
      refine ⟨?_, fun j hj ↦ ?_⟩
      · have hne_val := Matrix.vecHeadVal_ne_zero hf1_ne
        rw [Matrix.vecHeadVal_def] at hne_val
        rw [hv1]; exact hne_val
      · rw [hv1]; exact Matrix.eq_zero_of_lt_vecHeadIndex hf1_ne hj
    rw [hhead]
    exact (congrFun hv1 _).trans hm_vec
  refine ⟨(mdaHypermatrixLeft A hA, mdaHypermatrixRight A hA),
    ⟨hm0, hm1, (isPairedHypermatrixKPD_iff_mda hA).mp hdec⟩, ?_⟩
  rintro ⟨B, C⟩ ⟨⟨hB, hmB⟩, ⟨hC, hmC⟩, hBC⟩
  have hVdec : IsHypervector (n := ![∏ i, m i, ∏ j, n j]) (pairedShuffledVec A) :=
    (isPairedHypermatrixKPD_iff_vecDecomp A).mp hdec
  obtain ⟨x, _, huniq⟩ := existsUnique_monic_decomp hV hVdec
  let y : (s : Fin 2) → Fin (![∏ i, m i, ∏ j, n j] s) → K
    | 0 => vectorForm B
    | 1 => vectorForm C
  have hmon : ∀ s : Fin 2, ∃ hys : y s ≠ 0, IsMonic (y s) hys
    | 0 => ⟨hB, hmB⟩
    | 1 => ⟨hC, hmC⟩
  have hVy : pairedShuffledVec A =
      headVal (pairedShuffledVec A) hV • Matrix.iteratedSemiTensorVec y := by
    have hA' := congrArg pairedShuffledVec hBC
    ext k
    have hk := congrFun hA' k
    rw [pairedShuffledVec_apply] at hk
    change _ = (Matrix.transpose (pairedHypermatrixPsi m n K) *ᵥ
        (vectorForm (headVal (pairedShuffledVec A) hV • pairedKron B C) ∘
          ⇑(finCongr (prod_matrixModeDims_comp_interleave m n))))
        (finCongr (psi_paired_cast_eq m n) k) at hk
    rw [vectorForm_smul] at hk
    change _ = (Matrix.transpose (pairedHypermatrixPsi m n K) *ᵥ
        (headVal (pairedShuffledVec A) hV •
          (vectorForm (pairedKron B C) ∘
            ⇑(finCongr (prod_matrixModeDims_comp_interleave m n)))))
        (finCongr (psi_paired_cast_eq m n) k) at hk
    rw [Matrix.mulVec_smul, transpose_mulVec_vectorForm_pairedKron, Pi.smul_apply,
      smul_eq_mul, Function.comp_apply, finCongr_apply, finCongr_apply, Fin.cast_cast] at hk
    rw [pairedShuffledVec_apply, finCongr_apply, hk, Pi.smul_apply, smul_eq_mul,
      Matrix.iteratedSemiTensorVec_fin_two, Matrix.vecKronecker_apply, Matrix.vecKronecker_apply,
      finCongr_apply]
    rfl
  have hm_mda : ∀ s : Fin 2, ∃ hs : Matrix.mdaMonicFactors (pairedShuffledVec A) hV s ≠ 0,
      IsMonic (Matrix.mdaMonicFactors (pairedShuffledVec A) hV s) hs := fun s ↦
    ⟨Matrix.mdaMonicFactors_ne_zero hV s, by
      rw [isMonic_iff, headVal_eq_vecHeadVal]
      exact Matrix.vecHeadVal_mdaMonicFactors hV s⟩
  have hV_mda : pairedShuffledVec A = headVal (pairedShuffledVec A) hV •
      Matrix.iteratedSemiTensorVec (Matrix.mdaMonicFactors (pairedShuffledVec A) hV) := by
    rw [headVal_eq_vecHeadVal]
    exact (Matrix.isKroneckerDecomposableVec_iff_mda (by decide : 0 < 2) hV).mp
      (isHypervector_def (n := ![∏ i, m i, ∏ j, n j]) (R := K) ▸ hVdec)
  have hyeq : y = Matrix.mdaMonicFactors (pairedShuffledVec A) hV :=
    (huniq y ⟨hmon, hVy⟩).trans (huniq _ ⟨hm_mda, hV_mda⟩).symm
  refine Prod.ext ?_ ?_ <;> dsimp only
  · have hy0 : vectorForm B = Matrix.mdaMonicFactors (pairedShuffledVec A) hV 0 := congrFun hyeq 0
    rw [vectorForm_def] at hy0
    rw [mdaHypermatrixLeft_def]
    exact (lexVecEquiv m K).injective (hy0.trans ((lexVecEquiv m K).apply_symm_apply _).symm)
  · have hy1 : vectorForm C = Matrix.mdaMonicFactors (pairedShuffledVec A) hV 1 := congrFun hyeq 1
    rw [vectorForm_def] at hy1
    rw [mdaHypermatrixRight_def]
    exact (lexVecEquiv n K).injective (hy1.trans ((lexVecEquiv n K).apply_symm_apply _).symm)

end VectorConversionAndSolvability

/-! ### 3. Least-Squares Error Isometry, Finite-Sum Decomposition, and Dummy Padding -/

section LeastSquaresFiniteSumAndDummy

private lemma dotProduct_finCongr {a b : ℕ} {R : Type*} [CommSemiring R] (h : a = b)
    (u v : Fin b → R) :
    dotProduct (u ∘ finCongr h) (v ∘ finCongr h) = dotProduct u v := by
  simp only [dotProduct, Function.comp_apply]
  exact (finCongr h).sum_comp fun x ↦ u x * v x

/-- Euclidean least-squares error isometry under `Ψᵀ` (`\label{rkd.4.2.4}` (ii)): approximating
`A` by `c • pairedKron B C` has the same squared residual
norm as approximating `Ψᵀ *ᵥ V(A)` by `c • (V(B) ⊗ V(C))`. -/
theorem pairedKron_sub_dotProduct {d : ℕ} {m n : Fin d → ℕ} {R : Type*} [CommRing R]
    (A : Hypermatrix (fun k ↦ m k * n k) R) (c : R)
    (B : Hypermatrix m R) (C : Hypermatrix n R) :
    let r := vectorForm (A - c • pairedKron B C)
    let v := pairedShuffledVec A -
      c • (Matrix.vecKronecker (vectorForm B) (vectorForm C) ∘
        ⇑(finCongr (Fin.prod_univ_two ![∏ i, m i, ∏ j, n j])))
    dotProduct r r = dotProduct v v := by
  intro r v
  have hrv : v = (Matrix.transpose (pairedHypermatrixPsi m n R) *ᵥ
      (r ∘ ⇑(finCongr (prod_matrixModeDims_comp_interleave m n)))) ∘
        ⇑(finCongr (psi_paired_cast_eq m n)) := by
    ext k
    have hr_sub : r = vectorForm A - c • vectorForm (pairedKron B C) := by
      ext u; simp [r, vectorForm_apply]
    simp only [v, pairedShuffledVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply]
    have hcomp : r ∘ ⇑(finCongr (prod_matrixModeDims_comp_interleave m n)) =
        (vectorForm A ∘ ⇑(finCongr (prod_matrixModeDims_comp_interleave m n))) -
        c • (vectorForm (pairedKron B C) ∘
          ⇑(finCongr (prod_matrixModeDims_comp_interleave m n))) := by
      ext u; simp [hr_sub, finCongr_apply]
    have hlin : (Matrix.transpose (pairedHypermatrixPsi m n R) *ᵥ
        (r ∘ ⇑(finCongr (prod_matrixModeDims_comp_interleave m n))))
        (finCongr (psi_paired_cast_eq m n) k) =
        (Matrix.transpose (pairedHypermatrixPsi m n R) *ᵥ
          (vectorForm A ∘ ⇑(finCongr (prod_matrixModeDims_comp_interleave m n))))
          (finCongr (psi_paired_cast_eq m n) k) -
        c * (Matrix.transpose (pairedHypermatrixPsi m n R) *ᵥ
          (vectorForm (pairedKron B C) ∘
            ⇑(finCongr (prod_matrixModeDims_comp_interleave m n))))
          (finCongr (psi_paired_cast_eq m n) k) := by
      rw [hcomp, Matrix.mulVec_sub, Matrix.mulVec_smul]
      rfl
    rw [hlin, transpose_mulVec_vectorForm_pairedKron]
    simp only [Function.comp_apply, finCongr_apply, Fin.cast_cast]
    rfl
  rw [hrv, dotProduct_finCongr, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    Matrix.mulVec_mulVec, pairedHypermatrixPsi_mul_transpose, Matrix.one_mulVec,
    dotProduct_finCongr]

/-- Exact finite-sum reconstruction (`\label{rkd.4.2.4}` (ii)): if
`pairedShuffledVec A` is a finite sum of Kronecker products `V_b(r) ⊗ V_c(r)`, then `A` is
the corresponding finite sum of paired Kronecker products `B(r) ⊗_d C(r)`. -/
theorem pairedKron_finiteSum_of_vecSum {d : ℕ} {m n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    {ι : Type*} (s : Finset ι)
    (A : Hypermatrix (fun k ↦ m k * n k) R)
    (Vb : ι → Fin (∏ i, m i) → R) (Vc : ι → Fin (∏ j, n j) → R)
    (hsum : pairedShuffledVec A = ∑ t ∈ s,
      Matrix.vecKronecker (Vb t) (Vc t) ∘
        ⇑(finCongr (Fin.prod_univ_two ![∏ i, m i, ∏ j, n j]))) :
    A = ∑ t ∈ s, pairedKron ((lexVecEquiv m R).symm (Vb t)) ((lexVecEquiv n R).symm (Vc t)) := by
  apply pairedShuffledVec_injective
  rw [hsum]
  ext k
  rw [pairedShuffledVec_apply, Finset.sum_apply]
  have hvsum : vectorForm (∑ t ∈ s, pairedKron ((lexVecEquiv m R).symm (Vb t))
      ((lexVecEquiv n R).symm (Vc t))) =
      ∑ t ∈ s, vectorForm (pairedKron ((lexVecEquiv m R).symm (Vb t))
        ((lexVecEquiv n R).symm (Vc t))) := by
    ext u; simp [vectorForm_apply, Finset.sum_apply]
  rw [hvsum]
  have hcomp : Matrix.transpose (pairedHypermatrixPsi m n R) *ᵥ
      ((∑ t ∈ s, vectorForm (pairedKron ((lexVecEquiv m R).symm (Vb t))
        ((lexVecEquiv n R).symm (Vc t)))) ∘
        ⇑(finCongr (prod_matrixModeDims_comp_interleave m n))) =
      ∑ t ∈ s, Matrix.transpose (pairedHypermatrixPsi m n R) *ᵥ
        (vectorForm (pairedKron ((lexVecEquiv m R).symm (Vb t))
          ((lexVecEquiv n R).symm (Vc t))) ∘
          ⇑(finCongr (prod_matrixModeDims_comp_interleave m n))) := by
    ext r
    simp only [Matrix.mulVec_apply, dotProduct, Finset.sum_apply, Function.comp_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hcomp, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [transpose_mulVec_vectorForm_pairedKron]
  have hB : vectorForm ((lexVecEquiv m R).symm (Vb t)) = Vb t := by
    rw [vectorForm_def]; exact (lexVecEquiv m R).apply_symm_apply _
  have hC : vectorForm ((lexVecEquiv n R).symm (Vc t)) = Vc t := by
    rw [vectorForm_def]; exact (lexVecEquiv n R).apply_symm_apply _
  simp only [Function.comp_apply, finCongr_apply, Fin.cast_cast, hB, hC]
  rfl

/-- Heterogeneous-order dummy padding (`\label{rkd.4.2.4}` (iii)): a hypermatrix `A` of order
`d + 1` with dimensions `p.insertNth 1 m k * n k` factors as
`dummyModeInsertEquiv m p R B ⊗_{d+1} C` iff `pairedShuffledVec A` is a 2-factor hypervector of
dimensions `![∏ i, m i, ∏ j, n j]`. -/
theorem isPairedHypermatrixKPD_insertDummy {d : ℕ} (m : Fin d → ℕ) (p : Fin (d + 1))
    (n : Fin (d + 1) → ℕ) {R : Type*} [CommSemiring R]
    (A : Hypermatrix (fun k : Fin (d + 1) ↦ p.insertNth (α := fun _ ↦ ℕ) 1 m k * n k) R) :
    (∃ (B : Hypermatrix m R) (C : Hypermatrix n R),
      A = pairedKron (dummyModeInsertEquiv m p R B) C) ↔
      IsHypervector (n := ![∏ i, m i, ∏ j, n j])
        (pairedShuffledVec (m := p.insertNth (α := fun _ ↦ ℕ) 1 m) (n := n) A ∘
          finCongr (by
            rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_insertNth]
            dsimp; ring)) := by
  let m' := p.insertNth (α := fun _ ↦ ℕ) 1 m
  have hprod : (∏ k : Fin (d + 1), m' k) = ∏ i : Fin d, m i := by
    simp [m', Fin.prod_insertNth]
  have hdim : (∏ s : Fin 2, (![∏ i, m i, ∏ j, n j] : Fin 2 → ℕ) s) =
      ∏ s : Fin 2, (![∏ k, m' k, ∏ j, n j] : Fin 2 → ℕ) s := by
    rw [Fin.prod_univ_two, Fin.prod_univ_two, hprod]
  constructor
  · rintro ⟨B, C, rfl⟩
    have hkpd : IsPairedHypermatrixKPD (m := m') (n := n)
        (pairedKron (dummyModeInsertEquiv m p R B) C) := ⟨_, C, rfl⟩
    obtain ⟨x, hx⟩ := isHypervector_iff.mp
      ((isPairedHypermatrixKPD_iff_vecDecomp _).mp hkpd)
    rw [isHypervector_iff]
    refine ⟨fun s ↦ match s with
      | 0 => x 0 ∘ finCongr hprod.symm
      | 1 => x 1, ?_⟩
    ext k
    rw [Function.comp_apply, hx, Matrix.iteratedSemiTensorVec_fin_two,
      Matrix.iteratedSemiTensorVec_fin_two, Matrix.vecKronecker_apply, Matrix.vecKronecker_apply]
    dsimp only
    exact congrArg₂ (· * ·) (congrArg (x 0) (Fin.ext rfl)) (congrArg (x 1) (Fin.ext rfl))
  · intro hv
    obtain ⟨x, hx⟩ := isHypervector_iff.mp hv
    have hkpd : IsPairedHypermatrixKPD (m := m') (n := n) A := by
      rw [isPairedHypermatrixKPD_iff_vecDecomp, isHypervector_iff]
      refine ⟨fun s ↦ match s with
        | 0 => x 0 ∘ finCongr hprod
        | 1 => x 1, ?_⟩
      ext k
      have hk := congrFun hx ((finCongr hdim).symm k)
      rw [Function.comp_apply, finCongr_symm, finCongr_apply, finCongr_apply, Fin.cast_cast,
        Fin.cast_refl, id_eq] at hk
      rw [hk, Matrix.iteratedSemiTensorVec_fin_two, Matrix.iteratedSemiTensorVec_fin_two,
        Matrix.vecKronecker_apply, Matrix.vecKronecker_apply]
      dsimp only
      exact congrArg₂ (· * ·) (congrArg (x 0) (Fin.ext rfl)) (congrArg (x 1) (Fin.ext rfl))
    obtain ⟨B', C, rfl⟩ := hkpd
    exact ⟨(dummyModeInsertEquiv m p R).symm B', C, by simp⟩

end LeastSquaresFiniteSumAndDummy

/-! ### 4. Associativity and Scalar-Product Uniqueness of Paired Kronecker Products -/

section AssociativityAndUniqueness

/-- Associativity of the paired Kronecker product (`\label{ckd.4.3.5}` (i)):
`(B₁ ⊗_d B₂) ⊗_d B₃ = B₁ ⊗_d (B₂ ⊗_d B₃)` up to the canonical dimension cast
`(m₁ * m₂) * m₃ = m₁ * (m₂ * m₃)`. -/
theorem pairedKron_assoc {d : ℕ} {m₁ m₂ m₃ : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (B₁ : Hypermatrix m₁ R) (B₂ : Hypermatrix m₂ R) (B₃ : Hypermatrix m₃ R) :
    pairedKron (pairedKron B₁ B₂) B₃ =
      castDimTensor (funext fun k ↦ (mul_assoc (m₁ k) (m₂ k) (m₃ k)).symm)
        (pairedKron B₁ (pairedKron B₂ B₃)) := by
  ext idx
  simp only [pairedKron_apply, castDimTensor_apply]
  have hidx1 : (fun k ↦ (doubleIndexDecode (m₁ k) (m₂ k)
      (doubleIndexDecode (m₁ k * m₂ k) (m₃ k) (idx k)).1).1) =
      fun k ↦ (doubleIndexDecode (m₁ k) (m₂ k * m₃ k)
        (Fin.cast (mul_assoc (m₁ k) (m₂ k) (m₃ k)) (idx k))).1 := by
    funext k; ext
    simp only [doubleIndexDecode_apply, finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat,
      Fin.val_cast]
    exact (Nat.div_div_eq_div_mul (idx k).val (m₃ k) (m₂ k)).trans
      (congrArg ((idx k).val / ·) (mul_comm (m₃ k) (m₂ k)))
  have hidx2 : (fun k ↦ (doubleIndexDecode (m₁ k) (m₂ k)
      (doubleIndexDecode (m₁ k * m₂ k) (m₃ k) (idx k)).1).2) =
      fun k ↦ (doubleIndexDecode (m₂ k) (m₃ k)
        (doubleIndexDecode (m₁ k) (m₂ k * m₃ k)
          (Fin.cast (mul_assoc (m₁ k) (m₂ k) (m₃ k)) (idx k))).2).1 := by
    funext k; ext
    simp only [doubleIndexDecode_apply, finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat,
      Fin.val_cast]
    exact (Nat.mod_mul_left_div_self (idx k).val (m₃ k) (m₂ k)).symm
  have hidx3 : (fun k ↦ (doubleIndexDecode (m₁ k * m₂ k) (m₃ k) (idx k)).2) =
      fun k ↦ (doubleIndexDecode (m₂ k) (m₃ k)
        (doubleIndexDecode (m₁ k) (m₂ k * m₃ k)
          (Fin.cast (mul_assoc (m₁ k) (m₂ k) (m₃ k)) (idx k))).2).2 := by
    funext k; ext
    simp only [doubleIndexDecode_apply, finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat,
      Fin.val_cast]
    exact (Nat.mod_mul_left_mod (idx k).val (m₂ k) (m₃ k)).symm
  rw [mul_assoc, hidx1, hidx2, hidx3]

/-- Two-factor scalar-product uniqueness of paired Kronecker products over a field `K`
(`\label{ckd.4.3.5}` (ii)): if `A₁ ⊗_d A₂ ≠ 0`, then `A₁ ⊗_d A₂ = B₁ ⊗_d B₂` iff there exists
`c ≠ 0` with `A₁ = c • B₁` and `B₂ = c • A₂`. -/
theorem pairedKron_eq_iff_scale {d : ℕ} {m n : Fin d → ℕ} {K : Type*} [Field K]
    (A₁ B₁ : Hypermatrix m K) (A₂ B₂ : Hypermatrix n K)
    (hne : pairedKron A₁ A₂ ≠ 0) :
    pairedKron A₁ A₂ = pairedKron B₁ B₂ ↔
      ∃ c : K, c ≠ 0 ∧ A₁ = c • B₁ ∧ B₂ = c • A₂ := by
  constructor
  · intro heq
    let vA : (s : Fin 2) → Fin (![∏ i, m i, ∏ j, n j] s) → K
      | 0 => vectorForm A₁
      | 1 => vectorForm A₂
    let vB : (s : Fin 2) → Fin (![∏ i, m i, ∏ j, n j] s) → K
      | 0 => vectorForm B₁
      | 1 => vectorForm B₂
    have hvA_eq : pairedShuffledVec (pairedKron A₁ A₂) = Matrix.iteratedSemiTensorVec vA := by
      ext k
      rw [pairedShuffledVec_apply, transpose_mulVec_vectorForm_pairedKron, Function.comp_apply,
        finCongr_apply, finCongr_apply, Fin.cast_cast, Matrix.iteratedSemiTensorVec_fin_two,
        Matrix.vecKronecker_apply, Matrix.vecKronecker_apply]
      rfl
    have hvB_eq : pairedShuffledVec (pairedKron B₁ B₂) = Matrix.iteratedSemiTensorVec vB := by
      ext k
      rw [pairedShuffledVec_apply, transpose_mulVec_vectorForm_pairedKron, Function.comp_apply,
        finCongr_apply, finCongr_apply, Fin.cast_cast, Matrix.iteratedSemiTensorVec_fin_two,
        Matrix.vecKronecker_apply, Matrix.vecKronecker_apply]
      rfl
    have hV : Matrix.iteratedSemiTensorVec vA = Matrix.iteratedSemiTensorVec vB := by
      rw [← hvA_eq, ← hvB_eq, heq]
    have hne0 : Matrix.iteratedSemiTensorVec vA ≠ 0 := by
      rw [← hvA_eq]
      exact pairedShuffledVec_ne_zero hne
    obtain ⟨μ, hμ_prod, hμ_eq⟩ := PiTensorProduct.segreScaleEquiv_iff.mp
      ((Matrix.iteratedSemiTensorVec_eq_iff_segreScaleEquiv hne0).mp hV).symm
    have hμ0_ne : μ 0 ≠ 0 := by
      intro hz
      rw [Fin.prod_univ_two, hz, zero_mul] at hμ_prod
      exact zero_ne_one hμ_prod
    have hμ1_eq : μ 1 = (μ 0)⁻¹ := by
      rw [Fin.prod_univ_two] at hμ_prod
      exact eq_inv_of_mul_eq_one_right hμ_prod
    refine ⟨(μ 0)⁻¹, inv_ne_zero hμ0_ne, ?_, ?_⟩
    · have h0 : vectorForm B₁ = μ 0 • vectorForm A₁ := hμ_eq 0
      rw [eq_comm, ← eq_inv_smul_iff₀ hμ0_ne, ← vectorForm_smul, vectorForm_def] at h0
      exact (lexVecEquiv m K).injective h0
    · have h1 : vectorForm B₂ = (μ 0)⁻¹ • vectorForm A₂ :=
        (hμ_eq 1).trans (by dsimp only [vA]; rw [hμ1_eq]; rfl)
      rw [← vectorForm_smul, vectorForm_def] at h1
      exact (lexVecEquiv n K).injective h1
  · rintro ⟨c, hc, rfl, rfl⟩
    ext idx
    simp only [pairedKron_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Left-associated `k`-fold paired Kronecker product `⨂_{i=0}^{k-1} B_i` of order-`d`
hypermatrices (`k ≥ 1`). -/
def iteratedPairedKron {d : ℕ} : {k : ℕ} → (hk : 0 < k) →
    {m : Fin k → Fin d → ℕ} → {R : Type*} → [Semiring R] →
    ((i : Fin k) → Hypermatrix (m i) R) →
    Hypermatrix (fun a : Fin d ↦ ∏ i : Fin k, m i a) R
  | 0, hk, _, _, _, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, _, m, _, _, B =>
    castDimTensor (funext fun a ↦ (Fin.prod_univ_one (fun i : Fin 1 ↦ m i a)).symm) (B 0)
  | k + 2, _, m, _, _, B =>
    castDimTensor (funext fun a ↦ (Fin.prod_univ_castSucc (fun i : Fin (k + 2) ↦ m i a)).symm)
      (pairedKron
        (iteratedPairedKron (Nat.zero_lt_succ k) (fun i : Fin (k + 1) ↦ B i.castSucc))
        (B (Fin.last (k + 1))))

private lemma iteratedPairedKron_smul_zero {d : ℕ} :
    ∀ {k : ℕ} (hk : 0 < k) {m : Fin k → Fin d → ℕ} {R : Type*} [CommSemiring R]
      (c : R) (B : (i : Fin k) → Hypermatrix (m i) R),
      iteratedPairedKron hk (fun i ↦ if i.val = 0 then c • B i else B i) =
        c • iteratedPairedKron hk B
  | 0, hk, _, _, _, _, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, _, m, _, _, c, B => by
    ext idx
    simp [iteratedPairedKron, castDimTensor_apply]
  | k + 2, _, m, _, _, c, B => by
    ext idx
    simp only [iteratedPairedKron, castDimTensor_apply, pairedKron_apply, Pi.smul_apply,
      smul_eq_mul]
    have hlast : (Fin.last (k + 1)).val ≠ 0 := by simp [Fin.val_last]
    simp only [hlast, ↓reduceIte]
    have hih := congrFun (iteratedPairedKron_smul_zero (Nat.zero_lt_succ k) c
      (fun i : Fin (k + 1) ↦ B i.castSucc))
      (fun a ↦ (doubleIndexDecode (∏ i : Fin (k + 1), m i.castSucc a) (m (Fin.last (k + 1)) a)
        (Fin.cast (Fin.prod_univ_castSucc (fun i : Fin (k + 2) ↦ m i a)) (idx a))).1)
    simp only [Pi.smul_apply, smul_eq_mul] at hih
    simp only [Fin.val_castSucc]
    rw [hih, mul_assoc]

/-- `k`-fold scalar-product uniqueness of paired Kronecker products over a field `K`
(`\label{ckd.4.3.5}` (ii)): if `⨂_{i=0}^{k-1} B_i = ⨂_{i=0}^{k-1} C_i ≠ 0`, there exist
scalars `μ : Fin k → K` with `∏ i, μ i = 1` and `B i = μ i • C i` for every `i`. -/
theorem existsUnique_monic_iteratedPairedKron {d : ℕ} :
    ∀ {k : ℕ} (hk : 0 < k) {m : Fin k → Fin d → ℕ} {K : Type*} [Field K]
      (B C : (i : Fin k) → Hypermatrix (m i) K),
      iteratedPairedKron hk B ≠ 0 →
      iteratedPairedKron hk B = iteratedPairedKron hk C →
      ∃ μ : Fin k → K, (∏ i : Fin k, μ i = 1) ∧ ∀ i : Fin k, B i = μ i • C i
  | 0, hk, _, _, _, _, _, _, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, _, m, K, _, B, C, _, heq => by
    refine ⟨fun _ ↦ 1, by simp, fun i ↦ ?_⟩
    fin_cases i
    simp only [iteratedPairedKron] at heq
    have h0 := congrArg (castDimTensor (funext fun a ↦
      Fin.prod_univ_one (fun j : Fin 1 ↦ m j a))) heq
    simpa [castDimTensor_apply] using h0
  | k + 2, _, m, K, _, B, C, hne, heq => by
    let B' := iteratedPairedKron (Nat.zero_lt_succ k) (fun i : Fin (k + 1) ↦ B i.castSucc)
    let C' := iteratedPairedKron (Nat.zero_lt_succ k) (fun i : Fin (k + 1) ↦ C i.castSucc)
    have hcast : ∀ X : Hypermatrix (fun a ↦ (∏ i : Fin (k + 1), m i.castSucc a) *
        m (Fin.last (k + 1)) a) K,
        castDimTensor (funext fun a ↦ Fin.prod_univ_castSucc (fun i : Fin (k + 2) ↦ m i a))
          (castDimTensor (funext fun a ↦
            (Fin.prod_univ_castSucc (fun i : Fin (k + 2) ↦ m i a)).symm) X) =
          X := fun X ↦ by ext idx; simp [castDimTensor_apply]
    have hpair_ne : pairedKron B' (B (Fin.last (k + 1))) ≠ 0 := by
      intro h0
      apply hne
      simp only [iteratedPairedKron, B', h0]
      ext idx; simp [castDimTensor_apply]
    have hpair_eq : pairedKron B' (B (Fin.last (k + 1))) =
        pairedKron C' (C (Fin.last (k + 1))) := by
      have h' := congrArg (castDimTensor (funext fun a ↦
        Fin.prod_univ_castSucc (fun i : Fin (k + 2) ↦ m i a))) heq
      simp only [iteratedPairedKron] at h'
      rwa [hcast, hcast] at h'
    obtain ⟨c, hc_ne, hB'_eq, hCL_eq⟩ :=
      (pairedKron_eq_iff_scale B' C' (B (Fin.last (k + 1))) (C (Fin.last (k + 1))) hpair_ne).mp
        hpair_eq
    have hB'_ne : B' ≠ 0 := by
      intro h0
      apply hpair_ne
      ext idx; simp [pairedKron_apply, h0]
    let Ctilde : (i : Fin (k + 1)) → Hypermatrix (m i.castSucc) K :=
      fun i ↦ (if i.val = 0 then c else 1) • C i.castSucc
    have hB'_tilde : B' = iteratedPairedKron (Nat.zero_lt_succ k) Ctilde := by
      rw [hB'_eq, ← iteratedPairedKron_smul_zero (Nat.zero_lt_succ k) c]
      dsimp only [Ctilde]
      congr 1
      funext i
      split_ifs <;> simp
    obtain ⟨μ', hμ'_prod, hμ'_eq⟩ :=
      existsUnique_monic_iteratedPairedKron (Nat.zero_lt_succ k)
        (fun i : Fin (k + 1) ↦ B i.castSucc) Ctilde hB'_ne hB'_tilde
    let μ : Fin (k + 2) → K :=
      Fin.lastCases (c⁻¹) (fun i : Fin (k + 1) ↦ μ' i * (if i.val = 0 then c else 1))
    refine ⟨μ, ?_, ?_⟩
    · rw [Fin.prod_univ_castSucc]
      simp only [μ, Fin.lastCases_last, Fin.lastCases_castSucc, Finset.prod_mul_distrib, hμ'_prod,
        one_mul]
      have hprod_c : (∏ i : Fin (k + 1), if i.val = 0 then c else (1 : K)) = c := by
        rw [Fin.prod_univ_succ]
        simp
      rw [hprod_c, mul_inv_cancel₀ hc_ne]
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [μ, Fin.lastCases_last]
        rw [hCL_eq, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
      · intro j
        simp only [μ, Fin.lastCases_castSucc]
        rw [hμ'_eq j, mul_smul]

end AssociativityAndUniqueness

/-! ### 5. Numerical Example (`4 × 6 × 4 = (2 × 2 × 2) ⊗_3 (2 × 3 × 2)`) -/

section NumericalExample

private def exCubic464Q : Fin 4 → Fin 6 → Fin 4 → ℚ := ![
  ![![ 6,  0,  3,  0],
    ![-4, -2, -2, -1],
    ![ 2,  4,  1,  2],
    ![ 0,  0,  9,  0],
    ![ 0,  0, -6, -3],
    ![ 0,  0,  3,  6]],
  ![![ 2,  0,  1,  0],
    ![-2,  2, -1,  1],
    ![ 4, -4,  2, -2],
    ![ 0,  0,  3,  0],
    ![ 0,  0, -3,  3],
    ![ 0,  0,  6, -6]],
  ![![-3,  0,  6,  0],
    ![ 2,  1, -4, -2],
    ![-1, -2,  2,  4],
    ![ 3,  0,  3,  0],
    ![-2, -1, -2, -1],
    ![ 1,  2,  1,  2]],
  ![![-1,  0,  2,  0],
    ![ 1, -1, -2,  2],
    ![-2,  2,  4, -4],
    ![ 1,  0,  1,  0],
    ![-1,  1, -1,  1],
    ![ 2, -2,  2, -2]]]

private def exFactor222Q : Fin 2 → Fin 2 → Fin 2 → ℚ := ![
  ![![   1, 1 / 2],
    ![   0, 3 / 2]],
  ![![-1 / 2,   1],
    ![ 1 / 2, 1 / 2]]]

private def exFactor232Q : Fin 2 → Fin 3 → Fin 2 → ℚ := ![
  ![![     1,      0],
    ![-2 / 3, -1 / 3],
    ![ 1 / 3,  2 / 3]],
  ![![ 1 / 3,      0],
    ![-1 / 3,  1 / 3],
    ![ 2 / 3, -2 / 3]]]

private theorem exCubic464Q_eq_kron :
    ∀ (a : Fin 4) (b : Fin 6) (c : Fin 4),
      exCubic464Q a b c =
        6 * exFactor222Q ⟨a.val / 2, by omega⟩ ⟨b.val / 3, by omega⟩ ⟨c.val / 2, by omega⟩ *
          exFactor232Q ⟨a.val % 2, by omega⟩ ⟨b.val % 3, by omega⟩ ⟨c.val % 2, by omega⟩ := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp only [exCubic464Q, exFactor222Q, exFactor232Q, Nat.reduceDiv, Nat.reduceMod] <;>
    norm_num

/-- The four `6 × 4` slices `N^{(1)}, N^{(2)}, N^{(3)}, N^{(4)}` of `N ∈ ℝ^{4 × 6 × 4}`
in `\label{ekd.4.3.6}`, `\label{kd.4.3.8}`. -/
noncomputable def exCubic464 : Hypermatrix ![4, 6, 4] ℝ := fun idx ↦
  (exCubic464Q (idx 0) (idx 1) (idx 2) : ℝ)

/-- Monic left factor `A ∈ ℝ^{2 × 2 × 2}` from `\label{ekd.4.3.6}`. -/
noncomputable def exFactor222 : Hypermatrix ![2, 2, 2] ℝ := fun idx ↦
  (exFactor222Q (idx 0) (idx 1) (idx 2) : ℝ)

/-- Monic right factor `B ∈ ℝ^{2 × 3 × 2}` from `\label{ekd.4.3.6}`. -/
noncomputable def exFactor232 : Hypermatrix ![2, 3, 2] ℝ := fun idx ↦
  (exFactor232Q (idx 0) (idx 1) (idx 2) : ℝ)

private lemma exFactor222_zero : exFactor222 (idx3 0 0 0) = 1 := by
  rw [exFactor222, idx3_def]
  dsimp only [exFactor222Q, Matrix.cons_val_zero]
  norm_num

private lemma exFactor232_zero : exFactor232 (idx3 0 0 0) = 1 := by
  rw [exFactor232, idx3_def]
  dsimp only [exFactor232Q, Matrix.cons_val_zero]
  norm_num

/-- Complete verification of Example `\label{ekd.4.3.6}`:
1. `exCubic464` casts to `pairedKron ((6 : ℝ) • exFactor222) exFactor232`,
2. `IsPairedHypermatrixKPD` holds for `![2, 2, 2]` and `![2, 3, 2]`,
3. `headIndex` and `headVal` of `pairedShuffledVec` equal `0` and `6`. -/
theorem example_paired_hypermatrix_kpd :
    let hdim : (![4, 6, 4] : Fin 3 → ℕ) = fun k ↦ ![2, 2, 2] k * ![2, 3, 2] k := by
      ext k; fin_cases k <;> rfl
    let N' := castDimTensor hdim exCubic464
    let z0 : Fin (∏ s : Fin 2, (![∏ i, ![2, 2, 2] i, ∏ j, ![2, 3, 2] j] : Fin 2 → ℕ) s) :=
      ⟨0, by decide⟩
    N' = pairedKron ((6 : ℝ) • exFactor222) exFactor232 ∧
    IsPairedHypermatrixKPD (m := ![2, 2, 2]) (n := ![2, 3, 2]) N' ∧
    ∃ (hne : pairedShuffledVec (m := ![2, 2, 2]) (n := ![2, 3, 2]) N' ≠ 0),
      headIndex (pairedShuffledVec (m := ![2, 2, 2]) (n := ![2, 3, 2]) N') hne = z0 ∧
      headVal (pairedShuffledVec (m := ![2, 2, 2]) (n := ![2, 3, 2]) N') hne = 6 := by
  intro hdim N' z0
  have hdecomp : N' = pairedKron ((6 : ℝ) • exFactor222) exFactor232 := by
    ext idx
    have hq := congrArg (fun q : ℚ ↦ (q : ℝ))
      (exCubic464Q_eq_kron (idx 0) (idx 1) (idx 2))
    push_cast at hq
    dsimp only [N']
    rw [castDimTensor_apply, pairedKron_apply, Pi.smul_apply, smul_eq_mul,
      exCubic464, exFactor222, exFactor232]
    have hc0 : Fin.cast (congrFun hdim.symm 0) (idx 0) = idx 0 := Fin.ext rfl
    have hc1 : Fin.cast (congrFun hdim.symm 1) (idx 1) = idx 1 := Fin.ext rfl
    have hc2 : Fin.cast (congrFun hdim.symm 2) (idx 2) = idx 2 := Fin.ext rfl
    rw [hc0, hc1, hc2]
    simp only [doubleIndexDecode_apply, finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]
    exact hq
  have hkpd : IsPairedHypermatrixKPD (m := ![2, 2, 2]) (n := ![2, 3, 2]) N' :=
    ⟨(6 : ℝ) • exFactor222, exFactor232, hdecomp⟩
  have hN'_ne : N' ≠ 0 := by
    intro hz
    let idx0 : (s : Fin 3) → Fin (![2, 2, 2] s * ![2, 3, 2] s) :=
      fun s ↦ ⟨0, by fin_cases s <;> decide⟩
    have h00 : N' idx0 = 0 := congrFun hz idx0
    rw [hdecomp, pairedKron_apply, Pi.smul_apply, smul_eq_mul] at h00
    have h2 : (fun k ↦ (doubleIndexDecode (![2, 2, 2] k) (![2, 3, 2] k) (idx0 k)).1) =
        idx3 0 0 0 := by
      funext k; rw [idx3_def]; fin_cases k <;>
        (simp only [doubleIndexDecode_apply, finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat,
          idx0]; ext; simp)
    have h3 : (fun k ↦ (doubleIndexDecode (![2, 2, 2] k) (![2, 3, 2] k) (idx0 k)).2) =
        idx3 0 0 0 := by
      funext k; rw [idx3_def]; fin_cases k <;>
        (simp only [doubleIndexDecode_apply, finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat,
          idx0]; ext; simp)
    rw [h2, h3, exFactor222_zero, exFactor232_zero] at h00
    norm_num at h00
  have hne : pairedShuffledVec (m := ![2, 2, 2]) (n := ![2, 3, 2]) N' ≠ 0 :=
    pairedShuffledVec_ne_zero hN'_ne
  have hv0 : pairedShuffledVec (m := ![2, 2, 2]) (n := ![2, 3, 2]) N' z0 = 6 := by
    rw [hdecomp, pairedShuffledVec_apply,
      Papers.arxiv_2509_22373.transpose_mulVec_vectorForm_pairedKron
        ((6 : ℝ) • exFactor222) exFactor232,
      Function.comp_apply, finCongr_apply, finCongr_apply, Fin.cast_cast,
      Matrix.vecKronecker_apply, vectorForm_apply, vectorForm_apply, Pi.smul_apply, smul_eq_mul]
    have h2 : indexDecode ![2, 2, 2]
        ((finProdFinEquiv (m := ∏ i, ![2, 2, 2] i) (n := ∏ j, ![2, 3, 2] j)).symm
          (Fin.cast (by decide) z0)).1 = idx3 0 0 0 := by
      apply (lexMultiIndexEquiv ![2, 2, 2]).injective
      rw [indexDecode_def, Equiv.apply_symm_apply]
      ext
      simp [lexMultiIndexEquiv_val, finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat,
        z0, idx3_def, Fin.sum_univ_three]
    have h3 : indexDecode ![2, 3, 2]
        ((finProdFinEquiv (m := ∏ i, ![2, 2, 2] i) (n := ∏ j, ![2, 3, 2] j)).symm
          (Fin.cast (by decide) z0)).2 = idx3 0 0 0 := by
      apply (lexMultiIndexEquiv ![2, 3, 2]).injective
      rw [indexDecode_def, Equiv.apply_symm_apply]
      ext
      simp [lexMultiIndexEquiv_val, finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat,
        z0, idx3_def, Fin.sum_univ_three]
    rw [h2, h3, exFactor222_zero, exFactor232_zero]
    norm_num
  have hidx0 : headIndex (pairedShuffledVec (m := ![2, 2, 2]) (n := ![2, 3, 2]) N') hne = z0 := by
    rw [headIndex_def, Matrix.vecHeadIndex_eq_iff]
    refine ⟨by rw [hv0]; norm_num, fun j hj ↦ ?_⟩
    have hj0 : j.val < z0.val := hj
    dsimp only [z0] at hj0
    omega
  have hval0 : headVal (pairedShuffledVec (m := ![2, 2, 2]) (n := ![2, 3, 2]) N') hne = 6 := by
    rw [headVal_def, hidx0, hv0]
  exact ⟨hdecomp, hkpd, hne, hidx0, hval0⟩

end NumericalExample

end Papers.arxiv_2509_22373


