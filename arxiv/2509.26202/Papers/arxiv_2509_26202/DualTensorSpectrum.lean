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

public import Papers.arxiv_2509_26202.MatrixTensorBackground

import PaperLib.Algebra.DualNumber.Basic
import PaperLib.Algebra.DualNumber.Matrix
import PaperLib.LinearAlgebra.Matrix.MMatrixInverse
import PaperLib.LinearAlgebra.NonnegativeTensor.WeaklyIrreducible

/-!
# Spectral Theory of Dual Tensors (Theorems 3.1, 3.2, and 3.3)

This module formalizes Section 3 of Changjiang Bu, Yue Chu, Qingying Zhang, and Jiang Zhou,
"Perron-Frobenius theorem for dual tensors and its applications" (`arXiv:2509.26202`):

1. **Dual eigenvalue linearization (`modeSliceMatrix`, `symmetricTensorMatrix`,
   `dualLinearization`)**: explicit matrix `M = (m - 1) λ_s diag(x_s)^{m-2} - ∑_{k=2}^m A^{(k)}`
   and its symmetric simplification `M = (m - 1)(λ_s diag(x_s)^{m-2} - A)` when `𝒜_s` is
   symmetric, together with **Theorem 3.1** (`thm3_1`, `thm3_1_isSymmetric`).
2. **Perron–Frobenius theorem for dual tensors (`thm3_2`, `thm3_2_of_isDualEigenvector`)**:
   existence and structural properties of a positive dual eigenvalue `λ = λ_s + λ_d ε` and
   positive dual eigenvector `x = x_s + x_d ε` when `𝒜_s` is weakly irreducible nonnegative
   (`2 ≤ m`, `[Nontrivial V]`), proving `M` is an irreducible singular M-matrix with
   1-dimensional kernel, group invertibility, the dual-part formula for `λ_d`, `{1}`-inverse
   characterization of `x_d`, and sharp repairs of parts (2) and (4) (unit-norm `y` in the
   symmetric case and the orthogonality condition `y ⬝ᵥ x_d = 0` vs. `x_s ⬝ᵥ x_d = 0`).
3. **Invariant dual-part differences (`thm3_3`)**: **Theorem 3.3** showing that whenever
   `(x_s)_i = (x_s)_j`, the difference `(x_d)_i - (x_d)_j` is independent of the choice of
   `{1}`-inverse `M^{(1)}` and equals `(e_i - e_j)ᵀ M^\# (𝒜_d - λ_d ℐ) x_s^{m-1}`.

## Main declarations

* `Papers.arxiv_2509_26202.modeSliceMatrix`,
  `Papers.arxiv_2509_26202.symmetricTensorMatrix`,
  `Papers.arxiv_2509_26202.dualLinearization`
* `Papers.arxiv_2509_26202.thm3_1`, `Papers.arxiv_2509_26202.thm3_1_isSymmetric`
* `Papers.arxiv_2509_26202.isSingularMMatrix_dualLinearization`,
  `Papers.arxiv_2509_26202.thm3_2_of_isDualEigenvector`, `Papers.arxiv_2509_26202.thm3_2`
* `Papers.arxiv_2509_26202.thm3_3`

## Source correspondence

* Theorem 3.1 (`0928.tex:129-178`): `modeSliceMatrix`, `symmetricTensorMatrix`,
  `dualLinearization`, `thm3_1`, `thm3_1_isSymmetric`.
* Theorem 3.2 (`0928.tex:180-228`): `thm3_2_of_isDualEigenvector`, `thm3_2` (plus sharp repairs
  of the unit-norm claim in part (2) and the group-inverse orthogonality condition in part (4);
  literal counterexamples appear in `Errata.lean`).
* Theorem 3.3 (`0928.tex:230-246`): `thm3_3`.

## Formalization notes

See `README.md#formalization-notes` and `Errata.lean` for Theorem 3.2(2) (`(x_sᵀ x_s)^{-1} x_s` is
unit norm only
when `‖x_s‖₂ = 1`, whereas `‖x_s‖₂⁻¹ x_s` is always unit norm) and Theorem 3.2(4) (`x_sᵀ x_d = 0`
implies `x_d = M^\# b` in general only when `yᵀ x_d = 0` or `𝒜_s` is symmetric, with general
exact formula `x_d = M^\# b - ((x_sᵀ M^\# b) / (x_sᵀ x_s)) x_s`).
-/

@[expose] public section

namespace Papers.arxiv_2509_26202

open DualNumber TrivSqZeroExt Matrix

/-! ### 1. Linearization matrices and Theorem 3.1 -/

section Linearization

variable {m : ℕ} {V : Type*} [Fintype V]

/-- The `k`-th slice contraction matrix `A^{(k)}` (`0928.tex:136`), with `(i, j)`-entry
`∑_{idx 0 = i, idx k = j} (𝒜_s)_{idx} ∏_{q ≠ 0, k} (x_s)_{idx q}`. -/
noncomputable def modeSliceMatrix (hm : 0 < m) (As : Hypermatrix m V ℝ) (xs : V → ℝ)
    (k : Fin m) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun i j ↦ ∑ idx : Fin m → V,
    if idx ⟨0, hm⟩ = i ∧ idx k = j then
      As idx * ∏ q ∈ (Finset.univ.erase ⟨0, hm⟩).erase k, xs (idx q)
    else 0

theorem modeSliceMatrix_def (hm : 0 < m) (As : Hypermatrix m V ℝ) (xs : V → ℝ) (k : Fin m) :
    modeSliceMatrix hm As xs k =
      by classical
        exact Matrix.of fun i j ↦ ∑ idx : Fin m → V,
          if idx ⟨0, hm⟩ = i ∧ idx k = j then
            As idx * ∏ q ∈ (Finset.univ.erase ⟨0, hm⟩).erase k, xs (idx q)
          else 0 :=
  rfl

@[simp]
theorem modeSliceMatrix_apply (hm : 0 < m) (As : Hypermatrix m V ℝ) (xs : V → ℝ)
    (k : Fin m) (i j : V) :
    modeSliceMatrix hm As xs k i j =
      by classical
        exact ∑ idx : Fin m → V,
          if idx ⟨0, hm⟩ = i ∧ idx k = j then
            As idx * ∏ q ∈ (Finset.univ.erase ⟨0, hm⟩).erase k, xs (idx q)
          else 0 :=
  rfl

/-- The common slice matrix `A` (`0928.tex:140`) used when `𝒜_s` is symmetric, coinciding with
`modeSliceMatrix` at coordinate `⟨1, _⟩`. -/
noncomputable def symmetricTensorMatrix (hm : 2 ≤ m) (As : Hypermatrix m V ℝ) (xs : V → ℝ) :
    Matrix V V ℝ :=
  modeSliceMatrix (by omega) As xs ⟨1, by omega⟩

theorem symmetricTensorMatrix_def (hm : 2 ≤ m) (As : Hypermatrix m V ℝ) (xs : V → ℝ) :
    symmetricTensorMatrix hm As xs = modeSliceMatrix (by omega) As xs ⟨1, by omega⟩ :=
  rfl

@[simp]
theorem symmetricTensorMatrix_apply (hm : 2 ≤ m) (As : Hypermatrix m V ℝ) (xs : V → ℝ)
    (i j : V) :
    symmetricTensorMatrix hm As xs i j = modeSliceMatrix (by omega) As xs ⟨1, by omega⟩ i j :=
  rfl

private lemma swap_erase_erase {α : Type*} [DecidableEq α] (s : Finset α) {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) :
    ∀ x, x ∈ s.erase a ↔ Equiv.swap a b x ∈ s.erase b := fun x ↦ by
  simp only [Finset.mem_erase]
  constructor
  · rintro ⟨hxa, hxs⟩
    refine ⟨fun h ↦ hxa ((Equiv.swap a b).injective
      (h.trans (Equiv.swap_apply_left a b).symm)), ?_⟩
    by_cases hxb : x = b
    · subst hxb; simpa using ha
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]; exact hxs
  · rintro ⟨hxb, hxs⟩
    have hxa : x ≠ a := fun h ↦ hxb (h ▸ Equiv.swap_apply_left a b)
    refine ⟨hxa, ?_⟩
    by_cases hxb' : x = b
    · subst hxb'; exact hb
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb'] at hxs; exact hxs

private lemma prod_erase_swap_aux {α R : Type*} [DecidableEq α] [CommMonoid R]
    (s : Finset α) (a b : α) (ha : a ∈ s) (hb : b ∈ s) (f : α → R) :
    ∏ q ∈ s.erase a, f (Equiv.swap a b q) = ∏ q ∈ s.erase b, f q := by
  refine Finset.prod_bij (fun q _ ↦ Equiv.swap a b q)
    (fun q hq ↦ (swap_erase_erase s ha hb q).mp hq)
    (fun _ _ _ _ h ↦ (Equiv.swap a b).injective h)
    (fun q hq ↦ ⟨Equiv.swap a b q, ?_, Equiv.swap_apply_self a b q⟩)
    (fun _ _ ↦ rfl)
  rw [swap_erase_erase s ha hb]
  simpa using hq

/-- If `As` is symmetric, then all slice matrices `A^{(k)}` (`1 ≤ k`) equal
`symmetricTensorMatrix hm As xs`. -/
theorem modeSliceMatrix_eq_symmetricTensorMatrix (hm : 2 ≤ m) {As : Hypermatrix m V ℝ}
    (hSym : As.IsSymmetric) (xs : V → ℝ) {k : Fin m} (hk : 1 ≤ k.val) :
    modeSliceMatrix (by omega) As xs k = symmetricTensorMatrix hm As xs := by
  classical
  ext i j
  rw [symmetricTensorMatrix_apply, modeSliceMatrix_apply, modeSliceMatrix_apply]
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let σ : Equiv.Perm (Fin m) := Equiv.swap i1 k
  let e : (Fin m → V) ≃ (Fin m → V) :=
    { toFun := fun idx ↦ idx ∘ σ
      invFun := fun idx ↦ idx ∘ σ.symm
      left_inv := fun idx ↦ funext fun _ ↦ by simp
      right_inv := fun idx ↦ funext fun _ ↦ by simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hσ0 : σ i0 = i0 := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h; have hv := congrArg Fin.val h; simp [i0, i1] at hv
    · intro h; have hv := congrArg Fin.val h; simp [i0] at hv; omega
  have hσk : σ k = i1 := Equiv.swap_apply_right i1 k
  have hi0 : e idx ⟨0, by omega⟩ = idx ⟨0, by omega⟩ := by change idx (σ i0) = idx i0; rw [hσ0]
  have hik : e idx k = idx ⟨1, by omega⟩ := by change idx (σ k) = idx i1; rw [hσk]
  have hAeq : As (e idx) = As idx := hSym σ idx
  have h1s : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨by
    intro h; have hv := congrArg Fin.val h; simp [i0, i1] at hv, Finset.mem_univ _⟩
  have hks : k ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨by
    intro h; have hv := congrArg Fin.val h; simp [i0] at hv; omega, Finset.mem_univ _⟩
  have hprod : ∏ q ∈ (Finset.univ.erase ⟨0, by omega⟩).erase k, xs (e idx q) =
      ∏ q ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, xs (idx q) := by
    simpa [e, σ, Equiv.swap_comm k i1] using
      prod_erase_swap_aux (Finset.univ.erase i0) k i1 hks h1s (fun q ↦ xs (idx q))
  rw [hi0, hik, hAeq, hprod]

/-- If `As` is symmetric, then `symmetricTensorMatrix hm As xs` is a symmetric matrix. -/
theorem isSymm_symmetricTensorMatrix (hm : 2 ≤ m) {As : Hypermatrix m V ℝ}
    (hSym : As.IsSymmetric) (xs : V → ℝ) :
    (symmetricTensorMatrix hm As xs).IsSymm := by
  classical
  ext j i
  simp only [transpose_apply, symmetricTensorMatrix_apply, modeSliceMatrix_apply]
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let σ : Equiv.Perm (Fin m) := Equiv.swap i0 i1
  let e : (Fin m → V) ≃ (Fin m → V) :=
    { toFun := fun idx ↦ idx ∘ σ
      invFun := fun idx ↦ idx ∘ σ.symm
      left_inv := fun idx ↦ funext fun _ ↦ by simp
      right_inv := fun idx ↦ funext fun _ ↦ by simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have h01 : σ i0 = i1 := Equiv.swap_apply_left i0 i1
  have h10 : σ i1 = i0 := Equiv.swap_apply_right i0 i1
  have he0 : e idx ⟨0, by omega⟩ = idx ⟨1, by omega⟩ := by change idx (σ i0) = idx i1; rw [h01]
  have he1 : e idx ⟨1, by omega⟩ = idx ⟨0, by omega⟩ := by change idx (σ i1) = idx i0; rw [h10]
  have hAeq : As (e idx) = As idx := hSym σ idx
  have hprod : ∏ q ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, xs (e idx q) =
      ∏ q ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, xs (idx q) := by
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hq1 : q ≠ i1 := (Finset.mem_erase.mp hq).1
    have hq0 : q ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
    simp [e, σ, Equiv.swap_apply_of_ne_of_ne hq0 hq1]
  simp only [he0, he1, hAeq, hprod]
  simp only [and_comm]

/-- The linearization matrix `M` (`0928.tex:134`):
`M = (m - 1) λ_s diag(x_s)^{m - 2} - ∑_{k=2}^m A^{(k)}`. -/
noncomputable def dualLinearization [DecidableEq V] (hm : 2 ≤ m) (As : Hypermatrix m V ℝ)
    (lam_s : ℝ) (xs : V → ℝ) : Matrix V V ℝ :=
  diagonal (fun i ↦ ((m - 1 : ℕ) : ℝ) * lam_s * xs i ^ (m - 2)) -
    ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, modeSliceMatrix (by omega) As xs k

theorem dualLinearization_def [DecidableEq V] (hm : 2 ≤ m) (As : Hypermatrix m V ℝ)
    (lam_s : ℝ) (xs : V → ℝ) :
    dualLinearization hm As lam_s xs =
      diagonal (fun i ↦ ((m - 1 : ℕ) : ℝ) * lam_s * xs i ^ (m - 2)) -
        ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, modeSliceMatrix (by omega) As xs k :=
  rfl

@[simp]
theorem dualLinearization_apply [DecidableEq V] (hm : 2 ≤ m) (As : Hypermatrix m V ℝ)
    (lam_s : ℝ) (xs : V → ℝ) (i j : V) :
    dualLinearization hm As lam_s xs i j =
      diagonal (fun v ↦ ((m - 1 : ℕ) : ℝ) * lam_s * xs v ^ (m - 2)) i j -
        ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, modeSliceMatrix (by omega) As xs k i j := by
  simp [dualLinearization_def, Matrix.sum_apply]

/-- When `𝒜_s` is symmetric, `M = (m - 1)(λ_s diag(x_s)^{m-2} - A)` (`0928.tex:138`). -/
theorem dualLinearization_of_isSymmetric [DecidableEq V] (hm : 2 ≤ m) {As : Hypermatrix m V ℝ}
    (hSym : As.IsSymmetric) (lam_s : ℝ) (xs : V → ℝ) :
    dualLinearization hm As lam_s xs =
      ((m - 1 : ℕ) : ℝ) •
        (diagonal (fun i ↦ lam_s * xs i ^ (m - 2)) - symmetricTensorMatrix hm As xs) := by
  rw [dualLinearization_def]
  have hsum : ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), modeSliceMatrix (by omega) As xs k =
      ((m - 1 : ℕ) : ℝ) • symmetricTensorMatrix hm As xs := by
    have hcongr : ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m),
          modeSliceMatrix (by omega) As xs k =
        ∑ _k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), symmetricTensorMatrix hm As xs := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k.val := by
        have hne : k ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hk).1
        have hne' : k.val ≠ 0 := fun h ↦ hne (Fin.ext h)
        omega
      exact modeSliceMatrix_eq_symmetricTensorMatrix hm hSym xs hk1
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [hsum]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, zero_sub, Matrix.smul_apply,
      smul_eq_mul]
    ring

/-- Symmetry of `𝒜_s` implies symmetry of `dualLinearization`. -/
theorem isSymm_dualLinearization [DecidableEq V] (hm : 2 ≤ m) {As : Hypermatrix m V ℝ}
    (hSym : As.IsSymmetric) (lam_s : ℝ) (xs : V → ℝ) :
    (dualLinearization hm As lam_s xs).IsSymm := by
  rw [dualLinearization_of_isSymmetric hm hSym]
  exact ((isSymm_diagonal _).sub (isSymm_symmetricTensorMatrix hm hSym xs)).smul _

private lemma snd_finset_prod_univ {α R : Type*} [DecidableEq α] [CommSemiring R]
    (s : Finset α) (f : α → R[ε]) :
    (∏ j ∈ s, f j).snd =
      ∑ p ∈ s, (f p).snd * ∏ q ∈ s.erase p, (f q).fst := by
  induction s using Finset.cons_induction with
  | empty => simp
  | @cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons, DualNumber.snd_mul, ih, Finset.mul_sum]
    have hfst : (∏ j ∈ s, f j).fst = ∏ j ∈ s, (f j).fst :=
      map_prod (fstHom R R R) f s
    rw [hfst, Finset.erase_cons ha, add_comm]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun b hb ↦ ?_)
    have hne : a ≠ b := fun hab ↦ ha (hab ▸ hb)
    rw [Finset.erase_cons_of_ne ha hne, Finset.prod_cons]
    exact mul_left_comm (f a).fst (f b).snd _

private lemma snd_dual_pow {R : Type*} [CommRing R] (z : R[ε]) :
    ∀ {k : ℕ}, 1 ≤ k → (z ^ k).snd = (k : R) * z.fst ^ (k - 1) * z.snd
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := snd_dual_pow z (k := k + 1) (by omega)
    rw [pow_succ, DualNumber.snd_mul, ih, fst_pow]
    change z.fst ^ (k + 1) * z.snd + ((k + 1 : ℕ) : R) * z.fst ^ k * z.snd * z.fst =
      ((k + 2 : ℕ) : R) * z.fst ^ (k + 1) * z.snd
    rw [Nat.cast_add, Nat.cast_one]
    have hpow : z.fst ^ (k + 1) = z.fst ^ k * z.fst := pow_succ z.fst k
    rw [hpow]
    push_cast
    ring

private lemma modeSliceMatrix_mulVec_apply {k : ℕ} (As : Hypermatrix (k + 1) V ℝ)
    (xs xd : V → ℝ) (p : Fin k) (i : V) :
    (modeSliceMatrix (Nat.succ_pos k) As xs p.succ *ᵥ xd) i =
      ∑ t : Fin k → V,
        As (Fin.cons i t) * (xd (t p) * ∏ q ∈ Finset.univ.erase p, xs (t q)) := by
  classical
  simp only [mulVec, dotProduct, modeSliceMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hcollapse : ∀ idx : Fin (k + 1) → V,
      (∑ j : V,
        (if idx ⟨0, Nat.succ_pos k⟩ = i ∧ idx p.succ = j then
          As idx * ∏ q ∈ (Finset.univ.erase ⟨0, Nat.succ_pos k⟩).erase p.succ, xs (idx q)
        else 0) * xd j) =
      if idx 0 = i then
        As idx * (xd (idx p.succ) *
          ∏ q ∈ (Finset.univ.erase 0).erase p.succ, xs (idx q))
      else 0 := fun idx ↦ by
    have h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = 0 := rfl
    by_cases hi : idx 0 = i
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hi), Finset.sum_eq_single (idx p.succ)]
      · simp only [h0, hi, true_and, ↓reduceIte]
        ring
      · intro j _ hjne
        have hne : ¬ (idx ⟨0, Nat.succ_pos k⟩ = i ∧ idx p.succ = j) := fun h ↦ hjne h.2.symm
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne), zero_mul]
      · intro hnot
        exact absurd (Finset.mem_univ (idx p.succ)) hnot
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hi)]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have hne : ¬ (idx ⟨0, Nat.succ_pos k⟩ = i ∧ idx p.succ = j) := fun h ↦ hi (h0 ▸ h.1)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne), zero_mul]
  simp_rw [hcollapse]
  rw [← Equiv.sum_comp (Hypermatrix.equivCons (r := k) (V := V)), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [Hypermatrix.equivCons_apply, Hypermatrix.consIdx_def, Fin.cons_zero, ↓reduceIte,
      Fin.cons_succ]
    congr 2
    refine Finset.prod_bij (fun q _ ↦ q.pred (by
        intro hq0
        have hmem := (Finset.mem_erase.mp (Finset.mem_erase.mp ‹_›).2).1
        exact hmem hq0))
      (fun q hq ↦ by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro hqp
        have hqsucc := (Finset.mem_erase.mp hq).1
        apply hqsucc
        have hq0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
        rw [← Fin.succ_pred q hq0, hqp])
      (fun q1 hq1 q2 hq2 heq ↦ by
        have h1 : q1 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq1).2).1
        have h2 : q2 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq2).2).1
        rw [← Fin.succ_pred q1 h1, ← Fin.succ_pred q2 h2, heq])
      (fun q hq ↦ ⟨q.succ, Finset.mem_erase.mpr ⟨Fin.succ_inj.ne.mpr (Finset.mem_erase.mp hq).1,
        Finset.mem_erase.mpr ⟨Fin.succ_ne_zero q, Finset.mem_univ _⟩⟩, Fin.pred_succ q⟩)
      (fun q hq ↦ by
        have h0 : q ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
        cases q using Fin.cases with
        | zero => exact (h0 rfl).elim
        | succ q' => rfl)
  · intro b _ hbi
    exact Finset.sum_eq_zero fun t _ ↦ by
      simp [Hypermatrix.equivCons_apply, hbi]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private lemma sum_modeSliceMatrix_mulVec {k : ℕ} (As : Hypermatrix (k + 1) V ℝ) (xs xd : V → ℝ)
    (i : V) :
    ((∑ m' ∈ Finset.univ.erase (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)),
        modeSliceMatrix (Nat.succ_pos k) As xs m') *ᵥ xd) i =
      ∑ t : Fin k → V,
        As (Fin.cons i t) * ∑ p : Fin k, xd (t p) * ∏ q ∈ Finset.univ.erase p, xs (t q) := by
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  have heq : (∑ m' ∈ Finset.univ.erase (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)),
      (modeSliceMatrix (Nat.succ_pos k) As xs m' *ᵥ xd) i) =
      ∑ p : Fin k, (modeSliceMatrix (Nat.succ_pos k) As xs p.succ *ᵥ xd) i := by
    refine Finset.sum_bij (fun m' hm' ↦ m'.pred (by
        have hne : m' ≠ ⟨0, Nat.succ_pos k⟩ := (Finset.mem_erase.mp hm').1
        exact hne))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb heq' ↦ by
        rw [← Fin.succ_pred a (Finset.mem_erase.mp ha).1,
          ← Fin.succ_pred b (Finset.mem_erase.mp hb).1, heq'])
      (fun p _ ↦ ⟨p.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero p, Finset.mem_univ _⟩,
        Fin.pred_succ p⟩)
      (fun a ha ↦ by
        have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
        congr 2
        exact (Fin.succ_pred a ha0).symm)
  rw [heq]
  simp_rw [modeSliceMatrix_mulVec_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- Contract form identity relating `contract (Ad - λ_d ℐ) xs` and
`contract Ad xs - λ_d • powVec (m - 1) xs`. -/
theorem contract_sub_smul_unitTensor [DecidableEq V] {m : ℕ} (hm : 1 ≤ m)
    (Ad : Hypermatrix m V ℝ) (lam_d : ℝ) (xs : V → ℝ) :
    Hypermatrix.contract (Ad - lam_d • Hypermatrix.unitTensor m V) xs =
      Hypermatrix.contract Ad xs - lam_d • Hypermatrix.powVec (m - 1) xs := by
  rw [Hypermatrix.contract_sub, Hypermatrix.contract_smul_left]
  ext i
  simp [Hypermatrix.contract_unitTensor_apply hm]

/-- **Theorem 3.1** (`0928.tex:129-178`): for a dual tensor `A = A_s + A_d ε` of order `m ≥ 2`,
`A x^{m-1} = λ x^{[m-1]}` holds iff `A_s x_s^{m-1} = λ_s x_s^{[m-1]}` and
`M x_d = A_d x_s^{m-1} - λ_d x_s^{[m-1]}` where `M = dualLinearization hm A_s λ_s x_s`. -/
theorem thm3_1 [DecidableEq V] {m : ℕ} (hm : 2 ≤ m) (A : Hypermatrix m V ℝ[ε]) (lam : ℝ[ε])
    (x : V → ℝ[ε]) :
    Hypermatrix.contract A x = lam • Hypermatrix.powVec (m - 1) x ↔
      Hypermatrix.contract (stdPartTensor A) (stdPartVec x) =
          lam.fst • Hypermatrix.powVec (m - 1) (stdPartVec x) ∧
        dualLinearization hm (stdPartTensor A) lam.fst (stdPartVec x) *ᵥ (dualPartVec x) =
          Hypermatrix.contract (dualPartTensor A) (stdPartVec x) -
            lam.snd • Hypermatrix.powVec (m - 1) (stdPartVec x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let As := stdPartTensor A
  let Ad := dualPartTensor A
  let xs := stdPartVec x
  let xd := dualPartVec x
  have hfst : ∀ i : V, (Hypermatrix.contract A x i).fst = Hypermatrix.contract As xs i := fun i ↦ by
    simp only [Hypermatrix.contract_apply_succ, fst_sum, fst_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hp : (∏ j : Fin (k + 1), x (t j)).fst = ∏ j : Fin (k + 1), xs (t j) :=
      map_prod (fstHom ℝ ℝ ℝ) (fun j ↦ x (t j)) Finset.univ
    rw [hp]
    rfl
  have hpowfst : ∀ i : V, ((lam • Hypermatrix.powVec (k + 2 - 1) x) i).fst =
      (lam.fst • Hypermatrix.powVec (k + 2 - 1) xs) i := fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply, fst_mul, fst_pow]
    rfl
  have hsnd : ∀ i : V, (Hypermatrix.contract A x i).snd =
      ((∑ m' ∈ Finset.univ.erase (⟨0, Nat.succ_pos (k + 1)⟩ : Fin (k + 2)),
          modeSliceMatrix (Nat.succ_pos (k + 1)) As xs m') *ᵥ xd) i +
        Hypermatrix.contract Ad xs i := fun i ↦ by
    simp only [Hypermatrix.contract_apply_succ, snd_sum, DualNumber.snd_mul,
      snd_finset_prod_univ]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [sum_modeSliceMatrix_mulVec (k := k + 1) As xs xd i]
      rfl
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hp : (∏ j : Fin (k + 1), x (t j)).fst = ∏ j : Fin (k + 1), xs (t j) :=
        map_prod (fstHom ℝ ℝ ℝ) (fun j ↦ x (t j)) Finset.univ
      rw [hp]
      rfl
  have hpowsnd : ∀ i : V, ((lam • Hypermatrix.powVec (k + 2 - 1) x) i).snd =
      lam.fst * (((k + 1 : ℕ) : ℝ) * xs i ^ k * xd i) + lam.snd * xs i ^ (k + 1) := fun i ↦ by
    simp only [show k + 2 - 1 = k + 1 by omega, Pi.smul_apply, smul_eq_mul,
      Hypermatrix.powVec_apply, DualNumber.snd_mul, fst_pow,
      snd_dual_pow (x i) (by omega : 1 ≤ k + 1), Nat.add_sub_cancel,
      xs, xd, stdPartVec_apply, dualPartVec_apply]
  constructor
  · intro heq
    have h1 : Hypermatrix.contract As xs = lam.fst • Hypermatrix.powVec (k + 2 - 1) xs := by
      ext i
      rw [← hfst i, ← hpowfst i, heq]
    refine ⟨h1, ?_⟩
    ext i
    have hi := congrArg TrivSqZeroExt.snd (congrFun heq i)
    rw [hsnd i, hpowsnd i] at hi
    rw [dualLinearization_def, sub_mulVec, Pi.sub_apply, mulVec_diagonal]
    simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply]
    have hdiag : (((k + 1 : ℕ) : ℝ) * lam.fst * xs i ^ k) * xd i =
        lam.fst * (((k + 1 : ℕ) : ℝ) * xs i ^ k * xd i) := by ring
    linarith
  · rintro ⟨h1, h2⟩
    ext i
    · rw [hfst i, hpowfst i, h1]
    · rw [hsnd i, hpowsnd i]
      have hi := congrFun h2 i
      rw [dualLinearization_def, sub_mulVec, Pi.sub_apply, mulVec_diagonal] at hi
      simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] at hi
      have hdiag : (((k + 1 : ℕ) : ℝ) * lam.fst * xs i ^ k) * xd i =
          lam.fst * (((k + 1 : ℕ) : ℝ) * xs i ^ k * xd i) := by ring
      linarith

/-- Symmetric case of Theorem 3.1 (`0928.tex:138-141`): when `A_s` is symmetric,
`M = (m - 1)(λ_s diag(x_s)^{m-2} - A)` where `A = symmetricTensorMatrix hm A_s x_s`. -/
theorem thm3_1_isSymmetric [DecidableEq V] {m : ℕ} (hm : 2 ≤ m) {A : Hypermatrix m V ℝ[ε]}
    (hSym : (stdPartTensor A).IsSymmetric) (lam : ℝ[ε]) (x : V → ℝ[ε]) :
    Hypermatrix.contract A x = lam • Hypermatrix.powVec (m - 1) x ↔
      Hypermatrix.contract (stdPartTensor A) (stdPartVec x) =
          lam.fst • Hypermatrix.powVec (m - 1) (stdPartVec x) ∧
        (((m - 1 : ℕ) : ℝ) •
            (diagonal (fun i ↦ lam.fst * stdPartVec x i ^ (m - 2)) -
              symmetricTensorMatrix hm (stdPartTensor A) (stdPartVec x))) *ᵥ (dualPartVec x) =
          Hypermatrix.contract (dualPartTensor A) (stdPartVec x) -
            lam.snd • Hypermatrix.powVec (m - 1) (stdPartVec x) := by
  rw [thm3_1 hm A lam x, dualLinearization_of_isSymmetric hm hSym]

end Linearization

/-! ### 2. Spectral properties of dual tensors (Theorems 3.2 and 3.3) -/

section PerronFrobeniusDual

variable {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma modeSliceMatrix_mulVec_xs {m : ℕ} (hm : 0 < m) (As : Hypermatrix m V ℝ)
    (xs : V → ℝ) (k : Fin m) (hk : 1 ≤ k.val) :
    modeSliceMatrix hm As xs k *ᵥ xs = Hypermatrix.contract As xs := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hkne : k ≠ 0 := fun h ↦ by simp [h] at hk
  let p : Fin r := k.pred hkne
  have hpsucc : p.succ = k := Fin.succ_pred k hkne
  rw [← hpsucc]
  ext i
  rw [modeSliceMatrix_mulVec_apply, Hypermatrix.contract_apply_succ]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ (fun q ↦ xs (t q)) (Finset.mem_univ p)]

/-- If `As x_s^{m-1} = λ_s x_s^{[m-1]}` and `m ≥ 2`, then `M x_s = 0`. -/
theorem dualLinearization_mulVec_eq_zero (hm : 2 ≤ m) {As : Hypermatrix m V ℝ}
    {lam_s : ℝ} {xs : V → ℝ}
    (heig : Hypermatrix.contract As xs = lam_s • Hypermatrix.powVec (m - 1) xs) :
    dualLinearization hm As lam_s xs *ᵥ xs = 0 := by
  rw [dualLinearization_def, sub_mulVec, Matrix.sum_mulVec]
  have hsum : ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m),
      (modeSliceMatrix (by omega) As xs k *ᵥ xs) =
      ((m - 1 : ℕ) : ℝ) • Hypermatrix.contract As xs := by
    have hcongr : ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m),
          (modeSliceMatrix (by omega) As xs k *ᵥ xs) =
        ∑ _k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), Hypermatrix.contract As xs := by
      refine Finset.sum_congr rfl fun k hk ↦ modeSliceMatrix_mulVec_xs (by omega) As xs k ?_
      have hne : k.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
      omega
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [hsum, heig]
  ext i
  simp only [Pi.sub_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
    Hypermatrix.powVec_apply, Pi.zero_apply]
  have hexp : xs i ^ (m - 2) * xs i = xs i ^ (m - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ m)
    simp [pow_succ]
  rw [mul_assoc, mul_assoc, hexp]
  ring

/-- When `As ≥ 0` and `x_s ≥ 0`, `M = dualLinearization hm As λ_s x_s` is a Z-matrix. -/
theorem isZMatrix_dualLinearization (hm : 2 ≤ m) {As : Hypermatrix m V ℝ}
    (hNonneg : As.IsNonneg) (lam_s : ℝ) {xs : V → ℝ} (hxs : ∀ i : V, 0 ≤ xs i) :
    (dualLinearization hm As lam_s xs).IsZMatrix := by
  refine Matrix.isZMatrix_iff.mpr fun i j hij ↦ ?_
  rw [dualLinearization_apply, diagonal_apply_ne _ hij, zero_sub, neg_nonpos]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [modeSliceMatrix_apply]
  refine Finset.sum_nonneg fun idx _ ↦ ?_
  split_ifs
  · exact mul_nonneg (hNonneg idx) (Finset.prod_nonneg fun q _ ↦ hxs (idx q))
  · exact le_rfl

/-- When `As ≥ 0` is weakly irreducible and `x_s > 0`, `M` is block-irreducible. -/
theorem isBlockIrreducible_dualLinearization [Nonempty V] (hm : 2 ≤ m) {As : Hypermatrix m V ℝ}
    (hNonneg : As.IsNonneg) (hIrr : As.IsWeaklyIrreducible) (lam_s : ℝ) {xs : V → ℝ}
    (hxs : ∀ i : V, 0 < xs i) :
    (dualLinearization hm As lam_s xs).IsBlockIrreducible := by
  have hZ := isZMatrix_dualLinearization hm hNonneg lam_s fun i ↦ (hxs i).le
  rw [hZ.isBlockIrreducible_iff_forall_reflTransGen_neg]
  have hConn : As.digraph.IsStronglyConnected :=
    (Hypermatrix.isStronglyConnected_digraph_iff_isWeaklyIrreducible hm hNonneg).mpr hIrr
  intro a b
  have hpath := hConn a b
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v _ huv ih =>
    by_cases heq : u = v
    · subst heq; exact ih
    · refine ih.tail ⟨heq, ?_⟩
      obtain ⟨idx, hne0, ⟨h0pos, h0eq⟩, ⟨k, hk1, hkv⟩⟩ := huv
      have hpos_idx : 0 < As idx := lt_of_le_of_ne (hNonneg idx) hne0.symm
      have hkmem : k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m) :=
        Finset.mem_erase.mpr ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega,
          Finset.mem_univ _⟩
      have hterm_pos : 0 < modeSliceMatrix (by omega) As xs k u v := by
        rw [modeSliceMatrix_apply]
        refine Finset.sum_pos' (fun idx' _ ↦ by
          split_ifs
          · exact mul_nonneg (hNonneg idx') (Finset.prod_nonneg fun q _ ↦ (hxs (idx' q)).le)
          · exact le_rfl) ⟨idx, Finset.mem_univ _, ?_⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h0eq, hkv⟩)]
        exact mul_pos hpos_idx (Finset.prod_pos fun q _ ↦ hxs (idx q))
      have hsum_pos : 0 < ∑ k' ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m),
          modeSliceMatrix (by omega) As xs k' u v :=
        Finset.sum_pos' (fun k' _ ↦ by
          rw [modeSliceMatrix_apply]
          exact Finset.sum_nonneg fun idx' _ ↦ by
            split_ifs
            · exact mul_nonneg (hNonneg idx') (Finset.prod_nonneg fun q _ ↦ (hxs (idx' q)).le)
            · exact le_rfl) ⟨k, hkmem, hterm_pos⟩
      rw [Matrix.neg_apply, dualLinearization_apply, diagonal_apply_ne _ heq, zero_sub, neg_neg]
      exact hsum_pos

/-- Whenever `As` is weakly irreducible nonnegative (`2 ≤ m`) and `As.IsEigenvector λ_s x_s`
with `x_s > 0`, `M = dualLinearization hm As λ_s x_s` is an irreducible singular M-matrix. -/
theorem isSingularMMatrix_dualLinearization [Nonempty V] (hm : 2 ≤ m) {As : Hypermatrix m V ℝ}
    (hNonneg : As.IsNonneg) (hIrr : As.IsWeaklyIrreducible) {lam_s : ℝ} {xs : V → ℝ}
    (hxs : ∀ i : V, 0 < xs i) (heig : As.IsEigenvector lam_s xs) :
    (dualLinearization hm As lam_s xs).IsBlockIrreducible ∧
      (dualLinearization hm As lam_s xs).IsSingularMMatrix :=
  lem2_2 (isZMatrix_dualLinearization hm hNonneg lam_s fun i ↦ (hxs i).le)
    (isBlockIrreducible_dualLinearization hm hNonneg hIrr lam_s hxs) hxs
    (dualLinearization_mulVec_eq_zero hm heig.2)

/-- **Theorem 3.2 (Arbitrary positive eigenpair form)** (`0928.tex:180-228`): for any dual
tensor `A = A_s + A_d ε` (`2 ≤ m`, `[Nontrivial V]`) with weakly irreducible nonnegative `A_s`,
and ANY positive dual eigenpair `(λ, x)` of `A`, parts (1)–(3) hold verbatim, together with the
sharp repairs of parts (2) (`y = ‖x_s‖₂⁻¹ x_s` when `A_s` is symmetric) and (4) (exact formula
under `y ⬝ᵥ x_d = 0`, under `x_s ⬝ᵥ x_d = 0` when `A_s` is symmetric, and the general projection
formula under `x_s ⬝ᵥ x_d = 0`). -/
theorem thm3_2_of_isDualEigenvector [Nontrivial V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ[ε]}
    (hNonneg : (stdPartTensor A).IsNonneg) (hIrr : (stdPartTensor A).IsWeaklyIrreducible)
    {lam : ℝ[ε]} {x : V → ℝ[ε]} (hx_pos : IsPosDualVec x)
    (heig : IsDualEigenvector A lam x) :
    let As := stdPartTensor A
    let Ad := dualPartTensor A
    let xs := stdPartVec x
    let xd := dualPartVec x
    let M := dualLinearization hm As lam.fst xs
    let b := Hypermatrix.contract Ad xs - lam.snd • Hypermatrix.powVec (m - 1) xs
    (lam.fst = As.spectralRadius ∧ As.IsEigenvector lam.fst xs) ∧
    (M.IsBlockIrreducible ∧ M.IsSingularMMatrix ∧
      (∀ z : V → ℝ, M *ᵥ z = 0 ↔ ∃ c : ℝ, z = c • xs) ∧
      ∃! y : V → ℝ, (∀ i, 0 < y i) ∧ (∑ i : V, y i ^ 2 = 1) ∧ y ᵥ* M = 0 ∧
        lam.snd = (y ⬝ᵥ Hypermatrix.contract Ad xs) /
          (y ⬝ᵥ Hypermatrix.powVec (m - 1) xs) ∧
        (As.IsSymmetric → y = (Real.sqrt (xs ⬝ᵥ xs))⁻¹ • xs ∧
          lam.snd = (xs ⬝ᵥ Hypermatrix.contract Ad xs) /
            (xs ⬝ᵥ Hypermatrix.powVec (m - 1) xs))) ∧
    (∀ M1 : Matrix V V ℝ, M.IsInnerInverse M1 →
      (∃ c : ℝ, xd = M1 *ᵥ b + c • xs) ∧
      ∀ z ∈ { w : V → ℝ | ∃ c : ℝ, w = M1 *ᵥ b + c • xs },
        IsPosDualVec (mkDualVec xs z) ∧ IsDualEigenvector A lam (mkDualVec xs z)) ∧
    ((∀ y : V → ℝ, (∀ i, 0 < y i) → y ᵥ* M = 0 → y ⬝ᵥ xd = 0 → xd = drazinInverse M *ᵥ b) ∧
     (As.IsSymmetric → xs ⬝ᵥ xd = 0 → xd = drazinInverse M *ᵥ b) ∧
     (xs ⬝ᵥ xd = 0 →
        xd = drazinInverse M *ᵥ b - ((xs ⬝ᵥ (drazinInverse M *ᵥ b)) / (xs ⬝ᵥ xs)) • xs)) := by
  intro As Ad xs xd M b
  have h1eq := (thm3_1 hm A lam x).mp heig.2
  have hxs_pos : ∀ i : V, 0 < xs i := isPosDualVec_iff.mp hx_pos
  have hxs_ne : xs ≠ 0 := stdPartVec_ne_zero_of_isPosDualVec hx_pos
  have hAs_eig : As.IsEigenvector lam.fst xs := ⟨hxs_ne, h1eq.1⟩
  have hlam_eq : lam.fst = As.spectralRadius := by
    have hp := Hypermatrix.isEigenvector_perronEigenvector hm hNonneg hIrr
    exact Hypermatrix.eq_of_isEigenvector_of_mem_posOrthant (by omega) hNonneg
      (Hypermatrix.mem_posOrthant.mpr hxs_pos)
      (Hypermatrix.perronEigenvector_mem_posOrthant hm As) hAs_eig hp
  have ⟨hMirr, hMsing⟩ := isSingularMMatrix_dualLinearization hm hNonneg hIrr hxs_pos hAs_eig
  have hMgrp : IsGroupInvertible M :=
    isGroupInvertible_of_isIrreducible_isSingularMMatrix hMirr hMsing
  have hker : ∀ z : V → ℝ, M *ᵥ z = 0 ↔ ∃ c : ℝ, z = c • xs :=
    fun z ↦ irreducibleSingularMMatrix_ker_eq_span hMirr hMsing hxs_pos
      (dualLinearization_mulVec_eq_zero hm hAs_eig.2) z
  obtain ⟨y₀, ⟨hy₀_pos, hy₀_unit, hy₀M⟩, hy₀_uniq⟩ :=
    existsUnique_pos_unit_vecMul_eq_zero_of_isSingularMMatrix hMirr hMsing
  have hlam_d_of : ∀ y : V → ℝ, (∀ i, 0 < y i) → y ᵥ* M = 0 →
      lam.snd = (y ⬝ᵥ Hypermatrix.contract Ad xs) / (y ⬝ᵥ Hypermatrix.powVec (m - 1) xs) := by
    intro y hy_pos hyM
    have hyb : y ⬝ᵥ b = 0 := by
      have hMb : M *ᵥ xd = b := h1eq.2
      rw [← hMb, Matrix.dotProduct_mulVec, hyM, zero_dotProduct]
    have hpow_pos : 0 < y ⬝ᵥ Hypermatrix.powVec (m - 1) xs := by
      obtain ⟨i₀⟩ := ‹Nontrivial V›.to_nonempty
      refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hy_pos i).le
          (pow_nonneg (hxs_pos i).le _))
        ⟨i₀, Finset.mem_univ i₀, mul_pos (hy_pos i₀) (pow_pos (hxs_pos i₀) _)⟩
    have hsplit : y ⬝ᵥ Hypermatrix.contract Ad xs -
        lam.snd * (y ⬝ᵥ Hypermatrix.powVec (m - 1) xs) = 0 := by
      simpa [b, dotProduct_sub, dotProduct_smul, smul_eq_mul] using hyb
    exact eq_div_of_mul_eq hpow_pos.ne' (by linarith)
  have hsym_y : As.IsSymmetric →
      y₀ = (Real.sqrt (xs ⬝ᵥ xs))⁻¹ • xs ∧
        lam.snd = (xs ⬝ᵥ Hypermatrix.contract Ad xs) /
          (xs ⬝ᵥ Hypermatrix.powVec (m - 1) xs) := by
    intro hSym
    have hMsym : M.IsSymm := isSymm_dualLinearization hm hSym lam.fst xs
    have hMxs : M *ᵥ xs = 0 := dualLinearization_mulVec_eq_zero hm hAs_eig.2
    have hxsM : xs ᵥ* M = 0 := by
      rwa [← mulVec_transpose, hMsym.eq]
    have hxx_pos : 0 < xs ⬝ᵥ xs := by
      obtain ⟨i₀⟩ := ‹Nontrivial V›.to_nonempty
      exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (xs i))
        ⟨i₀, Finset.mem_univ i₀, mul_pos (hxs_pos i₀) (hxs_pos i₀)⟩
    let c : ℝ := (Real.sqrt (xs ⬝ᵥ xs))⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hxx_pos)
    let y1 : V → ℝ := c • xs
    have hy1_pos : ∀ i, 0 < y1 i := fun i ↦ mul_pos hc_pos (hxs_pos i)
    have hy1_unit : ∑ i : V, y1 i ^ 2 = 1 := by
      have hsq : Real.sqrt (xs ⬝ᵥ xs) ^ 2 = xs ⬝ᵥ xs := Real.sq_sqrt hxx_pos.le
      calc
        ∑ i : V, y1 i ^ 2 = c ^ 2 * (xs ⬝ᵥ xs) := by
          simp only [y1, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        _ = 1 := by
          rw [show c ^ 2 = (Real.sqrt (xs ⬝ᵥ xs) ^ 2)⁻¹ by simp [c, inv_pow], hsq]
          exact inv_mul_cancel₀ hxx_pos.ne'
    have hy1M : y1 ᵥ* M = 0 := by
      rw [show y1 = c • xs from rfl, smul_vecMul, hxsM, smul_zero]
    have hy_eq : y₀ = y1 := hy₀_uniq y1 ⟨hy1_pos, hy1_unit, hy1M⟩ |>.symm
    refine ⟨hy_eq, hlam_d_of xs hxs_pos hxsM⟩
  refine ⟨⟨hlam_eq, hAs_eig⟩, ⟨hMirr, hMsing, hker, ⟨y₀, ⟨hy₀_pos, hy₀_unit, hy₀M,
      hlam_d_of y₀ hy₀_pos hy₀M, hsym_y⟩, fun y ⟨hy_pos, hy_unit, hyM, _⟩ ↦
        hy₀_uniq y ⟨hy_pos, hy_unit, hyM⟩⟩⟩, ?_, ?_⟩
  · intro M1 hM1
    have hMb_in : M *ᵥ (M1 *ᵥ b) = b := by
      have hb_range : b ∈ Set.range M.mulVec := ⟨xd, h1eq.2⟩
      exact hM1.exists_mulVec_eq_iff.mp hb_range
    constructor
    · have hsub0 : M *ᵥ (xd - M1 *ᵥ b) = 0 := by
        rw [mulVec_sub, h1eq.2, hMb_in, sub_self]
      obtain ⟨c, hc⟩ := (hker (xd - M1 *ᵥ b)).mp hsub0
      refine ⟨c, ?_⟩
      ext i
      have hi := congrFun hc i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · rintro z ⟨c, rfl⟩
      refine ⟨isPosDualVec_mkDualVec.mpr hxs_pos, ⟨?_, ?_⟩⟩
      · simpa only [stdPartVec_mkDualVec] using hxs_ne
      · rw [thm3_1 hm A lam (mkDualVec xs (M1 *ᵥ b + c • xs))]
        simp only [stdPartVec_mkDualVec, dualPartVec_mkDualVec]
        refine ⟨hAs_eig.2, ?_⟩
        rw [mulVec_add, hMb_in, mulVec_smul, dualLinearization_mulVec_eq_zero hm hAs_eig.2,
          smul_zero, add_zero]
  · have hDrazinInner : M.IsInnerInverse (drazinInverse M) :=
      hMgrp.isReflexiveInverse_drazinInverse.isInnerInverse
    have hMb_in : M *ᵥ (drazinInverse M *ᵥ b) = b :=
      hDrazinInner.exists_mulVec_eq_iff.mp ⟨xd, h1eq.2⟩
    have hc_eq : ∃ c : ℝ, xd = drazinInverse M *ᵥ b + c • xs := by
      have hsub0 : M *ᵥ (xd - drazinInverse M *ᵥ b) = 0 := by
        rw [mulVec_sub, h1eq.2, hMb_in, sub_self]
      obtain ⟨c, hc⟩ := (hker (xd - drazinInverse M *ᵥ b)).mp hsub0
      refine ⟨c, ?_⟩
      ext i
      have hi := congrFun hc i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hy_drazin : ∀ y : V → ℝ, (∀ i, 0 < y i) → y ᵥ* M = 0 → y ⬝ᵥ xd = 0 →
        xd = drazinInverse M *ᵥ b := by
      intro y hy_pos hyM hyxd
      have hyM_drazin : y ᵥ* drazinInverse M = 0 := by
        have hd := hMgrp.isDrazinInverseOf_drazinInverse
        have heq1 : drazinInverse M = M * drazinInverse M ^ 2 := by
          simpa [pow_one] using eq_pow_mul_pow_succ_of_commute_of_mul_self hd.commute hd.mul_self 1
        rw [heq1, ← vecMul_vecMul, hyM, zero_vecMul]
      obtain ⟨c, hc⟩ := hc_eq
      have hdot_dr : y ⬝ᵥ (drazinInverse M *ᵥ b) = 0 := by
        rw [Matrix.dotProduct_mulVec, hyM_drazin, zero_dotProduct]
      have hdot_c : c * (y ⬝ᵥ xs) = 0 := by
        have := congrArg (dotProduct y) hc
        rw [hyxd, dotProduct_add, hdot_dr, zero_add, dotProduct_smul, smul_eq_mul] at this
        exact this.symm
      have hyxs_pos : 0 < y ⬝ᵥ xs := by
        obtain ⟨i₀⟩ := ‹Nontrivial V›.to_nonempty
        exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hy_pos i).le (hxs_pos i).le)
          ⟨i₀, Finset.mem_univ i₀, mul_pos (hy_pos i₀) (hxs_pos i₀)⟩
      have hc0 : c = 0 := (mul_eq_zero.mp hdot_c).resolve_right hyxs_pos.ne'
      rw [hc, hc0, zero_smul, add_zero]
    refine ⟨hy_drazin, ?_, ?_⟩
    · intro hSym hxsxd
      have hMsym : M.IsSymm := isSymm_dualLinearization hm hSym lam.fst xs
      have hxsM : xs ᵥ* M = 0 := by
        rw [← mulVec_transpose, hMsym.eq]
        exact dualLinearization_mulVec_eq_zero hm hAs_eig.2
      exact hy_drazin xs hxs_pos hxsM hxsxd
    · intro hxsxd
      obtain ⟨c, hc⟩ := hc_eq
      have hxx_pos : 0 < xs ⬝ᵥ xs := by
        obtain ⟨i₀⟩ := ‹Nontrivial V›.to_nonempty
        exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (xs i))
          ⟨i₀, Finset.mem_univ i₀, mul_pos (hxs_pos i₀) (hxs_pos i₀)⟩
      have hdot : xs ⬝ᵥ (drazinInverse M *ᵥ b) + c * (xs ⬝ᵥ xs) = 0 := by
        have := congrArg (dotProduct xs) hc
        rw [hxsxd, dotProduct_add, dotProduct_smul, smul_eq_mul] at this
        exact this.symm
      have hcval : c = -((xs ⬝ᵥ (drazinInverse M *ᵥ b)) / (xs ⬝ᵥ xs)) := by
        have hmul : c * (xs ⬝ᵥ xs) = -(xs ⬝ᵥ (drazinInverse M *ᵥ b)) := by linarith
        rw [eq_div_of_mul_eq hxx_pos.ne' hmul, neg_div]
      rw [hc, hcval, neg_smul, ← sub_eq_add_neg]

/-- **Theorem 3.2 (Existence and structure)** (`0928.tex:180-228`): any dual tensor
`A = A_s + A_d ε` (`2 ≤ m`, `[Nontrivial V]`) with weakly irreducible nonnegative standard part
`A_s` admits a positive dual eigenvalue `λ = λ_s + λ_d ε` and a positive dual eigenvector
`x = x_s + x_d ε` (explicitly chosen with `x_s = perronEigenvector hm A_s` and `x_s ⬝ᵥ x_d = 0`),
satisfying parts (1)–(3) and the sharp repairs of parts (2) and (4). -/
theorem thm3_2 [Nontrivial V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ[ε]}
    (hNonneg : (stdPartTensor A).IsNonneg) (hIrr : (stdPartTensor A).IsWeaklyIrreducible) :
    ∃ (lam : ℝ[ε]) (x : V → ℝ[ε]),
      IsPosDualNumber lam ∧ IsPosDualVec x ∧ IsDualEigenvector A lam x ∧
      (stdPartVec x) ⬝ᵥ (dualPartVec x) = 0 ∧
      lam.fst = (stdPartTensor A).spectralRadius ∧
      (stdPartTensor A).IsEigenvector lam.fst (stdPartVec x) ∧
      let M := dualLinearization hm (stdPartTensor A) lam.fst (stdPartVec x)
      let b := Hypermatrix.contract (dualPartTensor A) (stdPartVec x) -
        lam.snd • Hypermatrix.powVec (m - 1) (stdPartVec x)
      (M.IsBlockIrreducible ∧ M.IsSingularMMatrix ∧
        (∀ z : V → ℝ, M *ᵥ z = 0 ↔ ∃ c : ℝ, z = c • stdPartVec x) ∧
        ∃! y : V → ℝ, (∀ i, 0 < y i) ∧ (∑ i : V, y i ^ 2 = 1) ∧ y ᵥ* M = 0 ∧
          lam.snd = (y ⬝ᵥ Hypermatrix.contract (dualPartTensor A) (stdPartVec x)) /
            (y ⬝ᵥ Hypermatrix.powVec (m - 1) (stdPartVec x)) ∧
          ((stdPartTensor A).IsSymmetric →
            y = (Real.sqrt (stdPartVec x ⬝ᵥ stdPartVec x))⁻¹ • stdPartVec x ∧
            lam.snd = (stdPartVec x ⬝ᵥ Hypermatrix.contract (dualPartTensor A) (stdPartVec x)) /
              (stdPartVec x ⬝ᵥ Hypermatrix.powVec (m - 1) (stdPartVec x)))) ∧
      (∀ M1 : Matrix V V ℝ, M.IsInnerInverse M1 →
        (∃ c : ℝ, dualPartVec x = M1 *ᵥ b + c • stdPartVec x) ∧
        ∀ z ∈ { w : V → ℝ | ∃ c : ℝ, w = M1 *ᵥ b + c • stdPartVec x },
          IsPosDualVec (mkDualVec (stdPartVec x) z) ∧
          IsDualEigenvector A lam (mkDualVec (stdPartVec x) z)) ∧
      ((∀ y : V → ℝ, (∀ i, 0 < y i) → y ᵥ* M = 0 → y ⬝ᵥ dualPartVec x = 0 →
          dualPartVec x = drazinInverse M *ᵥ b) ∧
       ((stdPartTensor A).IsSymmetric → dualPartVec x = drazinInverse M *ᵥ b) ∧
       dualPartVec x = drazinInverse M *ᵥ b -
         ((stdPartVec x ⬝ᵥ (drazinInverse M *ᵥ b)) / (stdPartVec x ⬝ᵥ stdPartVec x)) •
           stdPartVec x) := by
  let As := stdPartTensor A
  let Ad := dualPartTensor A
  let xs : V → ℝ := Hypermatrix.perronEigenvector hm As
  let lam_s : ℝ := As.spectralRadius
  have hlam_s_pos : 0 < lam_s := hIrr.spectralRadius_pos hm hNonneg
  have hxs_pos : ∀ i : V, 0 < xs i :=
    Hypermatrix.mem_posOrthant.mp (Hypermatrix.perronEigenvector_mem_posOrthant hm As)
  have hxs_ne : xs ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nontrivial V›.to_nonempty
    exact Function.ne_iff.mpr ⟨i₀, (hxs_pos i₀).ne'⟩
  have hAs_eig : As.IsEigenvector lam_s xs :=
    Hypermatrix.isEigenvector_perronEigenvector hm hNonneg hIrr
  let M := dualLinearization hm As lam_s xs
  have ⟨hMirr, hMsing⟩ := isSingularMMatrix_dualLinearization hm hNonneg hIrr hxs_pos hAs_eig
  obtain ⟨y₀, ⟨hy₀_pos, _, hy₀M⟩, _⟩ :=
    existsUnique_pos_unit_vecMul_eq_zero_of_isSingularMMatrix hMirr hMsing
  have hpow_pos : 0 < y₀ ⬝ᵥ Hypermatrix.powVec (m - 1) xs := by
    obtain ⟨i₀⟩ := ‹Nontrivial V›.to_nonempty
    refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hy₀_pos i).le (pow_nonneg (hxs_pos i).le _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hy₀_pos i₀) (pow_pos (hxs_pos i₀) _)⟩
  let lam_d : ℝ := (y₀ ⬝ᵥ Hypermatrix.contract Ad xs) / (y₀ ⬝ᵥ Hypermatrix.powVec (m - 1) xs)
  let lam : ℝ[ε] := inl lam_s + inr lam_d
  let b : V → ℝ := Hypermatrix.contract Ad xs - lam_d • Hypermatrix.powVec (m - 1) xs
  have hy₀b : y₀ ⬝ᵥ b = 0 := by
    have hmul : lam_d * (y₀ ⬝ᵥ Hypermatrix.powVec (m - 1) xs) =
        y₀ ⬝ᵥ Hypermatrix.contract Ad xs := div_mul_cancel₀ _ hpow_pos.ne'
    simp only [b, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith
  have hb_range : b ∈ Set.range M.mulVec :=
    (range_mulVec_eq_orthogonal_left_nullvector hMirr hMsing hy₀_pos hy₀M b).mpr hy₀b
  have hMgrp : IsGroupInvertible M :=
    isGroupInvertible_of_isIrreducible_isSingularMMatrix hMirr hMsing
  have hMb : M *ᵥ (drazinInverse M *ᵥ b) = b :=
    hMgrp.isReflexiveInverse_drazinInverse.isInnerInverse.exists_mulVec_eq_iff.mp hb_range
  have hxx_pos : 0 < xs ⬝ᵥ xs := by
    obtain ⟨i₀⟩ := ‹Nontrivial V›.to_nonempty
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (xs i))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hxs_pos i₀) (hxs_pos i₀)⟩
  let c : ℝ := (xs ⬝ᵥ (drazinInverse M *ᵥ b)) / (xs ⬝ᵥ xs)
  let xd : V → ℝ := drazinInverse M *ᵥ b - c • xs
  let x : V → ℝ[ε] := mkDualVec xs xd
  have hxsxd : xs ⬝ᵥ xd = 0 := by
    simp only [xd, dotProduct_sub, dotProduct_smul, smul_eq_mul, c,
      div_mul_cancel₀ _ hxx_pos.ne', sub_self]
  have hMxd : M *ᵥ xd = b := by
    rw [show xd = drazinInverse M *ᵥ b - c • xs from rfl, mulVec_sub, hMb, mulVec_smul,
      dualLinearization_mulVec_eq_zero hm hAs_eig.2, smul_zero, sub_zero]
  have hlam_fst : lam.fst = lam_s := by simp [lam]
  have hlam_snd : lam.snd = lam_d := by simp [lam]
  have hx_eig : IsDualEigenvector A lam x := by
    refine ⟨by simpa [x] using hxs_ne, ?_⟩
    rw [thm3_1 hm A lam x]
    simpa [x, lam, hlam_fst, hlam_snd] using ⟨hAs_eig.2, hMxd⟩
  have hx_pos : IsPosDualVec x := isPosDualVec_mkDualVec.mpr hxs_pos
  have hprop := thm3_2_of_isDualEigenvector hm hNonneg hIrr hx_pos hx_eig
  simp only [x, stdPartVec_mkDualVec, dualPartVec_mkDualVec] at hprop
  refine ⟨lam, x, by simpa [isPosDualNumber_iff, lam] using hlam_s_pos, hx_pos, hx_eig,
    by simpa [x] using hxsxd, hprop.1.1, ?_, ?_, ?_, ?_⟩
  · simpa [x] using hprop.1.2
  · simpa [x] using hprop.2.1
  · simpa [x] using hprop.2.2.1
  · simp only [x, stdPartVec_mkDualVec, dualPartVec_mkDualVec]
    exact ⟨hprop.2.2.2.1, fun hSym ↦ hprop.2.2.2.2.1 hSym hxsxd, hprop.2.2.2.2.2 hxsxd⟩

/-- **Theorem 3.3** (`0928.tex:230-246`): for a dual tensor `A = A_s + A_d ε` (`2 ≤ m`,
`[Nontrivial V]`) with weakly irreducible nonnegative `A_s`, if `(λ, x)` is a positive dual
eigenpair and `(x_s)_i = (x_s)_j`, then
`(x_d)_i - (x_d)_j = (e_iᵀ - e_jᵀ) M^\# (A_d x_s^{m-1} - λ_d x_s^{[m-1]})`
`= (e_iᵀ - e_jᵀ) M^{(1)} (A_d x_s^{m-1} - λ_d x_s^{[m-1]})`
for every `{1}`-inverse `M^{(1)}` of `M`. -/
theorem thm3_3 [Nontrivial V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ[ε]}
    (hNonneg : (stdPartTensor A).IsNonneg) (hIrr : (stdPartTensor A).IsWeaklyIrreducible)
    {lam : ℝ[ε]} {x : V → ℝ[ε]} (hx_pos : IsPosDualVec x) (heig : IsDualEigenvector A lam x)
    {i j : V} (hij : stdPartVec x i = stdPartVec x j) (M1 : Matrix V V ℝ)
    (hM1 : (dualLinearization hm (stdPartTensor A) lam.fst (stdPartVec x)).IsInnerInverse M1) :
    let M := dualLinearization hm (stdPartTensor A) lam.fst (stdPartVec x)
    let b := Hypermatrix.contract (dualPartTensor A) (stdPartVec x) -
      lam.snd • Hypermatrix.powVec (m - 1) (stdPartVec x)
    dualPartVec x i - dualPartVec x j =
        (Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ (drazinInverse M *ᵥ b) ∧
      (Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ (drazinInverse M *ᵥ b) =
        (Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ (M1 *ᵥ b) := by
  intro M b
  have h1eq := (thm3_1 hm A lam x).mp heig.2
  have hxs_pos : ∀ v : V, 0 < stdPartVec x v := isPosDualVec_iff.mp hx_pos
  have h32 := thm3_2_of_isDualEigenvector hm hNonneg hIrr hx_pos heig
  have hMirr : M.IsBlockIrreducible := h32.2.1.1
  have hMsing : M.IsSingularMMatrix := h32.2.1.2.1
  have hMgrp : IsGroupInvertible M :=
    isGroupInvertible_of_isIrreducible_isSingularMMatrix hMirr hMsing
  have hMrank : M.rank = (M ^ 2).rank :=
    isGroupInvertible_iff_rank_eq_rank_pow_two.mp hMgrp
  have hMxs : M *ᵥ stdPartVec x = 0 := dualLinearization_mulVec_eq_zero hm h1eq.1
  have hb_range : b ∈ Set.range M.mulVec := ⟨dualPartVec x, h1eq.2⟩
  let e_diff : V → ℝ := Pi.single i (1 : ℝ) - Pi.single j 1
  have he_orth : e_diff ⬝ᵥ stdPartVec x = 0 := by
    simp only [e_diff, sub_dotProduct, single_dotProduct, one_mul, hij, sub_self]
  have he_range : e_diff ∈ Set.range Mᵀ.mulVec :=
    (range_vecMul_eq_orthogonal_right_nullvector hMirr hMsing hxs_pos hMxs e_diff).mpr he_orth
  have hlem21 : e_diff ⬝ᵥ (drazinInverse M *ᵥ b) = e_diff ⬝ᵥ (M1 *ᵥ b) :=
    lem2_1 hMrank hb_range he_range hM1
  have hDrazinInner : M.IsInnerInverse (drazinInverse M) :=
    hMgrp.isReflexiveInverse_drazinInverse.isInnerInverse
  obtain ⟨c, hc⟩ := (h32.2.2.1 (drazinInverse M) hDrazinInner).1
  have hdiff : dualPartVec x i - dualPartVec x j =
      e_diff ⬝ᵥ (drazinInverse M *ᵥ b) := by
    have hdot_xd : e_diff ⬝ᵥ dualPartVec x = dualPartVec x i - dualPartVec x j := by
      simp [e_diff, sub_dotProduct]
    have hdot_rhs := congrArg (dotProduct e_diff) hc
    rw [hdot_xd, dotProduct_add, dotProduct_smul, smul_eq_mul, he_orth, mul_zero, add_zero]
      at hdot_rhs
    exact hdot_rhs
  exact ⟨hdiff, hlem21⟩

end PerronFrobeniusDual

end Papers.arxiv_2509_26202
