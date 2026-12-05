module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangshuai Dong, Tingzeng Wu, HongJian Lai,
   "Hook immanantal equalities for linear combination matrices of (di)graphs and their
   applications", arXiv:2508.17743v1, https://arxiv.org/abs/2508.17743v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.SymmetricGroup.Immanant
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2508_17743.HookCharacter

import Mathlib.Tactic.Ring

/-!
# Hook Immanants, Hook Immanantal Polynomials, and Characteristic/Permanental Bridges

This module develops hook immanants $d_k(M) = d_{(k, 1^{n-k})}(M)$, hook immanantal polynomials
$\Phi_k(M, x) = d_k(x I_n - M)$, and permanental polynomials
$\psi(M, x) = \mathrm{per}(x I_n - M)$ over arbitrary commutative rings $R$, together with
row/column additivity, diagonal similarity invariance, evaluation formulas, and bridges to
`Matrix.det`, `Matrix.permanent`, and `Matrix.charpoly`.

## Main declarations

- **Immanant row/column additivity and diagonal similarity**: `immanant_updateCol_add`,
  `immanant_updateRow_add`, `spechtImmanant_updateRow_add`, `immanant_diag_conj`, and
  `map_immanant`.
- **Hook immanants**: `hookImmanant`, `hookImmanant_def`, `hookImmanant_eq_sum`,
  `hookImmanantLiteral`, `hookImmanantLiteral_def`, `hookImmanantLiteral_eq_hookImmanant`,
  `hookImmanant_isEmpty`, `hookImmanant_of_lt_one`, `hookImmanant_of_card_lt`,
  `hookImmanant_one_eq_det`, `hookImmanant_card_eq_permanent`, `hookImmanant_smul`,
  `hookImmanant_neg`, `hookImmanant_diag_conj`, `map_hookImmanant`,
  `hookImmanant_submatrix_equiv`, `hookImmanant_two_eq`, `permanent_isEmpty`,
  `permanent_submatrix_equiv`, and `permanent_diag_conj`.
- **Hook immanantal and permanental polynomials**: `charmatrix_eq_sub`, `hookImmanantPoly`,
  `hookImmanantPoly_def`, `hookImmanantPoly_eq_hookImmanant_charmatrix`, `eval_hookImmanantPoly`,
  `eval_zero_hookImmanantPoly`, `hookImmanantPoly_isEmpty`, `hookImmanantPoly_of_lt_one`,
  `hookImmanantPoly_of_card_lt`, `hookImmanantPoly_submatrix_equiv`, `hookImmanantPoly_diag_conj`,
  `hookImmanantPoly_one_eq_charpoly`, `charpoly_submatrix_equiv`, `charpoly_diag_conj`,
  `permanentPoly`, `permanentPoly_def`, `permanentPoly_eq_permanent_sub`,
  `hookImmanantPoly_card_eq_permanentPoly`, `permanentPoly_isEmpty`, `eval_permanentPoly`,
  `eval_zero_permanentPoly`, `permanentPoly_submatrix_equiv`, `permanentPoly_diag_conj`, and
  `hookImmanantPoly_two_eq`.

## Source correspondence

Corresponds to the immanantal and polynomial definitions and lemmas of `arXiv:2508.17743v1`:
- Section 1 (hook immanant $d_k(M)$, hook immanantal polynomial $\Phi_k(M, x)$, characteristic
  polynomial $\varphi(M, x)$, permanental polynomial $\psi(M, x)$, and evaluation at $x = 0$):
  `hookImmanant`, `hookImmanantLiteral`, `hookImmanantPoly`, `permanentPoly`,
  `eval_zero_hookImmanantPoly`, `hookImmanant_one_eq_det`, `hookImmanant_card_eq_permanent`,
  `hookImmanant_two_eq`, `hookImmanantPoly_one_eq_charpoly`,
  `hookImmanantPoly_card_eq_permanentPoly`, and `hookImmanantPoly_two_eq`.
- Section 2: `immanant_updateCol_add`, `immanant_updateRow_add`, and
  `spechtImmanant_updateRow_add` under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Polynomial Matrix

namespace Papers.arxiv_2508_17743

section ImmanantLinearity

variable {V R : Type*} [Fintype V] [CommRing R]

/-- Column additivity of `Matrix.immanant` when column `j₀` is decomposed as a sum `b + c`. -/
theorem immanant_updateCol_add [DecidableEq V] (χ : Equiv.Perm V → R) (M : Matrix V V R)
    (j₀ : V) (b c : V → R) :
    Matrix.immanant χ (M.updateCol j₀ (b + c)) =
      Matrix.immanant χ (M.updateCol j₀ b) + Matrix.immanant χ (M.updateCol j₀ c) := by
  simp only [Matrix.immanant_eq_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hprod : ∀ v : V → R,
      ∏ i : V, (M.updateCol j₀ v) (σ i) i =
        v (σ j₀) * ∏ i ∈ Finset.univ.erase j₀, M (σ i) i := fun v ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  rw [hprod (b + c), hprod b, hprod c, Pi.add_apply]
  ring

/-- Row additivity of `Matrix.immanant` for inversion-invariant weights `χ σ⁻¹ = χ σ`. -/
theorem immanant_updateRow_add [DecidableEq V] {χ : Equiv.Perm V → R}
    (hχ : ∀ σ : Equiv.Perm V, χ σ⁻¹ = χ σ) (M : Matrix V V R) (i₀ : V) (b c : V → R) :
    Matrix.immanant χ (M.updateRow i₀ (b + c)) =
      Matrix.immanant χ (M.updateRow i₀ b) + Matrix.immanant χ (M.updateRow i₀ c) := by
  have hT : ∀ v : V → R, (M.updateRow i₀ v)ᵀ = (Mᵀ).updateCol i₀ v := fun v ↦ by
    ext j k; by_cases h : k = i₀ <;> simp [h]
  have hchi : (fun σ : Equiv.Perm V ↦ χ σ⁻¹) = χ := funext hχ
  have htr : ∀ A : Matrix V V R, Matrix.immanant χ A = Matrix.immanant χ Aᵀ := fun A ↦ by
    rw [Matrix.immanant_transpose, hchi]
  rw [htr (M.updateRow i₀ (b + c)), hT, immanant_updateCol_add, ← hT b, ← hT c,
    ← htr (M.updateRow i₀ b), ← htr (M.updateRow i₀ c)]

/-- Row additivity specialized to `Matrix.spechtImmanant`. -/
theorem spechtImmanant_updateRow_add {n : ℕ} (μ : n.Partition) (M : Matrix (Fin n) (Fin n) R)
    (i₀ : Fin n) (b c : Fin n → R) :
    Matrix.spechtImmanant μ (M.updateRow i₀ (b + c)) =
      Matrix.spechtImmanant μ (M.updateRow i₀ b) +
        Matrix.spechtImmanant μ (M.updateRow i₀ c) := by
  rw [Matrix.spechtImmanant_def, Matrix.spechtImmanant_def, Matrix.spechtImmanant_def]
  exact immanant_updateRow_add (fun σ ↦ by simp) M i₀ b c

/-- Diagonal similarity invariance of `Matrix.immanant`: for any unit-valued diagonal scaling
`u : V → Rˣ`, `Matrix.immanant χ` is invariant under `(i, j) ↦ u i * M i j * (u j)⁻¹`. -/
theorem immanant_diag_conj (χ : Equiv.Perm V → R) (u : V → Rˣ) (M : Matrix V V R) :
    Matrix.immanant χ (Matrix.of fun i j ↦ (u i : R) * M i j * ((u j)⁻¹ : Rˣ)) =
      Matrix.immanant χ M := by
  classical
  simp only [Matrix.immanant_eq_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  have hprod :
      ∏ i : V, (Matrix.of fun i j ↦ (u i : R) * M i j * ((u j)⁻¹ : Rˣ)) (σ i) i =
        (∏ i : V, (u (σ i) : R)) * (∏ i : V, M (σ i) i) * (∏ i : V, (((u i)⁻¹ : Rˣ) : R)) := by
    simp only [Matrix.of_apply, Finset.prod_mul_distrib]
  rw [hprod, Equiv.prod_comp σ (fun j ↦ (u j : R))]
  have hinv : (∏ i : V, (u i : R)) * (∏ i : V, (((u i)⁻¹ : Rˣ) : R)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ Units.mul_inv (u i)
  calc (∏ i : V, (u i : R)) * (∏ i : V, M (σ i) i) * (∏ i : V, (((u i)⁻¹ : Rˣ) : R))
      = ((∏ i : V, (u i : R)) * (∏ i : V, (((u i)⁻¹ : Rˣ) : R))) * ∏ i : V, M (σ i) i := by ring
    _ = ∏ i : V, M (σ i) i := by rw [hinv, one_mul]

/-- Mapping a commutative ring homomorphism `f : R →+* S` distributes over `Matrix.immanant`. -/
theorem map_immanant {S : Type*} [CommRing S] (f : R →+* S) (χ : Equiv.Perm V → R)
    (M : Matrix V V R) :
    f (Matrix.immanant χ M) = Matrix.immanant (fun σ ↦ f (χ σ)) (M.map f) := by
  classical
  simp only [Matrix.immanant_eq_sum, map_sum, map_mul, map_prod, Matrix.map_apply]

end ImmanantLinearity

section HookImmanant

variable {V R : Type*} [Fintype V] [CommRing R]

/-- The hook immanant $d_k(M) = d_{(k, 1^{n-k})}(M)$ over an arbitrary commutative ring $R$,
indexed by $k \in \mathbb{Z}$ with the extended `hookChar` empty-matrix convention so that the
Murnaghan–Nakayama recurrences hold down to empty principal minors. -/
noncomputable def hookImmanant (k : ℤ) (M : Matrix V V R) : R :=
  Matrix.immanant (fun σ ↦ (hookChar σ k : R)) M

/-- Definitional unfolding of `hookImmanant`. -/
theorem hookImmanant_def (k : ℤ) (M : Matrix V V R) :
    hookImmanant k M = Matrix.immanant (fun σ ↦ (hookChar σ k : R)) M := by
  rfl

/-- Explicit permutation expansion
$d_k(M) = \sum_{\sigma \in S_V} \chi_{(k, 1^{n-k})}(\sigma) \prod_{i \in V} M_{i, \sigma(i)}$. -/
theorem hookImmanant_eq_sum [DecidableEq V] (k : ℤ) (M : Matrix V V R) :
    hookImmanant k M =
      ∑ σ : Equiv.Perm V, (hookChar σ k : R) * ∏ i : V, M i (σ i) := by
  have htr : Matrix.immanant (fun σ ↦ (hookChar σ k : R)) M =
      Matrix.immanant (fun σ ↦ (hookChar σ⁻¹ k : R)) Mᵀ := by
    have h := Matrix.immanant_transpose (fun σ ↦ (hookChar σ k : R)) Mᵀ
    simpa [Matrix.transpose_transpose] using h
  rw [hookImmanant_def, htr]
  have hinv : (fun σ : Equiv.Perm V ↦ (hookChar σ⁻¹ k : R)) = fun σ ↦ (hookChar σ k : R) := by
    ext σ; simp
  rw [hinv, Matrix.immanant_eq_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp [Matrix.transpose_apply]

/-- Literal zero-extended hook immanant vanishing whenever $k < 1$ or $k > |V|$ (including on
$0 \times 0$ matrices). -/
noncomputable def hookImmanantLiteral (k : ℤ) (M : Matrix V V R) : R :=
  if 1 ≤ Fintype.card V ∧ 1 ≤ k ∧ k ≤ Fintype.card V then hookImmanant k M else 0

/-- Definitional unfolding of `hookImmanantLiteral`. -/
theorem hookImmanantLiteral_def (k : ℤ) (M : Matrix V V R) :
    hookImmanantLiteral k M =
      if 1 ≤ Fintype.card V ∧ 1 ≤ k ∧ k ≤ Fintype.card V then hookImmanant k M else 0 := by
  rfl

/-- On an empty vertex type, `hookImmanant k M` is `(-1)^k` for `k ≤ 0` and `0` for `k > 0`. -/
@[simp]
theorem hookImmanant_isEmpty [IsEmpty V] (k : ℤ) (M : Matrix V V R) :
    hookImmanant k M = if k ≤ 0 then ((Int.negOnePow k : ℤ) : R) else 0 := by
  rw [hookImmanant_def, Matrix.immanant_isEmpty]
  by_cases hk : k ≤ 0 <;> simp [hk]

/-- On a nonempty vertex type, `hookImmanant k M` vanishes for `k < 1`. -/
theorem hookImmanant_of_lt_one [Nonempty V] {k : ℤ} (hk : k < 1) (M : Matrix V V R) :
    hookImmanant k M = 0 := by
  rw [hookImmanant_def]
  have hzero : (fun σ : Equiv.Perm V ↦ (hookChar σ k : R)) = 0 := by
    ext σ; simp [hookChar_of_lt_one hk]
  rw [hzero, Matrix.immanant_zero_left]

/-- On a nonempty vertex type, `hookImmanant k M` vanishes for `Fintype.card V < k`. -/
theorem hookImmanant_of_card_lt [Nonempty V] {k : ℤ} (hk : (Fintype.card V : ℤ) < k)
    (M : Matrix V V R) : hookImmanant k M = 0 := by
  rw [hookImmanant_def]
  have hzero : (fun σ : Equiv.Perm V ↦ (hookChar σ k : R)) = 0 := by
    ext σ; simp [hookChar_of_card_lt hk]
  rw [hzero, Matrix.immanant_zero_left]

/-- On every nonempty vertex type, `hookImmanantLiteral` and `hookImmanant` agree for all
$k \in \mathbb{Z}$. -/
theorem hookImmanantLiteral_eq_hookImmanant [Nonempty V] (k : ℤ) (M : Matrix V V R) :
    hookImmanantLiteral k M = hookImmanant k M := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  rw [hookImmanantLiteral_def]
  split_ifs with h
  · rfl
  · rcases not_and_or.mp h with h1 | h2
    · exact (h1 hpos).elim
    · rcases not_and_or.mp h2 with hk1 | hkn
      · exact (hookImmanant_of_lt_one (by omega) M).symm
      · exact (hookImmanant_of_card_lt (by omega) M).symm

/-- On a nonempty vertex type, `hookImmanant 1 M = M.det`. -/
@[simp]
theorem hookImmanant_one_eq_det [Nonempty V] [DecidableEq V] (M : Matrix V V R) :
    hookImmanant 1 M = M.det := by
  rw [hookImmanant_def]
  simp_rw [hookChar_one]
  exact Matrix.immanant_sign_eq_det M

/-- On a nonempty vertex type, `hookImmanant (Fintype.card V) M = M.permanent`. -/
@[simp]
theorem hookImmanant_card_eq_permanent [Nonempty V] [DecidableEq V] (M : Matrix V V R) :
    hookImmanant (Fintype.card V) M = M.permanent := by
  rw [hookImmanant_def]
  simp_rw [hookChar_card, Int.cast_one]
  exact Matrix.immanant_const_one_eq_permanent M

/-- Homogeneous scaling: $d_k(c M) = c^{|V|} d_k(M)$. -/
@[simp]
theorem hookImmanant_smul (k : ℤ) (c : R) (M : Matrix V V R) :
    hookImmanant k (c • M) = c ^ Fintype.card V * hookImmanant k M :=
  Matrix.immanant_smul_right _ c M

/-- Negation scaling: $d_k(-M) = (-1)^{|V|} d_k(M)$. -/
theorem hookImmanant_neg (k : ℤ) (M : Matrix V V R) :
    hookImmanant k (-M) = (-1 : R) ^ Fintype.card V * hookImmanant k M := by
  simpa using hookImmanant_smul k (-1 : R) M

/-- Diagonal similarity invariance of `hookImmanant`. -/
theorem hookImmanant_diag_conj (k : ℤ) (u : V → Rˣ) (M : Matrix V V R) :
    hookImmanant k (Matrix.of fun i j ↦ (u i : R) * M i j * ((u j)⁻¹ : Rˣ)) =
      hookImmanant k M :=
  immanant_diag_conj _ u M

/-- Mapping a ring homomorphism distributes over `hookImmanant`. -/
theorem map_hookImmanant {S : Type*} [CommRing S] (f : R →+* S) (k : ℤ) (M : Matrix V V R) :
    f (hookImmanant k M) = hookImmanant k (M.map f) := by
  rw [hookImmanant_def, map_immanant]
  simp [hookImmanant_def]

/-- Conjugation by an equivalence `e : W ≃ V` leaves `hookImmanant` invariant. -/
theorem hookImmanant_submatrix_equiv {W : Type*} [Fintype W] (e : W ≃ V) (k : ℤ)
    (M : Matrix V V R) :
    hookImmanant k (M.submatrix e e) = hookImmanant k M := by
  classical
  rw [hookImmanant_def, hookImmanant_def, Matrix.immanant_eq_sum, Matrix.immanant_eq_sum]
  refine Fintype.sum_equiv (e.permCongrHom).toEquiv
    (fun σ : Equiv.Perm W ↦ (hookChar σ k : R) * ∏ i : W, (M.submatrix e e) (σ i) i)
    (fun τ : Equiv.Perm V ↦ (hookChar τ k : R) * ∏ i : V, M (τ i) i) fun σ ↦ ?_
  have h1 : (hookChar ((e.permCongrHom).toEquiv σ) k : R) = (hookChar σ k : R) := by
    change (hookChar (e.permCongrHom σ) k : R) = (hookChar σ k : R)
    rw [Equiv.permCongrHom_coe, hookChar_permCongr]
  have h2 : ∏ i : W, (M.submatrix e e) (σ i) i =
      ∏ j : V, M (((e.permCongrHom).toEquiv σ) j) j :=
    Fintype.prod_equiv e (fun i : W ↦ (M.submatrix e e) (σ i) i)
      (fun j : V ↦ M (((e.permCongrHom).toEquiv σ) j) j) fun w ↦ by
        change M (e (σ w)) (e w) = M (e (σ (e.symm (e w)))) (e w)
        rw [Equiv.symm_apply_apply]
  exact congrArg₂ (· * ·) h1.symm h2

/-- The permanent of an empty matrix is `1`. -/
theorem permanent_isEmpty [IsEmpty V] [DecidableEq V] (M : Matrix V V R) : M.permanent = 1 :=
  Matrix.permanent_isEmpty

/-- Reindexing rows and columns by `e : W ≃ V` preserves `Matrix.permanent`. -/
theorem permanent_submatrix_equiv {W : Type*} [Fintype W] [DecidableEq W] [DecidableEq V]
    (e : W ≃ V) (M : Matrix V V R) :
    (M.submatrix e e).permanent = M.permanent := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · have : IsEmpty W := e.isEmpty
    rw [Matrix.permanent_isEmpty, Matrix.permanent_isEmpty]
  · have : Nonempty W := e.nonempty
    rw [← hookImmanant_card_eq_permanent, ← hookImmanant_card_eq_permanent,
      Fintype.card_congr e, hookImmanant_submatrix_equiv]

/-- Diagonal similarity invariance of `Matrix.permanent`. -/
theorem permanent_diag_conj [DecidableEq V] (u : V → Rˣ) (M : Matrix V V R) :
    (Matrix.of fun i j ↦ (u i : R) * M i j * ((u j)⁻¹ : Rˣ)).permanent = M.permanent := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · rw [Matrix.permanent_isEmpty, Matrix.permanent_isEmpty]
  · rw [← hookImmanant_card_eq_permanent, ← hookImmanant_card_eq_permanent,
      hookImmanant_diag_conj]

/-- For a nonempty vertex type, the second hook immanant satisfies
$d_2(M) = \sum_{v \in V} M_{v, v} \det(M_v) - \det(M)$. -/
theorem hookImmanant_two_eq [Nonempty V] [DecidableEq V] (M : Matrix V V R) :
    hookImmanant 2 M =
      ∑ v : V, M v v * (M.submatrix (Subtype.val : {w : V // w ≠ v} → V) Subtype.val).det -
        M.det := by
  rw [hookImmanant_eq_sum]
  simp_rw [hookChar_two, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  have hsplit : ∀ σ : Equiv.Perm V,
      ((Equiv.Perm.sign σ : ℤ) : R) *
          ((((Finset.univ.filter fun x : V ↦ σ x = x).card : ℕ) : R) - 1) *
          ∏ i : V, M i (σ i) =
        (∑ v ∈ Finset.univ.filter (fun x : V ↦ σ x = x),
          ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : V, M i (σ i)) -
        ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : V, M i (σ i) := fun σ ↦ by
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  simp_rw [hsplit, Finset.sum_sub_distrib]
  congr 1
  · have hswap :
        ∑ σ : Equiv.Perm V, ∑ v ∈ Finset.univ.filter (fun x : V ↦ σ x = x),
            ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : V, M i (σ i) =
          ∑ v : V, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm V ↦ σ v = v),
            ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : V, M i (σ i) := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    let fixEquiv : {σ : Equiv.Perm V // σ v = v} ≃ Equiv.Perm {w : V // w ≠ v} :=
      { toFun := fun σ ↦ σ.1.subtypePerm fun w ↦ by
          have h := σ.2
          exact ⟨fun hne heq ↦ hne (by rw [heq, h]),
            fun hne heq ↦ hne (σ.1.injective (heq.trans h.symm))⟩
        invFun := fun τ ↦ ⟨Equiv.Perm.ofSubtype τ,
          Equiv.Perm.ofSubtype_apply_of_not_mem τ (fun h ↦ h rfl)⟩
        left_inv := fun σ ↦ Subtype.ext (Equiv.Perm.ofSubtype_subtypePerm _ fun w hw heq ↦
          hw (by rw [heq, σ.2]))
        right_inv := fun τ ↦ Equiv.ext fun ⟨w, hw⟩ ↦
          Subtype.ext (Equiv.Perm.ofSubtype_apply_of_mem τ hw) }
    rw [← Finset.sum_coe_sort (Finset.univ.filter (fun σ : Equiv.Perm V ↦ σ v = v))]
    let eSub : Finset.univ.filter (fun σ : Equiv.Perm V ↦ σ v = v) ≃
        Equiv.Perm {w : V // w ≠ v} :=
      (Equiv.subtypeEquivRight fun σ ↦ by simp).trans fixEquiv
    have hbij :
        ∑ σ : Finset.univ.filter (fun σ : Equiv.Perm V ↦ σ v = v),
            ((Equiv.Perm.sign σ.1 : ℤ) : R) * ∏ i : V, M i (σ.1 i) =
          ∑ τ : Equiv.Perm {w : V // w ≠ v},
            M v v * (((Equiv.Perm.sign τ : ℤ) : R) * ∏ w : {w : V // w ≠ v}, M w.1 (τ w).1) := by
      refine (Equiv.sum_comp eSub.symm _).symm.trans (Finset.sum_congr rfl fun τ _ ↦ ?_)
      have hfix : (Equiv.Perm.ofSubtype τ) v = v :=
        Equiv.Perm.ofSubtype_apply_of_not_mem τ (fun h ↦ h rfl)
      have hsign : Equiv.Perm.sign (Equiv.Perm.ofSubtype τ) = Equiv.Perm.sign τ :=
        Equiv.Perm.sign_ofSubtype τ
      have hprod : ∏ i : V, M i ((Equiv.Perm.ofSubtype τ) i) =
          M v v * ∏ w : {w : V // w ≠ v}, M w.1 (τ w).1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v), hfix]
        congr 1
        refine Finset.prod_bij (fun w hw ↦ ⟨w, Finset.ne_of_mem_erase hw⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun w _ ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩, rfl⟩)
          (fun w hw ↦ by
            have hmem : w ≠ v := Finset.ne_of_mem_erase hw
            change M w ((Equiv.Perm.ofSubtype τ) w) = M w (τ ⟨w, hmem⟩).1
            rw [Equiv.Perm.ofSubtype_apply_of_mem τ hmem])
      change ((Equiv.Perm.sign (Equiv.Perm.ofSubtype τ) : ℤ) : R) *
          ∏ i : V, M i ((Equiv.Perm.ofSubtype τ) i) = _
      rw [hsign, hprod]
      ring
    rw [hbij, ← Finset.mul_sum]
    congr 1
    rw [← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    congr 1
  · rw [← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1

/-! ### Hook Immanantal and Permanental Polynomials -/

/-- Entrywise identity between `M.charmatrix` and `X • 1 - M.map C`. -/
theorem charmatrix_eq_sub [DecidableEq V] (M : Matrix V V R) :
    M.charmatrix = (Polynomial.X : R[X]) • (1 : Matrix V V R[X]) - M.map Polynomial.C := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- The hook immanantal polynomial $\Phi_k(M, x) = d_k(x I_n - M) \in R[X]$. -/
noncomputable def hookImmanantPoly [DecidableEq V] (k : ℤ) (M : Matrix V V R) : R[X] :=
  hookImmanant k ((Polynomial.X : R[X]) • (1 : Matrix V V R[X]) - M.map Polynomial.C)

/-- Definitional unfolding of `hookImmanantPoly`. -/
theorem hookImmanantPoly_def [DecidableEq V] (k : ℤ) (M : Matrix V V R) :
    hookImmanantPoly k M =
      hookImmanant k ((Polynomial.X : R[X]) • (1 : Matrix V V R[X]) - M.map Polynomial.C) := by
  rfl

/-- `hookImmanantPoly k M` equals `hookImmanant k M.charmatrix`. -/
theorem hookImmanantPoly_eq_hookImmanant_charmatrix [DecidableEq V] (k : ℤ) (M : Matrix V V R) :
    hookImmanantPoly k M = hookImmanant k M.charmatrix := by
  rw [hookImmanantPoly_def, charmatrix_eq_sub]

/-- Evaluating `hookImmanantPoly k M` at `x : R` yields `hookImmanant k (x • 1 - M)`. -/
@[simp, grind =]
theorem eval_hookImmanantPoly [DecidableEq V] (k : ℤ) (M : Matrix V V R) (x : R) :
    (hookImmanantPoly k M).eval x = hookImmanant k (x • (1 : Matrix V V R) - M) := by
  rw [hookImmanantPoly_def, ← Polynomial.coe_evalRingHom, map_hookImmanant]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

/-- Evaluating `hookImmanantPoly k M` at `0` recovers `(-1)^|V| * hookImmanant k M`. -/
theorem eval_zero_hookImmanantPoly [DecidableEq V] (k : ℤ) (M : Matrix V V R) :
    (hookImmanantPoly k M).eval 0 =
      (-1 : R) ^ Fintype.card V * hookImmanant k M := by
  rw [eval_hookImmanantPoly, zero_smul, zero_sub, hookImmanant_neg]

/-- Evaluation of `hookImmanantPoly` on an empty vertex type. -/
@[simp]
theorem hookImmanantPoly_isEmpty [IsEmpty V] [DecidableEq V] (k : ℤ) (M : Matrix V V R) :
    hookImmanantPoly k M = if k ≤ 0 then ((Int.negOnePow k : ℤ) : R[X]) else 0 := by
  rw [hookImmanantPoly_def, hookImmanant_isEmpty]

/-- On a nonempty vertex type, `hookImmanantPoly k M` vanishes for `k < 1`. -/
theorem hookImmanantPoly_of_lt_one [Nonempty V] [DecidableEq V] {k : ℤ} (hk : k < 1)
    (M : Matrix V V R) : hookImmanantPoly k M = 0 := by
  rw [hookImmanantPoly_def, hookImmanant_of_lt_one hk]

/-- On a nonempty vertex type, `hookImmanantPoly k M` vanishes for `Fintype.card V < k`. -/
theorem hookImmanantPoly_of_card_lt [Nonempty V] [DecidableEq V] {k : ℤ}
    (hk : (Fintype.card V : ℤ) < k) (M : Matrix V V R) : hookImmanantPoly k M = 0 := by
  rw [hookImmanantPoly_def, hookImmanant_of_card_lt hk]

/-- Conjugation by an equivalence `e : W ≃ V` preserves `hookImmanantPoly`. -/
theorem hookImmanantPoly_submatrix_equiv {W : Type*} [Fintype W] [DecidableEq W] [DecidableEq V]
    (e : W ≃ V) (k : ℤ) (M : Matrix V V R) :
    hookImmanantPoly k (M.submatrix e e) = hookImmanantPoly k M := by
  rw [hookImmanantPoly_def, hookImmanantPoly_def]
  have hsub :
      (Polynomial.X : R[X]) • (1 : Matrix W W R[X]) -
          (M.submatrix e e).map Polynomial.C =
        ((Polynomial.X : R[X]) • (1 : Matrix V V R[X]) -
          M.map Polynomial.C).submatrix e e := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h, e.injective.ne h]
  rw [hsub]
  exact hookImmanant_submatrix_equiv e k _

/-- Diagonal similarity invariance of `hookImmanantPoly`. -/
theorem hookImmanantPoly_diag_conj [DecidableEq V] (k : ℤ) (u : V → Rˣ) (M : Matrix V V R) :
    hookImmanantPoly k (Matrix.of fun i j ↦ (u i : R) * M i j * ((u j)⁻¹ : Rˣ)) =
      hookImmanantPoly k M := by
  rw [hookImmanantPoly_def, hookImmanantPoly_def]
  let uP : V → (R[X])ˣ := fun i ↦ Units.map Polynomial.C.toMonoidHom (u i)
  have hmat :
      (Polynomial.X : R[X]) • (1 : Matrix V V R[X]) -
          (Matrix.of fun i j ↦ (u i : R) * M i j * ((u j)⁻¹ : Rˣ)).map Polynomial.C =
        Matrix.of fun i j ↦
          (uP i : R[X]) *
            ((Polynomial.X : R[X]) • (1 : Matrix V V R[X]) - M.map Polynomial.C) i j *
            ((uP j)⁻¹ : (R[X])ˣ) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases h : i = j
    · subst h
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Matrix.map_apply, Matrix.of_apply, uP, Units.coe_map, MonoidHom.coe_ofClass,
        RingHom.toMonoidHom_eq_coe, Units.coe_map_inv]
      have hinv : Polynomial.C (u i : R) * Polynomial.C (((u i)⁻¹ : Rˣ) : R) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      calc (Polynomial.X : R[X]) - Polynomial.C ((u i : R) * M i i * (((u i)⁻¹ : Rˣ) : R))
          = (Polynomial.X : R[X]) *
              (Polynomial.C (u i : R) * Polynomial.C (((u i)⁻¹ : Rˣ) : R)) -
              Polynomial.C (u i : R) * Polynomial.C (M i i) *
                Polynomial.C (((u i)⁻¹ : Rˣ) : R) := by
            rw [hinv, mul_one, map_mul, map_mul]
        _ = Polynomial.C (u i : R) * ((Polynomial.X : R[X]) - Polynomial.C (M i i)) *
              Polynomial.C (((u i)⁻¹ : Rˣ) : R) := by ring
    · simp [h, uP]
  rw [hmat]
  exact hookImmanant_diag_conj k uP _

/-- Over a nonempty vertex type, `hookImmanantPoly 1 M` equals `M.charpoly`. -/
@[simp]
theorem hookImmanantPoly_one_eq_charpoly [Nonempty V] [DecidableEq V] (M : Matrix V V R) :
    hookImmanantPoly 1 M = M.charpoly := by
  rw [hookImmanantPoly_eq_hookImmanant_charmatrix, hookImmanant_one_eq_det]
  rfl

/-- Over a nonempty vertex type, `hookImmanantPoly 1 M` equals `det (X • 1 - M.map C)`. -/
theorem hookImmanantPoly_one_eq_det [Nonempty V] [DecidableEq V] (M : Matrix V V R) :
    hookImmanantPoly 1 M =
      ((Polynomial.X : R[X]) • (1 : Matrix V V R[X]) - M.map Polynomial.C).det := by
  rw [hookImmanantPoly_def, hookImmanant_one_eq_det]

/-- Reindexing rows and columns by `e : W ≃ V` preserves `Matrix.charpoly`. -/
theorem charpoly_submatrix_equiv {W : Type*} [Fintype W] [DecidableEq W] [DecidableEq V]
    (e : W ≃ V) (M : Matrix V V R) :
    (M.submatrix e e).charpoly = M.charpoly :=
  Matrix.charpoly_reindex e.symm M

/-- Diagonal similarity invariance of `Matrix.charpoly`. -/
theorem charpoly_diag_conj [DecidableEq V] (u : V → Rˣ) (M : Matrix V V R) :
    (Matrix.of fun i j ↦ (u i : R) * M i j * ((u j)⁻¹ : Rˣ)).charpoly = M.charpoly := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp
  · rw [← hookImmanantPoly_one_eq_charpoly, ← hookImmanantPoly_one_eq_charpoly,
      hookImmanantPoly_diag_conj]

/-- The permanental polynomial $\psi(M, x) = \mathrm{per}(x I_n - M) \in R[X]$. -/
noncomputable def permanentPoly [DecidableEq V] (M : Matrix V V R) : R[X] :=
  M.charmatrix.permanent

/-- Definitional unfolding of `permanentPoly`. -/
theorem permanentPoly_def [DecidableEq V] (M : Matrix V V R) :
    permanentPoly M = M.charmatrix.permanent := by
  rfl

/-- Expansion of `permanentPoly M` as `permanent (X • 1 - M.map C)`. -/
theorem permanentPoly_eq_permanent_sub [DecidableEq V] (M : Matrix V V R) :
    permanentPoly M =
      ((Polynomial.X : R[X]) • (1 : Matrix V V R[X]) - M.map Polynomial.C).permanent := by
  rw [permanentPoly_def, charmatrix_eq_sub]

/-- On a nonempty vertex type, `hookImmanantPoly (Fintype.card V) M` equals `permanentPoly M`. -/
@[simp]
theorem hookImmanantPoly_card_eq_permanentPoly [Nonempty V] [DecidableEq V] (M : Matrix V V R) :
    hookImmanantPoly (Fintype.card V) M = permanentPoly M := by
  rw [hookImmanantPoly_eq_hookImmanant_charmatrix, hookImmanant_card_eq_permanent,
    permanentPoly_def]

/-- Over a nonempty vertex type, `hookImmanantPoly (Fintype.card V) M` equals
`permanent (X • 1 - M.map C)`. -/
theorem hookImmanantPoly_card_eq_permanent [Nonempty V] [DecidableEq V] (M : Matrix V V R) :
    hookImmanantPoly (Fintype.card V) M =
      ((Polynomial.X : R[X]) • (1 : Matrix V V R[X]) - M.map Polynomial.C).permanent := by
  rw [hookImmanantPoly_def, hookImmanant_card_eq_permanent]

/-- On an empty vertex type, `permanentPoly M = 1`. -/
@[simp]
theorem permanentPoly_isEmpty [IsEmpty V] [DecidableEq V] (M : Matrix V V R) :
    permanentPoly M = 1 := by
  rw [permanentPoly_def, Matrix.permanent_isEmpty]

/-- Evaluating `permanentPoly M` at `x : R` yields `(x • 1 - M).permanent`. -/
@[simp, grind =]
theorem eval_permanentPoly [DecidableEq V] (M : Matrix V V R) (x : R) :
    (permanentPoly M).eval x = (x • (1 : Matrix V V R) - M).permanent := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp [Matrix.permanent_isEmpty]
  · rw [← hookImmanantPoly_card_eq_permanentPoly, eval_hookImmanantPoly,
      hookImmanant_card_eq_permanent]

/-- Evaluating `permanentPoly M` at `0` yields `(-1)^|V| * M.permanent`. -/
theorem eval_zero_permanentPoly [DecidableEq V] (M : Matrix V V R) :
    (permanentPoly M).eval 0 = (-1 : R) ^ Fintype.card V * M.permanent := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp [Fintype.card_eq_zero, Matrix.permanent_isEmpty]
  · rw [← hookImmanantPoly_card_eq_permanentPoly, eval_zero_hookImmanantPoly,
      hookImmanant_card_eq_permanent]

/-- Reindexing rows and columns by the same equivalence `e : W ≃ V` preserves `permanentPoly`. -/
theorem permanentPoly_submatrix_equiv {W : Type*} [Fintype W] [DecidableEq W] [DecidableEq V]
    (e : W ≃ V) (M : Matrix V V R) :
    permanentPoly (M.submatrix e e) = permanentPoly M := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · have : IsEmpty W := e.isEmpty
    simp
  · have : Nonempty W := e.nonempty
    rw [← hookImmanantPoly_card_eq_permanentPoly, ← hookImmanantPoly_card_eq_permanentPoly,
      Fintype.card_congr e, hookImmanantPoly_submatrix_equiv]

/-- Diagonal similarity invariance of `permanentPoly`. -/
theorem permanentPoly_diag_conj [DecidableEq V] (u : V → Rˣ) (M : Matrix V V R) :
    permanentPoly (Matrix.of fun i j ↦ (u i : R) * M i j * ((u j)⁻¹ : Rˣ)) = permanentPoly M := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp
  · rw [← hookImmanantPoly_card_eq_permanentPoly, ← hookImmanantPoly_card_eq_permanentPoly,
      hookImmanantPoly_diag_conj]

/-- On any nonempty vertex type, `hookImmanantPoly 2 M` satisfies
$\Phi_2(M, x) = \sum_{v \in V} (x - M_{v,v}) \varphi(M_v, x) - \varphi(M, x)$. -/
theorem hookImmanantPoly_two_eq [Nonempty V] [DecidableEq V] (M : Matrix V V R) :
    hookImmanantPoly 2 M =
      ∑ v : V, ((Polynomial.X : R[X]) - Polynomial.C (M v v)) *
        (((Polynomial.X : R[X]) • (1 : Matrix {w : V // w ≠ v} {w : V // w ≠ v} R[X]) -
          (M.submatrix Subtype.val Subtype.val).map Polynomial.C)).det -
        ((Polynomial.X : R[X]) • (1 : Matrix V V R[X]) - M.map Polynomial.C).det := by
  rw [hookImmanantPoly_def, hookImmanant_two_eq]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Matrix.map_apply]
  congr 2
  ext ⟨a, ha⟩ ⟨b, hb⟩
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

end HookImmanant

end Papers.arxiv_2508_17743
