module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delporte, Giacomo La Scala, Naoki
   Sasakura, Reiko Toriumi, "Real eigenvalue/vector distributions of random real antisymmetric
   tensors", arXiv:2510.20398 (v1), https://arxiv.org/abs/2510.20398v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20398.ParallelTransverse

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Symmetric–Antisymmetric Decomposition and Parallel Block Determinant

Formalization of the symmetric–antisymmetric change-of-basis decomposition of `Fin p × Fin p → ℝ`
and the exact block determinant factorization of `parMtilde` (`arXiv:2510.20398v1`):

* Index and linear equivalences `parSymIndexEquiv` and `parSymBasisEquiv` splitting
  `Fin p × Fin p → ℝ` into diagonal, symmetric upper-triangular, and antisymmetric
  upper-triangular blocks.
* Change-of-basis matrix `parSymChangeMatrix` with reindexed determinant
  `(-2) ^ (p * (p - 1) / 2)` (`det_parSymChangeMatrix_reindex`, `det_parSymChangeMatrix_sq`).
* Block matrices `parMtildeSym`, `parMtildeDiag`, `parMtildeAntisym` and their determinants.
* Block triangularization and exact determinant `det_parMtilde` and its specialization
  `det_parMtilde_tildeG` in terms of `fpDet`.

## Main declarations

* `Papers.arxiv_2510_20398.parSymIndexEquiv`,
  `Papers.arxiv_2510_20398.parSymBasisEquiv`,
  `Papers.arxiv_2510_20398.parSymChangeMatrix`
* `Papers.arxiv_2510_20398.det_parSymChangeMatrix_reindex`,
  `Papers.arxiv_2510_20398.det_parSymChangeMatrix_sq`
* `Papers.arxiv_2510_20398.parMtildeSym`, `Papers.arxiv_2510_20398.parMtildeDiag`,
  `Papers.arxiv_2510_20398.parMtildeAntisym`
* `Papers.arxiv_2510_20398.det_parMtildeSym`, `Papers.arxiv_2510_20398.det_parMtildeDiag`,
  `Papers.arxiv_2510_20398.det_parMtildeAntisym`,
  `Papers.arxiv_2510_20398.det_parMtildeAntisym_tildeG`
* `Papers.arxiv_2510_20398.det_parMtilde`, `Papers.arxiv_2510_20398.det_parMtilde_tildeG`

## Source correspondence

* `arXiv:2510.20398v1`, `sec:psiintegrals` (`main.tex:845–885`):
  `eq:mtilde-psis-sym-antisym-meas`, `eq:mtilde-det-ms`, `eq:mtilde-det-md`,
  `eq:mtilde-det-ma`, `eq:psi-par-integrated`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20398

open Matrix

/-! ### Symmetric–Antisymmetric Decomposition and `parMtilde` Determinant -/

/-- Index equivalence splitting `Fin p × Fin p` into diagonal, symmetric, and antisymmetric
blocks. -/
def parSymIndexEquiv (p : ℕ) : Fin p × Fin p ≃ Fin p ⊕ UpperPair p ⊕ UpperPair p where
  toFun a := if h1 : a.1 < a.2 then Sum.inr (Sum.inl ⟨a, h1⟩)
    else if h2 : a.2 < a.1 then Sum.inr (Sum.inr ⟨(a.2, a.1), h2⟩) else Sum.inl a.1
  invFun := Sum.elim (fun k ↦ (k, k)) (Sum.elim (fun q ↦ q.1) (fun q ↦ (q.1.2, q.1.1)))
  left_inv a := by
    dsimp only; split_ifs with h1 h2
    · rfl
    · rfl
    · exact Prod.ext rfl (le_antisymm (not_lt.mp h1) (not_lt.mp h2)).symm
  right_inv x := by
    rcases x with k | (q | q) <;> dsimp only [Sum.elim]
    · simp
    · simp [q.2]
    · simp [q.2, not_lt.mpr q.2.le]

/-- Symmetric–antisymmetric linear equivalence on `Fin p × Fin p → ℝ`. -/
def parSymBasisEquiv (p : ℕ) :
    (Fin p × Fin p → ℝ) ≃ₗ[ℝ] (Fin p ⊕ UpperPair p ⊕ UpperPair p → ℝ) where
  toFun X := Sum.elim (fun k ↦ X (k, k)) (Sum.elim (fun q ↦ (X q.1 + X (q.1.2, q.1.1)) / 2)
    (fun q ↦ (X q.1 - X (q.1.2, q.1.1)) / 2))
  map_add' _ _ := by ext x; rcases x with k | (q | q) <;> simp <;> ring
  map_smul' _ _ := by ext x; rcases x with k | (q | q) <;> simp <;> ring
  invFun Y a :=
    if h1 : a.1 < a.2 then Y (Sum.inr (Sum.inl ⟨a, h1⟩)) + Y (Sum.inr (Sum.inr ⟨a, h1⟩))
    else if h2 : a.2 < a.1 then Y (Sum.inr (Sum.inl ⟨(a.2, a.1), h2⟩)) -
      Y (Sum.inr (Sum.inr ⟨(a.2, a.1), h2⟩)) else Y (Sum.inl a.1)
  left_inv X := by
    ext ⟨i, j⟩; dsimp only [Sum.elim]; split_ifs with h1 h2
    · ring
    · ring
    · rw [le_antisymm (not_lt.mp h1) (not_lt.mp h2)]
  right_inv Y := by
    ext x; rcases x with k | (q | q) <;> dsimp only [Sum.elim]
    · simp
    · simp [q.2, not_lt.mpr q.2.le]
    · simp [q.2, not_lt.mpr q.2.le]

/-- Unfolding equality for `parSymBasisEquiv`. -/
theorem parSymBasisEquiv_def (p : ℕ) :
    ⇑(parSymBasisEquiv p) = fun X ↦ Sum.elim (fun k ↦ X (k, k))
      (Sum.elim (fun q ↦ (X q.1 + X (q.1.2, q.1.1)) / 2)
        (fun q ↦ (X q.1 - X (q.1.2, q.1.1)) / 2)) := by rfl

/-- Evaluation of `parSymBasisEquiv` on diagonal indices. -/
@[simp] theorem parSymBasisEquiv_apply_diag (p : ℕ) (X : Fin p × Fin p → ℝ) (k : Fin p) :
    parSymBasisEquiv p X (Sum.inl k) = X (k, k) := by rfl

/-- Evaluation of `parSymBasisEquiv` on symmetric upper-triangular indices. -/
@[simp] theorem parSymBasisEquiv_apply_sym (p : ℕ) (X : Fin p × Fin p → ℝ) (q : UpperPair p) :
    parSymBasisEquiv p X (Sum.inr (Sum.inl q)) = (X q.1 + X (q.1.2, q.1.1)) / 2 := by rfl

/-- Evaluation of `parSymBasisEquiv` on antisymmetric upper-triangular indices. -/
@[simp] theorem parSymBasisEquiv_apply_antisym (p : ℕ) (X : Fin p × Fin p → ℝ) (q : UpperPair p) :
    parSymBasisEquiv p X (Sum.inr (Sum.inr q)) = (X q.1 - X (q.1.2, q.1.1)) / 2 := by rfl

/-- Change-of-basis matrix for `parSymBasisEquiv`. -/
def parSymChangeMatrix (p : ℕ) : Matrix (Fin p × Fin p) (Fin p ⊕ UpperPair p ⊕ UpperPair p) ℝ :=
  Matrix.of fun a α ↦ (parSymBasisEquiv p).symm (Pi.single α 1) a

/-- Unfolding equality for `parSymChangeMatrix`. -/
theorem parSymChangeMatrix_def (p : ℕ) :
    parSymChangeMatrix p =
      Matrix.of fun a α ↦ (parSymBasisEquiv p).symm (Pi.single α 1) a := by rfl

/-- Explicit entry formula for `parSymChangeMatrix`. -/
@[simp] theorem parSymChangeMatrix_apply (p : ℕ) (a : Fin p × Fin p)
    (α : Fin p ⊕ UpperPair p ⊕ UpperPair p) :
    parSymChangeMatrix p a α = match α with
      | Sum.inl k => if a = (k, k) then 1 else 0
      | Sum.inr (Sum.inl q) =>
          (if a = q.1 then 1 else 0) + (if a = (q.1.2, q.1.1) then 1 else 0)
      | Sum.inr (Sum.inr q) =>
          (if a = q.1 then 1 else 0) - (if a = (q.1.2, q.1.1) then 1 else 0) := by
  rw [parSymChangeMatrix_def, Matrix.of_apply]; rcases a with ⟨i, j⟩
  dsimp only [parSymBasisEquiv, LinearEquiv.coe_symm_mk]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rcases α with k | (q | q)
    · simp only [dite_eq_left hij, ne_eq, reduceCtorEq, not_false_eq_true, Pi.single_eq_of_ne,
        add_zero, Prod.mk.injEq]
      exact (ite_eq_right fun h ↦ hij.ne (h.1.trans h.2.symm)).symm
    all_goals
      have hq : (i, j) ≠ (q.1.2, q.1.1) :=
        fun h ↦ let ⟨hi, hj⟩ := Prod.mk.inj h; lt_asymm hij (hi ▸ hj ▸ q.2)
      simp [hij, hq, Subtype.ext_iff, Pi.single_apply]
  · rcases α with k | (q | q)
    · simp [Pi.single_apply, Prod.ext_iff]
    all_goals
      have h1 : (i, i) ≠ q.1 :=
        fun h ↦ q.2.ne ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))
      have h2 : (i, i) ≠ (q.1.2, q.1.1) :=
        fun h ↦ q.2.ne' ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))
      simp [h1, h2]
  · rcases α with k | (q | q)
    · simp only [dite_eq_right (not_lt.mpr hji.le), dite_eq_left hji, ne_eq, reduceCtorEq,
        not_false_eq_true, Pi.single_eq_of_ne, sub_self, Prod.mk.injEq]
      exact (ite_eq_right fun h ↦ hji.ne' (h.1.trans h.2.symm)).symm
    all_goals
      have hq : (i, j) ≠ q.1 :=
        fun h ↦ let ⟨hi, hj⟩ := Prod.mk.inj h; lt_asymm hji (hi ▸ hj ▸ q.2)
      simp [not_lt.mpr hji.le, hji, hq, Subtype.ext_iff, Prod.ext_iff, Pi.single_apply, and_comm]

/-- Determinant of the reindexed symmetric–antisymmetric change-of-basis matrix equals
`(-2) ^ (p * (p - 1) / 2)`. -/
theorem det_parSymChangeMatrix_reindex (p : ℕ) :
    ((parSymChangeMatrix p).submatrix id (parSymIndexEquiv p)).det =
      (-2 : ℝ) ^ (p * (p - 1) / 2) := by
  let D := (parSymChangeMatrix p).submatrix id (parSymIndexEquiv p)
  let key : Fin p × Fin p → Fin (p * p) :=
    fun a ↦ finProdFinEquiv (if a.1 ≤ a.2 then a else (a.2, a.1))
  have hkey : ∀ a b, D a b ≠ 0 → key a = key b := fun ⟨i, j⟩ ⟨i', j'⟩ hne ↦ by
    dsimp only [D, Matrix.submatrix_apply, id_eq, parSymIndexEquiv, Equiv.coe_fn_mk] at hne
    split_ifs at hne with h1 h2 <;> rw [parSymChangeMatrix_apply] at hne
    · have hor : (i, j) = (i', j') ∨ (i, j) = (j', i') := by
        by_contra h0; push Not at h0; simp [h0.1, h0.2] at hne
      rcases hor with h | h <;> rw [h]; simp [key, h1.le, not_le.mpr h1]
    · have hor : (i, j) = (j', i') ∨ (i, j) = (i', j') := by
        by_contra h0; push Not at h0; simp [h0.1, h0.2] at hne
      rcases hor with h | h <;> rw [h]; simp [key, h2.le, not_le.mpr h2]
    · have hij' : i' = j' := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hne; rw [hne, hij']
  have htri : D.BlockTriangular key := fun {_ _} hlt ↦
    by_contra fun hne ↦ ne_of_lt hlt (hkey _ _ hne).symm
  rw [Matrix.BlockTriangular.det htri]
  let f : Fin p ⊕ UpperPair p → Fin (p * p) :=
    Sum.elim (fun k ↦ finProdFinEquiv (k, k)) (fun q ↦ finProdFinEquiv q.1)
  have hf_inj : Function.Injective f := by
    rintro (k | q) (k' | q') hxy
    · exact congrArg (fun u : Fin p × Fin p ↦ Sum.inl u.1) (finProdFinEquiv.injective hxy)
    · exact absurd (finProdFinEquiv.injective hxy ▸ rfl : q'.1.1 = q'.1.2) q'.2.ne
    · exact absurd (finProdFinEquiv.injective hxy ▸ rfl : q.1.1 = q.1.2) q.2.ne
    · exact congrArg Sum.inr (Subtype.ext (finProdFinEquiv.injective hxy))
  have himg : Finset.univ.image key = Finset.univ.image f := by
    ext n; simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
    · rintro ⟨⟨i, j⟩, rfl⟩; rcases lt_trichotomy i j with hij | rfl | hji
      · exact ⟨Sum.inr ⟨(i, j), hij⟩, by simp [f, key, hij.le]⟩
      · exact ⟨Sum.inl i, by simp [f, key]⟩
      · exact ⟨Sum.inr ⟨(j, i), hji⟩, by simp [f, key, not_le.mpr hji]⟩
    · rintro ⟨k | q, rfl⟩
      · exact ⟨(k, k), by simp [f, key]⟩
      · exact ⟨q.1, by simp [f, key, q.2.le]⟩
  rw [himg, Finset.prod_image (fun _ _ _ _ h ↦ hf_inj h), Fintype.prod_sum_type]
  have hdiag : ∏ k : Fin p, (D.toSquareBlock key (f (Sum.inl k))).det = 1 :=
    Finset.prod_eq_one fun k _ ↦ by
      have hk : ∀ a : Fin p × Fin p, key a = f (Sum.inl k) → a = (k, k) := fun ⟨i, j⟩ h ↦ by
        have h' := finProdFinEquiv.injective h
        split_ifs at h' <;> obtain ⟨hi, hj⟩ := Prod.mk.inj h'
        · exact Prod.ext hi hj
        · exact Prod.ext hj hi
      let e : Fin 1 ≃ { a : Fin p × Fin p // key a = f (Sum.inl k) } :=
        { toFun := fun _ ↦ ⟨(k, k), by simp [key, f]⟩
          invFun := fun _ ↦ 0
          left_inv := fun i ↦ (Fin.eq_zero i).symm
          right_inv := fun a ↦ Subtype.ext (hk a.1 a.2).symm }
      rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_unique]
      dsimp only [e, Matrix.submatrix_apply, Matrix.toSquareBlock_def, Matrix.of_apply, D, id_eq,
        parSymIndexEquiv, Equiv.coe_fn_mk]; simp
  have hpair : ∏ q : UpperPair p, (D.toSquareBlock key (f (Sum.inr q))).det =
      (-2 : ℝ) ^ (p * (p - 1) / 2) := by
    have hqdet : ∀ q : UpperPair p, (D.toSquareBlock key (f (Sum.inr q))).det = -2 := fun q ↦ by
      have hq_iff : ∀ a : Fin p × Fin p,
          key a = f (Sum.inr q) ↔ a = q.1 ∨ a = (q.1.2, q.1.1) := fun ⟨i, j⟩ ↦ ⟨fun h ↦ by
        have h' := finProdFinEquiv.injective h; split_ifs at h'
        · exact Or.inl h'
        · exact Or.inr (Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h')),
        by rintro (h | h) <;> simp [h, key, f, q.2.le, not_le.mpr q.2]⟩
      have hne : (q.1.2, q.1.1) ≠ q.1 := fun h ↦ q.2.ne (Prod.ext_iff.mp h).1.symm
      let e : Fin 2 ≃ { a : Fin p × Fin p // key a = f (Sum.inr q) } :=
        { toFun := fun i ↦ if i = 0 then ⟨q.1, (hq_iff q.1).mpr (Or.inl rfl)⟩
            else ⟨(q.1.2, q.1.1), (hq_iff _).mpr (Or.inr rfl)⟩
          invFun := fun a ↦ if a.1 = q.1 then 0 else 1
          left_inv := fun k ↦ by fin_cases k <;> simp [hne]
          right_inv := fun a ↦ Subtype.ext <| by
            rcases (hq_iff a.1).mp a.2 with h | h <;> simp [h, hne] }
      rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
      dsimp only [e, Matrix.submatrix_apply, Matrix.toSquareBlock_def, Matrix.of_apply, D, id_eq,
        parSymIndexEquiv, Equiv.coe_fn_mk]
      simp [q.2, not_lt.mpr q.2.le, hne, hne.symm]; ring
    simp_rw [hqdet, Finset.prod_const, Finset.card_univ, card_upperPair]
  rw [hdiag, one_mul, hpair]

private lemma even_mul_pred_self (p : ℕ) : Even (p * (p - 1)) := by
  rcases Nat.even_or_odd p with hp | ⟨k, rfl⟩
  · exact hp.mul_right _
  · rw [Nat.add_sub_cancel]; exact (even_two.mul_right k).mul_left _

/-- Squared change-of-basis determinant equals `2 ^ (p * (p - 1))`
(`eq:mtilde-psis-sym-antisym-meas`, L853). -/
theorem det_parSymChangeMatrix_sq (p : ℕ) :
    ((parSymChangeMatrix p).submatrix id (parSymIndexEquiv p)).det ^ 2 =
      (2 : ℝ) ^ (p * (p - 1)) := by
  rw [det_parSymChangeMatrix_reindex, ← pow_mul]
  have he := even_mul_pred_self p
  rw [Nat.div_mul_cancel (even_iff_two_dvd.mp he), he.neg_pow]

/-- Symmetric upper-triangular block `M̃_S = (4 * νSq) • 1` (`eq:mtilde-det-ms`). -/
def parMtildeSym {p : ℕ} (νSq : ℝ) : Matrix (UpperPair p) (UpperPair p) ℝ := (4 * νSq) • 1

/-- Unfolding equality for `parMtildeSym`. -/
theorem parMtildeSym_def {p : ℕ} (νSq : ℝ) : parMtildeSym (p := p) νSq = (4 * νSq) • 1 := by rfl

/-- Entrywise evaluation of `parMtildeSym`. -/
@[simp] theorem parMtildeSym_apply {p : ℕ} (νSq : ℝ) (q r : UpperPair p) :
    parMtildeSym (p := p) νSq q r = if q = r then 4 * νSq else 0 := by
  rw [parMtildeSym_def, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp

/-- Diagonal block `M̃_D = νSq • (2 • 1 - J)` (`eq:mtilde-det-md`). -/
def parMtildeDiag {p : ℕ} (νSq : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ νSq * ((if i = j then (2 : ℝ) else 0) - 1)

/-- Unfolding equality for `parMtildeDiag`. -/
theorem parMtildeDiag_def {p : ℕ} (νSq : ℝ) : parMtildeDiag (p := p) νSq =
    Matrix.of fun i j ↦ νSq * ((if i = j then (2 : ℝ) else 0) - 1) := by rfl

/-- Entrywise evaluation of `parMtildeDiag`. -/
@[simp] theorem parMtildeDiag_apply {p : ℕ} (νSq : ℝ) (i j : Fin p) :
    parMtildeDiag (p := p) νSq i j = νSq * ((if i = j then (2 : ℝ) else 0) - 1) := by rfl

/-- Antisymmetric upper-triangular block `M̃_A` (`eq:mtilde-det-ma`). -/
def parMtildeAntisym {p : ℕ} (νSq : ℝ) (Gtilde : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) :
    Matrix (UpperPair p) (UpperPair p) ℝ :=
  Matrix.of fun I J ↦ νSq * (Gtilde I.1 J.1 - Gtilde I.1 (J.1.2, J.1.1))

/-- Unfolding equality for `parMtildeAntisym`. -/
theorem parMtildeAntisym_def {p : ℕ} (νSq : ℝ)
    (Gtilde : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) : parMtildeAntisym νSq Gtilde =
    Matrix.of fun I J ↦ νSq * (Gtilde I.1 J.1 - Gtilde I.1 (J.1.2, J.1.1)) := by rfl

/-- Entrywise evaluation of `parMtildeAntisym`. -/
@[simp] theorem parMtildeAntisym_apply {p : ℕ} (νSq : ℝ)
    (Gtilde : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) (I J : UpperPair p) :
    parMtildeAntisym νSq Gtilde I J = νSq * (Gtilde I.1 J.1 - Gtilde I.1 (J.1.2, J.1.1)) := by rfl

/-- Determinant of `parMtildeSym`: `(4 * νSq) ^ (p * (p - 1) / 2)`. -/
theorem det_parMtildeSym {p : ℕ} (νSq : ℝ) :
    (parMtildeSym (p := p) νSq).det = (4 * νSq) ^ (p * (p - 1) / 2) := by
  rw [parMtildeSym_def, Matrix.det_smul, Matrix.det_one, mul_one, card_upperPair]

/-- Determinant of `parMtildeDiag` for `1 ≤ p` (`eq:mtilde-det-md`, `main.tex:872`). -/
theorem det_parMtildeDiag {p : ℕ} (hp : 1 ≤ p) (νSq : ℝ) :
    (parMtildeDiag (p := p) νSq).det = νSq ^ p * (2 - (p : ℝ)) * (2 : ℝ) ^ (p - 1) := by
  let u : Fin p → ℝ := fun _ ↦ (-2⁻¹ : ℝ); let w : Fin p → ℝ := fun _ ↦ (1 : ℝ)
  have hM : parMtildeDiag (p := p) νSq = (2 * νSq) • ((1 : Matrix (Fin p) (Fin p) ℝ) +
      Matrix.replicateCol Unit u * Matrix.replicateRow Unit w) := by
    ext i j; simp [parMtildeDiag_apply, Matrix.mul_apply, Matrix.one_apply, u, w]
    split_ifs <;> ring
  rw [hM, Matrix.det_smul, Fintype.card_fin, Matrix.det_one_add_replicateCol_mul_replicateRow u w]
  simp only [dotProduct, u, w, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [mul_pow, show (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 1) * 2 by
    nth_rw 1 [show p = (p - 1) + 1 from (Nat.sub_add_cancel hp).symm, pow_succ]]; ring

/-- Determinant of `parMtildeAntisym` (`eq:mtilde-det-ma`, `main.tex:878`). -/
theorem det_parMtildeAntisym {p : ℕ} (νSq : ℝ)
    (Gtilde : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) :
    (parMtildeAntisym νSq Gtilde).det = νSq ^ (p * (p - 1) / 2) *
      (Matrix.of fun I J : UpperPair p ↦ Gtilde I.1 J.1 - Gtilde I.1 (J.1.2, J.1.1)).det := by
  rw [show parMtildeAntisym νSq Gtilde = νSq • Matrix.of fun I J : UpperPair p ↦
    Gtilde I.1 J.1 - Gtilde I.1 (J.1.2, J.1.1) from by ext I J; simp,
    Matrix.det_smul, card_upperPair]

/-- Specialization of `det_parMtildeAntisym` to `tildeG G v` recovering `fpDet G v`. -/
theorem det_parMtildeAntisym_tildeG {N p : ℕ} (νSq : ℝ)
    (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    (parMtildeAntisym νSq (Matrix.of fun a b ↦ tildeG G v a.1 a.2 b.1 b.2)).det =
      νSq ^ (p * (p - 1) / 2) * fpDet G v := by
  rw [det_parMtildeAntisym, fpDet_def]; congr 2; ext I J; simp [fpMatrix_apply]

private lemma sum_parSymChangeMatrix_mul {p : ℕ} (f : Fin p × Fin p → ℝ) :
    (∀ k : Fin p, ∑ a : Fin p × Fin p, parSymChangeMatrix p a (Sum.inl k) * f a = f (k, k)) ∧
    (∀ q : UpperPair p, ∑ a : Fin p × Fin p,
      parSymChangeMatrix p a (Sum.inr (Sum.inl q)) * f a = f q.1 + f (q.1.2, q.1.1)) ∧
    (∀ q : UpperPair p, ∑ a : Fin p × Fin p,
      parSymChangeMatrix p a (Sum.inr (Sum.inr q)) * f a = f q.1 - f (q.1.2, q.1.1)) :=
  ⟨fun _ ↦ by simp [parSymChangeMatrix_apply, ite_mul],
   fun _ ↦ by simp [parSymChangeMatrix_apply, add_mul, Finset.sum_add_distrib],
   fun _ ↦ by simp [parSymChangeMatrix_apply, sub_mul, Finset.sum_sub_distrib]⟩

private lemma ite_mul_ite_zero {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q → False) :
    (if P then (1 : ℝ) else 0) * (if Q then 1 else 0) = 0 := by
  split_ifs with hp hq
  · exact absurd hq (h hp)
  all_goals ring

private lemma parMtilde_upper_lower {p : ℕ} (νSq : ℝ) (q r : UpperPair p)
    (Gtilde : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ)
    (hG : Gtilde (q.1.2, q.1.1) r.1 = 0 ∧ Gtilde (q.1.2, q.1.1) (r.1.2, r.1.1) = 0) :
    parMtilde νSq Gtilde (q.1.2, q.1.1) r.1 = (if q = r then νSq else 0) ∧
      parMtilde νSq Gtilde (q.1.2, q.1.1) (r.1.2, r.1.1) = (if q = r then νSq else 0) := by
  by_cases hqr : q = r
  · subst hqr; simp [parMtilde_apply, hG.1, hG.2, q.2.ne, q.2.ne']
  · simp only [parMtilde_apply, hG.1, hG.2, add_zero, q.2.ne', r.2.ne, r.2.ne', ↓reduceIte,
      mul_zero, sub_zero, hqr]
    rw [ite_mul_ite_zero (fun h1 h2 ↦ lt_asymm q.2 (by rw [h1, h2]; exact r.2)),
      ite_mul_ite_zero (fun h1 h2 ↦ hqr (Subtype.ext (Prod.ext h2 h1)))]; simp

private lemma parMtilde_upper_upper {p : ℕ} (νSq : ℝ) (q r : UpperPair p)
    (Gtilde : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) :
    parMtilde νSq Gtilde q.1 r.1 = (if q = r then νSq else 0) + νSq * Gtilde q.1 r.1 ∧
      parMtilde νSq Gtilde q.1 (r.1.2, r.1.1) =
        (if q = r then νSq else 0) + νSq * Gtilde q.1 (r.1.2, r.1.1) := by
  by_cases hqr : q = r
  · subst hqr; simp only [parMtilde_apply, q.2.ne, q.2.ne', ↓reduceIte, mul_zero, sub_zero,
      mul_one, add_zero]; constructor <;> ring
  · simp only [parMtilde_apply, q.2.ne, r.2.ne, r.2.ne', ↓reduceIte, mul_zero, sub_zero,
      hqr, zero_add]
    rw [ite_mul_ite_zero (fun h1 h2 ↦ hqr (Subtype.ext (Prod.ext h1 h2))),
      ite_mul_ite_zero (fun h1 h2 ↦ lt_asymm q.2 (by rw [h1, h2]; exact r.2))]; simp

/-- Exact determinant of `parMtilde` for `1 ≤ p` when `Gtilde (i, j) _ = 0` for `j ≤ i`
(`eq:mtilde-det-ms`–`eq:psi-par-integrated`, `main.tex:864-885`). -/
theorem det_parMtilde {p : ℕ} (hp : 1 ≤ p) (νSq : ℝ)
    {Gtilde : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ}
    (hG : ∀ i j i' j' : Fin p, j ≤ i → Gtilde (i, j) (i', j') = 0) :
    (parMtilde νSq Gtilde).det = -((p : ℝ) - 2) * (2 : ℝ) ^ (p - 1) * νSq ^ (p ^ 2) *
      (Matrix.of fun I J : UpperPair p ↦ Gtilde I.1 J.1 - Gtilde I.1 (J.1.2, J.1.1)).det := by
  let C := parSymChangeMatrix p; let A := parMtilde νSq Gtilde
  let S : Matrix (Fin p ⊕ UpperPair p ⊕ UpperPair p) (Fin p ⊕ UpperPair p ⊕ UpperPair p) ℝ :=
    Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks 1 (-1) 0 1)
  let B := S * (Cᵀ * A * C)
  have hBdet : B.det = (2 : ℝ) ^ (p * (p - 1)) * A.det := by
    have heq : (Cᵀ * A * C).submatrix (parSymIndexEquiv p) (parSymIndexEquiv p) =
        (C.submatrix id (parSymIndexEquiv p))ᵀ * A * C.submatrix id (parSymIndexEquiv p) := by
      ext a b; simp [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul, mul_assoc]
    rw [Matrix.det_mul, show S.det = 1 by simp [S], one_mul,
      ← Matrix.det_submatrix_equiv_self (parSymIndexEquiv p) (Cᵀ * A * C), heq, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_transpose, mul_right_comm, ← sq, det_parSymChangeMatrix_sq]
  have hCAC : ∀ α β, (Cᵀ * A * C) α β = ∑ a, C a α * ∑ b, A a b * C b β := fun α β ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hB1 : ∀ k β, B (Sum.inl k) β = ∑ b, C b β * A (k, k) b := fun k β ↦ by
    rw [show B (Sum.inl k) β = (Cᵀ * A * C) (Sum.inl k) β by
        simp [B, S, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type],
      hCAC, (sum_parSymChangeMatrix_mul (fun a ↦ ∑ b, A a b * C b β)).1 k]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hB2 : ∀ q β, B (Sum.inr (Sum.inl q)) β = 2 * ∑ b, C b β * A (q.1.2, q.1.1) b := by
    intro q β
    rw [show B (Sum.inr (Sum.inl q)) β =
        (Cᵀ * A * C) (Sum.inr (Sum.inl q)) β - (Cᵀ * A * C) (Sum.inr (Sum.inr q)) β by
        simp [B, S, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, sub_eq_add_neg],
      hCAC, hCAC, (sum_parSymChangeMatrix_mul (fun a ↦ ∑ b, A a b * C b β)).2.1 q,
      (sum_parSymChangeMatrix_mul (fun a ↦ ∑ b, A a b * C b β)).2.2 q]
    simp_rw [mul_comm (C _ β)]; ring
  have hB3 : ∀ q β, B (Sum.inr (Sum.inr q)) β =
      ∑ b, C b β * A q.1 b - ∑ b, C b β * A (q.1.2, q.1.1) b := fun q β ↦ by
    rw [show B (Sum.inr (Sum.inr q)) β = (Cᵀ * A * C) (Sum.inr (Sum.inr q)) β by
        simp [B, S, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type],
      hCAC, (sum_parSymChangeMatrix_mul (fun a ↦ ∑ b, A a b * C b β)).2.2 q]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hkr : ∀ (k : Fin p) (r : UpperPair p),
      A (k, k) r.1 = 0 ∧ A (k, k) (r.1.2, r.1.1) = 0 := fun k r ↦ by
    simp only [A, parMtilde_apply, hG k k r.1.1 r.1.2 (le_refl k),
      hG k k r.1.2 r.1.1 (le_refl k), add_zero, ↓reduceIte, r.2.ne, r.2.ne', mul_zero, sub_zero]
    rw [ite_mul_ite_zero (fun h1 h2 ↦ r.2.ne (h1.symm.trans h2)),
      ite_mul_ite_zero (fun h1 h2 ↦ r.2.ne' (h1.symm.trans h2))]; simp
  have hUL : ∀ q r : UpperPair p, A (q.1.2, q.1.1) r.1 = (if q = r then νSq else 0) ∧
      A (q.1.2, q.1.1) (r.1.2, r.1.1) = (if q = r then νSq else 0) := fun q r ↦
    parMtilde_upper_lower νSq q r Gtilde
      ⟨hG q.1.2 q.1.1 r.1.1 r.1.2 q.2.le, hG q.1.2 q.1.1 r.1.2 r.1.1 q.2.le⟩
  have hBblock : B = Matrix.fromBlocks (parMtildeDiag (p := p) νSq) 0 B.toBlocks₂₁
      (Matrix.fromBlocks (parMtildeSym (p := p) νSq) 0 B.toBlocks₂₂.toBlocks₂₁
        (parMtildeAntisym νSq Gtilde)) := by
    ext x y; rcases x with k | (q | q) <;> rcases y with l | (r | r)
    · rw [Matrix.fromBlocks_apply₁₁, hB1, (sum_parSymChangeMatrix_mul (fun b ↦ A (k, k) b)).1 l]
      dsimp only [A]; rw [parMtilde_apply, hG k k l l (le_refl k), parMtildeDiag_apply]
      by_cases hkl : k = l
      · simp [hkl]; ring
      · simp [hkl]
    · rw [Matrix.fromBlocks_apply₁₂, hB1, (sum_parSymChangeMatrix_mul (fun b ↦ A (k, k) b)).2.1 r]
      change A (k, k) r.1 + A (k, k) (r.1.2, r.1.1) = 0; rw [(hkr k r).1, (hkr k r).2, add_zero]
    · rw [Matrix.fromBlocks_apply₁₂, hB1, (sum_parSymChangeMatrix_mul (fun b ↦ A (k, k) b)).2.2 r]
      change A (k, k) r.1 - A (k, k) (r.1.2, r.1.1) = 0; rw [(hkr k r).1, (hkr k r).2, sub_zero]
    · rfl
    · rw [Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁, hB2,
        (sum_parSymChangeMatrix_mul (fun b ↦ A (q.1.2, q.1.1) b)).2.1 r,
        (hUL q r).1, (hUL q r).2, parMtildeSym_apply]; split_ifs <;> ring
    · rw [Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂, hB2,
        (sum_parSymChangeMatrix_mul (fun b ↦ A (q.1.2, q.1.1) b)).2.2 r]
      change 2 * (A (q.1.2, q.1.1) r.1 - A (q.1.2, q.1.1) (r.1.2, r.1.1)) = 0
      rw [(hUL q r).1, (hUL q r).2]; ring
    · rfl
    · rfl
    · rw [Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₂, hB3,
        (sum_parSymChangeMatrix_mul (fun b ↦ A q.1 b)).2.2 r,
        (sum_parSymChangeMatrix_mul (fun b ↦ A (q.1.2, q.1.1) b)).2.2 r,
        (hUL q r).1, (hUL q r).2]
      obtain ⟨hU1, hU2⟩ := parMtilde_upper_upper νSq q r Gtilde
      dsimp only [A]; rw [hU1, hU2, parMtildeAntisym_apply]; ring
  have hdet_eq : (2 : ℝ) ^ (p * (p - 1)) * A.det = (parMtildeDiag (p := p) νSq).det *
      (parMtildeSym (p := p) νSq).det * (parMtildeAntisym νSq Gtilde).det := by
    rw [← hBdet]; nth_rw 1 [hBblock]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂, mul_assoc]
  rw [det_parMtildeDiag (p := p) hp, det_parMtildeSym (p := p), det_parMtildeAntisym] at hdet_eq
  have hm2 : 2 * (p * (p - 1) / 2) = p * (p - 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (even_mul_pred_self p))
  have hpow_nu : νSq ^ p * νSq ^ (p * (p - 1) / 2) * νSq ^ (p * (p - 1) / 2) = νSq ^ (p ^ 2) := by
    rw [← pow_add, ← pow_add, add_assoc, ← two_mul, hm2]
    congr 1; cases p with | zero => simp | succ n => simp only [Nat.add_sub_cancel]; ring
  rw [mul_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, hm2] at hdet_eq
  refine mul_left_cancel₀ (pow_ne_zero (p * (p - 1)) two_ne_zero) ?_
  calc (2 : ℝ) ^ (p * (p - 1)) * A.det
      = (2 : ℝ) ^ (p * (p - 1)) * ((2 - (p : ℝ)) * (2 : ℝ) ^ (p - 1) *
          (νSq ^ p * νSq ^ (p * (p - 1) / 2) * νSq ^ (p * (p - 1) / 2)) *
          (Matrix.of fun I J : UpperPair p ↦
            Gtilde I.1 J.1 - Gtilde I.1 (J.1.2, J.1.1)).det) := by rw [hdet_eq]; ring
    _ = _ := by rw [hpow_nu]; ring

/-- Specialization of `det_parMtilde` to `tildeG G v` expressing `parMtilde.det` via
`fpDet G v`. -/
theorem det_parMtilde_tildeG {N p : ℕ} (hp : 1 ≤ p) (νSq : ℝ)
    (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    (parMtilde νSq (Matrix.of fun a b ↦ tildeG G v a.1 a.2 b.1 b.2)).det =
      -((p : ℝ) - 2) * (2 : ℝ) ^ (p - 1) * νSq ^ (p ^ 2) * fpDet G v := by
  rw [det_parMtilde hp νSq (fun _ _ _ _ h ↦ tildeG_of_le G v h _ _), fpDet_def]
  congr 2; ext I J; simp [fpMatrix_apply]

end Papers.arxiv_2510_20398
