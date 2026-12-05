module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kuhlmann, Robert Weismantel, "A
   Threshold Number for the Shortest Vector Problem in the Infinity Norm", arXiv:2508.02249
   (v4), https://arxiv.org/abs/2508.02249v4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02249.Defs
public import Papers.arxiv_2508_02249.SubdeterminantsAndGroup

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tableau Pivot Formulas and Fukuda–Musitelli Sum Analysis

Rational tableau matrix $\mathbf{C} = \mathbf{W}_N \mathbf{W}_I^{-1}$, row-expansion coefficients,
row-negation invariance, swap determinant identities, pivot update rules, denominator integrality,
and Fukuda–Musitelli sum formulas for Algorithm `\label{algorithm_main}` and Theorem
`\label{thm_svp_algorithm}` (`shortest_vector.tex` v4, L601–764).
-/

public section

namespace Papers.arxiv_2508_02249

open Matrix

/-! ### Rational vector integrality -/

/-- A rational vector `v : Fin n → ℚ` is integral if every coordinate has denominator `1`. -/
def isIntVec {n : ℕ} (v : Fin n → ℚ) : Prop := ∀ i : Fin n, (v i).den = 1

/-- Definitional unfolding of `isIntVec`. -/
lemma isIntVec_def {n : ℕ} (v : Fin n → ℚ) : isIntVec v = ∀ i : Fin n, (v i).den = 1 := by rfl

/-- Decidability of `isIntVec`. -/
instance instDecidableIsIntVec {n : ℕ} (v : Fin n → ℚ) : Decidable (isIntVec v) :=
  decidable_of_iff (∀ i : Fin n, (v i).den = 1) (by rw [isIntVec_def])

/-- Extract the numerator vector `fun i ↦ (v i).num` of `v : Fin n → ℚ`. -/
def toIntVec {n : ℕ} (v : Fin n → ℚ) : Fin n → ℤ := fun i ↦ (v i).num

/-- Definitional unfolding of `toIntVec`. -/
lemma toIntVec_def {n : ℕ} (v : Fin n → ℚ) : toIntVec v = fun i ↦ (v i).num := by rfl

/-- Casting `toIntVec v` back to `ℚ` recovers `v` whenever `isIntVec v` holds. -/
lemma intCast_toIntVec {n : ℕ} {v : Fin n → ℚ} (hv : isIntVec v) :
    (fun i : Fin n ↦ (toIntVec v i : ℚ)) = v := by
  ext i; exact Rat.intCast_num_of_den_eq_one (hv i)

/-- `isIntVec v` holds iff `v` is the cast of an integer vector `z : Fin n → ℤ`. -/
lemma isIntVec_iff {n : ℕ} {v : Fin n → ℚ} :
    isIntVec v ↔ ∃ z : Fin n → ℤ, v = fun i ↦ (z i : ℚ) := by
  constructor
  · intro hv; exact ⟨toIntVec v, (intCast_toIntVec hv).symm⟩
  · rintro ⟨z, rfl⟩ i; exact (Rat.den_eq_one_iff (z i : ℚ)).mpr (by simp)

/-! ### Row/basis indexing and expansion coefficients -/

/-- Increasing enumeration `Fin n → Fin m` of a basis row subset `I` with `I.card = n`. -/
def basisRowEmb {m n : ℕ} (I : Finset (Fin m)) (hI : I.card = n) : Fin n → Fin m :=
  fun t ↦ (I.orderIsoOfFin hI t).1

/-- Evaluation of `basisRowEmb`. -/
@[simp] lemma basisRowEmb_apply {m n : ℕ} (I : Finset (Fin m)) (hI : I.card = n) (t : Fin n) :
    basisRowEmb I hI t = (I.orderIsoOfFin hI t).1 := by rfl

/-- Every value of `basisRowEmb I hI` belongs to `I`. -/
lemma basisRowEmb_mem {m n : ℕ} (I : Finset (Fin m)) (hI : I.card = n) (t : Fin n) :
    basisRowEmb I hI t ∈ I := (I.orderIsoOfFin hI t).2

/-- `basisRowEmb I hI` is injective. -/
lemma basisRowEmb_injective {m n : ℕ} (I : Finset (Fin m)) (hI : I.card = n) :
    Function.Injective (basisRowEmb I hI) := fun _ _ hab ↦
  (I.orderIsoOfFin hI).injective (Subtype.ext hab)

/-- Every `u ∈ I` is hit by `basisRowEmb I hI`. -/
lemma exists_basisRowEmb_eq {m n : ℕ} {I : Finset (Fin m)} (hI : I.card = n)
    {u : Fin m} (hu : u ∈ I) : ∃ t : Fin n, basisRowEmb I hI t = u :=
  ⟨(I.orderIsoOfFin hI).symm ⟨u, hu⟩,
    congrArg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply ⟨u, hu⟩)⟩

/-- Summation over `Fin n` along `basisRowEmb I hI` equals summation over `I`. -/
lemma sum_basisRowEmb {m n : ℕ} {M : Type*} [AddCommMonoid M] (I : Finset (Fin m))
    (hI : I.card = n) (f : Fin m → M) : ∑ t : Fin n, f (basisRowEmb I hI t) = ∑ u ∈ I, f u :=
  (Equiv.sum_comp (I.orderIsoOfFin hI).toEquiv (fun x : I ↦ f x.1)).trans
    (Finset.sum_coe_sort I f)

/-- Cardinality of `Finset.univ \ I` when `I.card = n`. -/
lemma nonbasisCard {m n : ℕ} (I : Finset (Fin m)) (hI : I.card = n) :
    (Finset.univ \ I).card = m - n := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hI]

/-- Increasing enumeration `Fin (m - n) → Fin m` of `Finset.univ \ I`. -/
def nonbasisRowEmb {m n : ℕ} (I : Finset (Fin m)) (hN : (Finset.univ \ I).card = m - n) :
    Fin (m - n) → Fin m := fun r ↦ ((Finset.univ \ I).orderIsoOfFin hN r).1

/-- Evaluation of `nonbasisRowEmb`. -/
@[simp] lemma nonbasisRowEmb_apply {m n : ℕ} (I : Finset (Fin m))
    (hN : (Finset.univ \ I).card = m - n) (r : Fin (m - n)) :
    nonbasisRowEmb I hN r = ((Finset.univ \ I).orderIsoOfFin hN r).1 := by rfl

/-- Every value of `nonbasisRowEmb I hN` lies outside `I`. -/
lemma nonbasisRowEmb_not_mem {m n : ℕ} (I : Finset (Fin m))
    (hN : (Finset.univ \ I).card = m - n) (r : Fin (m - n)) : nonbasisRowEmb I hN r ∉ I :=
  (Finset.mem_sdiff.mp ((Finset.univ \ I).orderIsoOfFin hN r).2).2

/-- Summation over `Fin (m - n)` along `nonbasisRowEmb I hN` equals summation over `univ \ I`. -/
lemma sum_nonbasisRowEmb {m n : ℕ} {M : Type*} [AddCommMonoid M] (I : Finset (Fin m))
    (hN : (Finset.univ \ I).card = m - n) (f : Fin m → M) :
    ∑ r : Fin (m - n), f (nonbasisRowEmb I hN r) = ∑ i ∈ Finset.univ \ I, f i :=
  (Equiv.sum_comp ((Finset.univ \ I).orderIsoOfFin hN).toEquiv
    (fun x : ↥(Finset.univ \ I) ↦ f x.1)).trans (Finset.sum_coe_sort (Finset.univ \ I) f)

/-- Rational tableau matrix $\mathbf{C} = \mathbf{W}_N \cdot \mathbf{W}_I^{-1}$. -/
noncomputable def tableauMatrix {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (I : Finset (Fin m))
    (hI : I.card = n) (hN : (Finset.univ \ I).card = m - n) : Matrix (Fin (m - n)) (Fin n) ℚ :=
  (W.submatrix (nonbasisRowEmb I hN) id).map Int.cast *
    ((W.submatrix (basisRowEmb I hI) id).map Int.cast)⁻¹

/-- Definitional unfolding of `tableauMatrix`. -/
lemma tableauMatrix_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (I : Finset (Fin m))
    (hI : I.card = n) (hN : (Finset.univ \ I).card = m - n) :
    tableauMatrix W I hI hN = (W.submatrix (nonbasisRowEmb I hN) id).map Int.cast *
      ((W.submatrix (basisRowEmb I hI) id).map Int.cast)⁻¹ := by rfl

/-- Expansion coefficient of row `i` along basis row `u` with respect to `I` (`0` if `u ∉ I`). -/
noncomputable def rowCoeff {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (I : Finset (Fin m))
    (hI : I.card = n) (i u : Fin m) : ℚ :=
  if hu : u ∈ I then ((W.map (Int.cast : ℤ → ℚ)) *
    ((W.submatrix (basisRowEmb I hI) id).map (Int.cast : ℤ → ℚ))⁻¹) i
    ((I.orderIsoOfFin hI).symm ⟨u, hu⟩) else 0

/-- Definitional unfolding of `rowCoeff`. -/
lemma rowCoeff_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (I : Finset (Fin m)) (hI : I.card = n)
    (i u : Fin m) : rowCoeff W I hI i u = if hu : u ∈ I then ((W.map (Int.cast : ℤ → ℚ)) *
      ((W.submatrix (basisRowEmb I hI) id).map (Int.cast : ℤ → ℚ))⁻¹) i
      ((I.orderIsoOfFin hI).symm ⟨u, hu⟩) else 0 := by rfl

/-- When `u ∉ I`, `rowCoeff W I hI i u = 0`. -/
@[simp] lemma rowCoeff_of_not_mem {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ)
    (I : Finset (Fin m)) (hI : I.card = n) (i : Fin m) {u : Fin m} (hu : u ∉ I) :
    rowCoeff W I hI i u = 0 := by simp [rowCoeff, hu]

/-- At `basisRowEmb I hI c`, `rowCoeff` recovers the `(i, c)` entry of `W * W_I⁻¹`. -/
lemma rowCoeff_basisRowEmb {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ)
    (I : Finset (Fin m)) (hI : I.card = n) (i : Fin m) (c : Fin n) :
    rowCoeff W I hI i (basisRowEmb I hI c) = ((W.map (Int.cast : ℤ → ℚ)) *
      ((W.submatrix (basisRowEmb I hI) id).map (Int.cast : ℤ → ℚ))⁻¹) i c := by
  rw [rowCoeff_def]; split_ifs with h
  · rw [show (⟨basisRowEmb I hI c, h⟩ : I) = I.orderIsoOfFin hI c from Subtype.ext rfl,
      OrderIso.symm_apply_apply]
  · exact absurd (basisRowEmb_mem I hI c) h

/-- Entry `(r, c)` of `tableauMatrix W I hI hN` equals `rowCoeff` at the corresponding rows. -/
lemma tableauMatrix_apply {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (I : Finset (Fin m))
    (hI : I.card = n) (hN : (Finset.univ \ I).card = m - n) (r : Fin (m - n)) (c : Fin n) :
    tableauMatrix W I hI hN r c = rowCoeff W I hI (nonbasisRowEmb I hN r) (basisRowEmb I hI c) := by
  rw [tableauMatrix_def, rowCoeff_basisRowEmb]; simp [Matrix.mul_apply]

private lemma cast_basis_det_eq {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (I : Finset (Fin m))
    (hI : I.card = n) : ((W.submatrix (basisRowEmb I hI) id).map (Int.cast : ℤ → ℚ)).det =
      ((W.submatrix (basisRowEmb I hI) id).det : ℚ) := by
  rw [show (W.submatrix (basisRowEmb I hI) id).map (Int.cast : ℤ → ℚ) =
      (W.submatrix (basisRowEmb I hI) id).map (Int.castRingHom ℚ) from by ext r c; rfl]
  exact ((Int.castRingHom ℚ).map_det (W.submatrix (basisRowEmb I hI) id)).symm

private lemma cast_basis_det_ne_zero {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) {I : Finset (Fin m)}
    (hI : I.card = n) (hdet : (W.submatrix (basisRowEmb I hI) id).det ≠ 0) :
    ((W.submatrix (basisRowEmb I hI) id).map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
  rw [cast_basis_det_eq]; exact Int.cast_ne_zero.mpr hdet

/-- Every row of `W` expands in `ℚ^n` along the basis rows `I` with coefficients `rowCoeff`. -/
theorem rowCoeff_row_expansion {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) {I : Finset (Fin m)}
    (hI : I.card = n) (hdet : (W.submatrix (basisRowEmb I hI) id).det ≠ 0) (i : Fin m) :
    (W.map (Int.cast : ℤ → ℚ)).row i =
      ∑ u ∈ I, rowCoeff W I hI i u • (W.map (Int.cast : ℤ → ℚ)).row u := by
  let Wq := W.map (Int.cast : ℤ → ℚ)
  let BI := (W.submatrix (basisRowEmb I hI) id).map (Int.cast : ℤ → ℚ)
  have hprod : (Wq * BI⁻¹) * BI = Wq := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul BI
      (isUnit_iff_ne_zero.mpr (cast_basis_det_ne_zero W hI hdet)), Matrix.mul_one]
  ext k; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change Wq i k = ∑ u ∈ I, rowCoeff W I hI i u * Wq u k
  rw [← sum_basisRowEmb I hI (fun u ↦ rowCoeff W I hI i u * Wq u k)]
  calc Wq i k = ((Wq * BI⁻¹) * BI) i k := (congrFun (congrFun hprod i) k).symm
    _ = ∑ c : Fin n, (Wq * BI⁻¹) i c * BI c k := by simp only [Matrix.mul_apply]
    _ = ∑ c : Fin n, rowCoeff W I hI i (basisRowEmb I hI c) * Wq (basisRowEmb I hI c) k :=
        Finset.sum_congr rfl fun c _ ↦ by rw [rowCoeff_basisRowEmb]; rfl

/-- Uniqueness of expansion coefficients along an invertible basis `I`. -/
theorem rowCoeff_unique {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) {I : Finset (Fin m)}
    (hI : I.card = n) (hdet : (W.submatrix (basisRowEmb I hI) id).det ≠ 0)
    {i : Fin m} {c : Fin m → ℚ} (hc : (W.map (Int.cast : ℤ → ℚ)).row i =
      ∑ u ∈ I, c u • (W.map (Int.cast : ℤ → ℚ)).row u) : ∀ u ∈ I, c u = rowCoeff W I hI i u := by
  let Wq := W.map (Int.cast : ℤ → ℚ); let BI :=
    (W.submatrix (basisRowEmb I hI) id).map (Int.cast : ℤ → ℚ)
  let d : Fin n → ℚ := fun t ↦ c (basisRowEmb I hI t) - rowCoeff W I hI i (basisRowEmb I hI t)
  have hdiff : ∑ u ∈ I, (c u - rowCoeff W I hI i u) • Wq.row u = 0 := by
    have hsub : (∑ u ∈ I, c u • Wq.row u) - ∑ u ∈ I, rowCoeff W I hI i u • Wq.row u = 0 := by
      rw [← hc, ← rowCoeff_row_expansion W hI hdet i, sub_self]
    rw [← Finset.sum_sub_distrib] at hsub; simpa [sub_smul] using hsub
  have hvecmul : d ᵥ* BI = 0 := by
    ext k; have hk := congrFun hdiff k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    rw [← sum_basisRowEmb I hI (fun u ↦ (c u - rowCoeff W I hI i u) * Wq.row u k)] at hk
    simpa [d, Matrix.vecMul, dotProduct, BI, Wq] using hk
  have hd0 : d = 0 := by
    rw [← Matrix.vecMul_one d, ← Matrix.mul_nonsing_inv BI
      (isUnit_iff_ne_zero.mpr (cast_basis_det_ne_zero W hI hdet)),
      ← Matrix.vecMul_vecMul, hvecmul, Matrix.zero_vecMul]
  intro u hu; obtain ⟨t, rfl⟩ := exists_basisRowEmb_eq hI hu; exact sub_eq_zero.mp (congrFun hd0 t)

/-- Basis rows expand as standard unit vectors in `I`. -/
theorem rowCoeff_mem_left {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) {I : Finset (Fin m)}
    (hI : I.card = n) (hdet : (W.submatrix (basisRowEmb I hI) id).det ≠ 0)
    {i u : Fin m} (hi : i ∈ I) (hu : u ∈ I) : rowCoeff W I hI i u = if i = u then 1 else 0 := by
  have hexp : (W.map (Int.cast : ℤ → ℚ)).row i =
      ∑ v ∈ I, (if i = v then (1 : ℚ) else 0) • (W.map (Int.cast : ℤ → ℚ)).row v := by
    simp [ite_smul, Finset.sum_ite_eq, hi]
  exact (rowCoeff_unique W hI hdet hexp u hu).symm

/-! ### Row negation, signed invariance, and swap determinant identity -/

/-- Negate row `r` of an integer matrix `W`. -/
def negRow {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (r : Fin m) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j ↦ if i = r then -W i j else W i j

/-- Entry evaluation for `negRow`. -/
@[simp] lemma negRow_apply {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (r i : Fin m) (j : Fin n) :
    negRow W r i j = if i = r then -W i j else W i j := by rfl

/-- Negating any row `r` preserves the absolute value of every basis subdeterminant. -/
theorem negRow_det_natAbs_eq {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ)
    (I : Finset (Fin m)) (hI : I.card = n) (r : Fin m) :
    ((negRow W r).submatrix (basisRowEmb I hI) id).det.natAbs =
      (W.submatrix (basisRowEmb I hI) id).det.natAbs := by
  by_cases hr : r ∈ I
  · obtain ⟨t, ht⟩ := exists_basisRowEmb_eq hI hr
    let d : Fin n → ℤ := fun s ↦ if s = t then -1 else 1
    have hmul : (negRow W r).submatrix (basisRowEmb I hI) id =
        Matrix.diagonal d * W.submatrix (basisRowEmb I hI) id := by
      ext s c; simp only [Matrix.submatrix_apply, id_eq, negRow_apply, Matrix.diagonal_mul, d]
      by_cases hs : s = t
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hs ▸ ht) h,
          ite_eq_left_iff.mpr fun h ↦ absurd hs h]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦
            absurd ((basisRowEmb_injective I hI) (h.trans ht.symm)) hs,
          ite_eq_right_iff.mpr fun h ↦ absurd h hs]; ring
    rw [hmul, Matrix.det_mul, Matrix.det_diagonal,
      show (∏ s : Fin n, d s) = -1 by simp [d, Finset.prod_ite_eq'],
      Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_one, one_mul]
  · rw [show (negRow W r).submatrix (basisRowEmb I hI) id =
        W.submatrix (basisRowEmb I hI) id from by
      ext s c; simp only [Matrix.submatrix_apply, id_eq, negRow_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ basisRowEmb_mem I hI s) hr]

private lemma rowCoeff_eq_zero_of_det_eq_zero {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ)
    {I : Finset (Fin m)} (hI : I.card = n) (hdet : (W.submatrix (basisRowEmb I hI) id).det = 0)
    (i u : Fin m) : rowCoeff W I hI i u = 0 := by
  let BI : Matrix (Fin n) (Fin n) ℚ := (W.submatrix (basisRowEmb I hI) id).map Int.cast
  have hinv : BI⁻¹ = 0 := by
    rw [Matrix.inv_def, cast_basis_det_eq, hdet, Int.cast_zero, Ring.inverse_zero, zero_smul]
  by_cases hu : u ∈ I <;> simp [rowCoeff, hu, BI, hinv]

/-- Negating a basis row `j ∈ I` negates column `j` of `rowCoeff` on nonbasis rows `i ∉ I` and
leaves all other entries on `i ∉ I` unchanged. -/
theorem rowCoeff_negRow_of_mem {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) {I : Finset (Fin m)}
    (hI : I.card = n) {j : Fin m} (hj : j ∈ I) {i : Fin m} (hi : i ∉ I) (u : Fin m) :
    rowCoeff (negRow W j) I hI i u =
      if u = j then -rowCoeff W I hI i j else rowCoeff W I hI i u := by
  by_cases hdet : (W.submatrix (basisRowEmb I hI) id).det = 0
  · have hdet' : ((negRow W j).submatrix (basisRowEmb I hI) id).det = 0 := by
      rw [← Int.natAbs_eq_zero, negRow_det_natAbs_eq, Int.natAbs_eq_zero]; exact hdet
    simp [rowCoeff_eq_zero_of_det_eq_zero (negRow W j) hI hdet',
      rowCoeff_eq_zero_of_det_eq_zero W hI hdet]
  · have hdet' : ((negRow W j).submatrix (basisRowEmb I hI) id).det ≠ 0 := fun h0 ↦
      hdet (Int.natAbs_eq_zero.mp (by rw [← negRow_det_natAbs_eq W I hI j, h0, Int.natAbs_zero]))
    by_cases hu : u ∈ I
    · have hexp : ((negRow W j).map (Int.cast : ℤ → ℚ)).row i =
          ∑ v ∈ I, (if v = j then -rowCoeff W I hI i j else rowCoeff W I hI i v) •
            ((negRow W j).map (Int.cast : ℤ → ℚ)).row v := by
        rw [show ((negRow W j).map (Int.cast : ℤ → ℚ)).row i = (W.map (Int.cast : ℤ → ℚ)).row i
          from by ext c; simp [show i ≠ j from fun heq ↦ hi (heq ▸ hj)],
          rowCoeff_row_expansion W hI hdet i]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hv : v = j
        · subst hv; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, show ((negRow W v).map
            (Int.cast : ℤ → ℚ)).row v = -(W.map (Int.cast : ℤ → ℚ)).row v from by ext c; simp,
            neg_smul_neg]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv, show ((negRow W j).map
            (Int.cast : ℤ → ℚ)).row v = (W.map (Int.cast : ℤ → ℚ)).row v from by ext c; simp [hv]]
      exact (rowCoeff_unique (negRow W j) hI hdet' hexp u hu).symm
    · simp [hu, show u ≠ j from fun heq ↦ hu (heq ▸ hj)]

/-- Negating a nonbasis row `k ∉ I` negates row `k` of `rowCoeff` and leaves `i ≠ k` unchanged. -/
theorem rowCoeff_negRow_of_notMem {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ)
    {I : Finset (Fin m)} (hI : I.card = n) {k : Fin m} (hk : k ∉ I) (i u : Fin m) :
    rowCoeff (negRow W k) I hI i u =
      if i = k then -rowCoeff W I hI k u else rowCoeff W I hI i u := by
  have hsub : (negRow W k).submatrix (basisRowEmb I hI) id =
      W.submatrix (basisRowEmb I hI) id := by
    ext t c; simp only [Matrix.submatrix_apply, id_eq, negRow_apply]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ basisRowEmb_mem I hI t) hk
  by_cases hu : u ∈ I
  · obtain ⟨c, rfl⟩ := exists_basisRowEmb_eq hI hu
    rw [rowCoeff_basisRowEmb, rowCoeff_basisRowEmb, rowCoeff_basisRowEmb, hsub]
    by_cases hik : i = k
    · subst hik; simp [Matrix.mul_apply, negRow_apply, Finset.sum_neg_distrib]
    · simp [hik, Matrix.mul_apply, negRow_apply]
  · simp [hu]

/-- Swapping `j ∈ I` out and `k ∉ I` in preserves cardinality `n`. -/
lemma swapBasisCard {m n : ℕ} {I : Finset (Fin m)} (hI : I.card = n)
    {j k : Fin m} (hj : j ∈ I) (hk : k ∉ I) : (insert k (I.erase j)).card = n := by
  rw [Finset.card_insert_of_notMem fun h ↦ hk (Finset.mem_of_mem_erase h),
    Finset.card_erase_of_mem hj, hI]
  have hpos : 0 < n := by rw [← hI]; exact Finset.card_pos.mpr ⟨j, hj⟩
  omega

/-- Determinant swap identity: swapping `j ∈ I` for `k ∉ I` scales `|det W_I|` by
`|rowCoeff W I hI k j|`. -/
theorem natAbs_det_swap_eq {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) {I : Finset (Fin m)}
    (hI : I.card = n) (hdet : (W.submatrix (basisRowEmb I hI) id).det ≠ 0)
    {j k : Fin m} (hj : j ∈ I) (hk : k ∉ I) (hI' : (insert k (I.erase j)).card = n) :
    ((W.submatrix (basisRowEmb (insert k (I.erase j)) hI') id).det.natAbs : ℚ) =
      |rowCoeff W I hI k j| * ((W.submatrix (basisRowEmb I hI) id).det.natAbs : ℚ) := by
  let I' := insert k (I.erase j); let rB := basisRowEmb I hI; let rB' := basisRowEmb I' hI'
  let c : Fin n := (I.orderIsoOfFin hI).symm ⟨j, hj⟩
  have hrc : rB c = j := congrArg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply ⟨j, hj⟩)
  have hupd_mem : ∀ t : Fin n, Function.update rB c k t ∈ I' := fun t ↦ by
    by_cases ht : t = c
    · subst ht; simp [I']
    · rw [Function.update_of_ne ht]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun heq ↦ ht ((basisRowEmb_injective I hI) (heq.trans hrc.symm)), basisRowEmb_mem I hI t⟩)
  have hupd_inj : Function.Injective (Function.update rB c k) := fun a b hab ↦ by
    by_cases ha : a = c <;> by_cases hb : b = c
    · rw [ha, hb]
    · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
      exact absurd (hab ▸ basisRowEmb_mem I hI b) hk
    · rw [hb, Function.update_self, Function.update_of_ne ha] at hab
      exact absurd (hab.symm ▸ basisRowEmb_mem I hI a) hk
    · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact basisRowEmb_injective I hI hab
  let f : Fin n → I' := fun t ↦ ⟨Function.update rB c k t, hupd_mem t⟩
  let e2 := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ hab ↦ hupd_inj (congrArg Subtype.val hab),
      by rw [Fintype.card_fin, Fintype.card_coe]; exact hI'.symm⟩)
  let σ := (I'.orderIsoOfFin hI').toEquiv.trans e2.symm
  have hnatAbs : (W.submatrix rB' id).det.natAbs =
      (W.submatrix (Function.update rB c k) id).det.natAbs := by
    rw [show W.submatrix rB' id = (W.submatrix (Function.update rB c k) id).submatrix σ id from by
        ext t l; simp [Matrix.submatrix_apply, show Function.update rB c k (σ t) = rB' t from
          congrArg Subtype.val (e2.apply_symm_apply ((I'.orderIsoOfFin hI').toEquiv t))],
      Matrix.det_permute, Int.natAbs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hcast_abs : ∀ d : ℤ, |((d : ℤ) : ℚ)| = (d.natAbs : ℚ) := fun d ↦ by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [hnatAbs, show |rowCoeff W I hI k j| = |((W.map (Int.cast : ℤ → ℚ)) *
      ((W.submatrix rB id).map (Int.cast : ℤ → ℚ))⁻¹) k c| by rw [← hrc, rowCoeff_basisRowEmb],
    abs_entry_mul_inv_eq W rB hdet k c, show (W.submatrix rB id).updateRow c (W k) =
      W.submatrix (Function.update rB c k) id from by
      ext r l; by_cases hr : r = c <;> simp [hr, Matrix.updateRow_self],
    hcast_abs, hcast_abs, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hdet))]

/-- Swapping `j ∈ I` for `k ∉ I` gives a nonzero basis determinant if `rowCoeff W I hI k j ≠ 0`. -/
theorem natAbs_det_swap_ne_zero {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ)
    {I : Finset (Fin m)} (hI : I.card = n) (hdet : (W.submatrix (basisRowEmb I hI) id).det ≠ 0)
    {j k : Fin m} (hj : j ∈ I) (hk : k ∉ I) (hc : rowCoeff W I hI k j ≠ 0)
    (hI' : (insert k (I.erase j)).card = n) :
    (W.submatrix (basisRowEmb (insert k (I.erase j)) hI') id).det.natAbs ≠ 0 := by
  intro h0; have heq := natAbs_det_swap_eq W hI hdet hj hk hI'; rw [h0, Nat.cast_zero] at heq
  rcases mul_eq_zero.mp heq.symm with habs | hden
  · exact hc (abs_eq_zero.mp habs)
  · exact (Int.natAbs_ne_zero.mpr hdet) (Nat.cast_eq_zero.mp hden)

/-! ### Pivot update formulas -/

private lemma rowCoeff_swap_aux {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) {I : Finset (Fin m)}
    (hI : I.card = n) (hdet : (W.submatrix (basisRowEmb I hI) id).det ≠ 0)
    {j k : Fin m} (hj : j ∈ I) (hk : k ∉ I) (hc : rowCoeff W I hI k j ≠ 0)
    (hI' : (insert k (I.erase j)).card = n) (i : Fin m) :
    rowCoeff W (insert k (I.erase j)) hI' i k = rowCoeff W I hI i j / rowCoeff W I hI k j ∧
    ∀ u ∈ I.erase j, rowCoeff W (insert k (I.erase j)) hI' i u =
      rowCoeff W I hI i u - rowCoeff W I hI i j * rowCoeff W I hI k u / rowCoeff W I hI k j := by
  let I' := insert k (I.erase j); let Wq := W.map (Int.cast : ℤ → ℚ)
  let ckj := rowCoeff W I hI k j
  have hdet' : (W.submatrix (basisRowEmb I' hI') id).det ≠ 0 :=
    Int.natAbs_ne_zero.mp (natAbs_det_swap_ne_zero W hI hdet hj hk hc hI')
  have hrow_k : Wq.row k = ckj • Wq.row j + ∑ u ∈ I.erase j, rowCoeff W I hI k u • Wq.row u := by
    rw [rowCoeff_row_expansion W hI hdet k, ← Finset.add_sum_erase I _ hj]
  have hrow_j : Wq.row j =
      (1 / ckj) • Wq.row k + ∑ u ∈ I.erase j, (-rowCoeff W I hI k u / ckj) • Wq.row u := by
    symm; rw [hrow_k, smul_add, smul_smul, one_div, inv_mul_cancel₀ hc, one_smul,
      Finset.smul_sum, add_assoc, ← Finset.sum_add_distrib, Finset.sum_eq_zero fun u _ ↦ by
        rw [smul_smul, ← add_smul]; convert zero_smul ℚ (Wq.row u); dsimp only [ckj]
        field_simp [hc]; ring, add_zero]
  let d : Fin m → ℚ := fun v ↦ if v = k then rowCoeff W I hI i j / ckj
    else rowCoeff W I hI i v - rowCoeff W I hI i j * rowCoeff W I hI k v / ckj
  have hk_not : k ∉ I.erase j := fun h ↦ hk (Finset.mem_of_mem_erase h)
  have hrow_i : Wq.row i = ∑ v ∈ I', d v • Wq.row v := by
    rw [Finset.sum_insert hk_not,
      show Wq.row i = rowCoeff W I hI i j • Wq.row j +
        ∑ u ∈ I.erase j, rowCoeff W I hI i u • Wq.row u by
        rw [rowCoeff_row_expansion W hI hdet i, ← Finset.add_sum_erase I _ hj],
      hrow_j, smul_add, smul_smul, Finset.smul_sum, add_assoc, ← Finset.sum_add_distrib,
      show d k = rowCoeff W I hI i j * (1 / ckj) by
        dsimp only [d]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; ring]
    congr 1; refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huk : u ≠ k := fun heq ↦ hk_not (heq ▸ hu)
    rw [show d u = rowCoeff W I hI i u - rowCoeff W I hI i j * rowCoeff W I hI k u / ckj by
      dsimp only [d]; exact ite_eq_right_iff.mpr fun h ↦ absurd h huk, smul_smul, ← add_smul]
    congr 1; dsimp only [ckj]; field_simp [hc]; ring
  have huniq := rowCoeff_unique W hI' hdet' hrow_i
  exact ⟨by simpa [d] using (huniq k (Finset.mem_insert_self k (I.erase j))).symm, fun u hu ↦ by
    have huk : u ≠ k := fun heq ↦ hk_not (heq ▸ hu)
    simpa [d, huk] using (huniq u (Finset.mem_insert_of_mem hu)).symm⟩

/-- Pivot update formula for the entering column `k` when swapping `j ∈ I` out for `k ∉ I`. -/
theorem rowCoeff_swap_newCol {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) {I : Finset (Fin m)}
    (hI : I.card = n) (hdet : (W.submatrix (basisRowEmb I hI) id).det ≠ 0)
    {j k : Fin m} (hj : j ∈ I) (hk : k ∉ I) (hc : rowCoeff W I hI k j ≠ 0)
    (hI' : (insert k (I.erase j)).card = n) (i : Fin m) :
    rowCoeff W (insert k (I.erase j)) hI' i k =
      (if i = j then 1 else rowCoeff W I hI i j) / rowCoeff W I hI k j := by
  have h := (rowCoeff_swap_aux W hI hdet hj hk hc hI' i).1
  by_cases hij : i = j
  · subst hij; simp [h, rowCoeff_mem_left W hI hdet hj hj]
  · simp [hij, h]

/-- Pivot update formula for each remaining column `u ∈ I.erase j` when swapping `j ∈ I` out
for `k ∉ I`. -/
theorem rowCoeff_swap_oldCol {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) {I : Finset (Fin m)}
    (hI : I.card = n) (hdet : (W.submatrix (basisRowEmb I hI) id).det ≠ 0)
    {j k : Fin m} (hj : j ∈ I) (hk : k ∉ I) (hc : rowCoeff W I hI k j ≠ 0)
    (hI' : (insert k (I.erase j)).card = n) (i : Fin m) {u : Fin m} (hu : u ∈ I.erase j) :
    rowCoeff W (insert k (I.erase j)) hI' i u =
      (if i = j then 0 else rowCoeff W I hI i u) -
        (if i = j then 1 else rowCoeff W I hI i j) * rowCoeff W I hI k u / rowCoeff W I hI k j := by
  have h := (rowCoeff_swap_aux W hI hdet hj hk hc hI' i).2 u hu
  by_cases hij : i = j
  · subst hij; simp [h, rowCoeff_mem_left W hI hdet hj hj,
      rowCoeff_mem_left W hI hdet hj (Finset.mem_of_mem_erase hu), (Finset.mem_erase.mp hu).1.symm]
  · simp [hij, h]

/-! ### Row/column/total sums, Fukuda–Musitelli formulas, and denominator integrality -/

/-- Row sum $\mathrm{rowsum}(\mathbf{C}_{k,\cdot}) = \sum_{u \in I} C_{k, u}$. -/
noncomputable def tableauRowSum {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (I : Finset (Fin m))
    (hI : I.card = n) (k : Fin m) : ℚ := ∑ u ∈ I, rowCoeff W I hI k u

/-- Definitional unfolding of `tableauRowSum`. -/
lemma tableauRowSum_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (I : Finset (Fin m))
    (hI : I.card = n) (k : Fin m) : tableauRowSum W I hI k = ∑ u ∈ I, rowCoeff W I hI k u := by rfl

/-- Column sum $\mathrm{colsum}(\mathbf{C}_{\cdot,j}) = \sum_{i \in [m] \setminus I} C_{i, j}$. -/
noncomputable def tableauColSum {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (I : Finset (Fin m))
    (hI : I.card = n) (j : Fin m) : ℚ := ∑ i ∈ Finset.univ \ I, rowCoeff W I hI i j

/-- Definitional unfolding of `tableauColSum`. -/
lemma tableauColSum_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (I : Finset (Fin m))
    (hI : I.card = n) (j : Fin m) :
    tableauColSum W I hI j = ∑ i ∈ Finset.univ \ I, rowCoeff W I hI i j := by rfl

/-- Total sum $\mathrm{sum}(\mathbf{C}) = \sum_{i \in [m] \setminus I} \sum_{u \in I} C_{i, u}$. -/
noncomputable def tableauTotalSum {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (I : Finset (Fin m))
    (hI : I.card = n) : ℚ := ∑ i ∈ Finset.univ \ I, ∑ u ∈ I, rowCoeff W I hI i u

/-- Definitional unfolding of `tableauTotalSum`. -/
lemma tableauTotalSum_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (I : Finset (Fin m))
    (hI : I.card = n) :
    tableauTotalSum W I hI = ∑ i ∈ Finset.univ \ I, ∑ u ∈ I, rowCoeff W I hI i u := by rfl

/-- `tableauRowSum` agrees with the row sum of `tableauMatrix`. -/
lemma tableauRowSum_eq_sum_tableauMatrix {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ)
    (I : Finset (Fin m)) (hI : I.card = n) (hN : (Finset.univ \ I).card = m - n)
    (r : Fin (m - n)) :
    tableauRowSum W I hI (nonbasisRowEmb I hN r) = ∑ c : Fin n, tableauMatrix W I hI hN r c := by
  rw [tableauRowSum_def, ← sum_basisRowEmb I hI (rowCoeff W I hI (nonbasisRowEmb I hN r))]
  exact Finset.sum_congr rfl fun c _ ↦ (tableauMatrix_apply W I hI hN r c).symm

/-- `tableauColSum` agrees with the column sum of `tableauMatrix`. -/
lemma tableauColSum_eq_sum_tableauMatrix {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ)
    (I : Finset (Fin m)) (hI : I.card = n) (hN : (Finset.univ \ I).card = m - n) (c : Fin n) :
    tableauColSum W I hI (basisRowEmb I hI c) = ∑ r : Fin (m - n), tableauMatrix W I hI hN r c := by
  rw [tableauColSum_def, ← sum_nonbasisRowEmb I hN (fun i ↦ rowCoeff W I hI i (basisRowEmb I hI c))]
  exact Finset.sum_congr rfl fun r _ ↦ (tableauMatrix_apply W I hI hN r c).symm

/-- `tableauTotalSum` agrees with the sum of all entries of `tableauMatrix`. -/
lemma tableauTotalSum_eq_sum_tableauMatrix {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ)
    (I : Finset (Fin m)) (hI : I.card = n) (hN : (Finset.univ \ I).card = m - n) :
    tableauTotalSum W I hI = ∑ r : Fin (m - n), ∑ c : Fin n, tableauMatrix W I hI hN r c := by
  rw [tableauTotalSum_def, ← sum_nonbasisRowEmb I hN (fun i ↦ ∑ u ∈ I, rowCoeff W I hI i u)]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [← tableauRowSum_def, tableauRowSum_eq_sum_tableauMatrix W I hI hN r]

private lemma sdiff_swap_eq {m : ℕ} {I : Finset (Fin m)} {j k : Fin m} (hj : j ∈ I) (hk : k ∉ I) :
    Finset.univ \ insert k (I.erase j) = insert j ((Finset.univ \ I).erase k) := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_erase]
  by_cases hxj : x = j <;> by_cases hxk : x = k <;> simp_all

/-- Fukuda–Musitelli total-sum pivot identity:
$\mathrm{sum}(\mathbf{C}') - \mathrm{sum}(\mathbf{C}) =
 \frac{1 - \mathrm{rowsum}(\mathbf{C}_{k,\cdot})}{C_{k,j}}(1 +
   \mathrm{colsum}(\mathbf{C}_{\cdot,j}))$. -/
theorem tableauTotalSum_pivot_sub {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) {I : Finset (Fin m)}
    (hI : I.card = n) (hdet : (W.submatrix (basisRowEmb I hI) id).det ≠ 0)
    {j k : Fin m} (hj : j ∈ I) (hk : k ∉ I) (hc : rowCoeff W I hI k j ≠ 0)
    (hI' : (insert k (I.erase j)).card = n) :
    tableauTotalSum W (insert k (I.erase j)) hI' - tableauTotalSum W I hI =
      ((1 - tableauRowSum W I hI k) / rowCoeff W I hI k j) * (1 + tableauColSum W I hI j) := by
  let I' := insert k (I.erase j)
  have hk_ne : k ∉ I.erase j := fun h ↦ hk (Finset.mem_of_mem_erase h)
  have hj_ns : j ∉ (Finset.univ \ I).erase k :=
    fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h)).2 hj
  have hk_s : k ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩
  have hrow_er : ∀ i : Fin m, ∑ u ∈ I.erase j, rowCoeff W I hI i u =
      tableauRowSum W I hI i - rowCoeff W I hI i j := fun i ↦ by
    rw [tableauRowSum_def, ← Finset.add_sum_erase I _ hj]; ring
  have hrow'_j : ∑ v ∈ I', rowCoeff W I' hI' j v =
      1 + (1 - tableauRowSum W I hI k) / rowCoeff W I hI k j := by
    have hsum : ∑ u ∈ I.erase j, rowCoeff W I' hI' j u =
        ∑ u ∈ I.erase j, (-rowCoeff W I hI k u / rowCoeff W I hI k j) := Finset.sum_congr rfl
      fun u hu ↦ by rw [rowCoeff_swap_oldCol W hI hdet hj hk hc hI' j hu]; simp [neg_div]
    rw [Finset.sum_insert hk_ne, rowCoeff_swap_newCol W hI hdet hj hk hc hI' j,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hsum, ← Finset.sum_div, Finset.sum_neg_distrib,
      hrow_er k]; field_simp [hc]; ring
  have hrow'_nb : ∀ i ∈ (Finset.univ \ I).erase k, ∑ v ∈ I', rowCoeff W I' hI' i v =
      tableauRowSum W I hI i +
        rowCoeff W I hI i j * ((1 - tableauRowSum W I hI k) / rowCoeff W I hI k j) := by
    intro i hi; have hij : i ≠ j := fun heq ↦ hj_ns (heq ▸ hi)
    have hsum : ∑ u ∈ I.erase j, rowCoeff W I' hI' i u = ∑ u ∈ I.erase j, (rowCoeff W I hI i u -
        rowCoeff W I hI i j / rowCoeff W I hI k j * rowCoeff W I hI k u) := Finset.sum_congr rfl
      fun u hu ↦ by rw [rowCoeff_swap_oldCol W hI hdet hj hk hc hI' i hu]; simp [hij]; ring
    rw [Finset.sum_insert hk_ne, rowCoeff_swap_newCol W hI hdet hj hk hc hI' i,
      ite_eq_right_iff.mpr fun h ↦ absurd h hij, hsum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hrow_er i, hrow_er k]; field_simp [hc]; ring
  rw [tableauTotalSum_def, sdiff_swap_eq hj hk, Finset.sum_insert hj_ns, hrow'_j,
    Finset.sum_congr rfl hrow'_nb, Finset.sum_add_distrib, ← Finset.sum_mul,
    show ∑ i ∈ (Finset.univ \ I).erase k, tableauRowSum W I hI i =
        tableauTotalSum W I hI - tableauRowSum W I hI k from by
      have h := Finset.add_sum_erase (Finset.univ \ I) (fun i ↦ tableauRowSum W I hI i) hk_s
      rw [tableauTotalSum_def]; simp only [tableauRowSum_def] at h ⊢; linarith,
    show ∑ i ∈ (Finset.univ \ I).erase k, rowCoeff W I hI i j =
        tableauColSum W I hI j - rowCoeff W I hI k j from by
      rw [tableauColSum_def]
      have h := Finset.add_sum_erase (Finset.univ \ I) (fun i ↦ rowCoeff W I hI i j) hk_s; linarith]
  field_simp [hc]; ring

/-- Fukuda–Musitelli column-sum formula for entering column `k` after swapping `j ∈ I` for
`k ∉ I`. -/
theorem tableauColSum_pivot_newCol {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) {I : Finset (Fin m)}
    (hI : I.card = n) (hdet : (W.submatrix (basisRowEmb I hI) id).det ≠ 0)
    {j k : Fin m} (hj : j ∈ I) (hk : k ∉ I) (hc : rowCoeff W I hI k j ≠ 0)
    (hI' : (insert k (I.erase j)).card = n) :
    tableauColSum W (insert k (I.erase j)) hI' k =
      (1 + ∑ i ∈ (Finset.univ \ I).erase k, rowCoeff W I hI i j) / rowCoeff W I hI k j := by
  have hj_ns : j ∉ (Finset.univ \ I).erase k := fun h ↦
    (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h)).2 hj
  have hsum : ∑ i ∈ (Finset.univ \ I).erase k, rowCoeff W (insert k (I.erase j)) hI' i k =
      ∑ i ∈ (Finset.univ \ I).erase k, rowCoeff W I hI i j / rowCoeff W I hI k j :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hij : i ≠ j := fun heq ↦ hj_ns (heq ▸ hi)
      rw [rowCoeff_swap_newCol W hI hdet hj hk hc hI' i, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
  rw [tableauColSum_def, sdiff_swap_eq hj hk, Finset.sum_insert hj_ns,
    rowCoeff_swap_newCol W hI hdet hj hk hc hI' j, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    hsum, ← Finset.sum_div, add_div]

/-- Multiplying any entry `rowCoeff W I hI i u` by `|(det W_I)|` produces an integer. -/
theorem det_mul_rowCoeff_mem_int {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) {I : Finset (Fin m)}
    (hI : I.card = n) (hdet : (W.submatrix (basisRowEmb I hI) id).det ≠ 0) (i u : Fin m) :
    ∃ z : ℤ, ((W.submatrix (basisRowEmb I hI) id).det.natAbs : ℚ) * rowCoeff W I hI i u = z := by
  by_cases hu : u ∈ I
  · obtain ⟨c, rfl⟩ := exists_basisRowEmb_eq hI hu
    rw [rowCoeff_basisRowEmb, entry_mul_inv_eq W (basisRowEmb I hI) hdet i c]
    set B := W.submatrix (basisRowEmb I hI) id
    have hd_ne : (B.det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdet
    by_cases hd : 0 ≤ B.det
    · exact ⟨(B.updateRow c (W i)).det, by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hd, mul_div_cancel₀ _ hd_ne]⟩
    · exact ⟨-(B.updateRow c (W i)).det, by
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (le_of_lt (lt_of_not_ge hd)),
          Int.cast_neg, neg_mul, mul_div_cancel₀ _ hd_ne, Int.cast_neg]⟩
  · exact ⟨0, by simp [hu]⟩

private lemma det_mul_finset_sum_mem_int {ι : Type*} (s : Finset ι) (d : ℕ) (f : ι → ℚ)
    (hf : ∀ x ∈ s, ∃ z : ℤ, (d : ℚ) * f x = z) : ∃ z : ℤ, (d : ℚ) * ∑ x ∈ s, f x = z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a t ha ih =>
    obtain ⟨za, hza⟩ := hf a (Finset.mem_insert_self a t)
    obtain ⟨zt, hzt⟩ := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    exact ⟨za + zt, by rw [Finset.sum_insert ha, mul_add, hza, hzt, Int.cast_add]⟩

/-- Multiplying `tableauRowSum W I hI k` by `|(det W_I)|` produces an integer. -/
theorem det_mul_tableauRowSum_mem_int {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) {I : Finset (Fin m)}
    (hI : I.card = n) (hdet : (W.submatrix (basisRowEmb I hI) id).det ≠ 0) (k : Fin m) :
    ∃ z : ℤ, ((W.submatrix (basisRowEmb I hI) id).det.natAbs : ℚ) * tableauRowSum W I hI k = z := by
  rw [tableauRowSum_def]
  exact det_mul_finset_sum_mem_int I _ _ fun u _ ↦ det_mul_rowCoeff_mem_int W hI hdet k u

/-- Multiplying `tableauTotalSum W I hI` by `|(det W_I)|` produces an integer. -/
theorem det_mul_tableauTotalSum_mem_int {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ)
    {I : Finset (Fin m)} (hI : I.card = n) (hdet : (W.submatrix (basisRowEmb I hI) id).det ≠ 0) :
    ∃ z : ℤ, ((W.submatrix (basisRowEmb I hI) id).det.natAbs : ℚ) * tableauTotalSum W I hI = z := by
  rw [tableauTotalSum_def]
  exact det_mul_finset_sum_mem_int (Finset.univ \ I) _ _ fun i _ ↦
    det_mul_tableauRowSum_mem_int W hI hdet i

/-- Normalize all basis column sums to be non-negative by folding over `Fin n` and negating
row `basisRowEmb I hI t` of `W` whenever `tableauColSum` at that column is negative. -/
noncomputable def flipNegCols {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ)
    (I : Finset (Fin m)) (hI : I.card = n) : Matrix (Fin m) (Fin n) ℤ :=
  Fin.foldl n (fun Wcur t ↦ let j := basisRowEmb I hI t
    if tableauColSum Wcur I hI j < 0 then negRow Wcur j else Wcur) W

/-- Definitional unfolding of `flipNegCols`. -/
lemma flipNegCols_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (I : Finset (Fin m))
    (hI : I.card = n) :
    flipNegCols W I hI = Fin.foldl n (fun Wcur t ↦ let j := basisRowEmb I hI t
      if tableauColSum Wcur I hI j < 0 then negRow Wcur j else Wcur) W := by rfl

private lemma flipOneCol_spec {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ)
    (I : Finset (Fin m)) (hI : I.card = n) {j : Fin m} (hj : j ∈ I) :
    let W' := if tableauColSum W I hI j < 0 then negRow W j else W
    0 ≤ tableauColSum W' I hI j ∧ tableauTotalSum W I hI ≤ tableauTotalSum W' I hI ∧
    (∀ i ∉ I, ∀ u ∈ I, |rowCoeff W' I hI i u| = |rowCoeff W I hI i u|) ∧
    (∀ u ∈ I, j ≠ u → tableauColSum W' I hI u = tableauColSum W I hI u) ∧
    (∃ s : Fin m → ℤ, (∀ i : Fin m, s i = 1 ∨ s i = -1) ∧
      (∀ i ∉ I, s i = 1) ∧ W' = Matrix.of fun i c ↦ s i * W i c) := by
  by_cases hneg : tableauColSum W I hI j < 0
  · have hcol_j : tableauColSum (negRow W j) I hI j = -tableauColSum W I hI j := by
      simp only [tableauColSum_def, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [rowCoeff_negRow_of_mem W hI hj (Finset.mem_sdiff.mp hi).2 j,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hcol_ne : ∀ u ∈ I, j ≠ u → tableauColSum (negRow W j) I hI u = tableauColSum W I hI u :=
      fun u _ hju ↦ Finset.sum_congr rfl fun i hi ↦ by
        rw [rowCoeff_negRow_of_mem W hI hj (Finset.mem_sdiff.mp hi).2 u,
          ite_eq_right_iff.mpr fun h ↦ absurd h hju.symm]
    have htot : tableauTotalSum W I hI ≤ tableauTotalSum (negRow W j) I hI := by
      have hcomm : ∀ A : Matrix (Fin m) (Fin n) ℤ,
          tableauTotalSum A I hI = ∑ u ∈ I, tableauColSum A I hI u := fun A ↦ by
        rw [tableauTotalSum_def, Finset.sum_comm]; rfl
      rw [hcomm W, hcomm (negRow W j), ← Finset.add_sum_erase I _ hj,
        ← Finset.add_sum_erase I _ hj, hcol_j, Finset.sum_congr rfl fun u hu ↦
          hcol_ne u (Finset.mem_of_mem_erase hu) (Finset.mem_erase.mp hu).1.symm]; linarith
    dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hneg h]
    refine ⟨by rw [hcol_j]; linarith, htot, fun i hi u _ ↦ by
        rw [rowCoeff_negRow_of_mem W hI hj hi u]; by_cases huj : u = j <;> simp [huj],
      hcol_ne, ⟨fun i ↦ if i = j then -1 else 1, fun i ↦ by by_cases hi : i = j <;> simp [hi],
        fun i hi ↦ by simp [show i ≠ j from fun heq ↦ hi (heq ▸ hj)],
        by ext i c; by_cases hi : i = j <;> simp [hi]⟩⟩
  · dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg]
    exact ⟨le_of_not_gt hneg, le_rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
      ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun _ _ ↦ rfl, by ext i c; simp⟩⟩

private lemma flipNegCols_aux {m n : ℕ} (I : Finset (Fin m)) (hI : I.card = n) :
    ∀ (k : ℕ) (g : Fin k → Fin m), Function.Injective g → (∀ t : Fin k, g t ∈ I) →
      ∀ W : Matrix (Fin m) (Fin n) ℤ,
      let W' := Fin.foldl k
        (fun Wcur t ↦ if tableauColSum Wcur I hI (g t) < 0 then negRow Wcur (g t) else Wcur) W
      (∀ t : Fin k, 0 ≤ tableauColSum W' I hI (g t)) ∧
        tableauTotalSum W I hI ≤ tableauTotalSum W' I hI ∧
      (∀ i ∉ I, ∀ u ∈ I, |rowCoeff W' I hI i u| = |rowCoeff W I hI i u|) ∧
      (∀ u ∈ I, (∀ t : Fin k, g t ≠ u) → tableauColSum W' I hI u = tableauColSum W I hI u) ∧
      (∃ s : Fin m → ℤ, (∀ i : Fin m, s i = 1 ∨ s i = -1) ∧
        (∀ i ∉ I, s i = 1) ∧ W' = Matrix.of fun i c ↦ s i * W i c) := by
  intro k; induction k with
  | zero =>
    intro g _ _ W; dsimp only; rw [Fin.foldl_zero]
    exact ⟨fun t ↦ Fin.elim0 t, le_rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
      ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun _ _ ↦ rfl, by ext i c; simp⟩⟩
  | succ k ih =>
    intro g hg_inj hg_mem W; dsimp only; rw [Fin.foldl_succ]
    obtain ⟨h1_col, h1_tot, h1_abs, h1_ne, ⟨s1, hs1_pm, hs1_out, hW1⟩⟩ :=
      flipOneCol_spec W I hI (hg_mem 0)
    obtain ⟨h2_col, h2_tot, h2_abs, h2_ne, ⟨s2, hs2_pm, hs2_out, hW2⟩⟩ :=
      ih (fun t : Fin k ↦ g t.succ) (fun _ _ hab ↦ Fin.succ_inj.mp (hg_inj hab))
        (fun t ↦ hg_mem t.succ) (if tableauColSum W I hI (g 0) < 0 then negRow W (g 0) else W)
    refine ⟨Fin.cases (by rw [h2_ne (g 0) (hg_mem 0)
        (fun t' heq ↦ Fin.succ_ne_zero t' (hg_inj heq))]; exact h1_col) h2_col,
      le_trans h1_tot h2_tot, fun i hi u hu ↦ by rw [h2_abs i hi u hu, h1_abs i hi u hu],
      fun u hu hnot ↦ by rw [h2_ne u hu (fun t' ↦ hnot t'.succ), h1_ne u hu (hnot 0)],
      ⟨fun i ↦ s2 i * s1 i,
        fun i ↦ by rcases hs2_pm i with h2 | h2 <;> rcases hs1_pm i with h1 | h1 <;> simp [h1, h2],
        fun i hi ↦ by dsimp only; rw [hs2_out i hi, hs1_out i hi, mul_one],
        by ext i c; dsimp only; rw [hW2, hW1]; simp only [Matrix.of_apply, mul_assoc]⟩⟩

private lemma flipNegCols_spec {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (I : Finset (Fin m))
    (hI : I.card = n) :
    (∀ t : Fin n, 0 ≤ tableauColSum (flipNegCols W I hI) I hI (basisRowEmb I hI t)) ∧
    tableauTotalSum W I hI ≤ tableauTotalSum (flipNegCols W I hI) I hI ∧
    (∀ i ∉ I, ∀ u ∈ I, |rowCoeff (flipNegCols W I hI) I hI i u| = |rowCoeff W I hI i u|) ∧
    (∃ s : Fin m → ℤ, (∀ i : Fin m, s i = 1 ∨ s i = -1) ∧
      (∀ i ∉ I, s i = 1) ∧ flipNegCols W I hI = Matrix.of fun i c ↦ s i * W i c) := by
  have h := flipNegCols_aux I hI n (basisRowEmb I hI)
    (basisRowEmb_injective I hI) (basisRowEmb_mem I hI) W
  rw [← flipNegCols_def] at h; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

/-- Every basis column sum of `flipNegCols W I hI` is non-negative. -/
theorem flipNegCols_colSum_nonneg {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (I : Finset (Fin m))
    (hI : I.card = n) : ∀ j ∈ I, 0 ≤ tableauColSum (flipNegCols W I hI) I hI j := fun j hj ↦ by
  obtain ⟨t, rfl⟩ := exists_basisRowEmb_eq hI hj; exact (flipNegCols_spec W I hI).1 t

/-- `flipNegCols` never decreases `tableauTotalSum`. -/
theorem flipNegCols_totalSum_ge {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (I : Finset (Fin m))
    (hI : I.card = n) : tableauTotalSum W I hI ≤ tableauTotalSum (flipNegCols W I hI) I hI :=
  (flipNegCols_spec W I hI).2.1

/-- `flipNegCols` preserves `|rowCoeff W I hI i j|` for every `i ∉ I` and `j ∈ I`. -/
theorem flipNegCols_rowCoeff_abs {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (I : Finset (Fin m))
    (hI : I.card = n) : ∀ i ∉ I, ∀ j ∈ I,
      |rowCoeff (flipNegCols W I hI) I hI i j| = |rowCoeff W I hI i j| :=
  (flipNegCols_spec W I hI).2.2.1

/-- `flipNegCols W I hI` differs from `W` only by row signs `s i ∈ {1, -1}` supported on `I`. -/
theorem flipNegCols_row_sign {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (I : Finset (Fin m))
    (hI : I.card = n) : ∃ s : Fin m → ℤ, (∀ i : Fin m, s i = 1 ∨ s i = -1) ∧
      (∀ i ∉ I, s i = 1) ∧ flipNegCols W I hI = Matrix.of fun i c ↦ s i * W i c :=
  (flipNegCols_spec W I hI).2.2.2

/-- `flipNegCols` preserves `|(det W_I)|`. -/
theorem flipNegCols_det_natAbs_eq {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (I : Finset (Fin m))
    (hI : I.card = n) : ((flipNegCols W I hI).submatrix (basisRowEmb I hI) id).det.natAbs =
      (W.submatrix (basisRowEmb I hI) id).det.natAbs := by
  obtain ⟨s, hs_pm, _, hW'⟩ := flipNegCols_row_sign W I hI
  have hmul : (flipNegCols W I hI).submatrix (basisRowEmb I hI) id =
      Matrix.diagonal (fun t ↦ s (basisRowEmb I hI t)) * W.submatrix (basisRowEmb I hI) id := by
    ext t c; rw [hW', Matrix.submatrix_apply, id_eq, Matrix.of_apply, Matrix.diagonal_mul,
      Matrix.submatrix_apply, id_eq]
  have hprod : (∏ t : Fin n, s (basisRowEmb I hI t)).natAbs = 1 :=
    Finset.prod_induction _ (fun x : ℤ ↦ x.natAbs = 1)
      (fun _ _ ha hb ↦ by rw [Int.natAbs_mul, ha, hb]) rfl fun t _ ↦ by
        rcases hs_pm (basisRowEmb I hI t) with h | h <;> · rw [h]; rfl
  rw [hmul, Matrix.det_mul, Matrix.det_diagonal, Int.natAbs_mul, hprod, one_mul]

end Papers.arxiv_2508_02249
