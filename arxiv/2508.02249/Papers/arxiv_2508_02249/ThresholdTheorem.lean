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

public import Papers.arxiv_2508_02249.CamionBasis
public import Papers.arxiv_2508_02249.Defs
public import Papers.arxiv_2508_02249.SubdeterminantsAndGroup

import PaperLib.Optimization.IntegerProgramming.DifferenceConstraints
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.FreeModule.Int

/-!
# The Shortest Vector Threshold Theorem

This module formalizes Theorem `\label{thm_shortest_vector}` of Kuhlmann and Weismantel
(`arXiv:2508.02249v4`), establishing finiteness of `svThresholdSet Δ` and the exact identity
$$f(\Delta) = \Delta - 1$$
for every $\Delta \ge 1$, together with the Minkowski-style symmetric convex body corollary from
Section 1. It also exports lattice quotient correspondence and Camion-bound short-vector lemmas
used by the SVP algorithm in Section 5.

## Main declarations

- `Papers.arxiv_2508_02249.natCard_quotient_intLatticeRange`,
  `Papers.arxiv_2508_02249.finite_quotient_intLatticeRange`,
  `Papers.arxiv_2508_02249.mem_intRange_mulVec_iff_inv_mulVec_int`,
  `Papers.arxiv_2508_02249.inv_mulVec_single_one`,
  `Papers.arxiv_2508_02249.inv_mulVec_int_ne_zero`,
  `Papers.arxiv_2508_02249.mulVec_eq_mul_inv_mulVec`,
  `Papers.arxiv_2508_02249.mulVec_sum_smul_single`: lattice quotient correspondence between
  $\Lambda / \mathbb{Z}^n$ (where $\Lambda = B^{-1} \mathbb{Z}^n$) and
  $\mathbb{Z}^n / B \mathbb{Z}^n$.
- `Papers.arxiv_2508_02249.exists_int_col_or_pair_of_camion_bound`,
  `Papers.arxiv_2508_02249.exists_short_vector_of_camion_bound`,
  `Papers.arxiv_2508_02249.exists_short_vector_of_isDeltaModular`: Camion-basis pigeonhole
  upper-bound proof showing that every $\Delta$-modular matrix with $n \ge \Delta$ admits
  $z \in \mathbb{Z}^n \setminus \{0\}$ with $\|A z\|_\infty = 1$.
- `Papers.arxiv_2508_02249.exists_deltaModular_no_short_vector`: directed-incidence lower-bound
  construction exhibiting a $\Delta$-modular matrix with $\Delta - 1$ columns and
  $\|A z\|_\infty \ge 2$ for all nonzero $z \in \mathbb{Z}^{\Delta - 1}$.
- `Papers.arxiv_2508_02249.le_sub_one_of_mem_svThresholdSet`,
  `Papers.arxiv_2508_02249.svThresholdSet_bddAbove`,
  `Papers.arxiv_2508_02249.sub_one_mem_svThresholdSet`,
  `Papers.arxiv_2508_02249.svThresholdSet_nonempty`,
  `Papers.arxiv_2508_02249.svThreshold_mem_svThresholdSet`,
  `Papers.arxiv_2508_02249.thm_shortest_vector`,
  `Papers.arxiv_2508_02249.exists_short_vector_of_gt_svThreshold`,
  `Papers.arxiv_2508_02249.exists_nonzero_int_in_symmetric_body`: Theorem
  `\label{thm_shortest_vector}` ($f(\Delta) = \Delta - 1$) and the Minkowski-style convex body
  corollary.
- `Papers.arxiv_2508_02249.nondegenerate_svp_witness`: concrete non-degenerate $3 \times 2$
  joint-hypothesis witness for $\Delta = 2$.

## Source correspondence

Corresponds to Sections 1 and 3 of
`shortest_vector.tex` (`arXiv:2508.02249v4`, lines 113–120 and
350–447):
- Theorem `\label{thm_shortest_vector}`: `thm_shortest_vector`,
  `exists_int_col_or_pair_of_camion_bound`, `exists_short_vector_of_camion_bound`,
  `exists_short_vector_of_isDeltaModular`, `exists_deltaModular_no_short_vector`,
  `svThreshold_mem_svThresholdSet`.
- Section 1 symmetric convex body $\mathcal{Q}$ corollary:
  `exists_nonzero_int_in_symmetric_body`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_02249

open Matrix

/-! ### Lattice quotient correspondence for $B^{-1} \mathbb{Z}^n / \mathbb{Z}^n$ -/

/-- For an integer square matrix `B : Matrix (Fin n) (Fin n) ℤ`, the quotient of `Fin n → ℤ` by
the image lattice `(LinearMap.range B.mulVecLin).toAddSubgroup` has `Nat.card` equal to
`B.det.natAbs`. -/
theorem natCard_quotient_intLatticeRange {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    Nat.card ((Fin n → ℤ) ⧸ (LinearMap.range B.mulVecLin).toAddSubgroup) = B.det.natAbs := by
  have hidx := LinearMap.index_range_eq_natAbs_det_toMatrix
    (Pi.basisFun ℤ (Fin n)) (Pi.basisFun ℤ (Fin n)) B.mulVecLin
  have hmat : LinearMap.toMatrix (Pi.basisFun ℤ (Fin n)) (Pi.basisFun ℤ (Fin n)) B.mulVecLin =
      B := by
    rw [LinearMap.toMatrix_eq_toMatrix', ← Matrix.toLin'_apply']
    exact LinearMap.toMatrix'_toLin' B
  rw [hmat] at hidx
  rw [← AddSubgroup.index_eq_card, hidx]

/-- When `B.det ≠ 0`, the quotient `(Fin n → ℤ) ⧸ (LinearMap.range B.mulVecLin).toAddSubgroup` is
finite. -/
theorem finite_quotient_intLatticeRange {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) :
    Finite ((Fin n → ℤ) ⧸ (LinearMap.range B.mulVecLin).toAddSubgroup) := by
  apply Nat.finite_of_card_ne_zero
  rw [natCard_quotient_intLatticeRange B]
  exact Int.natAbs_ne_zero.mpr hB

/-- Casting `B *ᵥ z` to `ℚ` equals `(B.map Int.cast) *ᵥ (fun j ↦ (z j : ℚ))`. -/
lemma map_mulVec_intCast {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (z : Fin n → ℤ) :
    (fun i ↦ ((A *ᵥ z) i : ℚ)) = (A.map (Int.cast : ℤ → ℚ)) *ᵥ (fun j ↦ (z j : ℚ)) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- For an invertible integer matrix `B`, an integer vector `u` belongs to
`(LinearMap.range B.mulVecLin).toAddSubgroup` ($B \mathbb{Z}^n$) if and only if
$B^{-1} u \in \mathbb{Z}^n$. -/
theorem mem_intRange_mulVec_iff_inv_mulVec_int {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) (u : Fin n → ℤ) :
    u ∈ (LinearMap.range B.mulVecLin).toAddSubgroup ↔
      ∃ z : Fin n → ℤ,
        (B.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ (fun i ↦ (u i : ℚ)) = fun i ↦ (z i : ℚ) := by
  let Bq : Matrix (Fin n) (Fin n) ℚ := B.map (Int.cast : ℤ → ℚ)
  have hBq_det : Bq.det = (B.det : ℚ) := by
    simpa [Bq] using ((Int.castRingHom ℚ).map_det B).symm
  have hBq_unit : IsUnit Bq.det := isUnit_iff_ne_zero.mpr (by rw [hBq_det]; exact_mod_cast hB)
  rw [Submodule.mem_toAddSubgroup, LinearMap.mem_range]
  constructor
  · rintro ⟨z, hz⟩
    have hBz : B *ᵥ z = u := by simpa [Matrix.mulVecLin_apply] using hz
    refine ⟨z, ?_⟩
    rw [← hBz, map_mulVec_intCast B z]
    change Bq⁻¹ *ᵥ (Bq *ᵥ (fun j ↦ (z j : ℚ))) = fun j ↦ (z j : ℚ)
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Bq hBq_unit, Matrix.one_mulVec]
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hmul : Bq *ᵥ (fun j ↦ (z j : ℚ)) = fun i ↦ (u i : ℚ) := by
      rw [← hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Bq hBq_unit, Matrix.one_mulVec]
    rw [← map_mulVec_intCast B z] at hmul
    change B *ᵥ z = u
    ext i
    exact Int.cast_injective (congrFun hmul i)

/-- Multiplying a rational matrix `M` by the cast of the integer standard basis vector
`Pi.single j 1` yields column `j` of `M`. -/
lemma inv_mulVec_single_one {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) (j : Fin n) :
    M *ᵥ (fun i ↦ (((Pi.single j (1 : ℤ) : Fin n → ℤ) i : ℤ) : ℚ)) = M.col j := by
  have hsingle : (fun k : Fin n ↦ (((Pi.single j (1 : ℤ) : Fin n → ℤ) k : ℤ) : ℚ)) =
      Pi.single j (1 : ℚ) := by
    ext k
    by_cases hkj : k = j <;> simp [hkj]
  rw [hsingle, Matrix.mulVec_single]
  simp

/-- If `u ≠ 0` and $B^{-1} u = z \in \mathbb{Z}^n$ for an invertible integer matrix `B`, then
`z ≠ 0`. -/
lemma inv_mulVec_int_ne_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    {u z : Fin n → ℤ} (hu : u ≠ 0)
    (hz : (B.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ (fun i ↦ (u i : ℚ)) = fun i ↦ (z i : ℚ)) :
    z ≠ 0 := by
  let Bq : Matrix (Fin n) (Fin n) ℚ := B.map (Int.cast : ℤ → ℚ)
  have hBq_det : Bq.det = (B.det : ℚ) := by
    simpa [Bq] using ((Int.castRingHom ℚ).map_det B).symm
  have hBq_unit : IsUnit Bq.det := isUnit_iff_ne_zero.mpr (by rw [hBq_det]; exact_mod_cast hB)
  intro hz0
  apply hu
  have hmul : Bq *ᵥ (fun j ↦ (z j : ℚ)) = fun i ↦ (u i : ℚ) := by
    rw [← hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Bq hBq_unit, Matrix.one_mulVec]
  rw [hz0] at hmul
  have hzero : (fun i : Fin n ↦ (u i : ℚ)) = 0 := by
    have h0 : (fun j : Fin n ↦ (((0 : Fin n → ℤ) j : ℤ) : ℚ)) = 0 := by
      ext j
      simp
    rw [h0, Matrix.mulVec_zero] at hmul
    exact hmul.symm
  ext i
  simpa using congrFun hzero i

/-- Whenever $B^{-1} u = z \in \mathbb{Z}^n$, we have $A z = (A B^{-1}) u$ over `ℚ`. -/
lemma mulVec_eq_mul_inv_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    {B : Matrix (Fin n) (Fin n) ℤ} {u z : Fin n → ℤ}
    (hz : (B.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ (fun i ↦ (u i : ℚ)) = fun i ↦ (z i : ℚ)) :
    (fun i ↦ ((A *ᵥ z) i : ℚ)) =
      ((A.map (Int.cast : ℤ → ℚ)) * (B.map (Int.cast : ℤ → ℚ))⁻¹) *ᵥ (fun j ↦ (u j : ℚ)) := by
  rw [map_mulVec_intCast A z, ← hz, Matrix.mulVec_mulVec]

/-- Linear-combination evaluation of `M *ᵥ u` on a signed sum of standard basis vectors
`u = ∑ t ∈ s, c t • Pi.single (idx t) 1`. -/
lemma mulVec_sum_smul_single {m n : ℕ} {α : Type*} (M : Matrix (Fin m) (Fin n) ℚ)
    (s : Finset α) (c : α → ℤ) (idx : α → Fin n) (a : Fin m) :
    (M *ᵥ (fun j ↦ ((∑ t ∈ s, c t • (Pi.single (idx t) (1 : ℤ) : Fin n → ℤ)) j : ℚ))) a =
      ∑ t ∈ s, (c t : ℚ) * M a (idx t) := by
  have hcast : (fun j : Fin n ↦
        ((∑ t ∈ s, c t • (Pi.single (idx t) (1 : ℤ) : Fin n → ℤ)) j : ℚ)) =
      ∑ t ∈ s, (c t : ℚ) • (Pi.single (idx t) (1 : ℚ) : Fin n → ℚ) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hj : j = idx t <;> simp [hj]
  rw [hcast, Matrix.mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single]
  simp

/-- Integer norm bound `intVecInfNorm v ≤ 1` from rational coordinate bounds `|(v i : ℚ)| ≤ 1`. -/
private lemma intVecInfNorm_le_one_of_abs_cast_le_one {m : ℕ} {v : Fin m → ℤ}
    (hv : ∀ i : Fin m, |(v i : ℚ)| ≤ 1) : intVecInfNorm v ≤ 1 := by
  rw [intVecInfNorm_le_one_iff]
  intro i
  have hq : -(1 : ℚ) ≤ (v i : ℚ) ∧ (v i : ℚ) ≤ 1 := abs_le.mp (hv i)
  exact ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩

/-! ### Camion-bound pigeonhole upper-bound proof of Theorem `\label{thm_shortest_vector}` -/

/-- Core pigeonhole step (`arXiv:2508.02249v4`, lines 362–389): given a full-column-rank matrix
`A`, a full-rank `n × n` submatrix `B = A.submatrix rB id` with `|det B| ≤ Δ ≤ n`, and signs
`σ : Fin n → {-1, 1}` such that `A * B⁻¹ ∈ [-1, 1]^{m × n}` and no row of
`C = A * (B⁻¹ * diag σ)` contains both `1` and `-1`, either some column of `B⁻¹ * diag σ` is an
integer vector `z ≠ 0` with `‖A z‖_∞ = 1` or two distinct columns `i ≠ j` have difference
`z ∈ ℤ^n \ {0}` with `‖A z‖_∞ = 1`. -/
theorem exists_int_col_or_pair_of_camion_bound {m n Δ : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : HasFullColRank A) (hn : Δ ≤ n) (rB : Fin n → Fin m)
    (hB_ne : (A.submatrix rB id).det ≠ 0) (hB_le : (A.submatrix rB id).det.natAbs ≤ Δ)
    (σ : Fin n → ℤ) (hσ : ∀ j : Fin n, σ j = 1 ∨ σ j = -1) :
    let Aq : Matrix (Fin m) (Fin n) ℚ := A.map (Int.cast : ℤ → ℚ)
    let Bq : Matrix (Fin n) (Fin n) ℚ := (A.submatrix rB id).map (Int.cast : ℤ → ℚ)
    let Binv_signed : Matrix (Fin n) (Fin n) ℚ := Bq⁻¹ * Matrix.diagonal (fun j ↦ (σ j : ℚ))
    let C : Matrix (Fin m) (Fin n) ℚ := Aq * Binv_signed
    (∀ (i : Fin m) (j : Fin n), -(1 : ℚ) ≤ (Aq * Bq⁻¹) i j ∧ (Aq * Bq⁻¹) i j ≤ 1) →
    (∀ k : Fin m, ¬ ((∃ p : Fin n, C k p = 1) ∧ (∃ q : Fin n, C k q = -1))) →
    (∃ (j : Fin n) (z : Fin n → ℤ),
      (fun t ↦ (z t : ℚ)) = Binv_signed.col j ∧ z ≠ 0 ∧ intVecInfNorm (A *ᵥ z) = 1) ∨
    (∃ (i j : Fin n) (z : Fin n → ℤ), i ≠ j ∧
      (fun t ↦ (z t : ℚ)) = Binv_signed.col i - Binv_signed.col j ∧ z ≠ 0 ∧
      intVecInfNorm (A *ᵥ z) = 1) := by
  classical
  intro Aq Bq Binv_signed C h1 h2
  let B : Matrix (Fin n) (Fin n) ℤ := A.submatrix rB id
  let Dσ : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal σ
  let B_signed : Matrix (Fin n) (Fin n) ℤ := Dσ * B
  have hDσ_det_abs : Dσ.det.natAbs = 1 := by
    rw [Matrix.det_diagonal, Int.natAbs_prod]
    exact Finset.prod_eq_one fun j _ ↦ by rcases hσ j with hj | hj <;> simp [hj]
  have hDσ_det_ne : Dσ.det ≠ 0 := Int.natAbs_ne_zero.mp (by rw [hDσ_det_abs]; decide)
  have hB_signed_ne : B_signed.det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hDσ_det_ne hB_ne
  have hB_signed_abs : B_signed.det.natAbs = B.det.natAbs := by
    rw [Matrix.det_mul, Int.natAbs_mul, hDσ_det_abs, one_mul]
  let Dσq : Matrix (Fin n) (Fin n) ℚ := Matrix.diagonal (fun j ↦ (σ j : ℚ))
  let Bsq : Matrix (Fin n) (Fin n) ℚ := B_signed.map (Int.cast : ℤ → ℚ)
  have hDσq_sq : Dσq * Dσq = 1 := by
    ext i j; by_cases h : i = j
    · subst h; simp only [Dσq, Matrix.mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rcases hσ i with hi | hi <;> simp [hi]
    · simp [Dσq, Matrix.mul_diagonal, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hBsq_eq : Bsq = Dσq * Bq := by
    ext i j; simp only [Bsq, B_signed, Dσ, B, Dσq, Bq, Matrix.map_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, Int.cast_sum, Int.cast_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases h : i = k <;> simp [h]
  have hBq_det : Bq.det = (B.det : ℚ) := by
    simpa [Bq, B] using ((Int.castRingHom ℚ).map_det B).symm
  have hBq_unit : IsUnit Bq.det := isUnit_iff_ne_zero.mpr (by rw [hBq_det]; exact_mod_cast hB_ne)
  have hBsq_det : Bsq.det = (B_signed.det : ℚ) := by
    simpa [Bsq] using ((Int.castRingHom ℚ).map_det B_signed).symm
  have hBsq_unit : IsUnit Bsq.det :=
    isUnit_iff_ne_zero.mpr (by rw [hBsq_det]; exact_mod_cast hB_signed_ne)
  have hBsq_inv : Bsq⁻¹ = Binv_signed := by
    have hprod : Bsq * Binv_signed = 1 := by
      calc Bsq * Binv_signed = (Dσq * Bq) * (Bq⁻¹ * Dσq) := by rw [hBsq_eq]
        _ = Dσq * ((Bq * Bq⁻¹) * Dσq) := by simp only [Matrix.mul_assoc]
        _ = Dσq * Dσq := by rw [Matrix.mul_nonsing_inv Bq hBq_unit, Matrix.one_mul]
        _ = 1 := hDσq_sq
    calc Bsq⁻¹ = Bsq⁻¹ * (Bsq * Binv_signed) := by rw [hprod, Matrix.mul_one]
      _ = Binv_signed := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Bsq hBsq_unit,
        Matrix.one_mul]
  have hC_entry_abs : ∀ (k : Fin m) (j : Fin n), |C k j| ≤ 1 := fun k j ↦ by
    have hCkj : C k j = (Aq * Bq⁻¹) k j * (σ j : ℚ) := by
      have hC_mul : C = (Aq * Bq⁻¹) * Dσq := (Matrix.mul_assoc Aq Bq⁻¹ Dσq).symm
      rw [hC_mul, Matrix.mul_diagonal]
    have hσj : |(σ j : ℚ)| = 1 := by rcases hσ j with hj | hj <;> simp [hj]
    rw [hCkj, abs_mul, hσj, mul_one]; exact abs_le.mpr (h1 k j)
  let L : AddSubgroup (Fin n → ℤ) := (LinearMap.range B_signed.mulVecLin).toAddSubgroup
  let G := (Fin n → ℤ) ⧸ L
  have : Finite G := finite_quotient_intLatticeRange hB_signed_ne
  let _ : Fintype G := Fintype.ofFinite G
  have hcardG : Fintype.card G = B.det.natAbs := by
    rw [← Nat.card_eq_fintype_card, natCard_quotient_intLatticeRange B_signed, hB_signed_abs]
  have hcardG_pos : 1 ≤ Fintype.card G := by rw [hcardG]; exact Int.natAbs_pos.mpr hB_ne
  have hcardG_le : Fintype.card G ≤ Δ := by rw [hcardG]; exact hB_le
  let q : Fin n → G := fun j ↦ QuotientAddGroup.mk (Pi.single j (1 : ℤ))
  by_cases hzero : ∃ j : Fin n, q j = 0
  · rcases hzero with ⟨j, hj⟩
    have hmem : (Pi.single j (1 : ℤ) : Fin n → ℤ) ∈ L := (QuotientAddGroup.eq_zero_iff _).mp hj
    obtain ⟨z, hz_raw⟩ := (mem_intRange_mulVec_iff_inv_mulVec_int hB_signed_ne _).mp hmem
    have hu_ne : (Pi.single j (1 : ℤ) : Fin n → ℤ) ≠ 0 := fun h0 ↦ by
      have := congrFun h0 j; simp at this
    have hz_ne : z ≠ 0 := inv_mulVec_int_ne_zero hB_signed_ne hu_ne hz_raw
    have hz_col : (fun t ↦ (z t : ℚ)) = Binv_signed.col j := by
      have hz' := hz_raw
      change Bsq⁻¹ *ᵥ (fun i ↦ ((Pi.single j (1 : ℤ) : Fin n → ℤ) i : ℚ)) =
        fun t ↦ (z t : ℚ) at hz'
      rw [hBsq_inv, inv_mulVec_single_one] at hz'; exact hz'.symm
    have hAz_le : intVecInfNorm (A *ᵥ z) ≤ 1 := by
      refine intVecInfNorm_le_one_of_abs_cast_le_one fun k ↦ ?_
      have hmul : ((A *ᵥ z) k : ℚ) = (Aq *ᵥ Binv_signed.col j) k := by
        rw [← hz_col]; exact congrFun (map_mulVec_intCast A z) k
      have hcol : (Aq *ᵥ Binv_signed.col j) k = C k j := by
        simp [C, Matrix.mulVec, dotProduct, Matrix.mul_apply]
      rw [hmul, hcol]; exact hC_entry_abs k j
    exact Or.inl ⟨j, z, hz_col, hz_ne,
      intVecInfNorm_eq_one_of_ne_zero (hA.mulVec_ne_zero hz_ne) hAz_le⟩
  · push Not at hzero
    let Gnz := {g : G // g ≠ 0}
    have hcard_nz : Fintype.card Gnz = Fintype.card G - 1 := by simp [Gnz]
    have hcard_lt : Fintype.card Gnz < Fintype.card (Fin n) := by
      rw [hcard_nz, Fintype.card_fin]; omega
    let f : Fin n → Gnz := fun j ↦ ⟨q j, hzero j⟩
    obtain ⟨i, j, hij, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
    have hq_eq : q i = q j := congrArg Subtype.val hEq
    let u : Fin n → ℤ := Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ)
    have hu_mem : u ∈ L :=
      (QuotientAddGroup.eq_zero_iff _).mp (by simpa [u, q] using sub_eq_zero.mpr hq_eq)
    obtain ⟨z, hz_raw⟩ := (mem_intRange_mulVec_iff_inv_mulVec_int hB_signed_ne u).mp hu_mem
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      have := congrFun h0 i; simp [u, Pi.single_eq_of_ne hij] at this
    have hz_ne : z ≠ 0 := inv_mulVec_int_ne_zero hB_signed_ne hu_ne hz_raw
    have hz_col : (fun t ↦ (z t : ℚ)) = Binv_signed.col i - Binv_signed.col j := by
      have hz' := hz_raw
      change Bsq⁻¹ *ᵥ (fun t ↦ (u t : ℚ)) = fun t ↦ (z t : ℚ) at hz'
      have hcast : (fun t : Fin n ↦ (u t : ℚ)) =
          (fun t : Fin n ↦ ((Pi.single i (1 : ℤ) : Fin n → ℤ) t : ℚ)) -
            (fun t : Fin n ↦ ((Pi.single j (1 : ℤ) : Fin n → ℤ) t : ℚ)) := by
        ext t; simp [u]
      rw [hBsq_inv, hcast, Matrix.mulVec_sub, inv_mulVec_single_one, inv_mulVec_single_one] at hz'
      exact hz'.symm
    have hAz_le : intVecInfNorm (A *ᵥ z) ≤ 1 := by
      refine intVecInfNorm_le_one_of_abs_cast_le_one fun k ↦ ?_
      have hmul : ((A *ᵥ z) k : ℚ) = C k i - C k j := by
        have hm := congrFun (map_mulVec_intCast A z) k
        rw [hz_col, Matrix.mulVec_sub, Pi.sub_apply] at hm
        have hci : (Aq *ᵥ Binv_signed.col i) k = C k i := by
          simp [C, Matrix.mulVec, dotProduct, Matrix.mul_apply]
        have hcj : (Aq *ᵥ Binv_signed.col j) k = C k j := by
          simp [C, Matrix.mulVec, dotProduct, Matrix.mul_apply]
        rw [hm, hci, hcj]
      have hki := abs_le.mp (hC_entry_abs k i)
      have hkj := abs_le.mp (hC_entry_abs k j)
      have hno2 : C k i - C k j ≠ 2 := fun _ ↦ h2 k ⟨⟨i, by linarith⟩, ⟨j, by linarith⟩⟩
      have hno_m2 : C k i - C k j ≠ -2 := fun _ ↦ h2 k ⟨⟨j, by linarith⟩, ⟨i, by linarith⟩⟩
      have hlt2 : -(2 : ℚ) < ((A *ᵥ z) k : ℚ) ∧ ((A *ᵥ z) k : ℚ) < 2 := by
        rw [hmul]; exact ⟨lt_of_le_of_ne (by linarith) hno_m2.symm,
          lt_of_le_of_ne (by linarith) hno2⟩
      have hk_int : -(2 : ℤ) < (A *ᵥ z) k ∧ (A *ᵥ z) k < 2 :=
        ⟨by exact_mod_cast hlt2.1, by exact_mod_cast hlt2.2⟩
      exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |((A *ᵥ z) k : ℤ)| ≤ 1)
    exact Or.inr ⟨i, j, z, hij, hz_col, hz_ne,
      intVecInfNorm_eq_one_of_ne_zero (hA.mulVec_ne_zero hz_ne) hAz_le⟩

/-- Immediate short-vector corollary of `exists_int_col_or_pair_of_camion_bound`. -/
theorem exists_short_vector_of_camion_bound {m n Δ : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : HasFullColRank A) (hn : Δ ≤ n) (rB : Fin n → Fin m)
    (hB_ne : (A.submatrix rB id).det ≠ 0) (hB_le : (A.submatrix rB id).det.natAbs ≤ Δ)
    (σ : Fin n → ℤ) (hσ : ∀ j : Fin n, σ j = 1 ∨ σ j = -1) :
    let Aq : Matrix (Fin m) (Fin n) ℚ := A.map (Int.cast : ℤ → ℚ)
    let Bq : Matrix (Fin n) (Fin n) ℚ := (A.submatrix rB id).map (Int.cast : ℤ → ℚ)
    let C : Matrix (Fin m) (Fin n) ℚ := Aq * Bq⁻¹ * Matrix.diagonal (fun j ↦ (σ j : ℚ))
    (∀ (i : Fin m) (j : Fin n), -(1 : ℚ) ≤ (Aq * Bq⁻¹) i j ∧ (Aq * Bq⁻¹) i j ≤ 1) →
    (∀ k : Fin m, ¬ ((∃ p : Fin n, C k p = 1) ∧ (∃ q : Fin n, C k q = -1))) →
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ intVecInfNorm (A *ᵥ z) = 1 := by
  intro Aq Bq C h1 h2
  dsimp only [C] at h2
  rw [Matrix.mul_assoc] at h2
  rcases exists_int_col_or_pair_of_camion_bound hA hn rB hB_ne hB_le σ hσ h1 h2 with
    ⟨_, z, _, hz, hnorm⟩ | ⟨_, _, z, _, _, hz, hnorm⟩
  · exact ⟨z, hz, hnorm⟩
  · exact ⟨z, hz, hnorm⟩

/-- Upper-bound core of Theorem `\label{thm_shortest_vector}`: every `Δ`-modular matrix
`A : Matrix (Fin m) (Fin n) ℤ` with $n \ge \Delta$ admits a nonzero integer vector
`z : Fin n → ℤ` satisfying $\|A z\|_\infty = 1$. -/
theorem exists_short_vector_of_isDeltaModular {m n Δ : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsDeltaModular Δ A) (hn : Δ ≤ n) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ intVecInfNorm (A *ᵥ z) = 1 := by
  obtain ⟨I, hIn, σ, hB_abs, hσ, h1, h2⟩ := exists_camion_delta_submatrix hA
  let rB : Fin n → Fin m := fun t ↦ (I.orderIsoOfFin hIn t).1
  have hB_ne : (A.submatrix rB id).det ≠ 0 := by
    intro h0
    have hpos := hA.one_le
    rw [h0, Int.natAbs_zero] at hB_abs
    omega
  exact exists_short_vector_of_camion_bound (isDeltaModular_iff.mp hA).1 hn rB hB_ne
    (le_of_eq hB_abs) σ hσ h1 h2

/-! ### Lower-bound construction ($\Delta - 1 \le f(\Delta)$) -/

/-- Directed arcs `(u, v)` with `u < v` in the complete transitive tournament on `Fin (d + 1)`. -/
private abbrev DirectedArc (d : ℕ) :=
  {p : Fin (d + 1) × Fin (d + 1) // p.1 < p.2}

/-- Positive endpoint of a directed arc `(u, v)` in `Fin (d + 1)` viewed in `Fin d`. -/
private def arcPos {d : ℕ} (a : DirectedArc d) : Option (Fin d) :=
  some ⟨a.1.1.val, by have := a.2; have := a.1.2.isLt; omega⟩

/-- Negative endpoint of a directed arc `(u, v)` in `Fin (d + 1)` after deleting the last
vertex `Fin.last d`. -/
private def arcNeg {d : ℕ} (a : DirectedArc d) : Option (Fin d) :=
  if h : a.1.2.val < d then some ⟨a.1.2.val, h⟩ else none

/-- The lower-triangular $(k + 1) \times (k + 1)$ integer matrix `B` from Section 3 with diagonal
$(1, \ldots, 1, k + 2)$ and bottom row $(k + 1, \ldots, k + 1, k + 2)$. -/
private def lowerBoundB (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  Matrix.of fun i j ↦
    if i = Fin.last k then
      if j = Fin.last k then (k + 2 : ℤ) else (k + 1 : ℤ)
    else
      if i = j then 1 else 0

/-- `lowerBoundB k` has determinant `k + 2`. -/
private lemma det_lowerBoundB (k : ℕ) : (lowerBoundB k).det = (k + 2 : ℤ) := by
  have hlt : (lowerBoundB k).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    have hi_ne : i ≠ Fin.last k := by
      intro heq
      subst heq
      exact not_lt_of_ge (Fin.le_last j) hij'
    have hij_ne : i ≠ j := ne_of_lt hij'
    simp [lowerBoundB, hi_ne, hij_ne]
  rw [Matrix.det_of_isLowerTriangular (lowerBoundB k) hlt, Fin.prod_univ_castSucc]
  simp [lowerBoundB]

/-- Lower-bound construction of Theorem `\label{thm_shortest_vector}`: for every `Δ ≥ 1`, there
exists a `Δ`-modular matrix `A : Matrix (Fin m) (Fin (Δ - 1)) ℤ` such that
`2 ≤ intVecInfNorm (A *ᵥ z)` for every nonzero `z : Fin (Δ - 1) → ℤ`. -/
theorem exists_deltaModular_no_short_vector {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∃ (m : ℕ) (A : Matrix (Fin m) (Fin (Δ - 1)) ℤ),
      IsDeltaModular Δ A ∧ ∀ z : Fin (Δ - 1) → ℤ, z ≠ 0 → 2 ≤ intVecInfNorm (A *ᵥ z) := by
  rcases eq_or_lt_of_le hΔ with rfl | hΔ2
  · -- Base case `Δ = 1`: `0 × 0` matrix is `1`-modular and `Fin 0 → ℤ` has no nonzero vectors.
    change ∃ (m : ℕ) (A : Matrix (Fin m) (Fin 0) ℤ),
      IsDeltaModular 1 A ∧ ∀ z : Fin 0 → ℤ, z ≠ 0 → 2 ≤ intVecInfNorm (A *ᵥ z)
    refine ⟨0, 0, isDeltaModular_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hasFullColRank_iff_mulVec_injective]
      intro z₁ z₂ _
      exact Subsingleton.elim z₁ z₂
    · intro r
      simp
    · exact ⟨id, by simp⟩
    · intro z hz
      exact absurd (Subsingleton.elim z 0) hz
  · -- Main case `Δ ≥ 2`: write `Δ = k + 2` so `Δ - 1 = k + 1`.
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, Δ = k + 2 := ⟨Δ - 2, by omega⟩
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hsub]
    let m : ℕ := Fintype.card (DirectedArc (k + 1))
    let eArc : Fin m ≃ DirectedArc (k + 1) := (Fintype.equivFin (DirectedArc (k + 1))).symm
    let T : Matrix (Fin m) (Fin (k + 1)) ℤ :=
      Matrix.of fun r j ↦
        Matrix.optionSingle (arcPos (eArc r)) (1 : ℤ) j -
          Matrix.optionSingle (arcNeg (eArc r)) (1 : ℤ) j
    let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := lowerBoundB k
    let A : Matrix (Fin m) (Fin (k + 1)) ℤ := T * B
    have hT_tu : T.IsTotallyUnimodular :=
      Matrix.isTotallyUnimodular_of_optionSingle_sub
        (fun r ↦ arcPos (eArc r)) (fun r ↦ arcNeg (eArc r))
    have hT_det_le : ∀ r : Fin (k + 1) → Fin m, (T.submatrix r id).det.natAbs ≤ 1 := by
      intro r
      obtain ⟨s, hs⟩ := (Matrix.isTotallyUnimodular_iff T).mp hT_tu (k + 1) r id
      rw [← hs]
      cases s <;> decide
    let rId : Fin (k + 1) → Fin m := fun i ↦
      eArc.symm ⟨(i.castSucc, Fin.last (k + 1)), Fin.castSucc_lt_last i⟩
    have hT_id : T.submatrix rId id = 1 := by
      ext i j
      simp only [Matrix.submatrix_apply, id_eq, T, Matrix.of_apply, rId, Equiv.apply_symm_apply]
      have hpos : arcPos ⟨(i.castSucc, Fin.last (k + 1)), Fin.castSucc_lt_last i⟩ = some i := by
        simp [arcPos]
      have hneg : arcNeg ⟨(i.castSucc, Fin.last (k + 1)), Fin.castSucc_lt_last i⟩ = none := by
        simp [arcNeg]
      rw [hpos, hneg, Matrix.optionSingle_some, Matrix.optionSingle_none, Pi.zero_apply, sub_zero]
      by_cases hji : j = i
      · subst hji; simp
      · simp [Pi.single_eq_of_ne hji, Matrix.one_apply_ne (Ne.symm hji)]
    have hB_det : B.det = (k + 2 : ℤ) := det_lowerBoundB k
    have hB_ne : B.det ≠ 0 := by rw [hB_det]; positivity
    have hB_inj : Function.Injective B.mulVec := by
      intro z₁ z₂ hEq
      have hadj : B.adjugate *ᵥ (B *ᵥ z₁) = B.adjugate *ᵥ (B *ᵥ z₂) := congrArg _ hEq
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at hadj
      ext i
      exact mul_left_cancel₀ hB_ne (congrFun hadj i)
    have hA_sub : ∀ r : Fin (k + 1) → Fin m, A.submatrix r id = T.submatrix r id * B := by
      intro r
      ext i j
      simp [A, Matrix.mul_apply]
    refine ⟨m, A, isDeltaModular_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · -- `HasFullColRank A`.
      rw [hasFullColRank_iff_mulVec_injective]
      intro z₁ z₂ hEq
      apply hB_inj
      ext i
      have hi := congrFun hEq (rId i)
      have hsub_id : A.submatrix rId id = B := by rw [hA_sub rId, hT_id, one_mul]
      have heval : ∀ v : Fin (k + 1) → ℤ, (A *ᵥ v) (rId i) = (B *ᵥ v) i := fun v ↦ by
        rw [← hsub_id]; simp [Matrix.mulVec, dotProduct]
      rw [← heval z₁, ← heval z₂, hi]
    · -- All full-rank subdeterminants of `A` are at most `k + 2` in absolute value.
      intro r
      rw [hA_sub r, Matrix.det_mul, Int.natAbs_mul, hB_det]
      have hk_abs : ((k + 2 : ℤ)).natAbs = k + 2 := by omega
      rw [hk_abs]
      exact le_trans (Nat.mul_le_mul_right _ (hT_det_le r)) (by omega)
    · -- The rows `rId` attain determinant `k + 2`.
      refine ⟨rId, ?_⟩; rw [hA_sub rId, hT_id, one_mul, hB_det]; omega
    · -- Every nonzero `z : Fin (k + 1) → ℤ` satisfies `2 ≤ intVecInfNorm (A *ᵥ z)`.
      intro z hz
      let lam : Fin (k + 1) → ℤ := B *ᵥ z
      have hlam_ne : lam ≠ 0 := fun h0 ↦ hz (hB_inj (by simpa [lam] using h0))
      rw [show A *ᵥ z = T *ᵥ lam from by simp [A, lam, Matrix.mulVec_mulVec]]
      have hT_rId : ∀ i : Fin (k + 1), (T *ᵥ lam) (rId i) = lam i := fun i ↦ by
        have h1 : (T *ᵥ lam) (rId i) = ((T.submatrix rId id) *ᵥ lam) i := by
          simp [Matrix.mulVec, dotProduct]
        rw [h1, hT_id, Matrix.one_mulVec]
      have hnorm_ge : intVecInfNorm lam ≤ intVecInfNorm (T *ᵥ lam) := by
        rw [intVecInfNorm_def, intVecInfNorm_def, Finset.sup_le_iff]
        intro i _; rw [← hT_rId i]
        exact Finset.le_sup (f := fun r : Fin m ↦ ((T *ᵥ lam) r).natAbs) (Finset.mem_univ (rId i))
      by_cases hlam2 : 2 ≤ intVecInfNorm lam
      · exact le_trans hlam2 hnorm_ge
      · have hlam_le1 : intVecInfNorm lam ≤ 1 := by omega
        have hlam_bd : ∀ i : Fin (k + 1), -(1 : ℤ) ≤ lam i ∧ lam i ≤ 1 :=
          intVecInfNorm_le_one_iff.mp hlam_le1
        have hlam_init : ∀ i : Fin k, lam i.castSucc = z i.castSucc := fun i ↦ by
          have hne : i.castSucc ≠ Fin.last k := Fin.ne_of_lt (Fin.castSucc_lt_last i)
          simp only [lam, B, lowerBoundB, Matrix.mulVec, dotProduct, Matrix.of_apply, hne,
            ↓reduceIte]
          rw [Finset.sum_eq_single i.castSucc (fun j _ hj ↦ by simp [Ne.symm hj])
            (fun hm ↦ absurd (Finset.mem_univ _) hm)]
          simp
        have hlam_last : lam (Fin.last k) =
            (k + 1 : ℤ) * (∑ i : Fin k, z i.castSucc) + (k + 2 : ℤ) * z (Fin.last k) := by
          simp only [lam, B, lowerBoundB, Matrix.mulVec, dotProduct, Matrix.of_apply, ↓reduceIte]
          rw [Fin.sum_univ_castSucc]
          have hfirst : ∑ i : Fin k, (if i.castSucc = Fin.last k then (k + 2 : ℤ)
              else (k + 1 : ℤ)) * z i.castSucc = (k + 1 : ℤ) * ∑ i : Fin k, z i.castSucc := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Fin.ne_of_lt (Fin.castSucc_lt_last i)]
          rw [hfirst]; simp
        have hsum_dvd : (k + 2 : ℤ) ∣ ∑ i : Fin (k + 1), lam i := by
          refine ⟨(∑ i : Fin k, z i.castSucc) + z (Fin.last k), ?_⟩
          rw [Fin.sum_univ_castSucc, hlam_last,
            Finset.sum_congr rfl fun i _ ↦ hlam_init i]
          ring
        have hsum_abs_le : |∑ i : Fin (k + 1), lam i| ≤ (k + 1 : ℤ) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (le_trans (Finset.sum_le_sum fun i _ ↦ abs_le.mpr (hlam_bd i)) (by simp))
        have hsum_zero : ∑ i : Fin (k + 1), lam i = 0 := by
          rcases hsum_dvd with ⟨q, hq⟩
          have hq0 : q = 0 := by
            rw [hq, abs_mul, abs_of_nonneg (by positivity)] at hsum_abs_le
            have hq_le := abs_lt.mp (by nlinarith : |q| < 1)
            omega
          simp [hq, hq0]
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (k + 1), lam i₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact hlam_ne (funext hall)
        have hpair : ∃ i j : Fin (k + 1), lam i = 1 ∧ lam j = -1 := by
          have hi₀_bd := hlam_bd i₀
          rcases (by omega : lam i₀ = 1 ∨ lam i₀ = -1) with hpos | hneg
          · refine ⟨i₀, ?_⟩; by_contra hno; push Not at hno
            have hnonneg : ∀ j : Fin (k + 1), 0 ≤ lam j := fun j ↦ by
              have := hlam_bd j; have := hno j; omega
            have := Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i₀)
            omega
          · by_contra hno; push Not at hno
            have hnonpos : ∀ j : Fin (k + 1), lam j ≤ 0 := fun j ↦ by
              have := hlam_bd j; have : lam j ≠ 1 := fun hj1 ↦ hno j i₀ hj1 hneg; omega
            have hsum_neg := Finset.single_le_sum (fun j _ ↦ neg_nonneg.mpr (hnonpos j))
              (Finset.mem_univ i₀)
            rw [Finset.sum_neg_distrib] at hsum_neg
            omega
        obtain ⟨i, j, hi1, hj1⟩ := hpair
        have hij_ne : i ≠ j := fun hEq ↦ by rw [hEq, hj1] at hi1; omega
        have hdiff_row : ∀ (a b : Fin (k + 1)), a < b →
            ∃ r : Fin m, (T *ᵥ lam) r = lam a - lam b := fun a b hab ↦ by
          let arc : DirectedArc (k + 1) :=
            ⟨(a.castSucc, b.castSucc), Fin.castSucc_lt_castSucc_iff.mpr hab⟩
          refine ⟨eArc.symm arc, ?_⟩
          simp only [T, Matrix.mulVec, dotProduct, Matrix.of_apply, Equiv.apply_symm_apply]
          have hpos : arcPos arc = some a := by simp [arcPos, arc]
          have hneg : arcNeg arc = some b := by simp [arcNeg, arc, b.isLt]
          rw [hpos, hneg, Matrix.optionSingle_some, Matrix.optionSingle_some]
          simp only [sub_mul, Finset.sum_sub_distrib]
          have hs : ∀ x : Fin (k + 1),
              ∑ c : Fin (k + 1), (Pi.single x (1 : ℤ) : Fin (k + 1) → ℤ) c * lam c = lam x :=
            fun x ↦ by
              rw [Finset.sum_eq_single x (fun c _ hc ↦ by simp [Pi.single_eq_of_ne hc])
                (fun hm ↦ absurd (Finset.mem_univ _) hm)]
              simp
          rw [hs a, hs b]
        rcases lt_or_gt_of_ne hij_ne with hlt | hgt
        · obtain ⟨r, hr⟩ := hdiff_row i j hlt
          exact two_le_intVecInfNorm_iff.mpr ⟨r, by rw [hr, hi1, hj1]; decide⟩
        · obtain ⟨r, hr⟩ := hdiff_row j i hgt
          exact two_le_intVecInfNorm_iff.mpr ⟨r, by rw [hr, hi1, hj1]; decide⟩

/-! ### Main Theorem `\label{thm_shortest_vector}` and Corollaries -/

/-- Every dimension in `svThresholdSet Δ` is bounded above by `Δ - 1` when `1 ≤ Δ`. -/
theorem le_sub_one_of_mem_svThresholdSet {Δ n : ℕ} (hΔ : 1 ≤ Δ)
    (hn : n ∈ svThresholdSet Δ) : n ≤ Δ - 1 := by
  rcases mem_svThresholdSet_iff.mp hn with ⟨m, A, hA, hmin⟩
  by_contra hgt
  have hge : Δ ≤ n := by omega
  obtain ⟨z, hz, hnorm⟩ := exists_short_vector_of_isDeltaModular hA hge
  have h2 := hmin z hz
  omega

/-- `svThresholdSet Δ` is bounded above (for all `Δ : ℕ`). -/
theorem svThresholdSet_bddAbove (Δ : ℕ) : BddAbove (svThresholdSet Δ) := by
  refine ⟨Δ - 1, fun n hn ↦ ?_⟩
  rcases mem_svThresholdSet_iff.mp hn with ⟨_, _, hA, _⟩
  exact le_sub_one_of_mem_svThresholdSet hA.one_le hn

/-- For every `Δ ≥ 1`, `Δ - 1` belongs to `svThresholdSet Δ`. -/
theorem sub_one_mem_svThresholdSet {Δ : ℕ} (hΔ : 1 ≤ Δ) : Δ - 1 ∈ svThresholdSet Δ :=
  mem_svThresholdSet_iff.mpr (exists_deltaModular_no_short_vector hΔ)

/-- For every `Δ ≥ 1`, `svThresholdSet Δ` is nonempty. -/
theorem svThresholdSet_nonempty {Δ : ℕ} (hΔ : 1 ≤ Δ) : (svThresholdSet Δ).Nonempty :=
  ⟨Δ - 1, sub_one_mem_svThresholdSet hΔ⟩

/-- The supremum in `\eqref{supremum}` is actually a maximum: for every `Δ ≥ 1`,
`svThreshold Δ ∈ svThresholdSet Δ`. -/
theorem svThreshold_mem_svThresholdSet {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    svThreshold Δ ∈ svThresholdSet Δ := by
  rw [svThreshold_def]
  exact Nat.sSup_mem (svThresholdSet_nonempty hΔ) (svThresholdSet_bddAbove Δ)

/-- **Theorem `\label{thm_shortest_vector}`** (`arXiv:2508.02249v4`, lines 113–120): for every
`Δ ≥ 1`, the threshold set `svThresholdSet Δ` is bounded above, attains its maximum at `Δ - 1`,
and satisfies `svThreshold Δ = Δ - 1`. -/
theorem thm_shortest_vector {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    BddAbove (svThresholdSet Δ) ∧ Δ - 1 ∈ svThresholdSet Δ ∧ svThreshold Δ = Δ - 1 := by
  have hbdd := svThresholdSet_bddAbove Δ
  have hmem := sub_one_mem_svThresholdSet hΔ
  refine ⟨hbdd, hmem, ?_⟩
  rw [svThreshold_def]
  exact le_antisymm
    (csSup_le (svThresholdSet_nonempty hΔ) fun _ hn ↦ le_sub_one_of_mem_svThresholdSet hΔ hn)
    (le_csSup hbdd hmem)

/-- Sharp threshold consequence of `\eqref{supremum}`: for any `Δ`-modular matrix
`A : Matrix (Fin m) (Fin n) ℤ` with $n \ge f(\Delta) + 1$, there exists a nonzero integer vector
`z : Fin n → ℤ` with $\|A z\|_\infty = 1$. -/
theorem exists_short_vector_of_gt_svThreshold {m n Δ : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsDeltaModular Δ A) (hn : svThreshold Δ + 1 ≤ n) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ intVecInfNorm (A *ᵥ z) = 1 := by
  have hΔ : 1 ≤ Δ := hA.one_le
  have hst : svThreshold Δ = Δ - 1 := (thm_shortest_vector hΔ).2.2
  exact exists_short_vector_of_isDeltaModular hA (by omega)

/-- Minkowski-style convex body interpretation of Theorem `\label{thm_shortest_vector}`
(Section 1, `arXiv:2508.02249v4`, line 120): for any `Δ`-modular matrix
`A : Matrix (Fin m) (Fin n) ℤ` with $n \ge \Delta$, the symmetric convex body
$\mathcal{Q} = \{x \in \mathbb{R}^n : -\mathbf{1} \le A x \le \mathbf{1}\}$ contains a nonzero
integer point in `intPoints (Fin n)`. -/
theorem exists_nonzero_int_in_symmetric_body {m n Δ : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsDeltaModular Δ A) (hn : Δ ≤ n) :
    ∃ x ∈ {x : Fin n → ℝ |
      ∀ i : Fin m, -(1 : ℝ) ≤ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i ∧
        ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i ≤ 1},
      x ∈ intPoints (Fin n) ∧ x ≠ 0 := by
  obtain ⟨z, hz, hnorm⟩ := exists_short_vector_of_isDeltaModular hA hn
  refine ⟨fun j ↦ (z j : ℝ), ?_, intCast_mem_intPoints z, ?_⟩
  · intro i
    have heval : ((A.map (Int.cast : ℤ → ℝ)) *ᵥ (fun j ↦ (z j : ℝ))) i = ((A *ᵥ z) i : ℝ) := by
      simp [Matrix.mulVec, dotProduct]
    rw [heval]
    have hbd := intVecInfNorm_le_one_iff.mp (le_of_eq hnorm) i
    exact ⟨by exact_mod_cast hbd.1, by exact_mod_cast hbd.2⟩
  · intro h0
    apply hz
    ext j
    simpa using congrFun h0 j

/-- Concrete non-degenerate joint-hypothesis witness on a $3 \times 2$ integer matrix with
$\Delta = 2$ and $n = 2 \ge \Delta$, simultaneously witnessing `IsDeltaModular 2 A`,
`IsRowDeltaModular 2 Aᵀ`, existence of a Camion basis, existence of a vector in general position
for `deltaBasisSet 2 A`, existence of a nonzero integer vector `z` with `‖A *ᵥ z‖_∞ = 1`, and a
nonzero integer point in the associated symmetric convex body. -/
theorem nondegenerate_svp_witness :
    let A : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![2, 1], ![0, 1], ![1, 1]]
    IsDeltaModular 2 A ∧
      IsRowDeltaModular 2 Aᵀ ∧
      (∃ rB : Fin 2 → Fin 3, IsCamionBasis (A.map (Int.cast : ℤ → ℝ)) rB) ∧
      (∃ v : Fin 2 → ℝ,
        InGeneralPosition (A.map (Int.cast : ℤ → ℝ)) (deltaBasisSet 2 A) v) ∧
      (∃ z : Fin 2 → ℤ, z ≠ 0 ∧ intVecInfNorm (A *ᵥ z) = 1) ∧
      (∃ x ∈ {x : Fin 2 → ℝ |
        ∀ i : Fin 3, -(1 : ℝ) ≤ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i ∧
          ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i ≤ 1},
        x ∈ intPoints (Fin 2) ∧ x ≠ 0) := by
  intro A
  have hA_mod : IsDeltaModular 2 A := by
    rw [isDeltaModular_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [hasFullColRank_iff_mulVec_injective]
      intro z₁ z₂ hEq
      have h0 : 2 * z₁ 0 + z₁ 1 = 2 * z₂ 0 + z₂ 1 := by
        simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hEq 0
      have h1 : z₁ 1 = z₂ 1 := by
        simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hEq 1
      ext j
      fin_cases j
      · change z₁ 0 = z₂ 0
        omega
      · change z₁ 1 = z₂ 1
        exact h1
    · intro r
      rw [Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply, id_eq]
      have hbd : ∀ i j : Fin 3, (A i 0 * A j 1 - A i 1 * A j 0).natAbs ≤ 2 := by
        decide
      exact hbd (r 0) (r 1)
    · refine ⟨![0, 1], ?_⟩
      rw [Matrix.det_fin_two]
      decide
  have hA_row : IsRowDeltaModular 2 Aᵀ := by
    rw [isRowDeltaModular_iff, Matrix.transpose_transpose]
    exact hA_mod
  let Ar : Matrix (Fin 3) (Fin 2) ℝ := A.map (Int.cast : ℤ → ℝ)
  have hB_det_int : (A.submatrix (![0, 1] : Fin 2 → Fin 3) id).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    decide
  have hB_det : (Ar.submatrix (![0, 1] : Fin 2 → Fin 3) id).det ≠ 0 := by
    have hsub : Ar.submatrix (![0, 1] : Fin 2 → Fin 3) id =
        (A.submatrix (![0, 1] : Fin 2 → Fin 3) id).map (Int.castRingHom ℝ) := by
      ext i j
      rfl
    rw [hsub, show ((A.submatrix (![0, 1] : Fin 2 → Fin 3) id).map
        (Int.castRingHom ℝ)).det =
        ((A.submatrix (![0, 1] : Fin 2 → Fin 3) id).det : ℝ)
      from ((Int.castRingHom ℝ).map_det _).symm]
    exact Int.cast_ne_zero.mpr hB_det_int
  have hB_unit : IsUnit (Ar.submatrix (![0, 1] : Fin 2 → Fin 3) id) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hB_det)
  have hB_rank : (Ar.submatrix (![0, 1] : Fin 2 → Fin 3) id).rank = 2 := by
    simpa using Matrix.rank_of_isUnit _ hB_unit
  have hAr_rank : Ar.rank = 2 := by
    have hle := Matrix.rank_submatrix_le Ar ![0, 1] id
    rw [hB_rank] at hle
    exact le_antisymm (Matrix.rank_le_width Ar) hle
  have hcam : ∃ rB : Fin 2 → Fin 3, IsCamionBasis Ar rB :=
    exists_camionBasis_of_fullColRank hAr_rank
  have hgp : ∃ v : Fin 2 → ℝ, InGeneralPosition Ar (deltaBasisSet 2 A) v :=
    exists_inGeneralPosition Ar (deltaBasisSet_subset_fullRankBasisSet (A := A) (by decide))
  have hsv : ∃ z : Fin 2 → ℤ, z ≠ 0 ∧ intVecInfNorm (A *ᵥ z) = 1 :=
    exists_short_vector_of_isDeltaModular hA_mod le_rfl
  have hbody : ∃ x ∈ {x : Fin 2 → ℝ |
      ∀ i : Fin 3, -(1 : ℝ) ≤ (Ar *ᵥ x) i ∧ (Ar *ᵥ x) i ≤ 1},
      x ∈ intPoints (Fin 2) ∧ x ≠ 0 :=
    exists_nonzero_int_in_symmetric_body hA_mod le_rfl
  exact ⟨hA_mod, hA_row, hcam, hgp, hsv, hbody⟩

end Papers.arxiv_2508_02249
