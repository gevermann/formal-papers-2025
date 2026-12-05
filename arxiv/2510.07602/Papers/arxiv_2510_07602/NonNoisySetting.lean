module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkata Gandikota, Elena Grigorescu, Vatsal
   Jha, S. Venkitesh, "Noisy-Syndrome Decoding of Hypergraph Product Codes", arXiv:2510.07602,
   https://arxiv.org/abs/2510.07602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2510_07602.HGP

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Hamming
import TauCeti.InformationTheory.Coding.EuclideanDual
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Section 4.1: HGP Codes and Noisy-Syndrome Decoding in the Non-Noisy Setting

This module formalizes Section 4.1 of *Noisy-Syndrome Decoding of Hypergraph Product Codes*
(`arXiv:2510.07602`):
* `Claim 4.1`: for a linear code `C` in systematic parity-check form
  `H = [I | P]` over a characteristic-`2` field `F` with `k ≠ n / 2`, the off-diagonal symmetric
  matrix `H' = [[0, P], [Pᵀ, 0]]` defines a nontrivial code `ker(H')` of minimum distance at least
  `min d(C) d(C⊥)`.
* `Theorem 4.2`: the hypergraph product code `HGP(H', H')`
  has physical length `2 n²`, logical dimension `2 (n - 2 rank(P))² ≥ 2 (n - 2k)²`, and quantum
  distance at least `min d(C) d(C⊥)`. Given noiseless syndrome decoders `D_C` (radius `t_C`) and
  `D_{C⊥}` (radius `t_{C⊥}`), `hgpNonNoisyDecodeX` and `hgpNonNoisyDecodeZ` exactly recover
  `(x, y, ê)` from noisy syndromes whenever `wt(x) + wt(y) + wt(ê) ≤ min t_C t_{C⊥}`, using
  `2n` calls each to `D_C` and `D_{C⊥}`.

We also include a sharpness witness at `k = n / 2` (where `logicalDim = 0`) and a concrete
non-vacuity witness on the `[7, 4, 3]₂` Hamming code.
-/

public section

noncomputable section

open Matrix

namespace Papers.arxiv_2510_07602

/-! ### 1. Systematic parity-check matrices and `H' = [[0, P], [Pᵀ, 0]]` -/

section NonNoisyDefs

/-- Systematic parity-check matrix `H = [I_r | P]` for a linear code `C ⊆ F^{r ⊕ k}`. -/
def sysParityCheck {F r k : Type*} [Semiring F] [DecidableEq r] (P : Matrix r k F) :
    Matrix r (r ⊕ k) F :=
  Matrix.fromCols (1 : Matrix r r F) P

/-- Left-block entry evaluation for `sysParityCheck`. -/
theorem sysParityCheck_apply_inl {F r k : Type*} [Semiring F] [DecidableEq r]
    (P : Matrix r k F) (i i' : r) :
    sysParityCheck P i (.inl i') = if i = i' then 1 else 0 := by
  simp [sysParityCheck, Matrix.one_apply]

/-- Right-block entry evaluation for `sysParityCheck`. -/
theorem sysParityCheck_apply_inr {F r k : Type*} [Semiring F] [DecidableEq r]
    (P : Matrix r k F) (i : r) (j : k) :
    sysParityCheck P i (.inr j) = P i j := by
  simp [sysParityCheck]

/-- Systematic parity-check matrix `G = [Pᵀ | I_k]` for the Euclidean dual `C⊥` in
characteristic `2`. -/
def sysDualParityCheck {F r k : Type*} [Semiring F] [DecidableEq k] (P : Matrix r k F) :
    Matrix k (r ⊕ k) F :=
  Matrix.fromCols Pᵀ (1 : Matrix k k F)

/-- Left-block entry evaluation for `sysDualParityCheck`. -/
theorem sysDualParityCheck_apply_inl {F r k : Type*} [Semiring F] [DecidableEq k]
    (P : Matrix r k F) (j : k) (i : r) :
    sysDualParityCheck P j (.inl i) = P i j := by
  simp [sysDualParityCheck]

/-- Right-block entry evaluation for `sysDualParityCheck`. -/
theorem sysDualParityCheck_apply_inr {F r k : Type*} [Semiring F] [DecidableEq k]
    (P : Matrix r k F) (j j' : k) :
    sysDualParityCheck P j (.inr j') = if j = j' then 1 else 0 := by
  simp [sysDualParityCheck, Matrix.one_apply]

/-- The dimension of `ker([I_r | P])` over any field `F` is `|k|`. -/
theorem finrank_checkedBy_sysParityCheck {F r k : Type*} [Field F] [Fintype r] [Fintype k]
    [DecidableEq r] (P : Matrix r k F) :
    Module.finrank F (sysParityCheck P).checkedBy = Fintype.card k := by
  have hli : LinearIndependent F (sysParityCheck P).row := by
    rw [sysParityCheck]
    exact Matrix.linearIndependent_row_one_fromCols P
  have hgen : Module.finrank F (sysParityCheck P).generatedBy = Fintype.card r := by
    rw [Matrix.generatedBy_eq_span_rows, finrank_span_eq_card hli]
  have hdual := Submodule.finrank_add_finrank_euclideanDual (sysParityCheck P).generatedBy
  rw [← Matrix.checkedBy_eq_euclideanDual_generatedBy, Fintype.card_sum] at hdual
  omega

/-- The symmetric off-diagonal parity-check matrix `H' = [[0, P], [Pᵀ, 0]]` of Section 4.1. -/
def nonNoisyHPrime {F r k : Type*} [Zero F] (P : Matrix r k F) : Matrix (r ⊕ k) (r ⊕ k) F :=
  Matrix.fromBlocks 0 P Pᵀ 0

/-- `nonNoisyHPrime P` is symmetric. -/
theorem nonNoisyHPrime_transpose {F r k : Type*} [Zero F] (P : Matrix r k F) :
    (nonNoisyHPrime P)ᵀ = nonNoisyHPrime P := by
  simp [nonNoisyHPrime, Matrix.fromBlocks_transpose]

/-- Evaluation of `sysParityCheck P *ᵥ Sum.elim u v` equals `u + P *ᵥ v`. -/
theorem sysParityCheck_mulVec {F r k : Type*} [Semiring F] [Fintype r] [Fintype k]
    [DecidableEq r] (P : Matrix r k F) (u : r → F) (v : k → F) :
    sysParityCheck P *ᵥ Sum.elim u v = u + P *ᵥ v := by
  ext i
  simp [sysParityCheck, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- Evaluation of `sysDualParityCheck P *ᵥ Sum.elim u v` equals `Pᵀ *ᵥ u + v`. -/
theorem sysDualParityCheck_mulVec {F r k : Type*} [Semiring F] [Fintype r] [Fintype k]
    [DecidableEq k] (P : Matrix r k F) (u : r → F) (v : k → F) :
    sysDualParityCheck P *ᵥ Sum.elim u v = Pᵀ *ᵥ u + v := by
  ext j
  simp [sysDualParityCheck, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- Evaluation of `nonNoisyHPrime P *ᵥ Sum.elim u v` equals `Sum.elim (P *ᵥ v) (Pᵀ *ᵥ u)`. -/
theorem nonNoisyHPrime_mulVec {F r k : Type*} [Semiring F] [Fintype r] [Fintype k]
    (P : Matrix r k F) (u : r → F) (v : k → F) :
    nonNoisyHPrime P *ᵥ Sum.elim u v = Sum.elim (P *ᵥ v) (Pᵀ *ᵥ u) := by
  ext (i | j)
  · simp [nonNoisyHPrime, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · simp [nonNoisyHPrime, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- In characteristic `2`, `[I | P]` and `[Pᵀ | I]` have orthogonal row spaces. -/
theorem sysParityCheck_mul_sysDualParityCheck_transpose {F r k : Type*} [CommRing F] [CharP F 2]
    [Fintype r] [Fintype k] [DecidableEq r] [DecidableEq k] (P : Matrix r k F) :
    sysParityCheck P * (sysDualParityCheck P)ᵀ = 0 := by
  ext i j
  simp only [sysParityCheck, sysDualParityCheck, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.zero_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
    Matrix.one_apply]
  have h1 : ∑ x : r, (if i = x then (1 : F) else 0) * P x j = P i j := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ i) h
  have h2 : ∑ y : k, P i y * (if j = y then (1 : F) else 0) = P i j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [h1, h2, CharTwo.add_self_eq_zero]

/-- In characteristic `2`, `[Pᵀ | I]` generates `ker([I | P])`. -/
theorem generatedBy_sysDualParityCheck_eq_checkedBy {F r k : Type*} [Field F] [CharP F 2]
    [Fintype r] [Fintype k] [DecidableEq r] [DecidableEq k] (P : Matrix r k F) :
    (sysDualParityCheck P).generatedBy = (sysParityCheck P).checkedBy := by
  ext x
  rw [Matrix.mem_generatedBy_iff, Matrix.mem_checkedBy_iff]
  constructor
  · rintro ⟨a, rfl⟩
    have hmul : sysParityCheck P *ᵥ (a ᵥ* sysDualParityCheck P) =
        (sysParityCheck P * (sysDualParityCheck P)ᵀ) *ᵥ a := by
      rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
    rw [hmul, sysParityCheck_mul_sysDualParityCheck_transpose, Matrix.zero_mulVec]
  · intro hx
    refine ⟨fun j ↦ x (.inr j), ?_⟩
    rw [← Sum.elim_comp_inl_inr x, sysParityCheck_mulVec] at hx
    ext (i | j)
    · have hi := congrFun hx i
      simp only [Pi.add_apply, Pi.zero_apply] at hi
      have hxi : x (.inl i) = (P *ᵥ fun j ↦ x (.inr j)) i := CharTwo.add_eq_zero.mp hi
      simp only [Matrix.vecMul, dotProduct, sysDualParityCheck, Matrix.fromCols_apply_inl,
        Matrix.transpose_apply]
      rw [hxi, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    · simp [sysDualParityCheck, Matrix.vecMul, dotProduct, Matrix.one_apply]

/-- In characteristic `2`, `[Pᵀ | I]` is a parity-check matrix for the Euclidean dual of
`ker([I | P])`. -/
theorem checkedBy_sysDualParityCheck_eq_euclideanDual {F r k : Type*} [Field F] [CharP F 2]
    [Fintype r] [Fintype k] [DecidableEq r] [DecidableEq k] (P : Matrix r k F) :
    (sysDualParityCheck P).checkedBy = (sysParityCheck P).checkedBy.euclideanDual := by
  rw [Matrix.checkedBy_eq_euclideanDual_generatedBy, generatedBy_sysDualParityCheck_eq_checkedBy]

/-- Exact rank of `nonNoisyHPrime P`: equals `2 * P.rank`. -/
theorem rank_nonNoisyHPrime {F r k : Type*} [Field F] [Fintype r] [Fintype k]
    (P : Matrix r k F) :
    (nonNoisyHPrime P).rank = 2 * P.rank := by
  have hker : Module.finrank F (nonNoisyHPrime P).checkedBy =
      Module.finrank F Pᵀ.checkedBy + Module.finrank F P.checkedBy := by
    let e : (nonNoisyHPrime P).checkedBy ≃ₗ[F] Pᵀ.checkedBy × P.checkedBy :=
      { toFun := fun x ↦
          (⟨fun i ↦ x.1 (.inl i), by
              rw [Matrix.mem_checkedBy_iff]
              have hx := Matrix.mem_checkedBy_iff.mp x.2
              rw [← Sum.elim_comp_inl_inr x.1, nonNoisyHPrime_mulVec] at hx
              ext j; exact congrFun hx (.inr j)⟩,
           ⟨fun j ↦ x.1 (.inr j), by
              rw [Matrix.mem_checkedBy_iff]
              have hx := Matrix.mem_checkedBy_iff.mp x.2
              rw [← Sum.elim_comp_inl_inr x.1, nonNoisyHPrime_mulVec] at hx
              ext i; exact congrFun hx (.inl i)⟩)
        invFun := fun p ↦
          ⟨Sum.elim p.1.1 p.2.1, by
            rw [Matrix.mem_checkedBy_iff, nonNoisyHPrime_mulVec,
              Matrix.mem_checkedBy_iff.mp p.1.2, Matrix.mem_checkedBy_iff.mp p.2.2]
            ext (i | j) <;> rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ by ext (i | j) <;> rfl
        right_inv := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ by ext <;> rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_prod]
  have hrH := rank_add_finrank_checkedBy (nonNoisyHPrime P)
  have hrP := rank_add_finrank_checkedBy P
  have hrPt := rank_add_finrank_checkedBy_transpose P
  rw [Fintype.card_sum] at hrH
  omega

/-- Exact dimension of `ker(nonNoisyHPrime P)`: equals `|r| + |k| - 2 * P.rank`. -/
theorem finrank_checkedBy_nonNoisyHPrime {F r k : Type*} [Field F] [Fintype r] [Fintype k]
    (P : Matrix r k F) :
    Module.finrank F (nonNoisyHPrime P).checkedBy =
      Fintype.card r + Fintype.card k - 2 * P.rank := by
  have hrH := rank_add_finrank_checkedBy (nonNoisyHPrime P)
  rw [Fintype.card_sum, rank_nonNoisyHPrime] at hrH
  omega

/-- Lower bound `|r - k| ≤ dim(ker H')` on the dimension of `ker(nonNoisyHPrime P)`. -/
theorem abs_sub_le_finrank_checkedBy_nonNoisyHPrime {F r k : Type*} [Field F]
    [Fintype r] [Fintype k] (P : Matrix r k F) :
    |(Fintype.card r : ℤ) - (Fintype.card k : ℤ)| ≤
      (Module.finrank F (nonNoisyHPrime P).checkedBy : ℤ) := by
  have hrP := rank_add_finrank_checkedBy P
  have hrPt := rank_add_finrank_checkedBy_transpose P
  have hdim := finrank_checkedBy_nonNoisyHPrime P
  rw [hdim, abs_le]
  omega

/-- Whenever `|r| ≠ |k|` (equivalently `k ≠ n / 2`), `ker(nonNoisyHPrime P)` is nontrivial. -/
theorem checkedBy_nonNoisyHPrime_ne_bot {F r k : Type*} [Field F] [Fintype r] [Fintype k]
    (P : Matrix r k F) (hne : Fintype.card r ≠ Fintype.card k) :
    (nonNoisyHPrime P).checkedBy ≠ ⊥ := by
  have hpos : 0 < Module.finrank F (nonNoisyHPrime P).checkedBy := by
    have habs := abs_sub_le_finrank_checkedBy_nonNoisyHPrime P
    have hne_z : (Fintype.card r : ℤ) - (Fintype.card k : ℤ) ≠ 0 := by omega
    have hpos_z : 0 < |(Fintype.card r : ℤ) - (Fintype.card k : ℤ)| := abs_pos.mpr hne_z
    omega
  intro hbot
  rw [hbot, finrank_bot] at hpos
  omega

/-- Every nonzero vector `y` satisfies
`min d(C) d(C⊥) ≤ hammingNorm y + hammingNorm (nonNoisyHPrime P *ᵥ y)`,
where `C = ker([I | P])`. -/
theorem min_minDist_le_hammingNorm_add_nonNoisyHPrime_mulVec {F r k : Type*}
    [Field F] [CharP F 2] [DecidableEq F] [Fintype r] [Fintype k] [DecidableEq r]
    (P : Matrix r k F) {y : r ⊕ k → F} (hy : y ≠ 0) :
    min ((sysParityCheck P).checkedBy : Set (r ⊕ k → F)).hammingMinDist
        ((sysParityCheck P).checkedBy.euclideanDual : Set (r ⊕ k → F)).hammingMinDist ≤
      hammingNorm y + hammingNorm (nonNoisyHPrime P *ᵥ y) := by
  classical
  let y'' : r → F := fun i ↦ y (.inl i)
  let y' : k → F := fun j ↦ y (.inr j)
  have hy_eq : y = Sum.elim y'' y' := by ext (i | j) <;> rfl
  have hmul : nonNoisyHPrime P *ᵥ y = Sum.elim (P *ᵥ y') (Pᵀ *ᵥ y'') := by
    rw [hy_eq, nonNoisyHPrime_mulVec]
  rw [hmul, hy_eq, hammingNorm_sumElim, hammingNorm_sumElim]
  by_cases hy' : y' ≠ 0
  · let c : r ⊕ k → F := Sum.elim (P *ᵥ y') y'
    have hc_mem : c ∈ (sysParityCheck P).checkedBy := by
      rw [Matrix.mem_checkedBy_iff, sysParityCheck_mulVec]
      ext i; exact CharTwo.add_self_eq_zero ((P *ᵥ y') i)
    have hc_ne : c ≠ 0 := by
      intro h0
      exact hy' (funext fun j ↦ congrFun h0 (.inr j))
    have hd := Set.hammingMinDist_le (C := ((sysParityCheck P).checkedBy : Set (r ⊕ k → F)))
      hc_mem (sysParityCheck P).checkedBy.zero_mem hc_ne
    rw [hammingDist_zero_right, hammingNorm_sumElim] at hd
    exact (min_le_left _ _).trans (by omega)
  · push Not at hy'
    have hy'' : y'' ≠ 0 := by
      intro h0
      exact hy (by rw [hy_eq, h0, hy']; ext (i | j) <;> rfl)
    let c : r ⊕ k → F := Sum.elim y'' (Pᵀ *ᵥ y'')
    have hc_mem : c ∈ (sysParityCheck P).checkedBy.euclideanDual := by
      rw [← checkedBy_sysDualParityCheck_eq_euclideanDual, Matrix.mem_checkedBy_iff,
        sysDualParityCheck_mulVec]
      ext j; exact CharTwo.add_self_eq_zero ((Pᵀ *ᵥ y'') j)
    have hc_ne : c ≠ 0 := by
      intro h0
      exact hy'' (funext fun i ↦ congrFun h0 (.inl i))
    have hd := Set.hammingMinDist_le
      (C := ((sysParityCheck P).checkedBy.euclideanDual : Set (r ⊕ k → F)))
      hc_mem (sysParityCheck P).checkedBy.euclideanDual.zero_mem hc_ne
    rw [hammingDist_zero_right, hammingNorm_sumElim] at hd
    exact (min_le_right _ _).trans (by omega)

/-- **Claim 4.1**: if `C = ker([I | P])` over a characteristic-`2`
field `F` has `k ≠ n / 2` (i.e. `|r| ≠ |k|`), then the code `ker(H')` for
`H' = [[0, P], [Pᵀ, 0]]` is nontrivial and has minimum distance at least `min d(C) d(C⊥)`. -/
theorem claim_4_1_distance_lem {F r k : Type*} [Field F] [CharP F 2] [DecidableEq F]
    [Fintype r] [Fintype k] [DecidableEq r]
    (P : Matrix r k F) (hne : Fintype.card r ≠ Fintype.card k) :
    (nonNoisyHPrime P).checkedBy ≠ ⊥ ∧
      min ((sysParityCheck P).checkedBy : Set (r ⊕ k → F)).hammingMinDist
          ((sysParityCheck P).checkedBy.euclideanDual : Set (r ⊕ k → F)).hammingMinDist ≤
        ((nonNoisyHPrime P).checkedBy : Set (r ⊕ k → F)).hammingMinDist := by
  classical
  have hbot := checkedBy_nonNoisyHPrime_ne_bot P hne
  refine ⟨hbot, ?_⟩
  have hNontriv : ((nonNoisyHPrime P).checkedBy : Set (r ⊕ k → F)).Nontrivial := by
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    exact ⟨c, hc, 0, (nonNoisyHPrime P).checkedBy.zero_mem, hc0⟩
  rw [Set.le_hammingMinDist_iff hNontriv]
  intro x hx y hy hxy
  have hnorm : hammingDist x y = hammingNorm (x - y) := by
    simp [hammingDist, hammingNorm, sub_eq_zero]
  rw [hnorm]
  have hsub : x - y ∈ (nonNoisyHPrime P).checkedBy :=
    (nonNoisyHPrime P).checkedBy.sub_mem hx hy
  have hmul0 : nonNoisyHPrime P *ᵥ (x - y) = 0 := Matrix.mem_checkedBy_iff.mp hsub
  have hbd := min_minDist_le_hammingNorm_add_nonNoisyHPrime_mulVec P (sub_ne_zero.mpr hxy)
  rw [hmul0, hammingNorm_zero, add_zero] at hbd
  exact hbd

end NonNoisyDefs

/-! ### 2. Theorem 4.2: HGP parameters and exact noisy-syndrome decoder -/

section NonNoisyDecoder

/-- **Theorem 4.2 (Parameters)**: for `C = ker([I | P])` with `|r| ≠ |k|`, the HGP code
`Q = HGP(H', H')` has length `2(|r| + |k|)²`, logical dimension
`2(|r| + |k| - 2 rank P)² ≥ 2(|r| - |k|)²`, and quantum minimum distance at least
`min d(C) d(C⊥)`. -/
theorem thm_main_formal_nonnoisy_params {F r k : Type*} [Field F] [CharP F 2] [DecidableEq F]
    [Fintype r] [Fintype k] [DecidableEq r] [DecidableEq k] (P : Matrix r k F)
    (hne : Fintype.card r ≠ Fintype.card k) :
    let Q := hgpCSS (nonNoisyHPrime P) (nonNoisyHPrime P)
    Fintype.card (((r ⊕ k) × (r ⊕ k)) ⊕ ((r ⊕ k) × (r ⊕ k))) =
        2 * (Fintype.card r + Fintype.card k) ^ 2 ∧
      Q.logicalDim = 2 * (Fintype.card r + Fintype.card k - 2 * P.rank) ^ 2 ∧
      2 * ((Fintype.card r : ℤ) - (Fintype.card k : ℤ)) ^ 2 ≤ (Q.logicalDim : ℤ) ∧
      min ((sysParityCheck P).checkedBy : Set (r ⊕ k → F)).hammingMinDist
          ((sysParityCheck P).checkedBy.euclideanDual : Set (r ⊕ k → F)).hammingMinDist ≤
        Q.minDistance := by
  have hsym := nonNoisyHPrime_transpose P
  have hclm := claim_4_1_distance_lem P hne
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hgpCSS_length, Fintype.card_sum]
    ring
  · rw [hgpCSS_logicalDim_self_symm (nonNoisyHPrime P) hsym, finrank_checkedBy_nonNoisyHPrime]
  · rw [hgpCSS_logicalDim_self_symm (nonNoisyHPrime P) hsym]
    have habs := abs_sub_le_finrank_checkedBy_nonNoisyHPrime P
    have hsq : ((Fintype.card r : ℤ) - (Fintype.card k : ℤ)) ^ 2 ≤
        (Module.finrank F (nonNoisyHPrime P).checkedBy : ℤ) ^ 2 := by
      rw [← sq_abs ((Fintype.card r : ℤ) - (Fintype.card k : ℤ))]
      nlinarith [abs_nonneg ((Fintype.card r : ℤ) - (Fintype.card k : ℤ))]
    push_cast
    linarith
  · rw [hgpCSS_minDistance_self_symm (nonNoisyHPrime P) hsym hclm.1]
    exact hclm.2

/-- 1D noisy-syndrome decoder for `H' = [[0, P], [Pᵀ, 0]]` built from noiseless syndrome decoders
`D_C` for `C = ker([I | P])` and `D_Cdual` for `C⊥ = ker([Pᵀ | I])`.
Makes `1` call to `D_C` and `1` call to `D_Cdual`. -/
def nonNoisyHPrimeDecode {F r k : Type*}
    (D_C : (r → F) → (r ⊕ k → F)) (D_Cdual : (k → F) → (r ⊕ k → F))
    (s : r ⊕ k → F) : (r ⊕ k → F) × (r ⊕ k → F) :=
  let z₁ := D_C (fun i ↦ s (.inl i))
  let z₂ := D_Cdual (fun j ↦ s (.inr j))
  (Sum.elim (fun i ↦ z₂ (.inl i)) (fun j ↦ z₁ (.inr j)),
   Sum.elim (fun i ↦ z₁ (.inl i)) (fun j ↦ z₂ (.inr j)))

/-- Exact correctness of `nonNoisyHPrimeDecode`: recovers `(y, E)` exactly from `H' *ᵥ y + E`
whenever `hammingNorm y + hammingNorm E ≤ min t_C t_Cdual`. -/
theorem nonNoisyHPrimeDecode_correct {F r k : Type*} [Field F] [DecidableEq F]
    [Fintype r] [Fintype k] [DecidableEq r] [DecidableEq k] (P : Matrix r k F)
    {t_C t_Cdual : ℕ} {D_C : (r → F) → (r ⊕ k → F)} {D_Cdual : (k → F) → (r ⊕ k → F)}
    (hC : IsSyndromeDecoder (sysParityCheck P) t_C D_C)
    (hCd : IsSyndromeDecoder (sysDualParityCheck P) t_Cdual D_Cdual) :
    IsExactNoisySyndromeDecoder (nonNoisyHPrime P) (min t_C t_Cdual)
      (nonNoisyHPrimeDecode D_C D_Cdual) := by
  intro y E hwt
  let y'' : r → F := fun i ↦ y (.inl i)
  let y' : k → F := fun j ↦ y (.inr j)
  let E' : r → F := fun i ↦ E (.inl i)
  let E'' : k → F := fun j ↦ E (.inr j)
  have hy_eq : y = Sum.elim y'' y' := by ext (i | j) <;> rfl
  have hE_eq : E = Sum.elim E' E'' := by ext (i | j) <;> rfl
  have hs : nonNoisyHPrime P *ᵥ y + E =
      Sum.elim (sysParityCheck P *ᵥ Sum.elim E' y')
        (sysDualParityCheck P *ᵥ Sum.elim y'' E'') := by
    rw [hy_eq, hE_eq, nonNoisyHPrime_mulVec, sysParityCheck_mulVec, sysDualParityCheck_mulVec]
    ext (i | j)
    · simp [add_comm]
    · simp
  have hwt1 : hammingNorm (Sum.elim E' y') ≤ t_C := by
    rw [hy_eq, hE_eq, hammingNorm_sumElim, hammingNorm_sumElim] at hwt
    rw [hammingNorm_sumElim]
    omega
  have hwt2 : hammingNorm (Sum.elim y'' E'') ≤ t_Cdual := by
    rw [hy_eq, hE_eq, hammingNorm_sumElim, hammingNorm_sumElim] at hwt
    rw [hammingNorm_sumElim]
    omega
  have hz1 : D_C (fun i ↦ (nonNoisyHPrime P *ᵥ y + E) (.inl i)) = Sum.elim E' y' := by
    have hfun : (fun i ↦ (nonNoisyHPrime P *ᵥ y + E) (.inl i)) =
        sysParityCheck P *ᵥ Sum.elim E' y' := by
      ext i; rw [hs]; rfl
    rw [hfun]
    exact hC _ hwt1
  have hz2 : D_Cdual (fun j ↦ (nonNoisyHPrime P *ᵥ y + E) (.inr j)) = Sum.elim y'' E'' := by
    have hfun : (fun j ↦ (nonNoisyHPrime P *ᵥ y + E) (.inr j)) =
        sysDualParityCheck P *ᵥ Sum.elim y'' E'' := by
      ext j; rw [hs]; rfl
    rw [hfun]
    exact hCd _ hwt2
  simp only [nonNoisyHPrimeDecode, hz1, hz2]
  ext (i | j) <;> rfl

/-- Two-pass noisy-syndrome decoder for the `X`-check matrix `hgpHX H' H'` of `HGP(H', H')`
in Section 4.1. Runs `nonNoisyHPrimeDecode` on each of the `n = |r| + |k|` rows (Pass 1) and then
on each of the `n` columns (Pass 2), making `2n` calls each to `D_C` and `D_Cdual`. -/
def hgpNonNoisyDecodeX {F r k : Type*}
    (D_C : (r → F) → (r ⊕ k → F)) (D_Cdual : (k → F) → (r ⊕ k → F))
    (s_obs : (r ⊕ k) × (r ⊕ k) → F) :
    ((r ⊕ k) × (r ⊕ k) → F) × ((r ⊕ k) × (r ⊕ k) → F) × ((r ⊕ k) × (r ⊕ k) → F) :=
  let S : Matrix (r ⊕ k) (r ⊕ k) F := toMat s_obs
  let Y : Matrix (r ⊕ k) (r ⊕ k) F :=
    Matrix.of fun i j ↦ (nonNoisyHPrimeDecode D_C D_Cdual (S.row i)).1 j
  let E : Matrix (r ⊕ k) (r ⊕ k) F :=
    Matrix.of fun i j ↦ (nonNoisyHPrimeDecode D_C D_Cdual (S.row i)).2 j
  let X : Matrix (r ⊕ k) (r ⊕ k) F :=
    Matrix.of fun i j ↦ (nonNoisyHPrimeDecode D_C D_Cdual (E.col j)).1 i
  let Ehat : Matrix (r ⊕ k) (r ⊕ k) F :=
    Matrix.of fun i j ↦ (nonNoisyHPrimeDecode D_C D_Cdual (E.col j)).2 i
  (ofMat X, ofMat Y, ofMat Ehat)

/-- **Theorem 4.2 (`\label{thm:main-formal-nonnoisy}`, `X`-syndrome decoder)**:
for `H' = [[0, P], [Pᵀ, 0]]`, given noiseless syndrome decoders `D_C` (radius `t_C`) for
`C = ker([I | P])` and `D_Cdual` (radius `t_Cdual`) for `C⊥ = ker([Pᵀ | I])`,
`hgpNonNoisyDecodeX` recovers `(x, y, ê)` **exactly** from the noisy syndrome
`s_obs = hgpHX H' H' *ᵥ Sum.elim x y + ê` whenever
`hammingNorm x + hammingNorm y + hammingNorm ê ≤ min t_C t_Cdual`. -/
theorem thm_main_formal_nonnoisy_decodeX {F r k : Type*} [Field F] [DecidableEq F]
    [Fintype r] [Fintype k] [DecidableEq r] [DecidableEq k] (P : Matrix r k F)
    {t_C t_Cdual : ℕ} {D_C : (r → F) → (r ⊕ k → F)} {D_Cdual : (k → F) → (r ⊕ k → F)}
    (hC : IsSyndromeDecoder (sysParityCheck P) t_C D_C)
    (hCd : IsSyndromeDecoder (sysDualParityCheck P) t_Cdual D_Cdual)
    (x y ehat : (r ⊕ k) × (r ⊕ k) → F)
    (hwt : hammingNorm x + hammingNorm y + hammingNorm ehat ≤ min t_C t_Cdual) :
    hgpNonNoisyDecodeX D_C D_Cdual
        (hgpHX (nonNoisyHPrime P) (nonNoisyHPrime P) *ᵥ Sum.elim x y + ehat) =
      (x, y, ehat) := by
  have h1d := nonNoisyHPrimeDecode_correct P hC hCd
  have hsym := nonNoisyHPrime_transpose P
  let H' := nonNoisyHPrime P
  let X := toMat x
  let Y := toMat y
  let Ehat := toMat ehat
  let E := H' * X + Ehat
  let S := toMat (hgpHX H' H' *ᵥ Sum.elim x y + ehat)
  have hS_eq : S = H' * X + Y * H' + Ehat := by
    simp only [S, toMat_add]
    have hxy := toMat_hgpHX_mulVec H' H' X Y
    rw [ofMat_toMat, ofMat_toMat] at hxy
    rw [hxy]
  have hpass1 : ∀ i : r ⊕ k,
      nonNoisyHPrimeDecode D_C D_Cdual (S.row i) = (Y.row i, E.row i) := by
    intro i
    have hrow : S.row i = H' *ᵥ Y.row i + E.row i := by
      ext j
      rw [hS_eq]
      have hYH : (Y * H') i j = ∑ l, H' j l * Y i l := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hsym_lj : H' l j = H' j l := congrFun (congrFun hsym j) l
        rw [hsym_lj, mul_comm]
      simp only [Matrix.row_apply, Matrix.add_apply, E, Pi.add_apply, Matrix.mulVec, dotProduct]
      rw [hYH]
      ring
    rw [hrow]
    apply h1d (Y.row i) (E.row i)
    have hwtY : hammingNorm (Y.row i) ≤ hammingNorm y := by
      simpa [Y] using hammingNorm_row_le_ofMat Y i
    have hwtE : hammingNorm (E.row i) ≤ hammingNorm x + hammingNorm ehat := by
      have htri := TauCeti.hammingNorm_add_le ((H' * X).row i) (Ehat.row i)
      have hrowE : E.row i = (H' * X).row i + Ehat.row i := by ext j; rfl
      have hHX : hammingNorm ((H' * X).row i) ≤ hammingNorm x := by
        simpa [X] using hammingNorm_row_mul_le H' X i
      have hEh : hammingNorm (Ehat.row i) ≤ hammingNorm ehat := by
        simpa [Ehat] using hammingNorm_row_le_ofMat Ehat i
      rw [hrowE]
      omega
    omega
  have hpass2 : ∀ j : r ⊕ k,
      nonNoisyHPrimeDecode D_C D_Cdual (E.col j) = (X.col j, Ehat.col j) := by
    intro j
    have hcol : E.col j = H' *ᵥ X.col j + Ehat.col j := by
      ext i
      simp [E, Matrix.col_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [hcol]
    apply h1d (X.col j) (Ehat.col j)
    have hwtX : hammingNorm (X.col j) ≤ hammingNorm x := by
      simpa [X] using hammingNorm_col_le_ofMat X j
    have hwtEh : hammingNorm (Ehat.col j) ≤ hammingNorm ehat := by
      simpa [Ehat] using hammingNorm_col_le_ofMat Ehat j
    omega
  have hE_rec : (Matrix.of fun i j ↦ (nonNoisyHPrimeDecode D_C D_Cdual (S.row i)).2 j) = E := by
    ext i j; simp [hpass1]
  have hY_rec : (Matrix.of fun i j ↦ (nonNoisyHPrimeDecode D_C D_Cdual (S.row i)).1 j) = Y := by
    ext i j; simp [hpass1]
  dsimp only [hgpNonNoisyDecodeX]
  change (ofMat (Matrix.of fun i j ↦ (nonNoisyHPrimeDecode D_C D_Cdual
      ((Matrix.of fun i j ↦ (nonNoisyHPrimeDecode D_C D_Cdual (S.row i)).2 j).col j)).1 i),
    ofMat (Matrix.of fun i j ↦ (nonNoisyHPrimeDecode D_C D_Cdual (S.row i)).1 j),
    ofMat (Matrix.of fun i j ↦ (nonNoisyHPrimeDecode D_C D_Cdual
      ((Matrix.of fun i j ↦ (nonNoisyHPrimeDecode D_C D_Cdual (S.row i)).2 j).col j)).2 i)) =
    (x, y, ehat)
  rw [hE_rec, hY_rec]
  have hX_rec : (Matrix.of fun i j ↦ (nonNoisyHPrimeDecode D_C D_Cdual (E.col j)).1 i) = X := by
    ext i j; simp [hpass2]
  have hEh_rec : (Matrix.of fun i j ↦ (nonNoisyHPrimeDecode D_C D_Cdual (E.col j)).2 i) =
      Ehat := by
    ext i j; simp [hpass2]
  rw [hX_rec, hEh_rec]
  simp [X, Y, Ehat]

/-- Two-pass noisy-syndrome decoder for the `Z`-check matrix `hgpHZ H' H'` of `HGP(H', H')`
in Section 4.1 (symmetric to `hgpNonNoisyDecodeX`, swapping the two qubit blocks). -/
def hgpNonNoisyDecodeZ {F r k : Type*}
    (D_C : (r → F) → (r ⊕ k → F)) (D_Cdual : (k → F) → (r ⊕ k → F))
    (s_obs : (r ⊕ k) × (r ⊕ k) → F) :
    ((r ⊕ k) × (r ⊕ k) → F) × ((r ⊕ k) × (r ⊕ k) → F) × ((r ⊕ k) × (r ⊕ k) → F) :=
  let (y, x, ehat) := hgpNonNoisyDecodeX D_C D_Cdual s_obs
  (x, y, ehat)

/-- **Theorem 4.2 (`\label{thm:main-formal-nonnoisy}`, `Z`-syndrome decoder)**:
`hgpNonNoisyDecodeZ` recovers `(x, y, ê)` **exactly** from the noisy `Z`-syndrome
`s_obs = hgpHZ H' H' *ᵥ Sum.elim x y + ê` whenever
`hammingNorm x + hammingNorm y + hammingNorm ê ≤ min t_C t_Cdual`. -/
theorem thm_main_formal_nonnoisy_decodeZ {F r k : Type*} [Field F] [DecidableEq F]
    [Fintype r] [Fintype k] [DecidableEq r] [DecidableEq k] (P : Matrix r k F)
    {t_C t_Cdual : ℕ} {D_C : (r → F) → (r ⊕ k → F)} {D_Cdual : (k → F) → (r ⊕ k → F)}
    (hC : IsSyndromeDecoder (sysParityCheck P) t_C D_C)
    (hCd : IsSyndromeDecoder (sysDualParityCheck P) t_Cdual D_Cdual)
    (x y ehat : (r ⊕ k) × (r ⊕ k) → F)
    (hwt : hammingNorm x + hammingNorm y + hammingNorm ehat ≤ min t_C t_Cdual) :
    hgpNonNoisyDecodeZ D_C D_Cdual
        (hgpHZ (nonNoisyHPrime P) (nonNoisyHPrime P) *ᵥ Sum.elim x y + ehat) =
      (x, y, ehat) := by
  have hsym := nonNoisyHPrime_transpose P
  have hswap : hgpHZ (nonNoisyHPrime P) (nonNoisyHPrime P) *ᵥ Sum.elim x y =
      hgpHX (nonNoisyHPrime P) (nonNoisyHPrime P) *ᵥ Sum.elim y x := by
    apply (toMatLinearEquiv F (r ⊕ k) (r ⊕ k)).injective
    simp only [toMatLinearEquiv_apply]
    have h1 := toMat_hgpHZ_mulVec (nonNoisyHPrime P) (nonNoisyHPrime P) (toMat x) (toMat y)
    have h2 := toMat_hgpHX_mulVec (nonNoisyHPrime P) (nonNoisyHPrime P) (toMat y) (toMat x)
    rw [ofMat_toMat, ofMat_toMat] at h1 h2
    rw [h1, h2, hsym, add_comm]
  rw [hswap]
  have hrec := thm_main_formal_nonnoisy_decodeX P hC hCd y x ehat (by omega)
  simp [hgpNonNoisyDecodeZ, hrec]

end NonNoisyDecoder

/-! ### 3. Sharpness witness at `k = n / 2` and concrete `[7, 4, 3]₂` Hamming witness -/

section NonNoisyWitnesses

/-- Sharpness witness for Claim 4.1 and Theorem 4.2: when `k = n / 2` (`|r| = |k| = 1`) and
`P = I₁` over `ZMod 2`, the code `C = ker([1 | 1])` has parameters `[2, 1, 2]₂` with `C⊥ = C`,
yet `H' = [[0, 1], [1, 0]]` is invertible so `HGP(H', H')` has logical dimension `0`. -/
theorem sharpness_nonNoisyHPrime_half_rate_logicalDim_zero :
    (hgpCSS (nonNoisyHPrime (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)))
      (nonNoisyHPrime (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)))).logicalDim = 0 := by
  rw [hgpCSS_logicalDim_self_symm _ (nonNoisyHPrime_transpose _),
    finrank_checkedBy_nonNoisyHPrime]
  have hrk : (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)).rank = 1 := by
    rw [Matrix.rank_one, Fintype.card_fin]
  simp [hrk]

/-- Parity submatrix `Q` of the systematic `[7, 4, 3]₂` Hamming code `[I₃ | Q]`. -/
def hamming743P : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 0
    | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 1
    | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 1
    | _, _ => 0

/-- The `[7, 4, 3]₂` Hamming code `ker([I₃ | hamming743P])` has minimum distance at least `3`. -/
theorem hamming743P_checkedBy_minDist_ge_three :
    3 ≤ ((sysParityCheck hamming743P).checkedBy :
      Set (Fin 3 ⊕ Fin 4 → ZMod 2)).hammingMinDist := by
  have hne_bot : ((sysParityCheck hamming743P).checkedBy :
      Set (Fin 3 ⊕ Fin 4 → ZMod 2)).Nontrivial := by
    refine ⟨Sum.elim (hamming743P *ᵥ Pi.single 0 1) (Pi.single 0 1), ?_, 0,
      Submodule.zero_mem _, ?_⟩
    · rw [SetLike.mem_coe, Matrix.mem_checkedBy_iff, sysParityCheck_mulVec]
      ext i; exact CharTwo.add_self_eq_zero _
    · intro h0
      have := congrFun h0 (.inr 0)
      simp at this
  rw [Set.le_hammingMinDist_iff hne_bot]
  intro x hx y hy hxy
  have hnorm : hammingDist x y = hammingNorm (x - y) := by
    simp [hammingDist, hammingNorm, sub_eq_zero]
  rw [hnorm]
  have hmem : x - y ∈ (sysParityCheck hamming743P).checkedBy :=
    (sysParityCheck hamming743P).checkedBy.sub_mem hx hy
  have hne0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hcheck : ∀ i : Fin 3, (sysParityCheck hamming743P *ᵥ (x - y)) i = 0 :=
    fun i ↦ congrFun (Matrix.mem_checkedBy_iff.mp hmem) i
  set v := x - y
  have h0 := hcheck 0; have h1 := hcheck 1; have h2 := hcheck 2
  simp only [sysParityCheck, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
    Fin.sum_univ_four, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.one_apply,
    hamming743P, Matrix.of_apply] at h0 h1 h2
  have hx0 : v (.inl 0) = v (.inr 0) + v (.inr 1) + v (.inr 2) := by
    have : v (.inl 0) + (v (.inr 0) + v (.inr 1) + v (.inr 2)) = 0 := by
      simpa [add_assoc] using h0
    exact CharTwo.add_eq_zero.mp this
  have hx1 : v (.inl 1) = v (.inr 0) + v (.inr 1) + v (.inr 3) := by
    have : v (.inl 1) + (v (.inr 0) + v (.inr 1) + v (.inr 3)) = 0 := by
      simpa [add_assoc] using h1
    exact CharTwo.add_eq_zero.mp this
  have hx2 : v (.inl 2) = v (.inr 0) + v (.inr 2) + v (.inr 3) := by
    have : v (.inl 2) + (v (.inr 0) + v (.inr 2) + v (.inr 3)) = 0 := by
      simpa [add_assoc] using h2
    exact CharTwo.add_eq_zero.mp this
  have hy_ne : v (.inr 0) ≠ 0 ∨ v (.inr 1) ≠ 0 ∨ v (.inr 2) ≠ 0 ∨ v (.inr 3) ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨b0, b1, b2, b3⟩ := hall
    apply hne0
    ext (i | j)
    · fin_cases i <;> simp [hx0, hx1, hx2, b0, b1, b2, b3]
    · fin_cases j <;> simp [b0, b1, b2, b3]
  have hfin : hammingNorm v =
      (if v (.inl 0) ≠ 0 then 1 else 0) + (if v (.inl 1) ≠ 0 then 1 else 0) +
      (if v (.inl 2) ≠ 0 then 1 else 0) + (if v (.inr 0) ≠ 0 then 1 else 0) +
      (if v (.inr 1) ≠ 0 then 1 else 0) + (if v (.inr 2) ≠ 0 then 1 else 0) +
      (if v (.inr 3) ≠ 0 then 1 else 0) := by
    simp [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Fin.sum_univ_three,
      Fin.sum_univ_four, add_assoc]
  rw [hfin, hx0, hx1, hx2]
  generalize v (.inr 0) = y0 at hy_ne ⊢
  generalize v (.inr 1) = y1 at hy_ne ⊢
  generalize v (.inr 2) = y2 at hy_ne ⊢
  generalize v (.inr 3) = y3 at hy_ne ⊢
  fin_cases y0 <;> fin_cases y1 <;> fin_cases y2 <;> fin_cases y3 <;>
    first | decide | (exfalso; rcases hy_ne with h | h | h | h <;> exact h rfl)

/-- Concrete non-vacuity witness for Claim 4.1 and Theorem 4.2 on the `[7, 4, 3]₂` Hamming code:
`HGP(H', H')` has `98` physical qubits, logical dimension `≥ 2`, and quantum minimum distance
at least `3`. -/
theorem witness_nonNoisyHGP_hamming743 :
    let Q := hgpCSS (nonNoisyHPrime hamming743P) (nonNoisyHPrime hamming743P)
    Fintype.card (((Fin 3 ⊕ Fin 4) × (Fin 3 ⊕ Fin 4)) ⊕
        ((Fin 3 ⊕ Fin 4) × (Fin 3 ⊕ Fin 4))) = 98 ∧
      2 ≤ Q.logicalDim ∧
      3 ≤ Q.minDistance := by
  have hne : Fintype.card (Fin 3) ≠ Fintype.card (Fin 4) := by decide
  obtain ⟨hlen, _, hdim_z, hdist⟩ := thm_main_formal_nonnoisy_params hamming743P hne
  have hC_dist : 3 ≤ ((sysParityCheck hamming743P).checkedBy :
      Set (Fin 3 ⊕ Fin 4 → ZMod 2)).hammingMinDist :=
    hamming743P_checkedBy_minDist_ge_three
  have hCd_dist : 3 ≤ ((sysParityCheck hamming743P).checkedBy.euclideanDual :
      Set (Fin 3 ⊕ Fin 4 → ZMod 2)).hammingMinDist := by
    rw [← checkedBy_sysDualParityCheck_eq_euclideanDual]
    have hne_bot : ((sysDualParityCheck hamming743P).checkedBy :
        Set (Fin 3 ⊕ Fin 4 → ZMod 2)).Nontrivial := by
      refine ⟨Sum.elim (Pi.single 0 1) (hamming743Pᵀ *ᵥ Pi.single 0 1), ?_, 0,
        Submodule.zero_mem _, ?_⟩
      · rw [SetLike.mem_coe, Matrix.mem_checkedBy_iff, sysDualParityCheck_mulVec]
        ext j; exact CharTwo.add_self_eq_zero _
      · intro h0
        have := congrFun h0 (.inl 0)
        simp at this
    rw [Set.le_hammingMinDist_iff hne_bot]
    intro x hx y hy hxy
    have hnorm : hammingDist x y = hammingNorm (x - y) := by
      simp [hammingDist, hammingNorm, sub_eq_zero]
    rw [hnorm]
    have hmem : x - y ∈ (sysDualParityCheck hamming743P).checkedBy :=
      (sysDualParityCheck hamming743P).checkedBy.sub_mem hx hy
    have hne0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hcheck : ∀ j : Fin 4, (sysDualParityCheck hamming743P *ᵥ (x - y)) j = 0 :=
      fun j ↦ congrFun (Matrix.mem_checkedBy_iff.mp hmem) j
    set v := x - y
    have h0 := hcheck 0; have h1 := hcheck 1; have h2 := hcheck 2; have h3 := hcheck 3
    simp only [sysDualParityCheck, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_three, Fin.sum_univ_four, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      Matrix.one_apply, Matrix.transpose_apply, hamming743P, Matrix.of_apply] at h0 h1 h2 h3
    have hy0 : v (.inr 0) = v (.inl 0) + v (.inl 1) + v (.inl 2) := by
      have : (v (.inl 0) + v (.inl 1) + v (.inl 2)) + v (.inr 0) = 0 := by
        simpa [add_assoc] using h0
      exact (CharTwo.add_eq_zero.mp this).symm
    have hy1 : v (.inr 1) = v (.inl 0) + v (.inl 1) := by
      have : (v (.inl 0) + v (.inl 1)) + v (.inr 1) = 0 := by simpa [add_assoc] using h1
      exact (CharTwo.add_eq_zero.mp this).symm
    have hy2 : v (.inr 2) = v (.inl 0) + v (.inl 2) := by
      have : (v (.inl 0) + v (.inl 2)) + v (.inr 2) = 0 := by simpa [add_assoc] using h2
      exact (CharTwo.add_eq_zero.mp this).symm
    have hy3 : v (.inr 3) = v (.inl 1) + v (.inl 2) := by
      have : (v (.inl 1) + v (.inl 2)) + v (.inr 3) = 0 := by simpa [add_assoc] using h3
      exact (CharTwo.add_eq_zero.mp this).symm
    have hx_ne : v (.inl 0) ≠ 0 ∨ v (.inl 1) ≠ 0 ∨ v (.inl 2) ≠ 0 := by
      by_contra hall
      push Not at hall
      obtain ⟨a0, a1, a2⟩ := hall
      apply hne0
      ext (i | j)
      · fin_cases i <;> simp [a0, a1, a2]
      · fin_cases j <;> simp [hy0, hy1, hy2, hy3, a0, a1, a2]
    have hfin : hammingNorm v =
        (if v (.inl 0) ≠ 0 then 1 else 0) + (if v (.inl 1) ≠ 0 then 1 else 0) +
        (if v (.inl 2) ≠ 0 then 1 else 0) + (if v (.inr 0) ≠ 0 then 1 else 0) +
        (if v (.inr 1) ≠ 0 then 1 else 0) + (if v (.inr 2) ≠ 0 then 1 else 0) +
        (if v (.inr 3) ≠ 0 then 1 else 0) := by
      simp [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Fin.sum_univ_three,
        Fin.sum_univ_four, add_assoc]
    rw [hfin, hy0, hy1, hy2, hy3]
    generalize v (.inl 0) = x0 at hx_ne ⊢
    generalize v (.inl 1) = x1 at hx_ne ⊢
    generalize v (.inl 2) = x2 at hx_ne ⊢
    fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;>
      first | decide | (exfalso; rcases hx_ne with h | h | h <;> exact h rfl)
  have h2 : 2 ≤ (hgpCSS (nonNoisyHPrime hamming743P) (nonNoisyHPrime hamming743P)).logicalDim := by
    simp only [Fintype.card_fin] at hdim_z
    omega
  refine ⟨by rw [hlen]; decide, h2, (le_min hC_dist hCd_dist).trans hdist⟩

end NonNoisyWitnesses

end Papers.arxiv_2510_07602

end
