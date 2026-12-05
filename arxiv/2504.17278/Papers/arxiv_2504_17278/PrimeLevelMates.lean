module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Raza, Obaid Ullah Ahmad, Mudassir
   Shabbir, Xenofon Koutsoukos, Waseem Abbas, "An upper bound on generalized cospectral mates of
   oriented graphs using skew-walk matrices", arXiv:2504.17278,
   https://arxiv.org/abs/2504.17278, DOI: https://doi.org/10.1016/j.laa.2026.06.009. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17278.Defs
public import Papers.arxiv_2504_17278.RationalOrthogonal
public import Papers.arxiv_2504_17278.WalkParitySNF
public import PaperLib.LinearAlgebra.Matrix.SNFInterlacing.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Algebra.Squarefree
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Prime-Level Analysis and Equal-Level Isomorphism of Mates in `ℱ_n`

This module formalizes the prime-level structure lemmas in Section `\label{section:proof}` of
Raza, Ahmad, Shabbir, Koutsoukos, and Abbas (*An upper bound on generalized cospectral mates of
oriented graphs using skew-walk matrices*, `arXiv:2504.17278`, `root.tex:505-670`):

* `inFamilyF_of_mem_gammaSet`, `lemma_level_dn_fin`, `lemma_level_dn`: invariance of `ℱ_n` and
  `d_n(W(D))` under transformations in `Γ(D)`, and divisibility of `d_n(W(D))` and `|b|` by
  `level Q`.
* `odd_prime_of_dvd_level`, `two_le_of_prime_dvd_level`, `rank_finSkewWalkMatrix_zmod_prime`,
  `finrank_ker_transpose_finSkewWalkMatrix_zmod_prime`,
  `col_mem_ker_transpose_finSkewWalkMatrix_zmod_prime`, `lemma_rank`: for every prime `p ∣ ℓ(Q)`,
  `Q̄ = d_n(W) Q` satisfies `Q̄ᵀ Q̄ ≡ 0 (mod p²)` and `rank_p(Q̄) = 1`.
* `corollary_linear_basis`: any two `Q₁, Q₂ ∈ Γ(D)` whose levels share a prime factor `p` have
  scaled integral forms `d_n(W) Q₁` and `d_n(W) Q₂` spanning the same 1-dimensional subspace over
  `ZMod p`.
* `lemma_uv`, `lemma_uv_of_not_linearIndependent`: quadratic inner-product congruence modulo `p²`
  for linearly dependent nonzero integer vectors modulo an odd prime `p`.
* `lemma_p_out_fin`, `lemma_p_out`, `lemma_common_factor_out`: any common prime (or nontrivial
  composite) divisor of `ℓ(Q₁)` and `ℓ(Q₂)` does not divide `ℓ(Q₁ᵀ Q₂)`.
* `lemma_isomorphic`, `iso_of_mem_gammaSet_eq_level`: if `Q₁, Q₂ ∈ Γ(D)` have equal level, then
  `Q₂ = Q₁ P` for a permutation matrix `P`, and their target oriented graphs are isomorphic.

## Source correspondence

Corresponds to `root.tex` (`arXiv:2504.17278`), lines 505–670:
* `\label{lemma:level-dn}` -> `inFamilyF_of_mem_gammaSet`, `lemma_level_dn_fin`, `lemma_level_dn`
* `\label{lemma:rank}` -> `lemma_rank`
* `\label{corollary:linear-basis}` -> `corollary_linear_basis`
* `\label{lemma:uv}` -> `lemma_uv`, `lemma_uv_of_not_linearIndependent`
* `\label{lemma:p-out}` -> `lemma_p_out_fin`, `lemma_p_out`, `lemma_common_factor_out`
* `\label{lemma:isomorphic}` -> `lemma_isomorphic`, `iso_of_mem_gammaSet_eq_level`

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_17278

open Matrix

/-! ### 1. Invariance of `ℱ_n` and Divisibility by `d_n(W)` (`lemma:level-dn`) -/

section LevelDivisibilityLastInvFactor

private lemma reindex_mul_rat {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (A B : Matrix V V ℚ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (e.symm.sum_comp fun k ↦ A (e.symm i) k * B k (e.symm j)).symm

private lemma reindex_mem_gammaSet {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (e : V ≃ Fin (Fintype.card V)) {Q : Matrix V V ℚ} (hQ : Q ∈ gammaSet D) :
    let D' : Digraph (Fin (Fintype.card V)) := ⟨fun i j ↦ D.Adj (e.symm i) (e.symm j)⟩
    Matrix.reindex e e Q ∈ gammaSet D' := by
  intro D'
  let φ : D.Iso D' := ⟨e, fun {_ _} ↦ by simp [D', e.symm_apply_apply]⟩
  rcases (mem_gammaSet_iff).mp hQ with ⟨hO, heQ, C, hC, hS⟩
  refine (mem_gammaSet_iff).mpr ⟨?_, ?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff,
      show (Matrix.reindex e e Q)ᵀ = Matrix.reindex e e Qᵀ from rfl,
      ← reindex_mul_rat e Q Qᵀ, (Matrix.mem_orthogonalGroup_iff (A := Q)).mp hO]
    ext i j
    simp [Matrix.one_apply, e.symm.apply_eq_iff_eq]
  · ext i
    rw [show allOnesVec (Fin (Fintype.card V)) ℚ i = allOnesVec V ℚ (e.symm i) by
        simp [allOnesVec_apply], ← congrFun heQ (e.symm i)]
    simpa [Matrix.mulVec, dotProduct, allOnesVec_apply] using
      e.symm.sum_comp fun k ↦ Q (e.symm i) k * 1
  · let C' : Digraph (Fin (Fintype.card V)) := ⟨fun i j ↦ C.Adj (e.symm i) (e.symm j)⟩
    let ψ : C.Iso C' := ⟨e, fun {_ _} ↦ by simp [C', e.symm_apply_apply]⟩
    refine ⟨C', ψ.isOriented_iff.mp hC, ?_⟩
    rw [← skewAdjMatrix_reindex ℚ φ, ← skewAdjMatrix_reindex ℚ ψ, ← hS, reindex_mul_rat,
      reindex_mul_rat]
    rfl

private lemma level_reindex_eq {V W : Type*} [Finite V] [Finite W] (e : V ≃ W)
    (Q : Matrix V V ℚ) :
    level (Matrix.reindex e e Q) = level Q := by
  have heqv (m : ℕ) :
      IsIntegralMatrix ((m : ℚ) • Matrix.reindex e e Q) ↔ IsIntegralMatrix ((m : ℚ) • Q) := by
    simp only [isIntegralMatrix_def, Matrix.smul_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    exact ⟨fun h i j ↦ by simpa using h (e i) (e j), fun h i j ↦ h (e.symm i) (e.symm j)⟩
  exact Nat.dvd_antisymm
    ((level_dvd_iff _ _).mpr ((heqv _).mpr (isIntegralMatrix_level_smul Q)))
    ((level_dvd_iff _ _).mpr ((heqv _).mp (isIntegralMatrix_level_smul _)))

private lemma det_skewWalkMatrix_submatrix_of_conj {V : Type*} [Fintype V] [DecidableEq V]
    {D C : Digraph V} (e : V ≃ Fin (Fintype.card V)) {Q : Matrix V V ℚ}
    (hO : Q ∈ Matrix.orthogonalGroup V ℚ)
    (hS : Qᵀ * skewAdjMatrix ℚ D * Q = skewAdjMatrix ℚ C)
    (he : Q *ᵥ allOnesVec V ℚ = allOnesVec V ℚ) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ((skewWalkMatrix ℤ C).submatrix e.symm id).det =
        s * ((skewWalkMatrix ℤ D).submatrix e.symm id).det := by
  have hWC : skewWalkMatrix ℚ C = Qᵀ * skewWalkMatrix ℚ D :=
    skewWalkMatrix_eq_transpose_mul hO hS he
  have hsub : (skewWalkMatrix ℚ C).submatrix e.symm id =
      Matrix.reindex e e Qᵀ * (skewWalkMatrix ℚ D).submatrix e.symm id := by
    ext i j
    rw [Matrix.submatrix_apply, id_eq, hWC, Matrix.mul_apply, Matrix.mul_apply]
    exact (e.symm.sum_comp fun k ↦ Qᵀ (e.symm i) k * skewWalkMatrix ℚ D k j).symm
  have hdetQ : (Matrix.reindex e e Qᵀ).det = 1 ∨ (Matrix.reindex e e Qᵀ).det = -1 := by
    rw [Matrix.det_reindex_self, Matrix.det_transpose]
    exact TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hO
  have hcast (E : Digraph V) :
      ((skewWalkMatrix ℚ E).submatrix e.symm id).det =
        (((skewWalkMatrix ℤ E).submatrix e.symm id).det : ℚ) := by
    rw [← skewWalkMatrix_map (Int.castRingHom ℚ), Matrix.submatrix_map,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  have hdet_eq := congrArg Matrix.det hsub
  rw [Matrix.det_mul, hcast C, hcast D] at hdet_eq
  rcases hdetQ with h1 | h1
  · rw [h1, one_mul] at hdet_eq
    exact ⟨1, Or.inl rfl, by simpa using Int.cast_injective (α := ℚ) hdet_eq⟩
  · rw [h1] at hdet_eq
    refine ⟨-1, Or.inr rfl, Int.cast_injective (α := ℚ) ?_⟩
    simpa using hdet_eq

/-- If `D ∈ ℱ_n` and `Q ∈ Γ(D)` transforms `S(D)` to `S(C)` for an oriented graph `C`, then
`C ∈ ℱ_n` (part of `\label{lemma:level-dn}`). -/
theorem inFamilyF_of_mem_gammaSet {V : Type*} [Fintype V] [DecidableEq V] {D C : Digraph V}
    (hD : InFamilyF D) {Q : Matrix V V ℚ} (hQ : Q ∈ gammaSet D)
    (hC : C.IsOriented) (hS : Qᵀ * skewAdjMatrix ℚ D * Q = skewAdjMatrix ℚ C) :
    InFamilyF C := by
  obtain ⟨e⟩ := Fintype.truncEquivFin V
  rcases (inFamilyF_iff_of_equiv D e).mp hD with ⟨_, b, hdetD, hodd, hsq⟩
  obtain ⟨s, hs, hdetC⟩ := det_skewWalkMatrix_submatrix_of_conj e
    (mem_orthogonalGroup_of_mem_gammaSet hQ) hS (mulVec_allOnes_of_mem_gammaSet hQ)
  rw [inFamilyF_iff_of_equiv C e]
  refine ⟨hC, s * b, ?_, ?_, ?_⟩
  · rw [hdetC, hdetD]; ring
  · rcases hs with rfl | rfl <;> simp [hodd]
  · rcases hs with rfl | rfl
    · simpa using hsq
    · simpa using hsq.neg

/-- On `Fin n`, if `D ∈ ℱ_n` with `det W(D) = 2^(n/2) * b`, `Q ∈ Γ(D)`, and `Qᵀ S(D) Q = S(C)`
for oriented `C`, then `C ∈ ℱ_n`, `d_n(W(D)) = d_n(W(C))`, `level Q` divides both `d_n(W(D))`
and `d_n(W(C))`, and `level Q ∣ b.natAbs`. -/
theorem lemma_level_dn_fin {n : ℕ} {D C : Digraph (Fin n)} (hD : InFamilyF D)
    {Q : Matrix (Fin n) (Fin n) ℚ} (hQ : Q ∈ gammaSet D)
    (hC : C.IsOriented) (hS : Qᵀ * skewAdjMatrix ℚ D * Q = skewAdjMatrix ℚ C)
    {b : ℤ} (hdet : (finSkewWalkMatrix ℤ D).det = (2 : ℤ) ^ (n / 2) * b) :
    InFamilyF C ∧
      (finSkewWalkMatrix ℤ D).invFactor (n - 1) = (finSkewWalkMatrix ℤ C).invFactor (n - 1) ∧
      (level Q : ℤ) ∣ (finSkewWalkMatrix ℤ D).invFactor (n - 1) ∧
      (level Q : ℤ) ∣ (finSkewWalkMatrix ℤ C).invFactor (n - 1) ∧
      level Q ∣ b.natAbs := by
  have hCF : InFamilyF C := inFamilyF_of_mem_gammaSet hD hQ hC hS
  have hO := mem_orthogonalGroup_of_mem_gammaSet hQ
  have heQ := mulVec_allOnes_of_mem_gammaSet hQ
  have hWD_det : (finSkewWalkMatrix ℤ D).det ≠ 0 :=
    (isControllable_fin_iff_det_int_ne_zero D).mp hD.isControllable
  have hQTW : Qᵀ * (finSkewWalkMatrix ℤ D).map (Int.castRingHom ℚ) =
      (finSkewWalkMatrix ℤ C).map (Int.castRingHom ℚ) := by
    rw [finSkewWalkMatrix_map, finSkewWalkMatrix_map]
    exact (finSkewWalkMatrix_eq_transpose_mul hO hS heQ).symm
  have hdvdD : (level Q : ℤ) ∣ (finSkewWalkMatrix ℤ D).invFactor (n - 1) := by
    simpa [level_transpose] using lemma_dnq_left hWD_det hQTW
  have hdet_eq : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (finSkewWalkMatrix ℤ C).det = (2 : ℤ) ^ (n / 2) * (s * b) := by
    have hq : (finSkewWalkMatrix ℚ C).det = Qᵀ.det * (finSkewWalkMatrix ℚ D).det := by
      rw [finSkewWalkMatrix_eq_transpose_mul hO hS heQ, Matrix.det_mul]
    have hcast (E : Digraph (Fin n)) :
        (finSkewWalkMatrix ℚ E).det = ((finSkewWalkMatrix ℤ E).det : ℚ) := by
      rw [← finSkewWalkMatrix_map (Int.castRingHom ℚ), ← RingHom.mapMatrix_apply,
        ← RingHom.map_det]
      rfl
    rw [hcast C, hcast D, Matrix.det_transpose] at hq
    rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hO with h1 | h1
    · rw [h1, one_mul] at hq
      have hCdet : (finSkewWalkMatrix ℤ C).det = (finSkewWalkMatrix ℤ D).det :=
        Int.cast_injective (α := ℚ) hq
      exact ⟨1, Or.inl rfl, by rw [hCdet, hdet, one_mul]⟩
    · rw [h1] at hq
      have hCdet : (finSkewWalkMatrix ℤ C).det = -(finSkewWalkMatrix ℤ D).det :=
        Int.cast_injective (α := ℚ) (by simpa using hq)
      exact ⟨-1, Or.inr rfl, by rw [hCdet, hdet]; ring⟩
  obtain ⟨s, hs, hdetC⟩ := hdet_eq
  have hsb_abs : (s * b).natAbs = b.natAbs := by rcases hs with rfl | rfl <;> simp
  have hinv_eq :
      (finSkewWalkMatrix ℤ D).invFactor (n - 1) = (finSkewWalkMatrix ℤ C).invFactor (n - 1) := by
    rw [invFactor_finSkewWalkMatrix_eq hD hdet, invFactor_finSkewWalkMatrix_eq hCF hdetC, hsb_abs]
  have hdvd_b : level Q ∣ b.natAbs := by
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · interval_cases n
      · have hlev1 : level Q = 1 :=
          (level_eq_one_iff_isIntegralMatrix Q).mpr ((isIntegralMatrix_def Q).mpr fun i ↦ i.elim0)
        rw [hlev1]; exact one_dvd _
      · have hQ1 : Q = 1 := by
          ext i j; fin_cases i; fin_cases j
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_one] using congrFun heQ 0
        rw [hQ1, level_one]; exact one_dvd _
    · rw [invFactor_last_eq_two_mul_natAbs hn2 hD hdet] at hdvdD
      have hnat : level Q ∣ 2 * b.natAbs := Int.natCast_dvd_natCast.mp (by exact_mod_cast hdvdD)
      have hcop : Nat.Coprime (level Q) 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
          (fun h2 ↦ (Nat.not_even_iff_odd.mpr (lemma_2_out hD hQ)) (even_iff_two_dvd.mpr h2))).symm
      exact hcop.dvd_of_dvd_mul_left hnat
  exact ⟨hCF, hinv_eq, hdvdD, hinv_eq ▸ hdvdD, hdvd_b⟩

/-- General finite-vertex-type version of `\label{lemma:level-dn}` with vertex ordering `e`. -/
theorem lemma_level_dn {V : Type*} [Fintype V] [DecidableEq V] {D C : Digraph V}
    (hD : InFamilyF D) {Q : Matrix V V ℚ} (hQ : Q ∈ gammaSet D)
    (hC : C.IsOriented) (hS : Qᵀ * skewAdjMatrix ℚ D * Q = skewAdjMatrix ℚ C)
    (e : V ≃ Fin (Fintype.card V)) {b : ℤ}
    (hdet : ((skewWalkMatrix ℤ D).submatrix e.symm id).det =
      (2 : ℤ) ^ (Fintype.card V / 2) * b) :
    InFamilyF C ∧
      ((skewWalkMatrix ℤ D).submatrix e.symm id).invFactor (Fintype.card V - 1) =
        ((skewWalkMatrix ℤ C).submatrix e.symm id).invFactor (Fintype.card V - 1) ∧
      (level Q : ℤ) ∣
        ((skewWalkMatrix ℤ D).submatrix e.symm id).invFactor (Fintype.card V - 1) ∧
      (level Q : ℤ) ∣
        ((skewWalkMatrix ℤ C).submatrix e.symm id).invFactor (Fintype.card V - 1) ∧
      level Q ∣ b.natAbs := by
  let n := Fintype.card V
  let D' : Digraph (Fin n) := ⟨fun i j ↦ D.Adj (e.symm i) (e.symm j)⟩
  let C' : Digraph (Fin n) := ⟨fun i j ↦ C.Adj (e.symm i) (e.symm j)⟩
  let φD : D.Iso D' := ⟨e, fun {_ _} ↦ by simp [D', e.symm_apply_apply]⟩
  let φC : C.Iso C' := ⟨e, fun {_ _} ↦ by simp [C', e.symm_apply_apply]⟩
  let Q' : Matrix (Fin n) (Fin n) ℚ := Matrix.reindex e e Q
  have hD' : InFamilyF D' := (Iso.inFamilyF_iff φD).mp hD
  have hQ' : Q' ∈ gammaSet D' := reindex_mem_gammaSet e hQ
  have hC' : C'.IsOriented := φC.isOriented_iff.mp hC
  have hS' : Q'ᵀ * skewAdjMatrix ℚ D' * Q' = skewAdjMatrix ℚ C' := by
    rw [← skewAdjMatrix_reindex ℚ φD, ← skewAdjMatrix_reindex ℚ φC, ← hS, reindex_mul_rat,
      reindex_mul_rat]
    rfl
  have hW_eq (E : Digraph V) (E' : Digraph (Fin n)) (ψ : E.Iso E') (hψ : ψ.toEquiv = e) :
      finSkewWalkMatrix ℤ E' = (skewWalkMatrix ℤ E).submatrix e.symm id := by
    ext i j
    have h1 := congrFun (congrFun (skewWalkMatrix_iso ℤ ψ) i) (finCongr (Fintype.card_fin n).symm j)
    have hsymm : ψ.symm i = e.symm i := by
      have : ψ.toEquiv.symm = e.symm := congrArg Equiv.symm hψ
      exact congrFun (congrArg DFunLike.coe this) i
    simpa [finSkewWalkMatrix_apply, skewWalkMatrix_apply, hsymm] using h1.symm
  have hWD' : finSkewWalkMatrix ℤ D' = (skewWalkMatrix ℤ D).submatrix e.symm id :=
    hW_eq D D' φD rfl
  have hWC' : finSkewWalkMatrix ℤ C' = (skewWalkMatrix ℤ C).submatrix e.symm id :=
    hW_eq C C' φC rfl
  have hdet' : (finSkewWalkMatrix ℤ D').det = (2 : ℤ) ^ (n / 2) * b := by rw [hWD']; exact hdet
  obtain ⟨_, hinv, hdvdD, hdvdC, hdb⟩ := lemma_level_dn_fin hD' hQ' hC' hS' hdet'
  rw [hWD', hWC'] at hinv
  rw [hWD', level_reindex_eq] at hdvdD
  rw [hWC', level_reindex_eq] at hdvdC
  rw [level_reindex_eq] at hdb
  exact ⟨inFamilyF_of_mem_gammaSet hD hQ hC hS, hinv, hdvdD, hdvdC, hdb⟩

end LevelDivisibilityLastInvFactor

/-! ### 2. Modular Rank Modulo Odd Prime Divisors of `level Q` (`lemma:rank`) -/

section ModularRankPrime

/-- Any prime divisor `p` of `level Q` for `D ∈ ℱ_n` and `Q ∈ Γ(D)` is odd (`p ≠ 2`). -/
theorem odd_prime_of_dvd_level {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : InFamilyF D) {Q : Matrix V V ℚ} (hQ : Q ∈ gammaSet D)
    {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ level Q) : p ≠ 2 := by
  intro hp2
  subst hp2
  exact (Nat.not_even_iff_odd.mpr (lemma_2_out hD hQ)) (even_iff_two_dvd.mpr hp_dvd)

/-- Existence of a prime divisor of `level Q` forces `2 ≤ n`. -/
theorem two_le_of_prime_dvd_level {n : ℕ} {D : Digraph (Fin n)}
    {Q : Matrix (Fin n) (Fin n) ℚ} (hQ : Q ∈ gammaSet D)
    {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ level Q) : 2 ≤ n := by
  by_contra hlt
  have hlev1 : level Q = 1 := by
    interval_cases n
    · exact (level_eq_one_iff_isIntegralMatrix Q).mpr ((isIntegralMatrix_def Q).mpr fun i ↦ i.elim0)
    · have hQ1 : Q = 1 := by
        have he := mulVec_allOnes_of_mem_gammaSet hQ
        ext i j; fin_cases i; fin_cases j
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_one] using congrFun he 0
      rw [hQ1, level_one]
  rw [hlev1] at hp_dvd
  exact hp.ne_one (Nat.dvd_one.mp hp_dvd)

/-- For `D ∈ ℱ_n`, `Q ∈ Γ(D)`, and prime `p ∣ level Q`, `(W(D) mod p).rank = n - 1`. -/
theorem rank_finSkewWalkMatrix_zmod_prime {n : ℕ} {D : Digraph (Fin n)} (hD : InFamilyF D)
    {Q : Matrix (Fin n) (Fin n) ℚ} (hQ : Q ∈ gammaSet D)
    {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ level Q) :
    ((finSkewWalkMatrix ℤ D).map (Int.castRingHom (ZMod p))).rank = n - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p ≠ 2 := odd_prime_of_dvd_level hD hQ hp hp_dvd
  have hn2 : 2 ≤ n := two_le_of_prime_dvd_level hQ hp hp_dvd
  obtain ⟨b, _, _, hdet, hd_eq⟩ := invFactor_last_odd_squarefree hn2 hD
  rcases (mem_gammaSet_iff).mp hQ with ⟨_, _, C, hC, hS⟩
  obtain ⟨_, _, hlev_dvd, _, _⟩ := lemma_level_dn_fin hD hQ hC hS hdet
  have hp_dvd_last : (p : ℤ) ∣ (finSkewWalkMatrix ℤ D).invFactor (n - 1) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hp_dvd) hlev_dvd
  have hle : ((finSkewWalkMatrix ℤ D).map (Int.castRingHom (ZMod p))).rank ≤ n - 1 :=
    (Matrix.prime_dvd_invFactor_iff_rank_zmod_le (finSkewWalkMatrix ℤ D) p (n - 1)).mp hp_dvd_last
  have hnot_dvd_prev : ¬ (p : ℤ) ∣ (finSkewWalkMatrix ℤ D).invFactor (n - 2) := by
    rw [invFactor_finSkewWalkMatrix_eq hD hdet (n - 2)]
    have h1 : ¬ n ≤ n - 2 := by omega
    have h2 : n - 2 + 1 < n := by omega
    simp only [h1, ↓reduceIte, h2]
    split_ifs
    · intro hd
      exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (by simpa using hd)))
    · intro hd
      have h2' : p ∣ 2 := Int.natCast_dvd_natCast.mp (by simpa using hd)
      rcases (Nat.dvd_prime Nat.prime_two).mp h2' with h | h
      · exact hp.ne_one h
      · exact hp_odd h
  have hlt : n - 2 < ((finSkewWalkMatrix ℤ D).map (Int.castRingHom (ZMod p))).rank :=
    (Matrix.not_prime_dvd_invFactor_iff_lt_rank_zmod (finSkewWalkMatrix ℤ D) p (n - 2)).mp
      hnot_dvd_prev
  omega

/-- For `D ∈ ℱ_n`, `Q ∈ Γ(D)`, and prime `p ∣ level Q`, the nullspace of `W(D)ᵀ` over `ZMod p`
is one-dimensional. -/
theorem finrank_ker_transpose_finSkewWalkMatrix_zmod_prime {n : ℕ} {D : Digraph (Fin n)}
    (hD : InFamilyF D) {Q : Matrix (Fin n) (Fin n) ℚ} (hQ : Q ∈ gammaSet D)
    {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ level Q) :
    Module.finrank (ZMod p)
      (LinearMap.ker ((finSkewWalkMatrix ℤ D)ᵀ.map (Int.castRingHom (ZMod p))).mulVecLin) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn2 : 2 ≤ n := two_le_of_prime_dvd_level hQ hp hp_dvd
  have hrn :=
    LinearMap.finrank_range_add_finrank_ker
      ((finSkewWalkMatrix ℤ D)ᵀ.map (Int.castRingHom (ZMod p))).mulVecLin
  change ((finSkewWalkMatrix ℤ D)ᵀ.map (Int.castRingHom (ZMod p))).rank + _ =
    Module.finrank (ZMod p) (Fin n → ZMod p) at hrn
  have hrankT : ((finSkewWalkMatrix ℤ D)ᵀ.map (Int.castRingHom (ZMod p))).rank = n - 1 := by
    rw [Matrix.transpose_map, Matrix.rank_transpose,
      rank_finSkewWalkMatrix_zmod_prime hD hQ hp hp_dvd]
  rw [hrankT, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  omega

/-- Every column of `Q̄ mod p` lies in `ker (W(D)ᵀ mod p)` when `Q̄ = d_n(W(D)) • Q`. -/
theorem col_mem_ker_transpose_finSkewWalkMatrix_zmod_prime {n : ℕ} {D : Digraph (Fin n)}
    (hD : InFamilyF D) {Q : Matrix (Fin n) (Fin n) ℚ} (hQ : Q ∈ gammaSet D)
    {p : ℕ} (hp_dvd : p ∣ level Q)
    {Qbarℤ : Matrix (Fin n) (Fin n) ℤ}
    (hQbar : Qbarℤ.map (Int.castRingHom ℚ) = ((finSkewWalkMatrix ℤ D).invFactor (n - 1) : ℚ) • Q)
    (j : Fin n) :
    (fun i ↦ (Qbarℤ.map (Int.castRingHom (ZMod p))) i j) ∈
      LinearMap.ker ((finSkewWalkMatrix ℤ D)ᵀ.map (Int.castRingHom (ZMod p))).mulVecLin := by
  set d : ℤ := (finSkewWalkMatrix ℤ D).invFactor (n - 1)
  set φp : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  rcases (inFamilyF_fin_iff D).mp hD with ⟨_, b, hdet, _, _⟩
  rcases (mem_gammaSet_iff).mp hQ with ⟨hO, heQ, C, hC, hS⟩
  obtain ⟨_, _, hlev_dvd, _, _⟩ := lemma_level_dn_fin hD hQ hC hS hdet
  have hp_dvd_d : (p : ℤ) ∣ d := dvd_trans (Int.natCast_dvd_natCast.mpr hp_dvd) hlev_dvd
  have hW_rel : (finSkewWalkMatrix ℤ D)ᵀ * Qbarℤ = d • (finSkewWalkMatrix ℤ C)ᵀ := by
    refine Matrix.map_injective (f := Int.castRingHom ℚ) (Int.cast_injective (α := ℚ)) ?_
    have hWQ := congrArg Matrix.transpose (finSkewWalkMatrix_eq_transpose_mul hO hS heQ)
    rw [Matrix.transpose_mul, Matrix.transpose_transpose] at hWQ
    dsimp only
    rw [Matrix.map_mul, Matrix.transpose_map, finSkewWalkMatrix_map, hQbar, Matrix.mul_smul,
      ← hWQ, ← finSkewWalkMatrix_map (Int.castRingHom ℚ) C]
    ext a c
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.transpose_apply,
      map_mul, eq_intCast]
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  ext k
  rw [Pi.zero_apply, Matrix.mulVec]
  have hd0 : φp d = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr hp_dvd_d
  have hsum : ((finSkewWalkMatrix ℤ D)ᵀ.map φp) k ⬝ᵥ (fun i ↦ (Qbarℤ.map φp) i j) =
      φp (((finSkewWalkMatrix ℤ D)ᵀ * Qbarℤ) k j) := by
    simp [dotProduct, Matrix.mul_apply]
  rw [hsum, hW_rel, Matrix.smul_apply, smul_eq_mul, map_mul, hd0, zero_mul]

/-- **Rank lemma (`lemma:rank`, `root.tex:535-558`)**: for `D ∈ ℱ_n`, `Q ∈ Γ(D)`, any prime
`p ∣ level Q` (necessarily odd), and integral matrix `Q̄ = d_n(W(D)) • Q`:
(i) `p²` divides every entry of `Q̄ᵀ * Q̄`;
(ii) `rank_p(Q̄) = 1`. -/
theorem lemma_rank {n : ℕ} {D : Digraph (Fin n)} (hD : InFamilyF D)
    {Q : Matrix (Fin n) (Fin n) ℚ} (hQ : Q ∈ gammaSet D)
    {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ level Q)
    {Qbarℤ : Matrix (Fin n) (Fin n) ℤ}
    (hQbar : Qbarℤ.map (Int.castRingHom ℚ) = ((finSkewWalkMatrix ℤ D).invFactor (n - 1) : ℚ) • Q) :
    (∀ i j, (p : ℤ) ^ 2 ∣ (Qbarℤᵀ * Qbarℤ) i j) ∧
      (Qbarℤ.map (Int.castRingHom (ZMod p))).rank = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p ≠ 2 := odd_prime_of_dvd_level hD hQ hp hp_dvd
  have hn2 : 2 ≤ n := two_le_of_prime_dvd_level hQ hp hp_dvd
  obtain ⟨b, _, hsq_b, hdet, hd_eq⟩ := invFactor_last_odd_squarefree hn2 hD
  set d : ℤ := (finSkewWalkMatrix ℤ D).invFactor (n - 1)
  set φp : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  rcases (mem_gammaSet_iff).mp hQ with ⟨hO, _, C, hC, hS⟩
  obtain ⟨_, _, hlev_dvd, _, _⟩ := lemma_level_dn_fin hD hQ hC hS hdet
  have hp_dvd_d : (p : ℤ) ∣ d := dvd_trans (Int.natCast_dvd_natCast.mpr hp_dvd) hlev_dvd
  have hQbarT_mul : Qbarℤᵀ * Qbarℤ = (d ^ 2) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    refine Matrix.map_injective (f := Int.castRingHom ℚ) (Int.cast_injective (α := ℚ)) ?_
    dsimp only
    rw [Matrix.map_mul, Matrix.transpose_map, hQbar, Matrix.transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, (Matrix.mem_orthogonalGroup_iff' (A := Q)).mp hO, smul_smul]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, sq]
  refine ⟨fun i j ↦ ?_, ?_⟩
  · rw [hQbarT_mul, Matrix.smul_apply, smul_eq_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hp_dvd_d 2) _
  · have hrange_le : LinearMap.range (Qbarℤ.map φp).mulVecLin ≤
        LinearMap.ker ((finSkewWalkMatrix ℤ D)ᵀ.map φp).mulVecLin := by
      rintro _ ⟨x, rfl⟩
      rw [Matrix.mulVecLin_apply,
        show (Qbarℤ.map φp) *ᵥ x = ∑ j : Fin n, x j • (fun i ↦ (Qbarℤ.map φp) i j) by
          ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (col_mem_ker_transpose_finSkewWalkMatrix_zmod_prime hD hQ hp_dvd hQbar j)
    have hrank_le : (Qbarℤ.map φp).rank ≤ 1 := by
      have hmono := Submodule.finrank_mono hrange_le
      rw [finrank_ker_transpose_finSkewWalkMatrix_zmod_prime hD hQ hp hp_dvd] at hmono
      exact hmono
    have hrank_ne_zero : (Qbarℤ.map φp).rank ≠ 0 := by
      intro h0
      have hQbar_zero : Qbarℤ.map φp = 0 := by
        have hbot : LinearMap.range (Qbarℤ.map φp).mulVecLin = ⊥ :=
          Submodule.finrank_eq_zero.mp h0
        ext i j
        have hcol : (Qbarℤ.map φp) *ᵥ Pi.single j (1 : ZMod p) = 0 := by
          have hmem : (Qbarℤ.map φp) *ᵥ Pi.single j (1 : ZMod p) ∈
              LinearMap.range (Qbarℤ.map φp).mulVecLin := ⟨Pi.single j 1, rfl⟩
          rw [hbot, Submodule.mem_bot] at hmem
          exact hmem
        have hi := congrFun hcol i
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
      have hdvd_all : ∀ i j, (p : ℤ) ∣ Qbarℤ i j := fun i j ↦
        (ZMod.intCast_zmod_eq_zero_iff_dvd (Qbarℤ i j) p).mp
          (by simpa [Matrix.map_apply] using congrFun (congrFun hQbar_zero i) j)
      have hd_nonneg : 0 ≤ d := Matrix.invFactor_nonneg _ _
      have hQbar' : (d.natAbs : ℚ) • Q = Qbarℤ.map (Int.castRingHom ℚ) := by
        rw [hQbar, show (d.natAbs : ℚ) = (d : ℚ) by
          rw [← Int.cast_natCast d.natAbs, Int.natAbs_of_nonneg hd_nonneg]]
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      obtain ⟨hp_dabs, hlev_div⟩ := lemma_level_mod hO hp.pos hQbar' hdvd_all
      have hp_div : p ∣ d.natAbs / p := dvd_trans hp_dvd hlev_div
      have hp2_dabs : p ^ 2 ∣ d.natAbs := by
        rw [sq, ← Nat.mul_div_cancel' hp_dabs]
        exact mul_dvd_mul_left p hp_div
      have hdabs_eq : d.natAbs = 2 * b.natAbs := by
        have : d = ((2 * b.natAbs : ℕ) : ℤ) := by rw [hd_eq]; push_cast; rfl
        rw [this, Int.natAbs_natCast]
      rw [hdabs_eq] at hp2_dabs
      have hcop : Nat.Coprime (p ^ 2) 2 :=
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun h ↦ by
          rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h1
          · exact hp.ne_one h1
          · exact hp_odd h1).pow_left 2
      have hp2_babs : p ^ 2 ∣ b.natAbs := hcop.dvd_of_dvd_mul_left hp2_dabs
      have hp2_b : (p : ℤ) * (p : ℤ) ∣ b := by
        have h1 : ((p ^ 2 : ℕ) : ℤ) ∣ (b.natAbs : ℤ) := Int.natCast_dvd_natCast.mpr hp2_babs
        rw [Nat.cast_pow, sq] at h1
        exact dvd_trans h1 (Int.natAbs_dvd.mpr dvd_rfl)
      have hunit : IsUnit (p : ℤ) := hsq_b (p : ℤ) hp2_b
      rcases Int.isUnit_iff.mp hunit with h1 | h1 <;> have := hp.two_le <;> omega
    omega

end ModularRankPrime

/-! ### 3. Common One-Dimensional Basis Over `ZMod p` (`corollary:linear-basis`) -/

section CommonBasis

/-- **Common one-dimensional basis (`corollary:linear-basis`, `root.tex:562-565`)**: if `D ∈ ℱ_n`,
`Q₁, Q₂ ∈ Γ(D)`, and a prime `p` divides both `level Q₁` and `level Q₂`, then there exists a
single nonzero vector `v₀ : Fin n → ZMod p` such that every column of `d_n(W) Q₁ mod p` and every
column of `d_n(W) Q₂ mod p` is a scalar multiple of `v₀` over `ZMod p`, and both matrices have
column space equal to the `1`-dimensional span of `v₀`. -/
theorem corollary_linear_basis {n : ℕ} {D : Digraph (Fin n)} (hD : InFamilyF D)
    {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℚ} (hQ₁ : Q₁ ∈ gammaSet D) (hQ₂ : Q₂ ∈ gammaSet D)
    {p : ℕ} (hp : p.Prime) (hp₁ : p ∣ level Q₁) (hp₂ : p ∣ level Q₂)
    {Qbar₁ Qbar₂ : Matrix (Fin n) (Fin n) ℤ}
    (hQbar₁ : Qbar₁.map (Int.castRingHom ℚ) =
      ((finSkewWalkMatrix ℤ D).invFactor (n - 1) : ℚ) • Q₁)
    (hQbar₂ : Qbar₂.map (Int.castRingHom ℚ) =
      ((finSkewWalkMatrix ℤ D).invFactor (n - 1) : ℚ) • Q₂) :
    ∃ v₀ : Fin n → ZMod p, v₀ ≠ 0 ∧
      (∀ j : Fin n, ∃ c : ZMod p,
        (fun i ↦ (Qbar₁.map (Int.castRingHom (ZMod p))) i j) = c • v₀) ∧
      (∀ j : Fin n, ∃ c : ZMod p,
        (fun i ↦ (Qbar₂.map (Int.castRingHom (ZMod p))) i j) = c • v₀) ∧
      LinearMap.range (Qbar₁.map (Int.castRingHom (ZMod p))).mulVecLin =
        Submodule.span (ZMod p) {v₀} ∧
      LinearMap.range (Qbar₂.map (Int.castRingHom (ZMod p))).mulVecLin =
        Submodule.span (ZMod p) {v₀} := by
  have : Fact p.Prime := ⟨hp⟩
  let φp : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let K := LinearMap.ker ((finSkewWalkMatrix ℤ D)ᵀ.map φp).mulVecLin
  have hdim : Module.finrank (ZMod p) K = 1 :=
    finrank_ker_transpose_finSkewWalkMatrix_zmod_prime hD hQ₁ hp hp₁
  have hne_bot : K ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hv₀K_ne : (⟨v₀, hv₀_mem⟩ : K) ≠ 0 := fun h ↦ hv₀_ne (congrArg Subtype.val h)
  have hspan_eq_K : Submodule.span (ZMod p) {v₀} = K :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀_mem))
      (by rw [finrank_span_singleton hv₀_ne, hdim])
  have hrange_eq {Q : Matrix (Fin n) (Fin n) ℚ} (hQ : Q ∈ gammaSet D) (hpQ : p ∣ level Q)
      {Qbar : Matrix (Fin n) (Fin n) ℤ}
      (hQbar : Qbar.map (Int.castRingHom ℚ) =
        ((finSkewWalkMatrix ℤ D).invFactor (n - 1) : ℚ) • Q) :
      LinearMap.range (Qbar.map φp).mulVecLin = Submodule.span (ZMod p) {v₀} := by
    rw [hspan_eq_K]
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨x, rfl⟩
      rw [Matrix.mulVecLin_apply,
        show (Qbar.map φp) *ᵥ x = ∑ j : Fin n, x j • (fun i ↦ (Qbar.map φp) i j) by
          ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (col_mem_ker_transpose_finSkewWalkMatrix_zmod_prime hD hQ hpQ hQbar j)
    · have hr := (lemma_rank hD hQ hp hpQ hQbar).2
      change Module.finrank (ZMod p) (LinearMap.range (Qbar.map φp).mulVecLin) = 1 at hr
      rw [hr, hdim]
  refine ⟨v₀, hv₀_ne, fun j ↦ ?_, fun j ↦ ?_, hrange_eq hQ₁ hp₁ hQbar₁,
    hrange_eq hQ₂ hp₂ hQbar₂⟩
  · have hmem : (fun i ↦ (Qbar₁.map φp) i j) ∈ K :=
      col_mem_ker_transpose_finSkewWalkMatrix_zmod_prime hD hQ₁ hp₁ hQbar₁ j
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim hv₀K_ne ⟨_, hmem⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  · have hmem : (fun i ↦ (Qbar₂.map φp) i j) ∈ K :=
      col_mem_ker_transpose_finSkewWalkMatrix_zmod_prime hD hQ₂ hp₂ hQbar₂ j
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim hv₀K_ne ⟨_, hmem⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩

end CommonBasis

/-! ### 4. Quadratic Inner-Product Congruence Modulo `p²` (`lemma:uv`) -/

section InnerProductModPrimeSq

/-- **Quadratic inner-product lemma (`lemma:uv`, `root.tex:569-610`)**: for an odd prime `p` and
integer vectors `u, v : Fin n → ℤ` that are nonzero modulo `p`, linearly dependent modulo `p`, and
satisfy `p² ∣ u ⬝ᵥ u` and `p² ∣ v ⬝ᵥ v`, we have `p² ∣ u ⬝ᵥ v`. -/
theorem lemma_uv {n : ℕ} {u v : Fin n → ℤ} {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hu : ∃ i, ¬ (p : ℤ) ∣ u i) (hv : ∃ j, ¬ (p : ℤ) ∣ v j)
    (hdep : ∃ a b : ℤ, (¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ b) ∧ ∀ i, (p : ℤ) ∣ a * u i + b * v i)
    (huu : (p : ℤ) ^ 2 ∣ u ⬝ᵥ u) (hvv : (p : ℤ) ^ 2 ∣ v ⬝ᵥ v) :
    (p : ℤ) ^ 2 ∣ u ⬝ᵥ v := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨a, b, hab, hlin⟩ := hdep
  have hna : ¬ (p : ℤ) ∣ a := by
    intro hpa
    have hnb : ¬ (p : ℤ) ∣ b := hab.resolve_left (not_not.mpr hpa)
    obtain ⟨j, hj⟩ := hv
    have hbv : (p : ℤ) ∣ b * v j := by
      have h1 := dvd_sub (hlin j) (dvd_mul_of_dvd_left hpa (u j))
      simpa using h1
    rcases hpZ.dvd_or_dvd hbv with hb | hvj
    · exact hnb hb
    · exact hj hvj
  have hnb : ¬ (p : ℤ) ∣ b := by
    intro hpb
    obtain ⟨i, hi⟩ := hu
    have hau : (p : ℤ) ∣ a * u i := by
      have h1 := dvd_sub (hlin i) (dvd_mul_of_dvd_left hpb (v i))
      simpa using h1
    rcases hpZ.dvd_or_dvd hau with ha | hui
    · exact hna ha
    · exact hi hui
  have hsum_sq : (p : ℤ) ^ 2 ∣ (a • u + b • v) ⬝ᵥ (a • u + b • v) := by
    rw [dotProduct]
    refine Finset.dvd_sum fun i _ ↦ ?_
    have hi : (p : ℤ) ∣ (a • u + b • v) i := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hlin i
    rw [← sq]
    exact pow_dvd_pow_of_dvd hi 2
  have hexpand : (a • u + b • v) ⬝ᵥ (a • u + b • v) =
      a ^ 2 * (u ⬝ᵥ u) + (2 * a * b) * (u ⬝ᵥ v) + b ^ 2 * (v ⬝ᵥ v) := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm v u]
    ring
  have h2ab_uv : (p : ℤ) ^ 2 ∣ (2 * a * b) * (u ⬝ᵥ v) := by
    rw [hexpand] at hsum_sq
    have hdiag : (p : ℤ) ^ 2 ∣ a ^ 2 * (u ⬝ᵥ u) + b ^ 2 * (v ⬝ᵥ v) :=
      dvd_add (dvd_mul_of_dvd_right huu _) (dvd_mul_of_dvd_right hvv _)
    have hsub := dvd_sub hsum_sq hdiag
    have hsimp : a ^ 2 * (u ⬝ᵥ u) + 2 * a * b * (u ⬝ᵥ v) + b ^ 2 * (v ⬝ᵥ v) -
        (a ^ 2 * (u ⬝ᵥ u) + b ^ 2 * (v ⬝ᵥ v)) = (2 * a * b) * (u ⬝ᵥ v) := by ring
    rwa [hsimp] at hsub
  have hn2 : ¬ (p : ℤ) ∣ 2 := by
    intro h2
    have h2' : p ∣ 2 := Int.natCast_dvd_natCast.mp (by simpa using h2)
    rcases (Nat.dvd_prime Nat.prime_two).mp h2' with h | h
    · exact hp.ne_one h
    · exact hp_odd h
  have hn2ab : ¬ (p : ℤ) ∣ 2 * a * b := by
    intro h
    rcases hpZ.dvd_or_dvd h with h2a | hb
    · rcases hpZ.dvd_or_dvd h2a with h2 | ha
      · exact hn2 h2
      · exact hna ha
    · exact hnb hb
  have hp_uv : (p : ℤ) ∣ u ⬝ᵥ v := by
    have h1 : (p : ℤ) ∣ (2 * a * b) * (u ⬝ᵥ v) :=
      dvd_trans (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)) h2ab_uv
    exact (hpZ.dvd_or_dvd h1).resolve_left hn2ab
  obtain ⟨t, ht⟩ := hp_uv
  have hp_t : (p : ℤ) ∣ t := by
    have h1 : (p : ℤ) * (p : ℤ) ∣ (p : ℤ) * ((2 * a * b) * t) := by
      have heq : (2 * a * b) * (u ⬝ᵥ v) = (p : ℤ) * ((2 * a * b) * t) := by rw [ht]; ring
      simpa [sq, heq] using h2ab_uv
    have h2 : (p : ℤ) ∣ (2 * a * b) * t :=
      (Int.mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hp.ne_zero)).mp h1
    exact (hpZ.dvd_or_dvd h2).resolve_left hn2ab
  obtain ⟨s, hs⟩ := hp_t
  exact ⟨s, by rw [ht, hs]; ring⟩

/-- `LinearIndependent (ZMod p)` formulation of `lemma_uv`. -/
theorem lemma_uv_of_not_linearIndependent {n : ℕ} {u v : Fin n → ℤ} {p : ℕ}
    (hp : p.Prime) (hp_odd : p ≠ 2)
    (hu : (fun i ↦ (u i : ZMod p)) ≠ 0) (hv : (fun i ↦ (v i : ZMod p)) ≠ 0)
    (hdep : ¬ LinearIndependent (ZMod p) ![fun i ↦ (u i : ZMod p), fun i ↦ (v i : ZMod p)])
    (huu : (p : ℤ) ^ 2 ∣ u ⬝ᵥ u) (hvv : (p : ℤ) ^ 2 ∣ v ⬝ᵥ v) :
    (p : ℤ) ^ 2 ∣ u ⬝ᵥ v := by
  have : Fact p.Prime := ⟨hp⟩
  have hu' : ∃ i, ¬ (p : ℤ) ∣ u i := by
    by_contra h; push Not at h
    exact hu (funext fun i ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd (u i) p).mpr (h i))
  have hv' : ∃ j, ¬ (p : ℤ) ∣ v j := by
    by_contra h; push Not at h
    exact hv (funext fun j ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd (v j) p).mpr (h j))
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨g, hsum, k, hk⟩ := hdep
  let a : ℤ := ((g 0).val : ℤ)
  let b : ℤ := ((g 1).val : ℤ)
  have ha_cast : (a : ZMod p) = g 0 := by simp [a]
  have hb_cast : (b : ZMod p) = g 1 := by simp [b]
  have hab : ¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ b := by
    fin_cases k
    · exact Or.inl fun hd ↦ hk (ha_cast ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr hd)
    · exact Or.inr fun hd ↦ hk (hb_cast ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mpr hd)
  have hlin : ∀ i : Fin n, (p : ℤ) ∣ a * u i + b * v i := fun i ↦ by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd (a * u i + b * v i) p).mp ?_
    have hi := congrFun hsum i
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    simpa [ha_cast, hb_cast] using hi
  exact lemma_uv hp hp_odd hu' hv' ⟨a, b, hab, hlin⟩ huu hvv

end InnerProductModPrimeSq

/-! ### 5. Elimination of Common Prime Factors in `level (Q₁ᵀ * Q₂)` (`lemma:p-out`) -/

section CommonPrimeElimination

private lemma exists_invFactor_last_smul_int {n : ℕ} {D : Digraph (Fin n)} (hD : InFamilyF D)
    {Q : Matrix (Fin n) (Fin n) ℚ} (hQ : Q ∈ gammaSet D) :
    ∃ Qbarℤ : Matrix (Fin n) (Fin n) ℤ,
      Qbarℤ.map (Int.castRingHom ℚ) = ((finSkewWalkMatrix ℤ D).invFactor (n - 1) : ℚ) • Q := by
  rcases (inFamilyF_fin_iff D).mp hD with ⟨_, b, hdet, _, _⟩
  rcases (mem_gammaSet_iff).mp hQ with ⟨_, _, C, hC, hS⟩
  obtain ⟨_, _, hlev_dvd, _, _⟩ := lemma_level_dn_fin hD hQ hC hS hdet
  obtain ⟨M, hM⟩ := (isIntegralMatrix_iff_exists_matrix _).mp
    ((intCast_level_dvd_iff Q _).mp hlev_dvd)
  exact ⟨M, hM.symm⟩

private lemma exists_col_not_dvd_of_rank_eq_one {n p : ℕ} (hp : p.Prime)
    {M : Matrix (Fin n) (Fin n) ℤ} (hr : (M.map (Int.castRingHom (ZMod p))).rank = 1) :
    ∃ k : Fin n, ∃ t : Fin n, ¬ (p : ℤ) ∣ M t k := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra h
  push Not at h
  have hzero : M.map (Int.castRingHom (ZMod p)) = 0 := by
    ext i j
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (M i j) p).mpr (h j i)
  rw [hzero, Matrix.rank_zero] at hr
  omega

/-- **Common-prime elimination on `Fin n` (`lemma:p-out`, `root.tex:616-648`)**: if `D ∈ ℱ_n`,
`Q₁, Q₂ ∈ Γ(D)`, and prime `p` divides both `level Q₁` and `level Q₂`, then
`¬ p ∣ level (Q₁ᵀ * Q₂)`. -/
theorem lemma_p_out_fin {n : ℕ} {D : Digraph (Fin n)} (hD : InFamilyF D)
    {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℚ} (hQ₁ : Q₁ ∈ gammaSet D) (hQ₂ : Q₂ ∈ gammaSet D)
    {p : ℕ} (hp : p.Prime) (hp₁ : p ∣ level Q₁) (hp₂ : p ∣ level Q₂) :
    ¬ p ∣ level (Q₁ᵀ * Q₂) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p ≠ 2 := odd_prime_of_dvd_level hD hQ₁ hp hp₁
  have hn2 : 2 ≤ n := two_le_of_prime_dvd_level hQ₁ hp hp₁
  obtain ⟨b, _, hsq_b, hdet, hd_eq⟩ := invFactor_last_odd_squarefree hn2 hD
  set d : ℤ := (finSkewWalkMatrix ℤ D).invFactor (n - 1)
  set φp : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  obtain ⟨Qbar₁, hQbar₁⟩ := exists_invFactor_last_smul_int hD hQ₁
  obtain ⟨Qbar₂, hQbar₂⟩ := exists_invFactor_last_smul_int hD hQ₂
  obtain ⟨hQ₁_sq, hQ₁_rank⟩ := lemma_rank hD hQ₁ hp hp₁ hQbar₁
  obtain ⟨hQ₂_sq, hQ₂_rank⟩ := lemma_rank hD hQ₂ hp hp₂ hQbar₂
  obtain ⟨v₀, _, hv₁, hv₂, _, _⟩ := corollary_linear_basis hD hQ₁ hQ₂ hp hp₁ hp₂ hQbar₁ hQbar₂
  have hO_dvd : ∀ i j : Fin n, (p : ℤ) ^ 2 ∣ (Qbar₁ᵀ * Qbar₂) i j := by
    intro i j
    let u : Fin n → ℤ := fun t ↦ Qbar₁ t i
    let v : Fin n → ℤ := fun t ↦ Qbar₂ t j
    have huv_eq : (Qbar₁ᵀ * Qbar₂) i j = u ⬝ᵥ v := by simp [Matrix.mul_apply, dotProduct, u, v]
    have huu : (p : ℤ) ^ 2 ∣ u ⬝ᵥ u := by
      simpa [Matrix.mul_apply, dotProduct, u] using hQ₁_sq i i
    have hvv : (p : ℤ) ^ 2 ∣ v ⬝ᵥ v := by
      simpa [Matrix.mul_apply, dotProduct, v] using hQ₂_sq j j
    obtain ⟨c₁, hc₁⟩ := hv₁ i
    obtain ⟨c₂, hc₂⟩ := hv₂ j
    rw [huv_eq]
    by_cases hu0 : ∀ t : Fin n, (p : ℤ) ∣ u t
    · by_cases hv0 : ∀ t : Fin n, (p : ℤ) ∣ v t
      · rw [dotProduct]
        refine Finset.dvd_sum fun t _ ↦ ?_
        rw [sq]
        exact mul_dvd_mul (hu0 t) (hv0 t)
      · obtain ⟨k, tk, htk⟩ := exists_col_not_dvd_of_rank_eq_one hp hQ₁_rank
        let uk : Fin n → ℤ := fun t ↦ Qbar₁ t k
        obtain ⟨ck, hck⟩ := hv₁ k
        have hck_ne : ck ≠ 0 := by
          intro h0
          have ht := congrFun hck tk
          rw [h0, zero_smul, Pi.zero_apply] at ht
          exact htk ((ZMod.intCast_zmod_eq_zero_iff_dvd (Qbar₁ tk k) p).mp ht)
        let c : ℤ := ((c₂ * ck⁻¹).val : ℤ)
        have hdiff (t : Fin n) : (p : ℤ) ∣ v t - c * uk t := by
          refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_
          have hv_t := congrFun hc₂ t
          have huk_t := congrFun hck t
          simp only [Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hv_t huk_t
          rw [Int.cast_sub, Int.cast_mul, show (c : ZMod p) = c₂ * ck⁻¹ by simp [c],
            show (v t : ZMod p) = c₂ * v₀ t from hv_t,
            show (uk t : ZMod p) = ck * v₀ t from huk_t]
          rw [mul_assoc, inv_mul_cancel_left₀ hck_ne, sub_self]
        let β : Fin n → ℤ := fun t ↦ (v t - c * uk t) / p
        have hv_eq : v = c • uk + (p : ℤ) • β := by
          ext t
          have h1 := Int.mul_ediv_cancel' (hdiff t)
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, β]
          omega
        rw [hv_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have h1 : (p : ℤ) ^ 2 ∣ c * (u ⬝ᵥ uk) :=
          dvd_mul_of_dvd_right (by simpa [Matrix.mul_apply, dotProduct, u, uk] using hQ₁_sq i k) c
        have h2 : (p : ℤ) ^ 2 ∣ (p : ℤ) * (u ⬝ᵥ β) := by
          rw [sq]
          exact mul_dvd_mul_left (p : ℤ) (Finset.dvd_sum fun t _ ↦ dvd_mul_of_dvd_left (hu0 t) _)
        exact dvd_add h1 h2
    · by_cases hv0 : ∀ t : Fin n, (p : ℤ) ∣ v t
      · obtain ⟨k, tk, htk⟩ := exists_col_not_dvd_of_rank_eq_one hp hQ₂_rank
        let vk : Fin n → ℤ := fun t ↦ Qbar₂ t k
        obtain ⟨ck, hck⟩ := hv₂ k
        have hck_ne : ck ≠ 0 := by
          intro h0
          have ht := congrFun hck tk
          rw [h0, zero_smul, Pi.zero_apply] at ht
          exact htk ((ZMod.intCast_zmod_eq_zero_iff_dvd (Qbar₂ tk k) p).mp ht)
        let c : ℤ := ((c₁ * ck⁻¹).val : ℤ)
        have hdiff (t : Fin n) : (p : ℤ) ∣ u t - c * vk t := by
          refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_
          have hu_t := congrFun hc₁ t
          have hvk_t := congrFun hck t
          simp only [Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hu_t hvk_t
          rw [Int.cast_sub, Int.cast_mul, show (c : ZMod p) = c₁ * ck⁻¹ by simp [c],
            show (u t : ZMod p) = c₁ * v₀ t from hu_t,
            show (vk t : ZMod p) = ck * v₀ t from hvk_t]
          rw [mul_assoc, inv_mul_cancel_left₀ hck_ne, sub_self]
        let β : Fin n → ℤ := fun t ↦ (u t - c * vk t) / p
        have hu_eq : u = c • vk + (p : ℤ) • β := by
          ext t
          have h1 := Int.mul_ediv_cancel' (hdiff t)
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, β]
          omega
        rw [hu_eq, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        have h1 : (p : ℤ) ^ 2 ∣ c * (vk ⬝ᵥ v) :=
          dvd_mul_of_dvd_right (by simpa [Matrix.mul_apply, dotProduct, vk, v] using hQ₂_sq k j) c
        have h2 : (p : ℤ) ^ 2 ∣ (p : ℤ) * (β ⬝ᵥ v) := by
          rw [sq]
          exact mul_dvd_mul_left (p : ℤ) (Finset.dvd_sum fun t _ ↦ dvd_mul_of_dvd_right (hv0 t) _)
        exact dvd_add h1 h2
      · push Not at hu0 hv0
        obtain ⟨tu, htu⟩ := hu0
        obtain ⟨tv, htv⟩ := hv0
        have hc₂_ne : c₂ ≠ 0 := by
          intro h0
          have ht := congrFun hc₂ tv
          rw [h0, zero_smul, Pi.zero_apply] at ht
          exact htv ((ZMod.intCast_zmod_eq_zero_iff_dvd (v tv) p).mp ht)
        let a : ℤ := (c₂.val : ℤ)
        let b' : ℤ := -(c₁.val : ℤ)
        have ha_ndvd : ¬ (p : ℤ) ∣ a := fun hd ↦
          hc₂_ne (by simpa [a] using (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr hd)
        have hlin : ∀ t : Fin n, (p : ℤ) ∣ a * u t + b' * v t := fun t ↦ by
          refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_
          have hu_t := congrFun hc₁ t
          have hv_t := congrFun hc₂ t
          simp only [Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hu_t hv_t
          rw [Int.cast_add, Int.cast_mul, Int.cast_mul, show (a : ZMod p) = c₂ by simp [a],
            show (b' : ZMod p) = -c₁ by simp [b'],
            show (u t : ZMod p) = c₁ * v₀ t from hu_t,
            show (v t : ZMod p) = c₂ * v₀ t from hv_t]
          ring
        exact lemma_uv hp hp_odd ⟨tu, htu⟩ ⟨tv, htv⟩ ⟨a, b', Or.inl ha_ndvd, hlin⟩ huu hvv
  have hO₁₂ : Q₁ᵀ * Q₂ ∈ Matrix.orthogonalGroup (Fin n) ℚ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc Q₂, mul_transpose_of_mem_gammaSet hQ₂, Matrix.one_mul,
      transpose_mul_of_mem_gammaSet hQ₁]
  have hd_nonneg : 0 ≤ d := Matrix.invFactor_nonneg _ _
  have hO_eq :
      ((d.natAbs ^ 2 : ℕ) : ℚ) • (Q₁ᵀ * Q₂) = (Qbar₁ᵀ * Qbar₂).map (Int.castRingHom ℚ) := by
    rw [Matrix.map_mul, Matrix.transpose_map, hQbar₁, hQbar₂, Matrix.transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Nat.cast_pow,
      show (d.natAbs : ℚ) = (d : ℚ) by
        rw [← Int.cast_natCast d.natAbs, Int.natAbs_of_nonneg hd_nonneg],
      sq]
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hO_dvd' : ∀ i j, ((p ^ 2 : ℕ) : ℤ) ∣ (Qbar₁ᵀ * Qbar₂) i j := by
    simpa [Nat.cast_pow] using hO_dvd
  obtain ⟨_, hlev_dvd⟩ := lemma_level_mod hO₁₂ (pow_pos hp.pos 2) hO_eq hO_dvd'
  rcases (mem_gammaSet_iff).mp hQ₁ with ⟨_, _, C₁, hC₁, hS₁⟩
  obtain ⟨_, _, hlev₁_dvd, _, _⟩ := lemma_level_dn_fin hD hQ₁ hC₁ hS₁ hdet
  have hp_dabs : p ∣ d.natAbs := by
    have h1 : (p : ℤ) ∣ d := dvd_trans (Int.natCast_dvd_natCast.mpr hp₁) hlev₁_dvd
    have h2 : (p : ℤ) ∣ (d.natAbs : ℤ) := by rwa [Int.natAbs_of_nonneg hd_nonneg]
    exact Int.natCast_dvd_natCast.mp h2
  intro hp_prod
  have hdiv_eq : d.natAbs ^ 2 / p ^ 2 = (d.natAbs / p) ^ 2 := by
    have hmul : p * (d.natAbs / p) = d.natAbs := Nat.mul_div_cancel' hp_dabs
    conv_lhs => rw [← hmul, mul_pow, Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)]
  have hp_q2 : p ∣ (d.natAbs / p) ^ 2 := hdiv_eq ▸ dvd_trans hp_prod hlev_dvd
  have hp_q : p ∣ d.natAbs / p := hp.dvd_of_dvd_pow hp_q2
  have hp2_dabs : p ^ 2 ∣ d.natAbs := by
    rw [sq, ← Nat.mul_div_cancel' hp_dabs]
    exact mul_dvd_mul_left p hp_q
  have hdabs_eq : d.natAbs = 2 * b.natAbs := by
    have : d = ((2 * b.natAbs : ℕ) : ℤ) := by rw [hd_eq]; push_cast; rfl
    rw [this, Int.natAbs_natCast]
  rw [hdabs_eq] at hp2_dabs
  have hcop : Nat.Coprime (p ^ 2) 2 :=
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun h ↦ by
      rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h1
      · exact hp.ne_one h1
      · exact hp_odd h1).pow_left 2
  have hp2_babs : p ^ 2 ∣ b.natAbs := hcop.dvd_of_dvd_mul_left hp2_dabs
  have hp2_b : (p : ℤ) * (p : ℤ) ∣ b := by
    have h1 : ((p ^ 2 : ℕ) : ℤ) ∣ (b.natAbs : ℤ) := Int.natCast_dvd_natCast.mpr hp2_babs
    rw [Nat.cast_pow, sq] at h1
    exact dvd_trans h1 (Int.natAbs_dvd.mpr dvd_rfl)
  rcases Int.isUnit_iff.mp (hsq_b (p : ℤ) hp2_b) with h1 | h1 <;> have := hp.two_le <;> omega

/-- **Common-prime elimination (`lemma:p-out`, `root.tex:616-648`)** for an arbitrary finite vertex
type `V`: if `D ∈ ℱ_n`, `Q₁, Q₂ ∈ Γ(D)`, and prime `p` divides both `level Q₁` and `level Q₂`,
then `¬ p ∣ level (Q₁ᵀ * Q₂)`. -/
theorem lemma_p_out {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V} (hD : InFamilyF D)
    {Q₁ Q₂ : Matrix V V ℚ} (hQ₁ : Q₁ ∈ gammaSet D) (hQ₂ : Q₂ ∈ gammaSet D)
    {p : ℕ} (hp : p.Prime) (hp₁ : p ∣ level Q₁) (hp₂ : p ∣ level Q₂) :
    ¬ p ∣ level (Q₁ᵀ * Q₂) := by
  obtain ⟨e⟩ := Fintype.truncEquivFin V
  let D' : Digraph (Fin (Fintype.card V)) := ⟨fun i j ↦ D.Adj (e.symm i) (e.symm j)⟩
  let φ : D.Iso D' := ⟨e, fun {_ _} ↦ by simp [D', e.symm_apply_apply]⟩
  have hD' : InFamilyF D' := (Iso.inFamilyF_iff φ).mp hD
  have hQ₁' : Matrix.reindex e e Q₁ ∈ gammaSet D' := reindex_mem_gammaSet e hQ₁
  have hQ₂' : Matrix.reindex e e Q₂ ∈ gammaSet D' := reindex_mem_gammaSet e hQ₂
  have hp₁' : p ∣ level (Matrix.reindex e e Q₁) := by rwa [level_reindex_eq]
  have hp₂' : p ∣ level (Matrix.reindex e e Q₂) := by rwa [level_reindex_eq]
  have hres := lemma_p_out_fin hD' hQ₁' hQ₂' hp hp₁' hp₂'
  have hprod : (Matrix.reindex e e Q₁)ᵀ * Matrix.reindex e e Q₂ =
      Matrix.reindex e e (Q₁ᵀ * Q₂) := by
    rw [reindex_mul_rat]
    rfl
  rwa [hprod, level_reindex_eq] at hres

/-- Composite common-factor version of `lemma_p_out`: any common divisor `m > 1` of `level Q₁`
and `level Q₂` cannot divide `level (Q₁ᵀ * Q₂)`. -/
theorem lemma_common_factor_out {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : InFamilyF D) {Q₁ Q₂ : Matrix V V ℚ} (hQ₁ : Q₁ ∈ gammaSet D) (hQ₂ : Q₂ ∈ gammaSet D)
    {m : ℕ} (hm : 1 < m) (hm₁ : m ∣ level Q₁) (hm₂ : m ∣ level Q₂) :
    ¬ m ∣ level (Q₁ᵀ * Q₂) := by
  have hne : m ≠ 1 := by omega
  have hp : m.minFac.Prime := Nat.minFac_prime hne
  have hpm : m.minFac ∣ m := Nat.minFac_dvd m
  intro hm_prod
  exact lemma_p_out hD hQ₁ hQ₂ hp (dvd_trans hpm hm₁) (dvd_trans hpm hm₂) (dvd_trans hpm hm_prod)

end CommonPrimeElimination

/-! ### 6. Equal Level Implies Permutation Equivalence and Isomorphism (`lemma:isomorphic`) -/

section EqualLevelIsomorphic

/-- **Equal-level permutation lemma (`lemma:isomorphic`, `root.tex:651-670`)**: if `D ∈ ℱ_n` and
`Q₁, Q₂ ∈ Γ(D)` satisfy `level Q₁ = level Q₂`, then `Q₂ = Q₁ * P` for a permutation matrix `P`. -/
theorem lemma_isomorphic {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : InFamilyF D) {Q₁ Q₂ : Matrix V V ℚ}
    (hQ₁ : Q₁ ∈ gammaSet D) (hQ₂ : Q₂ ∈ gammaSet D)
    (hlev : level Q₁ = level Q₂) :
    ∃ P : Matrix V V ℚ, P.IsPermutationMatrix ∧ Q₂ = Q₁ * P := by
  rcases (mem_gammaSet_iff).mp hQ₁ with ⟨hO₁, he₁, B, hB, hSB⟩
  rcases (mem_gammaSet_iff).mp hQ₂ with ⟨hO₂, he₂, C, hC, hSC⟩
  let P : Matrix V V ℚ := Q₁ᵀ * Q₂
  have hP_mem : P ∈ gammaSet B := by
    refine (mem_gammaSet_iff).mpr ⟨?_, ?_, C, hC, ?_⟩
    · rw [Matrix.mem_orthogonalGroup_iff, show P = Q₁ᵀ * Q₂ from rfl, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Q₂,
        (Matrix.mem_orthogonalGroup_iff (A := Q₂)).mp hO₂, Matrix.one_mul,
        (Matrix.mem_orthogonalGroup_iff' (A := Q₁)).mp hO₁]
    · rw [show P = Q₁ᵀ * Q₂ from rfl, ← Matrix.mulVec_mulVec, he₂]
      exact transpose_mulVec_allOnes_of_mem_orthogonalGroup hO₁ he₁
    · calc
        Pᵀ * skewAdjMatrix ℚ B * P =
            Q₂ᵀ * Q₁ * (Q₁ᵀ * skewAdjMatrix ℚ D * Q₁) * (Q₁ᵀ * Q₂) := by
          simp only [P, Matrix.transpose_mul, Matrix.transpose_transpose, hSB]
        _ = Q₂ᵀ * (Q₁ * Q₁ᵀ) * skewAdjMatrix ℚ D * (Q₁ * Q₁ᵀ) * Q₂ := by
          simp only [Matrix.mul_assoc]
        _ = Q₂ᵀ * skewAdjMatrix ℚ D * Q₂ := by
          rw [(Matrix.mem_orthogonalGroup_iff (A := Q₁)).mp hO₁, Matrix.mul_one,
            Matrix.mul_one]
        _ = skewAdjMatrix ℚ C := hSC
  have hP_lev1 : level P = 1 := by
    by_contra hne
    have hp : (level P).minFac.Prime := Nat.minFac_prime hne
    have hpP : (level P).minFac ∣ level P := Nat.minFac_dvd (level P)
    have hmul_dvd : level P ∣ level Q₁ * level Q₂ := by
      simpa [P, level_transpose] using level_mul_dvd Q₁ᵀ Q₂
    have hp_mul : (level P).minFac ∣ level Q₁ * level Q₁ := by
      rw [hlev] at hmul_dvd ⊢
      exact dvd_trans hpP hmul_dvd
    have hp₁ : (level P).minFac ∣ level Q₁ := (hp.dvd_mul.mp hp_mul).elim id id
    have hp₂ : (level P).minFac ∣ level Q₂ := hlev ▸ hp₁
    exact lemma_p_out hD hQ₁ hQ₂ hp hp₁ hp₂ hpP
  refine ⟨P, (level_eq_one_iff_isPermutationMatrix_of_mem_gammaSet hP_mem).mp hP_lev1, ?_⟩
  rw [show P = Q₁ᵀ * Q₂ from rfl, ← Matrix.mul_assoc,
    (Matrix.mem_orthogonalGroup_iff (A := Q₁)).mp hO₁, Matrix.one_mul]

/-- If `Q₁, Q₂ ∈ Γ(D)` realize oriented graphs `B, C` with `level Q₁ = level Q₂`, then `B` and `C`
are isomorphic (`lemma:isomorphic` + `lemma:permutation`). -/
theorem iso_of_mem_gammaSet_eq_level {V : Type*} [Fintype V] [DecidableEq V]
    {D B C : Digraph V} (hD : InFamilyF D) (hB : B.IsOriented) (hC : C.IsOriented)
    {Q₁ Q₂ : Matrix V V ℚ} (hQ₁ : Q₁ ∈ gammaSet D) (hQ₂ : Q₂ ∈ gammaSet D)
    (hSB : Q₁ᵀ * skewAdjMatrix ℚ D * Q₁ = skewAdjMatrix ℚ B)
    (hSC : Q₂ᵀ * skewAdjMatrix ℚ D * Q₂ = skewAdjMatrix ℚ C)
    (hlev : level Q₁ = level Q₂) :
    Nonempty (B.Iso C) := by
  obtain ⟨P, hP, hQ₂eq⟩ := lemma_isomorphic hD hQ₁ hQ₂ hlev
  exact lemma_permutation hB hC hQ₁ hQ₂ hSB.symm hSC.symm hP hQ₂eq

end EqualLevelIsomorphic

end Papers.arxiv_2504_17278
