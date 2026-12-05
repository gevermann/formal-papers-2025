/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Guterman, Andrey Yurkov, "Linear
   varieties and matroids with applications to the Cullis' determinant", arXiv:2512.21098,
   https://arxiv.org/abs/2512.21098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21098.MainResults

import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Statement-Discrepancy Counterexamples, Disproofs, and Sharpness Witnesses for `arXiv:2512.21098`

This module provides compiling counterexamples, universal-quantifier literal disproofs, a
companion repaired equivalence, and sharpness witnesses on canonical matrix and affine-subspace
carriers for Alexander Guterman and Andrey Yurkov, *Linear varieties and matroids with
applications to the Cullis' determinant* (`arXiv:2512.21098`,
`LinearSpacesCullistoArXiV.tex`), complementing
`cor_arbitraryFullRank_counterexample` (`Papers.arxiv_2512_21098.LinearVariety`) and
`alsReducedBNonzeroExchange_symmDiff_counterexample`
(`Papers.arxiv_2512_21098.LinearVarietyMatroid`).

## Main declarations

All paper declarations below live inside `namespace Papers.arxiv_2512_21098`.

* `thm_mainthm1_sufficiency_counterexample`: at `(n, k) = (3, 1)` over `ℚ` with
  `V = ⊥` and `A = 0` (`K = AffineSubspace.mk' A V = {0}`), `1 + 2 ≤ 3`, `Odd 1`, and every
  `X ∈ K` satisfies `altRowSum X = 0` (as well as `X.cullisDet = 0`), yet
  `affineCodim K = 3 ≠ 1`, refuting the literal backward implication of `thm:mainthm1` and
  `thm:MaxDimKEvenAltSumZero` when `K` is a proper subvariety of `altRowSumZeroSubmodule`.
* `thm_mainthm1_positive_dim_counterexample`: non-trivial positive-dimension witness
  at `(n, k) = (5, 3)` over `ℚ` — a `1`-dimensional linear subspace `V` (`affineCodim K = 14 ≠ 3`)
  contained in `altRowSumZeroSubmodule 5 3 ℚ` where `3 + 2 ≤ 5`, `Odd 3`, and every
  `X ∈ K` has zero alternating row sum, yet `affineCodim K ≠ 3`.
* `thm_MaxDimKEvenAltSumZero_literal_disproof`, `thm_mainthm1_literal_disproof`,
  `cor_arbitraryFullRank_literal_disproof`, and `alsReducedBNonzeroExchange_literal_disproof`:
  explicit negations of the universally quantified literal compiled statements of
  `thm:MaxDimKEvenAltSumZero`, `thm:mainthm1`, `cor:ArbitraryFullRank`, and
  `lem:ALSReducedBNonzeroExchange`.
* `forall_cullisDet_eq_zero_and_affineCodim_eq_iff_altRowSum`: companion repaired equivalence
  stating that for `k + 2 ≤ n` and nonempty `K`, `cullisDet` vanishes on `K` with
  `affineCodim K = k` if and only if `Odd k`, `altRowSum` vanishes on `K`, and
  `affineCodim K = k`.
* `remark_n_eq_k_sharpness` and `remark_n_eq_k_add_one_sharpness`: concrete sharpness witnesses
  at `(n, k) = (2, 2)` and `(n, k) = (3, 2)` over `ℚ` for the Remark following
  `lem:ALSDetNKZeroDimKThenExistVec` (showing `k + 2 ≤ n` cannot be weakened to `n = k` or
  `n = k + 1` when `1 < k`).

## Source correspondence

`LinearSpacesCullistoArXiV.tex`:
* Theorem `\label{thm:mainthm1}` (line 236) & Theorem `\label{thm:MaxDimKEvenAltSumZero}`
  (line 1854): `thm_mainthm1_sufficiency_counterexample`,
  `thm_mainthm1_positive_dim_counterexample`, `thm_MaxDimKEvenAltSumZero_literal_disproof`,
  `thm_mainthm1_literal_disproof`, and
  `forall_cullisDet_eq_zero_and_affineCodim_eq_iff_altRowSum` (paired with the repaired
  equivalences `mk'_forall_cullisDet_eq_zero_and_affineCodim_eq_iff` and
  `forall_cullisDet_eq_zero_and_affineCodim_eq_iff` in `Papers.arxiv_2512_21098.MainResults`).
* Corollary `\label{cor:ArbitraryFullRank}` (line 775):
  `cor_arbitraryFullRank_literal_disproof` (from `cor_arbitraryFullRank_counterexample`).
* Lemma `\label{lem:ALSReducedBNonzeroExchange}` (line 1303):
  `alsReducedBNonzeroExchange_literal_disproof` (from
  `alsReducedBNonzeroExchange_symmDiff_counterexample`).
* Remark following Lemma `\label{lem:ALSDetNKZeroDimKThenExistVec}` (lines 1707–1724):
  `remark_n_eq_k_sharpness` and `remark_n_eq_k_add_one_sharpness`.

## Formalization Notes

Documents the literal statement discrepancies in `thm:mainthm1`, `thm:MaxDimKEvenAltSumZero`,
`cor:ArbitraryFullRank`, and `lem:ALSReducedBNonzeroExchange` (`arXiv:2512.21098`); see
`README.md#formalization-notes` for full details.
-/

@[expose] public section

namespace Papers.arxiv_2512_21098

open AffineSubspace
open scoped Matrix Matroid


/-- Counterexample to the literal backward implication of `thm:mainthm1` and
`thm:MaxDimKEvenAltSumZero` (`arXiv:2512.21098`, lines 236 and 1854): for `(n, k) = (3, 1)` over
`ℚ`, `V = ⊥`, `A = 0`, and `K = AffineSubspace.mk' A V`, one has `1 + 2 ≤ 3`, `Odd 1`, and
`∀ X ∈ K, altRowSum X = 0` (indeed `∀ X ∈ K, X.cullisDet = 0`), yet `affineCodim K = 3 ≠ 1`. -/
theorem thm_mainthm1_sufficiency_counterexample :
    let V : Submodule ℚ (Matrix (Fin 3) (Fin 1) ℚ) := ⊥
    let A : Matrix (Fin 3) (Fin 1) ℚ := 0
    let K : AffineSubspace ℚ (Matrix (Fin 3) (Fin 1) ℚ) := AffineSubspace.mk' A V
    1 + 2 ≤ 3 ∧
      Odd 1 ∧
      (K : Set (Matrix (Fin 3) (Fin 1) ℚ)).Nonempty ∧
      (∀ X ∈ K, altRowSum X = 0) ∧
      ¬ ((∀ X ∈ K, X.cullisDet = 0) ∧ affineCodim K = 1) := by
  intro V A K
  refine ⟨by omega, ⟨0, rfl⟩, ⟨A, self_mem_mk' A V⟩, ?_, ?_⟩
  · intro X hX
    have hX0 : X = 0 := by
      have hsub : X - 0 ∈ (⊥ : Submodule ℚ (Matrix (Fin 3) (Fin 1) ℚ)) := hX
      simpa using (Submodule.mem_bot ℚ).mp hsub
    rw [hX0, altRowSum_zero]
  · rintro ⟨_, hcod⟩
    rw [affineCodim_mk', finrank_bot, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin,
      Module.finrank_self] at hcod
    omega

/-- Non-degenerate positive-dimension counterexample at `(n, k) = (5, 3)` over `ℚ`: let
`M₀ = E_{0,0} + E_{1,0}` (whose alternating row sum `(1 - 1, 0, 0) = 0` vanishes) and
`V = Submodule.span ℚ {M₀}` (`dim V = 1`, `codim K = 14 ≠ 3`). Every `X ∈ K = mk' 0 V` satisfies
`altRowSum X = 0`, `3 + 2 ≤ 5`, and `Odd 3`, yet `affineCodim K ≠ 3`. -/
theorem thm_mainthm1_positive_dim_counterexample :
    let M₀ : Matrix (Fin 5) (Fin 3) ℚ :=
      Matrix.of fun i j ↦ if (i = 0 ∨ i = 1) ∧ j = 0 then 1 else 0
    let V : Submodule ℚ (Matrix (Fin 5) (Fin 3) ℚ) := Submodule.span ℚ {M₀}
    let A : Matrix (Fin 5) (Fin 3) ℚ := 0
    let K : AffineSubspace ℚ (Matrix (Fin 5) (Fin 3) ℚ) := AffineSubspace.mk' A V
    3 + 2 ≤ 5 ∧
      Odd 3 ∧
      Module.finrank ℚ V = 1 ∧
      (∀ X ∈ K, altRowSum X = 0) ∧
      affineCodim K ≠ 3 := by
  intro M₀ V A K
  have hM₀_ne : M₀ ≠ 0 := by
    intro h0
    have h := congrFun (congrFun h0 0) 0
    simp [M₀] at h
  have hM₀_alt : altRowSum M₀ = 0 := by
    ext j
    simp only [altRowSum_apply, Pi.zero_apply, M₀, Matrix.of_apply, Fin.sum_univ_five]
    fin_cases j <;> simp
  have hdim : Module.finrank ℚ V = 1 := finrank_span_singleton hM₀_ne
  refine ⟨by omega, ⟨1, rfl⟩, hdim, ?_, ?_⟩
  · intro X hX
    have hmem : X ∈ V := by
      have hsub : X - 0 ∈ V := hX
      simpa using hsub
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem
    rw [altRowSum_smul, hM₀_alt, smul_zero]
  · rw [affineCodim_mk', hdim, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin,
      Module.finrank_self]
    omega

/-- Literal disproof of the universally quantified backward implication for maximal varieties
annihilating Cullis's determinant on nonempty affine subspaces. -/
theorem thm_MaxDimKEvenAltSumZero_literal_disproof :
    ¬ ∀ (n k : ℕ) (F : Type) [Field F]
        (K : AffineSubspace F (Matrix (Fin n) (Fin k) F)),
        k + 2 ≤ n →
        (K : Set (Matrix (Fin n) (Fin k) F)).Nonempty →
        (Odd k ∧ ∀ X ∈ K, altRowSum X = 0) →
        (∀ X ∈ K, X.cullisDet = 0) ∧ affineCodim K = k := by
  intro h
  obtain ⟨hnk, hk, _, halt, hcod⟩ := thm_mainthm1_positive_dim_counterexample
  exact hcod (h 5 3 ℚ _ hnk ⟨0, self_mem_mk' _ _⟩ ⟨hk, halt⟩).2

/-- Literal disproof of the universally quantified backward implication for translates
`AffineSubspace.mk' A V` of linear subspaces annihilating Cullis's determinant. -/
theorem thm_mainthm1_literal_disproof :
    ¬ ∀ (n k : ℕ) (F : Type) [Field F]
        (V : Submodule F (Matrix (Fin n) (Fin k) F))
        (A : Matrix (Fin n) (Fin k) F),
        k + 2 ≤ n →
        (Odd k ∧ ∀ X ∈ AffineSubspace.mk' A V, altRowSum X = 0) →
        (∀ X ∈ AffineSubspace.mk' A V, X.cullisDet = 0) ∧
          affineCodim (AffineSubspace.mk' A V) = k := by
  intro h
  obtain ⟨hnk, hk, _, halt, hcod⟩ := thm_mainthm1_positive_dim_counterexample
  exact hcod (h 5 3 ℚ _ 0 hnk ⟨hk, halt⟩).2

/-- Literal disproof showing that restricting a consistent proper linear system to an arbitrary
nonempty full-row-rank subset of rows need not preserve its solution affine subspace. -/
theorem cor_arbitraryFullRank_literal_disproof :
    ¬ ∀ (m n : ℕ) (F : Type) [Field F]
        (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F) (R : Finset (Fin m)),
        (solAffineSubspace A b : Set (Fin n → F)).Nonempty →
        solAffineSubspace A b ≠ ⊤ →
        R.Nonempty →
        (A.submatrix (fun i : R ↦ (i : Fin m)) id).rank = R.card →
        solAffineSubspace A b =
          solAffineSubspace (A.submatrix (fun i : R ↦ (i : Fin m)) id)
            (fun i : R ↦ b i) := by
  intro h
  obtain ⟨hne, htop, hR, hrank, hne_sol⟩ := cor_arbitraryFullRank_counterexample
  exact hne_sol (h 2 2 ℚ 1 0 {0} hne htop hR hrank)

/-- Literal disproof showing that symmetric-difference cobasis exchange in a reduced equational
representation fails when `e_new = e_old` is not excluded. -/
theorem alsReducedBNonzeroExchange_literal_disproof :
    ¬ ∀ (m n : ℕ) (F : Type) [Field F]
        (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F) (B : Set (Fin n))
        (i : Fin m) (e_old e_new : Fin n),
        (solAffineSubspace A b : Set (Fin n → F)).Nonempty →
        (solAffineSubspace A b).direction.realizedMatroid✶.IsBase B →
        IsReducedForCobasis A B →
        e_old ∈ B → A i e_old ≠ 0 → A i e_new ≠ 0 →
        (solAffineSubspace A b).direction.realizedMatroid✶.IsBase
          (symmDiff B {e_old, e_new}) := by
  intro h
  obtain ⟨hne, hB, hred, h0B, hA00, hnot⟩ := alsReducedBNonzeroExchange_symmDiff_counterexample
  exact hnot (h 1 2 ℚ _ 0 {0} 0 0 0 hne hB hred h0B hA00 hA00)

/-- Companion equivalence to `forall_cullisDet_eq_zero_and_affineCodim_eq_iff`: for `k + 2 ≤ n`
and a nonempty affine subspace `K` of `Matrix (Fin n) (Fin k) F`, `Matrix.cullisDet` vanishes on
`K` with `affineCodim K = k` if and only if `k` is odd, `altRowSum` vanishes on `K`, and
`affineCodim K = k`. -/
theorem forall_cullisDet_eq_zero_and_affineCodim_eq_iff_altRowSum {n k : ℕ} (hnk : k + 2 ≤ n)
    {F : Type*} [Field F] {K : AffineSubspace F (Matrix (Fin n) (Fin k) F)}
    (hne : (K : Set (Matrix (Fin n) (Fin k) F)).Nonempty) :
    ((∀ X ∈ K, X.cullisDet = 0) ∧ affineCodim K = k) ↔
      (Odd k ∧ (∀ X ∈ K, altRowSum X = 0) ∧ affineCodim K = k) := by
  rw [forall_cullisDet_eq_zero_and_affineCodim_eq_iff hnk hne]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro rfl
    refine ⟨fun X hX ↦ (mem_altRowSumZeroSubmodule_iff X).mp hX,
      affineCodim_altRowSumZeroSubmodule (by omega) F⟩
  · rintro ⟨halt, hcod⟩
    have hle : K ≤ (altRowSumZeroSubmodule n k F :
        AffineSubspace F (Matrix (Fin n) (Fin k) F)) := fun X hX ↦
      Submodule.mem_toAffineSubspace.mpr ((mem_altRowSumZeroSubmodule_iff X).mpr (halt X hX))
    exact eq_of_le_of_affineCodim_eq hne hle
      (hcod.trans (affineCodim_altRowSumZeroSubmodule (by omega) F).symm)

/-- Sharpness witness at `(n, k) = (2, 2)` over `ℚ` showing that `k + 2 ≤ n` cannot be relaxed to
`n = k`: the codimension-`2` subspace `K' = matrixColSlice 0 0` of `2 × 2` matrices with zero first
column annihilates `Matrix.cullisDet`, yet admits no common nonzero left nullvector. -/
theorem remark_n_eq_k_sharpness :
    let K' : AffineSubspace ℚ (Matrix (Fin 2) (Fin 2) ℚ) := matrixColSlice (0 : Fin 2) 0
    (K' : Set (Matrix (Fin 2) (Fin 2) ℚ)).Nonempty ∧
      affineCodim K' = 2 ∧
      (∀ X ∈ K', X.cullisDet = 0) ∧
      ¬ ∃ z : Fin 2 → ℚ, z ≠ 0 ∧ ∀ X ∈ K', z ᵥ* X = 0 := by
  intro K'
  have hne : (K' : Set (Matrix (Fin 2) (Fin 2) ℚ)).Nonempty :=
    ⟨0, fun _ ↦ rfl⟩
  let L : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun X i ↦ X i 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hK'_eq : K' = (LinearMap.ker L : AffineSubspace ℚ (Matrix (Fin 2) (Fin 2) ℚ)) := by
    ext X
    simp only [K', mem_matrixColSlice_iff, Submodule.mem_toAffineSubspace, LinearMap.mem_ker,
      funext_iff, Pi.zero_apply]
    rfl
  have hsurj : LinearMap.range L = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    refine ⟨Matrix.of fun i j ↦ if j = 0 then v i else 0, ?_⟩
    ext i
    change (if (0 : Fin 2) = 0 then v i else 0) = v i
    simp
  have hcod : affineCodim K' = 2 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    rw [hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self, mul_one] at hrk
    rw [hK'_eq, affineCodim_def, Submodule.toAffineSubspace_direction, Module.finrank_matrix,
      Fintype.card_fin, Module.finrank_self, mul_one]
    omega
  refine ⟨hne, hcod, ?_, ?_⟩
  · intro X hX
    rw [Matrix.cullisDet_self_eq_det]
    exact Matrix.det_eq_zero_of_column_eq_zero 0 hX
  · rintro ⟨z, hzne, hz⟩
    apply hzne
    ext i
    let E : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single i 1 1
    have hE : E ∈ K' := fun r ↦ by
      simp [E]
    have h1 := congrFun (hz E hE) 1
    simpa [E, Matrix.vecMul, dotProduct, Matrix.single_apply] using h1

/-- Sharpness witness at `(n, k) = (3, 2)` over `ℚ` showing that `k + 2 ≤ n` cannot be relaxed to
`n = k + 1`: the codimension-`2` subspace `K''` of `3 × 2` matrices with constant first column
annihilates `Matrix.cullisDet`, yet admits no common nonzero left nullvector. -/
theorem remark_n_eq_k_add_one_sharpness :
    let V'' : Submodule ℚ (Matrix (Fin 3) (Fin 2) ℚ) :=
      { carrier := {X | X 0 0 = X 1 0 ∧ X 1 0 = X 2 0}
        add_mem' := fun {X Y} hX hY ↦
          ⟨by simp [hX.1, hY.1], by simp [hX.2, hY.2]⟩
        zero_mem' := ⟨rfl, rfl⟩
        smul_mem' := fun c {X} hX ↦
          ⟨by simp [hX.1], by simp [hX.2]⟩ }
    let K'' : AffineSubspace ℚ (Matrix (Fin 3) (Fin 2) ℚ) := V''
    (K'' : Set (Matrix (Fin 3) (Fin 2) ℚ)).Nonempty ∧
      affineCodim K'' = 2 ∧
      (∀ X ∈ K'', X.cullisDet = 0) ∧
      ¬ ∃ z : Fin 3 → ℚ, z ≠ 0 ∧ ∀ X ∈ K'', z ᵥ* X = 0 := by
  intro V'' K''
  have hne : (K'' : Set (Matrix (Fin 3) (Fin 2) ℚ)).Nonempty :=
    ⟨0, V''.zero_mem⟩
  let L : Matrix (Fin 3) (Fin 2) ℚ →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun X ↦ ![X 0 0 - X 1 0, X 1 0 - X 2 0]
      map_add' := fun X Y ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c X ↦ by
        ext i
        fin_cases i <;> simp <;> ring }
  have hV''_eq : V'' = LinearMap.ker L := by
    ext X
    simp only [V'', Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, LinearMap.mem_ker, L, LinearMap.coe_mk, AddHom.coe_mk, funext_iff,
      Fin.forall_fin_two, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_zero]
  have hsurj : LinearMap.range L = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    refine ⟨Matrix.of ![![v 0 + v 1, 0], ![v 1, 0], ![0, 0]], ?_⟩
    ext i
    fin_cases i <;> simp [L]
  have hcod : affineCodim K'' = 2 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    rw [hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_matrix, Fintype.card_fin,
      Fintype.card_fin, Module.finrank_self, mul_one] at hrk
    rw [affineCodim_def, Submodule.toAffineSubspace_direction, hV''_eq, Module.finrank_matrix,
      Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]
    omega
  refine ⟨hne, hcod, ?_, ?_⟩
  · intro X hX
    have h01 : X 0 0 = X 1 0 := hX.1
    have h12 : X 1 0 = X 2 0 := hX.2
    rw [Matrix.cullisDet_eq_laplace_col X 0, Fin.sum_univ_three]
    simp only [Matrix.cullisDet_one_col, Fin.sum_univ_two, Matrix.submatrix_apply, Fin.val_zero,
      Fin.val_one, Fin.val_two, add_zero, pow_zero, one_mul, pow_one, neg_mul, Fin.succAbove]
    rw [← h01, ← h12, ← h01]
    norm_num
    ring
  · rintro ⟨z, hzne, hz⟩
    apply hzne
    ext i
    let E : Matrix (Fin 3) (Fin 2) ℚ := Matrix.single i 1 1
    have hE : E ∈ K'' := by
      change E 0 0 = E 1 0 ∧ E 1 0 = E 2 0
      simp [E]
    have h1 := congrFun (hz E hE) 1
    simpa [E, Matrix.vecMul, dotProduct, Matrix.single_apply] using h1


end Papers.arxiv_2512_21098
