module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaromir Viswanathan, Olivier Adjoua, César
   Feniou, Siwar Badreddine, Jean-Philip Piquemal, "An Optimal Framework for Constructing
   Lie-Algebra Generator Pools: Application to Variational Quantum Eigensolvers for Chemistry",
   arXiv:2511.22593v1, https://arxiv.org/abs/2511.22593,
   DOI: https://doi.org/10.1038/s42005-026-02879-y. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2511_22593.GammaCongruence
public import Papers.arxiv_2511_22593.LiePrelims
public import Papers.arxiv_2511_22593.LowerBound
public import Papers.arxiv_2511_22593.PauliStrings

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# Formal Refutations of Theorems 18, 19, and Corollary 20 (`main.tex:393-426`)

This module constructs the 7-element weight-`≤ 2` odd-`Y` path-`P_7` pool `so8PathPool` inside
`so(8) ⊊ su(8)` and proves `0`-sorry disproofs under standard Lean axioms of the converse / `iff`
characterization claims of Viswanathan–Adjoua–Feniou–Badreddine–Piquemal (`arXiv:2511.22593`):

- `theorem_1_mcp_congruence_refuted`: refutes **Theorem 18** (`theorem:1`, `main.tex:393-405`).
- `theorem_2_rank_characterization_refuted`: refutes **Theorem 19** (`theorem:2`,
  `main.tex:409-417`).
- `corollary_rank_complete_refuted` and `corollary_rank_complete_refuted_two_qubits`: refute
  **Corollary 20** (`main.tex:419-426`) on `su(8)` (equal cardinality `7`) and on `su(4)` (`4` vs
  `5`).
- `congruent_not_contractionReachable_two_qubits`: proves that binary matrix congruence is strictly
  coarser than anti-commuting pairwise contraction reachability (`P_4` vs `2K_2` on 2 qubits).
-/

public section

namespace Papers.arxiv_2511_22593

open Matrix Finset Module

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Anti-commutation graph and the 7-element odd-`Y` path-`P_7` pool -/

section So8Counterexample

/-- The anti-commutation graph of a pool `P` as a `SimpleGraph (Fin m)` whose edges record
`Γ_P(i, j) = 1` (i.e., `[P i, P j] ≠ 0`). -/
def gammaGraph {N m : ℕ} (P : Fin m → Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    SimpleGraph (Fin m) where
  Adj i j := gammaMatrix P i j = 1
  symm := ⟨fun i j h ↦ by
    have hs := congrFun₂ (gammaMatrix_isSymm P) j i
    simpa [transpose_apply, h] using hs.symm⟩
  loopless := ⟨fun i h ↦ by
    rw [gammaMatrix_diag] at h
    exact zero_ne_one h⟩

/-- Binary vectors of the 7-element weight-`≤ 2` odd-`Y` path-`P_7` pool
`{YII, ZYI, YIZ, IIY, IYZ, YZI, IYI}` inside `so(8) ⊊ su(8)`. -/
@[expose] def so8PathVecs : Fin 7 → PauliVec 3 :=
  ![![1, 0, 0, 1, 0, 0],
    ![0, 1, 0, 1, 1, 0],
    ![1, 0, 0, 1, 0, 1],
    ![0, 0, 1, 0, 0, 1],
    ![0, 1, 0, 0, 1, 1],
    ![1, 0, 0, 1, 1, 0],
    ![0, 1, 0, 0, 1, 0]]

/-- The 7-element odd-`Y` path-`P_7` Pauli generator pool. -/
noncomputable def so8PathPool : Fin 7 → Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  fun i ↦ skewPauli 3 (so8PathVecs i)

/-- The 7-element `Finset` of `so8PathPool` generators. -/
noncomputable def so8PathFinset : Finset (Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) :=
  Finset.univ.image so8PathPool

/-- The indexing `so8PathPool` is injective. -/
theorem so8PathPool_injective : Function.Injective so8PathPool := by
  intro i j h
  have hv : so8PathVecs i = so8PathVecs j := skewPauli_injective 3 h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hv; decide)

/-- `so8PathFinset` has cardinality `7`. -/
theorem so8PathFinset_card : so8PathFinset.card = 7 := by
  rw [so8PathFinset, Finset.card_image_of_injective _ so8PathPool_injective, Finset.card_fin]

/-- Every generator of `so8PathPool` lies in `i P_3^*`. -/
theorem so8PathPool_mem_skewPauliStar (i : Fin 7) : so8PathPool i ∈ skewPauliStar 3 :=
  skewPauli_mem_skewPauliStar (by fin_cases i <;> decide)

/-- The anti-commutation graph of `so8PathPool` is the exact 7-vertex path graph `P_7`. -/
theorem so8PathPool_gammaMatrix_eq_path (i j : Fin 7) :
    gammaMatrix so8PathPool i j = if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0 := by
  change gammaMatrix (fun k ↦ skewPauli 3 (so8PathVecs k)) i j = _
  rw [gammaMatrix_skewPauli_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- The anti-commutation graph of `so8PathPool` is connected. -/
theorem so8PathPool_gammaGraph_connected : (gammaGraph so8PathPool).Connected := by
  refine SimpleGraph.Connected.mk fun i j ↦ ?_
  have hreach0 : ∀ k : Fin 7, (gammaGraph so8PathPool).Reachable 0 k := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      have hadj : (gammaGraph so8PathPool).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
        change gammaMatrix so8PathPool ⟨k, by omega⟩ ⟨k + 1, hk⟩ = 1
        rw [so8PathPool_gammaMatrix_eq_path]
        simp
      exact (ih (by omega)).trans hadj.reachable
  exact (hreach0 i).symm.trans (hreach0 j)

/-- The binary vectors of `so8PathPool` span all of `𝔽₂^6`. -/
theorem so8PathVecs_span_top : Submodule.span (ZMod 2) (Set.range so8PathVecs) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  let W := Submodule.span (ZMod 2) (Set.range so8PathVecs)
  have hmem : ∀ i : Fin 7, so8PathVecs i ∈ W := fun i ↦ Submodule.subset_span ⟨i, rfl⟩
  have he5 : Pi.single (5 : Fin 6) (1 : ZMod 2) ∈ W := by
    rw [show Pi.single (5 : Fin 6) (1 : ZMod 2) = so8PathVecs 0 + so8PathVecs 2 by decide]
    exact W.add_mem (hmem 0) (hmem 2)
  have he3 : Pi.single (3 : Fin 6) (1 : ZMod 2) ∈ W := by
    rw [show Pi.single (3 : Fin 6) (1 : ZMod 2) = so8PathVecs 1 + so8PathVecs 6 by decide]
    exact W.add_mem (hmem 1) (hmem 6)
  have he4 : Pi.single (4 : Fin 6) (1 : ZMod 2) ∈ W := by
    rw [show Pi.single (4 : Fin 6) (1 : ZMod 2) = so8PathVecs 5 + so8PathVecs 0 by decide]
    exact W.add_mem (hmem 5) (hmem 0)
  have he0 : Pi.single (0 : Fin 6) (1 : ZMod 2) ∈ W := by
    rw [show Pi.single (0 : Fin 6) (1 : ZMod 2) =
      so8PathVecs 0 + (so8PathVecs 1 + so8PathVecs 6) by decide]
    exact W.add_mem (hmem 0) (W.add_mem (hmem 1) (hmem 6))
  have he1 : Pi.single (1 : Fin 6) (1 : ZMod 2) ∈ W := by
    rw [show Pi.single (1 : Fin 6) (1 : ZMod 2) =
      so8PathVecs 6 + (so8PathVecs 5 + so8PathVecs 0) by decide]
    exact W.add_mem (hmem 6) (W.add_mem (hmem 5) (hmem 0))
  have he2 : Pi.single (2 : Fin 6) (1 : ZMod 2) ∈ W := by
    rw [show Pi.single (2 : Fin 6) (1 : ZMod 2) =
      so8PathVecs 3 + (so8PathVecs 0 + so8PathVecs 2) by decide]
    exact W.add_mem (hmem 3) (W.add_mem (hmem 0) (hmem 2))
  have hx : x = ∑ k : Fin 6, x k • Pi.single k (1 : ZMod 2) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]
  refine W.sum_mem fun k _ ↦ W.smul_mem _ ?_
  fin_cases k <;> assumption

/-- The `Γ`-matrix of `so8PathPool` has rank `6` over `𝔽₂`. -/
theorem so8PathPool_gammaMatrix_rank : (gammaMatrix so8PathPool).rank = 6 :=
  gammaMatrix_rank_eq_two_mul_of_span_eq_top so8PathVecs_span_top

/-- The `Γ`-matrices of `so8PathPool` and `su8MCP` are congruent over `𝔽₂`. -/
theorem so8PathPool_gammaMatrix_congruent_su8MCP :
    MatrixCongruent (gammaMatrix so8PathPool) (gammaMatrix su8MCP) := by
  rw [matrixCongruent_iff_rank_eq (gammaMatrix_isSymm _) (gammaMatrix_diag _)
    (gammaMatrix_isSymm _) (gammaMatrix_diag _),
    so8PathPool_gammaMatrix_rank, su8MCP_gammaMatrix_rank]

/-- Every generator in `so8PathPool` has `yCount = 1` (odd), so `lieClosure ℝ (range so8PathPool)`
is contained in `so(8) ⊊ su(8)`; hence `so8PathPool` is NOT complete for `su(8)`. -/
theorem so8PathPool_not_complete :
    ¬ IsCompletePool ℝ (specialUnitaryLieAlgebra 3) (Set.range so8PathPool) := by
  intro hcomp
  have hsub_so : Set.range so8PathPool ⊆ (specialOrthogonalLieAlgebra 3 : Set _) := by
    rintro _ ⟨i, rfl⟩
    change skewPauli 3 (so8PathVecs i) ∈ specialOrthogonalLieAlgebra 3
    rw [skewPauli_mem_specialOrthogonal_iff]
    have hy : yCount (so8PathVecs i) = 1 := by fin_cases i <;> decide
    rw [hy]
    exact odd_one
  have hle_so : lieClosure ℝ (Set.range so8PathPool) ≤
      (specialOrthogonalLieAlgebra 3 : Submodule ℝ _) := by
    rw [lieClosure_eq_lieSpan]
    exact LieSubalgebra.lieSpan_le.mpr hsub_so
  let z0 : PauliVec 3 := ![0, 0, 0, 1, 0, 0]
  have hz0_su : skewPauli 3 z0 ∈ specialUnitaryLieAlgebra 3 :=
    skewPauli_mem_specialUnitary (by decide)
  have hz0_so : skewPauli 3 z0 ∈ specialOrthogonalLieAlgebra 3 := by
    apply hle_so
    rw [hcomp.lieClosure_eq]
    exact hz0_su
  rw [skewPauli_mem_specialOrthogonal_iff] at hz0_so
  have hy0 : yCount z0 = 0 := by decide
  rw [hy0] at hz0_so
  exact Nat.not_odd_zero hz0_so

private lemma exclude_by_hyperplane (k : Fin 7) (d : PauliVec 3)
    (hrest : ∀ j : Fin 7, j ≠ k → d ⬝ᵥ so8PathVecs j = 0)
    (hk : d ⬝ᵥ so8PathVecs k = 1) :
    so8PathPool k ∉ lieClosure ℝ (Set.range so8PathPool \ {so8PathPool k}) := by
  refine skewPauli_not_mem_lieClosure_of_closed_pred (fun u ↦ d ⬝ᵥ u = 0) ?_ ?_ ?_
  · intro u w hu hw _
    rw [dotProduct_add, hu, hw, add_zero]
  · rintro _ ⟨⟨j, rfl⟩, hne⟩
    have hjk : j ≠ k := fun h ↦ hne (by subst h; rfl)
    exact ⟨so8PathVecs j, hrest j hjk, rfl⟩
  · rw [hk]; exact one_ne_zero

/-- `so8PathPool` is **Lie-independent** (no generator lies in the Lie closure of the remaining 6),
and therefore **bracket-independent** (`Definition 16`). -/
theorem so8PathPool_isLieIndependent : IsLieIndependent ℝ (Set.range so8PathPool) := by
  rw [isLieIndependent_iff]
  rintro _ ⟨k, rfl⟩
  fin_cases k
  · -- `k = 0`: remaining 6 form path `P_6` (`1..6`), closed under interval sums.
    let u : Fin 6 → PauliVec 3 := fun r ↦ so8PathVecs r.succ
    have hpath : ∀ a b : Fin 6,
        pauliSymp (u a) (u b) = if a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 then 1 else 0 := by
      intro a b; fin_cases a <;> fin_cases b <;> decide
    refine skewPauli_not_mem_lieClosure_of_closed_pred
      (fun x ↦ ∃ p q : ℕ, p < q ∧ q ≤ 6 ∧ x = pathIntervalSum u p q)
      (pathIntervalSums_closed hpath) ?_ ?_
    · rintro _ ⟨⟨j, rfl⟩, hne⟩
      have hj0 : j ≠ 0 := fun h ↦ hne (by subst h; rfl)
      let r : Fin 6 := ⟨j.1 - 1, by omega⟩
      have hju : so8PathVecs j = u r := by
        dsimp [u, r]; congr 1; ext; dsimp; omega
      refine ⟨so8PathVecs j, ⟨r.1, r.1 + 1, by omega, by omega, ?_⟩, rfl⟩
      rw [hju, pathIntervalSum_singleton]
    · rintro ⟨p, q, hpq, hq, heq⟩
      have hbad : ∀ p' q' : Fin 7, p'.1 < q'.1 → so8PathVecs 0 ≠ pathIntervalSum u p'.1 q'.1 := by
        intro p' q' hpq'
        fin_cases p' <;> fin_cases q' <;>
          first | (exfalso; revert hpq'; decide) | decide
      exact hbad ⟨p, by omega⟩ ⟨q, by omega⟩ hpq heq
  · exact exclude_by_hyperplane 1 ![1, 0, 0, 1, 0, 0]
      (by intro j hj; fin_cases j <;> first | (exfalso; exact hj rfl) | decide) (by decide)
  · -- `k = 2`: splits into commuting blocks `W₁ = span{v₀, v₁}` and `W₂ = span{v₃, v₄, v₅, v₆}`.
    let W₁ := Submodule.span (ZMod 2) ({so8PathVecs 0, so8PathVecs 1} : Set (PauliVec 3))
    let W₂ := Submodule.span (ZMod 2)
      ({so8PathVecs 3, so8PathVecs 4, so8PathVecs 5, so8PathVecs 6} : Set (PauliVec 3))
    have hW₁_d : ∀ u ∈ W₁, (![0, 0, 0, 0, 0, 1] : PauliVec 3) ⬝ᵥ u = 0 := by
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · intro x hx; rcases hx with rfl | rfl <;> decide
      · simp
      · intro x y _ _ hx hy; rw [dotProduct_add, hx, hy, add_zero]
      · intro c x _ hx; rw [dotProduct_smul, smul_eq_mul, hx, mul_zero]
    have hW₂_d : ∀ w ∈ W₂, (![1, 1, 0, 0, 1, 0] : PauliVec 3) ⬝ᵥ w = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> decide
      · simp
      · intro x y _ _ hx hy; rw [dotProduct_add, hx, hy, add_zero]
      · intro c x _ hx; rw [dotProduct_smul, smul_eq_mul, hx, mul_zero]
    have hW_orth : ∀ u ∈ W₁, ∀ w ∈ W₂, pauliSymp u w = 0 := by
      intro u hu w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · intro y hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> decide
        · exact pauliSymp_zero_right _
        · intro y₁ y₂ _ _ h1 h2; rw [pauliSymp_add_right, h1, h2, add_zero]
        · intro c y _ hy; rw [pauliSymp_smul_right, hy, mul_zero]
      · exact pauliSymp_zero_left _
      · intro x₁ x₂ _ _ h1 h2; rw [pauliSymp_add_left, h1, h2, add_zero]
      · intro c x _ hx; rw [pauliSymp_smul_left, hx, mul_zero]
    refine skewPauli_not_mem_lieClosure_of_closed_pred (fun u ↦ u ∈ W₁ ∨ u ∈ W₂) ?_ ?_ ?_
    · intro u w hu hw h1
      rcases hu with hu₁ | hu₂ <;> rcases hw with hw₁ | hw₂
      · exact Or.inl (W₁.add_mem hu₁ hw₁)
      · exfalso; rw [hW_orth u hu₁ w hw₂] at h1; exact zero_ne_one h1
      · exfalso; rw [pauliSymp_comm, hW_orth w hw₁ u hu₂] at h1; exact zero_ne_one h1
      · exact Or.inr (W₂.add_mem hu₂ hw₂)
    · rintro _ ⟨⟨j, rfl⟩, hne⟩
      have hj2 : j ≠ 2 := fun h ↦ hne (by subst h; rfl)
      refine ⟨so8PathVecs j, ?_, rfl⟩
      fin_cases j
      · exact Or.inl (Submodule.subset_span (by simp))
      · exact Or.inl (Submodule.subset_span (by simp))
      · exact absurd rfl hj2
      · exact Or.inr (Submodule.subset_span (by simp))
      · exact Or.inr (Submodule.subset_span (by simp))
      · exact Or.inr (Submodule.subset_span (by simp))
      · exact Or.inr (Submodule.subset_span (by simp))
    · rintro (h1 | h2)
      · have := hW₁_d _ h1; revert this; decide
      · have := hW₂_d _ h2; revert this; decide
  · exact exclude_by_hyperplane 3 ![0, 0, 1, 0, 0, 0]
      (by intro j hj; fin_cases j <;> first | (exfalso; exact hj rfl) | decide) (by decide)
  · -- `k = 4`: splits into commuting blocks `W₁ = span{v₀, v₁, v₂, v₃}` and `W₂ = span{v₅, v₆}`.
    let W₁ := Submodule.span (ZMod 2)
      ({so8PathVecs 0, so8PathVecs 1, so8PathVecs 2, so8PathVecs 3} : Set (PauliVec 3))
    let W₂ := Submodule.span (ZMod 2) ({so8PathVecs 5, so8PathVecs 6} : Set (PauliVec 3))
    have hW₁_d : ∀ u ∈ W₁, (![1, 1, 0, 1, 0, 0] : PauliVec 3) ⬝ᵥ u = 0 := by
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> decide
      · simp
      · intro x y _ _ hx hy; rw [dotProduct_add, hx, hy, add_zero]
      · intro c x _ hx; rw [dotProduct_smul, smul_eq_mul, hx, mul_zero]
    have hW₂_d : ∀ w ∈ W₂, (![0, 0, 0, 0, 0, 1] : PauliVec 3) ⬝ᵥ w = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · intro x hx; rcases hx with rfl | rfl <;> decide
      · simp
      · intro x y _ _ hx hy; rw [dotProduct_add, hx, hy, add_zero]
      · intro c x _ hx; rw [dotProduct_smul, smul_eq_mul, hx, mul_zero]
    have hW_orth : ∀ u ∈ W₁, ∀ w ∈ W₂, pauliSymp u w = 0 := by
      intro u hu w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · intro y hy
          rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl <;> decide
        · exact pauliSymp_zero_right _
        · intro y₁ y₂ _ _ h1 h2; rw [pauliSymp_add_right, h1, h2, add_zero]
        · intro c y _ hy; rw [pauliSymp_smul_right, hy, mul_zero]
      · exact pauliSymp_zero_left _
      · intro x₁ x₂ _ _ h1 h2; rw [pauliSymp_add_left, h1, h2, add_zero]
      · intro c x _ hx; rw [pauliSymp_smul_left, hx, mul_zero]
    refine skewPauli_not_mem_lieClosure_of_closed_pred (fun u ↦ u ∈ W₁ ∨ u ∈ W₂) ?_ ?_ ?_
    · intro u w hu hw h1
      rcases hu with hu₁ | hu₂ <;> rcases hw with hw₁ | hw₂
      · exact Or.inl (W₁.add_mem hu₁ hw₁)
      · exfalso; rw [hW_orth u hu₁ w hw₂] at h1; exact zero_ne_one h1
      · exfalso; rw [pauliSymp_comm, hW_orth w hw₁ u hu₂] at h1; exact zero_ne_one h1
      · exact Or.inr (W₂.add_mem hu₂ hw₂)
    · rintro _ ⟨⟨j, rfl⟩, hne⟩
      have hj4 : j ≠ 4 := fun h ↦ hne (by subst h; rfl)
      refine ⟨so8PathVecs j, ?_, rfl⟩
      fin_cases j
      · exact Or.inl (Submodule.subset_span (by simp))
      · exact Or.inl (Submodule.subset_span (by simp))
      · exact Or.inl (Submodule.subset_span (by simp))
      · exact Or.inl (Submodule.subset_span (by simp))
      · exact absurd rfl hj4
      · exact Or.inr (Submodule.subset_span (by simp))
      · exact Or.inr (Submodule.subset_span (by simp))
    · rintro (h1 | h2)
      · have := hW₁_d _ h1; revert this; decide
      · have := hW₂_d _ h2; revert this; decide
  · exact exclude_by_hyperplane 5 ![0, 1, 0, 0, 1, 0]
      (by intro j hj; fin_cases j <;> first | (exfalso; exact hj rfl) | decide) (by decide)
  · -- `k = 6`: remaining 6 form path `P_6` (`0..5`), closed under interval sums.
    let u : Fin 6 → PauliVec 3 := fun r ↦ so8PathVecs r.castSucc
    have hpath : ∀ a b : Fin 6,
        pauliSymp (u a) (u b) = if a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 then 1 else 0 := by
      intro a b; fin_cases a <;> fin_cases b <;> decide
    refine skewPauli_not_mem_lieClosure_of_closed_pred
      (fun x ↦ ∃ p q : ℕ, p < q ∧ q ≤ 6 ∧ x = pathIntervalSum u p q)
      (pathIntervalSums_closed hpath) ?_ ?_
    · rintro _ ⟨⟨j, rfl⟩, hne⟩
      have hj6 : j ≠ 6 := fun h ↦ hne (by subst h; rfl)
      let r : Fin 6 := ⟨j.1, by omega⟩
      have hju : so8PathVecs j = u r := by dsimp [u, r]
      refine ⟨so8PathVecs j, ⟨r.1, r.1 + 1, by omega, by omega, ?_⟩, rfl⟩
      rw [hju, pathIntervalSum_singleton]
    · rintro ⟨p, q, hpq, hq, heq⟩
      have hbad : ∀ p' q' : Fin 7, p'.1 < q'.1 → so8PathVecs 6 ≠ pathIntervalSum u p'.1 q'.1 := by
        intro p' q' hpq'
        fin_cases p' <;> fin_cases q' <;>
          first | (exfalso; revert hpq'; decide) | decide
      exact hbad ⟨p, by omega⟩ ⟨q, by omega⟩ hpq heq

/-- `so8PathPool` is bracket-independent (`Definition 16`). -/
theorem so8PathPool_isBracketIndependent : IsBracketIndependent (Set.range so8PathPool) :=
  so8PathPool_isLieIndependent.isBracketIndependent

end So8Counterexample

/-! ### Formal Disproofs of Theorems 18, 19, and Corollary 20 (`main.tex:393-426`) -/

section Case2Refutations

/-- **Formal refutation of Theorem 18 (`theorem:1`, MCP Congruence Theorem, `main.tex:393-405`)**:
even for `g = su(8)` (`N = 3`), with an injective 7-element Pauli MCP `A` of `su(8)` and an
injective 7-element Pauli pool `A' ⊆ i P_3^* ∩ su(8)` that is Lie-independent, bracket-independent,
has a connected anti-commutation graph, spans all of `𝔽₂^6`, and satisfies
`MatrixCongruent (gammaMatrix A') (gammaMatrix A)`, the pool `A'` is NOT complete (and hence NOT
an MCP) for `su(8)`. -/
theorem theorem_1_mcp_congruence_refuted :
    ¬ (∀ (N m : ℕ) (g : LieSubalgebra ℝ (Matrix (Fin N → Bool) (Fin N → Bool) ℂ))
        (A A' : Fin m → Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
        Function.Injective A → Function.Injective A' →
        (∀ i, A' i ∈ skewPauliStar N) →
        (Set.range A' ⊆ (g : Set _)) →
        IsMinimalCompletePoolIn ℝ g (skewPauliStar N) (Finset.univ.image A) →
        IsBracketIndependent (Set.range A') →
        IsLieIndependent ℝ (Set.range A') →
        (gammaGraph A').Connected →
        MatrixCongruent (gammaMatrix A') (gammaMatrix A) →
        IsMinimalCompletePoolIn ℝ g (skewPauliStar N) (Finset.univ.image A')) := by
  intro hclaim
  have hsub : Set.range so8PathPool ⊆ (specialUnitaryLieAlgebra 3 : Set _) := by
    rintro _ ⟨i, rfl⟩
    exact skewPauliStar_subset_specialUnitary 3 (so8PathPool_mem_skewPauliStar i)
  have hmcp' := hclaim 3 7 (specialUnitaryLieAlgebra 3) su8MCP so8PathPool
    su8MCP_injective so8PathPool_injective so8PathPool_mem_skewPauliStar hsub
    (su8MCPFinset_eq ▸ su8MCP_isMCP) so8PathPool_isBracketIndependent
    so8PathPool_isLieIndependent so8PathPool_gammaGraph_connected
    so8PathPool_gammaMatrix_congruent_su8MCP
  have hcoe : (so8PathFinset : Set _) = Set.range so8PathPool := by
    simp [so8PathFinset, Finset.coe_image]
  exact so8PathPool_not_complete (by rw [← hcoe]; exact hmcp'.isCompletePool)

/-- **Formal refutation of Theorem 19 (`theorem:2`, Characterizing `A` via Matrix Rank,
`main.tex:409-417`)**: matching `rank(Γ_A) = rank(Γ_{A'})` and `|A| = |A'|` for a
bracket-independent (even Lie-independent, connected, full-`𝔽₂`-span) Pauli pool
`A' ⊆ i P_3^* ∩ su(8)` does NOT imply that `A'` is an MCP (or even complete) for `su(8)`. -/
theorem theorem_2_rank_characterization_refuted :
    ¬ (∀ (N m₁ m₂ : ℕ) (g : LieSubalgebra ℝ (Matrix (Fin N → Bool) (Fin N → Bool) ℂ))
        (A : Fin m₁ → Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
        (A' : Fin m₂ → Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
        Function.Injective A → Function.Injective A' →
        (∀ i, A' i ∈ skewPauliStar N) →
        (Set.range A' ⊆ (g : Set _)) →
        IsMinimalCompletePoolIn ℝ g (skewPauliStar N) (Finset.univ.image A) →
        IsBracketIndependent (Set.range A') →
        IsLieIndependent ℝ (Set.range A') →
        (gammaGraph A').Connected →
        ((gammaMatrix A).rank = (gammaMatrix A').rank ∧ m₁ = m₂) →
        IsMinimalCompletePoolIn ℝ g (skewPauliStar N) (Finset.univ.image A')) := by
  intro hclaim
  have hsub : Set.range so8PathPool ⊆ (specialUnitaryLieAlgebra 3 : Set _) := by
    rintro _ ⟨i, rfl⟩
    exact skewPauliStar_subset_specialUnitary 3 (so8PathPool_mem_skewPauliStar i)
  have hmcp' := hclaim 3 7 7 (specialUnitaryLieAlgebra 3) su8MCP so8PathPool
    su8MCP_injective so8PathPool_injective so8PathPool_mem_skewPauliStar hsub
    (su8MCPFinset_eq ▸ su8MCP_isMCP) so8PathPool_isBracketIndependent
    so8PathPool_isLieIndependent so8PathPool_gammaGraph_connected
    ⟨by rw [su8MCP_gammaMatrix_rank, so8PathPool_gammaMatrix_rank], rfl⟩
  have hcoe : (so8PathFinset : Set _) = Set.range so8PathPool := by
    simp [so8PathFinset, Finset.coe_image]
  exact so8PathPool_not_complete (by rw [← hcoe]; exact hmcp'.isCompletePool)

/-- **Formal refutation of Corollary 20 (`main.tex:419-426`)**: equal `Γ`-rank with a known MCP
does NOT imply that a bracket-independent (even Lie-independent, connected, same-cardinality)
Pauli pool `A' ⊆ i P_3^* ∩ su(8)` is a Complete Pool for `su(8)`. -/
theorem corollary_rank_complete_refuted :
    ¬ (∀ (N m₁ m₂ : ℕ) (g : LieSubalgebra ℝ (Matrix (Fin N → Bool) (Fin N → Bool) ℂ))
        (A : Fin m₁ → Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
        (A' : Fin m₂ → Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
        Function.Injective A → Function.Injective A' →
        (∀ i, A' i ∈ skewPauliStar N) →
        (Set.range A' ⊆ (g : Set _)) →
        IsMinimalCompletePoolIn ℝ g (skewPauliStar N) (Finset.univ.image A) →
        IsBracketIndependent (Set.range A') →
        IsLieIndependent ℝ (Set.range A') →
        (gammaGraph A').Connected →
        (gammaMatrix A).rank = (gammaMatrix A').rank →
        IsCompletePool ℝ g (Set.range A')) := by
  intro hclaim
  have hsub : Set.range so8PathPool ⊆ (specialUnitaryLieAlgebra 3 : Set _) := by
    rintro _ ⟨i, rfl⟩
    exact skewPauliStar_subset_specialUnitary 3 (so8PathPool_mem_skewPauliStar i)
  have hcomp' := hclaim 3 7 7 (specialUnitaryLieAlgebra 3) su8MCP so8PathPool
    su8MCP_injective so8PathPool_injective so8PathPool_mem_skewPauliStar hsub
    (su8MCPFinset_eq ▸ su8MCP_isMCP) so8PathPool_isBracketIndependent
    so8PathPool_isLieIndependent so8PathPool_gammaGraph_connected
    (by rw [su8MCP_gammaMatrix_rank, so8PathPool_gammaMatrix_rank])
  exact so8PathPool_not_complete hcomp'

/-! ### Two-qubit illustrations: Corollary 20 on `su(4)` and `P_4` vs `2K_2` contractions -/

/-- The 4-element path-`P_4` Pauli pool `{Z_0, X_0, Z_0 Z_1, X_1}` on 2 qubits (`N = 2`). -/
@[expose] def p4Vecs : Fin 4 → PauliVec 2 :=
  ![![0, 0, 1, 0],
    ![1, 0, 0, 0],
    ![0, 0, 1, 1],
    ![0, 1, 0, 0]]

/-- The 4-element disjoint-pair (`2K_2`) Pauli pool `{Z_0, X_0, Z_1, X_1}` on 2 qubits (`N = 2`). -/
@[expose] def disjoint2K2Vecs : Fin 4 → PauliVec 2 :=
  ![![0, 0, 1, 0],
    ![1, 0, 0, 0],
    ![0, 0, 0, 1],
    ![0, 1, 0, 0]]

/-- The 5-element MCP `{Z_0, X_0, Z_0 Z_1, X_1, Z_1}` for `su(4)` (`N = 2`). -/
@[expose] def su4MCPVecs : Fin 5 → PauliVec 2 :=
  ![![0, 0, 1, 0],
    ![1, 0, 0, 0],
    ![0, 0, 1, 1],
    ![0, 1, 0, 0],
    ![0, 0, 0, 1]]

/-- Two-qubit `P_4` skew Pauli pool. -/
noncomputable def p4Pool : Fin 4 → Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  fun i ↦ skewPauli 2 (p4Vecs i)

/-- Two-qubit `2K_2` skew Pauli pool. -/
noncomputable def disjoint2K2Pool : Fin 4 → Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  fun i ↦ skewPauli 2 (disjoint2K2Vecs i)

/-- Two-qubit 5-element MCP for `su(4)`. -/
noncomputable def su4MCP : Fin 5 → Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  fun i ↦ skewPauli 2 (su4MCPVecs i)

/-- The `Γ`-matrix of `p4Pool` has rank `4` over `𝔽₂`. -/
theorem p4Pool_gammaMatrix_rank : (gammaMatrix p4Pool).rank = 4 := by
  apply gammaMatrix_rank_eq_two_mul_of_span_eq_top
  rw [Submodule.eq_top_iff']
  intro x
  let W := Submodule.span (ZMod 2) (Set.range p4Vecs)
  have hmem : ∀ i : Fin 4, p4Vecs i ∈ W := fun i ↦ Submodule.subset_span ⟨i, rfl⟩
  have he0 : Pi.single (0 : Fin 4) (1 : ZMod 2) ∈ W := Submodule.subset_span ⟨1, by decide⟩
  have he1 : Pi.single (1 : Fin 4) (1 : ZMod 2) ∈ W := Submodule.subset_span ⟨3, by decide⟩
  have he2 : Pi.single (2 : Fin 4) (1 : ZMod 2) ∈ W := Submodule.subset_span ⟨0, by decide⟩
  have he3 : Pi.single (3 : Fin 4) (1 : ZMod 2) ∈ W := by
    rw [show Pi.single (3 : Fin 4) (1 : ZMod 2) = p4Vecs 0 + p4Vecs 2 by decide]
    exact W.add_mem (hmem 0) (hmem 2)
  have hx : x = ∑ k : Fin 4, x k • Pi.single k (1 : ZMod 2) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]
  refine W.sum_mem fun k _ ↦ W.smul_mem _ ?_
  fin_cases k <;> assumption

/-- The `Γ`-matrix of `disjoint2K2Pool` has rank `4` over `𝔽₂`. -/
theorem disjoint2K2Pool_gammaMatrix_rank : (gammaMatrix disjoint2K2Pool).rank = 4 := by
  apply gammaMatrix_rank_eq_two_mul_of_span_eq_top
  rw [Submodule.eq_top_iff']
  intro x
  have hbasis : ∀ k : Fin 4, Pi.single k (1 : ZMod 2) ∈
      Submodule.span (ZMod 2) (Set.range disjoint2K2Vecs) := by
    intro k
    fin_cases k
    · exact Submodule.subset_span ⟨1, by decide⟩
    · exact Submodule.subset_span ⟨3, by decide⟩
    · exact Submodule.subset_span ⟨0, by decide⟩
    · exact Submodule.subset_span ⟨2, by decide⟩
  have hx : x = ∑ k : Fin 4, x k • Pi.single k (1 : ZMod 2) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hbasis k)

/-- **Root-cause separation between `𝔽₂`-congruence and anti-commuting contractions**:
on 2 qubits, `p4Pool` (`P_4`, generating `so(5)` of dimension `10`) and `disjoint2K2Pool`
(`2K_2`, generating `su(2) ⊕ su(2)` of dimension `6`) have congruent `Γ`-matrices over `𝔽₂`
(both have rank `4`), yet `disjoint2K2Pool` is NOT reachable from `p4Pool` by any sequence of
anti-commuting pairwise contractions. -/
theorem congruent_not_contractionReachable_two_qubits :
    MatrixCongruent (gammaMatrix p4Pool) (gammaMatrix disjoint2K2Pool) ∧
      ¬ ContractionReachable p4Pool disjoint2K2Pool := by
  refine ⟨?_, ?_⟩
  · rw [matrixCongruent_iff_rank_eq (gammaMatrix_isSymm _) (gammaMatrix_diag _)
      (gammaMatrix_isSymm _) (gammaMatrix_diag _),
      p4Pool_gammaMatrix_rank, disjoint2K2Pool_gammaMatrix_rank]
  · intro hreach
    have hEq := (prop_contraction_sequence_congruent hreach).1
    have hY0Z1_mem : skewPauli 2 (![1, 0, 1, 1] : PauliVec 2) ∈
        lieClosure ℝ (Set.range p4Pool) := by
      have h1 : skewPauli 2 (p4Vecs 1) ∈ lieClosure ℝ (Set.range p4Pool) :=
        subset_lieClosure _ ⟨1, rfl⟩
      have h2 : skewPauli 2 (p4Vecs 2) ∈ lieClosure ℝ (Set.range p4Pool) :=
        subset_lieClosure _ ⟨2, rfl⟩
      have hsum : p4Vecs 1 + p4Vecs 2 = ![1, 0, 1, 1] := by decide
      rw [← hsum]
      exact skewPauli_add_mem_lieClosure h1 h2 (by decide)
    rw [hEq] at hY0Z1_mem
    let W₀ := Submodule.span (ZMod 2)
      ({disjoint2K2Vecs 0, disjoint2K2Vecs 1} : Set (PauliVec 2))
    let W₁ := Submodule.span (ZMod 2)
      ({disjoint2K2Vecs 2, disjoint2K2Vecs 3} : Set (PauliVec 2))
    have hW₀_d : ∀ u ∈ W₀, (![0, 0, 0, 1] : PauliVec 2) ⬝ᵥ u = 0 := by
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · intro x hx; rcases hx with rfl | rfl <;> decide
      · simp
      · intro x y _ _ hx hy; rw [dotProduct_add, hx, hy, add_zero]
      · intro c x _ hx; rw [dotProduct_smul, smul_eq_mul, hx, mul_zero]
    have hW₁_d : ∀ w ∈ W₁, (![1, 0, 0, 0] : PauliVec 2) ⬝ᵥ w = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · intro x hx; rcases hx with rfl | rfl <;> decide
      · simp
      · intro x y _ _ hx hy; rw [dotProduct_add, hx, hy, add_zero]
      · intro c x _ hx; rw [dotProduct_smul, smul_eq_mul, hx, mul_zero]
    have hW_orth : ∀ u ∈ W₀, ∀ w ∈ W₁, pauliSymp u w = 0 := by
      intro u hu w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · intro y hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
        · exact pauliSymp_zero_right _
        · intro y₁ y₂ _ _ h1 h2; rw [pauliSymp_add_right, h1, h2, add_zero]
        · intro c y _ hy; rw [pauliSymp_smul_right, hy, mul_zero]
      · exact pauliSymp_zero_left _
      · intro x₁ x₂ _ _ h1 h2; rw [pauliSymp_add_left, h1, h2, add_zero]
      · intro c x _ hx; rw [pauliSymp_smul_left, hx, mul_zero]
    have hnot : skewPauli 2 (![1, 0, 1, 1] : PauliVec 2) ∉
        lieClosure ℝ (Set.range disjoint2K2Pool) := by
      refine skewPauli_not_mem_lieClosure_of_closed_pred (fun u ↦ u ∈ W₀ ∨ u ∈ W₁) ?_ ?_ ?_
      · intro u w hu hw h1
        rcases hu with hu₀ | hu₁ <;> rcases hw with hw₀ | hw₁
        · exact Or.inl (W₀.add_mem hu₀ hw₀)
        · exfalso; rw [hW_orth u hu₀ w hw₁] at h1; exact zero_ne_one h1
        · exfalso; rw [pauliSymp_comm, hW_orth w hw₀ u hu₁] at h1; exact zero_ne_one h1
        · exact Or.inr (W₁.add_mem hu₁ hw₁)
      · rintro _ ⟨j, rfl⟩
        refine ⟨disjoint2K2Vecs j, ?_, rfl⟩
        fin_cases j
        · exact Or.inl (Submodule.subset_span (by simp))
        · exact Or.inl (Submodule.subset_span (by simp))
        · exact Or.inr (Submodule.subset_span (by simp))
        · exact Or.inr (Submodule.subset_span (by simp))
      · rintro (h0 | h1)
        · have := hW₀_d _ h0; revert this; decide
        · have := hW₁_d _ h1; revert this; decide
    exact hnot hY0Z1_mem

/-- **Two-qubit refutation of Corollary 20 (`main.tex:419-426`)**: even on `N = 2` qubits for
`su(4)`, the 4-element connected Lie-independent pool `p4Pool` has `rank(Γ) = 4`, matching the
5-element `su(4)` MCP `su4MCP`, yet is NOT complete for `su(4)` (since `4 < 5`). -/
theorem corollary_rank_complete_refuted_two_qubits :
    IsMinimalCompletePoolIn ℝ (specialUnitaryLieAlgebra 2) (skewPauliStar 2)
      (Finset.univ.image su4MCP) ∧
    IsLieIndependent ℝ (Set.range p4Pool) ∧
    IsBracketIndependent (Set.range p4Pool) ∧
    (gammaMatrix su4MCP).rank = (gammaMatrix p4Pool).rank ∧
    ¬ IsCompletePool ℝ (specialUnitaryLieAlgebra 2) (Set.range p4Pool) := by
  have hsu4_inj : Function.Injective su4MCP := by
    intro i j h
    have hv := skewPauli_injective 2 h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hv; decide)
  have hsu4_star : ∀ i : Fin 5, su4MCP i ∈ skewPauliStar 2 :=
    fun i ↦ skewPauli_mem_skewPauliStar (by fin_cases i <;> decide)
  have hsu4_comp : IsCompletePool ℝ (specialUnitaryLieAlgebra 2) (Set.range su4MCP) := by
    rw [isCompletePool_iff_le_of_subset]
    · rw [← span_skewPauliStar_eq_specialUnitary 2, Submodule.span_le]
      let mem : PauliVec 2 → Prop := fun v ↦ skewPauli 2 v ∈ lieClosure ℝ (Set.range su4MCP)
      have step : ∀ {u w t : PauliVec 2},
          mem u → mem w → pauliSymp u w = 1 → u + w = t → mem t :=
        fun hu hw hs hsum ↦ hsum ▸ skewPauli_add_mem_lieClosure hu hw hs
      have hZ0 : mem ![0,0, 1,0] := subset_lieClosure _ ⟨0, rfl⟩
      have hX0 : mem ![1,0, 0,0] := subset_lieClosure _ ⟨1, rfl⟩
      have hZZ : mem ![0,0, 1,1] := subset_lieClosure _ ⟨2, rfl⟩
      have hX1 : mem ![0,1, 0,0] := subset_lieClosure _ ⟨3, rfl⟩
      have hZ1 : mem ![0,0, 0,1] := subset_lieClosure _ ⟨4, rfl⟩
      have hY0 : mem ![1,0, 1,0] := step hZ0 hX0 (by decide) (by decide)
      have hY1 : mem ![0,1, 0,1] := step hZ1 hX1 (by decide) (by decide)
      have hYZ : mem ![1,0, 1,1] := step hX0 hZZ (by decide) (by decide)
      have hXZ : mem ![1,0, 0,1] := step hY0 hZZ (by decide) (by decide)
      have hZY : mem ![0,1, 1,1] := step hZZ hX1 (by decide) (by decide)
      have hZX : mem ![0,1, 1,0] := step hZZ hY1 (by decide) (by decide)
      have hYX : mem ![1,1, 1,0] := step hYZ hY1 (by decide) (by decide)
      have hYY : mem ![1,1, 1,1] := step hYZ hX1 (by decide) (by decide)
      have hXX : mem ![1,1, 0,0] := step hXZ hY1 (by decide) (by decide)
      have hXY : mem ![1,1, 0,1] := step hXZ hX1 (by decide) (by decide)
      intro M hM
      rcases mem_skewPauliStar_iff.mp hM with ⟨v, hv, rfl⟩
      have hv_eq : v = ![v 0, v 1, v 2, v 3] := by ext i; fin_cases i <;> rfl
      rw [hv_eq]
      rcases zmod2_eq_zero_or_one (v 0) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (v 1) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (v 2) with h2 | h2 <;>
        rcases zmod2_eq_zero_or_one (v 3) with h3 | h3 <;>
        rw [h0, h1, h2, h3]
      · exfalso; apply hv; rw [hv_eq, h0, h1, h2, h3]; decide
      · exact hZ1
      · exact hZ0
      · exact hZZ
      · exact hX1
      · exact hY1
      · exact hZX
      · exact hZY
      · exact hX0
      · exact hXZ
      · exact hY0
      · exact hYZ
      · exact hXX
      · exact hXY
      · exact hYX
      · exact hYY
    · rintro _ ⟨i, rfl⟩
      exact skewPauliStar_subset_specialUnitary 2 (hsu4_star i)
  have hsu4_mcp : IsMinimalCompletePoolIn ℝ (specialUnitaryLieAlgebra 2) (skewPauliStar 2)
      (Finset.univ.image su4MCP) := by
    have hcoe : ((Finset.univ.image su4MCP : Finset _) : Set _) = Set.range su4MCP := by
      simp [Finset.coe_image]
    refine IsMinimalCompletePoolIn.mk ?_ ?_ ?_
    · rw [hcoe]; rintro _ ⟨i, rfl⟩; exact hsu4_star i
    · rw [hcoe]; exact hsu4_comp
    · intro B hBS hBcomp
      rw [Finset.card_image_of_injective _ hsu4_inj, Finset.card_fin]
      exact su_pauli_pool_card_ge (N := 2) le_rfl hBS hBcomp
  have hp4_li : IsLieIndependent ℝ (Set.range p4Pool) := by
    rw [isLieIndependent_iff]
    rintro _ ⟨k, rfl⟩
    have hd : ∃ d : PauliVec 2,
        (∀ j : Fin 4, j ≠ k → d ⬝ᵥ p4Vecs j = 0) ∧ d ⬝ᵥ p4Vecs k = 1 := by
      fin_cases k
      · exact ⟨![0, 0, 1, 1],
          by intro j hj; fin_cases j <;> first | (exfalso; exact hj rfl) | decide, by decide⟩
      · exact ⟨![1, 0, 0, 0],
          by intro j hj; fin_cases j <;> first | (exfalso; exact hj rfl) | decide, by decide⟩
      · exact ⟨![0, 0, 0, 1],
          by intro j hj; fin_cases j <;> first | (exfalso; exact hj rfl) | decide, by decide⟩
      · exact ⟨![0, 1, 0, 0],
          by intro j hj; fin_cases j <;> first | (exfalso; exact hj rfl) | decide, by decide⟩
    rcases hd with ⟨d, hrest, hk⟩
    refine skewPauli_not_mem_lieClosure_of_closed_pred (fun u ↦ d ⬝ᵥ u = 0) ?_ ?_ ?_
    · intro u w hu hw _; rw [dotProduct_add, hu, hw, add_zero]
    · rintro _ ⟨⟨j, rfl⟩, hne⟩
      exact ⟨p4Vecs j, hrest j (fun h ↦ hne (by subst h; rfl)), rfl⟩
    · rw [hk]; exact one_ne_zero
  have hsu4_rank : (gammaMatrix su4MCP).rank = 4 := by
    apply gammaMatrix_rank_eq_two_mul_of_span_eq_top
    rw [Submodule.eq_top_iff']
    intro x
    have hbasis : ∀ k : Fin 4, Pi.single k (1 : ZMod 2) ∈
        Submodule.span (ZMod 2) (Set.range su4MCPVecs) := by
      intro k
      fin_cases k
      · exact Submodule.subset_span ⟨1, by decide⟩
      · exact Submodule.subset_span ⟨3, by decide⟩
      · exact Submodule.subset_span ⟨0, by decide⟩
      · exact Submodule.subset_span ⟨4, by decide⟩
    have hx : x = ∑ k : Fin 4, x k • Pi.single k (1 : ZMod 2) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hbasis k)
  have hp4_not_comp : ¬ IsCompletePool ℝ (specialUnitaryLieAlgebra 2) (Set.range p4Pool) := by
    intro hcomp
    let F : Finset (Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) := Finset.univ.image p4Pool
    have hFcoe : (F : Set _) = Set.range p4Pool := by simp [F, Finset.coe_image]
    have hFS : (F : Set _) ⊆ skewPauliStar 2 := by
      rw [hFcoe]; rintro _ ⟨i, rfl⟩
      exact skewPauli_mem_skewPauliStar (by fin_cases i <;> decide)
    have h5 := su_pauli_pool_card_ge (N := 2) le_rfl hFS (by rwa [hFcoe])
    have h4 : F.card ≤ 4 := (Finset.card_image_le).trans (by simp)
    omega
  exact ⟨hsu4_mcp, hp4_li, hp4_li.isBracketIndependent,
    by rw [hsu4_rank, p4Pool_gammaMatrix_rank], hp4_not_comp⟩

end Case2Refutations

end Papers.arxiv_2511_22593
