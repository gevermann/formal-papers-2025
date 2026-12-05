module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob Moosbauer, Michael Poole, "Flip
   Graphs with Symmetry and New Matrix Multiplication Schemes", arXiv:2502.04514,
   https://arxiv.org/abs/2502.04514. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Basic
public import Papers.arxiv_2502_04514.StartingPoints

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# The `2 × 2` Symmetric Flip-Graph Path to Strassen and Algorithm 1

This module formalizes the second half of Section 4 (`main.tex:569-665`) of Jakob Moosbauer and
Michael Poole, *Flip Graphs with Symmetry and New Matrix Multiplication Schemes*
(`arXiv:2502.04514`):

* The `2 × 2` symmetric flip-graph example over `ZMod 2` (`main.tex:569-620`): explicit 2-step
  path from the `{{1, 2}}` starting point to Strassen's scheme (via one orbit flip and one orbit
  reduction, as well as two orbit flips plus zero removal), contrasted with provable
  non-reachability from the `{{1}, {2}}` starting point.
* Algorithm 1 (`\label{alg:path}`, `main.tex:642-664`): `flipGraphSearch` with lexicographic
  termination on `(r, L - ℓ)`, soundness theorem `flipGraphSearch_sound`, and a concrete
  execution witness reaching Strassen's rank-7 scheme over `ZMod 2`.
-/

public section

namespace Papers.arxiv_2502_04514

/-- Local primality witness for `2`, enabling `Field (ZMod 2)` in the `2 × 2` examples. -/
local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section TwoByTwoStrassenPath

/-- The indiscrete diagonal partition `{{0, 1}}` of `Fin 2` (`main.tex:571`). -/
def partition2Indiscrete : Finpartition (Finset.univ : Finset (Fin 2)) :=
  Finpartition.indiscrete (by decide)

/-- The parts of `partition2Indiscrete` are `{Finset.univ}`. -/
theorem partition2Indiscrete_parts : partition2Indiscrete.parts = {Finset.univ} := by
  rfl

/-- The discrete diagonal partition `{{0}, {1}}` of `Fin 2` (`main.tex:571`). -/
def partition2Discrete : Finpartition (Finset.univ : Finset (Fin 2)) :=
  ⊥

/-- `partition2Indiscrete` is reversal-invariant. -/
theorem isRevInvariant_partition2Indiscrete :
    IsRevInvariantPartition partition2Indiscrete := by
  rw [isRevInvariantPartition_iff]
  intro p hp
  have hp_eq : p = Finset.univ := by
    simpa [partition2Indiscrete, Finpartition.indiscrete] using hp
  subst hp_eq
  have himg : (Finset.univ : Finset (Fin 2)).image Fin.rev = Finset.univ := by decide
  rw [himg]
  exact hp

/-- `partition2Discrete` is reversal-invariant. -/
theorem isRevInvariant_partition2Discrete :
    IsRevInvariantPartition partition2Discrete := by
  rw [isRevInvariantPartition_iff]
  intro p hp
  rw [partition2Discrete, Finpartition.mem_bot_iff] at hp ⊢
  rcases hp with ⟨a, _, rfl⟩
  exact ⟨a.rev, Finset.mem_univ _, by simp⟩

/-- The `{{1, 2}}` starting point for `2 × 2` matrix multiplication over `ZMod 2`
(`main.tex:573-577`). -/
noncomputable def startingPoint2IndiscreteGScheme :
    GInvariantScheme 2 (ZMod 2) (symC3Z2 2 (ZMod 2)) :=
  startingPointC3Z2GScheme (ZMod 2) isRevInvariant_partition2Indiscrete

/-- The `{{1}, {2}}` starting point for `2 × 2` matrix multiplication over `ZMod 2`
(`main.tex:571`). -/
noncomputable def startingPoint2DiscreteGScheme :
    GInvariantScheme 2 (ZMod 2) (symC3Z2 2 (ZMod 2)) :=
  startingPointC3Z2GScheme (ZMod 2) isRevInvariant_partition2Discrete

/-- **Non-reachability of Strassen from `{{1}, {2}}` (`main.tex:481-485, 571`)**: Over `ZMod 2`,
there is no path in the `(C₃ × ℤ₂)`-symmetric flip graph from the `{{1}, {2}}` starting point to
Strassen's scheme, because `(E₀₀ + E₁₁)^{⊗ 3}` is nonzero, `(C₃ × ℤ₂)`-fixed, absent from the
`{{1}, {2}}` starting point, and `char(ZMod 2) = 2 ∣ 6 = |C₃ × ℤ₂|`. -/
theorem not_reachable_strassen_from_discrete_startingPoint_zmod2 :
    ¬ FlipGraphReachable (symC3Z2 2 (ZMod 2))
        startingPoint2DiscreteGScheme (strassenGScheme (ZMod 2)) := by
  classical
  intro hreach
  set t₀ : MatTensor 2 (ZMod 2) := strassenTerm (ZMod 2) 0
  have ht₀_ne : t₀ ≠ 0 := by
    intro h0
    have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) h0)
      (0, 0)) (0, 0)) (0, 0)
    simp [t₀, strassenTerm_zero] at hc
  have ht₀_fix : ∀ g ∈ symC3Z2 2 (ZMod 2), g • t₀ = t₀ :=
    fun _ hg ↦ symC3Z2_smul_strassenTerm_zero (ZMod 2) hg
  have ht₀_in_strassen : t₀ ∈ (strassenGScheme (ZMod 2)).tensors := by
    rw [strassenGScheme_tensors, mem_strassenScheme_iff]
    exact ⟨0, rfl⟩
  have ht₀_not_disc : t₀ ∉ startingPoint2DiscreteGScheme.tensors := by
    rw [startingPoint2DiscreteGScheme, startingPointC3Z2GScheme_tensors, startingPoint_eq,
      startingPointFullOrbits_eq]
    intro hmem
    have hc00 : toCslibTensor 2 (ZMod 2) t₀ (0, 0) (0, 0) (0, 0) = 1 := by
      simp [t₀, strassenTerm_zero]
    have hc11 : toCslibTensor 2 (ZMod 2) t₀ (1, 1) (1, 1) (1, 1) = 1 := by
      simp [t₀, strassenTerm_zero]
    rcases Finset.mem_union.mp hmem with hS | hT
    · rcases Finset.mem_union.mp hS with h1 | h2
      · rcases (mem_startingPointMatMulTerms_iff (ZMod 2)).mp h1 with ⟨i, j, k, hne, hEq⟩
        have hval := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) hEq)
          (0, 0)) (0, 0)) (0, 0)
        rw [hc00] at hval
        simp only [toCslibTensor_pureTensor, matUnit_apply] at hval
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hval hne
      · rcases (mem_startingPointCorrectionTerms_iff (ZMod 2) partition2Discrete).mp h2 with
          ⟨i, j, k, ⟨_, hne⟩, hEq⟩
        have hval := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) hEq)
          (0, 0)) (0, 0)) (0, 0)
        rw [hc00] at hval
        simp only [map_neg, Pi.neg_apply, toCslibTensor_pureTensor, matUnit_apply] at hval
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hval hne
    · rcases (mem_diagPartitionTensors_iff (ZMod 2) partition2Discrete).mp hT with ⟨p, hp, hEq⟩
      rw [partition2Discrete, Finpartition.mem_bot_iff] at hp
      rcases hp with ⟨a, _, rfl⟩
      fin_cases a
      · have hval := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) hEq)
          (1, 1)) (1, 1)) (1, 1)
        rw [hc11, toCslibTensor_diagTensor] at hval
        simp at hval
      · have hval := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) hEq)
          (0, 0)) (0, 0)) (0, 0)
        rw [hc00, toCslibTensor_diagTensor] at hval
        simp at hval
  have hdvd : (2 : ℕ) ∣ Nat.card (symC3Z2 2 (ZMod 2)) := by
    rw [natCard_symC3Z2 2 (ZMod 2) le_rfl]
    decide
  exact not_mem_of_flipGraphReachable_of_fixed_dvd (symC3Z2 2 (ZMod 2)) hdvd ht₀_ne ht₀_fix
    ht₀_not_disc hreach ht₀_in_strassen

private lemma zmod2_sub_eq_add {α : Type*} [AddCommGroup α] [Module (ZMod 2) α] (x y : α) :
    x - y = x + y := by
  have h2 : y + y = 0 := by
    have : (2 : ZMod 2) • y = 0 := by simp [show (2 : ZMod 2) = 0 by decide]
    rwa [two_smul] at this
  calc x - y = x - y + (y + y) := by rw [h2, add_zero]
    _ = x + y := by abel

private lemma full_orbit_u2 :
    (orbitFinset (symC3Z2 2 (ZMod 2))
      (pureTensor (matUnit (K := ZMod 2) 0 0) (matUnit 0 0 + matUnit 0 1) (matUnit 1 1))).card =
      Nat.card (symC3Z2 2 (ZMod 2)) := by
  apply orbitFinset_card_eq_natCard_of_trivial_stab
  intro g hg hfix
  rcases (mem_symC3Z2_iff g).mp hg with ⟨c, hc, z, hz, rfl⟩
  rw [mul_smul] at hfix
  have hrev0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have hrev1 : Fin.rev (1 : Fin 2) = 0 := rfl
  rcases (mem_symZ2_iff z).mp hz with rfl | rfl <;>
    rcases (mem_symC3_iff c).mp hc with rfl | rfl | rfl
  · exact mul_one 1
  · have h := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) hfix)
      (0, 0)) (0, 0)) (1, 1)
    simp [symC3Gen_smul_pureTensor] at h
  · have h := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) hfix)
      (0, 0)) (0, 0)) (1, 1)
    simp [sq, mul_smul, symC3Gen_smul_pureTensor] at h
  · have h := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) hfix)
      (0, 0)) (0, 0)) (1, 1)
    simp [symZ2Gen_smul_pureTensor, revMat_add, revMat_matUnit, hrev0, hrev1] at h
  · have h := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) hfix)
      (0, 0)) (0, 0)) (1, 1)
    simp [symZ2Gen_smul_pureTensor, symC3Gen_smul_pureTensor, revMat_add, revMat_matUnit,
      hrev0, hrev1] at h
  · have h := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) hfix)
      (0, 0)) (0, 0)) (1, 1)
    simp [sq, mul_smul, symZ2Gen_smul_pureTensor, symC3Gen_smul_pureTensor, revMat_add,
      revMat_matUnit, hrev0, hrev1] at h

private lemma full_orbit_u1 :
    (orbitFinset (symC3Z2 2 (ZMod 2))
      (pureTensor (matUnit (K := ZMod 2) 0 0) (matUnit 0 1) (matUnit 1 0 + matUnit 1 1))).card =
      Nat.card (symC3Z2 2 (ZMod 2)) := by
  apply orbitFinset_card_eq_natCard_of_trivial_stab
  intro g hg hfix
  rcases (mem_symC3Z2_iff g).mp hg with ⟨c, hc, z, hz, rfl⟩
  rw [mul_smul] at hfix
  have hrev0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have hrev1 : Fin.rev (1 : Fin 2) = 0 := rfl
  rcases (mem_symZ2_iff z).mp hz with rfl | rfl <;>
    rcases (mem_symC3_iff c).mp hc with rfl | rfl | rfl
  · exact mul_one 1
  · have h := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) hfix)
      (0, 0)) (0, 1)) (1, 0)
    simp [symC3Gen_smul_pureTensor] at h
  · have h := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) hfix)
      (0, 0)) (0, 1)) (1, 0)
    simp [sq, mul_smul, symC3Gen_smul_pureTensor] at h
  · have h := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) hfix)
      (0, 0)) (0, 1)) (1, 0)
    simp [symZ2Gen_smul_pureTensor, revMat_add, revMat_matUnit, hrev0, hrev1] at h
  · have h := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) hfix)
      (0, 0)) (0, 1)) (1, 0)
    simp [symZ2Gen_smul_pureTensor, symC3Gen_smul_pureTensor, revMat_add, revMat_matUnit,
      hrev0, hrev1] at h
  · have h := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) hfix)
      (0, 0)) (0, 1)) (1, 0)
    simp [sq, mul_smul, symZ2Gen_smul_pureTensor, symC3Gen_smul_pureTensor, revMat_add,
      revMat_matUnit, hrev0, hrev1] at h

/-- **Explicit `2 × 2` symmetric flip-graph path to Strassen over `ZMod 2` (`main.tex:573-620`)**:
Starting from the `{{1, 2}}` diagonal starting point `S₀` (of rank `13`), there exists a
`C₃ × ℤ₂`-invariant intermediate scheme `S₁` reached by a single orbit flip (`IsOrbitFlip`) from
which Strassen's scheme is reached by a single orbit reduction (`IsOrbitReduction`). Furthermore,
`S₁` also admits an orbit flip whose removal of `0` yields Strassen's scheme directly
(illustrating the zero-removal reduction mechanism of Algorithm 1, `main.tex:624-626`). -/
theorem strassen_path_from_indiscrete_startingPoint_zmod2 :
    startingPoint2IndiscreteGScheme.tensors.card = 13 ∧
    ∃ (S₁ S₂_zero : GInvariantScheme 2 (ZMod 2) (symC3Z2 2 (ZMod 2))),
      IsOrbitFlip (symC3Z2 2 (ZMod 2)) startingPoint2IndiscreteGScheme S₁ ∧
      (0 : MatTensor 2 (ZMod 2)) ∉ S₁.tensors ∧
      IsOrbitReduction (symC3Z2 2 (ZMod 2)) S₁ (strassenGScheme (ZMod 2)) ∧
      IsOrbitFlip (symC3Z2 2 (ZMod 2)) S₁ S₂_zero ∧
      (0 : MatTensor 2 (ZMod 2)) ∈ S₂_zero.tensors ∧
      (by classical exact S₂_zero.tensors.erase 0 = (strassenGScheme (ZMod 2)).tensors) := by
  classical
  let G := symC3Z2 2 (ZMod 2)
  let E00 : Matrix (Fin 2) (Fin 2) (ZMod 2) := matUnit 0 0
  let E01 : Matrix (Fin 2) (Fin 2) (ZMod 2) := matUnit 0 1
  let E10 : Matrix (Fin 2) (Fin 2) (ZMod 2) := matUnit 1 0
  let E11 : Matrix (Fin 2) (Fin 2) (ZMod 2) := matUnit 1 1
  let t₀ : MatTensor 2 (ZMod 2) := strassenTerm (ZMod 2) 0
  let s₁ : MatTensor 2 (ZMod 2) := pureTensor E00 E00 E11
  let s₂ : MatTensor 2 (ZMod 2) := pureTensor E00 E01 E10
  let u₁ : MatTensor 2 (ZMod 2) := pureTensor E00 E01 (E10 + E11)
  let u₂ : MatTensor 2 (ZMod 2) := pureTensor E00 (E00 + E01) E11
  let v₁ : MatTensor 2 (ZMod 2) := pureTensor E10 (E00 + E01) E11
  let w : MatTensor 2 (ZMod 2) := pureTensor (E00 + E10) (E00 + E01) E11
  have hrev0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have hrev1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have horb_t₀ : orbitFinset G t₀ = {t₀} := by
    ext x
    simp only [mem_orbitFinset_iff, Finset.mem_singleton]
    exact ⟨fun ⟨g, hg, h⟩ ↦ h ▸ symC3Z2_smul_strassenTerm_zero (ZMod 2) hg,
      fun h ↦ ⟨1, G.one_mem, by rw [one_smul, h]⟩⟩
  have hparts : partition2Indiscrete.parts = {Finset.univ} := rfl
  have huniv_part : Finset.univ ∈ partition2Indiscrete.parts := by
    rw [hparts]
    exact Finset.mem_singleton_self _
  have hdiag_univ : diagPartitionTensors (ZMod 2) partition2Indiscrete = {t₀} := by
    have hblock : diagBlock (ZMod 2) (Finset.univ : Finset (Fin 2)) = E00 + E11 := by
      ext r c
      simp only [diagBlock_apply, Matrix.add_apply, E00, E11, matUnit_apply, Finset.mem_univ,
        and_true]
      fin_cases r <;> fin_cases c <;> decide
    ext x
    simp only [mem_diagPartitionTensors_iff, hparts, Finset.mem_singleton, exists_eq_left,
      diagTensor_eq, hblock, t₀, strassenTerm_zero, E00, E11, eq_comm]
  have hneg_zmod2 : ∀ y : MatTensor 2 (ZMod 2), -y = y := fun y ↦ by
    simpa using zmod2_sub_eq_add (0 : MatTensor 2 (ZMod 2)) y
  have hs₁_in_corr : s₁ ∈ startingPointCorrectionTerms (ZMod 2) partition2Indiscrete := by
    rw [mem_startingPointCorrectionTerms_iff]
    exact ⟨0, 0, 1, ⟨⟨Finset.univ, huniv_part, Finset.mem_univ _, Finset.mem_univ _,
      Finset.mem_univ _⟩, by decide⟩, hneg_zmod2 s₁⟩
  have hs₂_in_mm : s₂ ∈ startingPointMatMulTerms (ZMod 2) := by
    rw [mem_startingPointMatMulTerms_iff]
    exact ⟨0, 0, 1, by decide, rfl⟩
  have hcorr_eq :
      startingPointCorrectionTerms (ZMod 2) partition2Indiscrete = orbitFinset G s₁ := by
    ext x
    rw [mem_startingPointCorrectionTerms_iff, mem_orbitFinset_iff]
    constructor
    · rintro ⟨i, j, k, ⟨_, hne⟩, rfl⟩
      rw [hneg_zmod2]
      fin_cases i <;> fin_cases j <;> fin_cases k
      · exact absurd ⟨rfl, rfl⟩ hne
      · exact ⟨1, G.one_mem, one_smul _ _⟩
      · exact ⟨symC3Gen 2 (ZMod 2), symC3_le_symC3Z2 2 (ZMod 2) (symC3Gen_mem_symC3 _ _),
          by simp [s₁, symC3Gen_smul_pureTensor, E00, E11]⟩
      · exact ⟨(symC3Gen 2 (ZMod 2)) ^ 2 * symZ2Gen 2 (ZMod 2),
          G.mul_mem (G.pow_mem (symC3_le_symC3Z2 2 (ZMod 2) (symC3Gen_mem_symC3 _ _)) 2)
            (symZ2_le_symC3Z2 2 (ZMod 2) (symZ2Gen_mem_symZ2 _ _)),
          by simp [s₁, sq, mul_smul, symZ2Gen_smul_pureTensor, symC3Gen_smul_pureTensor,
            revMat_matUnit, hrev0, hrev1, E00, E11]⟩
      · exact ⟨(symC3Gen 2 (ZMod 2)) ^ 2,
          G.pow_mem (symC3_le_symC3Z2 2 (ZMod 2) (symC3Gen_mem_symC3 _ _)) 2,
          by simp [s₁, sq, mul_smul, symC3Gen_smul_pureTensor, E00, E11]⟩
      · exact ⟨symC3Gen 2 (ZMod 2) * symZ2Gen 2 (ZMod 2),
          G.mul_mem (symC3_le_symC3Z2 2 (ZMod 2) (symC3Gen_mem_symC3 _ _))
            (symZ2_le_symC3Z2 2 (ZMod 2) (symZ2Gen_mem_symZ2 _ _)),
          by simp [s₁, mul_smul, symZ2Gen_smul_pureTensor, symC3Gen_smul_pureTensor,
            revMat_matUnit, hrev0, hrev1, E00, E11]⟩
      · exact ⟨symZ2Gen 2 (ZMod 2), symZ2_le_symC3Z2 2 (ZMod 2) (symZ2Gen_mem_symZ2 _ _),
          by simp [s₁, symZ2Gen_smul_pureTensor, revMat_matUnit, hrev0, hrev1, E00, E11]⟩
      · exact absurd ⟨rfl, rfl⟩ hne
    · rintro ⟨g, hg, rfl⟩
      rcases (mem_symC3Z2_iff g).mp hg with ⟨c, hc, z, hz, rfl⟩
      rw [mul_smul]
      rcases (mem_symZ2_iff z).mp hz with rfl | rfl <;>
        rcases (mem_symC3_iff c).mp hc with rfl | rfl | rfl <;>
        simp only [one_smul, sq, mul_smul, s₁, symZ2Gen_smul_pureTensor, symC3Gen_smul_pureTensor,
          revMat_matUnit, hrev0, hrev1, E00, E11]
      · exact ⟨0, 0, 1, ⟨⟨Finset.univ, huniv_part, Finset.mem_univ _, Finset.mem_univ _,
          Finset.mem_univ _⟩, by decide⟩, hneg_zmod2 _⟩
      · exact ⟨0, 1, 0, ⟨⟨Finset.univ, huniv_part, Finset.mem_univ _, Finset.mem_univ _,
          Finset.mem_univ _⟩, by decide⟩, hneg_zmod2 _⟩
      · exact ⟨1, 0, 0, ⟨⟨Finset.univ, huniv_part, Finset.mem_univ _, Finset.mem_univ _,
          Finset.mem_univ _⟩, by decide⟩, hneg_zmod2 _⟩
      · exact ⟨1, 1, 0, ⟨⟨Finset.univ, huniv_part, Finset.mem_univ _, Finset.mem_univ _,
          Finset.mem_univ _⟩, by decide⟩, hneg_zmod2 _⟩
      · exact ⟨1, 0, 1, ⟨⟨Finset.univ, huniv_part, Finset.mem_univ _, Finset.mem_univ _,
          Finset.mem_univ _⟩, by decide⟩, hneg_zmod2 _⟩
      · exact ⟨0, 1, 1, ⟨⟨Finset.univ, huniv_part, Finset.mem_univ _, Finset.mem_univ _,
          Finset.mem_univ _⟩, by decide⟩, hneg_zmod2 _⟩
  have hmm_eq : startingPointMatMulTerms (ZMod 2) = orbitFinset G s₂ := by
    ext x
    rw [mem_startingPointMatMulTerms_iff, mem_orbitFinset_iff]
    constructor
    · rintro ⟨i, j, k, hne, rfl⟩
      fin_cases i <;> fin_cases j <;> fin_cases k
      · exact absurd ⟨rfl, rfl⟩ hne
      · exact ⟨1, G.one_mem, one_smul _ _⟩
      · exact ⟨symC3Gen 2 (ZMod 2), symC3_le_symC3Z2 2 (ZMod 2) (symC3Gen_mem_symC3 _ _),
          by simp [s₂, symC3Gen_smul_pureTensor, E00, E01, E10]⟩
      · exact ⟨(symC3Gen 2 (ZMod 2)) ^ 2 * symZ2Gen 2 (ZMod 2),
          G.mul_mem (G.pow_mem (symC3_le_symC3Z2 2 (ZMod 2) (symC3Gen_mem_symC3 _ _)) 2)
            (symZ2_le_symC3Z2 2 (ZMod 2) (symZ2Gen_mem_symZ2 _ _)),
          by simp [s₂, sq, mul_smul, symZ2Gen_smul_pureTensor, symC3Gen_smul_pureTensor,
            revMat_matUnit, hrev0, hrev1, E00, E01, E10]⟩
      · exact ⟨(symC3Gen 2 (ZMod 2)) ^ 2,
          G.pow_mem (symC3_le_symC3Z2 2 (ZMod 2) (symC3Gen_mem_symC3 _ _)) 2,
          by simp [s₂, sq, mul_smul, symC3Gen_smul_pureTensor, E00, E01, E10]⟩
      · exact ⟨symC3Gen 2 (ZMod 2) * symZ2Gen 2 (ZMod 2),
          G.mul_mem (symC3_le_symC3Z2 2 (ZMod 2) (symC3Gen_mem_symC3 _ _))
            (symZ2_le_symC3Z2 2 (ZMod 2) (symZ2Gen_mem_symZ2 _ _)),
          by simp [s₂, mul_smul, symZ2Gen_smul_pureTensor, symC3Gen_smul_pureTensor,
            revMat_matUnit, hrev0, hrev1, E00, E01, E10]⟩
      · exact ⟨symZ2Gen 2 (ZMod 2), symZ2_le_symC3Z2 2 (ZMod 2) (symZ2Gen_mem_symZ2 _ _),
          by simp [s₂, symZ2Gen_smul_pureTensor, revMat_matUnit, hrev0, hrev1, E00, E01, E10]⟩
      · exact absurd ⟨rfl, rfl⟩ hne
    · rintro ⟨g, hg, rfl⟩
      rcases (mem_symC3Z2_iff g).mp hg with ⟨c, hc, z, hz, rfl⟩
      rw [mul_smul]
      rcases (mem_symZ2_iff z).mp hz with rfl | rfl <;>
        rcases (mem_symC3_iff c).mp hc with rfl | rfl | rfl <;>
        simp only [one_smul, sq, mul_smul, s₂, symZ2Gen_smul_pureTensor, symC3Gen_smul_pureTensor,
          revMat_matUnit, hrev0, hrev1, E00, E01, E10]
      · exact ⟨0, 0, 1, by decide, rfl⟩
      · exact ⟨0, 1, 0, by decide, rfl⟩
      · exact ⟨1, 0, 0, by decide, rfl⟩
      · exact ⟨1, 1, 0, by decide, rfl⟩
      · exact ⟨1, 0, 1, by decide, rfl⟩
      · exact ⟨0, 1, 1, by decide, rfl⟩
  have hS0_eq : startingPoint2IndiscreteGScheme.tensors =
      orbitFinset G s₂ ∪ orbitFinset G s₁ ∪ {t₀} := by
    rw [startingPoint2IndiscreteGScheme, startingPointC3Z2GScheme_tensors, startingPoint_eq,
      startingPointFullOrbits_eq, hmm_eq, hcorr_eq, hdiag_univ]
  have hdisj_s1_s2 : Disjoint (orbitFinset G s₂) (orbitFinset G s₁) := by
    rw [← hmm_eq, ← hcorr_eq]
    exact disjoint_startingPointMatMulTerms_correctionTerms (ZMod 2) partition2Indiscrete
  have hdisj_s_t0 : Disjoint (orbitFinset G s₂ ∪ orbitFinset G s₁) {t₀} := by
    rw [← hmm_eq, ← hcorr_eq, ← startingPointFullOrbits_eq, ← hdiag_univ]
    exact disjoint_startingPointFullOrbits_diagPartitionTensors (ZMod 2) partition2Indiscrete
  have hT0 : IsOrbitRepresentatives G startingPoint2IndiscreteGScheme.tensors {t₀, s₁, s₂} := by
    rw [isOrbitRepresentatives_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [hS0_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_orbitFinset_self G _))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_orbitFinset_self G _))
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · rw [horb_t₀]; exact (Finset.disjoint_union_left.mp hdisj_s_t0).2.symm
      · rw [horb_t₀]; exact (Finset.disjoint_union_left.mp hdisj_s_t0).1.symm
      · rw [horb_t₀]; exact (Finset.disjoint_union_left.mp hdisj_s_t0).2
      · exact absurd rfl hxy
      · exact hdisj_s1_s2.symm
      · rw [horb_t₀]; exact (Finset.disjoint_union_left.mp hdisj_s_t0).1
      · exact hdisj_s1_s2
      · exact absurd rfl hxy
    · intro x
      rw [hS0_eq]
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with hx | hx
        · rcases Finset.mem_union.mp hx with hx | hx
          · exact ⟨s₂, by simp, hx⟩
          · exact ⟨s₁, by simp, hx⟩
        · exact ⟨t₀, by simp, by rwa [horb_t₀]⟩
      · rintro ⟨t, ht, hx⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact Finset.mem_union_right _ (by rwa [horb_t₀] at hx)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hs₁_full : (orbitFinset G s₁).card = Nat.card G :=
    (startingPoint_lemma_C3Z2 (ZMod 2) isRevInvariant_partition2Indiscrete).2.2 s₁
      (by rw [startingPointFullOrbits_eq]; exact Finset.mem_union_right _ hs₁_in_corr)
  have hs₂_full : (orbitFinset G s₂).card = Nat.card G :=
    (startingPoint_lemma_C3Z2 (ZMod 2) isRevInvariant_partition2Indiscrete).2.2 s₂
      (by rw [startingPointFullOrbits_eq]; exact Finset.mem_union_left _ hs₂_in_mm)
  have hs₂_ne_s₁ : s₂ ≠ s₁ := fun h ↦
    Finset.disjoint_left.mp hdisj_s1_s2 (mem_orbitFinset_self G s₂) (h ▸ mem_orbitFinset_self G s₁)
  have hS0_rem : startingPoint2IndiscreteGScheme.tensors \ (orbitFinset G s₂ ∪ orbitFinset G s₁) =
      {t₀} := by
    rw [hS0_eq, Finset.union_sdiff_cancel_left hdisj_s_t0]
  have hu₁_full : (orbitFinset G u₁).card = Nat.card G := full_orbit_u1
  have hu₂_full : (orbitFinset G u₂).card = Nat.card G := full_orbit_u2
  have hm₁ : orbitMult G u₁ = 1 := orbitMult_of_full G hu₁_full
  have hm₂ : orbitMult G u₂ = 1 := orbitMult_of_full G hu₂_full
  have hu₁_ne_u₂ : orbitFinset G u₁ ≠ orbitFinset G u₂ := by
    intro hEq
    have hmem : u₂ ∈ orbitFinset G u₁ := hEq ▸ mem_orbitFinset_self G u₂
    rcases mem_orbitFinset_iff.mp hmem with ⟨g, hg, hgu⟩
    rcases (mem_symC3Z2_iff g).mp hg with ⟨c, hc, z, hz, rfl⟩
    rw [mul_smul] at hgu
    rcases (mem_symZ2_iff z).mp hz with rfl | rfl <;>
      rcases (mem_symC3_iff c).mp hc with rfl | rfl | rfl
    · have h := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) hgu)
        (0, 0)) (0, 0)) (1, 1)
      simp [u₁, u₂, E00, E01, E10, E11] at h
    · have h := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) hgu)
        (0, 0)) (0, 0)) (1, 1)
      simp [u₁, u₂, E00, E01, E10, E11, symC3Gen_smul_pureTensor] at h
    · have h := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) hgu)
        (0, 0)) (0, 0)) (1, 1)
      simp [u₁, u₂, E00, E01, E10, E11, sq, mul_smul, symC3Gen_smul_pureTensor] at h
    · have h := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) hgu)
        (0, 0)) (0, 0)) (1, 1)
      simp [u₁, u₂, E00, E01, E10, E11, symZ2Gen_smul_pureTensor, revMat_add, revMat_matUnit,
        hrev0, hrev1] at h
    · have h := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) hgu)
        (0, 0)) (0, 0)) (1, 1)
      simp [u₁, u₂, E00, E01, E10, E11, symZ2Gen_smul_pureTensor, symC3Gen_smul_pureTensor,
        revMat_add, revMat_matUnit, hrev0, hrev1] at h
    · have h := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) hgu)
        (0, 0)) (0, 0)) (1, 1)
      simp [u₁, u₂, E00, E01, E10, E11, sq, mul_smul, symZ2Gen_smul_pureTensor,
        symC3Gen_smul_pureTensor, revMat_add, revMat_matUnit, hrev0, hrev1] at h
  have ht₀_not_u₁ : t₀ ∉ orbitFinset G u₁ := by
    intro hmem
    have hEq := orbitFinset_eq_of_mem hmem
    rw [horb_t₀] at hEq
    have hcard := congrArg Finset.card hEq
    rw [Finset.card_singleton, hu₁_full, natCard_symC3Z2 2 (ZMod 2) le_rfl] at hcard
    omega
  have ht₀_not_u₂ : t₀ ∉ orbitFinset G u₂ := by
    intro hmem
    have hEq := orbitFinset_eq_of_mem hmem
    rw [horb_t₀] at hEq
    have hcard := congrArg Finset.card hEq
    rw [Finset.card_singleton, hu₂_full, natCard_symC3Z2 2 (ZMod 2) le_rfl] at hcard
    omega
  have hu₂_sub : pureTensor E00 (E00 - E01) E11 = u₂ := by
    simp [u₂, zmod2_sub_eq_add]
  have hperm1 : ∀ A B C : Matrix (Fin 2) (Fin 2) (ZMod 2),
      permFactors (1 : Equiv.Perm (Fin 3)) A B C = pureTensor A B C := fun _ _ _ ↦ rfl
  have hcoeffs1 : orbitFlipCoeffs G u₁ u₂ = (1, 1) := by
    rw [orbitFlipCoeffs_of_ne G hu₁_ne_u₂, hm₁, hm₂]
  have hS1_def : (startingPoint2IndiscreteGScheme.tensors \ (orbitFinset G s₂ ∪ orbitFinset G s₁)) ∪
      orbitFinset G ((orbitFlipCoeffs G u₁ u₂).1 • u₁) ∪
      orbitFinset G ((orbitFlipCoeffs G u₁ u₂).2 • u₂) =
      {t₀} ∪ orbitFinset G u₁ ∪ orbitFinset G u₂ := by
    rw [hS0_rem, hcoeffs1, one_zsmul, one_zsmul]
  have hsum1 := orbit_flip_sum_unconditional G startingPoint2IndiscreteGScheme.isScheme
    startingPoint2IndiscreteGScheme.isInvariant hT0 (1 : Equiv.Perm (Fin 3))
    E00 E01 E10 E00 E11 (by simp [hperm1, s₂]) (by simp [hperm1, s₁])
    (by simpa [hperm1] using hs₂_ne_s₁)
    (by simpa [hperm1] using hs₂_full) (by simpa [hperm1] using hs₁_full)
  simp only [hperm1] at hsum1
  rw [hu₂_sub, hS0_rem, hcoeffs1, one_zsmul, one_zsmul] at hsum1
  have hdisj_u₁_u₂ : Disjoint (orbitFinset G u₁) (orbitFinset G u₂) :=
    orbitFinset_disjoint_of_ne hu₁_ne_u₂
  have hdisj_t0_u1 : Disjoint ({t₀} : Finset (MatTensor 2 (ZMod 2))) (orbitFinset G u₁) :=
    Finset.disjoint_singleton_left.mpr ht₀_not_u₁
  have hdisj_t0u1_u2 :
      Disjoint ({t₀} ∪ orbitFinset G u₁) (orbitFinset G u₂) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_singleton_left.mpr ht₀_not_u₂, hdisj_u₁_u₂⟩
  have hS1_valid : IsMatMulScheme ({t₀} ∪ orbitFinset G u₁ ∪ orbitFinset G u₂) ∧
      IsGInvariant G ({t₀} ∪ orbitFinset G u₁ ∪ orbitFinset G u₂) := by
    refine ⟨(isMatMulScheme_iff _).mpr ⟨?_, ?_⟩,
      isGInvariant_union (isGInvariant_union
        (by rw [← horb_t₀]; exact isGInvariant_orbitFinset G t₀)
        (isGInvariant_orbitFinset G u₁)) (isGInvariant_orbitFinset G u₂)⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hx with hx | hx
        · rw [Finset.mem_singleton.mp hx]
          change IsRankOne (strassenTerm (ZMod 2) 0)
          rw [strassenTerm_zero]
          exact isRankOne_pureTensor _ _ _
        · rcases mem_orbitFinset_iff.mp hx with ⟨g, _, rfl⟩
          exact smul_isRankOne g (isRankOne_pureTensor _ _ _)
      · rcases mem_orbitFinset_iff.mp hx with ⟨g, _, rfl⟩
        exact smul_isRankOne g (isRankOne_pureTensor _ _ _)
    · rw [Finset.sum_union hdisj_t0u1_u2, Finset.sum_union hdisj_t0_u1]
      exact hsum1
  let S₁ : GInvariantScheme 2 (ZMod 2) G :=
    { tensors := {t₀} ∪ orbitFinset G u₁ ∪ orbitFinset G u₂
      isScheme := hS1_valid.1
      isInvariant := hS1_valid.2 }
  have hedge1 : IsOrbitFlip G startingPoint2IndiscreteGScheme S₁ := by
    refine isOrbitFlip_intro {t₀, s₁, s₂} 1 E00 E01 E10 E00 E11 hT0
      (by simp [hperm1, s₂]) (by simp [hperm1, s₁])
      (by simpa [hperm1] using hs₂_ne_s₁)
      (by simpa [hperm1] using hs₂_full) (by simpa [hperm1] using hs₁_full) ?_
    simp only [S₁, hperm1, hu₂_sub]
    exact hS1_def.symm
  have hv₁_mem : v₁ ∈ orbitFinset G u₁ := by
    rw [mem_orbitFinset_iff]
    refine ⟨symC3Gen 2 (ZMod 2) * symZ2Gen 2 (ZMod 2),
      G.mul_mem (symC3_le_symC3Z2 2 (ZMod 2) (symC3Gen_mem_symC3 _ _))
        (symZ2_le_symC3Z2 2 (ZMod 2) (symZ2Gen_mem_symZ2 _ _)), ?_⟩
    simp [u₁, v₁, mul_smul, symZ2Gen_smul_pureTensor, symC3Gen_smul_pureTensor, revMat_add,
      revMat_matUnit, hrev0, hrev1, add_comm, E00, E01, E10, E11]
  have horb_v₁ : orbitFinset G v₁ = orbitFinset G u₁ := orbitFinset_eq_of_mem hv₁_mem
  have hv₁_full : (orbitFinset G v₁).card = Nat.card G := horb_v₁ ▸ hu₁_full
  have hT1 : IsOrbitRepresentatives G S₁.tensors {t₀, u₂, v₁} := by
    rw [isOrbitRepresentatives_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
      · exact Finset.mem_union_right _ (mem_orbitFinset_self G _)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hv₁_mem)
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · rw [horb_t₀]; exact Finset.disjoint_singleton_left.mpr ht₀_not_u₂
      · rw [horb_t₀, horb_v₁]; exact Finset.disjoint_singleton_left.mpr ht₀_not_u₁
      · rw [horb_t₀]; exact Finset.disjoint_singleton_right.mpr ht₀_not_u₂
      · exact absurd rfl hxy
      · rw [horb_v₁]; exact hdisj_u₁_u₂.symm
      · rw [horb_t₀, horb_v₁]; exact Finset.disjoint_singleton_right.mpr ht₀_not_u₁
      · rw [horb_v₁]; exact hdisj_u₁_u₂
      · exact absurd rfl hxy
    · intro x
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with hx | hx
        · rcases Finset.mem_union.mp hx with hx | hx
          · exact ⟨t₀, by simp, by rwa [horb_t₀]⟩
          · exact ⟨v₁, by simp, by rwa [horb_v₁]⟩
        · exact ⟨u₂, by simp, hx⟩
      · rintro ⟨t, ht, hx⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by rwa [horb_t₀] at hx))
        · exact Finset.mem_union_right _ hx
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by rwa [horb_v₁] at hx))
  have hu₂_ne_v₁ : u₂ ≠ v₁ := fun h ↦
    Finset.disjoint_left.mp hdisj_u₁_u₂ hv₁_mem (h ▸ mem_orbitFinset_self G u₂)
  have hS1_rem : S₁.tensors \ (orbitFinset G u₂ ∪ orbitFinset G v₁) = {t₀} := by
    change ({t₀} ∪ orbitFinset G u₁ ∪ orbitFinset G u₂) \ (orbitFinset G u₂ ∪ orbitFinset G v₁) = _
    rw [horb_v₁, Finset.union_comm (orbitFinset G u₂) (orbitFinset G u₁)]
    have hdisj : Disjoint ({t₀} : Finset (MatTensor 2 (ZMod 2)))
        (orbitFinset G u₁ ∪ orbitFinset G u₂) :=
      Finset.disjoint_singleton_left.mpr (by simp [ht₀_not_u₁, ht₀_not_u₂])
    rw [Finset.union_assoc, Finset.union_sdiff_cancel_right hdisj]
  have hw_eq_strassen6 : w = strassenTerm (ZMod 2) 6 := by
    simp [w, strassenTerm_six, E00, E01, E10, E11, zmod2_sub_eq_add, add_comm]
  have horb_w : orbitFinset G w = orbitFinset G (strassenTerm (ZMod 2) 1) := by
    rw [hw_eq_strassen6]
    apply orbitFinset_eq_of_mem
    rw [orbitFinset_strassenTerm_one]
    simp
  have hw_full : (orbitFinset G w).card = Nat.card G := by
    rw [horb_w, orbitFinset_strassenTerm_one, natCard_symC3Z2 2 (ZMod 2) le_rfl]
    have h6 : ({strassenTerm (ZMod 2) 1, strassenTerm (ZMod 2) 2, strassenTerm (ZMod 2) 3,
        strassenTerm (ZMod 2) 4, strassenTerm (ZMod 2) 5, strassenTerm (ZMod 2) 6} :
        Finset (MatTensor 2 (ZMod 2))) =
        ({1, 2, 3, 4, 5, 6} : Finset (Fin 7)).image (strassenTerm (ZMod 2)) := by
      simp [Finset.image_insert]
    rw [h6, Finset.card_image_of_injective _ (strassenTerm_injective (ZMod 2))]
    decide
  have hmw : orbitMult G w = 1 := orbitMult_of_full G hw_full
  have hedge2 : IsOrbitReduction G S₁ (strassenGScheme (ZMod 2)) := by
    refine isOrbitReduction_intro {t₀, u₂, v₁} (Equiv.swap 0 2) E11 (E00 + E01) E00 E10 hT1
      (by simp [permFactors_swap02, u₂]) (by simp [permFactors_swap02, v₁])
      (by simpa [permFactors_swap02] using hu₂_ne_v₁)
      (by simpa [permFactors_swap02] using hu₂_full)
      (by simpa [permFactors_swap02] using hv₁_full) ?_
    rw [strassenGScheme_tensors, strassenScheme_eq_orbit_decomp]
    simp only [permFactors_swap02]
    change {t₀} ∪ orbitFinset G (strassenTerm (ZMod 2) 1) =
      (S₁.tensors \ (orbitFinset G u₂ ∪ orbitFinset G v₁)) ∪ orbitFinset G (orbitMult G w • w)
    rw [hS1_rem, hmw, one_zsmul, horb_w]
  have hw_ne_zero : orbitFinset G w ≠ orbitFinset G (0 : MatTensor 2 (ZMod 2)) := by
    intro hEq
    have hcard := congrArg Finset.card hEq
    rw [hw_full, orbitFinset_zero, Finset.card_singleton,
      natCard_symC3Z2 2 (ZMod 2) le_rfl] at hcard
    omega
  have hcoeffs2 : orbitFlipCoeffs G w 0 = (1, orbitMult G (0 : MatTensor 2 (ZMod 2))) := by
    rw [orbitFlipCoeffs_of_ne G hw_ne_zero, hmw]
  have h0_not_strassen : (0 : MatTensor 2 (ZMod 2)) ∉ strassenScheme (ZMod 2) :=
    zero_not_mem_strassenScheme (ZMod 2)
  have hS2_zero_eq :
      (S₁.tensors \ (orbitFinset G u₂ ∪ orbitFinset G v₁)) ∪
        orbitFinset G ((orbitFlipCoeffs G w 0).1 • w) ∪
        orbitFinset G ((orbitFlipCoeffs G w 0).2 • (0 : MatTensor 2 (ZMod 2))) =
      strassenScheme (ZMod 2) ∪ {0} := by
    rw [hS1_rem, hcoeffs2]
    dsimp only
    rw [one_zsmul, zsmul_zero, orbitFinset_zero, horb_w, strassenScheme_eq_orbit_decomp]
  have hS2_zero_valid : IsMatMulScheme (strassenScheme (ZMod 2) ∪ {0}) ∧
      IsGInvariant G (strassenScheme (ZMod 2) ∪ {0}) := by
    refine ⟨(isMatMulScheme_iff _).mpr ⟨?_, ?_⟩,
      isGInvariant_union (strassenScheme_isGInvariant (ZMod 2))
        (by simpa [orbitFinset_zero] using isGInvariant_orbitFinset G (0 : MatTensor 2 (ZMod 2)))⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (strassenScheme_isMatMulScheme (ZMod 2)).mem_isRankOne hx
      · rw [Finset.mem_singleton.mp hx]
        rw [isRankOne_iff]
        exact ⟨0, 0, 0, (pureTensor_zero_left 0 0).symm⟩
    · rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr h0_not_strassen),
        Finset.sum_singleton, add_zero, (strassenScheme_isMatMulScheme (ZMod 2)).sum_eq]
  let S₂_zero : GInvariantScheme 2 (ZMod 2) G :=
    { tensors := strassenScheme (ZMod 2) ∪ {0}
      isScheme := hS2_zero_valid.1
      isInvariant := hS2_zero_valid.2 }
  have hedge2_flip : IsOrbitFlip G S₁ S₂_zero := by
    refine isOrbitFlip_intro {t₀, u₂, v₁} (Equiv.swap 0 2) E11 (E00 + E01) E00 (E00 + E01) E10 hT1
      (by simp [permFactors_swap02, u₂]) (by simp [permFactors_swap02, v₁])
      (by simpa [permFactors_swap02] using hu₂_ne_v₁)
      (by simpa [permFactors_swap02] using hu₂_full)
      (by simpa [permFactors_swap02] using hv₁_full) ?_
    have hzero_mat : (E00 + E01) - (E00 + E01) = 0 := sub_self _
    have hzero_tens : pureTensor E10 (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) E11 = 0 :=
      pureTensor_zero_mid E10 E11
    simp only [S₂_zero, permFactors_swap02, hzero_mat, hzero_tens]
    exact hS2_zero_eq.symm
  have hS0_card : startingPoint2IndiscreteGScheme.tensors.card = 13 := by
    rw [hS0_eq, Finset.card_union_of_disjoint hdisj_s_t0,
      Finset.card_union_of_disjoint hdisj_s1_s2, Finset.card_singleton, hs₂_full, hs₁_full,
      natCard_symC3Z2 2 (ZMod 2) le_rfl]
  have h0_not_S₁ : (0 : MatTensor 2 (ZMod 2)) ∉ S₁.tensors := by
    intro h0
    rcases Finset.mem_union.mp h0 with h0 | h0
    · rcases Finset.mem_union.mp h0 with h0 | h0
      · have hEq : (0 : MatTensor 2 (ZMod 2)) = t₀ := Finset.mem_singleton.mp h0
        have hc := congrFun (congrFun (congrFun (congrArg (toCslibTensor 2 (ZMod 2)) hEq)
          (0, 0)) (0, 0)) (0, 0)
        simp [t₀, strassenTerm_zero] at hc
      · have hEq := orbitFinset_eq_of_mem h0
        rw [orbitFinset_zero] at hEq
        have hc := congrArg Finset.card hEq
        rw [Finset.card_singleton, hu₁_full, natCard_symC3Z2 2 (ZMod 2) le_rfl] at hc
        omega
    · have hEq := orbitFinset_eq_of_mem h0
      rw [orbitFinset_zero] at hEq
      have hc := congrArg Finset.card hEq
      rw [Finset.card_singleton, hu₂_full, natCard_symC3Z2 2 (ZMod 2) le_rfl] at hc
      omega
  refine ⟨hS0_card, S₁, S₂_zero, hedge1, h0_not_S₁, hedge2, hedge2_flip,
    Finset.mem_union_right _ (Finset.mem_singleton_self _), ?_⟩
  rw [strassenGScheme_tensors]
  change (strassenScheme (ZMod 2) ∪ {0}).erase 0 = strassenScheme (ZMod 2)
  ext x
  simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro ⟨hx0, hx | hx⟩
    · exact hx
    · exact absurd hx hx0
  · intro hx
    exact ⟨fun h0 ↦ h0_not_strassen (h0 ▸ hx), Or.inl hx⟩

/-- Strassen's `2 × 2` scheme over `ZMod 2` is reachable in the `(C₃ × ℤ₂)`-symmetric flip graph
from the `{{1, 2}}` starting point (`main.tex:601-620`). -/
theorem strassen_reachable_from_indiscrete_startingPoint_zmod2 :
    FlipGraphReachable (symC3Z2 2 (ZMod 2))
      startingPoint2IndiscreteGScheme (strassenGScheme (ZMod 2)) := by
  rcases strassen_path_from_indiscrete_startingPoint_zmod2 with ⟨_, S₁, _, h1, _, h2, _, _, _⟩
  exact flipGraphReachable_tail
    (flipGraphReachable_tail (flipGraphReachable_refl _) (flipGraphEdge_of_isOrbitFlip h1))
    (flipGraphEdge_of_isOrbitReduction h2)

end TwoByTwoStrassenPath

section Algorithm1

variable {n : ℕ} {K : Type*} [Field K]

/-- Remove the zero tensor from a `G`-invariant matrix multiplication scheme, preserving both
the matrix-multiplication property and `G`-invariance (Algorithm 1, lines 7-8,
`main.tex:652-653`). -/
noncomputable def removeZeroScheme {G : Subgroup (SymmetryGroup n K)}
    (S : GInvariantScheme n K G) : GInvariantScheme n K G := by
  classical
  refine ⟨S.tensors.erase 0, (isMatMulScheme_iff _).mpr ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    exact S.isScheme.mem_isRankOne (Finset.mem_of_mem_erase hx)
  · by_cases h0 : (0 : MatTensor n K) ∈ S.tensors
    · rw [Finset.sum_erase_eq_sub h0, sub_zero, S.isScheme.sum_eq]
    · rw [Finset.erase_eq_of_notMem h0, S.isScheme.sum_eq]
  · rw [isGInvariant_iff]
    intro g hg x hx
    rcases Finset.mem_erase.mp hx with ⟨hx0, hxS⟩
    refine Finset.mem_erase.mpr ⟨?_, (isGInvariant_iff G S.tensors).mp S.isInvariant g hg x hxS⟩
    intro hgx
    apply hx0
    calc x = g⁻¹ • (g • x) := (inv_smul_smul g x).symm
      _ = g⁻¹ • 0 := by rw [hgx]
      _ = 0 := smul_zero g⁻¹

/-- `removeZeroScheme S` removes `0` from `S.tensors`. -/
theorem removeZeroScheme_tensors {G : Subgroup (SymmetryGroup n K)}
    (S : GInvariantScheme n K G) :
    (removeZeroScheme S).tensors = by classical exact S.tensors.erase 0 := by
  classical
  rfl

/-- Auxiliary loop of Algorithm 1 (`\label{alg:path}`, `main.tex:646-663`), proved to terminate
unconditionally by lexicographic well-founded recursion on `(r, L - ℓ)`. -/
noncomputable def flipGraphSearchAux (G : Subgroup (SymmetryGroup n K)) [Finite G]
    (chooseFlip : ℕ → (S : GInvariantScheme n K G) →
      Option { S' : GInvariantScheme n K G // IsOrbitFlip G S S' })
    (choosePlus : ℕ → (S : GInvariantScheme n K G) →
      Option { S' : GInvariantScheme n K G // IsOrbitPlusTransition G S S' })
    (L R M : ℕ) (step l m r : ℕ) (S : GInvariantScheme n K G) :
    Option (GInvariantScheme n K G) := by
  classical
  exact if hlt : l < L then
    match chooseFlip step S with
    | none => none
    | some ⟨S₁, _⟩ =>
      if (0 : MatTensor n K) ∈ S₁.tensors then
        let S₂ := removeZeroScheme S₁
        if hdec : S₂.tensors.card < r then
          let r' := S₂.tensors.card
          if r' ≤ R then
            some S₂
          else
            let l' := 0
            let m' := l' + M
            let S₃ :=
              if l' ≥ m' then
                match choosePlus step S₂ with
                | none => S₂
                | some ⟨Sp, _⟩ => Sp
              else S₂
            let m'' := if l' ≥ m' then l' + M else m'
            flipGraphSearchAux G chooseFlip choosePlus L R M (step + 1) (l' + 1) m'' r' S₃
        else
          let m' := l + M
          let S₃ :=
            if l ≥ m' then
              match choosePlus step S₂ with
              | none => S₂
              | some ⟨Sp, _⟩ => Sp
            else S₂
          let m'' := if l ≥ m' then l + M else m'
          flipGraphSearchAux G chooseFlip choosePlus L R M (step + 1) (l + 1) m'' r S₃
      else
        let S₃ :=
          if l ≥ m then
            match choosePlus step S₁ with
            | none => S₁
            | some ⟨Sp, _⟩ => Sp
          else S₁
        let m'' := if l ≥ m then l + M else m
        flipGraphSearchAux G chooseFlip choosePlus L R M (step + 1) (l + 1) m'' r S₃
  else
    none
termination_by (r, L - l)
decreasing_by
  · exact Prod.Lex.left _ _ hdec
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.right _ (by omega)

/-- Algorithm 1 (`\label{alg:path}`, `main.tex:642-664`): random-walk search procedure on the
`G`-symmetric flip graph parameterized by step-indexed flip and plus-transition choice oracles. -/
noncomputable def flipGraphSearch (G : Subgroup (SymmetryGroup n K)) [Finite G]
    (chooseFlip : ℕ → (S : GInvariantScheme n K G) →
      Option { S' : GInvariantScheme n K G // IsOrbitFlip G S S' })
    (choosePlus : ℕ → (S : GInvariantScheme n K G) →
      Option { S' : GInvariantScheme n K G // IsOrbitPlusTransition G S S' })
    (L R M : ℕ) (S : GInvariantScheme n K G) : Option (GInvariantScheme n K G) :=
  flipGraphSearchAux G chooseFlip choosePlus L R M 0 0 M S.tensors.card S

private theorem flipGraphSearchAux_sound (G : Subgroup (SymmetryGroup n K)) [Finite G]
    (chooseFlip : ℕ → (S : GInvariantScheme n K G) →
      Option { S' : GInvariantScheme n K G // IsOrbitFlip G S S' })
    (choosePlus : ℕ → (S : GInvariantScheme n K G) →
      Option { S' : GInvariantScheme n K G // IsOrbitPlusTransition G S S' })
    (L R M step l m r : ℕ) (S : GInvariantScheme n K G) {S' : GInvariantScheme n K G}
    (hres : flipGraphSearchAux G chooseFlip choosePlus L R M step l m r S = some S') :
    S'.tensors.card ≤ R := by
  classical
  unfold flipGraphSearchAux at hres
  by_cases hlt : l < L
  · simp only [hlt, ↓reduceDIte] at hres
    cases hcf : chooseFlip step S with
    | none => simp [hcf] at hres
    | some val =>
      rcases val with ⟨S₁, hflip⟩
      simp only [hcf] at hres
      by_cases h0 : (0 : MatTensor n K) ∈ S₁.tensors
      · simp only [h0, ↓reduceIte] at hres
        by_cases hdec : (removeZeroScheme S₁).tensors.card < r
        · simp only [hdec, ↓reduceDIte] at hres
          by_cases hle : (removeZeroScheme S₁).tensors.card ≤ R
          · simp only [hle, ↓reduceIte] at hres
            injection hres with hEq
            rw [← hEq]
            exact hle
          · simp only [hle, ↓reduceIte] at hres
            exact flipGraphSearchAux_sound G chooseFlip choosePlus L R M _ _ _ _ _ hres
        · simp only [hdec, ↓reduceDIte] at hres
          exact flipGraphSearchAux_sound G chooseFlip choosePlus L R M _ _ _ _ _ hres
      · simp only [h0, ↓reduceIte] at hres
        exact flipGraphSearchAux_sound G chooseFlip choosePlus L R M _ _ _ _ _ hres
  · simp [hlt] at hres
termination_by (r, L - l)
decreasing_by
  · exact Prod.Lex.left _ _ hdec
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.right _ (by omega)

/-- **Soundness of Algorithm 1 (`\label{alg:path}`, `main.tex:642-664`)**: whenever
`flipGraphSearch` terminates with `some S'`, `S'` is a valid `G`-invariant matrix multiplication
scheme of rank at most `R` (`S'.tensors.card ≤ R`). -/
theorem flipGraphSearch_sound (G : Subgroup (SymmetryGroup n K)) [Finite G]
    (chooseFlip : ℕ → (S : GInvariantScheme n K G) →
      Option { S' : GInvariantScheme n K G // IsOrbitFlip G S S' })
    (choosePlus : ℕ → (S : GInvariantScheme n K G) →
      Option { S' : GInvariantScheme n K G // IsOrbitPlusTransition G S S' })
    (L R M : ℕ) (S : GInvariantScheme n K G) {S' : GInvariantScheme n K G}
    (hres : flipGraphSearch G chooseFlip choosePlus L R M S = some S') :
    IsMatMulScheme S'.tensors ∧ IsGInvariant G S'.tensors ∧ S'.tensors.card ≤ R :=
  ⟨S'.isScheme, S'.isInvariant,
    flipGraphSearchAux_sound G chooseFlip choosePlus L R M 0 0 M S.tensors.card S hres⟩

/-- **Concrete execution witness for Algorithm 1**: running `flipGraphSearch` on the `{{1, 2}}`
starting point over `ZMod 2` with `L = 5, R = 7, M = 10` returns `some (strassenGScheme (ZMod 2))`
after two orbit flips and zero removal. -/
theorem flipGraphSearch_strassen_witness :
    ∃ (chooseFlip : ℕ → (S : GInvariantScheme 2 (ZMod 2) (symC3Z2 2 (ZMod 2))) →
        Option { S' : GInvariantScheme 2 (ZMod 2) (symC3Z2 2 (ZMod 2)) //
          IsOrbitFlip (symC3Z2 2 (ZMod 2)) S S' })
      (choosePlus : ℕ → (S : GInvariantScheme 2 (ZMod 2) (symC3Z2 2 (ZMod 2))) →
        Option { S' : GInvariantScheme 2 (ZMod 2) (symC3Z2 2 (ZMod 2)) //
          IsOrbitPlusTransition (symC3Z2 2 (ZMod 2)) S S' }),
      flipGraphSearch (symC3Z2 2 (ZMod 2)) chooseFlip choosePlus 5 7 10
        startingPoint2IndiscreteGScheme = some (strassenGScheme (ZMod 2)) := by
  classical
  rcases strassen_path_from_indiscrete_startingPoint_zmod2 with
    ⟨hS0_card, S₁, S₂_zero, hedge1, h0_not_S₁, _, hedge2_flip, h0_in, herase⟩
  let G := symC3Z2 2 (ZMod 2)
  let chooseFlip : ℕ → (S : GInvariantScheme 2 (ZMod 2) G) →
      Option { S' : GInvariantScheme 2 (ZMod 2) G // IsOrbitFlip G S S' } :=
    fun step S ↦
      if step = 0 then
        if h : S = startingPoint2IndiscreteGScheme then some ⟨S₁, h ▸ hedge1⟩ else none
      else if step = 1 then
        if h : S = S₁ then some ⟨S₂_zero, h ▸ hedge2_flip⟩ else none
      else none
  let choosePlus : ℕ → (S : GInvariantScheme 2 (ZMod 2) G) →
      Option { S' : GInvariantScheme 2 (ZMod 2) G // IsOrbitPlusTransition G S S' } :=
    fun _ _ ↦ none
  refine ⟨chooseFlip, choosePlus, ?_⟩
  have hrm : removeZeroScheme S₂_zero = strassenGScheme (ZMod 2) := by
    ext : 1
    rw [removeZeroScheme_tensors]
    exact herase
  have hcard_str : (strassenGScheme (ZMod 2)).tensors.card = 7 := by
    rw [strassenGScheme_tensors, strassenScheme_card (ZMod 2)]
  have hcf0 : chooseFlip 0 startingPoint2IndiscreteGScheme = some ⟨S₁, hedge1⟩ := by
    simp [chooseFlip]
  have hcf1 : chooseFlip 1 S₁ = some ⟨S₂_zero, hedge2_flip⟩ := by
    simp [chooseFlip]
  rw [flipGraphSearch, hS0_card]
  unfold flipGraphSearchAux
  simp only [show (0 : ℕ) < 5 by decide, ↓reduceDIte, hcf0, h0_not_S₁, ↓reduceIte,
    show ¬ (0 ≥ 10) by decide]
  unfold flipGraphSearchAux
  simp only [show (1 : ℕ) < 5 by decide, ↓reduceDIte, hcf1, h0_in, ↓reduceIte, hrm, hcard_str,
    show (7 : ℕ) < 13 by decide, show (7 : ℕ) ≤ 7 by decide]

end Algorithm1

end Papers.arxiv_2502_04514

end
