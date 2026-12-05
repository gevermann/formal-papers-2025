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

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Logic.Relation
public import Papers.arxiv_2502_04514.Symmetry

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Flip Graph, Orbit Flips (Theorem 4), and Symmetry Obstructions

This module formalizes Section 3 of Jakob Moosbauer and Michael Poole,
*Flip Graphs with Symmetry and New Matrix Multiplication Schemes* (`arXiv:2502.04514`):

* Definition 3 (`main.tex:310-336`): flips, reductions, and plus-transitions (in arbitrary
  permutations of the three tensor factors), their tensor-sum identities (`main.tex:338-346`),
  and symmetry of flips (`main.tex:338`).
* Theorem 4 (`\label{thm:orbit-flip}`, `main.tex:358-430`): orbit flips on full orbits, proved
  both as an unconditional tensor-sum identity (`orbit_flip_sum_unconditional`) and as a
  repaired set-theoretic theorem (`orbit_flip`) with sharp non-collision hypotheses (the
  accompanying set-collision counterexample `orbit_flip_literal_counterexample` is formalized in
  `Papers.arxiv_2502_04514.LiftingAndIdentities`).
* Orbit reductions and orbit plus-transitions (`main.tex:432-436`).
* Definition 5 (`main.tex:443-459`): the `(n, n, n)`-flip graph with symmetry group `G`
  (`FlipGraphEdge`, `FlipGraphReachable`).
* The non-connectivity obstruction when `char(K) ∣ |G|` (`main.tex:468-485`), including the
  smaller-orbit remarks (`main.tex:476-481`).
-/

public section

namespace Papers.arxiv_2502_04514

section FactorPermutations

variable {n : ℕ} {K : Type*} [CommRing K]

/-- Place three matrix factors `A, B, C` into the three tensor slots permuted by
`σ : Equiv.Perm (Fin 3)` (without transposition), encoding "arbitrary permutations of `A, B`
and `C`" (`main.tex:335`). -/
@[expose]
def permFactors (σ : Equiv.Perm (Fin 3)) (A B C : Matrix (Fin n) (Fin n) K) : MatTensor n K :=
  let f : Fin 3 → Matrix (Fin n) (Fin n) K := ![A, B, C]
  pureTensor (f (σ⁻¹ 0)) (f (σ⁻¹ 1)) (f (σ⁻¹ 2))

private lemma perm_fin3_mem' (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 2 ∨
      σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = Equiv.swap 1 2 * Equiv.swap 0 1 := by
  revert σ
  decide

@[simp]
theorem permFactors_one (A B C : Matrix (Fin n) (Fin n) K) :
    permFactors 1 A B C = pureTensor A B C := by
  simp [permFactors]

private lemma permFactors_swap01 (A B C : Matrix (Fin n) (Fin n) K) :
    permFactors (Equiv.swap 0 1) A B C = pureTensor B A C := by
  have h2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  simp [permFactors, h2]

private lemma permFactors_swap12 (A B C : Matrix (Fin n) (Fin n) K) :
    permFactors (Equiv.swap 1 2) A B C = pureTensor A C B := by
  have h0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  simp [permFactors, h0]

/-- Swapping the first and third factor slots in `permFactors` gives `C ⊗ B ⊗ A`. -/
theorem permFactors_swap02 (A B C : Matrix (Fin n) (Fin n) K) :
    permFactors (Equiv.swap 0 2) A B C = pureTensor C B A := by
  have h1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  simp [permFactors, h1]

private lemma permFactors_c1 (A B C : Matrix (Fin n) (Fin n) K) :
    permFactors (Equiv.swap 0 1 * Equiv.swap 1 2) A B C = pureTensor C A B := by
  have h0 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ 0 = 2 := by decide
  have h1 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ 1 = 0 := by decide
  have h2 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ 2 = 1 := by decide
  dsimp only [permFactors]
  rw [h0, h1, h2]
  rfl

private lemma permFactors_c2 (A B C : Matrix (Fin n) (Fin n) K) :
    permFactors (Equiv.swap 1 2 * Equiv.swap 0 1) A B C = pureTensor B C A := by
  have h0 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3))⁻¹ 0 = 1 := by decide
  have h1 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3))⁻¹ 1 = 2 := by decide
  have h2 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3))⁻¹ 2 = 0 := by decide
  dsimp only [permFactors]
  rw [h0, h1, h2]
  rfl

theorem isRankOne_permFactors (σ : Equiv.Perm (Fin 3)) (A B C : Matrix (Fin n) (Fin n) K) :
    IsRankOne (permFactors σ A B C) :=
  isRankOne_pureTensor _ _ _

theorem permFactors_add_0 (σ : Equiv.Perm (Fin 3)) (A₁ A₂ B C : Matrix (Fin n) (Fin n) K) :
    permFactors σ (A₁ + A₂) B C = permFactors σ A₁ B C + permFactors σ A₂ B C := by
  rcases perm_fin3_mem' σ with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [permFactors_one, pureTensor_add_left]
  · simp [permFactors_swap01, pureTensor_add_mid]
  · simp [permFactors_swap12, pureTensor_add_left]
  · simp [permFactors_swap02, pureTensor_add_right]
  · simp [permFactors_c1, pureTensor_add_mid]
  · simp [permFactors_c2, pureTensor_add_right]

theorem permFactors_add_1 (σ : Equiv.Perm (Fin 3)) (A B₁ B₂ C : Matrix (Fin n) (Fin n) K) :
    permFactors σ A (B₁ + B₂) C = permFactors σ A B₁ C + permFactors σ A B₂ C := by
  rcases perm_fin3_mem' σ with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [permFactors_one, pureTensor_add_mid]
  · simp [permFactors_swap01, pureTensor_add_left]
  · simp [permFactors_swap12, pureTensor_add_right]
  · simp [permFactors_swap02, pureTensor_add_mid]
  · simp [permFactors_c1, pureTensor_add_right]
  · simp [permFactors_c2, pureTensor_add_left]

theorem permFactors_add_2 (σ : Equiv.Perm (Fin 3)) (A B C₁ C₂ : Matrix (Fin n) (Fin n) K) :
    permFactors σ A B (C₁ + C₂) = permFactors σ A B C₁ + permFactors σ A B C₂ := by
  rcases perm_fin3_mem' σ with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [permFactors_one, pureTensor_add_right]
  · simp [permFactors_swap01, pureTensor_add_right]
  · simp [permFactors_swap12, pureTensor_add_mid]
  · simp [permFactors_swap02, pureTensor_add_left]
  · simp [permFactors_c1, pureTensor_add_left]
  · simp [permFactors_c2, pureTensor_add_mid]

theorem permFactors_sub_0 (σ : Equiv.Perm (Fin 3)) (A₁ A₂ B C : Matrix (Fin n) (Fin n) K) :
    permFactors σ (A₁ - A₂) B C = permFactors σ A₁ B C - permFactors σ A₂ B C := by
  rcases perm_fin3_mem' σ with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [permFactors_one, pureTensor_sub_left]
  · simp [permFactors_swap01, pureTensor_sub_mid]
  · simp [permFactors_swap12, pureTensor_sub_left]
  · simp [permFactors_swap02, pureTensor_sub_right]
  · simp [permFactors_c1, pureTensor_sub_mid]
  · simp [permFactors_c2, pureTensor_sub_right]

theorem permFactors_sub_1 (σ : Equiv.Perm (Fin 3)) (A B₁ B₂ C : Matrix (Fin n) (Fin n) K) :
    permFactors σ A (B₁ - B₂) C = permFactors σ A B₁ C - permFactors σ A B₂ C := by
  rcases perm_fin3_mem' σ with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [permFactors_one, pureTensor_sub_mid]
  · simp [permFactors_swap01, pureTensor_sub_left]
  · simp [permFactors_swap12, pureTensor_sub_right]
  · simp [permFactors_swap02, pureTensor_sub_mid]
  · simp [permFactors_c1, pureTensor_sub_right]
  · simp [permFactors_c2, pureTensor_sub_left]

/-- Swapping the last two factors in `permFactors` corresponds to right-multiplying by
`Equiv.swap 1 2`. -/
theorem permFactors_swap12_mul (σ : Equiv.Perm (Fin 3)) (A B C : Matrix (Fin n) (Fin n) K) :
    permFactors (σ * Equiv.swap 1 2) A C B = permFactors σ A B C := by
  have hsw : (Equiv.swap (1 : Fin 3) 2)⁻¹ = Equiv.swap 1 2 := by decide
  have h0 : ∀ r : Fin 3,
      (![A, C, B] : Fin 3 → Matrix (Fin n) (Fin n) K)
        ((σ * Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ r) =
        (![A, B, C] : Fin 3 → Matrix (Fin n) (Fin n) K) (σ⁻¹ r) := by
    intro r
    rw [mul_inv_rev, hsw, Equiv.Perm.coe_mul, Function.comp_apply]
    have hx : ∀ x : Fin 3,
        (![A, C, B] : Fin 3 → Matrix (Fin n) (Fin n) K) (Equiv.swap 1 2 x) =
          (![A, B, C] : Fin 3 → Matrix (Fin n) (Fin n) K) x := by
      intro x
      fin_cases x <;> rfl
    exact hx (σ⁻¹ r)
  dsimp only [permFactors]
  rw [h0 0, h0 1, h0 2]

/-- Core flip identity: `A ⊗ B ⊗ C + A ⊗ B' ⊗ C' = A ⊗ B ⊗ (C + C') + A ⊗ (B' - B) ⊗ C'`
(in any factor permutation `σ`, `main.tex:384-388`). -/
theorem flip_tensor_identity (σ : Equiv.Perm (Fin 3))
    (A B C B' C' : Matrix (Fin n) (Fin n) K) :
    permFactors σ A B C + permFactors σ A B' C' =
      permFactors σ A B (C + C') + permFactors σ A (B' - B) C' := by
  rw [permFactors_add_2, permFactors_sub_1]
  abel

/-- Core reduction identity: `A ⊗ B ⊗ C + A ⊗ B ⊗ C' = A ⊗ B ⊗ (C + C')`
(`main.tex:321-326`). -/
theorem reduction_tensor_identity (σ : Equiv.Perm (Fin 3))
    (A B C C' : Matrix (Fin n) (Fin n) K) :
    permFactors σ A B C + permFactors σ A B C' = permFactors σ A B (C + C') :=
  (permFactors_add_2 σ A B C C').symm

/-- Core plus-transition identity: inverse reduction followed by a flip (`main.tex:342-346`). -/
theorem plusTransition_tensor_identity (σ : Equiv.Perm (Fin 3))
    (A B C A' B' C' : Matrix (Fin n) (Fin n) K) :
    permFactors σ A B C + permFactors σ A' B' C' =
      permFactors σ (A - A') B C + permFactors σ A' B (C + C') +
        permFactors σ A' (B' - B) C' := by
  calc
    permFactors σ A B C + permFactors σ A' B' C'
        = (permFactors σ (A - A') B C + permFactors σ A' B C) + permFactors σ A' B' C' := by
          rw [permFactors_sub_0, sub_add_cancel]
    _ = permFactors σ (A - A') B C + (permFactors σ A' B C + permFactors σ A' B' C') :=
          add_assoc _ _ _
    _ = permFactors σ (A - A') B C +
          (permFactors σ A' B (C + C') + permFactors σ A' (B' - B) C') := by
          rw [flip_tensor_identity]
    _ = _ := (add_assoc _ _ _).symm

end FactorPermutations

section PlainFlipGraph

variable {n : ℕ} {K : Type*} [CommRing K]

/-- `S'` is a flip of `S` (Definition 3, `main.tex:314-319`, in any permutation of the three
factors per `main.tex:335`). -/
def IsFlip (S S' : Finset (MatTensor n K)) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (A B C B' C' : Matrix (Fin n) (Fin n) K),
    let t₁ := permFactors σ A B C
    let t₂ := permFactors σ A B' C'
    let u₁ := permFactors σ A B (C + C')
    let u₂ := permFactors σ A (B' - B) C'
    t₁ ∈ S ∧ t₂ ∈ S ∧ t₁ ≠ t₂ ∧
      by classical exact S' = (S \ {t₁, t₂}) ∪ {u₁, u₂}

/-- `S'` is a reduction of `S` (Definition 3, `main.tex:321-326`, in any permutation of the
three factors). -/
def IsReduction (S S' : Finset (MatTensor n K)) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (A B C C' : Matrix (Fin n) (Fin n) K),
    let t₁ := permFactors σ A B C
    let t₂ := permFactors σ A B C'
    let u := permFactors σ A B (C + C')
    t₁ ∈ S ∧ t₂ ∈ S ∧ t₁ ≠ t₂ ∧
      by classical exact S' = (S \ {t₁, t₂}) ∪ {u}

/-- `S'` is a plus-transition of `S` (Definition 3, `main.tex:328-335`, in any permutation of
the three factors). -/
def IsPlusTransition (S S' : Finset (MatTensor n K)) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (A B C A' B' C' : Matrix (Fin n) (Fin n) K),
    let t₁ := permFactors σ A B C
    let t₂ := permFactors σ A' B' C'
    let u₁ := permFactors σ (A - A') B C
    let u₂ := permFactors σ A' B (C + C')
    let u₃ := permFactors σ A' (B' - B) C'
    t₁ ∈ S ∧ t₂ ∈ S ∧ t₁ ≠ t₂ ∧
      by classical exact S' = (S \ {t₁, t₂}) ∪ {u₁, u₂, u₃}

/-- A collision-free flip of a matrix multiplication scheme is again a matrix multiplication
scheme, and the flip relation is symmetric (`main.tex:338-340`). -/
theorem isMatMulScheme_and_symm_of_flip [DecidableEq (MatTensor n K)]
    {S : Finset (MatTensor n K)} (hS : IsMatMulScheme S)
    (σ : Equiv.Perm (Fin 3)) (A B C B' C' : Matrix (Fin n) (Fin n) K)
    (ht₁ : permFactors σ A B C ∈ S) (ht₂ : permFactors σ A B' C' ∈ S)
    (hne : permFactors σ A B C ≠ permFactors σ A B' C')
    (hu_ne : permFactors σ A B (C + C') ≠ permFactors σ A (B' - B) C')
    (hu₁ : permFactors σ A B (C + C') ∉ S \ {permFactors σ A B C, permFactors σ A B' C'})
    (hu₂ : permFactors σ A (B' - B) C' ∉ S \ {permFactors σ A B C, permFactors σ A B' C'}) :
    let t₁ := permFactors σ A B C
    let t₂ := permFactors σ A B' C'
    let u₁ := permFactors σ A B (C + C')
    let u₂ := permFactors σ A (B' - B) C'
    let S' := (S \ {t₁, t₂}) ∪ {u₁, u₂}
    IsMatMulScheme S' ∧ IsFlip S' S := by
  classical
  dsimp only
  set t₁ := permFactors σ A B C
  set t₂ := permFactors σ A B' C'
  set u₁ := permFactors σ A B (C + C')
  set u₂ := permFactors σ A (B' - B) C'
  set S_rem := S \ {t₁, t₂}
  have hsub : {t₁, t₂} ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hdisj : Disjoint S_rem {u₁, u₂} := by
    rw [Finset.disjoint_right]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  constructor
  · rw [isMatMulScheme_iff]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hS.mem_isRankOne (Finset.mem_sdiff.mp hx).1
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact isRankOne_permFactors _ _ _ _
    · rw [Finset.sum_union hdisj, Finset.sum_pair hu_ne, ← flip_tensor_identity]
      have hpair : ∑ x ∈ ({t₁, t₂} : Finset (MatTensor n K)), x = t₁ + t₂ := Finset.sum_pair hne
      have hsumS : ∑ x ∈ S_rem, x + (t₁ + t₂) = ∑ x ∈ S, x := by
        rw [← hpair, ← Finset.sum_union (Finset.sdiff_disjoint),
          Finset.sdiff_union_of_subset hsub]
      rw [hsumS, hS.sum_eq]
  · refine ⟨σ * Equiv.swap 1 2, A, C', B' - B, C + C', B, ?_, ?_, ?_, ?_⟩
    · simp only [permFactors_swap12_mul]
      exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · simp only [permFactors_swap12_mul]
      exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    · simp only [permFactors_swap12_mul]
      exact hu_ne.symm
    · have hback1 : permFactors (σ * Equiv.swap 1 2) A C' ((B' - B) + B) = t₂ := by
        rw [sub_add_cancel, permFactors_swap12_mul]
      have hback2 : permFactors (σ * Equiv.swap 1 2) A ((C + C') - C') B = t₁ := by
        rw [add_sub_cancel_right, permFactors_swap12_mul]
      simp only [permFactors_swap12_mul, hback1, hback2]
      have hpair_u : ({u₂, u₁} : Finset (MatTensor n K)) = {u₁, u₂} := Finset.pair_comm u₂ u₁
      have hpair_t : ({t₂, t₁} : Finset (MatTensor n K)) = {t₁, t₂} := Finset.pair_comm t₂ t₁
      convert (by
        rw [hpair_u, Finset.union_sdiff_cancel_right hdisj, hpair_t,
          Finset.sdiff_union_of_subset hsub] :
        S = (S_rem ∪ {u₁, u₂}) \ {u₂, u₁} ∪ {t₂, t₁})

/-- A collision-free reduction of a matrix multiplication scheme is again a matrix multiplication
scheme (`main.tex:339-340`). -/
theorem isMatMulScheme_of_reduction [DecidableEq (MatTensor n K)]
    {S : Finset (MatTensor n K)} (hS : IsMatMulScheme S)
    (σ : Equiv.Perm (Fin 3)) (A B C C' : Matrix (Fin n) (Fin n) K)
    (ht₁ : permFactors σ A B C ∈ S) (ht₂ : permFactors σ A B C' ∈ S)
    (hne : permFactors σ A B C ≠ permFactors σ A B C')
    (hu : permFactors σ A B (C + C') ∉ S \ {permFactors σ A B C, permFactors σ A B C'}) :
    IsMatMulScheme
      ((S \ {permFactors σ A B C, permFactors σ A B C'}) ∪ {permFactors σ A B (C + C')}) := by
  set t₁ := permFactors σ A B C
  set t₂ := permFactors σ A B C'
  set u := permFactors σ A B (C + C')
  have hsub : {t₁, t₂} ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hdisj : Disjoint (S \ {t₁, t₂}) {u} := by
    rw [Finset.disjoint_singleton_right]
    exact hu
  rw [isMatMulScheme_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hS.mem_isRankOne (Finset.mem_sdiff.mp hx).1
    · rw [Finset.mem_singleton.mp hx]
      exact isRankOne_permFactors _ _ _ _
  · have hred : u = t₁ + t₂ := (reduction_tensor_identity σ A B C C').symm
    have hpair : ∑ x ∈ ({t₁, t₂} : Finset (MatTensor n K)), x = t₁ + t₂ := Finset.sum_pair hne
    rw [Finset.sum_union hdisj, Finset.sum_singleton, hred, ← hpair,
      ← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub, hS.sum_eq]

/-- A collision-free plus-transition of a matrix multiplication scheme is again a matrix
multiplication scheme (`main.tex:340-346`). -/
theorem isMatMulScheme_of_plusTransition [DecidableEq (MatTensor n K)]
    {S : Finset (MatTensor n K)} (hS : IsMatMulScheme S)
    (σ : Equiv.Perm (Fin 3)) (A B C A' B' C' : Matrix (Fin n) (Fin n) K)
    (ht₁ : permFactors σ A B C ∈ S) (ht₂ : permFactors σ A' B' C' ∈ S)
    (hne : permFactors σ A B C ≠ permFactors σ A' B' C')
    (hu₁₂ : permFactors σ (A - A') B C ≠ permFactors σ A' B (C + C'))
    (hu₁₃ : permFactors σ (A - A') B C ≠ permFactors σ A' (B' - B) C')
    (hu₂₃ : permFactors σ A' B (C + C') ≠ permFactors σ A' (B' - B) C')
    (hu₁ : permFactors σ (A - A') B C ∉ S \ {permFactors σ A B C, permFactors σ A' B' C'})
    (hu₂ : permFactors σ A' B (C + C') ∉ S \ {permFactors σ A B C, permFactors σ A' B' C'})
    (hu₃ : permFactors σ A' (B' - B) C' ∉ S \ {permFactors σ A B C, permFactors σ A' B' C'}) :
    IsMatMulScheme
      ((S \ {permFactors σ A B C, permFactors σ A' B' C'}) ∪
        {permFactors σ (A - A') B C, permFactors σ A' B (C + C'),
          permFactors σ A' (B' - B) C'}) := by
  set t₁ := permFactors σ A B C
  set t₂ := permFactors σ A' B' C'
  set u₁ := permFactors σ (A - A') B C
  set u₂ := permFactors σ A' B (C + C')
  set u₃ := permFactors σ A' (B' - B) C'
  have hsub : {t₁, t₂} ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hdisj : Disjoint (S \ {t₁, t₂}) {u₁, u₂, u₃} := by
    rw [Finset.disjoint_right]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  rw [isMatMulScheme_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hS.mem_isRankOne (Finset.mem_sdiff.mp hx).1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact isRankOne_permFactors _ _ _ _
  · have hnot1 : u₁ ∉ ({u₂, u₃} : Finset (MatTensor n K)) := by
      simp [hu₁₂, hu₁₃]
    have hplus : u₁ + u₂ + u₃ = t₁ + t₂ := (plusTransition_tensor_identity σ A B C A' B' C').symm
    have hpair : ∑ x ∈ ({t₁, t₂} : Finset (MatTensor n K)), x = t₁ + t₂ := Finset.sum_pair hne
    rw [Finset.sum_union hdisj, Finset.sum_insert hnot1, Finset.sum_pair hu₂₃,
      ← add_assoc u₁ u₂ u₃, hplus, ← hpair,
      ← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub, hS.sum_eq]

end PlainFlipGraph

section OrbitFlipTheorem

variable {n : ℕ} {K : Type*} [Field K]

/-- Every symmetry `g ∈ SymmetryGroup n K` preserves the flip identity (`main.tex:374-402`). -/
theorem symAct_flip_identity (g : SymmetryGroup n K) (σ : Equiv.Perm (Fin 3))
    (A B C B' C' : Matrix (Fin n) (Fin n) K) :
    g • permFactors σ A B C + g • permFactors σ A B' C' =
      g • permFactors σ A B (C + C') + g • permFactors σ A (B' - B) C' := by
  rw [← smul_add, flip_tensor_identity, smul_add]

/-- Every symmetry `g ∈ SymmetryGroup n K` preserves the reduction identity. -/
theorem symAct_reduction_identity (g : SymmetryGroup n K) (σ : Equiv.Perm (Fin 3))
    (A B C C' : Matrix (Fin n) (Fin n) K) :
    g • permFactors σ A B C + g • permFactors σ A B C' =
      g • permFactors σ A B (C + C') := by
  rw [← smul_add, reduction_tensor_identity]

/-- Every symmetry `g ∈ SymmetryGroup n K` preserves the plus-transition identity. -/
theorem symAct_plusTransition_identity (g : SymmetryGroup n K) (σ : Equiv.Perm (Fin 3))
    (A B C A' B' C' : Matrix (Fin n) (Fin n) K) :
    g • permFactors σ A B C + g • permFactors σ A' B' C' =
      g • permFactors σ (A - A') B C + g • permFactors σ A' B (C + C') +
        g • permFactors σ A' (B' - B) C' := by
  rw [← smul_add, plusTransition_tensor_identity, smul_add, smul_add]

/-- Over a field `K`, scaling a tensor by an integer `k` scales its orbit sum by `k`:
`∑ x ∈ G · (k • u), x = k • ∑ x ∈ G · u, x`. -/
theorem sum_orbitFinset_zsmul (G : Subgroup (SymmetryGroup n K)) [Finite G]
    (k : ℤ) (u : MatTensor n K) :
    ∑ x ∈ orbitFinset G (k • u), x = k • ∑ x ∈ orbitFinset G u, x := by
  classical
  by_cases hk : (k : K) = 0
  · have hku : k • u = 0 := by
      rw [← Int.cast_smul_eq_zsmul K, hk, zero_smul]
    rw [hku, orbitFinset_zero, Finset.sum_singleton, ← Int.cast_smul_eq_zsmul K, hk, zero_smul]
  · have himg : orbitFinset G (k • u) = (orbitFinset G u).image (fun x ↦ k • x) := by
      ext y
      simp only [mem_orbitFinset_iff, Finset.mem_image]
      constructor
      · rintro ⟨g, hg, rfl⟩
        refine ⟨g • u, ⟨g, hg, rfl⟩, ?_⟩
        rw [← Int.cast_smul_eq_zsmul K, ← Int.cast_smul_eq_zsmul K, smul_comm]
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        refine ⟨g, hg, ?_⟩
        rw [← Int.cast_smul_eq_zsmul K, ← Int.cast_smul_eq_zsmul K, smul_comm]
    have hinj : Set.InjOn (fun x : MatTensor n K ↦ k • x) (orbitFinset G u) := by
      intro x _ y _ hxy
      dsimp only at hxy
      rw [← Int.cast_smul_eq_zsmul K, ← Int.cast_smul_eq_zsmul K] at hxy
      exact smul_right_injective (MatTensor n K) hk hxy
    rw [himg, Finset.sum_image hinj]
    exact (Finset.smul_sum (f := fun x : MatTensor n K ↦ x)).symm

/-- The canonical stabilizer multiplicity `|G| / |G · u|` as an integer (`main.tex:415-417`). -/
noncomputable def orbitMult (G : Subgroup (SymmetryGroup n K)) [Finite G]
    (u : MatTensor n K) : ℤ :=
  (Nat.card G / (orbitFinset G u).card : ℕ)

/-- Summing `g • u` over `g ∈ G` equals the orbit sum of `orbitMult G u • u`
(`main.tex:419-424`). -/
theorem sum_smul_eq_sum_orbitFinset_orbitMult (G : Subgroup (SymmetryGroup n K)) [Fintype G]
    (u : MatTensor n K) :
    (∑ g : G, (g : SymmetryGroup n K) • u) = ∑ x ∈ orbitFinset G (orbitMult G u • u), x := by
  rw [sum_orbitFinset_zsmul, orbitMult, natCast_zsmul,
    sum_smul_eq_stabilizer_smul_sum_orbitFinset]

/-- If `u` has a full `G`-orbit (`|G · u| = |G|`), then `∑ g : G, g • u = ∑ x ∈ G · u, x`
(`main.tex:404-408`). -/
theorem sum_smul_eq_sum_orbitFinset_of_full (G : Subgroup (SymmetryGroup n K)) [Fintype G]
    {u : MatTensor n K} (hfull : (orbitFinset G u).card = Nat.card G) :
    (∑ g : G, (g : SymmetryGroup n K) • u) = ∑ x ∈ orbitFinset G u, x := by
  rw [sum_smul_eq_stabilizer_smul_sum_orbitFinset, hfull,
    Nat.div_self (hfull ▸ orbitFinset_card_pos G u), one_smul]

/-- Over a field `K`, two distinct orbits scaled by their respective canonical stabilizer
multiplicities remain disjoint whenever both scaled representatives are nonzero. -/
theorem disjoint_orbitFinset_orbitMult_of_ne (G : Subgroup (SymmetryGroup n K)) [Finite G]
    {u₁ u₂ : MatTensor n K} (hne : orbitFinset G u₁ ≠ orbitFinset G u₂)
    (h₁ : orbitMult G u₁ • u₁ ≠ 0) (h₂ : orbitMult G u₂ • u₂ ≠ 0) :
    Disjoint (orbitFinset G (orbitMult G u₁ • u₁)) (orbitFinset G (orbitMult G u₂ • u₂)) := by
  classical
  apply orbitFinset_disjoint_of_ne
  intro hEq
  have hmem : orbitMult G u₁ • u₁ ∈ orbitFinset G (orbitMult G u₂ • u₂) := by
    rw [← hEq]
    exact mem_orbitFinset_self G _
  rcases mem_orbitFinset_iff.mp hmem with ⟨g, hg, hgu⟩
  have hk₁ : ((orbitMult G u₁ : ℤ) : K) ≠ 0 := by
    intro h0
    apply h₁
    rw [← Int.cast_smul_eq_zsmul K, h0, zero_smul]
  have hk₂ : ((orbitMult G u₂ : ℤ) : K) ≠ 0 := by
    intro h0
    apply h₂
    rw [← Int.cast_smul_eq_zsmul K, h0, zero_smul]
  have hcard_scale : ∀ (k : ℤ) (v : MatTensor n K), ((k : ℤ) : K) ≠ 0 →
      (orbitFinset G (k • v)).card = (orbitFinset G v).card := by
    intro k v hk
    have himg : orbitFinset G (k • v) = (orbitFinset G v).image (fun x ↦ k • x) := by
      ext y
      simp only [mem_orbitFinset_iff, Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩
        refine ⟨a • v, ⟨a, ha, rfl⟩, ?_⟩
        rw [← Int.cast_smul_eq_zsmul K, ← Int.cast_smul_eq_zsmul K, smul_comm]
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        refine ⟨a, ha, ?_⟩
        rw [← Int.cast_smul_eq_zsmul K, ← Int.cast_smul_eq_zsmul K, smul_comm]
    have hinj : Set.InjOn (fun x : MatTensor n K ↦ k • x) (orbitFinset G v) := by
      intro x _ y _ hxy
      dsimp only at hxy
      rw [← Int.cast_smul_eq_zsmul K, ← Int.cast_smul_eq_zsmul K] at hxy
      exact smul_right_injective (MatTensor n K) hk hxy
    rw [himg, Finset.card_image_of_injOn hinj]
  have hcard_eq : (orbitFinset G u₁).card = (orbitFinset G u₂).card := by
    rw [← hcard_scale (orbitMult G u₁) u₁ hk₁, hEq, hcard_scale (orbitMult G u₂) u₂ hk₂]
  have hmult_eq : orbitMult G u₁ = orbitMult G u₂ := by
    simp only [orbitMult, hcard_eq]
  rw [hmult_eq] at hgu
  have hgu' : ((orbitMult G u₂ : ℤ) : K) • (g • u₂) = ((orbitMult G u₂ : ℤ) : K) • u₁ := by
    rw [← Int.cast_smul_eq_zsmul K, ← Int.cast_smul_eq_zsmul K] at hgu
    rwa [smul_comm] at hgu
  have hu_eq : g • u₂ = u₁ := smul_right_injective (MatTensor n K) hk₂ hgu'
  apply hne
  exact orbitFinset_eq_of_mem (mem_orbitFinset_iff.mpr ⟨g, hg, hu_eq⟩)

/-- For a full `G`-orbit (`|G · u| = |G|`), `orbitMult G u = 1`. -/
theorem orbitMult_of_full (G : Subgroup (SymmetryGroup n K)) [Finite G]
    {u : MatTensor n K} (hfull : (orbitFinset G u).card = Nat.card G) :
    orbitMult G u = 1 := by
  simp [orbitMult, hfull, Nat.div_self (hfull ▸ orbitFinset_card_pos G u)]

/-- Canonical `(λ, λ')` pair for an orbit flip of `u₁, u₂` (`main.tex:414-427`). -/
noncomputable def orbitFlipCoeffs (G : Subgroup (SymmetryGroup n K)) [Finite G]
    (u₁ u₂ : MatTensor n K) : ℤ × ℤ := by
  classical
  exact if orbitFinset G u₁ = orbitFinset G u₂ then
    (2 * orbitMult G u₁, 0)
  else
    (orbitMult G u₁, orbitMult G u₂)

/-- When `u₁` and `u₂` lie in distinct `G`-orbits, `orbitFlipCoeffs` returns their individual
stabilizer multiplicities. -/
theorem orbitFlipCoeffs_of_ne (G : Subgroup (SymmetryGroup n K)) [Finite G]
    {u₁ u₂ : MatTensor n K} (hne : orbitFinset G u₁ ≠ orbitFinset G u₂) :
    orbitFlipCoeffs G u₁ u₂ = (orbitMult G u₁, orbitMult G u₂) := by
  classical
  simp [orbitFlipCoeffs, hne]

/-- Helper: adding a finite set `A` and `B` to `R` preserves the sum when nonzero elements of
`A` and `B` are pairwise disjoint and disjoint from `R`. -/
private lemma sum_union_of_nonzero_disjoint [DecidableEq (MatTensor n K)]
    {R A : Finset (MatTensor n K)} (h : ∀ x ∈ A, x ≠ 0 → x ∉ R) :
    ∑ x ∈ R ∪ A, x = ∑ x ∈ R, x + ∑ x ∈ A, x := by
  have hsub : R ∩ A ⊆ {0} := by
    intro x hx
    rw [Finset.mem_inter] at hx
    rw [Finset.mem_singleton]
    by_contra hne
    exact h x hx.2 hne hx.1
  have hzero : ∑ x ∈ R ∩ A, x = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    exact Finset.mem_singleton.mp (hsub hx)
  have hiu := Finset.sum_union_inter (s₁ := R) (s₂ := A) (f := id)
  dsimp only [id_eq] at hiu
  rw [hzero, add_zero] at hiu
  exact hiu

private lemma mem_orbitFinset_ne_zero_iff (G : Subgroup (SymmetryGroup n K)) [Finite G]
    {u x : MatTensor n K} (hx : x ∈ orbitFinset G u) : x ≠ 0 ↔ u ≠ 0 := by
  rcases mem_orbitFinset_iff.mp hx with ⟨g, _, rfl⟩
  constructor
  · intro h hu; subst hu; exact h (smul_zero g)
  · intro hu h; apply hu; simpa using congrArg (g⁻¹ • ·) h

/-- Unconditional tensor-sum preservation for orbit flips (Theorem 4, `main.tex:358-430`),
holding without any collision hypothesis on `S \ (G · t₁ ∪ G · t₂)`. -/
theorem orbit_flip_sum_unconditional [DecidableEq (MatTensor n K)]
    (G : Subgroup (SymmetryGroup n K)) [Finite G]
    {S T : Finset (MatTensor n K)} (hS : IsMatMulScheme S) (hG : IsGInvariant G S)
    (hT : IsOrbitRepresentatives G S T)
    (σ : Equiv.Perm (Fin 3)) (A B C B' C' : Matrix (Fin n) (Fin n) K)
    (ht₁ : permFactors σ A B C ∈ T) (ht₂ : permFactors σ A B' C' ∈ T)
    (hne : permFactors σ A B C ≠ permFactors σ A B' C')
    (hfull₁ : (orbitFinset G (permFactors σ A B C)).card = Nat.card G)
    (hfull₂ : (orbitFinset G (permFactors σ A B' C')).card = Nat.card G) :
    let t₁ := permFactors σ A B C
    let t₂ := permFactors σ A B' C'
    let u₁ := permFactors σ A B (C + C')
    let u₂ := permFactors σ A (B' - B) C'
    let p := orbitFlipCoeffs G u₁ u₂
    (∑ x ∈ S \ (orbitFinset G t₁ ∪ orbitFinset G t₂), x) +
      (∑ x ∈ orbitFinset G (p.1 • u₁), x) +
      (∑ x ∈ orbitFinset G (p.2 • u₂), x) = matMulTensor n K := by
  classical
  have : Fintype G := Fintype.ofFinite G
  dsimp only
  set t₁ := permFactors σ A B C
  set t₂ := permFactors σ A B' C'
  set u₁ := permFactors σ A B (C + C')
  set u₂ := permFactors σ A (B' - B) C'
  have hsub₁ : orbitFinset G t₁ ⊆ S := orbitFinset_subset_of_isGInvariant hG (hT.subset ht₁)
  have hsub₂ : orbitFinset G t₂ ⊆ S := orbitFinset_subset_of_isGInvariant hG (hT.subset ht₂)
  have hsub12 : orbitFinset G t₁ ∪ orbitFinset G t₂ ⊆ S := Finset.union_subset hsub₁ hsub₂
  have hdisj12 : Disjoint (orbitFinset G t₁) (orbitFinset G t₂) := hT.disjoint ht₁ ht₂ hne
  have hsum_rem :
      (∑ x ∈ S \ (orbitFinset G t₁ ∪ orbitFinset G t₂), x) +
        (∑ x ∈ orbitFinset G t₁, x) + (∑ x ∈ orbitFinset G t₂, x) = matMulTensor n K := by
    rw [add_assoc, ← Finset.sum_union hdisj12, ← Finset.sum_union Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset hsub12, hS.sum_eq]
  have hsum_flip :
      (∑ x ∈ orbitFinset G t₁, x) + (∑ x ∈ orbitFinset G t₂, x) =
        (∑ g : G, (g : SymmetryGroup n K) • u₁) + (∑ g : G, (g : SymmetryGroup n K) • u₂) := by
    rw [← sum_smul_eq_sum_orbitFinset_of_full G hfull₁,
      ← sum_smul_eq_sum_orbitFinset_of_full G hfull₂, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ symAct_flip_identity g.1 σ A B C B' C'
  have hsum_new :
      (∑ x ∈ orbitFinset G ((orbitFlipCoeffs G u₁ u₂).1 • u₁), x) +
        (∑ x ∈ orbitFinset G ((orbitFlipCoeffs G u₁ u₂).2 • u₂), x) =
        (∑ g : G, (g : SymmetryGroup n K) • u₁) + (∑ g : G, (g : SymmetryGroup n K) • u₂) := by
    unfold orbitFlipCoeffs
    split_ifs with hEq
    · simp only [zero_smul, orbitFinset_zero, Finset.sum_singleton, add_zero]
      rw [sum_orbitFinset_zsmul, two_mul, add_zsmul, ← sum_orbitFinset_zsmul,
        ← sum_smul_eq_sum_orbitFinset_orbitMult]
      have hEq2 : (∑ g : G, (g : SymmetryGroup n K) • u₂) =
          ∑ g : G, (g : SymmetryGroup n K) • u₁ := by
        rw [sum_smul_eq_stabilizer_smul_sum_orbitFinset,
          sum_smul_eq_stabilizer_smul_sum_orbitFinset, hEq]
      rw [hEq2]
    · rw [← sum_smul_eq_sum_orbitFinset_orbitMult, ← sum_smul_eq_sum_orbitFinset_orbitMult]
  rw [add_assoc, hsum_new, ← hsum_flip, ← add_assoc, hsum_rem]

/-- **Theorem 4 (`\label{thm:orbit-flip}`, `main.tex:358-372`, repaired for set collisions)**:
Given two distinct full-orbit representatives `t₁ = A ⊗ B ⊗ C, t₂ = A ⊗ B' ⊗ C' ∈ T` whose
newly formed nonzero scaled orbit(s) do not already lie in `S \ (G · t₁ ∪ G · t₂)`, there exist
`λ, λ' ∈ ℤ` such that
`S' = (S \ (G · t₁ ∪ G · t₂)) ∪ G · (λ u₁) ∪ G · (λ' u₂)`
is a `G`-invariant `n × n` matrix multiplication scheme. -/
theorem orbit_flip [DecidableEq (MatTensor n K)]
    (G : Subgroup (SymmetryGroup n K)) [Finite G]
    {S T : Finset (MatTensor n K)} (hS : IsMatMulScheme S) (hG : IsGInvariant G S)
    (hT : IsOrbitRepresentatives G S T)
    (A B C B' C' : Matrix (Fin n) (Fin n) K)
    (ht₁ : pureTensor A B C ∈ T) (ht₂ : pureTensor A B' C' ∈ T)
    (hne : pureTensor A B C ≠ pureTensor A B' C')
    (hfull₁ : (orbitFinset G (pureTensor A B C)).card = Nat.card G)
    (hfull₂ : (orbitFinset G (pureTensor A B' C')).card = Nat.card G)
    (hdisj₁ : let p := orbitFlipCoeffs G (pureTensor A B (C + C')) (pureTensor A (B' - B) C')
      p.1 • pureTensor A B (C + C') ≠ 0 →
        p.1 • pureTensor A B (C + C') ∉
          S \ (orbitFinset G (pureTensor A B C) ∪ orbitFinset G (pureTensor A B' C')))
    (hdisj₂ : let p := orbitFlipCoeffs G (pureTensor A B (C + C')) (pureTensor A (B' - B) C')
      p.2 • pureTensor A (B' - B) C' ≠ 0 →
        p.2 • pureTensor A (B' - B) C' ∉
          S \ (orbitFinset G (pureTensor A B C) ∪ orbitFinset G (pureTensor A B' C'))) :
    ∃ lam lam' : ℤ,
      let S' :=
        (S \ (orbitFinset G (pureTensor A B C) ∪ orbitFinset G (pureTensor A B' C'))) ∪
          orbitFinset G (lam • pureTensor A B (C + C')) ∪
          orbitFinset G (lam' • pureTensor A (B' - B) C')
      IsMatMulScheme S' ∧ IsGInvariant G S' := by
  set t₁ := pureTensor A B C
  set t₂ := pureTensor A B' C'
  set u₁ := pureTensor A B (C + C')
  set u₂ := pureTensor A (B' - B) C'
  set p := orbitFlipCoeffs G u₁ u₂
  set S_rem := S \ (orbitFinset G t₁ ∪ orbitFinset G t₂)
  refine ⟨p.1, p.2, ?_, ?_⟩
  · rw [isMatMulScheme_iff]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hx with hx | hx
        · exact hS.mem_isRankOne (Finset.mem_sdiff.mp hx).1
        · rcases mem_orbitFinset_iff.mp hx with ⟨g, _, rfl⟩
          exact smul_isRankOne g (isRankOne_zsmul p.1 (isRankOne_pureTensor _ _ _))
      · rcases mem_orbitFinset_iff.mp hx with ⟨g, _, rfl⟩
        exact smul_isRankOne g (isRankOne_zsmul p.2 (isRankOne_pureTensor _ _ _))
    · have hSrem_inv : IsGInvariant G S_rem :=
        isGInvariant_sdiff hG (isGInvariant_union (isGInvariant_orbitFinset G t₁)
          (isGInvariant_orbitFinset G t₂))
      have h1_not : ∀ x ∈ orbitFinset G (p.1 • u₁), x ≠ 0 → x ∉ S_rem := by
        intro x hx hx0 hxmem
        have hp1 : p.1 • u₁ ≠ 0 := (mem_orbitFinset_ne_zero_iff G hx).mp hx0
        have hsub : orbitFinset G (p.1 • u₁) ⊆ S_rem := by
          rw [← orbitFinset_eq_of_mem hx]
          exact orbitFinset_subset_of_isGInvariant hSrem_inv hxmem
        exact hdisj₁ hp1 (hsub (mem_orbitFinset_self G _))
      have h2_not : ∀ x ∈ orbitFinset G (p.2 • u₂), x ≠ 0 →
          x ∉ S_rem ∪ orbitFinset G (p.1 • u₁) := by
        intro x hx hx0 hxmem
        have hp2 : p.2 • u₂ ≠ 0 := (mem_orbitFinset_ne_zero_iff G hx).mp hx0
        rcases Finset.mem_union.mp hxmem with hxrem | hxo1
        · have hsub : orbitFinset G (p.2 • u₂) ⊆ S_rem := by
            rw [← orbitFinset_eq_of_mem hx]
            exact orbitFinset_subset_of_isGInvariant hSrem_inv hxrem
          exact hdisj₂ hp2 (hsub (mem_orbitFinset_self G _))
        · have hp1 : p.1 • u₁ ≠ 0 := (mem_orbitFinset_ne_zero_iff G hxo1).mp hx0
          have hne_orb : orbitFinset G u₁ ≠ orbitFinset G u₂ := by
            intro hEq
            have hp2_zero : p.2 = 0 := by
              simp [p, orbitFlipCoeffs, hEq]
            exact hp2 (by rw [hp2_zero, zero_smul])
          have hp_eq : p = (orbitMult G u₁, orbitMult G u₂) := by
            simp [p, orbitFlipCoeffs, hne_orb]
          have hdisj12 := disjoint_orbitFinset_orbitMult_of_ne G hne_orb
            (by simpa [hp_eq] using hp1) (by simpa [hp_eq] using hp2)
          rw [hp_eq] at hxo1 hx
          exact Finset.disjoint_left.mp hdisj12 hxo1 hx
      rw [sum_union_of_nonzero_disjoint h2_not, sum_union_of_nonzero_disjoint h1_not]
      have hsum := orbit_flip_sum_unconditional G hS hG hT 1 A B C B' C'
        (by simpa using ht₁) (by simpa using ht₂) (by simpa using hne)
        (by simpa using hfull₁) (by simpa using hfull₂)
      simpa only [permFactors_one] using hsum
  · exact isGInvariant_union
      (isGInvariant_union
        (isGInvariant_sdiff hG (isGInvariant_union (isGInvariant_orbitFinset G t₁)
          (isGInvariant_orbitFinset G t₂)))
        (isGInvariant_orbitFinset G (p.1 • u₁)))
      (isGInvariant_orbitFinset G (p.2 • u₂))

/-- Orbit reduction (`main.tex:432-436`): replacing two distinct full orbits sharing two factors
by the scaled orbit of their sum preserves `G`-invariance and matrix multiplication validity
under the sharp non-collision condition. -/
theorem orbit_reduction [DecidableEq (MatTensor n K)]
    (G : Subgroup (SymmetryGroup n K)) [Finite G]
    {S T : Finset (MatTensor n K)} (hS : IsMatMulScheme S) (hG : IsGInvariant G S)
    (hT : IsOrbitRepresentatives G S T)
    (σ : Equiv.Perm (Fin 3)) (A B C C' : Matrix (Fin n) (Fin n) K)
    (ht₁ : permFactors σ A B C ∈ T) (ht₂ : permFactors σ A B C' ∈ T)
    (hne : permFactors σ A B C ≠ permFactors σ A B C')
    (hfull₁ : (orbitFinset G (permFactors σ A B C)).card = Nat.card G)
    (hfull₂ : (orbitFinset G (permFactors σ A B C')).card = Nat.card G)
    (hdisj : let u := permFactors σ A B (C + C')
      orbitMult G u • u ≠ 0 →
        orbitMult G u • u ∉
          S \ (orbitFinset G (permFactors σ A B C) ∪ orbitFinset G (permFactors σ A B C'))) :
    let u := permFactors σ A B (C + C')
    let S' :=
      (S \ (orbitFinset G (permFactors σ A B C) ∪ orbitFinset G (permFactors σ A B C'))) ∪
        orbitFinset G (orbitMult G u • u)
    IsMatMulScheme S' ∧ IsGInvariant G S' := by
  classical
  have : Fintype G := Fintype.ofFinite G
  dsimp only
  set t₁ := permFactors σ A B C
  set t₂ := permFactors σ A B C'
  set u := permFactors σ A B (C + C')
  set S_rem := S \ (orbitFinset G t₁ ∪ orbitFinset G t₂)
  have hSrem_inv : IsGInvariant G S_rem :=
    isGInvariant_sdiff hG (isGInvariant_union (isGInvariant_orbitFinset G t₁)
      (isGInvariant_orbitFinset G t₂))
  refine ⟨(isMatMulScheme_iff _).mpr ⟨?_, ?_⟩,
    isGInvariant_union hSrem_inv (isGInvariant_orbitFinset G _)⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hS.mem_isRankOne (Finset.mem_sdiff.mp hx).1
    · rcases mem_orbitFinset_iff.mp hx with ⟨g, _, rfl⟩
      exact smul_isRankOne g (isRankOne_zsmul _ (isRankOne_permFactors _ _ _ _))
  · have hnot : ∀ x ∈ orbitFinset G (orbitMult G u • u), x ≠ 0 → x ∉ S_rem := by
      intro x hx hx0 hxmem
      have hu0 : orbitMult G u • u ≠ 0 := (mem_orbitFinset_ne_zero_iff G hx).mp hx0
      have hsub : orbitFinset G (orbitMult G u • u) ⊆ S_rem := by
        rw [← orbitFinset_eq_of_mem hx]
        exact orbitFinset_subset_of_isGInvariant hSrem_inv hxmem
      exact hdisj hu0 (hsub (mem_orbitFinset_self G _))
    rw [sum_union_of_nonzero_disjoint hnot, ← sum_smul_eq_sum_orbitFinset_orbitMult]
    have hsub12 : orbitFinset G t₁ ∪ orbitFinset G t₂ ⊆ S :=
      Finset.union_subset (orbitFinset_subset_of_isGInvariant hG (hT.subset ht₁))
        (orbitFinset_subset_of_isGInvariant hG (hT.subset ht₂))
    have hdisj12 : Disjoint (orbitFinset G t₁) (orbitFinset G t₂) := hT.disjoint ht₁ ht₂ hne
    have hsum_red :
        (∑ g : G, (g : SymmetryGroup n K) • u) =
          (∑ x ∈ orbitFinset G t₁, x) + (∑ x ∈ orbitFinset G t₂, x) := by
      rw [← sum_smul_eq_sum_orbitFinset_of_full G hfull₁,
        ← sum_smul_eq_sum_orbitFinset_of_full G hfull₂, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ ↦ (symAct_reduction_identity g.1 σ A B C C').symm
    rw [hsum_red, ← Finset.sum_union hdisj12, ← Finset.sum_union Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset hsub12, hS.sum_eq]

/-- Canonical `(λ₁, λ₂, λ₃)` triple for an orbit plus-transition of `u₁, u₂, u₃`, combining
coefficients whenever two or all three generated orbits coincide. -/
noncomputable def orbitPlusCoeffs (G : Subgroup (SymmetryGroup n K)) [Finite G]
    (u₁ u₂ u₃ : MatTensor n K) : ℤ × ℤ × ℤ := by
  classical
  exact
    if orbitFinset G u₁ = orbitFinset G u₂ ∧ orbitFinset G u₁ = orbitFinset G u₃ then
      (3 * orbitMult G u₁, 0, 0)
    else if orbitFinset G u₁ = orbitFinset G u₂ then
      (2 * orbitMult G u₁, 0, orbitMult G u₃)
    else if orbitFinset G u₁ = orbitFinset G u₃ then
      (2 * orbitMult G u₁, orbitMult G u₂, 0)
    else if orbitFinset G u₂ = orbitFinset G u₃ then
      (orbitMult G u₁, 2 * orbitMult G u₂, 0)
    else
      (orbitMult G u₁, orbitMult G u₂, orbitMult G u₃)

/-- Unconditional tensor-sum preservation for orbit plus-transitions (`main.tex:432-436`). -/
theorem orbit_plus_transition_sum_unconditional [DecidableEq (MatTensor n K)]
    (G : Subgroup (SymmetryGroup n K)) [Finite G]
    {S T : Finset (MatTensor n K)} (hS : IsMatMulScheme S) (hG : IsGInvariant G S)
    (hT : IsOrbitRepresentatives G S T)
    (σ : Equiv.Perm (Fin 3)) (A B C A' B' C' : Matrix (Fin n) (Fin n) K)
    (ht₁ : permFactors σ A B C ∈ T) (ht₂ : permFactors σ A' B' C' ∈ T)
    (hne : permFactors σ A B C ≠ permFactors σ A' B' C')
    (hfull₁ : (orbitFinset G (permFactors σ A B C)).card = Nat.card G)
    (hfull₂ : (orbitFinset G (permFactors σ A' B' C')).card = Nat.card G) :
    let t₁ := permFactors σ A B C
    let t₂ := permFactors σ A' B' C'
    let u₁ := permFactors σ (A - A') B C
    let u₂ := permFactors σ A' B (C + C')
    let u₃ := permFactors σ A' (B' - B) C'
    let p := orbitPlusCoeffs G u₁ u₂ u₃
    (∑ x ∈ S \ (orbitFinset G t₁ ∪ orbitFinset G t₂), x) +
      (∑ x ∈ orbitFinset G (p.1 • u₁), x) +
      (∑ x ∈ orbitFinset G (p.2.1 • u₂), x) +
      (∑ x ∈ orbitFinset G (p.2.2 • u₃), x) = matMulTensor n K := by
  classical
  have : Fintype G := Fintype.ofFinite G
  dsimp only
  set t₁ := permFactors σ A B C
  set t₂ := permFactors σ A' B' C'
  set u₁ := permFactors σ (A - A') B C
  set u₂ := permFactors σ A' B (C + C')
  set u₃ := permFactors σ A' (B' - B) C'
  have hsub12 : orbitFinset G t₁ ∪ orbitFinset G t₂ ⊆ S :=
    Finset.union_subset (orbitFinset_subset_of_isGInvariant hG (hT.subset ht₁))
      (orbitFinset_subset_of_isGInvariant hG (hT.subset ht₂))
  have hdisj12 : Disjoint (orbitFinset G t₁) (orbitFinset G t₂) := hT.disjoint ht₁ ht₂ hne
  have hsum_rem :
      (∑ x ∈ S \ (orbitFinset G t₁ ∪ orbitFinset G t₂), x) +
        ((∑ x ∈ orbitFinset G t₁, x) + (∑ x ∈ orbitFinset G t₂, x)) = matMulTensor n K := by
    rw [← Finset.sum_union hdisj12, ← Finset.sum_union Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset hsub12, hS.sum_eq]
  have hsum_plus :
      (∑ x ∈ orbitFinset G t₁, x) + (∑ x ∈ orbitFinset G t₂, x) =
        (∑ g : G, (g : SymmetryGroup n K) • u₁) +
          (∑ g : G, (g : SymmetryGroup n K) • u₂) +
          (∑ g : G, (g : SymmetryGroup n K) • u₃) := by
    rw [← sum_smul_eq_sum_orbitFinset_of_full G hfull₁,
      ← sum_smul_eq_sum_orbitFinset_of_full G hfull₂, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ symAct_plusTransition_identity g.1 σ A B C A' B' C'
  have heq_sum : ∀ {x y : MatTensor n K}, orbitFinset G x = orbitFinset G y →
      (∑ g : G, (g : SymmetryGroup n K) • y) = ∑ g : G, (g : SymmetryGroup n K) • x := by
    intro x y h
    rw [sum_smul_eq_stabilizer_smul_sum_orbitFinset,
      sum_smul_eq_stabilizer_smul_sum_orbitFinset, h]
  have hsum_new :
      (∑ x ∈ orbitFinset G ((orbitPlusCoeffs G u₁ u₂ u₃).1 • u₁), x) +
        (∑ x ∈ orbitFinset G ((orbitPlusCoeffs G u₁ u₂ u₃).2.1 • u₂), x) +
        (∑ x ∈ orbitFinset G ((orbitPlusCoeffs G u₁ u₂ u₃).2.2 • u₃), x) =
        (∑ g : G, (g : SymmetryGroup n K) • u₁) +
          (∑ g : G, (g : SymmetryGroup n K) • u₂) +
          (∑ g : G, (g : SymmetryGroup n K) • u₃) := by
    unfold orbitPlusCoeffs
    split_ifs with h123 h12 h13 h23
    · simp only [zero_smul, orbitFinset_zero, Finset.sum_singleton, add_zero]
      rw [sum_orbitFinset_zsmul, show (3 : ℤ) * orbitMult G u₁ =
        orbitMult G u₁ + orbitMult G u₁ + orbitMult G u₁ by ring, add_zsmul, add_zsmul,
        ← sum_orbitFinset_zsmul, ← sum_smul_eq_sum_orbitFinset_orbitMult,
        heq_sum h123.1, heq_sum h123.2]
    · simp only [zero_smul, orbitFinset_zero, Finset.sum_singleton, add_zero]
      rw [sum_orbitFinset_zsmul, two_mul, add_zsmul, ← sum_orbitFinset_zsmul,
        ← sum_smul_eq_sum_orbitFinset_orbitMult, ← sum_smul_eq_sum_orbitFinset_orbitMult,
        heq_sum h12]
    · simp only [zero_smul, orbitFinset_zero, Finset.sum_singleton, add_zero]
      rw [sum_orbitFinset_zsmul, two_mul, add_zsmul, ← sum_orbitFinset_zsmul,
        ← sum_smul_eq_sum_orbitFinset_orbitMult, ← sum_smul_eq_sum_orbitFinset_orbitMult,
        heq_sum h13]
      abel
    · simp only [zero_smul, orbitFinset_zero, Finset.sum_singleton, add_zero]
      rw [← sum_smul_eq_sum_orbitFinset_orbitMult, sum_orbitFinset_zsmul, two_mul, add_zsmul,
        ← sum_orbitFinset_zsmul, ← sum_smul_eq_sum_orbitFinset_orbitMult, heq_sum h23]
      abel
    · rw [← sum_smul_eq_sum_orbitFinset_orbitMult, ← sum_smul_eq_sum_orbitFinset_orbitMult,
        ← sum_smul_eq_sum_orbitFinset_orbitMult]
  calc
    (∑ x ∈ S \ (orbitFinset G t₁ ∪ orbitFinset G t₂), x) +
        (∑ x ∈ orbitFinset G ((orbitPlusCoeffs G u₁ u₂ u₃).1 • u₁), x) +
        (∑ x ∈ orbitFinset G ((orbitPlusCoeffs G u₁ u₂ u₃).2.1 • u₂), x) +
        (∑ x ∈ orbitFinset G ((orbitPlusCoeffs G u₁ u₂ u₃).2.2 • u₃), x)
        = (∑ x ∈ S \ (orbitFinset G t₁ ∪ orbitFinset G t₂), x) +
            ((∑ x ∈ orbitFinset G ((orbitPlusCoeffs G u₁ u₂ u₃).1 • u₁), x) +
              (∑ x ∈ orbitFinset G ((orbitPlusCoeffs G u₁ u₂ u₃).2.1 • u₂), x) +
              (∑ x ∈ orbitFinset G ((orbitPlusCoeffs G u₁ u₂ u₃).2.2 • u₃), x)) := by abel
    _ = (∑ x ∈ S \ (orbitFinset G t₁ ∪ orbitFinset G t₂), x) +
          ((∑ x ∈ orbitFinset G t₁, x) + (∑ x ∈ orbitFinset G t₂, x)) := by
          rw [hsum_new, ← hsum_plus]
    _ = matMulTensor n K := hsum_rem

/-- Orbit plus-transition (`main.tex:432-436`): replacing two distinct full orbits by the three
scaled orbits of a plus-transition preserves `G`-invariance and matrix multiplication validity
under the sharp non-collision conditions on nonzero scaled orbits. -/
theorem orbit_plus_transition [DecidableEq (MatTensor n K)]
    (G : Subgroup (SymmetryGroup n K)) [Finite G]
    {S T : Finset (MatTensor n K)} (hS : IsMatMulScheme S) (hG : IsGInvariant G S)
    (hT : IsOrbitRepresentatives G S T)
    (σ : Equiv.Perm (Fin 3)) (A B C A' B' C' : Matrix (Fin n) (Fin n) K)
    (ht₁ : permFactors σ A B C ∈ T) (ht₂ : permFactors σ A' B' C' ∈ T)
    (hne : permFactors σ A B C ≠ permFactors σ A' B' C')
    (hfull₁ : (orbitFinset G (permFactors σ A B C)).card = Nat.card G)
    (hfull₂ : (orbitFinset G (permFactors σ A' B' C')).card = Nat.card G)
    (hdisj₁ :
      let u₁ := permFactors σ (A - A') B C
      let u₂ := permFactors σ A' B (C + C')
      let u₃ := permFactors σ A' (B' - B) C'
      let p := orbitPlusCoeffs G u₁ u₂ u₃
      p.1 • u₁ ≠ 0 →
        p.1 • u₁ ∉
          S \ (orbitFinset G (permFactors σ A B C) ∪ orbitFinset G (permFactors σ A' B' C')))
    (hdisj₂ :
      let u₁ := permFactors σ (A - A') B C
      let u₂ := permFactors σ A' B (C + C')
      let u₃ := permFactors σ A' (B' - B) C'
      let p := orbitPlusCoeffs G u₁ u₂ u₃
      p.2.1 • u₂ ≠ 0 →
        p.2.1 • u₂ ∉
          (S \ (orbitFinset G (permFactors σ A B C) ∪ orbitFinset G (permFactors σ A' B' C'))) ∪
            orbitFinset G (p.1 • u₁))
    (hdisj₃ :
      let u₁ := permFactors σ (A - A') B C
      let u₂ := permFactors σ A' B (C + C')
      let u₃ := permFactors σ A' (B' - B) C'
      let p := orbitPlusCoeffs G u₁ u₂ u₃
      p.2.2 • u₃ ≠ 0 →
        p.2.2 • u₃ ∉
          (S \ (orbitFinset G (permFactors σ A B C) ∪ orbitFinset G (permFactors σ A' B' C'))) ∪
            orbitFinset G (p.1 • u₁) ∪ orbitFinset G (p.2.1 • u₂)) :
    let u₁ := permFactors σ (A - A') B C
    let u₂ := permFactors σ A' B (C + C')
    let u₃ := permFactors σ A' (B' - B) C'
    let p := orbitPlusCoeffs G u₁ u₂ u₃
    let S' :=
      (S \ (orbitFinset G (permFactors σ A B C) ∪ orbitFinset G (permFactors σ A' B' C'))) ∪
        orbitFinset G (p.1 • u₁) ∪ orbitFinset G (p.2.1 • u₂) ∪ orbitFinset G (p.2.2 • u₃)
    IsMatMulScheme S' ∧ IsGInvariant G S' := by
  intro u₁ u₂ u₃ p S'
  set S_rem := S \ (orbitFinset G (permFactors σ A B C) ∪ orbitFinset G (permFactors σ A' B' C'))
  have hSrem_inv : IsGInvariant G S_rem :=
    isGInvariant_sdiff hG (isGInvariant_union (isGInvariant_orbitFinset G (permFactors σ A B C))
      (isGInvariant_orbitFinset G (permFactors σ A' B' C')))
  have hS1_inv : IsGInvariant G (S_rem ∪ orbitFinset G (p.1 • u₁)) :=
    isGInvariant_union hSrem_inv (isGInvariant_orbitFinset G _)
  have hS2_inv : IsGInvariant G (S_rem ∪ orbitFinset G (p.1 • u₁) ∪ orbitFinset G (p.2.1 • u₂)) :=
    isGInvariant_union hS1_inv (isGInvariant_orbitFinset G _)
  refine ⟨(isMatMulScheme_iff _).mpr ⟨?_, ?_⟩,
    isGInvariant_union hS2_inv (isGInvariant_orbitFinset G _)⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hx with hx | hx
        · exact hS.mem_isRankOne (Finset.mem_sdiff.mp hx).1
        · rcases mem_orbitFinset_iff.mp hx with ⟨g, _, rfl⟩
          exact smul_isRankOne g (isRankOne_zsmul _ (isRankOne_permFactors _ _ _ _))
      · rcases mem_orbitFinset_iff.mp hx with ⟨g, _, rfl⟩
        exact smul_isRankOne g (isRankOne_zsmul _ (isRankOne_permFactors _ _ _ _))
    · rcases mem_orbitFinset_iff.mp hx with ⟨g, _, rfl⟩
      exact smul_isRankOne g (isRankOne_zsmul _ (isRankOne_permFactors _ _ _ _))
  · have hnot₁ : ∀ x ∈ orbitFinset G (p.1 • u₁), x ≠ 0 → x ∉ S_rem := by
      intro x hx hx0 hxmem
      have hu0 : p.1 • u₁ ≠ 0 := (mem_orbitFinset_ne_zero_iff G hx).mp hx0
      have hsub : orbitFinset G (p.1 • u₁) ⊆ S_rem := by
        rw [← orbitFinset_eq_of_mem hx]
        exact orbitFinset_subset_of_isGInvariant hSrem_inv hxmem
      exact hdisj₁ hu0 (hsub (mem_orbitFinset_self G _))
    have hnot₂ : ∀ x ∈ orbitFinset G (p.2.1 • u₂), x ≠ 0 →
        x ∉ S_rem ∪ orbitFinset G (p.1 • u₁) := by
      intro x hx hx0 hxmem
      have hu0 : p.2.1 • u₂ ≠ 0 := (mem_orbitFinset_ne_zero_iff G hx).mp hx0
      have hsub : orbitFinset G (p.2.1 • u₂) ⊆ S_rem ∪ orbitFinset G (p.1 • u₁) := by
        rw [← orbitFinset_eq_of_mem hx]
        exact orbitFinset_subset_of_isGInvariant hS1_inv hxmem
      exact hdisj₂ hu0 (hsub (mem_orbitFinset_self G _))
    have hnot₃ : ∀ x ∈ orbitFinset G (p.2.2 • u₃), x ≠ 0 →
        x ∉ S_rem ∪ orbitFinset G (p.1 • u₁) ∪ orbitFinset G (p.2.1 • u₂) := by
      intro x hx hx0 hxmem
      have hu0 : p.2.2 • u₃ ≠ 0 := (mem_orbitFinset_ne_zero_iff G hx).mp hx0
      have hsub : orbitFinset G (p.2.2 • u₃) ⊆
          S_rem ∪ orbitFinset G (p.1 • u₁) ∪ orbitFinset G (p.2.1 • u₂) := by
        rw [← orbitFinset_eq_of_mem hx]
        exact orbitFinset_subset_of_isGInvariant hS2_inv hxmem
      exact hdisj₃ hu0 (hsub (mem_orbitFinset_self G _))
    rw [sum_union_of_nonzero_disjoint hnot₃, sum_union_of_nonzero_disjoint hnot₂,
      sum_union_of_nonzero_disjoint hnot₁]
    exact orbit_plus_transition_sum_unconditional G hS hG hT σ A B C A' B' C'
      ht₁ ht₂ hne hfull₁ hfull₂

end OrbitFlipTheorem

section FlipGraphWithSymmetry

variable {n : ℕ} {K : Type*} [Field K]

/-- Orbit-flip edge `(S, S') ∈ E₁` in the `(n, n, n)`-flip graph with symmetry group `G`
(Definition 5, `main.tex:443-459`, allowing arbitrary permutations of the three factors). -/
def IsOrbitFlip (G : Subgroup (SymmetryGroup n K)) [Finite G]
    (S S' : GInvariantScheme n K G) : Prop :=
  ∃ (T : Finset (MatTensor n K)) (σ : Equiv.Perm (Fin 3))
      (A B C B' C' : Matrix (Fin n) (Fin n) K),
    let t₁ := permFactors σ A B C
    let t₂ := permFactors σ A B' C'
    let u₁ := permFactors σ A B (C + C')
    let u₂ := permFactors σ A (B' - B) C'
    let p := orbitFlipCoeffs G u₁ u₂
    IsOrbitRepresentatives G S.tensors T ∧
      t₁ ∈ T ∧ t₂ ∈ T ∧ t₁ ≠ t₂ ∧
      (orbitFinset G t₁).card = Nat.card G ∧
      (orbitFinset G t₂).card = Nat.card G ∧
      by classical exact
        S'.tensors = (S.tensors \ (orbitFinset G t₁ ∪ orbitFinset G t₂)) ∪
          orbitFinset G (p.1 • u₁) ∪ orbitFinset G (p.2 • u₂)

/-- Orbit-reduction edge `(S, S') ∈ E₂` in the `(n, n, n)`-flip graph with symmetry group `G`
(Definition 5, `main.tex:443-459`). -/
def IsOrbitReduction (G : Subgroup (SymmetryGroup n K)) [Finite G]
    (S S' : GInvariantScheme n K G) : Prop :=
  ∃ (T : Finset (MatTensor n K)) (σ : Equiv.Perm (Fin 3))
      (A B C C' : Matrix (Fin n) (Fin n) K),
    let t₁ := permFactors σ A B C
    let t₂ := permFactors σ A B C'
    let u := permFactors σ A B (C + C')
    IsOrbitRepresentatives G S.tensors T ∧
      t₁ ∈ T ∧ t₂ ∈ T ∧ t₁ ≠ t₂ ∧
      (orbitFinset G t₁).card = Nat.card G ∧
      (orbitFinset G t₂).card = Nat.card G ∧
      by classical exact
        S'.tensors = (S.tensors \ (orbitFinset G t₁ ∪ orbitFinset G t₂)) ∪
          orbitFinset G (orbitMult G u • u)

/-- Orbit-plus-transition edge `(S, S') ∈ E₃` in the `(n, n, n)`-flip graph with symmetry group
`G` (Definition 5, `main.tex:443-459`). -/
def IsOrbitPlusTransition (G : Subgroup (SymmetryGroup n K)) [Finite G]
    (S S' : GInvariantScheme n K G) : Prop :=
  ∃ (T : Finset (MatTensor n K)) (σ : Equiv.Perm (Fin 3))
      (A B C A' B' C' : Matrix (Fin n) (Fin n) K),
    let t₁ := permFactors σ A B C
    let t₂ := permFactors σ A' B' C'
    let u₁ := permFactors σ (A - A') B C
    let u₂ := permFactors σ A' B (C + C')
    let u₃ := permFactors σ A' (B' - B) C'
    let p := orbitPlusCoeffs G u₁ u₂ u₃
    IsOrbitRepresentatives G S.tensors T ∧
      t₁ ∈ T ∧ t₂ ∈ T ∧ t₁ ≠ t₂ ∧
      (orbitFinset G t₁).card = Nat.card G ∧
      (orbitFinset G t₂).card = Nat.card G ∧
      by classical exact
        S'.tensors = (S.tensors \ (orbitFinset G t₁ ∪ orbitFinset G t₂)) ∪
          orbitFinset G (p.1 • u₁) ∪ orbitFinset G (p.2.1 • u₂) ∪
          orbitFinset G (p.2.2 • u₃)

/-- Directed edge relation `E₁ ∪ E₂ ∪ E₃` of the `(n, n, n)`-flip graph with symmetry group `G`
(Definition 5, `main.tex:453-454`). -/
def FlipGraphEdge (G : Subgroup (SymmetryGroup n K)) [Finite G]
    (S S' : GInvariantScheme n K G) : Prop :=
  IsOrbitFlip G S S' ∨ IsOrbitReduction G S S' ∨ IsOrbitPlusTransition G S S'

/-- Reachability (directed paths) in the `(n, n, n)`-flip graph with symmetry group `G`. -/
def FlipGraphReachable (G : Subgroup (SymmetryGroup n K)) [Finite G]
    (S S' : GInvariantScheme n K G) : Prop :=
  Relation.ReflTransGen (FlipGraphEdge G) S S'

/-- Constructor for an orbit-flip edge. -/
theorem isOrbitFlip_intro {G : Subgroup (SymmetryGroup n K)} [Finite G]
    {S S' : GInvariantScheme n K G} (T : Finset (MatTensor n K)) (σ : Equiv.Perm (Fin 3))
    (A B C B' C' : Matrix (Fin n) (Fin n) K)
    (hT : IsOrbitRepresentatives G S.tensors T)
    (ht₁ : permFactors σ A B C ∈ T) (ht₂ : permFactors σ A B' C' ∈ T)
    (hne : permFactors σ A B C ≠ permFactors σ A B' C')
    (hfull₁ : (orbitFinset G (permFactors σ A B C)).card = Nat.card G)
    (hfull₂ : (orbitFinset G (permFactors σ A B' C')).card = Nat.card G)
    (heq : by
      classical
      exact S'.tensors = (S.tensors \ (orbitFinset G (permFactors σ A B C) ∪
          orbitFinset G (permFactors σ A B' C'))) ∪
        orbitFinset G ((orbitFlipCoeffs G (permFactors σ A B (C + C'))
          (permFactors σ A (B' - B) C')).1 • permFactors σ A B (C + C')) ∪
        orbitFinset G ((orbitFlipCoeffs G (permFactors σ A B (C + C'))
          (permFactors σ A (B' - B) C')).2 • permFactors σ A (B' - B) C')) :
    IsOrbitFlip G S S' :=
  ⟨T, σ, A, B, C, B', C', hT, ht₁, ht₂, hne, hfull₁, hfull₂, heq⟩

/-- Constructor for an orbit-reduction edge. -/
theorem isOrbitReduction_intro {G : Subgroup (SymmetryGroup n K)} [Finite G]
    {S S' : GInvariantScheme n K G} (T : Finset (MatTensor n K)) (σ : Equiv.Perm (Fin 3))
    (A B C C' : Matrix (Fin n) (Fin n) K)
    (hT : IsOrbitRepresentatives G S.tensors T)
    (ht₁ : permFactors σ A B C ∈ T) (ht₂ : permFactors σ A B C' ∈ T)
    (hne : permFactors σ A B C ≠ permFactors σ A B C')
    (hfull₁ : (orbitFinset G (permFactors σ A B C)).card = Nat.card G)
    (hfull₂ : (orbitFinset G (permFactors σ A B C')).card = Nat.card G)
    (heq : by
      classical
      exact S'.tensors = (S.tensors \ (orbitFinset G (permFactors σ A B C) ∪
          orbitFinset G (permFactors σ A B C'))) ∪
        orbitFinset G (orbitMult G (permFactors σ A B (C + C')) •
          permFactors σ A B (C + C'))) :
    IsOrbitReduction G S S' :=
  ⟨T, σ, A, B, C, C', hT, ht₁, ht₂, hne, hfull₁, hfull₂, heq⟩

/-- An orbit flip yields a flip-graph edge. -/
theorem flipGraphEdge_of_isOrbitFlip {G : Subgroup (SymmetryGroup n K)} [Finite G]
    {S S' : GInvariantScheme n K G} (h : IsOrbitFlip G S S') : FlipGraphEdge G S S' :=
  Or.inl h

/-- An orbit reduction yields a flip-graph edge. -/
theorem flipGraphEdge_of_isOrbitReduction {G : Subgroup (SymmetryGroup n K)} [Finite G]
    {S S' : GInvariantScheme n K G} (h : IsOrbitReduction G S S') : FlipGraphEdge G S S' :=
  Or.inr (Or.inl h)

/-- Reflexivity of `FlipGraphReachable`. -/
theorem flipGraphReachable_refl {G : Subgroup (SymmetryGroup n K)} [Finite G]
    (S : GInvariantScheme n K G) : FlipGraphReachable G S S :=
  Relation.ReflTransGen.refl

/-- Extending a flip-graph path by one edge. -/
theorem flipGraphReachable_tail {G : Subgroup (SymmetryGroup n K)} [Finite G]
    {S₁ S₂ S₃ : GInvariantScheme n K G}
    (h₁₂ : FlipGraphReachable G S₁ S₂) (h₂₃ : FlipGraphEdge G S₂ S₃) :
    FlipGraphReachable G S₁ S₃ :=
  Relation.ReflTransGen.tail h₁₂ h₂₃

private lemma not_mem_orbitFinset_scaled_of_fixed_dvd
    (G : Subgroup (SymmetryGroup n K)) [Finite G] {p : ℕ} [CharP K p] (hp : p ∣ Nat.card G)
    {t : MatTensor n K} (ht0 : t ≠ 0) (htfix : ∀ g ∈ G, g • t = t)
    (c : ℤ) (u : MatTensor n K) :
    t ∉ orbitFinset G ((c * orbitMult G u) • u) := by
  intro hmem
  rcases mem_orbitFinset_iff.mp hmem with ⟨g, hg, hgu⟩
  have htu : (c * orbitMult G u) • u = t := by
    calc
      (c * orbitMult G u) • u = g⁻¹ • g • ((c * orbitMult G u) • u) := (inv_smul_smul g _).symm
      _ = g⁻¹ • t := by rw [hgu]
      _ = t := htfix g⁻¹ (G.inv_mem hg)
  have hk_ne : (((c * orbitMult G u : ℤ) : K)) ≠ 0 := by
    intro h0
    apply ht0
    rw [← htu, ← Int.cast_smul_eq_zsmul K, h0, zero_smul]
  have hufix : ∀ h ∈ G, h • u = u := by
    intro h hh
    have h1 : ((c * orbitMult G u : ℤ) : K) • (h • u) =
        ((c * orbitMult G u : ℤ) : K) • u := by
      calc
        ((c * orbitMult G u : ℤ) : K) • (h • u)
            = h • ((c * orbitMult G u) • u) := by
              rw [← Int.cast_smul_eq_zsmul K, smul_comm]
        _ = h • t := by rw [htu]
        _ = t := htfix h hh
        _ = ((c * orbitMult G u : ℤ) : K) • u := by
              rw [← htu, Int.cast_smul_eq_zsmul]
    exact smul_right_injective (MatTensor n K) hk_ne h1
  have horb1 : (orbitFinset G u).card = 1 := by
    have heq : orbitFinset G u = {u} := by
      ext x
      simp only [mem_orbitFinset_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨h, hh, rfl⟩; exact hufix h hh
      · rintro rfl; exact ⟨1, G.one_mem, one_smul _ _⟩
    rw [heq, Finset.card_singleton]
  have hmult : orbitMult G u = (Nat.card G : ℤ) := by
    simp [orbitMult, horb1]
  have hdiv : ((Nat.card G : ℕ) : K) = 0 := by
    rcases hp with ⟨m, hm⟩
    rw [hm]
    push_cast
    rw [CharP.cast_eq_zero K p, zero_mul]
  apply hk_ne
  rw [hmult]
  push_cast
  rw [hdiv, mul_zero]

/-- **Non-connectivity obstruction (`main.tex:468-485`)**: Over a field `K` of characteristic
`p` dividing `|G|`, no orbit flip, orbit reduction, or orbit plus-transition can ever introduce
a nonzero `G`-fixed tensor `t` into a scheme that does not already contain `t`. -/
theorem not_mem_of_flipGraphEdge_of_fixed_dvd
    (G : Subgroup (SymmetryGroup n K)) [Finite G] {p : ℕ} [CharP K p] (hp : p ∣ Nat.card G)
    {t : MatTensor n K} (ht0 : t ≠ 0) (htfix : ∀ g ∈ G, g • t = t)
    {S S' : GInvariantScheme n K G} (hS : t ∉ S.tensors) (hedge : FlipGraphEdge G S S') :
    t ∉ S'.tensors := by
  classical
  have hzero : t ∉ orbitFinset G ((0 : ℤ) • (0 : MatTensor n K)) := by
    simp [ht0]
  have hzero_any : ∀ u : MatTensor n K, t ∉ orbitFinset G ((0 : ℤ) • u) := by
    intro u; simp [ht0]
  have h1m : ∀ u : MatTensor n K, t ∉ orbitFinset G (orbitMult G u • u) := by
    intro u
    simpa [one_mul] using not_mem_orbitFinset_scaled_of_fixed_dvd G hp ht0 htfix 1 u
  have h2m : ∀ u : MatTensor n K, t ∉ orbitFinset G ((2 * orbitMult G u) • u) :=
    not_mem_orbitFinset_scaled_of_fixed_dvd G hp ht0 htfix 2
  have h3m : ∀ u : MatTensor n K, t ∉ orbitFinset G ((3 * orbitMult G u) • u) :=
    not_mem_orbitFinset_scaled_of_fixed_dvd G hp ht0 htfix 3
  rcases hedge with hflip | hred | hplus
  · rcases hflip with ⟨T, σ, A, B, C, B', C', _, _, _, _, _, _, hS'⟩
    rw [hS']
    intro ht
    rcases Finset.mem_union.mp ht with ht | ht
    · rcases Finset.mem_union.mp ht with ht | ht
      · exact hS (Finset.mem_sdiff.mp ht).1
      · unfold orbitFlipCoeffs at ht
        split_ifs at ht
        · exact h2m _ ht
        · exact h1m _ ht
    · unfold orbitFlipCoeffs at ht
      split_ifs at ht
      · exact hzero_any _ ht
      · exact h1m _ ht
  · rcases hred with ⟨T, σ, A, B, C, C', _, _, _, _, _, _, hS'⟩
    rw [hS']
    intro ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact hS (Finset.mem_sdiff.mp ht).1
    · exact h1m _ ht
  · rcases hplus with ⟨T, σ, A, B, C, A', B', C', _, _, _, _, _, _, hS'⟩
    rw [hS']
    intro ht
    rcases Finset.mem_union.mp ht with ht | ht
    · rcases Finset.mem_union.mp ht with ht | ht
      · rcases Finset.mem_union.mp ht with ht | ht
        · exact hS (Finset.mem_sdiff.mp ht).1
        · unfold orbitPlusCoeffs at ht
          split_ifs at ht
          · exact h3m _ ht
          · exact h2m _ ht
          · exact h2m _ ht
          · exact h1m _ ht
          · exact h1m _ ht
      · unfold orbitPlusCoeffs at ht
        split_ifs at ht
        · exact hzero_any _ ht
        · exact hzero_any _ ht
        · exact h1m _ ht
        · exact h2m _ ht
        · exact h1m _ ht
    · unfold orbitPlusCoeffs at ht
      split_ifs at ht
      · exact hzero_any _ ht
      · exact h1m _ ht
      · exact hzero_any _ ht
      · exact hzero_any _ ht
      · exact h1m _ ht

/-- Multi-step non-reachability in the symmetric flip graph when `char(K) ∣ |G|`
(`main.tex:481-485`). -/
theorem not_mem_of_flipGraphReachable_of_fixed_dvd
    (G : Subgroup (SymmetryGroup n K)) [Finite G] {p : ℕ} [CharP K p] (hp : p ∣ Nat.card G)
    {t : MatTensor n K} (ht0 : t ≠ 0) (htfix : ∀ g ∈ G, g • t = t)
    {S S' : GInvariantScheme n K G} (hS : t ∉ S.tensors)
    (hreach : FlipGraphReachable G S S') :
    t ∉ S'.tensors := by
  induction hreach with
  | refl => exact hS
  | tail _ hedge ih => exact not_mem_of_flipGraphEdge_of_fixed_dvd G hp ht0 htfix ih hedge

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

/-- Remark on smaller orbits over `ZMod 2` (`main.tex:476-481`): a `C₃`-invariant rank-one
tensor `A ⊗ B ⊗ C ≠ 0` over `ZMod 2` has `A = B = C`, so no two distinct `C₃`-invariant
nonzero rank-one tensors can share a factor (preventing flips on orbits of size 1 or 3). -/
theorem eq_of_c3_fixed_pureTensor_zmod2 {n : ℕ}
    {A B C : Matrix (Fin n) (Fin n) (ZMod 2)}
    (h0 : pureTensor A B C ≠ 0)
    (hfix : symC3Gen n (ZMod 2) • pureTensor A B C = pureTensor A B C) :
    A = B ∧ B = C := by
  have hne : ∃ a b c : Fin n × Fin n, A a.1 a.2 * B b.1 b.2 * C c.1 c.2 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply h0
    apply ext_toCslibTensor
    intro a b c
    simpa [toCslibTensor_pureTensor] using hall a b c
  rcases hne with ⟨a₀, b₀, c₀, hprod⟩
  have hA0 : A a₀.1 a₀.2 = 1 :=
    zmod2_eq_one_of_ne_zero fun h ↦ hprod (by simp [h])
  have hB0 : B b₀.1 b₀.2 = 1 :=
    zmod2_eq_one_of_ne_zero fun h ↦ hprod (by simp [h])
  have hC0 : C c₀.1 c₀.2 = 1 :=
    zmod2_eq_one_of_ne_zero fun h ↦ hprod (by simp [h])
  rw [symC3Gen_smul_pureTensor] at hfix
  have hfix2 : pureTensor C A B = pureTensor A B C := by
    have h := congrArg (symC3Gen n (ZMod 2) • ·) hfix
    rw [symC3Gen_smul_pureTensor, symC3Gen_smul_pureTensor] at h
    exact h.trans hfix
  have hAB : A = B := by
    ext i j
    have h1 := congrFun (congrFun (congrFun (congrArg (toCslibTensor n (ZMod 2)) hfix)
      (i, j)) b₀) c₀
    have h2 := congrFun (congrFun (congrFun (congrArg (toCslibTensor n (ZMod 2)) hfix)
      a₀) b₀) c₀
    simp only [toCslibTensor_pureTensor, hB0, hC0, mul_one] at h1 h2
    have hBc : B a₀.1 a₀.2 * C b₀.1 b₀.2 * A c₀.1 c₀.2 = 1 := by
      simpa [hA0] using h2
    have hCb0 : C b₀.1 b₀.2 = 1 :=
      zmod2_eq_one_of_ne_zero fun h ↦ by simp [h] at hBc
    have hAc0 : A c₀.1 c₀.2 = 1 :=
      zmod2_eq_one_of_ne_zero fun h ↦ by simp [h] at hBc
    simpa [hCb0, hAc0] using h1.symm
  have hBC : B = C := by
    ext i j
    have h1 := congrFun (congrFun (congrFun (congrArg (toCslibTensor n (ZMod 2)) hfix2)
      (i, j)) b₀) c₀
    have h2 := congrFun (congrFun (congrFun (congrArg (toCslibTensor n (ZMod 2)) hfix2)
      a₀) b₀) c₀
    simp only [toCslibTensor_pureTensor, hB0, hC0, mul_one] at h1 h2
    have hCa : C a₀.1 a₀.2 * A b₀.1 b₀.2 * B c₀.1 c₀.2 = 1 := by
      simpa [hA0] using h2
    have hAb0 : A b₀.1 b₀.2 = 1 :=
      zmod2_eq_one_of_ne_zero fun h ↦ by simp [h] at hCa
    have hBc0 : B c₀.1 c₀.2 = 1 :=
      zmod2_eq_one_of_ne_zero fun h ↦ by simp [h] at hCa
    rw [← hAB]
    simpa [hAb0, hBc0] using h1.symm
  exact ⟨hAB, hBC⟩

end FlipGraphWithSymmetry

section Counterexamples

/-- The standard schoolbook `n × n` matrix multiplication scheme consisting of all `n³` basis
tensors `E_{i,j} ⊗ E_{j,k} ⊗ E_{k,i}`. -/
def standardScheme (n : ℕ) (K : Type*) [CommRing K] [DecidableEq (MatTensor n K)] :
    Finset (MatTensor n K) :=
  (Finset.univ : Finset (Fin n × Fin n × Fin n)).image fun p ↦
    pureTensor (matUnit (K := K) p.1 p.2.1) (matUnit p.2.1 p.2.2) (matUnit p.2.2 p.1)

private lemma standardTerm_inj {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K] :
    Function.Injective (fun p : Fin n × Fin n × Fin n ↦
      pureTensor (matUnit (K := K) p.1 p.2.1) (matUnit p.2.1 p.2.2) (matUnit p.2.2 p.1)) := by
  rintro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ h
  have hcoord := congrFun (congrFun (congrFun (congrArg (toCslibTensor n K) h)
    (i₁, j₁)) (j₁, k₁)) (k₁, i₁)
  simp only [toCslibTensor_pureTensor, matUnit_apply, and_self, ↓reduceIte, mul_one] at hcoord
  by_contra hne
  have h0 : (if i₂ = i₁ ∧ j₂ = j₁ then (1 : K) else 0) *
      (if j₂ = j₁ ∧ k₂ = k₁ then 1 else 0) *
      (if k₂ = k₁ ∧ i₂ = i₁ then 1 else 0) = 0 := by
    by_cases hi : i₂ = i₁ <;> by_cases hj : j₂ = j₁ <;> by_cases hk : k₂ = k₁
    · subst hi; subst hj; subst hk; exact absurd rfl hne
    · simp [hk]
    · simp [hj]
    · simp [hj]
    · simp [hi]
    · simp [hi]
    · simp [hi]
    · simp [hi]
  rw [h0] at hcoord
  exact one_ne_zero hcoord

/-- The standard schoolbook `n × n` scheme is a valid matrix multiplication scheme over every
nontrivial commutative ring. -/
theorem standardScheme_isMatMulScheme (n : ℕ) (K : Type*) [CommRing K] [Nontrivial K]
    [DecidableEq (MatTensor n K)] :
    IsMatMulScheme (standardScheme n K) := by
  rw [isMatMulScheme_iff]
  refine ⟨?_, ?_⟩
  · intro t ht
    rcases Finset.mem_image.mp ht with ⟨p, _, rfl⟩
    exact isRankOne_pureTensor _ _ _
  · rw [standardScheme, Finset.sum_image (fun a _ b _ h ↦ standardTerm_inj h)]
    apply ext_toCslibTensor
    intro a b c
    simp only [map_sum, Finset.sum_apply, toCslibTensor_pureTensor,
      toCslibTensor_matMulTensor_apply, matUnit_apply, Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single a.1]
    · rw [Fintype.sum_eq_single a.2]
      · rw [Fintype.sum_eq_single b.2]
        · by_cases h1 : a.1 = c.2 <;> by_cases h2 : a.2 = b.1 <;> by_cases h3 : b.2 = c.1 <;>
            simp [h1, h2, h3]
        · intro k hk; simp [hk]
      · intro j hj; simp [hj]
    · intro i hi; simp [hi]

/-- Membership characterization for `standardScheme n K`. -/
theorem mem_standardScheme_iff {n : ℕ} {K : Type*} [CommRing K] [DecidableEq (MatTensor n K)]
    {t : MatTensor n K} :
    t ∈ standardScheme n K ↔
      ∃ i j k : Fin n,
        pureTensor (matUnit (K := K) i j) (matUnit j k) (matUnit k i) = t := by
  simp only [standardScheme, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]

end Counterexamples

end Papers.arxiv_2502_04514

end
