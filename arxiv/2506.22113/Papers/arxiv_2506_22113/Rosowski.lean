module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Wood, "Exploring Commutative Matrix
   Multiplication Schemes via Flip Graphs", arXiv:2506.22113, https://arxiv.org/abs/2506.22113.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22113.BilinearMap
public import Papers.arxiv_2506_22113.CommFlip
public import Papers.arxiv_2506_22113.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Rosowski's Commutative Matrix Multiplication Bounds (Theorem 2.16 and Corollary 2.17)

This module formalizes Rosowski's upper bounds on the commutative rank of matrix multiplication
(Theorem 2.16, `main.tex:241-243`) and Wood's transpose improvement (Corollary 2.17,
`main.tex:245-256`) unconditionally under standard Lean axioms over **every** field `F` (including
characteristic `2`), together with:

* **Functoriality and transpose symmetry** (`mapCommTensorSpace`, `concatCommScheme`,
  `commSchemeTranspose`, `commTensorRank_transpose`): vertical concatenation along `m` and
  $(AB)^T = B^T A^T$ symmetry exchanging `l` and `n`.
* **Sharpness counterexample at `m = 1`** (`mul_le_commTensorRank_matMulTensor`,
  `commTensorRank_matMulTensor_m_eq_one`, `rosowski_literal_false_at_3_1_3`): proving
  `l * n ≤ commTensorRank F (commMatMulTensor F l m n)` for `1 ≤ m` and `= l * n` at `m = 1`,
  which refutes the unguarded `m = 1` case of literal Theorem 2.16 and Corollary 2.17 (at
  `(3, 1, 3)`, both formulas yield `7` while the commutative rank is `9` over every field `F`).
* **Constructive characteristic-free proofs of Theorem 2.16 and Corollary 2.17** for all
  `1 ≤ l`, `1 ≤ n`, and `m ≠ 1` (`exists_commScheme_rosowskiBound`,
  `commTensorRank_le_rosowskiBound`, `exists_commScheme_improvedRosowskiBound`,
  `commTensorRank_le_improvedRosowskiBound`, `rosowski_comm_algebra_mul`).
* **Section 4 table check** (`section4_rosowski_table_matches`): verifying that all 40 `Ros.`
  entries in Section 4 (`main.tex:358-397`) equal `improvedRosowskiBound l m n`.
-/

public section

open scoped Sym2

namespace Papers.arxiv_2506_22113

/-! ### Rosowski's bound formulas -/

/-- Rosowski's rank formula from Theorem 2.16 (`main.tex:241-243`):
`(m * (l * n + l + n - 1) + l - 1) / 2` when `m` is odd and `n` is even, and
`m * (l * n + l + n - 1) / 2` otherwise. -/
def rosowskiBound (l m n : ℕ) : ℕ :=
  if Odd m ∧ Even n then (m * (l * n + l + n - 1) + l - 1) / 2
  else (m * (l * n + l + n - 1)) / 2

/-- Transpose-improved Rosowski rank formula from Corollary 2.17 (`main.tex:247-256`):
`(m * (l * n + l + n - 1) + min l n - 1) / 2` when `m` is odd and both `l, n` are even, and
`m * (l * n + l + n - 1) / 2` otherwise. -/
def improvedRosowskiBound (l m n : ℕ) : ℕ :=
  if Odd m ∧ Even l ∧ Even n then (m * (l * n + l + n - 1) + min l n - 1) / 2
  else (m * (l * n + l + n - 1)) / 2

/-- When `m` is not odd, `improvedRosowskiBound l m n` simplifies to
`m * (l * n + l + n - 1) / 2`. -/
theorem improvedRosowskiBound_of_not_odd (l m n : ℕ) (hm : ¬ Odd m) :
    improvedRosowskiBound l m n = (m * (l * n + l + n - 1)) / 2 := by
  simp [improvedRosowskiBound, hm]

/-- For all `l, m, n : ℕ`, `improvedRosowskiBound l m n = min (rosowskiBound l m n)
(rosowskiBound n m l)`. -/
theorem improvedRosowskiBound_eq_min (l m n : ℕ) :
    improvedRosowskiBound l m n = min (rosowskiBound l m n) (rosowskiBound n m l) := by
  unfold improvedRosowskiBound rosowskiBound
  have hcomm : n * l + n + l - 1 = l * n + l + n - 1 := by
    have : n * l + n + l = l * n + l + n := by ring
    omega
  rw [hcomm]
  by_cases hm : Odd m
  · by_cases hl : Even l
    · by_cases hn : Even n
      · simp only [hm, hl, hn, and_self, ↓reduceIte]
        by_cases hln : l ≤ n
        · rw [min_eq_left hln, min_eq_left]
          exact Nat.div_le_div_right (by omega)
        · rw [min_eq_right (le_of_not_ge hln), min_eq_right]
          exact Nat.div_le_div_right (by omega)
      · simp only [hm, hl, hn, and_false, ↓reduceIte, true_and]
        have hn1 : 1 ≤ n := by
          rcases Nat.even_or_odd n with h | ⟨k, rfl⟩
          · exact absurd h hn
          · omega
        rw [min_eq_left]
        exact Nat.div_le_div_right (by omega)
    · by_cases hn : Even n
      · simp only [hm, hl, hn, false_and, and_false, ↓reduceIte, true_and]
        have hl1 : 1 ≤ l := by
          rcases Nat.even_or_odd l with h | ⟨k, rfl⟩
          · exact absurd h hl
          · omega
        rw [min_eq_right]
        exact Nat.div_le_div_right (by omega)
      · simp [hm, hl, hn]
  · simp [hm]

/-! ### Functorial maps on `CommTensorSpace`, vertical concatenation, and transpose symmetry -/

section FunctorialMaps

variable (F : Type*) [Field F]

/-- Pushforward of commutative tensors along linear maps `f : U₁ →ₗ[F] U₁'` and
`g : U₂ →ₗ[F] U₂'`. -/
noncomputable def mapCommTensorSpace {U₁ U₂ U₁' U₂' : Type*}
    [AddCommGroup U₁] [Module F U₁] [AddCommGroup U₂] [Module F U₂]
    [AddCommGroup U₁'] [Module F U₁'] [AddCommGroup U₂'] [Module F U₂']
    (f : U₁ →ₗ[F] U₁') (g : U₂ →ₗ[F] U₂') :
    CommTensorSpace F U₁ U₂ →ₗ[F] CommTensorSpace F U₁' U₂' :=
  liftCommTensor F
    (LinearMap.mk₂' F F
      (fun u₁ u₂ ↦
        { toFun := fun w ↦ commPure F (f u₁) (f u₂) (g w)
          map_add' := fun w₁ w₂ ↦ by simp [map_add, commPure_add_right]
          map_smul' := fun r w ↦ by simp [map_smul, commPure_smul_right] })
      (fun u₁ u₁' u₂ ↦ by ext w; simp [map_add, commPure_add_left])
      (fun r u₁ u₂ ↦ by ext w; simp [map_smul, commPure_smul_left])
      (fun u₁ u₂ u₂' ↦ by ext w; simp [map_add, commPure_add_mid])
      (fun r u₁ u₂ ↦ by ext w; simp [map_smul, commPure_smul_mid]))
    (fun u₁ u₂ w ↦ by
      simp only [LinearMap.mk₂'_apply, LinearMap.coe_mk, AddHom.coe_mk]
      exact commPure_swap F (f u₁) (f u₂) (g w))

/-- Action of `mapCommTensorSpace` on a pure commutative tensor. -/
@[simp]
theorem mapCommTensorSpace_commPure {U₁ U₂ U₁' U₂' : Type*}
    [AddCommGroup U₁] [Module F U₁] [AddCommGroup U₂] [Module F U₂]
    [AddCommGroup U₁'] [Module F U₁'] [AddCommGroup U₂'] [Module F U₂']
    (f : U₁ →ₗ[F] U₁') (g : U₂ →ₗ[F] U₂') (u₁ u₂ : U₁) (w : U₂) :
    mapCommTensorSpace F f g (commPure F u₁ u₂ w) = commPure F (f u₁) (f u₂) (g w) := by
  simp [mapCommTensorSpace]

/-- `mapCommTensorSpace` preserves rank-one commutative tensors. -/
theorem mapCommTensorSpace_isCommRankOne {U₁ U₂ U₁' U₂' : Type*}
    [AddCommGroup U₁] [Module F U₁] [AddCommGroup U₂] [Module F U₂]
    [AddCommGroup U₁'] [Module F U₁'] [AddCommGroup U₂'] [Module F U₂']
    (f : U₁ →ₗ[F] U₁') (g : U₂ →ₗ[F] U₂') {t : CommTensorSpace F U₁ U₂}
    (ht : IsCommRankOne F t) :
    IsCommRankOne F (mapCommTensorSpace F f g t) := by
  rcases (isCommRankOne_iff F).1 ht with ⟨u₁, u₂, w, rfl⟩
  rw [mapCommTensorSpace_commPure]
  exact isCommRankOne_commPure F (f u₁) (f u₂) (g w)

private def embedInputLeft (l m₁ m₂ n : ℕ) :
    CommInputSpace F l m₁ n →ₗ[F] CommInputSpace F l (m₁ + m₂) n where
  toFun u :=
    (Matrix.of fun i j ↦ Fin.addCases (u.1 i) (fun _ ↦ 0) j,
     Matrix.of fun j k ↦ Fin.addCases (fun j₁ ↦ u.2 j₁ k) (fun _ ↦ 0) j)
  map_add' u v := by
    ext i j
    · refine Fin.addCases (fun j₁ ↦ by simp) (fun j₂ ↦ by simp) j
    · refine Fin.addCases (fun j₁ ↦ by simp) (fun j₂ ↦ by simp) i
  map_smul' r u := by
    ext i j
    · refine Fin.addCases (fun j₁ ↦ by simp) (fun j₂ ↦ by simp) j
    · refine Fin.addCases (fun j₁ ↦ by simp) (fun j₂ ↦ by simp) i

private def embedInputRight (l m₁ m₂ n : ℕ) :
    CommInputSpace F l m₂ n →ₗ[F] CommInputSpace F l (m₁ + m₂) n where
  toFun u :=
    (Matrix.of fun i j ↦ Fin.addCases (fun _ ↦ 0) (u.1 i) j,
     Matrix.of fun j k ↦ Fin.addCases (fun _ ↦ 0) (fun j₂ ↦ u.2 j₂ k) j)
  map_add' u v := by
    ext i j
    · refine Fin.addCases (fun j₁ ↦ by simp) (fun j₂ ↦ by simp) j
    · refine Fin.addCases (fun j₁ ↦ by simp) (fun j₂ ↦ by simp) i
  map_smul' r u := by
    ext i j
    · refine Fin.addCases (fun j₁ ↦ by simp) (fun j₂ ↦ by simp) j
    · refine Fin.addCases (fun j₁ ↦ by simp) (fun j₂ ↦ by simp) i

private lemma embedInputLeft_unitA (l m₁ m₂ n : ℕ) (i : Fin l) (j : Fin m₁) :
    embedInputLeft F l m₁ m₂ n (commMatUnitA F l m₁ n i j) =
      commMatUnitA F l (m₁ + m₂) n i (Fin.castAdd m₂ j) := by
  ext a b
  · refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b
    · simp [embedInputLeft, matUnit_apply]
    · simp only [embedInputLeft, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
        Fin.addCases_right, matUnit_apply]
      have hne : Fin.castAdd m₂ j ≠ Fin.natAdd m₁ j₂ := fun h ↦ by
        have hv := congrArg Fin.val h; simp at hv; omega
      simp [hne]
  · refine Fin.addCases (fun _ ↦ by simp [embedInputLeft])
      (fun _ ↦ by simp [embedInputLeft]) a

private lemma embedInputLeft_unitB (l m₁ m₂ n : ℕ) (j : Fin m₁) (k : Fin n) :
    embedInputLeft F l m₁ m₂ n (commMatUnitB F l m₁ n j k) =
      commMatUnitB F l (m₁ + m₂) n (Fin.castAdd m₂ j) k := by
  ext a b
  · refine Fin.addCases (fun _ ↦ by simp [embedInputLeft])
      (fun _ ↦ by simp [embedInputLeft]) b
  · refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) a
    · simp [embedInputLeft, matUnit_apply]
    · simp only [embedInputLeft, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
        Fin.addCases_right, matUnit_apply]
      have hne : Fin.castAdd m₂ j ≠ Fin.natAdd m₁ j₂ := fun h ↦ by
        have hv := congrArg Fin.val h; simp at hv; omega
      simp [hne]

private lemma embedInputRight_unitA (l m₁ m₂ n : ℕ) (i : Fin l) (j : Fin m₂) :
    embedInputRight F l m₁ m₂ n (commMatUnitA F l m₂ n i j) =
      commMatUnitA F l (m₁ + m₂) n i (Fin.natAdd m₁ j) := by
  ext a b
  · refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b
    · simp only [embedInputRight, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
        Fin.addCases_left, matUnit_apply]
      have hne : Fin.natAdd m₁ j ≠ Fin.castAdd m₂ j₁ := fun h ↦ by
        have hv := congrArg Fin.val h; simp at hv; omega
      simp [hne]
    · simp [embedInputRight, matUnit_apply]
  · refine Fin.addCases (fun _ ↦ by simp [embedInputRight])
      (fun _ ↦ by simp [embedInputRight]) a

private lemma embedInputRight_unitB (l m₁ m₂ n : ℕ) (j : Fin m₂) (k : Fin n) :
    embedInputRight F l m₁ m₂ n (commMatUnitB F l m₂ n j k) =
      commMatUnitB F l (m₁ + m₂) n (Fin.natAdd m₁ j) k := by
  ext a b
  · refine Fin.addCases (fun _ ↦ by simp [embedInputRight])
      (fun _ ↦ by simp [embedInputRight]) b
  · refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) a
    · simp only [embedInputRight, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
        Fin.addCases_left, matUnit_apply]
      have hne : Fin.natAdd m₁ j ≠ Fin.castAdd m₂ j₁ := fun h ↦ by
        have hv := congrArg Fin.val h; simp at hv; omega
      simp [hne]
    · simp [embedInputRight, matUnit_apply]

/-- Concatenation of an `(l, m₁, n)` commutative scheme and an `(l, m₂, n)` commutative scheme
along the shared inner dimension `m₁ + m₂`. -/
noncomputable def concatCommScheme {l m₁ m₂ n : ℕ}
    (S₁ : CommMatMulScheme F l m₁ n) (S₂ : CommMatMulScheme F l m₂ n) :
    CommMatMulScheme F l (m₁ + m₂) n :=
  let φ₁ := mapCommTensorSpace F (embedInputLeft F l m₁ m₂ n) LinearMap.id
  let φ₂ := mapCommTensorSpace F (embedInputRight F l m₁ m₂ n) LinearMap.id
  { terms := S₁.terms.map φ₁ + S₂.terms.map φ₂
    isRankOne := by
      intro t ht
      rcases Multiset.mem_add.1 ht with ht₁ | ht₂
      · rcases Multiset.mem_map.1 ht₁ with ⟨x, hx, rfl⟩
        exact mapCommTensorSpace_isCommRankOne F _ _ (S₁.isRankOne x hx)
      · rcases Multiset.mem_map.1 ht₂ with ⟨x, hx, rfl⟩
        exact mapCommTensorSpace_isCommRankOne F _ _ (S₂.isRankOne x hx)
    sum_eq := by
      rw [Multiset.sum_add, ← map_multiset_sum, ← map_multiset_sum, S₁.sum_eq, S₂.sum_eq]
      simp only [commMatMulTensor_eq_sum, map_sum, φ₁, φ₂, mapCommTensorSpace_commPure,
        LinearMap.id_apply, embedInputLeft_unitA, embedInputLeft_unitB,
        embedInputRight_unitA, embedInputRight_unitB]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_add] }

/-- `concatCommScheme` adds the ranks of the two component schemes. -/
@[simp]
theorem concatCommScheme_rank {l m₁ m₂ n : ℕ}
    (S₁ : CommMatMulScheme F l m₁ n) (S₂ : CommMatMulScheme F l m₂ n) :
    (concatCommScheme F S₁ S₂).rank = S₁.rank + S₂.rank := by
  simp [concatCommScheme, CommTensorScheme.rank_eq_card]

private def transposeInputMap (l m n : ℕ) :
    CommInputSpace F l m n →ₗ[F] CommInputSpace F n m l where
  toFun u := (u.2.transpose, u.1.transpose)
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl

private def transposeOutputMap (n l : ℕ) :
    CommOutputSpace F n l →ₗ[F] CommOutputSpace F l n where
  toFun C := C.transpose
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

private lemma transpose_matUnit {p q : ℕ} (a : Fin p) (b : Fin q) :
    (matUnit F a b).transpose = matUnit F b a := by
  ext x y
  simp [matUnit_apply, and_comm]

/-- Transpose map on commutative schemes (`(AB)^T = B^T A^T`, `main.tex:245`), turning an
`(l, m, n)` commutative scheme into an `(n, m, l)` commutative scheme of the same rank. -/
noncomputable def commSchemeTranspose {l m n : ℕ}
    (S : CommMatMulScheme F l m n) : CommMatMulScheme F n m l :=
  let φ := mapCommTensorSpace F (transposeInputMap F l m n) (transposeOutputMap F n l)
  { terms := S.terms.map φ
    isRankOne := by
      intro t ht
      rcases Multiset.mem_map.1 ht with ⟨x, hx, rfl⟩
      exact mapCommTensorSpace_isCommRankOne F _ _ (S.isRankOne x hx)
    sum_eq := by
      rw [← map_multiset_sum, S.sum_eq, commMatMulTensor_eq_sum, commMatMulTensor_eq_sum, map_sum]
      simp only [map_sum, φ, mapCommTensorSpace_commPure]
      have hterm : ∀ (i : Fin l) (j : Fin m) (k : Fin n),
          commPure F (transposeInputMap F l m n (commMatUnitA F l m n i j))
            (transposeInputMap F l m n (commMatUnitB F l m n j k))
            (transposeOutputMap F n l (matUnit F k i)) =
          commPure F (commMatUnitA F n m l k j) (commMatUnitB F n m l j i) (matUnit F i k) := by
        intro i j k
        have hA : transposeInputMap F l m n (commMatUnitA F l m n i j) =
            commMatUnitB F n m l j i := by
          simp [transposeInputMap]
        have hB : transposeInputMap F l m n (commMatUnitB F l m n j k) =
            commMatUnitA F n m l k j := by
          simp [transposeInputMap]
        have hC : transposeOutputMap F n l (matUnit F k i) = matUnit F i k :=
          transpose_matUnit F k i
        rw [hA, hB, hC, commPure_swap]
      simp only [hterm]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext j
        rw [Finset.sum_comm]
      rw [Finset.sum_comm] }

/-- `commSchemeTranspose` preserves the rank of a commutative scheme. -/
@[simp]
theorem commSchemeTranspose_rank {l m n : ℕ} (S : CommMatMulScheme F l m n) :
    (commSchemeTranspose F S).rank = S.rank := by
  simp [commSchemeTranspose, CommTensorScheme.rank_eq_card]

/-- Commutative matrix multiplication tensor rank is symmetric in `(l, n)` (`main.tex:245`). -/
theorem commTensorRank_transpose (l m n : ℕ) :
    commTensorRank F (commMatMulTensor F l m n) =
      commTensorRank F (commMatMulTensor F n m l) := by
  apply le_antisymm
  · rcases exists_commTensorScheme_rank_eq F (commMatMulTensor F n m l) with ⟨S, hS⟩
    calc commTensorRank F (commMatMulTensor F l m n)
        ≤ (commSchemeTranspose F S).rank := (commSchemeTranspose F S).commTensorRank_le_rank
      _ = S.rank := commSchemeTranspose_rank F S
      _ = commTensorRank F (commMatMulTensor F n m l) := hS
  · rcases exists_commTensorScheme_rank_eq F (commMatMulTensor F l m n) with ⟨S, hS⟩
    calc commTensorRank F (commMatMulTensor F n m l)
        ≤ (commSchemeTranspose F S).rank := (commSchemeTranspose F S).commTensorRank_le_rank
      _ = S.rank := commSchemeTranspose_rank F S
      _ = commTensorRank F (commMatMulTensor F l m n) := hS

end FunctorialMaps

/-! ### Exact lower bound at `m = 1` and counterexample to literal Theorem 2.16 at `(3, 1, 3)` -/

section LowerBoundM1

variable (F : Type*) [Field F]

/-- For every `1 ≤ m`, the commutative rank of `(l, m, n)` matrix multiplication is at least
`l * n` over every field `F` (the `l * n` output slices are linearly independent). -/
theorem mul_le_commTensorRank_matMulTensor {l m n : ℕ} (hm : 1 ≤ m) :
    l * n ≤ commTensorRank F (commMatMulTensor F l m n) := by
  classical
  rcases exists_commRankOne_sum_eq_rank F (commMatMulTensor F l m n) with ⟨t, ht, hsum⟩
  let r := commTensorRank F (commMatMulTensor F l m n)
  let V := Sym2 (CommInputIdx l m n) → F
  let slice : CommMatMulTensorSpace F l m n →ₗ[F] (Fin n × Fin l → V) :=
    { toFun := fun T ki s ↦ commMatMulCoord F l m n T (s, ki)
      map_add' := fun T₁ T₂ ↦ by funext ki s; simp
      map_smul' := fun c T ↦ by funext ki s; simp }
  have hex : ∀ p : Fin r, ∃ (v : V) (c : Fin n × Fin l → F),
      ∀ (ki : Fin n × Fin l), slice (t p) ki = c ki • v := by
    intro p
    rcases (isCommRankOne_iff F).1 (ht p) with ⟨u₁, u₂, W, hp⟩
    refine ⟨fun s ↦ ∑ x : CommInputIdx l m n, ∑ y : CommInputIdx l m n,
      if s(x, y) = s then
        (commInputBasis F l m n).repr u₁ x * (commInputBasis F l m n).repr u₂ y
      else 0, fun ki ↦ (commOutputBasis F n l).repr W ki, fun ki ↦ ?_⟩
    funext s
    rw [hp]
    change commMatMulCoord F l m n (commPure F u₁ u₂ W) (s, ki) = _
    rw [commMatMulCoord_eq, commTensorCoord_commPure]
    rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> ring
  choose v c hvc using hex
  let S : Submodule F V := Submodule.span F (Set.range v)
  have hmem : ∀ ki : Fin n × Fin l, slice (commMatMulTensor F l m n) ki ∈ S := by
    intro ki
    rw [← hsum, map_sum, Finset.sum_apply]
    refine Submodule.sum_mem S fun p _ ↦ ?_
    rw [hvc p ki]
    exact Submodule.smul_mem S _ (Submodule.subset_span ⟨p, rfl⟩)
  let f : Fin n × Fin l → S := fun ki ↦ ⟨slice (commMatMulTensor F l m n) ki, hmem ki⟩
  have hli : LinearIndependent F f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ki
    rcases ki with ⟨k, i⟩
    have h0 : (∑ ki' : Fin n × Fin l, g ki' • (f ki' : V)) = 0 := by
      simpa [Submodule.coe_sum] using congrArg Subtype.val hg
    have hval : ∑ ki' : Fin n × Fin l,
        g ki' * commMatMulCoord F l m n (commMatMulTensor F l m n)
          (s(Sum.inl (i, ⟨0, hm⟩), Sum.inr (⟨0, hm⟩, k)), ki') = 0 := by
      simpa [V, f, slice] using congrFun h0 s(Sum.inl (i, ⟨0, hm⟩), Sum.inr (⟨0, hm⟩, k))
    have hev : ∀ ki' : Fin n × Fin l,
        commMatMulCoord F l m n (commMatMulTensor F l m n)
            (s(Sum.inl (i, ⟨0, hm⟩), Sum.inr (⟨0, hm⟩, k)), ki') =
          if (k, i) = ki' then 1 else 0 := by
      intro ⟨k', i'⟩
      rw [commMatMulCoord_commMatMulTensor_AB]
      simp [Prod.mk.injEq, and_comm]
    simp only [hev] at hval
    rw [Finset.sum_eq_single (k, i)] at hval
    · simpa using hval
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ (k, i)) h
  have hcard1 : Fintype.card (Fin n × Fin l) ≤ Module.finrank F S :=
    hli.fintype_card_le_finrank
  have hcard2 : Module.finrank F S ≤ r := by
    calc Module.finrank F S
        ≤ (Set.range v).toFinset.card := finrank_span_le_card (R := F) (Set.range v)
      _ ≤ Fintype.card (Fin r) := by
          rw [Set.toFinset_range]
          exact Finset.card_image_le
      _ = r := Fintype.card_fin r
  have hcard : Fintype.card (Fin n × Fin l) = l * n := by
    simp [Fintype.card_prod, mul_comm]
  exact hcard ▸ hcard1.trans hcard2

/-- For `m = 1`, the exact commutative rank of `(l, 1, n)` matrix multiplication is `l * n` over
every field `F`. -/
theorem commTensorRank_matMulTensor_m_eq_one (l n : ℕ) :
    commTensorRank F (commMatMulTensor F l 1 n) = l * n := by
  apply le_antisymm
  · calc commTensorRank F (commMatMulTensor F l 1 n)
        ≤ (standardCommScheme F l 1 n).rank := (standardCommScheme F l 1 n).commTensorRank_le_rank
      _ = l * 1 * n := standardCommScheme_rank F l 1 n
      _ = l * n := by ring
  · exact mul_le_commTensorRank_matMulTensor F (le_refl 1)

/-- Counterexample to the unguarded `m = 1` case of literal Theorem 2.16 (`main.tex:241-243`) and
Corollary 2.17 (`main.tex:247-256`): at `(l, m, n) = (3, 1, 3)`, both formulas give `7`, while
the commutative rank of `(3, 1, 3)` matrix multiplication is `9` over every field `F`, so no
`(3, 1, 3)` commutative scheme of rank `7` exists. -/
theorem rosowski_literal_false_at_3_1_3 :
    rosowskiBound 3 1 3 = 7 ∧
    improvedRosowskiBound 3 1 3 = 7 ∧
    commTensorRank F (commMatMulTensor F 3 1 3) = 9 ∧
    (¬ ∃ S : CommMatMulScheme F 3 1 3, S.rank ≤ rosowskiBound 3 1 3) ∧
    (¬ ∃ S : CommMatMulScheme F 3 1 3, S.rank ≤ improvedRosowskiBound 3 1 3) := by
  have hrb : rosowskiBound 3 1 3 = 7 := by decide
  have hirb : improvedRosowskiBound 3 1 3 = 7 := by decide
  have hrk : commTensorRank F (commMatMulTensor F 3 1 3) = 9 :=
    commTensorRank_matMulTensor_m_eq_one F 3 3
  refine ⟨hrb, hirb, hrk, ?_, ?_⟩
  · rintro ⟨S, hS⟩
    have hle := S.commTensorRank_le_rank
    omega
  · rintro ⟨S, hS⟩
    have hle := S.commTensorRank_le_rank
    omega

end LowerBoundM1

/-! ### Constructive characteristic-free Rosowski schemes (Theorem 2.16 & Corollary 2.17) -/

section RosowskiConstruction

variable (F : Type*) [Field F]

/-! #### Algebraic identities in `CommTensorSpace` (valid over every field `F`) -/

private lemma rosowski_m2_identity {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module F U₁] [AddCommGroup U₂] [Module F U₂]
    (a0 a1 a01 b0 b1 b10 : U₁) (c : U₂) :
    commPure F (a0 + (b1 - b10)) ((a1 - a01) + b0) c +
    commPure F (b10 - a0) (a1 - a01) c +
    commPure F (a01 - b0) (b1 - b10) c +
    commPure F a01 b10 c =
    commPure F a0 b0 c + commPure F a1 b1 c := by
  simp only [commPure_add_left, commPure_add_mid, commPure_sub_left, commPure_sub_mid]
  rw [commPure_swap F b1 a1 c, commPure_swap F b1 a01 c, commPure_swap F b10 a1 c,
    commPure_swap F b10 a01 c, commPure_swap F b1 b0 c, commPure_swap F b10 b0 c]
  abel

private lemma rosowski_m3_col0_identity {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module F U₁] [AddCommGroup U₂] [Module F U₂]
    (a0 a1 a2 d0 d1 d2 : U₁) (c : U₂) :
    commPure F a0 (a1 + a2 + d0) c -
    commPure F a2 (a0 + a1 - d2) c -
    commPure F (a0 - a2 - d1) a1 c =
    commPure F a0 d0 c + commPure F a1 d1 c + commPure F a2 d2 c := by
  simp only [commPure_add_mid, commPure_sub_left, commPure_sub_mid]
  rw [commPure_swap F a2 a0 c, commPure_swap F a2 a1 c, commPure_swap F d1 a1 c]
  abel

private lemma rosowski_m3_col1_identity {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module F U₁] [AddCommGroup U₂] [Module F U₂]
    (a0 a1 a2 d0 b0 b1 b2 c0 : U₁) (c : U₂) :
    commPure F (a0 + b1) (a1 + (b0 + d0) - c0) c +
    commPure F (a2 + c0) (a0 + b2) c -
    commPure F a0 (a1 + a2 + d0) c -
    commPure F b1 ((b0 + d0) - c0) c -
    commPure F c0 b2 c =
    commPure F a0 b0 c + commPure F a1 b1 c + commPure F a2 b2 c := by
  simp only [commPure_add_left, commPure_add_mid, commPure_sub_mid]
  rw [commPure_swap F b1 a1 c, commPure_swap F a2 a0 c, commPure_swap F c0 a0 c]
  abel

private lemma rosowski_m3_col2_identity {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module F U₁] [AddCommGroup U₂] [Module F U₂]
    (a0 a1 a2 d2 b2 c0 c1 c2 : U₁) (c : U₂) :
    commPure F (a1 + (c2 - d2) - b2) (a2 + c1) c +
    commPure F (a2 + c0) (a0 + b2) c -
    commPure F a2 (a0 + a1 - d2) c -
    commPure F ((c2 - d2) - b2) c1 c -
    commPure F c0 b2 c =
    commPure F a0 c0 c + commPure F a1 c1 c + commPure F a2 c2 c := by
  simp only [commPure_add_left, commPure_add_mid, commPure_sub_left, commPure_sub_mid]
  rw [commPure_swap F a1 a2 c, commPure_swap F c2 a2 c, commPure_swap F d2 a2 c,
    commPure_swap F b2 a2 c, commPure_swap F a2 a0 c, commPure_swap F c0 a0 c]
  abel

private lemma rosowski_m3_colLast_identity {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module F U₁] [AddCommGroup U₂] [Module F U₂]
    (a0 a1 a2 d0 e0 e1 e2 : U₁) (c : U₂) :
    commPure F (a0 + e1) (a1 + a2 + e0 + d0) c +
    commPure F a2 (e2 - e1) c -
    commPure F a0 (a1 + a2 + d0) c -
    commPure F e1 (e0 + d0) c =
    commPure F a0 e0 c + commPure F a1 e1 c + commPure F a2 e2 c := by
  simp only [commPure_add_left, commPure_add_mid, commPure_sub_mid]
  rw [commPure_swap F e1 a1 c, commPure_swap F e1 a2 c]
  abel

private lemma sum_fin_two_mul_add_one {M : Type*} [AddCommMonoid M] (q : ℕ)
    (f : Fin (2 * q + 1) → M) :
    ∑ k : Fin (2 * q + 1), f k =
      f ⟨0, by omega⟩ +
      ∑ r : Fin q, (f ⟨2 * r.val + 1, by omega⟩ + f ⟨2 * r.val + 2, by omega⟩) := by
  induction q with
  | zero => simp
  | succ q ih =>
    let f' : Fin ((2 * q + 2) + 1) → M := fun k ↦ f ⟨k.val, by omega⟩
    have heq : ∑ k : Fin (2 * (q + 1) + 1), f k = ∑ k : Fin ((2 * q + 2) + 1), f' k :=
      Fintype.sum_equiv (finCongr (by omega)) _ _ fun k ↦ by simp [f']
    rw [heq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      ih (fun k ↦ f' k.castSucc.castSucc), Fin.sum_univ_castSucc]
    simp only [f', Fin.castSucc_mk, Fin.val_castSucc, Fin.last, add_assoc]

/-! #### Base scheme for `m = 2` (rank `l * n + l + n - 1`) -/

/-- Characteristic-free `(l, 2, n)` commutative scheme of rank `l * n + l + n - 1` for
`1 ≤ l` and `1 ≤ n`. -/
noncomputable def rosowskiM2Scheme {l n : ℕ} (hl : 1 ≤ l) (hn : 1 ≤ n) :
    CommMatMulScheme F l 2 n :=
  let i0 : Fin l := ⟨0, hl⟩
  let k0 : Fin n := ⟨0, hn⟩
  let A (i : Fin l) (j : Fin 2) := commMatUnitA F l 2 n i j
  let B (j : Fin 2) (k : Fin n) := commMatUnitB F l 2 n j k
  let C (k : Fin n) (i : Fin l) := matUnit F k i
  let tP := (Finset.univ : Finset (Fin l × Fin n)).val.map fun p ↦
    commPure F (A p.1 0 + (B 1 p.2 - B 1 k0)) ((A p.1 1 - A i0 1) + B 0 p.2) (C p.2 p.1)
  let tR := (Finset.univ.erase i0 : Finset (Fin l)).val.map fun i ↦
    commPure F (B 1 k0 - A i 0) (A i 1 - A i0 1) (∑ k : Fin n, C k i)
  let tS := (Finset.univ.erase k0 : Finset (Fin n)).val.map fun k ↦
    commPure F (A i0 1 - B 0 k) (B 1 k - B 1 k0) (∑ i : Fin l, C k i)
  let tT := commPure F (A i0 1) (B 1 k0) (∑ i : Fin l, ∑ k : Fin n, C k i)
  { terms := tT ::ₘ (tP + tR + tS)
    isRankOne := by
      intro x hx
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · exact isCommRankOne_commPure F _ _ _
      · rcases Multiset.mem_add.1 hx with hx | hx
        · rcases Multiset.mem_add.1 hx with hx | hx
          · rcases Multiset.mem_map.1 hx with ⟨_, _, rfl⟩
            exact isCommRankOne_commPure F _ _ _
          · rcases Multiset.mem_map.1 hx with ⟨_, _, rfl⟩
            exact isCommRankOne_commPure F _ _ _
        · rcases Multiset.mem_map.1 hx with ⟨_, _, rfl⟩
          exact isCommRankOne_commPure F _ _ _
    sum_eq := by
      rw [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_add]
      have hP : tP.sum = ∑ i : Fin l, ∑ k : Fin n,
          commPure F (A i 0 + (B 1 k - B 1 k0)) ((A i 1 - A i0 1) + B 0 k) (C k i) := by
        change ∑ p : Fin l × Fin n, _ = _
        rw [Fintype.sum_prod_type]
      have hR : tR.sum = ∑ i : Fin l, ∑ k : Fin n,
          commPure F (B 1 k0 - A i 0) (A i 1 - A i0 1) (C k i) := by
        let g : Fin l → CommMatMulTensorSpace F l 2 n :=
          fun i ↦ commPure F (B 1 k0 - A i 0) (A i 1 - A i0 1) (∑ k : Fin n, C k i)
        change ∑ i ∈ Finset.univ.erase i0, g i = _
        have hzero : g i0 = 0 := by simp [g]
        rw [← zero_add (∑ i ∈ Finset.univ.erase i0, g i), ← hzero,
          Finset.add_sum_erase Finset.univ g (Finset.mem_univ i0)]
        refine Finset.sum_congr rfl fun i _ ↦ commPure_sum_right F _ _ _ _
      have hS : tS.sum = ∑ i : Fin l, ∑ k : Fin n,
          commPure F (A i0 1 - B 0 k) (B 1 k - B 1 k0) (C k i) := by
        let g : Fin n → CommMatMulTensorSpace F l 2 n :=
          fun k ↦ commPure F (A i0 1 - B 0 k) (B 1 k - B 1 k0) (∑ i : Fin l, C k i)
        change ∑ k ∈ Finset.univ.erase k0, g k = _
        have hzero : g k0 = 0 := by simp [g]
        rw [← zero_add (∑ k ∈ Finset.univ.erase k0, g k), ← hzero,
          Finset.add_sum_erase Finset.univ g (Finset.mem_univ k0), Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ commPure_sum_right F _ _ _ _
      have hT : tT = ∑ i : Fin l, ∑ k : Fin n, commPure F (A i0 1) (B 1 k0) (C k i) := by
        simp only [tT, commPure_sum_right]
      rw [hT, hP, hR, hS, commMatMulTensor_eq_sum]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.sum_univ_two]
      have hid := rosowski_m2_identity F (A i 0) (A i 1) (A i0 1) (B 0 k) (B 1 k) (B 1 k0) (C k i)
      abel_nf at hid ⊢
      exact hid }

/-- Rank of `rosowskiM2Scheme`: `l * n + l + n - 1`. -/
@[simp]
theorem rosowskiM2Scheme_rank {l n : ℕ} (hl : 1 ≤ l) (hn : 1 ≤ n) :
    (rosowskiM2Scheme F hl hn).rank = l * n + l + n - 1 := by
  have h1 : (Finset.univ.erase (⟨0, hl⟩ : Fin l)).card = l - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have h2 : (Finset.univ.erase (⟨0, hn⟩ : Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  simp only [rosowskiM2Scheme, CommTensorScheme.rank_eq_card, Multiset.card_cons,
    Multiset.card_add, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, h1, h2]
  omega

/-! #### Base scheme for `m = 3`, odd `n = 2 * q + 1` (rank `3 * (l * q + l + q)`) -/

/-- Characteristic-free `(l, 3, 2 * q + 1)` commutative scheme of rank `3 * (l * q + l + q)`. -/
noncomputable def rosowskiM3OddScheme (l q : ℕ) :
    CommMatMulScheme F l 3 (2 * q + 1) :=
  let n := 2 * q + 1
  let k0 : Fin n := ⟨0, by omega⟩
  let k1 (r : Fin q) : Fin n := ⟨2 * r.val + 1, by omega⟩
  let k2 (r : Fin q) : Fin n := ⟨2 * r.val + 2, by omega⟩
  let A (i : Fin l) (j : Fin 3) := commMatUnitA F l 3 n i j
  let B (j : Fin 3) (k : Fin n) := commMatUnitB F l 3 n j k
  let C (k : Fin n) (i : Fin l) := matUnit F k i
  let tU1 := (Finset.univ : Finset (Fin l)).val.map fun i ↦
    commPure F (A i 0) (A i 1 + A i 2 + B 0 k0) (C k0 i - ∑ r : Fin q, C (k1 r) i)
  let tU2 := (Finset.univ : Finset (Fin l)).val.map fun i ↦
    commPure F (A i 2) (A i 0 + A i 1 - B 2 k0) (- C k0 i - ∑ r : Fin q, C (k2 r) i)
  let tU3 := (Finset.univ : Finset (Fin l)).val.map fun i ↦
    commPure F (A i 0 - A i 2 - B 1 k0) (A i 1) (- C k0 i)
  let tP1 := (Finset.univ : Finset (Fin l × Fin q)).val.map fun p ↦
    commPure F (A p.1 0 + B 1 (k1 p.2))
      (A p.1 1 + (B 0 (k1 p.2) + B 0 k0) - B 0 (k2 p.2)) (C (k1 p.2) p.1)
  let tP2 := (Finset.univ : Finset (Fin l × Fin q)).val.map fun p ↦
    commPure F (A p.1 1 + (B 2 (k2 p.2) - B 2 k0) - B 2 (k1 p.2))
      (A p.1 2 + B 1 (k2 p.2)) (C (k2 p.2) p.1)
  let tP3 := (Finset.univ : Finset (Fin l × Fin q)).val.map fun p ↦
    commPure F (A p.1 2 + B 0 (k2 p.2)) (A p.1 0 + B 2 (k1 p.2))
      (C (k1 p.2) p.1 + C (k2 p.2) p.1)
  let tB1 := (Finset.univ : Finset (Fin q)).val.map fun r ↦
    commPure F (B 1 (k1 r)) ((B 0 (k1 r) + B 0 k0) - B 0 (k2 r)) (- ∑ i : Fin l, C (k1 r) i)
  let tB2 := (Finset.univ : Finset (Fin q)).val.map fun r ↦
    commPure F ((B 2 (k2 r) - B 2 k0) - B 2 (k1 r)) (B 1 (k2 r)) (- ∑ i : Fin l, C (k2 r) i)
  let tB3 := (Finset.univ : Finset (Fin q)).val.map fun r ↦
    commPure F (B 0 (k2 r)) (B 2 (k1 r)) (- ∑ i : Fin l, (C (k1 r) i + C (k2 r) i))
  { terms := tU1 + tU2 + tU3 + tP1 + tP2 + tP3 + tB1 + tB2 + tB3
    isRankOne := by
      intro x hx
      simp only [Multiset.mem_add] at hx
      rcases hx with (((((((hx | hx) | hx) | hx) | hx) | hx) | hx) | hx) | hx <;>
        rcases Multiset.mem_map.1 hx with ⟨_, _, rfl⟩ <;>
        exact isCommRankOne_commPure F _ _ _
    sum_eq := by
      simp only [Multiset.sum_add]
      have hU1 : tU1.sum =
          (∑ i : Fin l, commPure F (A i 0) (A i 1 + A i 2 + B 0 k0) (C k0 i)) -
          ∑ i : Fin l, ∑ r : Fin q,
            commPure F (A i 0) (A i 1 + A i 2 + B 0 k0) (C (k1 r) i) := by
        change ∑ i : Fin l, _ = _
        simp only [commPure_sub_right, commPure_sum_right, Finset.sum_sub_distrib]
      have hU2 : tU2.sum =
          - (∑ i : Fin l, commPure F (A i 2) (A i 0 + A i 1 - B 2 k0) (C k0 i)) -
          ∑ i : Fin l, ∑ r : Fin q,
            commPure F (A i 2) (A i 0 + A i 1 - B 2 k0) (C (k2 r) i) := by
        change ∑ i : Fin l, _ = _
        simp only [commPure_sub_right, commPure_neg_right, commPure_sum_right,
          Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      have hU3 : tU3.sum =
          - ∑ i : Fin l, commPure F (A i 0 - A i 2 - B 1 k0) (A i 1) (C k0 i) := by
        change ∑ i : Fin l, _ = _
        simp only [commPure_neg_right, Finset.sum_neg_distrib]
      have hP1 : tP1.sum = ∑ i : Fin l, ∑ r : Fin q,
          commPure F (A i 0 + B 1 (k1 r))
            (A i 1 + (B 0 (k1 r) + B 0 k0) - B 0 (k2 r)) (C (k1 r) i) := by
        change ∑ p : Fin l × Fin q, _ = _
        rw [Fintype.sum_prod_type]
      have hP2 : tP2.sum = ∑ i : Fin l, ∑ r : Fin q,
          commPure F (A i 1 + (B 2 (k2 r) - B 2 k0) - B 2 (k1 r))
            (A i 2 + B 1 (k2 r)) (C (k2 r) i) := by
        change ∑ p : Fin l × Fin q, _ = _
        rw [Fintype.sum_prod_type]
      have hP3 : tP3.sum =
          (∑ i : Fin l, ∑ r : Fin q,
            commPure F (A i 2 + B 0 (k2 r)) (A i 0 + B 2 (k1 r)) (C (k1 r) i)) +
          (∑ i : Fin l, ∑ r : Fin q,
            commPure F (A i 2 + B 0 (k2 r)) (A i 0 + B 2 (k1 r)) (C (k2 r) i)) := by
        change ∑ p : Fin l × Fin q, _ = _
        rw [Fintype.sum_prod_type]
        simp only [commPure_add_right, Finset.sum_add_distrib]
      have hB1 : tB1.sum = - ∑ i : Fin l, ∑ r : Fin q,
          commPure F (B 1 (k1 r)) ((B 0 (k1 r) + B 0 k0) - B 0 (k2 r)) (C (k1 r) i) := by
        change ∑ r : Fin q, _ = _
        simp only [commPure_neg_right, commPure_sum_right, Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
      have hB2 : tB2.sum = - ∑ i : Fin l, ∑ r : Fin q,
          commPure F ((B 2 (k2 r) - B 2 k0) - B 2 (k1 r)) (B 1 (k2 r)) (C (k2 r) i) := by
        change ∑ r : Fin q, _ = _
        simp only [commPure_neg_right, commPure_sum_right, Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
      have hB3 : tB3.sum =
          - (∑ i : Fin l, ∑ r : Fin q,
              commPure F (B 0 (k2 r)) (B 2 (k1 r)) (C (k1 r) i)) -
          (∑ i : Fin l, ∑ r : Fin q,
              commPure F (B 0 (k2 r)) (B 2 (k1 r)) (C (k2 r) i)) := by
        change ∑ r : Fin q, _ = _
        simp only [commPure_neg_right, commPure_sum_right, commPure_add_right,
          Finset.sum_add_distrib, Finset.sum_neg_distrib, neg_add]
        rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun r i ↦ commPure F (B 0 (k2 r)) (B 2 (k1 r)) (C (k2 r) i))]
        abel
      rw [hU1, hU2, hU3, hP1, hP2, hP3, hB1, hB2, hB3, commMatMulTensor_eq_sum]
      have hcol0 :
          (∑ i : Fin l, commPure F (A i 0) (A i 1 + A i 2 + B 0 k0) (C k0 i)) -
          (∑ i : Fin l, commPure F (A i 2) (A i 0 + A i 1 - B 2 k0) (C k0 i)) -
          (∑ i : Fin l, commPure F (A i 0 - A i 2 - B 1 k0) (A i 1) (C k0 i)) =
          ∑ i : Fin l,
            (commPure F (A i 0) (B 0 k0) (C k0 i) + commPure F (A i 1) (B 1 k0) (C k0 i) +
              commPure F (A i 2) (B 2 k0) (C k0 i)) := by
        simp only [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦
          rosowski_m3_col0_identity F (A i 0) (A i 1) (A i 2) (B 0 k0) (B 1 k0) (B 2 k0) (C k0 i)
      have hcol1 :
          (∑ i : Fin l, ∑ r : Fin q,
            commPure F (A i 0 + B 1 (k1 r))
              (A i 1 + (B 0 (k1 r) + B 0 k0) - B 0 (k2 r)) (C (k1 r) i)) +
          (∑ i : Fin l, ∑ r : Fin q,
            commPure F (A i 2 + B 0 (k2 r)) (A i 0 + B 2 (k1 r)) (C (k1 r) i)) -
          (∑ i : Fin l, ∑ r : Fin q,
            commPure F (A i 0) (A i 1 + A i 2 + B 0 k0) (C (k1 r) i)) -
          (∑ i : Fin l, ∑ r : Fin q,
            commPure F (B 1 (k1 r)) ((B 0 (k1 r) + B 0 k0) - B 0 (k2 r)) (C (k1 r) i)) -
          (∑ i : Fin l, ∑ r : Fin q,
            commPure F (B 0 (k2 r)) (B 2 (k1 r)) (C (k1 r) i)) =
          ∑ i : Fin l, ∑ r : Fin q,
            (commPure F (A i 0) (B 0 (k1 r)) (C (k1 r) i) +
              commPure F (A i 1) (B 1 (k1 r)) (C (k1 r) i) +
              commPure F (A i 2) (B 2 (k1 r)) (C (k1 r) i)) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦
          rosowski_m3_col1_identity F (A i 0) (A i 1) (A i 2) (B 0 k0)
            (B 0 (k1 r)) (B 1 (k1 r)) (B 2 (k1 r)) (B 0 (k2 r)) (C (k1 r) i)
      have hcol2 :
          (∑ i : Fin l, ∑ r : Fin q,
            commPure F (A i 1 + (B 2 (k2 r) - B 2 k0) - B 2 (k1 r))
              (A i 2 + B 1 (k2 r)) (C (k2 r) i)) +
          (∑ i : Fin l, ∑ r : Fin q,
            commPure F (A i 2 + B 0 (k2 r)) (A i 0 + B 2 (k1 r)) (C (k2 r) i)) -
          (∑ i : Fin l, ∑ r : Fin q,
            commPure F (A i 2) (A i 0 + A i 1 - B 2 k0) (C (k2 r) i)) -
          (∑ i : Fin l, ∑ r : Fin q,
            commPure F ((B 2 (k2 r) - B 2 k0) - B 2 (k1 r)) (B 1 (k2 r)) (C (k2 r) i)) -
          (∑ i : Fin l, ∑ r : Fin q,
            commPure F (B 0 (k2 r)) (B 2 (k1 r)) (C (k2 r) i)) =
          ∑ i : Fin l, ∑ r : Fin q,
            (commPure F (A i 0) (B 0 (k2 r)) (C (k2 r) i) +
              commPure F (A i 1) (B 1 (k2 r)) (C (k2 r) i) +
              commPure F (A i 2) (B 2 (k2 r)) (C (k2 r) i)) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦
          rosowski_m3_col2_identity F (A i 0) (A i 1) (A i 2) (B 2 k0) (B 2 (k1 r))
            (B 0 (k2 r)) (B 1 (k2 r)) (B 2 (k2 r)) (C (k2 r) i)
      have hrhs :
          (∑ i : Fin l, ∑ j : Fin 3, ∑ k : Fin n, commPure F (A i j) (B j k) (C k i)) =
            (∑ i : Fin l,
              (commPure F (A i 0) (B 0 k0) (C k0 i) + commPure F (A i 1) (B 1 k0) (C k0 i) +
                commPure F (A i 2) (B 2 k0) (C k0 i))) +
            (∑ i : Fin l, ∑ r : Fin q,
              (commPure F (A i 0) (B 0 (k1 r)) (C (k1 r) i) +
                commPure F (A i 1) (B 1 (k1 r)) (C (k1 r) i) +
                commPure F (A i 2) (B 2 (k1 r)) (C (k1 r) i))) +
            (∑ i : Fin l, ∑ r : Fin q,
              (commPure F (A i 0) (B 0 (k2 r)) (C (k2 r) i) +
                commPure F (A i 1) (B 1 (k2 r)) (C (k2 r) i) +
                commPure F (A i 2) (B 2 (k2 r)) (C (k2 r) i))) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        have := sum_fin_two_mul_add_one q
          (fun k : Fin n ↦ ∑ j : Fin 3, commPure F (A i j) (B j k) (C k i))
        simpa only [Fin.sum_univ_three, Finset.sum_add_distrib, add_assoc] using this
      rw [hrhs, ← hcol0, ← hcol1, ← hcol2]
      abel }

/-- Rank of `rosowskiM3OddScheme`: `3 * (l * q + l + q)`. -/
@[simp]
theorem rosowskiM3OddScheme_rank (l q : ℕ) :
    (rosowskiM3OddScheme F l q).rank = 3 * (l * q + l + q) := by
  simp only [rosowskiM3OddScheme, CommTensorScheme.rank_eq_card, Multiset.card_add,
    Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  ring

/-! #### Base scheme for `m = 3`, even `n = 2 * q + 2` (rank `3 * l * q + 5 * l + 3 * q + 1`) -/

/-- Characteristic-free `(l, 3, 2 * q + 2)` commutative scheme of rank
`3 * l * q + 5 * l + 3 * q + 1`. -/
noncomputable def rosowskiM3EvenScheme (l q : ℕ) :
    CommMatMulScheme F l 3 (2 * q + 2) :=
  let n := 2 * q + 2
  let k0 : Fin n := ⟨0, by omega⟩
  let k1 (r : Fin q) : Fin n := ⟨2 * r.val + 1, by omega⟩
  let k2 (r : Fin q) : Fin n := ⟨2 * r.val + 2, by omega⟩
  let kL : Fin n := ⟨2 * q + 1, by omega⟩
  let A (i : Fin l) (j : Fin 3) := commMatUnitA F l 3 n i j
  let B (j : Fin 3) (k : Fin n) := commMatUnitB F l 3 n j k
  let C (k : Fin n) (i : Fin l) := matUnit F k i
  let tU1 := (Finset.univ : Finset (Fin l)).val.map fun i ↦
    commPure F (A i 0) (A i 1 + A i 2 + B 0 k0) (C k0 i - ∑ r : Fin q, C (k1 r) i - C kL i)
  let tU2 := (Finset.univ : Finset (Fin l)).val.map fun i ↦
    commPure F (A i 2) (A i 0 + A i 1 - B 2 k0) (- C k0 i - ∑ r : Fin q, C (k2 r) i)
  let tU3 := (Finset.univ : Finset (Fin l)).val.map fun i ↦
    commPure F (A i 0 - A i 2 - B 1 k0) (A i 1) (- C k0 i)
  let tP1 := (Finset.univ : Finset (Fin l × Fin q)).val.map fun p ↦
    commPure F (A p.1 0 + B 1 (k1 p.2))
      (A p.1 1 + (B 0 (k1 p.2) + B 0 k0) - B 0 (k2 p.2)) (C (k1 p.2) p.1)
  let tP2 := (Finset.univ : Finset (Fin l × Fin q)).val.map fun p ↦
    commPure F (A p.1 1 + (B 2 (k2 p.2) - B 2 k0) - B 2 (k1 p.2))
      (A p.1 2 + B 1 (k2 p.2)) (C (k2 p.2) p.1)
  let tP3 := (Finset.univ : Finset (Fin l × Fin q)).val.map fun p ↦
    commPure F (A p.1 2 + B 0 (k2 p.2)) (A p.1 0 + B 2 (k1 p.2))
      (C (k1 p.2) p.1 + C (k2 p.2) p.1)
  let tB1 := (Finset.univ : Finset (Fin q)).val.map fun r ↦
    commPure F (B 1 (k1 r)) ((B 0 (k1 r) + B 0 k0) - B 0 (k2 r)) (- ∑ i : Fin l, C (k1 r) i)
  let tB2 := (Finset.univ : Finset (Fin q)).val.map fun r ↦
    commPure F ((B 2 (k2 r) - B 2 k0) - B 2 (k1 r)) (B 1 (k2 r)) (- ∑ i : Fin l, C (k2 r) i)
  let tB3 := (Finset.univ : Finset (Fin q)).val.map fun r ↦
    commPure F (B 0 (k2 r)) (B 2 (k1 r)) (- ∑ i : Fin l, (C (k1 r) i + C (k2 r) i))
  let tW1 := (Finset.univ : Finset (Fin l)).val.map fun i ↦
    commPure F (A i 0 + B 1 kL) (A i 1 + A i 2 + B 0 kL + B 0 k0) (C kL i)
  let tW2 := (Finset.univ : Finset (Fin l)).val.map fun i ↦
    commPure F (A i 2) (B 2 kL - B 1 kL) (C kL i)
  let tE0 := commPure F (B 1 kL) (B 0 kL + B 0 k0) (- ∑ i : Fin l, C kL i)
  { terms := tE0 ::ₘ (tU1 + tU2 + tU3 + tP1 + tP2 + tP3 + tB1 + tB2 + tB3 + tW1 + tW2)
    isRankOne := by
      intro x hx
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · exact isCommRankOne_commPure F _ _ _
      · simp only [Multiset.mem_add] at hx
        rcases hx with (((((((((hx | hx) | hx) | hx) | hx) | hx) | hx) | hx) | hx) | hx) | hx <;>
          rcases Multiset.mem_map.1 hx with ⟨_, _, rfl⟩ <;>
          exact isCommRankOne_commPure F _ _ _
    sum_eq := by
      simp only [Multiset.sum_cons, Multiset.sum_add]
      have hU1 : tU1.sum =
          (∑ i : Fin l, commPure F (A i 0) (A i 1 + A i 2 + B 0 k0) (C k0 i)) -
          (∑ i : Fin l, ∑ r : Fin q,
            commPure F (A i 0) (A i 1 + A i 2 + B 0 k0) (C (k1 r) i)) -
          (∑ i : Fin l, commPure F (A i 0) (A i 1 + A i 2 + B 0 k0) (C kL i)) := by
        change ∑ i : Fin l, _ = _
        simp only [commPure_sub_right, commPure_sum_right, Finset.sum_sub_distrib]
      have hU2 : tU2.sum =
          - (∑ i : Fin l, commPure F (A i 2) (A i 0 + A i 1 - B 2 k0) (C k0 i)) -
          ∑ i : Fin l, ∑ r : Fin q,
            commPure F (A i 2) (A i 0 + A i 1 - B 2 k0) (C (k2 r) i) := by
        change ∑ i : Fin l, _ = _
        simp only [commPure_sub_right, commPure_neg_right, commPure_sum_right,
          Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      have hU3 : tU3.sum =
          - ∑ i : Fin l, commPure F (A i 0 - A i 2 - B 1 k0) (A i 1) (C k0 i) := by
        change ∑ i : Fin l, _ = _
        simp only [commPure_neg_right, Finset.sum_neg_distrib]
      have hP1 : tP1.sum = ∑ i : Fin l, ∑ r : Fin q,
          commPure F (A i 0 + B 1 (k1 r))
            (A i 1 + (B 0 (k1 r) + B 0 k0) - B 0 (k2 r)) (C (k1 r) i) := by
        change ∑ p : Fin l × Fin q, _ = _
        rw [Fintype.sum_prod_type]
      have hP2 : tP2.sum = ∑ i : Fin l, ∑ r : Fin q,
          commPure F (A i 1 + (B 2 (k2 r) - B 2 k0) - B 2 (k1 r))
            (A i 2 + B 1 (k2 r)) (C (k2 r) i) := by
        change ∑ p : Fin l × Fin q, _ = _
        rw [Fintype.sum_prod_type]
      have hP3 : tP3.sum =
          (∑ i : Fin l, ∑ r : Fin q,
            commPure F (A i 2 + B 0 (k2 r)) (A i 0 + B 2 (k1 r)) (C (k1 r) i)) +
          (∑ i : Fin l, ∑ r : Fin q,
            commPure F (A i 2 + B 0 (k2 r)) (A i 0 + B 2 (k1 r)) (C (k2 r) i)) := by
        change ∑ p : Fin l × Fin q, _ = _
        rw [Fintype.sum_prod_type]
        simp only [commPure_add_right, Finset.sum_add_distrib]
      have hB1 : tB1.sum = - ∑ i : Fin l, ∑ r : Fin q,
          commPure F (B 1 (k1 r)) ((B 0 (k1 r) + B 0 k0) - B 0 (k2 r)) (C (k1 r) i) := by
        change ∑ r : Fin q, _ = _
        simp only [commPure_neg_right, commPure_sum_right, Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
      have hB2 : tB2.sum = - ∑ i : Fin l, ∑ r : Fin q,
          commPure F ((B 2 (k2 r) - B 2 k0) - B 2 (k1 r)) (B 1 (k2 r)) (C (k2 r) i) := by
        change ∑ r : Fin q, _ = _
        simp only [commPure_neg_right, commPure_sum_right, Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
      have hB3 : tB3.sum =
          - (∑ i : Fin l, ∑ r : Fin q,
              commPure F (B 0 (k2 r)) (B 2 (k1 r)) (C (k1 r) i)) -
          (∑ i : Fin l, ∑ r : Fin q,
              commPure F (B 0 (k2 r)) (B 2 (k1 r)) (C (k2 r) i)) := by
        change ∑ r : Fin q, _ = _
        simp only [commPure_neg_right, commPure_sum_right, commPure_add_right,
          Finset.sum_add_distrib, Finset.sum_neg_distrib, neg_add]
        rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun r i ↦ commPure F (B 0 (k2 r)) (B 2 (k1 r)) (C (k2 r) i))]
        abel
      have hW1 : tW1.sum = ∑ i : Fin l,
          commPure F (A i 0 + B 1 kL) (A i 1 + A i 2 + B 0 kL + B 0 k0) (C kL i) := rfl
      have hW2 : tW2.sum = ∑ i : Fin l, commPure F (A i 2) (B 2 kL - B 1 kL) (C kL i) := rfl
      have hE0 : tE0 = - ∑ i : Fin l, commPure F (B 1 kL) (B 0 kL + B 0 k0) (C kL i) := by
        simp only [tE0, commPure_neg_right, commPure_sum_right]
      rw [hE0, hU1, hU2, hU3, hP1, hP2, hP3, hB1, hB2, hB3, hW1, hW2, commMatMulTensor_eq_sum]
      have hcol0 :
          (∑ i : Fin l, commPure F (A i 0) (A i 1 + A i 2 + B 0 k0) (C k0 i)) -
          (∑ i : Fin l, commPure F (A i 2) (A i 0 + A i 1 - B 2 k0) (C k0 i)) -
          (∑ i : Fin l, commPure F (A i 0 - A i 2 - B 1 k0) (A i 1) (C k0 i)) =
          ∑ i : Fin l,
            (commPure F (A i 0) (B 0 k0) (C k0 i) + commPure F (A i 1) (B 1 k0) (C k0 i) +
              commPure F (A i 2) (B 2 k0) (C k0 i)) := by
        simp only [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦
          rosowski_m3_col0_identity F (A i 0) (A i 1) (A i 2) (B 0 k0) (B 1 k0) (B 2 k0) (C k0 i)
      have hcol1 :
          (∑ i : Fin l, ∑ r : Fin q,
            commPure F (A i 0 + B 1 (k1 r))
              (A i 1 + (B 0 (k1 r) + B 0 k0) - B 0 (k2 r)) (C (k1 r) i)) +
          (∑ i : Fin l, ∑ r : Fin q,
            commPure F (A i 2 + B 0 (k2 r)) (A i 0 + B 2 (k1 r)) (C (k1 r) i)) -
          (∑ i : Fin l, ∑ r : Fin q,
            commPure F (A i 0) (A i 1 + A i 2 + B 0 k0) (C (k1 r) i)) -
          (∑ i : Fin l, ∑ r : Fin q,
            commPure F (B 1 (k1 r)) ((B 0 (k1 r) + B 0 k0) - B 0 (k2 r)) (C (k1 r) i)) -
          (∑ i : Fin l, ∑ r : Fin q,
            commPure F (B 0 (k2 r)) (B 2 (k1 r)) (C (k1 r) i)) =
          ∑ i : Fin l, ∑ r : Fin q,
            (commPure F (A i 0) (B 0 (k1 r)) (C (k1 r) i) +
              commPure F (A i 1) (B 1 (k1 r)) (C (k1 r) i) +
              commPure F (A i 2) (B 2 (k1 r)) (C (k1 r) i)) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦
          rosowski_m3_col1_identity F (A i 0) (A i 1) (A i 2) (B 0 k0)
            (B 0 (k1 r)) (B 1 (k1 r)) (B 2 (k1 r)) (B 0 (k2 r)) (C (k1 r) i)
      have hcol2 :
          (∑ i : Fin l, ∑ r : Fin q,
            commPure F (A i 1 + (B 2 (k2 r) - B 2 k0) - B 2 (k1 r))
              (A i 2 + B 1 (k2 r)) (C (k2 r) i)) +
          (∑ i : Fin l, ∑ r : Fin q,
            commPure F (A i 2 + B 0 (k2 r)) (A i 0 + B 2 (k1 r)) (C (k2 r) i)) -
          (∑ i : Fin l, ∑ r : Fin q,
            commPure F (A i 2) (A i 0 + A i 1 - B 2 k0) (C (k2 r) i)) -
          (∑ i : Fin l, ∑ r : Fin q,
            commPure F ((B 2 (k2 r) - B 2 k0) - B 2 (k1 r)) (B 1 (k2 r)) (C (k2 r) i)) -
          (∑ i : Fin l, ∑ r : Fin q,
            commPure F (B 0 (k2 r)) (B 2 (k1 r)) (C (k2 r) i)) =
          ∑ i : Fin l, ∑ r : Fin q,
            (commPure F (A i 0) (B 0 (k2 r)) (C (k2 r) i) +
              commPure F (A i 1) (B 1 (k2 r)) (C (k2 r) i) +
              commPure F (A i 2) (B 2 (k2 r)) (C (k2 r) i)) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦
          rosowski_m3_col2_identity F (A i 0) (A i 1) (A i 2) (B 2 k0) (B 2 (k1 r))
            (B 0 (k2 r)) (B 1 (k2 r)) (B 2 (k2 r)) (C (k2 r) i)
      have hcolL :
          (∑ i : Fin l,
            commPure F (A i 0 + B 1 kL) (A i 1 + A i 2 + B 0 kL + B 0 k0) (C kL i)) +
          (∑ i : Fin l, commPure F (A i 2) (B 2 kL - B 1 kL) (C kL i)) -
          (∑ i : Fin l, commPure F (A i 0) (A i 1 + A i 2 + B 0 k0) (C kL i)) -
          (∑ i : Fin l, commPure F (B 1 kL) (B 0 kL + B 0 k0) (C kL i)) =
          ∑ i : Fin l,
            (commPure F (A i 0) (B 0 kL) (C kL i) + commPure F (A i 1) (B 1 kL) (C kL i) +
              commPure F (A i 2) (B 2 kL) (C kL i)) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦
          rosowski_m3_colLast_identity F (A i 0) (A i 1) (A i 2) (B 0 k0)
            (B 0 kL) (B 1 kL) (B 2 kL) (C kL i)
      have hrhs :
          (∑ i : Fin l, ∑ j : Fin 3, ∑ k : Fin n, commPure F (A i j) (B j k) (C k i)) =
            (∑ i : Fin l,
              (commPure F (A i 0) (B 0 k0) (C k0 i) + commPure F (A i 1) (B 1 k0) (C k0 i) +
                commPure F (A i 2) (B 2 k0) (C k0 i))) +
            (∑ i : Fin l, ∑ r : Fin q,
              (commPure F (A i 0) (B 0 (k1 r)) (C (k1 r) i) +
                commPure F (A i 1) (B 1 (k1 r)) (C (k1 r) i) +
                commPure F (A i 2) (B 2 (k1 r)) (C (k1 r) i))) +
            (∑ i : Fin l, ∑ r : Fin q,
              (commPure F (A i 0) (B 0 (k2 r)) (C (k2 r) i) +
                commPure F (A i 1) (B 1 (k2 r)) (C (k2 r) i) +
                commPure F (A i 2) (B 2 (k2 r)) (C (k2 r) i))) +
            (∑ i : Fin l,
              (commPure F (A i 0) (B 0 kL) (C kL i) + commPure F (A i 1) (B 1 kL) (C kL i) +
                commPure F (A i 2) (B 2 kL) (C kL i))) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        have hlast := Fin.sum_univ_castSucc (n := 2 * q + 1)
          (f := fun k : Fin n ↦ ∑ j : Fin 3, commPure F (A i j) (B j k) (C k i))
        have hodd := sum_fin_two_mul_add_one q
          (fun k : Fin (2 * q + 1) ↦
            ∑ j : Fin 3, commPure F (A i j) (B j k.castSucc) (C k.castSucc i))
        rw [hlast, hodd]
        simp only [Fin.sum_univ_three, Finset.sum_add_distrib, Fin.castSucc_mk, Fin.last]
        abel
      rw [hrhs, ← hcol0, ← hcol1, ← hcol2, ← hcolL]
      abel }

/-- Rank of `rosowskiM3EvenScheme`: `3 * l * q + 5 * l + 3 * q + 1`. -/
@[simp]
theorem rosowskiM3EvenScheme_rank (l q : ℕ) :
    (rosowskiM3EvenScheme F l q).rank = 3 * l * q + 5 * l + 3 * q + 1 := by
  simp only [rosowskiM3EvenScheme, CommTensorScheme.rank_eq_card, Multiset.card_cons,
    Multiset.card_add, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin]
  ring

/-! #### Inductive assembly for all `m ≠ 1`: Theorem 2.16 and Corollary 2.17 -/

private lemma commScheme_cast_m_rank {l m m' n : ℕ} (h : m = m')
    (S : CommMatMulScheme F l m n) : (h ▸ S).rank = S.rank := by
  subst h; rfl

private lemma commScheme_cast_n_rank {l m n n' : ℕ} (h : n = n')
    (S : CommMatMulScheme F l m n) : (h ▸ S).rank = S.rank := by
  subst h; rfl

private lemma exists_commScheme_two_mul {l n : ℕ} (hl : 1 ≤ l) (hn : 1 ≤ n) (p : ℕ) :
    ∃ S : CommMatMulScheme F l (2 * p) n, S.rank = p * (l * n + l + n - 1) := by
  induction p with
  | zero =>
    refine ⟨standardCommScheme F l 0 n, ?_⟩
    simp [standardCommScheme_rank]
  | succ p ih =>
    rcases ih with ⟨S, hS⟩
    have heq : 2 * p + 2 = 2 * (p + 1) := by ring
    refine ⟨heq ▸ concatCommScheme F S (rosowskiM2Scheme F hl hn), ?_⟩
    rw [commScheme_cast_m_rank F heq, concatCommScheme_rank, hS, rosowskiM2Scheme_rank]
    ring

/-- **Theorem 2.16 (Rosowski's commutative rank bound, constructive scheme)**
(`main.tex:241-243`): over every field `F` (including characteristic `2`), for all `1 ≤ l`,
`1 ≤ n`, and `m ≠ 1` (i.e. `m = 0 ∨ 2 ≤ m`), there exists an `(l, m, n)` commutative matrix
multiplication scheme of rank `rosowskiBound l m n`. -/
theorem exists_commScheme_rosowskiBound {l m n : ℕ}
    (hl : 1 ≤ l) (hm : m ≠ 1) (hn : 1 ≤ n) :
    ∃ S : CommMatMulScheme F l m n, S.rank = rosowskiBound l m n := by
  rcases Nat.even_or_odd m with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · have h2p : p + p = 2 * p := by ring
    rw [h2p]
    rcases exists_commScheme_two_mul F hl hn p with ⟨S, hS⟩
    refine ⟨S, ?_⟩
    rw [hS, rosowskiBound]
    have hnotOdd : ¬ Odd (2 * p) := by simp
    simp only [hnotOdd, false_and, ↓reduceIte]
    rw [mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
  · have hp1 : 1 ≤ p := by omega
    have hsplit : 2 * (p - 1) + 3 = 2 * p + 1 := by omega
    rcases exists_commScheme_two_mul F hl hn (p - 1) with ⟨S₂, hS₂⟩
    rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have hq1 : 1 ≤ q := by omega
      have hnq : 2 * (q - 1) + 2 = q + q := by omega
      let S₃ : CommMatMulScheme F l 3 (q + q) := hnq ▸ rosowskiM3EvenScheme F l (q - 1)
      have hS₃ : S₃.rank = 3 * l * (q - 1) + 5 * l + 3 * (q - 1) + 1 := by
        dsimp only [S₃]
        rw [commScheme_cast_n_rank F hnq, rosowskiM3EvenScheme_rank]
      let S : CommMatMulScheme F l (2 * p + 1) (q + q) :=
        hsplit ▸ concatCommScheme F S₂ S₃
      refine ⟨S, ?_⟩
      have hS : S.rank = S₂.rank + S₃.rank := by
        dsimp only [S]
        rw [commScheme_cast_m_rank F hsplit, concatCommScheme_rank]
      rw [hS, hS₂, hS₃, rosowskiBound]
      have hcond : Odd (2 * p + 1) ∧ Even (q + q) := ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩
      simp only [hcond, and_self, ↓reduceIte]
      have hmul : 2 * ((p - 1) * (l * (q + q) + l + (q + q) - 1) +
          (3 * l * (q - 1) + 5 * l + 3 * (q - 1) + 1)) =
          (2 * p + 1) * (l * (q + q) + l + (q + q) - 1) + l - 1 := by
        have hpos : 1 ≤ l * (q + q) + l + (q + q) := by omega
        have hpos2 : 1 ≤ (2 * p + 1) * (l * (q + q) + l + (q + q) - 1) + l := by omega
        zify [hl, hp1, hq1, hpos, hpos2]
        ring
      omega
    · let S₃ : CommMatMulScheme F l 3 (2 * q + 1) := rosowskiM3OddScheme F l q
      let S : CommMatMulScheme F l (2 * p + 1) (2 * q + 1) :=
        hsplit ▸ concatCommScheme F S₂ S₃
      refine ⟨S, ?_⟩
      have hS : S.rank = S₂.rank + S₃.rank := by
        dsimp only [S]
        rw [commScheme_cast_m_rank F hsplit, concatCommScheme_rank]
      rw [hS, hS₂, rosowskiM3OddScheme_rank, rosowskiBound]
      have hnotEven : ¬ Even (2 * q + 1) := by simp
      simp only [hnotEven, and_false, ↓reduceIte]
      have hmul : 2 * ((p - 1) * (l * (2 * q + 1) + l + (2 * q + 1) - 1) +
          3 * (l * q + l + q)) =
          (2 * p + 1) * (l * (2 * q + 1) + l + (2 * q + 1) - 1) := by
        have hpos : 1 ≤ l * (2 * q + 1) + l + (2 * q + 1) := by omega
        zify [hp1, hpos]
        ring
      omega

/-- **Theorem 2.16 (commutative tensor rank bound)** (`main.tex:241-243`): over every field `F`,
for all `l, m, n : ℕ` with `m ≠ 1`,
`commTensorRank F (commMatMulTensor F l m n) ≤ rosowskiBound l m n`. -/
theorem commTensorRank_le_rosowskiBound {l m n : ℕ} (hm : m ≠ 1) :
    commTensorRank F (commMatMulTensor F l m n) ≤ rosowskiBound l m n := by
  by_cases hl : 1 ≤ l
  · by_cases hn : 1 ≤ n
    · rcases exists_commScheme_rosowskiBound F hl hm hn with ⟨S, hS⟩
      exact hS ▸ S.commTensorRank_le_rank
    · have hn0 : n = 0 := by omega
      subst hn0
      have hle : commTensorRank F (commMatMulTensor F l m 0) ≤
          (standardCommScheme F l m 0).rank := (standardCommScheme F l m 0).commTensorRank_le_rank
      rw [standardCommScheme_rank, mul_zero] at hle
      exact hle.trans (Nat.zero_le _)
  · have hl0 : l = 0 := by omega
    subst hl0
    have hle : commTensorRank F (commMatMulTensor F 0 m n) ≤
        (standardCommScheme F 0 m n).rank := (standardCommScheme F 0 m n).commTensorRank_le_rank
    rw [standardCommScheme_rank, zero_mul, zero_mul] at hle
    exact hle.trans (Nat.zero_le _)

/-- **Corollary 2.17 (transpose-improved Rosowski scheme)** (`main.tex:247-256`): over every field
`F`, for all `1 ≤ l`, `1 ≤ n`, and `m ≠ 1`, there exists an `(l, m, n)` commutative matrix
multiplication scheme of rank `improvedRosowskiBound l m n`. -/
theorem exists_commScheme_improvedRosowskiBound {l m n : ℕ}
    (hl : 1 ≤ l) (hm : m ≠ 1) (hn : 1 ≤ n) :
    ∃ S : CommMatMulScheme F l m n, S.rank = improvedRosowskiBound l m n := by
  rw [improvedRosowskiBound_eq_min]
  by_cases hle : rosowskiBound l m n ≤ rosowskiBound n m l
  · rw [min_eq_left hle]
    exact exists_commScheme_rosowskiBound F hl hm hn
  · rw [min_eq_right (le_of_not_ge hle)]
    rcases exists_commScheme_rosowskiBound F hn hm hl with ⟨S, hS⟩
    exact ⟨commSchemeTranspose F S, by rw [commSchemeTranspose_rank, hS]⟩

/-- **Corollary 2.17 (transpose-improved commutative tensor rank bound)** (`main.tex:247-256`):
over every field `F`, for all `l, m, n : ℕ` with `m ≠ 1`,
`commTensorRank F (commMatMulTensor F l m n) ≤ improvedRosowskiBound l m n`. -/
theorem commTensorRank_le_improvedRosowskiBound {l m n : ℕ} (hm : m ≠ 1) :
    commTensorRank F (commMatMulTensor F l m n) ≤ improvedRosowskiBound l m n := by
  rw [improvedRosowskiBound_eq_min]
  refine le_min (commTensorRank_le_rosowskiBound F hm) ?_
  rw [commTensorRank_transpose F l m n]
  exact commTensorRank_le_rosowskiBound F hm

/-- Corollary 2.17 as an explicit matrix multiplication algorithm over every commutative
`F`-algebra `R`: for all `1 ≤ l`, `1 ≤ n`, and `m ≠ 1`, there exists an `(l, m, n)` commutative
scheme of rank `improvedRosowskiBound l m n` whose evaluation computes `A * B` for all matrices
`A : Matrix (Fin l) (Fin m) R`, `B : Matrix (Fin m) (Fin n) R`. -/
theorem rosowski_comm_algebra_mul {R : Type*} [CommRing R] [Algebra F R]
    {l m n : ℕ} (hl : 1 ≤ l) (hm : m ≠ 1) (hn : 1 ≤ n) :
    ∃ S : CommMatMulScheme F l m n,
      S.rank = improvedRosowskiBound l m n ∧
      ∀ (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R),
        (S.terms.map (evalCommTensor F A B)).sum = A * B := by
  rcases exists_commScheme_improvedRosowskiBound F hl hm hn with ⟨S, hS⟩
  exact ⟨S, hS, fun A B ↦ S.eval_eq_mul F A B⟩

end RosowskiConstruction

/-! ### Verification of the Section 4 `Ros.` table (`main.tex:358-397`) -/

/-- All 40 `Ros.` benchmark entries in Section 4 (`main.tex:358-397`) match
`improvedRosowskiBound l m n`. -/
theorem section4_rosowski_table_matches :
    [(2, 2, 2, 7), (2, 2, 3, 10), (2, 2, 4, 13), (2, 2, 5, 16),
     (2, 3, 2, 11), (2, 3, 3, 15), (2, 3, 4, 20), (2, 3, 5, 24),
     (2, 4, 2, 14), (2, 4, 3, 20), (2, 4, 4, 26), (2, 4, 5, 32),
     (2, 5, 2, 18), (2, 5, 3, 25), (2, 5, 4, 33), (2, 5, 5, 40),
     (3, 2, 3, 14), (3, 2, 4, 18), (3, 2, 5, 22),
     (3, 3, 3, 21), (3, 3, 4, 27), (3, 3, 5, 33),
     (3, 4, 3, 28), (3, 4, 4, 36), (3, 4, 5, 44),
     (3, 5, 3, 35), (3, 5, 4, 45), (3, 5, 5, 55),
     (4, 2, 4, 23), (4, 2, 5, 28),
     (4, 3, 4, 36), (4, 3, 5, 42),
     (4, 4, 4, 46), (4, 4, 5, 56),
     (4, 5, 4, 59), (4, 5, 5, 70),
     (5, 2, 5, 34), (5, 3, 5, 51), (5, 4, 5, 68), (5, 5, 5, 85)].all
      (fun ⟨l, m, n, r⟩ ↦ improvedRosowskiBound l m n == r) = true := by
  decide

end Papers.arxiv_2506_22113
