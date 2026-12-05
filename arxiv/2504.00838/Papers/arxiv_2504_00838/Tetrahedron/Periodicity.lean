module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Petrogradsky, "Dice periodic
   groups", arXiv:2504.00838, https://arxiv.org/abs/2504.00838. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Torsion
public import Papers.arxiv_2504_00838.Tetrahedron.Subgroups

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Chain
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases

/-!
# Tetrahedron Group: Periodicity and Infiniteness

This module proves that the tetrahedron group $G = \langle w, a, b, c \rangle \le \mathrm{Aut}(T)$
is an infinite $2$-group by faithful $w$-length induction on reduced presentations
$g = h w_{\gamma_1} \cdots w_{\gamma_m}$.

## Main declarations

* `Papers.arxiv_2504_00838.evalWList`, `IsAdjacentDistinct`,
  `exists_presentation_tetraGroup`, `wLength`: reduced presentations $h_k w_{\gamma_1} \cdots
  w_{\gamma_m}$ with distinct adjacent indices and the $w$-length $L(g)$.
* `evalWList_restrictLetter_presentation`, `wLength_restrictLetter_evalWList_le`,
  `wLength_restrictLetter_sq_le`: first-level section $w$-length bounds for products of
  conjugates and squares of elements with nontrivial root action.
* `isPGroup_two_tetraGroup`, `isMulTorsion_tetraGroup`: every element of `tetraGroup` has order
  a power of $2$, hence `tetraGroup` is a periodic $2$-group.
* `tetraStab1`, `restrictLetterZeroHom`, `restrictLetterZeroHom_surjective`,
  `tetraStab1_lt_tetraGroup`, `infinite_tetraGroup`: surjectivity of the first-level section map
  $\mathrm{St}_G(1) \to G$ at vertex $0$ implies that $G$ is infinite.
* `tetraGroup_infinite_isPGroup_two`: combined headline theorem (`Infinite tetraGroup ∧
  IsPGroup 2 tetraGroup`).

## Source correspondence

Formalizes Section 2 (`dice-3.tex`, arXiv:2504.00838, Theorem
`\ref{Ttetra}`, equations `\eqref{present}`, `\eqref{action}`–`\eqref{decomp}`), under standard
Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00838

open TreeAut

/-! ### Products of Conjugates `w_k` and Reduced Presentations -/

/-- The product `w_{γ₁} * w_{γ₂} * ⋯ * w_{γ_m}` associated to a list of cube vertices. -/
def evalWList (l : List (Fin 8)) : TreeAut (Fin 8) :=
  (l.map wConj).prod

theorem evalWList_def (l : List (Fin 8)) : evalWList l = (l.map wConj).prod := by rfl

@[simp]
theorem evalWList_nil : evalWList [] = 1 := by
  simp [evalWList_def]

@[simp]
theorem evalWList_cons (k : Fin 8) (l : List (Fin 8)) :
    evalWList (k :: l) = wConj k * evalWList l := by
  simp [evalWList_def]

theorem evalWList_singleton (k : Fin 8) : evalWList [k] = wConj k := by
  simp

@[simp]
theorem evalWList_append (l₁ l₂ : List (Fin 8)) :
    evalWList (l₁ ++ l₂) = evalWList l₁ * evalWList l₂ := by
  simp [evalWList_def]

theorem evalWList_mem_tetraGroup (l : List (Fin 8)) : evalWList l ∈ tetraGroup := by
  induction l with
  | nil => simp
  | cons k tl ih =>
    rw [evalWList_cons]
    exact tetraGroup.mul_mem (wConj_mem_tetraGroup k) ih

@[simp]
theorem firstLevelPerm_evalWList (l : List (Fin 8)) : (evalWList l).firstLevelPerm = 1 := by
  induction l with
  | nil => simp
  | cons k tl ih => simp [firstLevelPerm_mul, ih]

theorem evalWList_mem_levelStabilizer_one (l : List (Fin 8)) :
    evalWList l ∈ TreeAut.levelStabilizer tetraGroup 1 := by
  rw [TreeAut.mem_levelStabilizer_one_iff]
  exact ⟨evalWList_mem_tetraGroup l, firstLevelPerm_evalWList l⟩

theorem wConj_mul_hElem (k s : Fin 8) :
    wConj k * hElem s = hElem s * wConj (cubeXor s k) := by
  have hconj := wConj_conj_hElem s k
  rw [hElem_inv] at hconj
  calc
    wConj k * hElem s = (hElem s * hElem s) * (wConj k * hElem s) := by
      rw [hElem_mul, cubeXor_self, hElem_zero, one_mul]
    _ = hElem s * (hElem s * wConj k * hElem s) := by simp only [mul_assoc]
    _ = hElem s * wConj (cubeXor s k) := by rw [hconj]

theorem evalWList_mul_hElem (l : List (Fin 8)) (s : Fin 8) :
    evalWList l * hElem s = hElem s * evalWList (l.map (cubeXor s)) := by
  induction l with
  | nil => simp
  | cons k tl ih =>
    simp only [evalWList_cons, List.map_cons]
    calc
      wConj k * evalWList tl * hElem s = wConj k * (evalWList tl * hElem s) := by
        rw [mul_assoc]
      _ = wConj k * (hElem s * evalWList (tl.map (cubeXor s))) := by rw [ih]
      _ = (wConj k * hElem s) * evalWList (tl.map (cubeXor s)) := by rw [mul_assoc]
      _ = (hElem s * wConj (cubeXor s k)) * evalWList (tl.map (cubeXor s)) := by
        rw [wConj_mul_hElem]
      _ = hElem s * (wConj (cubeXor s k) * evalWList (tl.map (cubeXor s))) := by
        rw [mul_assoc]

theorem evalWList_inv (l : List (Fin 8)) : (evalWList l)⁻¹ = evalWList l.reverse := by
  induction l with
  | nil => simp
  | cons k tl ih =>
    rw [evalWList_cons, mul_inv_rev, wConj_inv, ih, List.reverse_cons, evalWList_append,
      evalWList_singleton]

theorem hElem_mul_evalWList_sq (k : Fin 8) (l : List (Fin 8)) :
    (hElem k * evalWList l) ^ 2 = evalWList (l.map (cubeXor k) ++ l) := by
  rw [sq, evalWList_append]
  calc
    hElem k * evalWList l * (hElem k * evalWList l) =
        hElem k * (evalWList l * hElem k) * evalWList l := by simp only [mul_assoc]
    _ = hElem k * (hElem k * evalWList (l.map (cubeXor k))) * evalWList l := by
        rw [evalWList_mul_hElem]
    _ = (hElem k * hElem k) * evalWList (l.map (cubeXor k)) * evalWList l := by
        simp only [mul_assoc]
    _ = evalWList (l.map (cubeXor k)) * evalWList l := by
        rw [hElem_mul, cubeXor_self, hElem_zero, one_mul]

/-- Predicate asserting that no two adjacent entries of a vertex list are equal. -/
def IsAdjacentDistinct (l : List (Fin 8)) : Prop :=
  List.IsChain (· ≠ ·) l

theorem isAdjacentDistinct_def (l : List (Fin 8)) :
    IsAdjacentDistinct l = List.IsChain (· ≠ ·) l := by rfl

@[simp]
theorem isAdjacentDistinct_iff (l : List (Fin 8)) :
    IsAdjacentDistinct l ↔ List.IsChain (· ≠ ·) l := Iff.rfl

theorem isAdjacentDistinct_nil : IsAdjacentDistinct [] := List.isChain_nil

theorem isAdjacentDistinct_singleton (k : Fin 8) : IsAdjacentDistinct [k] :=
  List.isChain_singleton k

private def consReduce (k : Fin 8) : List (Fin 8) → List (Fin 8)
  | [] => [k]
  | a :: tl => if k = a then tl else k :: a :: tl

private lemma isAdjacentDistinct_consReduce {k : Fin 8} {l : List (Fin 8)}
    (hl : IsAdjacentDistinct l) : IsAdjacentDistinct (consReduce k l) := by
  cases l with
  | nil => exact isAdjacentDistinct_singleton k
  | cons a tl =>
    simp only [consReduce]
    split_ifs with hka
    · exact List.IsChain.tail hl
    · exact List.IsChain.cons_cons hka hl

private lemma evalWList_consReduce (k : Fin 8) (l : List (Fin 8)) :
    evalWList (consReduce k l) = wConj k * evalWList l := by
  cases l with
  | nil => simp [consReduce]
  | cons a tl =>
    simp only [consReduce]
    split_ifs with hka
    · subst hka
      rw [evalWList_cons, ← mul_assoc, ← sq, wConj_sq, one_mul]
    · rw [evalWList_cons]

private lemma length_consReduce_le (k : Fin 8) (l : List (Fin 8)) :
    (consReduce k l).length ≤ l.length + 1 := by
  cases l with
  | nil => simp [consReduce]
  | cons a tl =>
    simp only [consReduce]
    split_ifs <;> simp; omega

private def reduceWList : List (Fin 8) → List (Fin 8)
  | [] => []
  | k :: tl => consReduce k (reduceWList tl)

private lemma isAdjacentDistinct_reduceWList (l : List (Fin 8)) :
    IsAdjacentDistinct (reduceWList l) := by
  induction l with
  | nil => exact isAdjacentDistinct_nil
  | cons k tl ih => exact isAdjacentDistinct_consReduce ih

private lemma evalWList_reduceWList (l : List (Fin 8)) :
    evalWList (reduceWList l) = evalWList l := by
  induction l with
  | nil => rfl
  | cons k tl ih =>
    simp only [reduceWList, evalWList_consReduce, evalWList_cons, ih]

private lemma length_reduceWList_le (l : List (Fin 8)) :
    (reduceWList l).length ≤ l.length := by
  induction l with
  | nil => simp [reduceWList]
  | cons k tl ih =>
    exact (length_consReduce_le k (reduceWList tl)).trans (Nat.succ_le_succ ih)

private lemma exists_unreduced_presentation_tetraGroup {g : TreeAut (Fin 8)}
    (hg : g ∈ tetraGroup) : ∃ (k : Fin 8) (l : List (Fin 8)), g = hElem k * evalWList l := by
  rw [tetraGroup_def] at hg
  refine Subgroup.closure_induction
    (p := fun x _ ↦ ∃ (k : Fin 8) (l : List (Fin 8)), x = hElem k * evalWList l)
    ?_ ?_ ?_ ?_ hg
  · intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, [0], by simp⟩
    · exact ⟨1, [], by simp⟩
    · exact ⟨2, [], by simp⟩
    · exact ⟨4, [], by simp⟩
  · exact ⟨0, [], by simp⟩
  · rintro _ _ _ _ ⟨k₁, l₁, rfl⟩ ⟨k₂, l₂, rfl⟩
    refine ⟨cubeXor k₁ k₂, l₁.map (cubeXor k₂) ++ l₂, ?_⟩
    rw [evalWList_append, ← hElem_mul]
    calc
      hElem k₁ * evalWList l₁ * (hElem k₂ * evalWList l₂) =
          hElem k₁ * (evalWList l₁ * hElem k₂) * evalWList l₂ := by simp only [mul_assoc]
      _ = hElem k₁ * (hElem k₂ * evalWList (l₁.map (cubeXor k₂))) * evalWList l₂ := by
          rw [evalWList_mul_hElem]
      _ = hElem k₁ * hElem k₂ * (evalWList (l₁.map (cubeXor k₂)) * evalWList l₂) := by
          simp only [mul_assoc]
  · rintro _ _ ⟨k, l, rfl⟩
    refine ⟨k, l.reverse.map (cubeXor k), ?_⟩
    rw [mul_inv_rev, evalWList_inv, hElem_inv, evalWList_mul_hElem]

/-- Every element of `tetraGroup` admits a reduced presentation `h_k * w_{γ₁} * ⋯ * w_{γ_m}` with
distinct adjacent indices. -/
theorem exists_presentation_tetraGroup {g : TreeAut (Fin 8)} (hg : g ∈ tetraGroup) :
    ∃ (k : Fin 8) (l : List (Fin 8)), IsAdjacentDistinct l ∧ g = hElem k * evalWList l := by
  obtain ⟨k, l, rfl⟩ := exists_unreduced_presentation_tetraGroup hg
  exact ⟨k, reduceWList l, isAdjacentDistinct_reduceWList l, by rw [evalWList_reduceWList]⟩

/-- The `w`-length of an element of `tetraGroup`: the minimum length of a reduced presentation
`g = h_k * w_{γ₁} * ⋯ * w_{γ_m}` with adjacent distinct indices. -/
noncomputable def wLength (g : tetraGroup) : ℕ := by
  classical
  exact Nat.find (show ∃ m : ℕ, ∃ (k : Fin 8) (l : List (Fin 8)),
      IsAdjacentDistinct l ∧ l.length = m ∧ (g : TreeAut (Fin 8)) = hElem k * evalWList l by
    obtain ⟨k, l, hl, hg⟩ := exists_presentation_tetraGroup g.2
    exact ⟨l.length, k, l, hl, rfl, hg⟩)

theorem wLength_spec (g : tetraGroup) :
    ∃ (k : Fin 8) (l : List (Fin 8)),
      IsAdjacentDistinct l ∧ l.length = wLength g ∧
        (g : TreeAut (Fin 8)) = hElem k * evalWList l := by
  classical
  exact Nat.find_spec (show ∃ m : ℕ, ∃ (k : Fin 8) (l : List (Fin 8)),
      IsAdjacentDistinct l ∧ l.length = m ∧ (g : TreeAut (Fin 8)) = hElem k * evalWList l by
    obtain ⟨k, l, hl, hg⟩ := exists_presentation_tetraGroup g.2
    exact ⟨l.length, k, l, hl, rfl, hg⟩)

theorem wLength_le_of_presentation {g : tetraGroup} {k : Fin 8} {l : List (Fin 8)}
    (hl : IsAdjacentDistinct l) (hg : (g : TreeAut (Fin 8)) = hElem k * evalWList l) :
    wLength g ≤ l.length := by
  classical
  exact Nat.find_min' _ ⟨k, l, hl, rfl, hg⟩

theorem wLength_le_of_eq {g : tetraGroup} {k : Fin 8} {l : List (Fin 8)}
    (hg : (g : TreeAut (Fin 8)) = hElem k * evalWList l) : wLength g ≤ l.length :=
  (wLength_le_of_presentation (isAdjacentDistinct_reduceWList l)
    (by rw [evalWList_reduceWList]; exact hg)).trans (length_reduceWList_le l)

theorem wLength_eq_zero_iff (g : tetraGroup) :
    wLength g = 0 ↔ (g : TreeAut (Fin 8)) ∈ cubeGroupH := by
  constructor
  · intro h0
    obtain ⟨k, l, _, hlen, hg⟩ := wLength_spec g
    rw [h0, List.length_eq_zero_iff] at hlen
    subst hlen
    rw [hg, evalWList_nil, mul_one]
    exact hElem_mem_cubeGroupH k
  · intro hh
    obtain ⟨k, hk⟩ := mem_cubeGroupH_iff_exists_hElem.mp hh
    have hle : wLength g ≤ ([] : List (Fin 8)).length :=
      wLength_le_of_presentation isAdjacentDistinct_nil (by simpa using hk)
    exact Nat.le_zero.mp hle

/-! ### Section `w`-Length Bounds -/

private lemma restrictLetter_wConj_mem_hElem_of_ne {γ x : Fin 8} (h : γ ≠ x) :
    ∃ s : Fin 8, (wConj γ).restrictLetter x = hElem s := by
  rw [restrictLetter_wConj]
  have hd : cubeXor γ x ≠ 0 := fun h0 ↦ h (by
    have := congrArg (cubeXor γ) h0
    simpa using this.symm)
  generalize cubeXor γ x = d at hd ⊢
  fin_cases d
  · exact absurd rfl hd
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨2, by simp⟩
  · exact ⟨4, by simp⟩
  · exact ⟨0, by simp⟩

private lemma evalWList_restrictLetter_unreduced (l : List (Fin 8)) (x : Fin 8) :
    ∃ (k' : Fin 8) (l' : List (Fin 8)),
      l'.length ≤ l.count x ∧ (evalWList l).restrictLetter x = hElem k' * evalWList l' := by
  induction l with
  | nil =>
    exact ⟨0, [], by simp, by simp⟩
  | cons γ tl ih =>
    obtain ⟨k', l', hlen, htl⟩ := ih
    rw [evalWList_cons, TreeAut.restrictLetter_mul, firstLevelPerm_evalWList,
      Equiv.Perm.one_apply, htl]
    by_cases hγ : γ = x
    · subst hγ
      refine ⟨k', k' :: l', ?_, ?_⟩
      · simpa [List.count_cons_self] using Nat.succ_le_succ hlen
      · rw [restrictLetter_wConj_self, ← wConj_zero, ← mul_assoc, wConj_mul_hElem,
          cubeXor_zero_right, mul_assoc, evalWList_cons]
    · obtain ⟨s, hs⟩ := restrictLetter_wConj_mem_hElem_of_ne hγ
      refine ⟨cubeXor s k', l', ?_, ?_⟩
      · have hne : (γ == x) = false := beq_false_of_ne hγ
        simpa [List.count_cons, hne] using hlen
      · rw [hs, ← mul_assoc, hElem_mul]

/-- Every first-level section of `evalWList l` at vertex `x` lies in `tetraGroup` and admits a
reduced presentation of length at most `l.count x`. -/
theorem evalWList_restrictLetter_presentation (l : List (Fin 8)) (x : Fin 8) :
    (evalWList l).restrictLetter x ∈ tetraGroup ∧
      ∃ (k' : Fin 8) (l' : List (Fin 8)),
        IsAdjacentDistinct l' ∧ l'.length ≤ l.count x ∧
          (evalWList l).restrictLetter x = hElem k' * evalWList l' := by
  refine ⟨(TreeAut.isSelfSimilar_iff_forall_restrictLetter tetraGroup).mp isSelfSimilar_tetraGroup
      (evalWList l) (evalWList_mem_tetraGroup l) x, ?_⟩
  obtain ⟨k', l', hlen, heq⟩ := evalWList_restrictLetter_unreduced l x
  exact ⟨k', reduceWList l', isAdjacentDistinct_reduceWList l',
    (length_reduceWList_le l').trans hlen, by rw [evalWList_reduceWList]; exact heq⟩

/-- The $w$-length of the first-level section of `evalWList l` at `x` is bounded above by the
multiplicity of `x` in `l`. -/
theorem wLength_restrictLetter_evalWList_le (l : List (Fin 8)) (x : Fin 8) :
    wLength ⟨(evalWList l).restrictLetter x,
      (evalWList_restrictLetter_presentation l x).1⟩ ≤ l.count x := by
  obtain ⟨_, k', l', hl', hlen, heq⟩ := evalWList_restrictLetter_presentation l x
  exact (wLength_le_of_presentation hl' heq).trans hlen

private lemma count_map_cubeXor (k x : Fin 8) (l : List (Fin 8)) :
    (l.map (cubeXor k)).count x = l.count (cubeXor k x) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.count_cons, ih]
    have hiff : (cubeXor k a == x) = (a == cubeXor k x) := by
      by_cases h : cubeXor k a = x
      · have h' : a = cubeXor k x := by
          have := congrArg (cubeXor k) h
          simpa using this
        simp [h']
      · have h' : a ≠ cubeXor k x := fun h' ↦ h (by rw [h', cubeXor_cancel_left])
        simp [beq_false_of_ne h, beq_false_of_ne h']
    rw [hiff]

private lemma count_map_cubeXor_append (k x : Fin 8) (l : List (Fin 8)) :
    (l.map (cubeXor k) ++ l).count x = l.count (cubeXor k x) + l.count x := by
  rw [List.count_append, count_map_cubeXor]

/-- For `g = h_k * evalWList l`, every first-level section of `g ^ 2` at `x` has `w`-length
bounded by `l.count (cubeXor k x) + l.count x`. -/
theorem wLength_restrictLetter_sq_le (k : Fin 8) (l : List (Fin 8)) (x : Fin 8) :
    wLength ⟨((hElem k * evalWList l) ^ 2).restrictLetter x, by
      rw [hElem_mul_evalWList_sq]
      exact (evalWList_restrictLetter_presentation _ x).1⟩ ≤
      l.count (cubeXor k x) + l.count x := by
  have heq : (⟨((hElem k * evalWList l) ^ 2).restrictLetter x, by
      rw [hElem_mul_evalWList_sq]
      exact (evalWList_restrictLetter_presentation _ x).1⟩ : tetraGroup) =
      ⟨(evalWList (l.map (cubeXor k) ++ l)).restrictLetter x,
        (evalWList_restrictLetter_presentation _ x).1⟩ := by
    apply Subtype.ext
    dsimp only
    rw [hElem_mul_evalWList_sq]
  rw [heq, ← count_map_cubeXor_append]
  exact wLength_restrictLetter_evalWList_le (l.map (cubeXor k) ++ l) x

/-! ### Periodicity: `tetraGroup` Is a `2`-Group -/

private lemma restrictLetter_pow_of_firstLevelPerm_one {g : TreeAut (Fin 8)}
    (hg : g.firstLevelPerm = 1) (n : ℕ) (x : Fin 8) :
    (g ^ n).restrictLetter x = (g.restrictLetter x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, TreeAut.restrictLetter_mul, hg, Equiv.Perm.one_apply, ih, pow_succ]

private lemma exists_pow_two_pow_eq_one_of_sections {g : TreeAut (Fin 8)}
    (hfl : g.firstLevelPerm = 1)
    (hsec : ∀ x : Fin 8, ∃ n : ℕ, (g.restrictLetter x) ^ (2 ^ n) = 1) :
    ∃ K : ℕ, g ^ (2 ^ K) = 1 := by
  classical
  choose f hf using hsec
  refine ⟨Finset.univ.sup f, ?_⟩
  set K : ℕ := Finset.univ.sup f
  apply treeAut_ext_level1
  · rw [firstLevelPerm_pow, hfl, one_pow, firstLevelPerm_one]
  · intro x
    rw [restrictLetter_pow_of_firstLevelPerm_one hfl, one_restrictLetter]
    have hle : f x ≤ K := Finset.le_sup (f := f) (Finset.mem_univ x)
    have hpow : 2 ^ K = 2 ^ (f x) * 2 ^ (K - f x) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hpow, pow_mul, hf x, one_pow]

private lemma count_add_count_le_length {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (l : List α) : l.count a + l.count b ≤ l.length := by
  induction l with
  | nil => simp
  | cons c tl ih =>
    by_cases hca : c = a
    · subst hca
      rw [List.count_cons_self, List.count_cons_of_ne hab, List.length_cons]
      omega
    · by_cases hcb : c = b
      · subst hcb
        rw [List.count_cons_of_ne hca, List.count_cons_self, List.length_cons]
        omega
      · rw [List.count_cons_of_ne hca, List.count_cons_of_ne hcb, List.length_cons]
        omega

private lemma mem_pair_of_count_add_count_eq_length {α : Type*} [DecidableEq α] {a b : α}
    (hab : a ≠ b) {l : List α} (h : l.count a + l.count b = l.length) :
    ∀ γ ∈ l, γ = a ∨ γ = b := by
  induction l with
  | nil => intro γ hγ; cases hγ
  | cons c tl ih =>
    have hle := count_add_count_le_length hab tl
    by_cases hca : c = a
    · subst hca
      rw [List.count_cons_self, List.count_cons_of_ne hab, List.length_cons] at h
      intro γ hγ
      rcases List.mem_cons.mp hγ with rfl | htl
      · exact Or.inl rfl
      · exact ih (by omega) γ htl
    · by_cases hcb : c = b
      · subst hcb
        rw [List.count_cons_of_ne hca, List.count_cons_self, List.length_cons] at h
        intro γ hγ
        rcases List.mem_cons.mp hγ with rfl | htl
        · exact Or.inr rfl
        · exact ih (by omega) γ htl
      · rw [List.count_cons_of_ne hca, List.count_cons_of_ne hcb, List.length_cons] at h
        omega

private lemma mem_eq_of_count_eq_length {α : Type*} [DecidableEq α] {a : α} {l : List α}
    (h : l.count a = l.length) : ∀ γ ∈ l, γ = a := by
  induction l with
  | nil => intro γ hγ; cases hγ
  | cons c tl ih =>
    have hle : tl.count a ≤ tl.length := List.count_le_length
    by_cases hca : c = a
    · subst hca
      rw [List.count_cons_self, List.length_cons] at h
      intro γ hγ
      rcases List.mem_cons.mp hγ with rfl | htl
      · rfl
      · exact ih (by omega) γ htl
    · rw [List.count_cons_of_ne hca, List.length_cons] at h
      omega

private lemma eq_singleton_of_isAdjacentDistinct_of_forall_eq {x : Fin 8} {l : List (Fin 8)}
    (hl : IsAdjacentDistinct l) (hne : l ≠ []) (hall : ∀ γ ∈ l, γ = x) : l = [x] := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a tl =>
    have ha : a = x := hall a (by simp)
    cases tl with
    | nil => simp [ha]
    | cons b tl' =>
      have hb : b = x := hall b (by simp)
      rw [isAdjacentDistinct_iff] at hl
      have hab : a ≠ b := by
        cases hl with
        | cons_cons h _ => exact h
      exact absurd (ha.trans hb.symm) hab

private lemma evalWList_mem_wPairSubgroup {a b : Fin 8} {l : List (Fin 8)}
    (hl : ∀ γ ∈ l, γ = a ∨ γ = b) : evalWList l ∈ wPairSubgroup a b := by
  induction l with
  | nil => simp
  | cons γ tl ih =>
    rw [evalWList_cons]
    have hγ : wConj γ ∈ wPairSubgroup a b := by
      rcases hl γ (by simp) with hγa | hγb
      · rw [hγa]; exact wConj_left_mem_wPairSubgroup a b
      · rw [hγb]; exact wConj_right_mem_wPairSubgroup a b
    exact (wPairSubgroup a b).mul_mem hγ (ih fun y hy ↦ hl y (List.mem_cons_of_mem γ hy))

private lemma exists_pow_two_pow_eq_one_by_wLength :
    ∀ m : ℕ, ∀ g : tetraGroup, wLength g = m → ∃ K : ℕ, (g : TreeAut (Fin 8)) ^ (2 ^ K) = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro g hm
    obtain ⟨k, l, hl, hlen, hg⟩ := wLength_spec g
    rw [hm] at hlen
    by_cases hm0 : m = 0
    · subst hm0
      rw [List.length_eq_zero_iff] at hlen
      subst hlen
      exact ⟨1, by rw [hg, evalWList_nil, mul_one, pow_one, hElem_sq]⟩
    · by_cases hk : k ≠ 0
      · -- Case 1: nontrivial root reflection `h_k ≠ 1`
        have hsq : (g : TreeAut (Fin 8)) ^ 2 = evalWList (l.map (cubeXor k) ++ l) := by
          rw [hg, hElem_mul_evalWList_sq]
        by_cases hall : ∀ x : Fin 8, l.count (cubeXor k x) + l.count x < l.length
        · -- Subcase 1a: every orbit pair has strictly fewer than `m` occurrences
          have hsec : ∀ x : Fin 8,
              ∃ n : ℕ, (((g : TreeAut (Fin 8)) ^ 2).restrictLetter x) ^ (2 ^ n) = 1 := by
            intro x
            let sec : tetraGroup :=
              ⟨((g : TreeAut (Fin 8)) ^ 2).restrictLetter x, by
                rw [hsq]; exact (evalWList_restrictLetter_presentation _ x).1⟩
            have hsec_le : wLength sec ≤ l.count (cubeXor k x) + l.count x := by
              have hsec_eq : sec = ⟨((hElem k * evalWList l) ^ 2).restrictLetter x, by
                  rw [hElem_mul_evalWList_sq]
                  exact (evalWList_restrictLetter_presentation _ x).1⟩ := by
                apply Subtype.ext; dsimp only [sec]; rw [hg]
              rw [hsec_eq]
              exact wLength_restrictLetter_sq_le k l x
            have hsec_lt : wLength sec < m := by
              have hx := hall x; omega
            exact ih (wLength sec) hsec_lt sec rfl
          have hfl2 : ((g : TreeAut (Fin 8)) ^ 2).firstLevelPerm = 1 := by
            rw [hsq, firstLevelPerm_evalWList]
          obtain ⟨K, hK⟩ := exists_pow_two_pow_eq_one_of_sections hfl2 hsec
          exact ⟨K + 1, by rw [pow_succ', pow_mul, hK]⟩
        · -- Subcase 1b: some orbit pair `{x, cubeXor k x}` accounts for all `m` factors
          push Not at hall
          obtain ⟨x, hx⟩ := hall
          have hne : cubeXor k x ≠ x := fun h0 ↦ hk (by
            have := congrArg (fun y ↦ cubeXor y x) h0
            simpa using this)
          have hle := count_add_count_le_length hne l
          have heq_cnt : l.count (cubeXor k x) + l.count x = l.length := by omega
          have hmem_l : ∀ γ ∈ l, γ = cubeXor k x ∨ γ = x :=
            mem_pair_of_count_add_count_eq_length hne heq_cnt
          have hmem_pair : ∀ γ ∈ l.map (cubeXor k) ++ l, γ = x ∨ γ = cubeXor k x := by
            intro γ hγ
            rcases List.mem_append.mp hγ with hmap | hl_mem
            · rcases List.mem_map.mp hmap with ⟨a, ha, rfl⟩
              rcases hmem_l a ha with rfl | rfl
              · exact Or.inl (cubeXor_cancel_left k x)
              · exact Or.inr rfl
            · exact (hmem_l γ hl_mem).symm
          have hsq_mem : (g : TreeAut (Fin 8)) ^ 2 ∈ wPairSubgroup x (cubeXor k x) := by
            rw [hsq]
            exact evalWList_mem_wPairSubgroup hmem_pair
          have hpow4 := wPairSubgroup_pow_four x (cubeXor k x) hsq_mem
          exact ⟨3, by rw [show (2 ^ 3 : ℕ) = 2 * 4 from rfl, pow_mul, hpow4]⟩
      · -- Case 2: trivial root reflection `h_k = 1`
        push Not at hk
        subst hk
        rw [hElem_zero, one_mul] at hg
        by_cases hall : ∀ x : Fin 8, l.count x < l.length
        · -- Subcase 2a: every vertex has multiplicity strictly less than `m`
          have hsec : ∀ x : Fin 8,
              ∃ n : ℕ, ((g : TreeAut (Fin 8)).restrictLetter x) ^ (2 ^ n) = 1 := by
            intro x
            let sec : tetraGroup :=
              ⟨(g : TreeAut (Fin 8)).restrictLetter x, by
                rw [hg]; exact (evalWList_restrictLetter_presentation l x).1⟩
            have hsec_le : wLength sec ≤ l.count x := by
              have hsec_eq : sec = ⟨(evalWList l).restrictLetter x,
                  (evalWList_restrictLetter_presentation l x).1⟩ := by
                apply Subtype.ext; dsimp only [sec]; rw [hg]
              rw [hsec_eq]
              exact wLength_restrictLetter_evalWList_le l x
            have hsec_lt : wLength sec < m := by
              have hx := hall x; omega
            exact ih (wLength sec) hsec_lt sec rfl
          have hfl : (g : TreeAut (Fin 8)).firstLevelPerm = 1 := by
            rw [hg, firstLevelPerm_evalWList]
          exact exists_pow_two_pow_eq_one_of_sections hfl hsec
        · -- Subcase 2b: some vertex has multiplicity `m`, so `l = [x]` and `g = w_x`
          push Not at hall
          obtain ⟨x, hx⟩ := hall
          have hle : l.count x ≤ l.length := List.count_le_length
          have heq_cnt : l.count x = l.length := by omega
          have hl_ne : l ≠ [] := fun hnil ↦ hm0 (by rw [← hlen, hnil]; rfl)
          have hl_eq : l = [x] :=
            eq_singleton_of_isAdjacentDistinct_of_forall_eq hl hl_ne
              (mem_eq_of_count_eq_length heq_cnt)
          exact ⟨1, by rw [hg, hl_eq, evalWList_singleton, pow_one, wConj_sq]⟩

/-- The tetrahedron group `tetraGroup` is a `2`-group: every element has order dividing a power
of `2`. -/
theorem isPGroup_two_tetraGroup : IsPGroup 2 tetraGroup := by
  intro g
  obtain ⟨K, hK⟩ := exists_pow_two_pow_eq_one_by_wLength (wLength g) g rfl
  exact ⟨K, Subtype.ext hK⟩

/-- Every element of `tetraGroup` has finite order. -/
theorem isMulTorsion_tetraGroup : IsMulTorsion tetraGroup := by
  intro g
  obtain ⟨K, hK⟩ := isPGroup_two_tetraGroup g
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2 ^ K, Nat.two_pow_pos K, hK⟩

/-! ### Infiniteness of `tetraGroup` and Headline Theorem -/

/-- The first-level stabilizer `St_G(1)` of the tetrahedron group. -/
def tetraStab1 : Subgroup (TreeAut (Fin 8)) :=
  TreeAut.levelStabilizer tetraGroup 1

theorem tetraStab1_def : tetraStab1 = TreeAut.levelStabilizer tetraGroup 1 := by rfl

theorem mem_tetraStab1_iff {g : TreeAut (Fin 8)} :
    g ∈ tetraStab1 ↔ g ∈ tetraGroup ∧ g.firstLevelPerm = 1 := by
  rw [tetraStab1_def, TreeAut.mem_levelStabilizer_one_iff]

theorem tetraStab1_le_tetraGroup : tetraStab1 ≤ tetraGroup := by
  rw [tetraStab1_def]
  exact TreeAut.levelStabilizer_le tetraGroup 1

/-- The first-level section homomorphism `St_G(1) →* G` sending `g ↦ g|_0`. -/
def restrictLetterZeroHom : tetraStab1 →* tetraGroup where
  toFun g := ⟨g.1.restrictLetter 0,
    (TreeAut.isSelfSimilar_iff_forall_restrictLetter tetraGroup).mp isSelfSimilar_tetraGroup
      g.1 (tetraStab1_le_tetraGroup g.2) 0⟩
  map_one' := Subtype.ext (TreeAut.one_restrictLetter 0)
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    have hfl₂ : g₂.1.firstLevelPerm = 1 := (mem_tetraStab1_iff.mp g₂.2).2
    change (g₁.1 * g₂.1).restrictLetter 0 = g₁.1.restrictLetter 0 * g₂.1.restrictLetter 0
    rw [TreeAut.restrictLetter_mul, hfl₂, Equiv.Perm.one_apply]

@[simp]
theorem restrictLetterZeroHom_apply (g : tetraStab1) :
    (restrictLetterZeroHom g : TreeAut (Fin 8)) = g.1.restrictLetter 0 := by rfl

/-- The first-level section homomorphism `St_G(1) →* G` at vertex `0` is surjective. -/
theorem restrictLetterZeroHom_surjective : Function.Surjective restrictLetterZeroHom := by
  intro ⟨g, hg⟩
  have hmem : ∀ x, x ∈ tetraGroup →
      ∃ s : tetraStab1, (restrictLetterZeroHom s : TreeAut (Fin 8)) = x := by
    intro x hx
    rw [tetraGroup_def] at hx
    refine Subgroup.closure_induction (p := fun y _ ↦
      ∃ s : tetraStab1, (restrictLetterZeroHom s : TreeAut (Fin 8)) = y) ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact ⟨⟨wConj 0, wConj_mem_levelStabilizer_one 0⟩, by simp⟩
      · exact ⟨⟨wConj 3, wConj_mem_levelStabilizer_one 3⟩, by simp⟩
      · exact ⟨⟨wConj 5, wConj_mem_levelStabilizer_one 5⟩, by simp⟩
      · exact ⟨⟨wConj 6, wConj_mem_levelStabilizer_one 6⟩, by simp⟩
    · exact ⟨1, by simp⟩
    · rintro _ _ _ _ ⟨s₁, h₁⟩ ⟨s₂, h₂⟩
      exact ⟨s₁ * s₂, by simp [h₁, h₂]⟩
    · rintro _ _ ⟨s, hs⟩
      exact ⟨s⁻¹, by simp [hs]⟩
  obtain ⟨s, hs⟩ := hmem g hg
  exact ⟨s, Subtype.ext hs⟩

/-- The first-level stabilizer `St_G(1)` is a proper subgroup of `tetraGroup`. -/
theorem tetraStab1_lt_tetraGroup : tetraStab1 < tetraGroup := by
  refine lt_of_le_of_ne tetraStab1_le_tetraGroup ?_
  intro heq
  have ha : tetraA ∈ tetraStab1 := heq ▸ tetraA_mem_tetraGroup
  have hfl : tetraA.firstLevelPerm = 1 := (mem_tetraStab1_iff.mp ha).2
  rw [firstLevelPerm_tetraA] at hfl
  exact aPerm_ne_one hfl

/-- The tetrahedron group `tetraGroup` is infinite. -/
theorem infinite_tetraGroup : Infinite tetraGroup := by
  rw [← not_finite_iff_infinite]
  intro hfin
  have hfinStab : Finite tetraStab1 :=
    Finite.of_injective (Subgroup.inclusion tetraStab1_le_tetraGroup)
      (Subgroup.inclusion_injective tetraStab1_le_tetraGroup)
  have hle : Nat.card tetraGroup ≤ Nat.card tetraStab1 :=
    Nat.card_le_card_of_surjective restrictLetterZeroHom restrictLetterZeroHom_surjective
  have hssub : (tetraStab1 : Set (TreeAut (Fin 8))) ⊂ (tetraGroup : Set (TreeAut (Fin 8))) :=
    SetLike.coe_ssubset_coe.mpr tetraStab1_lt_tetraGroup
  have hfinSet : (tetraGroup : Set (TreeAut (Fin 8))).Finite :=
    Set.finite_coe_iff.mp hfin
  have hlt : Nat.card tetraStab1 < Nat.card tetraGroup :=
    hfinSet.card_lt_card hssub
  exact not_lt_of_ge hle hlt

/-- The tetrahedron group `G = ⟨w, a, b, c⟩ ≤ TreeAut (Fin 8)` is an infinite `2`-group. -/
theorem tetraGroup_infinite_isPGroup_two : Infinite tetraGroup ∧ IsPGroup 2 tetraGroup :=
  ⟨infinite_tetraGroup, isPGroup_two_tetraGroup⟩

end Papers.arxiv_2504_00838
