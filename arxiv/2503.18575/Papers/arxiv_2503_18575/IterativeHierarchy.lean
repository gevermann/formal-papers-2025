module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Semenov, "Constructive Limits of
   Cantor's Diagonal Method: Countability, Enumerability, and the Impossibility of Exhausting
   the Continuum", arXiv:2503.18575 (v1), https://arxiv.org/abs/2503.18575. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2503_18575.DiagonalPermutations

/-!
# Iterative Diagonal Hierarchy and Expressiveness Limits of Cantor's Method

This module formalizes Sections 4, 5, and 7 of Stanislav Semenov's paper
*Constructive Limits of Cantor's Diagonal Method: Countability, Enumerability, and the
Impossibility of Exhausting the Continuum* (`arXiv:2503.18575v1`).

Starting from `X₁ = Set.range x ∪ permDiagSet x`, we iterate diagonal extension via a canonical
countable-set diagonal map `setDiag`, forming a strictly ascending chain of countable sets
`iterDiagSet x n` (`X₁ ⊂ X₂ ⊂ X₃ ⊂ ...`) and its countable union `limitDiagSet x = X_∞`. We
prove that `Cardinal.mk (limitDiagSet x) = ℵ₀` while `Cardinal.mk (ℕ → Bool) = 2 ^ ℵ₀ = 𝔠`,
so `limitDiagSet x ⊂ Set.univ` with continuum-many omitted sequences, and formalize the general
expressiveness limits of diagonalization from Section 7.

## Main declarations

- `Papers.«arxiv-2503.18575».setDiag`: canonical diagonal sequence outside a countable subset of
  `ℕ → Bool`.
- `Papers.«arxiv-2503.18575».setDiag_not_mem`: `setDiag S ∉ S` whenever `S.Countable`.
- `Papers.«arxiv-2503.18575».iterDiagSet`: inductive hierarchy `X_{n+1}` starting from
  `Set.range x ∪ permDiagSet x`.
- `Papers.«arxiv-2503.18575».iterDiagSet_strictMono`: strict monotonicity `X_m ⊂ X_n` for `m < n`.
- `Papers.«arxiv-2503.18575».limitDiagSet`: limit union `X_∞ = ⋃ n, iterDiagSet x n`.
- `Papers.«arxiv-2503.18575».cardinal_limitDiagSet`: `Cardinal.mk (limitDiagSet x) = ℵ₀`.
- `Papers.«arxiv-2503.18575».cardinal_cantorSpace_eq_two_power_aleph0`:
  `Cardinal.mk (ℕ → Bool) = 2 ^ ℵ₀`.
- `Papers.«arxiv-2503.18575».limitDiagSet_ssubset_univ`: `limitDiagSet x ⊂ Set.univ`.
- `Papers.«arxiv-2503.18575».diag_cannot_certify_uncountability`: diagonalizing any countable
  enumeration of any subset `S ⊆ (ℕ → Bool)` produces a sequence outside the enumeration's range.
- `Papers.«arxiv-2503.18575».diag_preserves_countability`: adjoining `setDiag S` to a countable
  set `S` yields a countable set.

## Source correspondence

- `main.tex`, Section 4 (`Iterative Application of the Diagonal
  Method and the Boundary of Constructivity`, lines 122–170): `setDiag`, `setDiag_not_mem`,
  `iterDiagSet`, `iterDiagSet_countable`, `iterDiagSet_strictMono`, `limitDiagSet`,
  `limitDiagSet_countable`, `cardinal_limitDiagSet`.
- `main.tex`, Section 5 (`Limitations of the Method and the
  Impossibility of Exhausting B^N`, lines 172–180): `cardinal_cantorSpace_eq_two_power_aleph0`,
  `cardinal_cantorSpace_eq_continuum`, `limitDiagSet_ssubset_univ`, `exists_not_mem_limitDiagSet`,
  `cardinal_compl_limitDiagSet`.
- `main.tex`, Section 7 (`Cantor's Method and the Limits of Its
  Expressiveness`, lines 196–223): `diag_cannot_certify_uncountability`,
  `exists_countable_and_uncountable_with_incomplete_enum`, `diag_preserves_countability`.

## Formalization notes

In `main.tex`, Section 4 (line 159) claims that each new element
`w_n` is constructively obtained and uniquely determined by the bare set `X_n`. In reality,
`diag(S)` depends on a choice of enumeration of `S` (modeled nonconstructively via
`Classical.choose` in `setDiag`), and the bare set-theoretic hierarchy `iterDiagSet` /
`limitDiagSet` need not remain inside `computableSeqs` or admit computable enumerations; see
`Papers/arxiv-2503.18575/ComputableEnumerability.lean` and `README.md#formalization-notes` for
the explicit counterexamples and scoped constructive hierarchy `effDiagEnum` / `effDiagLimitSet`.
-/

public section

namespace Papers.arxiv_2503_18575

open Cardinal Set

/-! ### Section 4: Iterative Diagonal Extensions and the Limit Set `X_∞` -/

/-- A diagonal sequence constructed outside any countable set `S : Set (ℕ → Bool)` by applying
`cantorDiag` to a chosen enumeration `ℕ → (ℕ → Bool)` when `S.Nonempty` (and returning the
all-`false` sequence when `S = ∅`). -/
noncomputable def setDiag (S : Set (ℕ → Bool)) : ℕ → Bool := by
  classical
  exact if h : S.Countable ∧ S.Nonempty then
    cantorDiag (Classical.choose (h.1.exists_eq_range h.2))
  else
    fun _ ↦ false

/-- For every countable set `S : Set (ℕ → Bool)`, `setDiag S` lies strictly outside `S`. -/
theorem setDiag_not_mem {S : Set (ℕ → Bool)} (hS : S.Countable) :
    setDiag S ∉ S := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact notMem_empty _
  · have h : S.Countable ∧ S.Nonempty := ⟨hS, hne⟩
    have heq : setDiag S = cantorDiag (Classical.choose (h.1.exists_eq_range h.2)) := by
      rw [setDiag, dite_eq_left_of_eq_true (eq_true h)]
    have hspec : S = Set.range (Classical.choose (h.1.exists_eq_range h.2)) :=
      Classical.choose_spec (h.1.exists_eq_range h.2)
    rw [heq]
    intro hmem
    exact cantorDiag_not_mem_range _ ((congrArg (fun T ↦ cantorDiag
      (Classical.choose (h.1.exists_eq_range h.2)) ∈ T) hspec).mp hmem)

/-- Inductive hierarchy of diagonal extensions starting at stage `0` with `X₁ = X ∪ Y`
(`Set.range x ∪ permDiagSet x`) and adjoining `setDiag` at each step. -/
noncomputable def iterDiagSet (x : ℕ → (ℕ → Bool)) : ℕ → Set (ℕ → Bool)
  | 0 => Set.range x ∪ permDiagSet x
  | n + 1 => insert (setDiag (iterDiagSet x n)) (iterDiagSet x n)

@[simp]
theorem iterDiagSet_zero (x : ℕ → (ℕ → Bool)) :
    iterDiagSet x 0 = Set.range x ∪ permDiagSet x := by
  rfl

@[simp]
theorem iterDiagSet_succ (x : ℕ → (ℕ → Bool)) (n : ℕ) :
    iterDiagSet x (n + 1) = insert (setDiag (iterDiagSet x n)) (iterDiagSet x n) := by
  rfl

/-- Every stage `iterDiagSet x n` of the iterative diagonal hierarchy is countable. -/
theorem iterDiagSet_countable (x : ℕ → (ℕ → Bool)) :
    ∀ n : ℕ, (iterDiagSet x n).Countable
  | 0 => (Set.countable_range x).union (countable_permDiagSet x)
  | n + 1 => (iterDiagSet_countable x n).insert _

/-- Each stage `iterDiagSet x n` is a strict subset of `iterDiagSet x (n + 1)`. -/
theorem iterDiagSet_ssubset_succ (x : ℕ → (ℕ → Bool)) (n : ℕ) :
    iterDiagSet x n ⊂ iterDiagSet x (n + 1) := by
  rw [iterDiagSet_succ]
  exact Set.ssubset_insert (setDiag_not_mem (iterDiagSet_countable x n))

/-- The iterative diagonal hierarchy `iterDiagSet x` is strictly monotone in `n`. -/
theorem iterDiagSet_strictMono (x : ℕ → (ℕ → Bool)) :
    StrictMono (iterDiagSet x) :=
  strictMono_nat_of_lt_succ (iterDiagSet_ssubset_succ x)

/-- The limit set `X_∞ = ⋃ n, iterDiagSet x n` obtained by taking the union over all finite
iterations of diagonal extension. -/
noncomputable def limitDiagSet (x : ℕ → (ℕ → Bool)) : Set (ℕ → Bool) :=
  ⋃ n : ℕ, iterDiagSet x n

lemma limitDiagSet_def (x : ℕ → (ℕ → Bool)) :
    limitDiagSet x = ⋃ n : ℕ, iterDiagSet x n := by
  rfl

/-- The limit set `limitDiagSet x` remains countable. -/
theorem limitDiagSet_countable (x : ℕ → (ℕ → Bool)) :
    (limitDiagSet x).Countable :=
  Set.countable_iUnion (iterDiagSet_countable x)

/-- The limit set `limitDiagSet x` is infinite, containing the injective sequence of newly
adjoined diagonal points `n ↦ setDiag (iterDiagSet x n)`. -/
theorem limitDiagSet_infinite (x : ℕ → (ℕ → Bool)) :
    (limitDiagSet x).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n ↦ setDiag (iterDiagSet x n)) ?_ ?_
  · intro m n hmn
    dsimp only at hmn
    by_contra hne
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have hmem : setDiag (iterDiagSet x m) ∈ iterDiagSet x n := by
        have hsub : iterDiagSet x (m + 1) ⊆ iterDiagSet x n :=
          (iterDiagSet_strictMono x).monotone (Nat.succ_le_of_lt hlt)
        exact hsub (Set.mem_insert _ _)
      rw [hmn] at hmem
      exact setDiag_not_mem (iterDiagSet_countable x n) hmem
    · exact hne rfl
    · have hmem : setDiag (iterDiagSet x n) ∈ iterDiagSet x m := by
        have hsub : iterDiagSet x (n + 1) ⊆ iterDiagSet x m :=
          (iterDiagSet_strictMono x).monotone (Nat.succ_le_of_lt hgt)
        exact hsub (Set.mem_insert _ _)
      rw [← hmn] at hmem
      exact setDiag_not_mem (iterDiagSet_countable x m) hmem
  · intro n
    exact Set.mem_iUnion.mpr ⟨n + 1, Set.mem_insert _ _⟩

/-- The cardinality of `limitDiagSet x` is exactly `ℵ₀`. -/
theorem cardinal_limitDiagSet (x : ℕ → (ℕ → Bool)) :
    Cardinal.mk (limitDiagSet x) = ℵ₀ := by
  have : Infinite (limitDiagSet x) := (limitDiagSet_infinite x).to_subtype
  have : Countable (limitDiagSet x) := (limitDiagSet_countable x).to_subtype
  exact Cardinal.mk_eq_aleph0 (limitDiagSet x)

/-! ### Section 5: Impossibility of Exhausting `ℕ → Bool` -/

/-- The space `ℕ → Bool` of infinite binary sequences has cardinality `2 ^ ℵ₀`. -/
theorem cardinal_cantorSpace_eq_two_power_aleph0 :
    Cardinal.mk (ℕ → Bool) = 2 ^ ℵ₀ := by
  simp [Cardinal.mk_pi, Cardinal.prod_const]

/-- The space `ℕ → Bool` of infinite binary sequences has continuum cardinality `𝔠`. -/
theorem cardinal_cantorSpace_eq_continuum :
    Cardinal.mk (ℕ → Bool) = 𝔠 := by
  rw [cardinal_cantorSpace_eq_two_power_aleph0, Cardinal.two_power_aleph0]

/-- The space `ℕ → Bool` is uncountable. -/
theorem uncountable_cantorSpace :
    Uncountable (ℕ → Bool) := by
  rw [← Cardinal.aleph0_lt_mk_iff, cardinal_cantorSpace_eq_continuum]
  exact Cardinal.aleph0_lt_continuum

/-- The limit set `limitDiagSet x` is a strict subset of `ℕ → Bool` (`X_∞ ⊂ B^N`). -/
theorem limitDiagSet_ssubset_univ (x : ℕ → (ℕ → Bool)) :
    limitDiagSet x ⊂ Set.univ := by
  refine ⟨Set.subset_univ _, fun huniv ↦ ?_⟩
  have heq : limitDiagSet x = Set.univ := Set.univ_subset_iff.mp huniv
  have hmk : Cardinal.mk (limitDiagSet x) = Cardinal.mk (ℕ → Bool) := by
    rw [heq, Cardinal.mk_univ]
  rw [cardinal_limitDiagSet, cardinal_cantorSpace_eq_continuum] at hmk
  exact (ne_of_lt Cardinal.aleph0_lt_continuum) hmk

/-- There exist infinite binary sequences outside `limitDiagSet x`. -/
theorem exists_not_mem_limitDiagSet (x : ℕ → (ℕ → Bool)) :
    ∃ y : ℕ → Bool, y ∉ limitDiagSet x :=
  exists_not_mem_of_countable (limitDiagSet_countable x)

/-- Removing the countable limit set `limitDiagSet x` from `ℕ → Bool` leaves continuum-many (`𝔠`)
sequences. -/
theorem cardinal_compl_limitDiagSet (x : ℕ → (ℕ → Bool)) :
    Cardinal.mk ↥(Set.univ \ limitDiagSet x) = 𝔠 := by
  have hsum : Cardinal.mk (limitDiagSet x) + Cardinal.mk ↥(Set.univ \ limitDiagSet x) =
      Cardinal.mk (ℕ → Bool) := by
    have h := Cardinal.mk_sum_compl (limitDiagSet x)
    simpa [Set.compl_eq_univ_sdiff] using h
  rw [cardinal_limitDiagSet, cardinal_cantorSpace_eq_continuum] at hsum
  refine le_antisymm ?_ ?_
  · calc
      Cardinal.mk ↥(Set.univ \ limitDiagSet x) ≤ Cardinal.mk (ℕ → Bool) :=
        Cardinal.mk_set_le _
      _ = 𝔠 := cardinal_cantorSpace_eq_continuum
  · by_contra hlt
    push Not at hlt
    have hle : ℵ₀ + Cardinal.mk ↥(Set.univ \ limitDiagSet x) < 𝔠 :=
      Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum Cardinal.aleph0_lt_continuum hlt
    rw [hsum] at hle
    exact lt_irrefl 𝔠 hle

/-! ### Section 7: Expressiveness Limits of the Diagonal Method -/

/-- Applying Cantor's diagonal construction to any countable enumeration `e : ℕ → S` of
elements of an arbitrary set `S : Set (ℕ → Bool)` (whether `S` is countable or uncountable)
always yields a sequence outside the range of `e`, witnessing incompleteness of the enumeration
`e` rather than proving uncountability of `S`. -/
theorem diag_cannot_certify_uncountability {S : Set (ℕ → Bool)} (e : ℕ → S) :
    cantorDiag (fun n ↦ (e n).1) ∉ Set.range (fun n ↦ (e n).1) :=
  cantorDiag_not_mem_range (fun n ↦ (e n).1)

/-- Diagonalization cannot distinguish countable from uncountable subsets of `ℕ → Bool`:
there exist a countable set `S₁` and an uncountable set `S₂`, together with enumerations
`e₁ : ℕ → S₁` and `e₂ : ℕ → S₂`, such that `cantorDiag` escapes the range of both `e₁`
and `e₂` while remaining inside `S₁` and `S₂`. -/
theorem exists_countable_and_uncountable_with_incomplete_enum :
    ∃ (S₁ S₂ : Set (ℕ → Bool)) (e₁ : ℕ → S₁) (e₂ : ℕ → S₂),
      S₁.Countable ∧ Uncountable S₂ ∧
        cantorDiag (fun n ↦ (e₁ n).1) ∈ S₁ \ Set.range (fun n ↦ (e₁ n).1) ∧
        cantorDiag (fun n ↦ (e₂ n).1) ∈ S₂ \ Set.range (fun n ↦ (e₂ n).1) := by
  let x : ℕ → (ℕ → Bool) := fun i j ↦ decide (i = j)
  have hunc : Uncountable (Set.univ : Set (ℕ → Bool)) := by
    rw [← Cardinal.aleph0_lt_mk_iff, Cardinal.mk_univ, cardinal_cantorSpace_eq_continuum]
    exact Cardinal.aleph0_lt_continuum
  refine ⟨limitDiagSet x, Set.univ,
    fun n ↦ ⟨x n, Set.mem_iUnion.mpr ⟨0, Set.mem_union_left _ ⟨n, rfl⟩⟩⟩,
    fun n ↦ ⟨x n, Set.mem_univ _⟩,
    limitDiagSet_countable x, hunc, ?_, ?_⟩
  · refine ⟨?_, cantorDiag_not_mem_range x⟩
    have hperm : cantorDiag x ∈ permDiagSet x := by
      rw [mem_permDiagSet_iff]
      refine ⟨⟨examplePerm₁, computable_examplePerm₁⟩, ?_⟩
      funext i
      simp [cantorDiag_apply]
    have hmem0 : cantorDiag x ∈ iterDiagSet x 0 := by
      rw [iterDiagSet_zero]
      exact Set.mem_union_right _ hperm
    exact Set.mem_iUnion.mpr ⟨0, hmem0⟩
  · exact ⟨Set.mem_univ _, cantorDiag_not_mem_range x⟩

/-- Adjoining `setDiag S` to a countable set `S : Set (ℕ → Bool)` always preserves countability. -/
theorem diag_preserves_countability {S : Set (ℕ → Bool)} (hS : S.Countable) :
    (insert (setDiag S) S).Countable :=
  hS.insert _

end Papers.arxiv_2503_18575
