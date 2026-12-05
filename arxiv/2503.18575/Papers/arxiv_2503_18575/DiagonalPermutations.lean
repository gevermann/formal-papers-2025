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

public import Mathlib.Computability.PartrecCode
public import Mathlib.Data.Set.Countable
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Cantor's Diagonal Method and Permuted Diagonal Counterexamples

This module formalizes Sections 1–3 of Stanislav Semenov's paper
*Constructive Limits of Cantor's Diagonal Method: Countability, Enumerability, and the
Impossibility of Exhausting the Continuum* (`arXiv:2503.18575v1`).

Given an enumeration `x : ℕ → (ℕ → Bool)` of a countable family `X = Set.range x` of infinite
binary sequences, we formalize:
- the classical Cantor diagonal sequence `cantorDiag x` and its separation from `Set.range x`;
- the permuted diagonal sequence `permDiag x π` along any permutation `π : Equiv.Perm ℕ`, the
  countable type `ComputablePerm` of computable permutations of `ℕ`, and the countability of the
  set `permDiagSet x` of all computable-permutation diagonal counterexamples `Y` (contrasted with
  continuum cardinality `#(allPermDiagSet x) = 𝔠` when arbitrary bijections are permitted);
- the concrete example permutations `examplePerm₁`, `examplePerm₂`, `examplePerm₃`;
- the reverse diagonal sequence `reverseDiag x π` obtained by applying Cantor's diagonal
  construction to a sequence of permuted counterexamples `(permDiag x (π i))_i`, proving both
  the exact criterion `reverseDiag x π ∈ Set.range x` and unconditional non-membership
  `reverseDiag x π ∉ Set.range (fun k ↦ permDiag x (π k))`.

## Main declarations

- `Papers.«arxiv-2503.18575».cantorDiag`: classical Cantor diagonal sequence `i ↦ !(x i i)`.
- `Papers.«arxiv-2503.18575».cantorDiag_not_mem_range`: `cantorDiag x ∉ Set.range x`.
- `Papers.«arxiv-2503.18575».ComputablePerm`: structure bundling computable permutations of `ℕ`.
- `Papers.«arxiv-2503.18575».permDiag`: permuted diagonal sequence `i ↦ !(x i (π i))`.
- `Papers.«arxiv-2503.18575».permDiagSet`: set `Y` of `permDiag x π` over `π : ComputablePerm`.
- `Papers.«arxiv-2503.18575».countable_permDiagSet`: `(permDiagSet x).Countable`.
- `Papers.«arxiv-2503.18575».cardinal_allPermDiagSet_eq_continuum`: uncountability (`# = 𝔠`) of
  permuted diagonals when arbitrary permutations of `ℕ` are allowed.
- `Papers.«arxiv-2503.18575».reverseDiag`: reverse diagonal sequence `i ↦ !(permDiag x (π i) i)`.
- `Papers.«arxiv-2503.18575».reverseDiag_mem_range_iff`: characterization of `reverseDiag x π ∈ X`.
- `Papers.«arxiv-2503.18575».reverseDiag_not_mem_permFamily`: `reverseDiag x π ∉ Y` (family).
- `Papers.«arxiv-2503.18575».reverseDiag_not_mem_permDiagSet`: `reverseDiag` misses `permDiagSet x`
  under a surjective enumeration of `ComputablePerm`.
- `Papers.«arxiv-2503.18575».exists_permDiag_mem_range_of_no_fixedPts`: counterexample showing a
  fixed-point-free permutation can land inside `Set.range x`.

## Source correspondence

- `main.tex`, Section 1 (`Construction of the Set X and the
  Classical Diagonal Method`, lines 37–56): `cantorDiag`, `cantorDiag_ne`,
  `cantorDiag_not_mem_range`.
- `main.tex`, Section 2 (`Diagonal Counterexamples Y`, lines 58–78):
  `ComputablePerm`, `permDiag`, `permDiagSet`, `examplePerm₁`, `examplePerm₂`, `examplePerm₃`,
  `computable_examplePerm₁`, `computable_examplePerm₂`, `computable_examplePerm₃`,
  `permDiag_examplePerm₁`, `permDiag_examplePerm₂`, `permDiag_examplePerm₃`,
  `countable_permDiagSet`, `paritySampleMatrix`, `cardinal_allPermDiagSet_eq_continuum`,
  `uncountable_allPermDiagSet`.
- `main.tex`, Section 3 (`Application of the Diagonal Method to the
  Set Y`, lines 80–120): `reverseDiag`, `reverseDiag_apply`, `reverseDiag_mem_range_iff`,
  `exists_reverseDiag_not_mem_range`, `reverseDiag_not_mem_permFamily`,
  `reverseDiag_not_mem_permDiagSet`, `permDiag_ne_of_isFixedPt`,
  `exists_permDiag_mem_range_of_no_fixedPts`.

## Formalization notes

In `main.tex`, Section 3 (line 88), the text asserts that each
permuted diagonal sequence `y_i` differs from every row `x_j` of `X` (claiming separation at
`j = π_i⁻¹(i)` or at a specially constructed diagonal index set). When `π_i` has a fixed point
`π_i(j) = j`, `y_i` indeed differs from `x_j` at index `j` (`permDiag_ne_of_isFixedPt`), and when
every index is fixed (`π_i = id`) `y_i ∉ X`. However, for a fixed-point-free permutation `π_i`,
`y_i` can belong to `X`; `exists_permDiag_mem_range_of_no_fixedPts` constructs an explicit
enumeration `x` and computable fixed-point-free involution `π₀` with `permDiag x π₀ = x 0 ∈ X`.
-/

public section

namespace Papers.arxiv_2503_18575

open Cardinal Set

/-! ### Section 1: Classical Cantor Diagonal Sequence -/

/-- The classical Cantor diagonal sequence of an enumeration `x : ℕ → (ℕ → Bool)`, flipping the
`(i, i)` entry at each index `i`. -/
def cantorDiag (x : ℕ → (ℕ → Bool)) : ℕ → Bool :=
  fun i ↦ !(x i i)

lemma cantorDiag_def (x : ℕ → (ℕ → Bool)) :
    cantorDiag x = fun i ↦ !(x i i) := by
  rfl

@[simp]
lemma cantorDiag_apply (x : ℕ → (ℕ → Bool)) (i : ℕ) :
    cantorDiag x i = !(x i i) := by
  rfl

/-- `cantorDiag x` differs from the `i`-th sequence `x i` at coordinate `i`. -/
theorem cantorDiag_ne (x : ℕ → (ℕ → Bool)) (i : ℕ) :
    cantorDiag x ≠ x i := by
  intro h
  have hi : cantorDiag x i = x i i := congrFun h i
  simp at hi

/-- `cantorDiag x` does not belong to the enumerated set `Set.range x`. -/
theorem cantorDiag_not_mem_range (x : ℕ → (ℕ → Bool)) :
    cantorDiag x ∉ Set.range x := by
  rintro ⟨i, hi⟩
  exact cantorDiag_ne x i hi.symm

/-- Every countable set of infinite binary sequences omits at least one sequence. -/
theorem exists_not_mem_of_countable {S : Set (ℕ → Bool)} (hS : S.Countable) :
    ∃ y : ℕ → Bool, y ∉ S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ false, notMem_empty _⟩
  · obtain ⟨e, he⟩ := hS.exists_eq_range hne
    refine ⟨cantorDiag e, ?_⟩
    rw [he]
    exact cantorDiag_not_mem_range e

/-! ### Section 2: Permuted Diagonal Counterexamples `Y` -/

/-- A computable permutation of `ℕ`, bundling a bijection `toPerm : Equiv.Perm ℕ` with a proof
that its underlying map `ℕ → ℕ` is computable. -/
@[ext]
structure ComputablePerm : Type where
  /-- The underlying bijection `Equiv.Perm ℕ`. -/
  toPerm : Equiv.Perm ℕ
  /-- Witness that the underlying map `ℕ → ℕ` is computable. -/
  computable : Computable (toPerm : ℕ → ℕ)

/-- The permuted diagonal sequence `permDiag x π` obtained from an enumeration `x` and a
permutation `π : Equiv.Perm ℕ` by flipping the `(i, π i)` bit at each index `i`. -/
def permDiag (x : ℕ → (ℕ → Bool)) (π : Equiv.Perm ℕ) : ℕ → Bool :=
  fun i ↦ !(x i (π i))

lemma permDiag_def (x : ℕ → (ℕ → Bool)) (π : Equiv.Perm ℕ) :
    permDiag x π = fun i ↦ !(x i (π i)) := by
  rfl

@[simp]
lemma permDiag_apply (x : ℕ → (ℕ → Bool)) (π : Equiv.Perm ℕ) (i : ℕ) :
    permDiag x π i = !(x i (π i)) := by
  rfl

@[simp]
theorem permDiag_refl (x : ℕ → (ℕ → Bool)) :
    permDiag x (Equiv.refl ℕ) = cantorDiag x := by
  rfl

/-- The set `Y` of all permuted diagonal sequences constructed from `x` using computable
permutations of `ℕ`. -/
def permDiagSet (x : ℕ → (ℕ → Bool)) : Set (ℕ → Bool) :=
  Set.range (fun π : ComputablePerm ↦ permDiag x π.toPerm)

lemma permDiagSet_def (x : ℕ → (ℕ → Bool)) :
    permDiagSet x = Set.range (fun π : ComputablePerm ↦ permDiag x π.toPerm) := by
  rfl

@[simp]
lemma mem_permDiagSet_iff (x : ℕ → (ℕ → Bool)) (y : ℕ → Bool) :
    y ∈ permDiagSet x ↔ ∃ π : ComputablePerm, permDiag x π.toPerm = y :=
  Iff.rfl

/-- Identity permutation `id` on `ℕ`. -/
def examplePerm₁ : Equiv.Perm ℕ :=
  Equiv.refl ℕ

@[simp]
lemma examplePerm₁_apply (i : ℕ) : examplePerm₁ i = i := by
  rfl

/-- Permutation swapping indices `0` and `1` and fixing `i ≥ 2`. -/
def examplePerm₂ : Equiv.Perm ℕ :=
  Equiv.swap 0 1

/-- Permutation reversing indices `0, 1, 2` (swapping `0` and `2`) and fixing `i ≥ 3`. -/
def examplePerm₃ : Equiv.Perm ℕ :=
  Equiv.swap 0 2

private lemma computable_swap (a b : ℕ) : Computable (Equiv.swap a b : ℕ → ℕ) := by
  have heq : (Equiv.swap a b : ℕ → ℕ) =
      fun i ↦ if i = a then b else if i = b then a else i := by
    funext i
    simp [Equiv.swap_apply_def]
  rw [heq]
  have hp : Primrec (fun i ↦ if i = a then b else if i = b then a else i) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const a))
      (Primrec.const b)
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const b))
        (Primrec.const a) Primrec.id)
  exact hp.to_comp

/-- `examplePerm₁` is computable. -/
theorem computable_examplePerm₁ : Computable (examplePerm₁ : ℕ → ℕ) :=
  Computable.id

/-- `examplePerm₂` is computable. -/
theorem computable_examplePerm₂ : Computable (examplePerm₂ : ℕ → ℕ) :=
  computable_swap 0 1

/-- `examplePerm₃` is computable. -/
theorem computable_examplePerm₃ : Computable (examplePerm₃ : ℕ → ℕ) :=
  computable_swap 0 2

/-- Coordinate evaluation of `permDiag x examplePerm₁`. -/
theorem permDiag_examplePerm₁ (x : ℕ → (ℕ → Bool)) (i : ℕ) :
    permDiag x examplePerm₁ i = !(x i i) := by
  rfl

/-- Coordinate evaluation of `permDiag x examplePerm₂`. -/
theorem permDiag_examplePerm₂ (x : ℕ → (ℕ → Bool)) :
    permDiag x examplePerm₂ 0 = !(x 0 1) ∧
      permDiag x examplePerm₂ 1 = !(x 1 0) ∧
      ∀ i, 2 ≤ i → permDiag x examplePerm₂ i = !(x i i) := by
  refine ⟨by rfl, by rfl, fun i hi ↦ ?_⟩
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  simp [examplePerm₂, Equiv.swap_apply_of_ne_of_ne h0 h1]

/-- Coordinate evaluation of `permDiag x examplePerm₃`. -/
theorem permDiag_examplePerm₃ (x : ℕ → (ℕ → Bool)) :
    permDiag x examplePerm₃ 0 = !(x 0 2) ∧
      permDiag x examplePerm₃ 1 = !(x 1 1) ∧
      permDiag x examplePerm₃ 2 = !(x 2 0) ∧
      ∀ i, 3 ≤ i → permDiag x examplePerm₃ i = !(x i i) := by
  refine ⟨by rfl, by rfl, by rfl, fun i hi ↦ ?_⟩
  have h0 : i ≠ 0 := by omega
  have h2 : i ≠ 2 := by omega
  simp [examplePerm₃, Equiv.swap_apply_of_ne_of_ne h0 h2]

/-- `ComputablePerm` is countable, embedding injectively into `{f : ℕ → ℕ // Computable f}`. -/
instance instCountableComputablePerm : Countable ComputablePerm :=
  Function.Injective.countable (f := fun π : ComputablePerm ↦ (⟨(π.toPerm : ℕ → ℕ),
    π.computable⟩ : {f : ℕ → ℕ // Computable f})) fun _ _ h ↦
    ComputablePerm.ext (DFunLike.ext' (congrArg Subtype.val h))

/-- The set `permDiagSet x` of all computable-permutation diagonal counterexamples is countable. -/
theorem countable_permDiagSet (x : ℕ → (ℕ → Bool)) :
    (permDiagSet x).Countable :=
  Set.countable_range _

/-- When arbitrary (not necessarily computable) permutations `π : Equiv.Perm ℕ` are allowed, the
resulting set of permuted diagonals can attain continuum cardinality `𝔠`. -/
def allPermDiagSet (x : ℕ → (ℕ → Bool)) : Set (ℕ → Bool) :=
  Set.range (permDiag x)

/-- Sample binary matrix `a_{i,j} = decide (Odd j)` used to witness continuum cardinality of
`allPermDiagSet` when arbitrary non-computable permutations are allowed. -/
def paritySampleMatrix : ℕ → (ℕ → Bool) :=
  fun _ j ↦ decide (Odd j)

@[simp]
lemma paritySampleMatrix_apply (i j : ℕ) :
    paritySampleMatrix i j = decide (Odd j) := by
  rfl

private def choiceInvolution (s : ℕ → Bool) : Equiv.Perm ℕ where
  toFun n :=
    if s (n / 2) then n else if Even n then n + 1 else n - 1
  invFun n :=
    if s (n / 2) then n else if Even n then n + 1 else n - 1
  left_inv n := by
    by_cases hs : s (n / 2)
    · simp [hs]
    · by_cases he : Even n
      · have hdiv : (n + 1) / 2 = n / 2 := by
          obtain ⟨k, rfl⟩ := he
          omega
        have ho : ¬ Even (n + 1) := by
          obtain ⟨k, rfl⟩ := he
          intro ⟨m, hm⟩
          omega
        simp [hs, he, hdiv, ho]
      · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
        have hdiv : (n - 1) / 2 = n / 2 := by omega
        have he' : Even (n - 1) := ⟨k, by omega⟩
        simp [hs, he, hdiv, he']
        omega
  right_inv n := by
    by_cases hs : s (n / 2)
    · simp [hs]
    · by_cases he : Even n
      · have hdiv : (n + 1) / 2 = n / 2 := by
          obtain ⟨k, rfl⟩ := he
          omega
        have ho : ¬ Even (n + 1) := by
          obtain ⟨k, rfl⟩ := he
          intro ⟨m, hm⟩
          omega
        simp [hs, he, hdiv, ho]
      · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
        have hdiv : (n - 1) / 2 = n / 2 := by omega
        have he' : Even (n - 1) := ⟨k, by omega⟩
        simp [hs, he, hdiv, he']
        omega

private lemma permDiag_choiceInvolution_two_mul (s : ℕ → Bool) (k : ℕ) :
    permDiag paritySampleMatrix (choiceInvolution s) (2 * k) = s k := by
  have hdiv : (2 * k) / 2 = k := by omega
  have he : Even (2 * k) := ⟨k, by omega⟩
  cases hsk : s k <;>
    simp [permDiag, paritySampleMatrix, choiceInvolution, hdiv, he, hsk]

private lemma mk_nat_bool_eq_continuum :
    Cardinal.mk (ℕ → Bool) = 𝔠 := by
  simp [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.two_power_aleph0]

/-- For `paritySampleMatrix`, the set of all permuted diagonals over arbitrary `Equiv.Perm ℕ`
has cardinality `𝔠` (`2 ^ ℵ₀`). -/
theorem cardinal_allPermDiagSet_eq_continuum :
    Cardinal.mk (allPermDiagSet paritySampleMatrix) = 𝔠 := by
  refine le_antisymm ?_ ?_
  · calc
      Cardinal.mk (allPermDiagSet paritySampleMatrix) ≤ Cardinal.mk (ℕ → Bool) :=
        Cardinal.mk_set_le _
      _ = 𝔠 := mk_nat_bool_eq_continuum
  · have hsurj : Function.Surjective
        (fun y : allPermDiagSet paritySampleMatrix ↦ fun k ↦ y.1 (2 * k)) := by
      intro s
      refine ⟨⟨permDiag paritySampleMatrix (choiceInvolution s), ⟨choiceInvolution s, rfl⟩⟩, ?_⟩
      funext k
      exact permDiag_choiceInvolution_two_mul s k
    calc
      𝔠 = Cardinal.mk (ℕ → Bool) := mk_nat_bool_eq_continuum.symm
      _ ≤ Cardinal.mk (allPermDiagSet paritySampleMatrix) :=
        Cardinal.mk_le_of_surjective hsurj

/-- Consequently, `allPermDiagSet paritySampleMatrix` is uncountable when non-computable
permutations are allowed. -/
theorem uncountable_allPermDiagSet :
    Uncountable (allPermDiagSet paritySampleMatrix) := by
  rw [← Cardinal.aleph0_lt_mk_iff, cardinal_allPermDiagSet_eq_continuum]
  exact Cardinal.aleph0_lt_continuum

/-! ### Section 3: Reverse Diagonal Sequence `z` and Fixed-Point Separation -/

/-- Applying the diagonal construction to a family of permuted counterexamples `(permDiag x (π i))`
produces the reverse diagonal sequence `z(i) = !(permDiag x (π i) i) = x i (π i i)`. -/
def reverseDiag (x : ℕ → (ℕ → Bool)) (π : ℕ → Equiv.Perm ℕ) : ℕ → Bool :=
  cantorDiag (fun i ↦ permDiag x (π i))

lemma reverseDiag_def (x : ℕ → (ℕ → Bool)) (π : ℕ → Equiv.Perm ℕ) :
    reverseDiag x π = cantorDiag (fun i ↦ permDiag x (π i)) := by
  rfl

/-- Coordinate formula `reverseDiag x π i = x i (π i i)`. -/
@[simp]
theorem reverseDiag_apply (x : ℕ → (ℕ → Bool)) (π : ℕ → Equiv.Perm ℕ) (i : ℕ) :
    reverseDiag x π i = x i (π i i) := by
  simp [reverseDiag, cantorDiag, permDiag]

/-- Criterion for `reverseDiag x π` to belong to `Set.range x`: it agrees with some row `x k`
across all coordinates `i`. -/
theorem reverseDiag_mem_range_iff (x : ℕ → (ℕ → Bool)) (π : ℕ → Equiv.Perm ℕ) :
    reverseDiag x π ∈ Set.range x ↔ ∃ k : ℕ, ∀ i : ℕ, x i (π i i) = x k i := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, fun i ↦ ?_⟩
    have hi := congrFun hk i
    simpa [reverseDiag_apply] using hi.symm
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    funext i
    simp [reverseDiag_apply, hk i]

/-- In general, `reverseDiag x π` need not belong to `Set.range x`: for example, when `π i = id`
for all `i`, `reverseDiag x π` is the unmodified diagonal `i ↦ x i i`, which misses `Set.range x`
whenever `x i i = !(x 0 i)` on row `0`. -/
theorem exists_reverseDiag_not_mem_range :
    ∃ (x : ℕ → (ℕ → Bool)) (π : ℕ → ComputablePerm),
      reverseDiag x (fun i ↦ (π i).toPerm) ∉ Set.range x := by
  let x : ℕ → (ℕ → Bool) := fun i j ↦ decide (i ≠ j)
  let π : ℕ → ComputablePerm := fun _ ↦ ⟨examplePerm₁, computable_examplePerm₁⟩
  refine ⟨x, π, ?_⟩
  rw [reverseDiag_mem_range_iff]
  rintro ⟨k, hk⟩
  have hkk := hk (k + 1)
  simp [x, π, examplePerm₁_apply] at hkk

/-- Unconditionally, `reverseDiag x π` never belongs to the enumerated family
`Set.range (fun k ↦ permDiag x (π k))`, because at index `k` it negates `permDiag x (π k) k`. -/
theorem reverseDiag_not_mem_permFamily (x : ℕ → (ℕ → Bool)) (π : ℕ → Equiv.Perm ℕ) :
    reverseDiag x π ∉ Set.range (fun k ↦ permDiag x (π k)) :=
  cantorDiag_not_mem_range (fun k ↦ permDiag x (π k))

/-- When `π : ℕ → ComputablePerm` enumerates all computable permutations, `reverseDiag` lies
outside `permDiagSet x`. -/
theorem reverseDiag_not_mem_permDiagSet (x : ℕ → (ℕ → Bool)) (π : ℕ → ComputablePerm)
    (hsurj : Function.Surjective π) :
    reverseDiag x (fun k ↦ (π k).toPerm) ∉ permDiagSet x := by
  intro hmem
  rw [mem_permDiagSet_iff] at hmem
  rcases hmem with ⟨σ, hσ⟩
  obtain ⟨k, hk⟩ := hsurj σ
  apply reverseDiag_not_mem_permFamily x (fun m ↦ (π m).toPerm)
  refine ⟨k, ?_⟩
  dsimp only
  rw [hk]
  exact hσ

/-- If `j` is a fixed point of `π` (`π j = j`), then `permDiag x π` differs from row `x j` at
coordinate `j`. -/
theorem permDiag_ne_of_isFixedPt (x : ℕ → (ℕ → Bool)) {π : Equiv.Perm ℕ} {j : ℕ}
    (hj : Function.IsFixedPt π j) :
    permDiag x π ≠ x j := by
  intro h
  have hj' : permDiag x π j = x j j := congrFun h j
  simp [permDiag, hj.eq] at hj'

/-- Counterexample showing that a fixed-point-free computable permutation `π₀` can yield
`permDiag x π₀ ∈ Set.range x` even for a computable injective enumeration `x`: `π₀` swaps `2k` and
`2k + 1`, `x 0` alternates `decide (Odd j)`, and for `i ≥ 1` row `x i` sets entry `π₀ i` to
`!(decide (Odd i))` and marks row `i` uniquely by `false` at `2 * i + 2`. -/
theorem exists_permDiag_mem_range_of_no_fixedPts :
    ∃ (x : ℕ → (ℕ → Bool)) (π₀ : ComputablePerm),
      Function.Injective x ∧ Computable₂ x ∧
        (∀ j : ℕ, ¬ Function.IsFixedPt π₀.toPerm j) ∧ permDiag x π₀.toPerm ∈ Set.range x := by
  let swapPairs : Equiv.Perm ℕ := choiceInvolution (fun _ ↦ false)
  have hswap_eq : ∀ n : ℕ, swapPairs n = if n % 2 = 0 then n + 1 else n - 1 := by
    intro n
    simp [swapPairs, choiceInvolution, Nat.even_iff]
  have hp_swap : Primrec (fun n ↦ if n % 2 = 0 then n + 1 else n - 1) :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0))
      Primrec.succ
      (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))
  have hcomp : Computable (swapPairs : ℕ → ℕ) :=
    hp_swap.to_comp.of_eq fun n ↦ (hswap_eq n).symm
  let x : ℕ → (ℕ → Bool) := fun i j ↦
    if i = 0 then decide (Odd j)
    else if j = swapPairs i then !(decide (Odd i))
    else if j = 2 * i + 2 then false
    else true
  have hxcomp : Computable₂ x := by
    have hp : Primrec (fun p : ℕ × ℕ ↦
        if p.1 = 0 then Nat.bodd p.2
        else if p.2 = (if p.1 % 2 = 0 then p.1 + 1 else p.1 - 1) then !(Nat.bodd p.1)
        else if p.2 = 2 * p.1 + 2 then false
        else true) := by
      refine Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
        (Primrec.nat_bodd.comp Primrec.snd) ?_
      refine Primrec.ite (Primrec.eq.comp Primrec.snd (hp_swap.comp Primrec.fst))
        (Primrec.not.comp (Primrec.nat_bodd.comp Primrec.fst)) ?_
      refine Primrec.ite (Primrec.eq.comp Primrec.snd
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)
            (Primrec.const 2)))
        (Primrec.const false) (Primrec.const true)
    refine hp.to_comp.of_eq fun p ↦ ?_
    have hbodd_odd : ∀ m : ℕ, Nat.bodd m = decide (Odd m) := fun m ↦ by
      have hm := Nat.bodd_add_div2 m
      rcases hbm : Nat.bodd m with _ | _
      · have he : Even m := ⟨m.div2, by rw [hbm] at hm; simp at hm; omega⟩
        exact Eq.symm (decide_eq_false (Nat.not_odd_iff_even.mpr he))
      · have ho : Odd m := ⟨m.div2, by rw [hbm] at hm; simp at hm; omega⟩
        exact Eq.symm (decide_eq_true ho)
    simp only [x, hswap_eq, hbodd_odd]
  have hxinj : Function.Injective x := by
    intro i₁ i₂ h12
    by_contra hne
    rcases eq_or_ne i₁ 0 with rfl | hi₁ <;> rcases eq_or_ne i₂ 0 with rfl | hi₂
    · exact hne rfl
    · have h0 := congrFun h12 (2 * i₂ + 4)
      have hne1 : 2 * i₂ + 4 ≠ swapPairs i₂ := by
        rw [hswap_eq]; split_ifs <;> omega
      have ho : ¬ Odd (2 * i₂ + 4) := by
        rintro ⟨m, hm⟩
        omega
      simp [x, hi₂, hne1, ho] at h0
    · have h0 := congrFun h12 (2 * i₁ + 4)
      have hne1 : 2 * i₁ + 4 ≠ swapPairs i₁ := by
        rw [hswap_eq]; split_ifs <;> omega
      have ho : ¬ Odd (2 * i₁ + 4) := by
        rintro ⟨m, hm⟩
        omega
      simp [x, hi₁, hne1, ho] at h0
    · have h0 := congrFun h12 (2 * i₁ + 2)
      have hne_sw₁ : 2 * i₁ + 2 ≠ swapPairs i₁ := by
        rw [hswap_eq]; split_ifs <;> omega
      have hne_sw₂ : 2 * i₁ + 2 ≠ swapPairs i₂ := by
        rw [hswap_eq]
        split_ifs with hmod
        · intro heq
          have hi2 : i₂ = 2 * i₁ + 1 := by omega
          have h2 := congrFun h12 (2 * i₂ + 2)
          have hne_a : 2 * i₂ + 2 ≠ swapPairs i₁ := by
            rw [hswap_eq, hi2]
            split_ifs <;> omega
          have hne_b : 2 * i₂ + 2 ≠ swapPairs i₂ := by
            rw [hswap_eq]; split_ifs; omega
          simp [x, hi₁, hi₂, hne_a, hne_b] at h2
          omega
        · intro heq
          have hi2 : i₂ = 2 * i₁ + 3 := by omega
          have h2 := congrFun h12 (2 * i₂ + 2)
          have hne_a : 2 * i₂ + 2 ≠ swapPairs i₁ := by
            rw [hswap_eq, hi2]
            split_ifs <;> omega
          have hne_b : 2 * i₂ + 2 ≠ swapPairs i₂ := by
            rw [hswap_eq]; split_ifs; omega
          simp [x, hi₁, hi₂, hne_a, hne_b] at h2
          omega
      have h0' : (false : Bool) = if i₁ = i₂ then false else true := by
        simpa [x, hi₁, hi₂, hne_sw₁, hne_sw₂] using h0
      simp only [hne, ↓reduceIte] at h0'
      contradiction
  refine ⟨x, ⟨swapPairs, hcomp⟩, hxinj, hxcomp, ?_, ⟨0, ?_⟩⟩
  · intro j hj
    change swapPairs j = j at hj
    rw [hswap_eq] at hj
    split_ifs at hj <;> omega
  · funext j
    rcases eq_or_ne j 0 with rfl | hj0
    · have h0 : swapPairs 0 = 1 := by simp [hswap_eq]
      have ho1 : Odd 1 := ⟨0, rfl⟩
      have ho0 : ¬ Odd 0 := by rintro ⟨m, hm⟩; omega
      simp [permDiag, x, h0, ho1, ho0]
    · have hj_even : ¬ Odd (swapPairs j) ↔ Odd j := by
        rw [hswap_eq]
        split_ifs with hm
        · have hej : Even j := Nat.even_iff.mpr hm
          have hoj : ¬ Odd j := Nat.not_odd_iff_even.mpr hej
          have ho1 : Odd (j + 1) := hej.add_odd ⟨0, rfl⟩
          simp [hoj, ho1]
        · have hoj : Odd j := Nat.odd_iff.mpr (by omega)
          have he1 : Even (j - 1) := by
            obtain ⟨k, hk⟩ := hoj
            exact ⟨k, by omega⟩
          have ho1 : ¬ Odd (j - 1) := Nat.not_odd_iff_even.mpr he1
          simp [hoj, ho1]
      simp only [permDiag_apply, x, hj0, ↓reduceIte]
      by_cases ho : Odd j
      · simp [ho]
      · simp [ho]

end Papers.arxiv_2503_18575
