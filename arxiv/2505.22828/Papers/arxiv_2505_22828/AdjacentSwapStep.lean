module

public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Combinatorics.PermutationPattern.Defs
public import Papers.arxiv_2505_22828.CoxeterSwap

import PaperLib.Combinatorics.AlternatingPerm.Basic

/-!
# Adjacent-Swap Descent Bounds, Order Standardization, and Table 1

This module formalizes Section 3.1 ("Difference in the path", lines 285–335) of Yisca Kares,
*The Range of The Des Statistic for Conjugacy Classes in $S_n$*, `arXiv:2505.22828`
(`main.tex`), covering:

1. Left-multiplication descent invariance when $\pi^{-1}(i), \pi^{-1}(i + 1)$ are non-consecutive
   (together with the counterexample showing right multiplication $\pi s_i$ does not preserve
   `descentCount` in general) and exact $\pm 1$ descent shifts when they are consecutive.
2. The "same type" equivalence (`IsOrderIsomorphic`), invariance of sequence descents
   `seqDescentSet` and `seqDescentCount`, unique standardization to a permutation of length `m`,
   and the reversal-sum identity `seqDescentCount (a ∘ Fin.revPerm) + seqDescentCount a = m`.
3. The unconditional bound $\lvert\mathrm{des}(\pi) - \mathrm{des}(s_i \pi)\rvert \le 1$ and its
   right-multiplication counterpart $\lvert\mathrm{des}(\pi) - \mathrm{des}(\pi s_i)\rvert \le 1$,
   together with explicit verification of all six pairs in Table 1.

## Main declarations

* `Papers.arxiv_2505_22828.exists_nonconsecutive_descentCount_mul_transposition_ne`:
  counterexample on `Fin 3` to the literal right-multiplication statement of non-consecutive
  invariance.
* `Papers.arxiv_2505_22828.descentSet_transposition_mul_of_not_areConsecutiveFin`,
  `Papers.arxiv_2505_22828.descentCount_transposition_mul_of_not_areConsecutiveFin`: repaired
  invariance of the descent finset and count under left multiplication by `transposition i` when
  $\pi^{-1}(i)$ and $\pi^{-1}(i + 1)$ are not consecutive.
* `Papers.arxiv_2505_22828.descentSet_transposition_mul_of_inv_succ`,
  `Papers.arxiv_2505_22828.descentCount_transposition_mul_of_inv_succ`,
  `Papers.arxiv_2505_22828.descentSet_transposition_mul_of_inv_pred`,
  `Papers.arxiv_2505_22828.descentCount_transposition_mul_of_inv_pred`: exact descent change under
  left multiplication when $\pi^{-1}(i)$ and $\pi^{-1}(i + 1)$ are consecutive.
* `Papers.arxiv_2505_22828.isOrderIsomorphic_iff_ne`,
  `Papers.arxiv_2505_22828.seqDescentSet`, `Papers.arxiv_2505_22828.seqDescentCount`,
  `Papers.arxiv_2505_22828.seqDescentSet_eq_of_isOrderIsomorphic`,
  `Papers.arxiv_2505_22828.seqDescentCount_eq_of_isOrderIsomorphic`,
  `Papers.arxiv_2505_22828.existsUnique_perm_isOrderIsomorphic`,
  `Papers.arxiv_2505_22828.existsUnique_seq_range_eq_univ_isOrderIsomorphic`,
  `Papers.arxiv_2505_22828.seqDescentCount_comp_revPerm_add`: formalization of the "same type"
  relation (`IsOrderIsomorphic`), descent invariance, unique standardization, and reversal sum.
* `Papers.arxiv_2505_22828.mul_transposition_descentSet_bounds`,
  `Papers.arxiv_2505_22828.natAbs_sub_descentCount_transposition_mul_le_one`,
  `Papers.arxiv_2505_22828.natAbs_sub_descentCount_mul_transposition_le_one`,
  `Papers.arxiv_2505_22828.table1_mul_transposition_descentCount`: descent step bound `≤ 1`
  under left and right multiplication by an adjacent transposition and verification of all six
  pairs in Table 1.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.22828`), Section 3.1:

- :
  `Papers.arxiv_2505_22828.exists_nonconsecutive_descentCount_mul_transposition_ne`,
  `Papers.arxiv_2505_22828.descentSet_transposition_mul_of_not_areConsecutiveFin`,
  `Papers.arxiv_2505_22828.descentCount_transposition_mul_of_not_areConsecutiveFin`.
- Definition of "same type" and sequence standardization (lines 301–315):
  `Papers.arxiv_2505_22828.isOrderIsomorphic_iff_ne`,
  `Papers.arxiv_2505_22828.seqDescentSet`, `Papers.arxiv_2505_22828.seqDescentCount`,
  `Papers.arxiv_2505_22828.seqDescentSet_eq_of_isOrderIsomorphic`,
  `Papers.arxiv_2505_22828.seqDescentCount_eq_of_isOrderIsomorphic`,
  `Papers.arxiv_2505_22828.existsUnique_perm_isOrderIsomorphic`,
  `Papers.arxiv_2505_22828.existsUnique_seq_range_eq_univ_isOrderIsomorphic`,
  `Papers.arxiv_2505_22828.seqDescentCount_comp_revPerm_add`.
-  and Table 1 ( / ):
  `Papers.arxiv_2505_22828.natAbs_sub_descentCount_transposition_mul_le_one`,
  `Papers.arxiv_2505_22828.natAbs_sub_descentCount_mul_transposition_le_one`,
  `Papers.arxiv_2505_22828.table1_mul_transposition_descentCount`.

## Formalization Notes

- **Left vs. right multiplication in  and Table 1 headers (lines 285,
  325, 327)**: the literal statement of  asserts
  $\mathrm{des}(\pi) = \mathrm{des}(\pi s_i)$ instead of $\mathrm{des}(s_i \pi)$ (as used in
  its proof and in ).
  `Papers.arxiv_2505_22828.exists_nonconsecutive_descentCount_mul_transposition_ne` refutes the
  literal right-multiplication claim on `Fin 3`, while
  `Papers.arxiv_2505_22828.descentCount_transposition_mul_of_not_areConsecutiveFin` proves the
  repaired left-multiplication theorem. Similarly, Table 1 prints `$s_i \pi$` as the row header
  for the entries $\pi s_i$ (verified in
  `Papers.arxiv_2505_22828.table1_mul_transposition_descentCount`).
-/

public section

namespace Papers.arxiv_2505_22828

open Equiv Equiv.Perm TauCeti.BraidGroup

section SameOrderType

/-- Two sequences into preordered types are order-isomorphic (`IsOrderIsomorphic a b`) if and only
if their strict order comparisons agree on all pairs of distinct indices `i ≠ j`. -/
theorem isOrderIsomorphic_iff_ne {ι α β : Type*} [Preorder α] [Preorder β]
    (a : ι → α) (b : ι → β) :
    IsOrderIsomorphic a b ↔ ∀ i j : ι, i ≠ j → (b i < b j ↔ a i < a j) := by
  rw [isOrderIsomorphic_def]
  constructor
  · intro h i j _
    exact (h i j).symm
  · intro h i j
    by_cases hij : i = j
    · subst hij
      simp
    · exact (h i j hij).symm

/-- The descent finset of a finite sequence `a : Fin m → α` into an ordered type: the indices
`i : Fin m` such that `(i : ℕ) + 1 < m` and `a (i + 1) < a i`. -/
def seqDescentSet {m : ℕ} {α : Type*} [LT α] [DecidableRel (α := α) (· < ·)]
    (a : Fin m → α) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ ∃ h : (i : ℕ) + 1 < m, a ⟨(i : ℕ) + 1, h⟩ < a i

/-- Definitional description of `seqDescentSet`. -/
theorem seqDescentSet_def {m : ℕ} {α : Type*} [LT α] [DecidableRel (α := α) (· < ·)]
    (a : Fin m → α) :
    seqDescentSet a =
      Finset.univ.filter fun i : Fin m ↦ ∃ h : (i : ℕ) + 1 < m, a ⟨(i : ℕ) + 1, h⟩ < a i := by
  rfl

/-- Membership characterization for `seqDescentSet`. -/
@[simp, grind =]
theorem mem_seqDescentSet_iff {m : ℕ} {α : Type*} [LT α] [DecidableRel (α := α) (· < ·)]
    (a : Fin m → α) (i : Fin m) :
    i ∈ seqDescentSet a ↔ ∃ h : (i : ℕ) + 1 < m, a ⟨(i : ℕ) + 1, h⟩ < a i := by
  rw [seqDescentSet_def, Finset.mem_filter, and_iff_right (Finset.mem_univ i)]

/-- On a permutation `σ : Perm (Fin m)`, `seqDescentSet (⇑σ)` coincides with `σ.descentSet`. -/
@[simp, grind =]
theorem seqDescentSet_perm_eq {m : ℕ} (σ : Perm (Fin m)) :
    seqDescentSet (⇑σ) = σ.descentSet := by
  ext i
  rw [mem_seqDescentSet_iff, mem_descentSet_iff, isDescentAt_iff]

/-- The descent count of a finite sequence `a : Fin m → α`. -/
def seqDescentCount {m : ℕ} {α : Type*} [LT α] [DecidableRel (α := α) (· < ·)]
    (a : Fin m → α) : ℕ :=
  (seqDescentSet a).card

/-- Definitional description of `seqDescentCount`. -/
theorem seqDescentCount_def {m : ℕ} {α : Type*} [LT α] [DecidableRel (α := α) (· < ·)]
    (a : Fin m → α) :
    seqDescentCount a = (seqDescentSet a).card := by
  rfl

/-- On a permutation `σ : Perm (Fin m)`, `seqDescentCount (⇑σ)` coincides with `σ.descentCount`. -/
@[simp, grind =]
theorem seqDescentCount_perm_eq {m : ℕ} (σ : Perm (Fin m)) :
    seqDescentCount (⇑σ) = σ.descentCount := by
  rw [seqDescentCount_def, seqDescentSet_perm_eq, descentCount_def]

/-- Two finite sequences of the same order type (`IsOrderIsomorphic a b`) have identical descent
finsets. -/
theorem seqDescentSet_eq_of_isOrderIsomorphic {m : ℕ} {α β : Type*} [LT α] [LT β]
    [DecidableRel (α := α) (· < ·)] [DecidableRel (α := β) (· < ·)]
    {a : Fin m → α} {b : Fin m → β} (h : IsOrderIsomorphic a b) :
    seqDescentSet a = seqDescentSet b := by
  ext i
  rw [mem_seqDescentSet_iff, mem_seqDescentSet_iff]
  exact exists_congr fun hi ↦ h ⟨(i : ℕ) + 1, hi⟩ i

/-- Two finite sequences of the same order type (`IsOrderIsomorphic a b`) have equal descent
counts. -/
theorem seqDescentCount_eq_of_isOrderIsomorphic {m : ℕ} {α β : Type*} [LT α] [LT β]
    [DecidableRel (α := α) (· < ·)] [DecidableRel (α := β) (· < ·)]
    {a : Fin m → α} {b : Fin m → β} (h : IsOrderIsomorphic a b) :
    seqDescentCount a = seqDescentCount b := by
  rw [seqDescentCount_def, seqDescentSet_eq_of_isOrderIsomorphic h, ← seqDescentCount_def]

/-- Every injective sequence `a : Fin m → α` into a linear order is order-isomorphic to a unique
permutation `π : Perm (Fin m)`. -/
theorem existsUnique_perm_isOrderIsomorphic {m : ℕ} {α : Type*} [LinearOrder α]
    (a : Fin m → α) (ha : Function.Injective a) :
    ∃! π : Perm (Fin m), IsOrderIsomorphic (⇑π) a :=
  ⟨Equiv.Perm.standardize a ha, Equiv.Perm.isOrderIsomorphic_standardize a ha,
    fun _ hπ ↦ Equiv.Perm.standardize_eq_of_isOrderIsomorphic ha hπ⟩

/-- Every injective sequence `a : Fin m → α` into a linear order has a unique order-isomorphic
sequence `b : Fin m → Fin m` whose range `{b₀, ..., b_{m-1}}` equals all of `Fin m`. -/
theorem existsUnique_seq_range_eq_univ_isOrderIsomorphic {m : ℕ} {α : Type*} [LinearOrder α]
    (a : Fin m → α) (ha : Function.Injective a) :
    ∃! b : Fin m → Fin m, Finset.image b Finset.univ = Finset.univ ∧ IsOrderIsomorphic b a := by
  let π₀ := Equiv.Perm.standardize a ha
  refine ⟨⇑π₀, ⟨?_, Equiv.Perm.isOrderIsomorphic_standardize a ha⟩, ?_⟩
  · ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨π₀.symm y, π₀.apply_symm_apply y⟩
  · rintro b ⟨himg, hb⟩
    have hsurj : Function.Surjective b := by
      intro y
      have hy : y ∈ Finset.image b Finset.univ := by rw [himg]; exact Finset.mem_univ y
      simpa [Finset.mem_image] using hy
    have hbij : Function.Bijective b := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    let π : Perm (Fin m) := Equiv.ofBijective b hbij
    have hπ : IsOrderIsomorphic (⇑π) a := hb
    have hpeq : π = π₀ := Equiv.Perm.standardize_eq_of_isOrderIsomorphic ha hπ
    exact congrArg DFunLike.coe hpeq

/-- Reversing an injective sequence `a : Fin (m + 1) → α` complements its descent count relative
to `m` (`des(a_rev) + des(a) = m`, matching `des([a, b, c, d]) + des([d, c, b, a]) = 3`). -/
theorem seqDescentCount_comp_revPerm_add {m : ℕ} {α : Type*} [LinearOrder α]
    (a : Fin (m + 1) → α) (ha : Function.Injective a) :
    seqDescentCount (a ∘ Fin.revPerm) + seqDescentCount a = m := by
  let π := Equiv.Perm.standardize a ha
  let π_rev : Perm (Fin (m + 1)) := π * Fin.revPerm
  have hiso : IsOrderIsomorphic (⇑π) a := Equiv.Perm.isOrderIsomorphic_standardize a ha
  have hiso_rev : IsOrderIsomorphic (⇑π_rev) (a ∘ Fin.revPerm) := by
    intro i j
    exact hiso (Fin.revPerm i) (Fin.revPerm j)
  rw [← seqDescentCount_eq_of_isOrderIsomorphic hiso,
    ← seqDescentCount_eq_of_isOrderIsomorphic hiso_rev,
    seqDescentCount_perm_eq, seqDescentCount_perm_eq]
  exact descentCount_mul_revPerm_add π

end SameOrderType

/-! ### Descent changes under left and right multiplication by an adjacent transposition -/

section MulSteps

variable {n : ℕ}

@[local simp]
private lemma transposition_inv (i : Fin (n - 1)) :
    (transposition i)⁻¹ = transposition i :=
  inv_eq_of_mul_eq_one_right (transposition_mul_self i)

private lemma strand_eq_castSucc {m : ℕ} (i : Fin m) :
    strand (n := m + 1) i = i.castSucc := Fin.ext (val_strand (n := m + 1) i)

private lemma strandSucc_eq_succ {m : ℕ} (i : Fin m) :
    strandSucc (n := m + 1) i = i.succ := Fin.ext (val_strandSucc (n := m + 1) i)

/-- Counterexample to the literal right-multiplication statement of non-consecutive invariance:
on `Fin 3`, for `π = ![1, 2, 0]` (`[2, 3, 1]`) and `i = 0`, `π⁻¹ (strand 0) = 2` and
`π⁻¹ (strandSucc 0) = 0` are not consecutive, yet `(π * transposition 0).descentCount = 2 ≠ 1 =
π.descentCount`. -/
theorem exists_nonconsecutive_descentCount_mul_transposition_ne :
    ∃ (π : Perm (Fin 3)) (i : Fin 2),
      ¬ AreConsecutiveFin (π⁻¹ (strand i)) (π⁻¹ (strandSucc i)) ∧
        (π * transposition i).descentCount ≠ π.descentCount := by
  let π : Perm (Fin 3) := ([0, 1, 2] : List (Fin 3)).formPerm
  have hπ : ∀ x : Fin 3, π x = ![1, 2, 0] x := by decide
  refine ⟨π, 0, ?_, ?_⟩ <;>
  · simp only [transposition_eq_swap_castSucc_succ, strand_eq_castSucc, strandSucc_eq_succ,
      areConsecutiveFin_iff]
    decide

private lemma transposition_lt_transposition_iff_of_ne_pair (i : Fin (n - 1)) {x y : Fin n}
    (hne : ¬ (x = strand i ∧ y = strandSucc i) ∧ ¬ (x = strandSucc i ∧ y = strand i)) :
    transposition i x < transposition i y ↔ x < y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · constructor
    · intro _; exact hxy
    · intro _
      by_contra hge
      rcases lt_or_eq_of_le (not_lt.mp hge) with hlt | heq
      · exact hne.1 (eq_strand_of_transposition_lt hxy hlt)
      · exact hxy.ne ((transposition i).injective heq.symm)
  · simp
  · constructor
    · intro hlt
      exfalso
      exact hne.2 (And.symm (eq_strand_of_transposition_lt hyx hlt))
    · intro hlt
      exact absurd hlt (lt_asymm hyx)

/-- Repaired non-consecutive invariance (descent finset): if `π⁻¹ (strand i)` and
`π⁻¹ (strandSucc i)` are not consecutive in `Fin n`, then left multiplication by `transposition i`
preserves the descent finset of `π`. -/
theorem descentSet_transposition_mul_of_not_areConsecutiveFin (π : Perm (Fin n)) (i : Fin (n - 1))
    (h : ¬ AreConsecutiveFin (π⁻¹ (strand i)) (π⁻¹ (strandSucc i))) :
    (transposition i * π).descentSet = π.descentSet := by
  ext j
  simp only [mem_descentSet_iff, isDescentAt_iff, Perm.mul_apply]
  refine exists_congr fun hj ↦ ?_
  let j' : Fin n := ⟨(j : ℕ) + 1, hj⟩
  have hne : ¬ (π j' = strand i ∧ π j = strandSucc i) ∧
      ¬ (π j' = strandSucc i ∧ π j = strand i) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨h1, h2⟩
      apply h
      rw [areConsecutiveFin_iff]
      have ha : π⁻¹ (strand i) = j' := π.symm_apply_eq.mpr h1.symm
      have hb : π⁻¹ (strandSucc i) = j := π.symm_apply_eq.mpr h2.symm
      exact Or.inr (by simp [ha, hb, j'])
    · rintro ⟨h1, h2⟩
      apply h
      rw [areConsecutiveFin_iff]
      have ha : π⁻¹ (strand i) = j := π.symm_apply_eq.mpr h2.symm
      have hb : π⁻¹ (strandSucc i) = j' := π.symm_apply_eq.mpr h1.symm
      exact Or.inl (by simp [ha, hb, j'])
  exact transposition_lt_transposition_iff_of_ne_pair i hne

/-- Repaired non-consecutive invariance (descent count): if `π⁻¹ (strand i)` and
`π⁻¹ (strandSucc i)` are not consecutive in `Fin n`, then
`(transposition i * π).descentCount = π.descentCount`. -/
theorem descentCount_transposition_mul_of_not_areConsecutiveFin (π : Perm (Fin n))
    (i : Fin (n - 1)) (h : ¬ AreConsecutiveFin (π⁻¹ (strand i)) (π⁻¹ (strandSucc i))) :
    (transposition i * π).descentCount = π.descentCount := by
  rw [descentCount_def, descentSet_transposition_mul_of_not_areConsecutiveFin π i h,
    ← descentCount_def]

/-- When `(π⁻¹ (strandSucc i) : ℕ) = (π⁻¹ (strand i) : ℕ) + 1`, left multiplication by
`transposition i` inserts `π⁻¹ (strand i)` into `π.descentSet`
(with `π⁻¹ (strand i) ∉ π.descentSet`). -/
theorem descentSet_transposition_mul_of_inv_succ (π : Perm (Fin n)) (i : Fin (n - 1))
    (h : (π⁻¹ (strandSucc i) : ℕ) = (π⁻¹ (strand i) : ℕ) + 1) :
    π⁻¹ (strand i) ∉ π.descentSet ∧
      (transposition i * π).descentSet = insert (π⁻¹ (strand i)) π.descentSet := by
  have hlt_n : (π⁻¹ (strand i) : ℕ) + 1 < n := by
    rw [← h]
    exact (π⁻¹ (strandSucc i)).isLt
  have hsucc : (⟨(π⁻¹ (strand i) : ℕ) + 1, hlt_n⟩ : Fin n) = π⁻¹ (strandSucc i) :=
    Fin.ext h.symm
  have hnot : π⁻¹ (strand i) ∉ π.descentSet := by
    rw [mem_descentSet_iff, isDescentAt_iff]
    rintro ⟨_, hdesc⟩
    have hdesc' : π ⟨(π⁻¹ (strand i) : ℕ) + 1, hlt_n⟩ < π (π⁻¹ (strand i)) := hdesc
    rw [hsucc] at hdesc'
    simp only [Perm.inv_def, Equiv.apply_symm_apply] at hdesc'
    exact not_lt_of_ge (Fin.le_def.mpr (by simp)) hdesc'
  refine ⟨hnot, ?_⟩
  ext k
  rw [Finset.mem_insert]
  by_cases hk : k = π⁻¹ (strand i)
  · subst hk
    simp only [true_or, iff_true, mem_descentSet_iff, isDescentAt_iff, Perm.mul_apply]
    refine ⟨hlt_n, ?_⟩
    rw [hsucc]
    simp [transposition_apply_strand, transposition_apply_strandSucc, Fin.lt_def]
  · simp only [hk, false_or, mem_descentSet_iff, isDescentAt_iff, Perm.mul_apply]
    refine exists_congr fun hk_lt ↦ ?_
    let k' : Fin n := ⟨(k : ℕ) + 1, hk_lt⟩
    have hne : ¬ (π k' = strand i ∧ π k = strandSucc i) ∧
        ¬ (π k' = strandSucc i ∧ π k = strand i) := by
      refine ⟨?_, ?_⟩
      · rintro ⟨h1, h2⟩
        have hk1 : k' = π⁻¹ (strand i) := (π.symm_apply_eq.mpr h1.symm).symm
        have hk2 : k = π⁻¹ (strandSucc i) := (π.symm_apply_eq.mpr h2.symm).symm
        have hval1 : (k : ℕ) + 1 = (π⁻¹ (strand i) : ℕ) := congrArg Fin.val hk1
        have hval2 : (k : ℕ) = (π⁻¹ (strandSucc i) : ℕ) := congrArg Fin.val hk2
        omega
      · rintro ⟨_, h2⟩
        exact hk (π.symm_apply_eq.mpr h2.symm).symm
    exact transposition_lt_transposition_iff_of_ne_pair i hne

/-- When `(π⁻¹ (strandSucc i) : ℕ) = (π⁻¹ (strand i) : ℕ) + 1`, left multiplication by
`transposition i` increments `π.descentCount` by `1`. -/
theorem descentCount_transposition_mul_of_inv_succ (π : Perm (Fin n)) (i : Fin (n - 1))
    (h : (π⁻¹ (strandSucc i) : ℕ) = (π⁻¹ (strand i) : ℕ) + 1) :
    (transposition i * π).descentCount = π.descentCount + 1 := by
  obtain ⟨hnot, hset⟩ := descentSet_transposition_mul_of_inv_succ π i h
  rw [descentCount_def, hset, Finset.card_insert_of_notMem hnot, ← descentCount_def]

/-- When `(π⁻¹ (strand i) : ℕ) = (π⁻¹ (strandSucc i) : ℕ) + 1`, left multiplication by
`transposition i` removes `π⁻¹ (strandSucc i)` from `π.descentSet`. -/
theorem descentSet_transposition_mul_of_inv_pred (π : Perm (Fin n)) (i : Fin (n - 1))
    (h : (π⁻¹ (strand i) : ℕ) = (π⁻¹ (strandSucc i) : ℕ) + 1) :
    π⁻¹ (strandSucc i) ∈ π.descentSet ∧
      π.descentSet = insert (π⁻¹ (strandSucc i)) (transposition i * π).descentSet ∧
      π⁻¹ (strandSucc i) ∉ (transposition i * π).descentSet := by
  let τ : Perm (Fin n) := transposition i * π
  have hτ_inv_a : τ⁻¹ (strand i) = π⁻¹ (strandSucc i) := by
    simp [τ, mul_inv_rev, transposition_inv, Perm.mul_apply]
  have hτ_inv_b : τ⁻¹ (strandSucc i) = π⁻¹ (strand i) := by
    simp [τ, mul_inv_rev, transposition_inv, Perm.mul_apply]
  have hτ_succ : (τ⁻¹ (strandSucc i) : ℕ) = (τ⁻¹ (strand i) : ℕ) + 1 := by
    rw [hτ_inv_a, hτ_inv_b, h]
  have hmul : transposition i * τ = π := by
    simp [τ, ← mul_assoc]
  obtain ⟨hnot, hset⟩ := descentSet_transposition_mul_of_inv_succ τ i hτ_succ
  rw [hmul, hτ_inv_a] at hset
  rw [hτ_inv_a] at hnot
  refine ⟨?_, hset, hnot⟩
  rw [hset]
  exact Finset.mem_insert_self _ _

/-- When `(π⁻¹ (strand i) : ℕ) = (π⁻¹ (strandSucc i) : ℕ) + 1`, left multiplication by
`transposition i` decrements `π.descentCount` by `1`. -/
theorem descentCount_transposition_mul_of_inv_pred (π : Perm (Fin n)) (i : Fin (n - 1))
    (h : (π⁻¹ (strand i) : ℕ) = (π⁻¹ (strandSucc i) : ℕ) + 1) :
    (transposition i * π).descentCount + 1 = π.descentCount := by
  obtain ⟨_, hset, hnot⟩ := descentSet_transposition_mul_of_inv_pred π i h
  rw [descentCount_def, descentCount_def, hset, Finset.card_insert_of_notMem hnot]

/-- Left multiplication by an adjacent transposition `transposition i` changes the descent count
of a permutation `π : Perm (Fin n)` by at most `1`. -/
theorem natAbs_sub_descentCount_transposition_mul_le_one (π : Perm (Fin n)) (i : Fin (n - 1)) :
    Int.natAbs (((transposition i * π).descentCount : ℤ) - π.descentCount) ≤ 1 := by
  by_cases hcon : AreConsecutiveFin (π⁻¹ (strand i)) (π⁻¹ (strandSucc i))
  · rcases (areConsecutiveFin_iff _ _).mp hcon with h1 | h2
    · rw [descentCount_transposition_mul_of_inv_succ π i h1.symm]
      omega
    · rw [← descentCount_transposition_mul_of_inv_pred π i h2.symm]
      omega
  · rw [descentCount_transposition_mul_of_not_areConsecutiveFin π i hcon]
    simp

/-- Local descent-set comparison when right-multiplying `σ` by `transposition i` under
`σ (strand i) < σ (strandSucc i)`: `strand i` becomes a new descent while any lost descents lie
among `(j + 1 = i)` or `strandSucc i`. -/
theorem mul_transposition_descentSet_bounds {σ : Perm (Fin n)} {i : Fin (n - 1)}
    (h : σ (strand i) < σ (strandSucc i)) :
    strand i ∉ σ.descentSet ∧
    strand i ∈ (σ * transposition i).descentSet ∧
    (σ * transposition i).descentSet ⊆ insert (strand i) σ.descentSet ∧
    σ.descentSet ⊆
      ((σ * transposition i).descentSet.erase (strand i)) ∪
        ((Finset.univ.filter fun j : Fin n ↦ (j : ℕ) + 1 = (i : ℕ)) ∪
          (Finset.univ.filter fun j : Fin n ↦ j = strandSucc i ∧ (j : ℕ) + 1 < n)) := by
  have hnot_a : strand i ∉ σ.descentSet := by
    rw [mem_descentSet_iff, isDescentAt_iff]
    rintro ⟨h1, h2⟩
    have hss : (⟨(strand i : ℕ) + 1, h1⟩ : Fin n) = strandSucc i := Fin.ext (by simp)
    rw [hss] at h2
    exact lt_asymm h h2
  have ha_mem : strand i ∈ (σ * transposition i).descentSet := by
    rw [mem_descentSet_iff, isDescentAt_iff]
    refine ⟨by have := i.isLt; simp [val_strand]; omega, ?_⟩
    have hss : (⟨(strand i : ℕ) + 1, by have := i.isLt; simp [val_strand]; omega⟩ : Fin n) =
        strandSucc i := Fin.ext (by simp)
    rw [hss, Perm.mul_apply, Perm.mul_apply, transposition_apply_strand,
      transposition_apply_strandSucc]
    exact h
  have hfix : ∀ x : Fin n, x ≠ strand i → x ≠ strandSucc i →
      (σ * transposition i) x = σ x := by
    intro x hx1 hx2
    rw [Perm.mul_apply, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
  have hsub1 : (σ * transposition i).descentSet ⊆ insert (strand i) σ.descentSet := by
    intro j hj
    rw [Finset.mem_insert]
    by_cases hja : j = strand i
    · exact Or.inl hja
    right
    rw [mem_descentSet_iff, isDescentAt_iff] at hj ⊢
    obtain ⟨hj_lt, hj_desc⟩ := hj
    refine ⟨hj_lt, ?_⟩
    let j' : Fin n := ⟨(j : ℕ) + 1, hj_lt⟩
    have hj'_ne_b : j' ≠ strandSucc i := by
      intro heq
      apply hja
      exact Fin.ext (by
        have hval := congrArg Fin.val heq
        simp [j', val_strand, val_strandSucc] at hval ⊢
        omega)
    by_cases hj'_a : j' = strand i
    · have hjb : j ≠ strandSucc i := by
        intro heq
        have := congrArg Fin.val hj'_a
        have := congrArg Fin.val heq
        simp [j', val_strand, val_strandSucc] at *
        omega
      change (σ * transposition i) j' < (σ * transposition i) j at hj_desc
      rw [hfix j hja hjb, Perm.mul_apply, hj'_a, transposition_apply_strand] at hj_desc
      rw [← hj'_a] at h
      exact h.trans hj_desc
    · by_cases hjb : j = strandSucc i
      · change (σ * transposition i) j' < (σ * transposition i) j at hj_desc
        rw [hfix j' hj'_a hj'_ne_b] at hj_desc
        have hσj : (σ * transposition i) j = σ (strand i) := by
          rw [hjb, Perm.mul_apply, transposition_apply_strandSucc]
        have hσj' : σ j = σ (strandSucc i) := congrArg σ hjb
        rw [hσj] at hj_desc
        rw [hσj']
        exact hj_desc.trans h
      · rwa [hfix j hja hjb, hfix j' hj'_a hj'_ne_b] at hj_desc
  have hsub2 : σ.descentSet ⊆
      ((σ * transposition i).descentSet.erase (strand i)) ∪
        ((Finset.univ.filter fun j : Fin n ↦ (j : ℕ) + 1 = (i : ℕ)) ∪
          (Finset.univ.filter fun j : Fin n ↦ j = strandSucc i ∧ (j : ℕ) + 1 < n)) := by
    intro j hj
    rw [Finset.mem_union, Finset.mem_erase]
    have hja : j ≠ strand i := fun heq ↦ hnot_a (heq ▸ hj)
    by_cases hj_mem : j ∈ (σ * transposition i).descentSet
    · exact Or.inl ⟨hja, hj_mem⟩
    right
    rw [mem_descentSet_iff, isDescentAt_iff] at hj hj_mem
    obtain ⟨hj_lt, hj_desc⟩ := hj
    let j' : Fin n := ⟨(j : ℕ) + 1, hj_lt⟩
    have hj'_ne_b : j' ≠ strandSucc i := by
      intro heq
      apply hja
      exact Fin.ext (by
        have hval := congrArg Fin.val heq
        simp [j', val_strand, val_strandSucc] at hval ⊢
        omega)
    by_cases hprev : (j : ℕ) + 1 = (i : ℕ)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hprev⟩)
    · have hj'_a : j' ≠ strand i := fun heq ↦ hprev (by
        have := congrArg Fin.val heq; simpa [j', val_strand] using this)
      by_cases hjb : j = strandSucc i
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjb, hj_lt⟩)
      · exfalso
        apply hj_mem
        refine ⟨hj_lt, ?_⟩
        rw [hfix j hja hjb, hfix j' hj'_a hj'_ne_b]
        exact hj_desc
  exact ⟨hnot_a, ha_mem, hsub1, hsub2⟩

private lemma card_filter_succ_eq_le_one (n i : ℕ) :
    (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) + 1 = i).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb ↦ Fin.ext ?_
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  omega

private lemma card_filter_eq_and_lt_le_one {n : ℕ} (b : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ j = b ∧ (j : ℕ) + 1 < n).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b' hb' ↦ ?_
  exact (Finset.mem_filter.mp ha).2.1.trans (Finset.mem_filter.mp hb').2.1.symm

private lemma natAbs_sub_descentCount_mul_transposition_le_one_of_lt {σ : Perm (Fin n)}
    {i : Fin (n - 1)} (h : σ (strand i) < σ (strandSucc i)) :
    Int.natAbs (((σ * transposition i).descentCount : ℤ) - σ.descentCount) ≤ 1 := by
  obtain ⟨hnot_a, ha_mem, hsub1, hsub2⟩ := mul_transposition_descentSet_bounds h
  have hle1 : (σ * transposition i).descentCount ≤ σ.descentCount + 1 := by
    calc (σ * transposition i).descentCount
        = (σ * transposition i).descentSet.card := descentCount_def _
      _ ≤ (insert (strand i) σ.descentSet).card := Finset.card_le_card hsub1
      _ = σ.descentSet.card + 1 := Finset.card_insert_of_notMem hnot_a
      _ = σ.descentCount + 1 := by rw [← descentCount_def]
  have hle2 : σ.descentCount ≤ (σ * transposition i).descentCount + 1 := by
    have hcard_er : ((σ * transposition i).descentSet.erase (strand i)).card =
        (σ * transposition i).descentCount - 1 := by
      rw [Finset.card_erase_of_mem ha_mem, descentCount_def]
    have hpos : 1 ≤ (σ * transposition i).descentCount := by
      rw [descentCount_def]
      exact Finset.card_pos.mpr ⟨strand i, ha_mem⟩
    have hcardT :
        ((Finset.univ.filter fun j : Fin n ↦ (j : ℕ) + 1 = (i : ℕ)) ∪
          (Finset.univ.filter fun j : Fin n ↦ j = strandSucc i ∧ (j : ℕ) + 1 < n)).card ≤ 2 := by
      calc ((Finset.univ.filter fun j : Fin n ↦ (j : ℕ) + 1 = (i : ℕ)) ∪
            (Finset.univ.filter fun j : Fin n ↦ j = strandSucc i ∧ (j : ℕ) + 1 < n)).card
          ≤ (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) + 1 = (i : ℕ)).card +
            (Finset.univ.filter fun j : Fin n ↦ j = strandSucc i ∧ (j : ℕ) + 1 < n).card :=
          Finset.card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add (card_filter_succ_eq_le_one n i)
            (card_filter_eq_and_lt_le_one (strandSucc i))
    calc σ.descentCount
        = σ.descentSet.card := descentCount_def _
      _ ≤ (((σ * transposition i).descentSet.erase (strand i)) ∪
          ((Finset.univ.filter fun j : Fin n ↦ (j : ℕ) + 1 = (i : ℕ)) ∪
            (Finset.univ.filter fun j : Fin n ↦ j = strandSucc i ∧ (j : ℕ) + 1 < n))).card :=
          Finset.card_le_card hsub2
      _ ≤ ((σ * transposition i).descentSet.erase (strand i)).card +
          ((Finset.univ.filter fun j : Fin n ↦ (j : ℕ) + 1 = (i : ℕ)) ∪
            (Finset.univ.filter fun j : Fin n ↦ j = strandSucc i ∧ (j : ℕ) + 1 < n)).card :=
          Finset.card_union_le _ _
      _ ≤ ((σ * transposition i).descentCount - 1) + 2 := Nat.add_le_add hcard_er.le hcardT
      _ = (σ * transposition i).descentCount + 1 := by omega
  omega

/-- Right multiplication by an adjacent transposition `transposition i` changes the descent count
of a permutation `π : Perm (Fin n)` by at most `1`. -/
theorem natAbs_sub_descentCount_mul_transposition_le_one (π : Perm (Fin n)) (i : Fin (n - 1)) :
    Int.natAbs (((π * transposition i).descentCount : ℤ) - π.descentCount) ≤ 1 := by
  rcases (π.injective.ne (strand_ne_strandSucc i)).lt_or_gt with hlt | hgt
  · exact natAbs_sub_descentCount_mul_transposition_le_one_of_lt hlt
  · have hlt' : (π * transposition i) (strand i) < (π * transposition i) (strandSucc i) := by
      simpa [Perm.mul_apply] using hgt
    have hbound := natAbs_sub_descentCount_mul_transposition_le_one_of_lt hlt'
    rw [mul_transposition_mul_self] at hbound
    omega

/-- Explicit verification on `Fin 4` with `i = 1` (swapping positions `1` and `2`, i.e.,
one-based positions `2` and `3`) across the six representative relative-order pairs for right
multiplication by `transposition 1`, together with a check showing `transposition 1 * π₃` differs
in both word and descent count from `π₃ * transposition 1`. -/
theorem table1_mul_transposition_descentCount :
    let π₁ : Perm (Fin 4) := 1
    let π₂ : Perm (Fin 4) := Equiv.swap 2 3
    let π₃ : Perm (Fin 4) := ([1, 2, 3] : List (Fin 4)).formPerm
    let π₄ : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    let π₅ : Perm (Fin 4) := Equiv.swap 0 1
    let π₆ : Perm (Fin 4) := Equiv.swap 0 2
    ((∀ x : Fin 4, π₁ x = ![0, 1, 2, 3] x) ∧ π₁.descentCount = 0 ∧
      (∀ x : Fin 4, (π₁ * transposition (n := 4) 1) x = ![0, 2, 1, 3] x) ∧
      (π₁ * transposition (n := 4) 1).descentCount = 1) ∧
    ((∀ x : Fin 4, π₂ x = ![0, 1, 3, 2] x) ∧ π₂.descentCount = 1 ∧
      (∀ x : Fin 4, (π₂ * transposition (n := 4) 1) x = ![0, 3, 1, 2] x) ∧
      (π₂ * transposition (n := 4) 1).descentCount = 1) ∧
    ((∀ x : Fin 4, π₃ x = ![0, 2, 3, 1] x) ∧ π₃.descentCount = 1 ∧
      (∀ x : Fin 4, (π₃ * transposition (n := 4) 1) x = ![0, 3, 2, 1] x) ∧
      (π₃ * transposition (n := 4) 1).descentCount = 2) ∧
    ((∀ x : Fin 4, π₄ x = ![1, 0, 3, 2] x) ∧ π₄.descentCount = 2 ∧
      (∀ x : Fin 4, (π₄ * transposition (n := 4) 1) x = ![1, 3, 0, 2] x) ∧
      (π₄ * transposition (n := 4) 1).descentCount = 1) ∧
    ((∀ x : Fin 4, π₅ x = ![1, 0, 2, 3] x) ∧ π₅.descentCount = 1 ∧
      (∀ x : Fin 4, (π₅ * transposition (n := 4) 1) x = ![1, 2, 0, 3] x) ∧
      (π₅ * transposition (n := 4) 1).descentCount = 1) ∧
    ((∀ x : Fin 4, π₆ x = ![2, 1, 0, 3] x) ∧ π₆.descentCount = 2 ∧
      (∀ x : Fin 4, (π₆ * transposition (n := 4) 1) x = ![2, 0, 1, 3] x) ∧
      (π₆ * transposition (n := 4) 1).descentCount = 1) ∧
    ((∀ x : Fin 4, (transposition (n := 4) 1 * π₃) x = ![0, 1, 3, 2] x) ∧
      (transposition (n := 4) 1 * π₃).descentCount = 1 ∧
      transposition (n := 4) 1 * π₃ ≠ π₃ * transposition (n := 4) 1) := by
  simp only [transposition_eq_swap_castSucc_succ]
  decide

end MulSteps

end Papers.arxiv_2505_22828
