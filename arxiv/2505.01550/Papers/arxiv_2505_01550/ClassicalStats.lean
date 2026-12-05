module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moussa Ahmia, José L. Ramírez, Diego
   Villamizar, "Inversions in Colored Permutations, Derangements, and Involutions",
   arXiv:2505.01550, https://arxiv.org/abs/2505.01550, DOI:
   https://doi.org/10.1016/j.aam.2025.102999. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.MajorIndex
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import TauCeti.GroupTheory.Perm.Coxeter

import TauCeti.GroupTheory.Perm.Poincare

/-!
# Classical Permutation Statistics and MacMahon's Equidistribution Theorem

This module formalizes the classical permutation statistics from Section 1 of Ahmia, Ramírez, and
Villamizar (`arXiv:2505.01550`): inversion number `invCount`, major index `Equiv.Perm.majorIndex`,
Carlitz's major-index insertion recurrence, MacMahon's equidistribution theorem, and the classical
Mahonian numbers `classicalMahonian`.

## Main declarations

* `Papers.arxiv_2505_01550.invCount`: classical inversion count on `Equiv.Perm (Fin n)`.
* `Papers.arxiv_2505_01550.permInsertMaxEquiv`: maximum-value insertion equivalence.
* `Papers.arxiv_2505_01550.sum_pow_majorIndex_eq_sum_pow_invCount`: MacMahon's equidistribution.
* `Papers.arxiv_2505_01550.classicalMahonianFinset`, `classicalMahonian`: classical Mahonian
  sets and numbers `i(n, k)`, with generating function `sum_classicalMahonian_mul_pow`.
* `Papers.arxiv_2505_01550.perm2314`, `classicalMahonian_four_two`,
  `classicalMahonianFinset_four_two`: concrete Section 1 classical examples.

## Source correspondence

Section 1 of `main.tex` (`arXiv:2505.01550`), lines 110–130:
* `invCount`, `Equiv.Perm.majorIndex`, `sum_pow_majorIndex`, `sum_pow_invCount`,
  `sum_pow_majorIndex_eq_sum_pow_invCount` (`\eqref{MacMahon}`),
  `classicalMahonianFinset`, `classicalMahonian`, `card_filter_majorIndex_eq_classicalMahonian`,
  `sum_classicalMahonian_mul_pow`, `perm2314`, `majorIndex_perm2314`, `invCount_perm2314`,
  `classicalMahonian_four_two`, `classicalMahonianFinset_four_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_01550

open Equiv (Perm)

section ClassicalInversions

variable {n : ℕ}

/-- The inversion count $\mathrm{inv}(\sigma) = |\{(i, j) : i < j \text{ and } \sigma(j) <
\sigma(i)\}|$ of a permutation $\sigma \in \mathfrak{S}_n$. -/
def invCount (σ : Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card

theorem invCount_def (σ : Perm (Fin n)) :
    invCount σ =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card := by rfl

theorem invCount_eq_card_inversions (σ : Perm (Fin n)) :
    invCount σ = (Finset.univ.inversions σ).card := by rw [invCount_def, Finset.inversions_univ]

theorem invCount_eq_permCoxeterSystem_length (σ : Perm (Fin n)) :
    invCount σ = (TauCeti.permCoxeterSystem n).length σ := by
  rw [TauCeti.permCoxeterSystem_length_eq_card_inversion, invCount_def]

@[simp, grind =] theorem invCount_zero (σ : Perm (Fin 0)) : invCount σ = 0 := by
  simp [invCount_def]

@[simp, grind =] theorem invCount_one (σ : Perm (Fin 1)) : invCount σ = 0 := by
  rw [invCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨i, j⟩ - ⟨hij, _⟩; exact absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)

variable (n) in
@[simp, grind =] theorem invCount_perm_one : invCount (1 : Perm (Fin n)) = 0 := by
  rw [invCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨i, j⟩ - ⟨h1, h2⟩; exact lt_asymm h1 h2

/-- The order-reversing involution `Fin.revPerm` on `Fin n` has $\binom{n}{2}$ inversions. -/
theorem invCount_revPerm (n : ℕ) : invCount (Fin.revPerm : Perm (Fin n)) = n.choose 2 := by
  have hfilt : (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ Fin.revPerm p.2 < Fin.revPerm p.1) =
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 := by ext p; simp
  rw [invCount_def, hfilt, Fintype.card_product_filter_lt, Fintype.card_fin]

/-- Sharp upper bound on the inversion count: `invCount σ ≤ n.choose 2`. -/
theorem invCount_le_choose_two (σ : Perm (Fin n)) : invCount σ ≤ n.choose 2 := by
  have hsub : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1) ⊆
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 :=
    fun _ hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
  exact (Finset.card_le_card hsub).trans_eq
    (by rw [Fintype.card_product_filter_lt, Fintype.card_fin])

private lemma strictMono_perm_eq_one {σ : Perm (Fin n)} (hσ : StrictMono σ) : σ = 1 := by
  have hle : ∀ τ : Perm (Fin n), StrictMono τ → ∀ i : Fin n, i ≤ τ i := by
    intro τ hτ i; obtain ⟨k, hk⟩ := i
    induction k with
    | zero => exact Fin.le_def.mpr (Nat.zero_le _)
    | succ k ih =>
      have hk1 : k < n := Nat.lt_of_succ_lt hk
      have hlt : τ ⟨k, hk1⟩ < τ ⟨k + 1, hk⟩ := hτ (Fin.lt_def.mpr (Nat.lt_succ_self k))
      exact Fin.le_def.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk1) (Fin.lt_def.mp hlt)))
  have hinv : StrictMono σ.symm := fun i j hij ↦ by
    by_contra hji; exact hij.not_ge (by simpa using hσ.monotone (not_lt.mp hji))
  ext i; exact le_antisymm (by simpa using hσ.monotone (hle σ.symm hinv i)) (hle σ hσ i)

/-- A permutation of `Fin n` with `0` inversions is the identity `1`. -/
theorem eq_one_of_invCount_eq_zero {σ : Perm (Fin n)} (h : invCount σ = 0) : σ = 1 := by
  rw [invCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  refine strictMono_perm_eq_one fun i j hij ↦ ?_
  have hnot : ¬ σ j < σ i := fun hlt ↦ h (Finset.mem_univ (i, j)) ⟨hij, hlt⟩
  exact lt_of_le_of_ne (not_lt.mp hnot) fun heq ↦ hij.ne (σ.injective heq)

/-- A permutation of `Fin n` with $\binom{n}{2}$ inversions equals `Fin.revPerm`. -/
theorem eq_revPerm_of_invCount_eq_choose_two {σ : Perm (Fin n)} (h : invCount σ = n.choose 2) :
    σ = Fin.revPerm := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  let I : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1
  have hsub : I ⊆ S := fun _ hp ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
  have heq : I = S := Finset.eq_of_subset_of_card_le hsub
    (by rw [Fintype.card_product_filter_lt, Fintype.card_fin, ← h, invCount_def])
  have hmul : Fin.revPerm * σ = 1 := strictMono_perm_eq_one fun i j hij ↦ by
    have hmem : (i, j) ∈ I := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    simp [Fin.rev_lt_rev, (Finset.mem_filter.mp hmem).2.2]
  calc σ = Fin.revPerm * (Fin.revPerm * σ) := by rw [← mul_assoc]; ext i; simp
    _ = Fin.revPerm := by rw [hmul, mul_one]

/-- Insert `Fin.last n` at `p : Fin (n + 1)`, shifting values of `σ : Perm (Fin n)` via
`Fin.castSucc` across `p.succAbove`. -/
def permInsertMax (p : Fin (n + 1)) (σ : Perm (Fin n)) : Perm (Fin (n + 1)) where
  toFun := p.insertNth (Fin.last n) (Fin.castSucc ∘ σ)
  invFun := Fin.lastCases p (fun k ↦ p.succAbove (σ.symm k))
  left_inv x := Fin.succAboveCases p (by simp) (fun j ↦ by simp) x
  right_inv y := Fin.lastCases (by simp) (fun k ↦ by simp) y

@[simp, grind =] theorem permInsertMax_apply_self (p : Fin (n + 1)) (σ : Perm (Fin n)) :
    permInsertMax p σ p = Fin.last n :=
  Fin.insertNth_apply_same (α := fun _ ↦ Fin (n + 1)) p (Fin.last n) (Fin.castSucc ∘ σ)

@[simp, grind =] theorem permInsertMax_apply_succAbove (p : Fin (n + 1)) (σ : Perm (Fin n))
    (j : Fin n) : permInsertMax p σ (p.succAbove j) = (σ j).castSucc :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin (n + 1)) p (Fin.last n) (Fin.castSucc ∘ σ) j

@[simp, grind =] theorem permInsertMax_symm_last (p : Fin (n + 1)) (σ : Perm (Fin n)) :
    (permInsertMax p σ).symm (Fin.last n) = p := by simp [permInsertMax]

@[simp, grind =] theorem permInsertMax_symm_castSucc (p : Fin (n + 1)) (σ : Perm (Fin n))
    (k : Fin n) : (permInsertMax p σ).symm k.castSucc = p.succAbove (σ.symm k) := by
  simp [permInsertMax]

/-- Equivalence decomposing `Perm (Fin (n + 1))` by the position `p` of `Fin.last n` and the
remaining permutation on `Fin n`. -/
def permInsertMaxEquiv (n : ℕ) : Perm (Fin (n + 1)) ≃ Fin (n + 1) × Perm (Fin n) where
  toFun τ := (τ.symm (Fin.last n), Equiv.removeNone
    ((finSuccEquiv' (τ.symm (Fin.last n))).symm.trans (τ.trans finSuccEquivLast)))
  invFun p := permInsertMax p.1 p.2
  left_inv τ := by
    let p := τ.symm (Fin.last n)
    let e := (finSuccEquiv' p).symm.trans (τ.trans finSuccEquivLast)
    exact Perm.ext fun x ↦ by
      induction x using Fin.succAboveCases p with
      | x => simp [p]
      | p j =>
        have hy : τ (p.succAbove j) ≠ Fin.last n := fun heq ↦
          Fin.succAbove_ne p j (τ.injective (heq.trans (τ.apply_symm_apply _).symm))
        obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr hy
        have he : e (some j) = some k := by simp [e, ← hk]
        have hrem := congrArg finSuccEquivLast.symm ((Equiv.removeNone_some e ⟨k, he⟩).trans he)
        simp_rw [finSuccEquivLast_symm_some] at hrem
        exact (permInsertMax_apply_succAbove p (Equiv.removeNone e) j).trans (hrem.trans hk)
  right_inv q := by
    rcases q with ⟨p, σ⟩; dsimp only; refine Prod.ext (permInsertMax_symm_last p σ) ?_
    have heq : (finSuccEquiv' ((permInsertMax p σ).symm (Fin.last n))).symm.trans
        ((permInsertMax p σ).trans finSuccEquivLast) = σ.optionCongr := by
      ext x; cases x <;> simp
    rw [heq, Equiv.removeNone_optionCongr]

theorem permInsertMaxEquiv_apply (τ : Perm (Fin (n + 1))) :
    permInsertMaxEquiv n τ = (τ.symm (Fin.last n), Equiv.removeNone
      ((finSuccEquiv' (τ.symm (Fin.last n))).symm.trans (τ.trans finSuccEquivLast))) := by rfl

@[simp, grind =] theorem permInsertMaxEquiv_symm_apply (p : Fin (n + 1)) (σ : Perm (Fin n)) :
    (permInsertMaxEquiv n).symm (p, σ) = permInsertMax p σ := by rfl

@[simp, grind =] theorem permInsertMaxEquiv_apply_fst (τ : Perm (Fin (n + 1))) :
    (permInsertMaxEquiv n τ).1 = τ.symm (Fin.last n) := by rfl

@[simp] theorem permInsertMaxEquiv_apply_snd_castSucc (τ : Perm (Fin (n + 1))) (j : Fin n) :
    ((permInsertMaxEquiv n τ).2 j).castSucc = τ ((τ.symm (Fin.last n)).succAbove j) := by
  have h := congrArg (fun ρ : Perm (Fin (n + 1)) ↦ ρ ((τ.symm (Fin.last n)).succAbove j))
    ((permInsertMaxEquiv n).symm_apply_apply τ)
  rwa [permInsertMaxEquiv_symm_apply, permInsertMaxEquiv_apply_fst,
    permInsertMax_apply_succAbove] at h

/-- Inserting `Fin.last n` at position `p` adds `n - p` inversions. -/
theorem invCount_permInsertMax (p : Fin (n + 1)) (σ : Perm (Fin n)) :
    invCount (permInsertMax p σ) = invCount σ + (n - p.val) := by
  have hcard : ∀ {m : ℕ} (τ : Perm (Fin m)),
      invCount τ = ∑ x : Fin m, ∑ y : Fin m, if x < y ∧ τ y < τ x then 1 else 0 := fun τ ↦ by
    rw [invCount_def, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  rw [hcard (permInsertMax p σ), Fin.sum_univ_succAbove _ p]
  simp_rw [Fin.sum_univ_succAbove _ p]
  have h1 : (if p < p ∧ permInsertMax p σ p < permInsertMax p σ p then 1 else 0) +
      ∑ j : Fin n, (if p < p.succAbove j ∧
        permInsertMax p σ (p.succAbove j) < permInsertMax p σ p then 1 else 0) =
      n - p.val := by
    simp only [lt_self_iff_false, false_and, ↓reduceIte, zero_add, permInsertMax_apply_succAbove,
      permInsertMax_apply_self, Fin.castSucc_lt_last, and_true, Fin.lt_succAbove_iff_le_castSucc,
      Finset.sum_boole, Nat.cast_id]
    have hcomp : (Finset.univ.filter fun j : Fin n ↦ p ≤ j.castSucc) =
        (Finset.univ.filter fun j : Fin n ↦ j.castSucc < p)ᶜ := by ext j; simp
    have hlt : (Finset.univ.filter fun j : Fin n ↦ j.castSucc < p).card = p.val := by
      simp only [Fin.lt_def, Fin.val_castSucc]
      rw [Fin.card_filter_val_lt, Nat.min_eq_right (Nat.le_of_lt_succ p.isLt)]
    rw [hcomp, Finset.card_compl, Fintype.card_fin, hlt]
  have h2 : ∑ i : Fin n, ((if p.succAbove i < p ∧
        permInsertMax p σ p < permInsertMax p σ (p.succAbove i) then 1 else 0) +
      ∑ j : Fin n, (if p.succAbove i < p.succAbove j ∧
        permInsertMax p σ (p.succAbove j) < permInsertMax p σ (p.succAbove i) then 1 else 0)) =
      invCount σ := by
    rw [hcard σ]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [not_lt_of_ge (Fin.le_last _), Fin.succAbove_lt_succAbove_iff]
  rw [h1, h2, add_comm]

theorem invCount_permInsertMaxEquiv_symm (p : Fin (n + 1)) (σ : Perm (Fin n)) :
    invCount ((permInsertMaxEquiv n).symm (p, σ)) = invCount σ + (n - p.val) :=
  invCount_permInsertMax p σ

end ClassicalInversions

section MacMahon

private def descIdx {m : ℕ} (σ : Perm (Fin (m + 1))) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ σ i.succ < σ i.castSucc

private def ascIdx {m : ℕ} (σ : Perm (Fin (m + 1))) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ σ i.castSucc < σ i.succ

private def carlitzStep {m : ℕ} (σ : Perm (Fin (m + 1))) (p : Fin (m + 2)) : ℕ :=
  Fin.lastCases 0 (Fin.cases (σ.descentCount + 1) fun k : Fin m ↦
    if σ k.succ < σ k.castSucc then ((descIdx σ).filter fun i ↦ k ≤ i).card
    else σ.descentCount + 2 + ((ascIdx σ).filter fun i ↦ i < k).card) p

private lemma carlitzStep_last {m : ℕ} (σ : Perm (Fin (m + 1))) :
    carlitzStep σ (Fin.last (m + 1)) = 0 := by simp [carlitzStep]

private lemma carlitzStep_zero {m : ℕ} (σ : Perm (Fin (m + 1))) :
    carlitzStep σ 0 = σ.descentCount + 1 := by
  rw [carlitzStep, ← Fin.castSucc_zero (n := m + 1), Fin.lastCases_castSucc, Fin.cases_zero]

private lemma carlitzStep_succ_castSucc {m : ℕ} (σ : Perm (Fin (m + 1))) (k : Fin m) :
    carlitzStep σ k.succ.castSucc = if σ k.succ < σ k.castSucc then
      ((descIdx σ).filter fun i ↦ k ≤ i).card
    else σ.descentCount + 2 + ((ascIdx σ).filter fun i ↦ i < k).card := by
  rw [carlitzStep, Fin.lastCases_castSucc, Fin.cases_succ]

private lemma permInsertMax_succ_lt_castSucc_succAbove {m : ℕ} (k i : Fin m)
    (σ : Perm (Fin (m + 1))) :
    (permInsertMax k.succ.castSucc σ (k.succ.succAbove i).succ <
      permInsertMax k.succ.castSucc σ (k.succ.succAbove i).castSucc) ↔
      (i ≠ k ∧ σ i.succ < σ i.castSucc) := by
  rcases lt_trichotomy i k with hik | rfl | hki
  · have hsa := Fin.succAbove_of_castSucc_lt k.succ i (Fin.castSucc_lt_succ_iff.mpr hik.le)
    have h1 : (k.succ.succAbove i).castSucc = k.succ.castSucc.succAbove i.castSucc := by
      rw [hsa, Fin.castSucc_succAbove_castSucc, ← hsa]
    have h2 : (k.succ.succAbove i).succ = k.succ.castSucc.succAbove i.succ := by
      rw [hsa, Fin.succ_castSucc]; exact (Fin.succAbove_of_castSucc_lt k.succ.castSucc i.succ
        (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr hik))).symm
    rw [h1, h2, permInsertMax_apply_succAbove, permInsertMax_apply_succAbove,
      Fin.castSucc_lt_castSucc_iff]
    simp [hik.ne]
  · have hsa := Fin.succAbove_of_castSucc_lt i.succ i Fin.castSucc_lt_succ
    have h1 : (i.succ.succAbove i).castSucc = i.succ.castSucc.succAbove i.castSucc := by
      rw [hsa, Fin.castSucc_succAbove_castSucc, ← hsa]
    rw [h1, hsa, Fin.succ_castSucc, permInsertMax_apply_self, permInsertMax_apply_succAbove]
    simp [not_lt_of_ge (Fin.le_last _)]
  · have hsa := Fin.succAbove_of_le_castSucc k.succ i (Fin.succ_le_castSucc_iff.mpr hki)
    have h1 : (k.succ.succAbove i).castSucc = k.succ.castSucc.succAbove i.castSucc := by
      rw [hsa, Fin.castSucc_succAbove_castSucc, ← hsa]
    have h2 : (k.succ.succAbove i).succ = k.succ.castSucc.succAbove i.succ := by
      rw [hsa]; exact (Fin.succAbove_of_le_castSucc k.succ.castSucc i.succ
        (Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_succ_iff.mpr hki.le))).symm
    rw [h1, h2, permInsertMax_apply_succAbove, permInsertMax_apply_succAbove,
      Fin.castSucc_lt_castSucc_iff]
    simp [hki.ne']

private lemma majorIndex_permInsertMax_last {m : ℕ} (σ : Perm (Fin (m + 1))) :
    (permInsertMax (Fin.last (m + 1)) σ).majorIndex = σ.majorIndex := by
  rw [Equiv.Perm.majorIndex_succ_eq_sum_filter, Equiv.Perm.majorIndex_succ_eq_sum_filter,
    Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
  have hlast : (if permInsertMax (Fin.last (m + 1)) σ (Fin.last m).succ <
      permInsertMax (Fin.last (m + 1)) σ (Fin.last m).castSucc then
      ((Fin.last m : Fin (m + 1)) : ℕ) + 1 else 0) = 0 := by
    simp [Fin.succ_last, not_lt_of_ge (Fin.le_last _)]
  rw [hlast, add_zero]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (Fin.last (m + 1)).succAbove i.castSucc = i.castSucc.castSucc := by simp
  have h2 : (Fin.last (m + 1)).succAbove i.succ = i.castSucc.succ := by simp [Fin.castSucc_succ]
  rw [← h1, ← h2, permInsertMax_apply_succAbove, permInsertMax_apply_succAbove]; simp

private lemma majorIndex_permInsertMax_zero {m : ℕ} (σ : Perm (Fin (m + 1))) :
    (permInsertMax 0 σ).majorIndex = σ.majorIndex + σ.descentCount + 1 := by
  rw [Equiv.Perm.majorIndex_succ_eq_sum_filter, Equiv.Perm.majorIndex_succ_eq_sum_filter,
    Equiv.Perm.descentCount_succ_eq_card_filter, Finset.sum_filter, Finset.sum_filter,
    Fin.sum_univ_succ, Finset.card_filter]
  have h0 : (if permInsertMax 0 σ (0 : Fin (m + 1)).succ <
      permInsertMax 0 σ (0 : Fin (m + 1)).castSucc
      then ((0 : Fin (m + 1)) : ℕ) + 1 else 0) = 1 := by
    have hs : (0 : Fin (m + 1)).succ = (0 : Fin (m + 2)).succAbove 0 := rfl
    rw [Fin.castSucc_zero, hs, permInsertMax_apply_self, permInsertMax_apply_succAbove]
    simp [Fin.castSucc_lt_last]
  have hsum : ∑ i : Fin m,
      (if permInsertMax 0 σ i.succ.succ < permInsertMax 0 σ i.succ.castSucc
        then (i.succ : ℕ) + 1 else 0) =
      (∑ i : Fin m, if σ i.succ < σ i.castSucc then (i : ℕ) + 1 else 0) +
        ∑ i : Fin m, if σ i.succ < σ i.castSucc then 1 else 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : i.succ.castSucc = (0 : Fin (m + 2)).succAbove i.castSucc := rfl
    have h2 : i.succ.succ = (0 : Fin (m + 2)).succAbove i.succ := rfl
    rw [h1, h2, permInsertMax_apply_succAbove, permInsertMax_apply_succAbove]
    simp only [Fin.castSucc_lt_castSucc_iff, Fin.val_succ]; split_ifs <;> omega
  rw [h0, hsum]; omega

private lemma majorIndex_permInsertMax_succ_castSucc {m : ℕ} (k : Fin m)
    (σ : Perm (Fin (m + 1))) :
    (permInsertMax k.succ.castSucc σ).majorIndex =
      σ.majorIndex + carlitzStep σ k.succ.castSucc := by
  have hmaj_eq : σ.majorIndex = ∑ i : Fin m, if i ∈ descIdx σ then (i : ℕ) + 1 else 0 := by
    rw [Equiv.Perm.majorIndex_succ_eq_sum_filter, Finset.sum_filter]; simp [descIdx]
  have hmaj : (permInsertMax k.succ.castSucc σ).majorIndex = (k.val + 2) + ∑ i : Fin m,
      if i = k then 0 else if i ∈ descIdx σ then (i : ℕ) + 1 + (if k < i then 1 else 0) else 0 := by
    rw [Equiv.Perm.majorIndex_succ_eq_sum_filter, Finset.sum_filter,
      Fin.sum_univ_succAbove _ k.succ]
    have hmid : (if permInsertMax k.succ.castSucc σ k.succ.succ <
        permInsertMax k.succ.castSucc σ k.succ.castSucc then (k.succ : ℕ) + 1 else 0) =
        k.val + 2 := by
      have hsa := Fin.succAbove_of_le_castSucc k.succ.castSucc k.succ le_rfl
      rw [← hsa, permInsertMax_apply_self, permInsertMax_apply_succAbove,
        ite_eq_left (Fin.castSucc_lt_last _)]; simp
    rw [hmid]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [permInsertMax_succ_lt_castSucc_succAbove, descIdx, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hik : i = k
    · simp [hik]
    · have hval : (k.succ.succAbove i : ℕ) + 1 = (i : ℕ) + 1 + (if k < i then 1 else 0) := by
        rcases lt_or_gt_of_ne hik with hlt | hgt
        · rw [Fin.succAbove_of_castSucc_lt k.succ i (Fin.castSucc_lt_succ_iff.mpr hlt.le),
            ite_eq_right hlt.not_gt]; simp
        · rw [Fin.succAbove_of_le_castSucc k.succ i (Fin.succ_le_castSucc_iff.mpr hgt),
            ite_eq_left hgt]; simp
      simp [hik, hval]
  have hsplit_sum : ∑ i : Fin m, (if i = k then 0
      else if i ∈ descIdx σ then (i : ℕ) + 1 + (if k < i then 1 else 0) else 0) =
      (∑ i : Fin m, if i = k then 0 else if i ∈ descIdx σ then (i : ℕ) + 1 else 0) +
        ((descIdx σ).filter fun i ↦ k < i).card := by
    have hcard_gt : ((descIdx σ).filter fun i ↦ k < i).card =
        ∑ i : Fin m, if i ∈ descIdx σ then (if k < i then 1 else 0) else 0 := by
      rw [Finset.card_filter]; symm
      rw [Finset.sum_ite_mem Finset.univ (descIdx σ), Finset.univ_inter]
    rw [hcard_gt, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp
    · by_cases hiD : i ∈ descIdx σ <;> by_cases hki : k < i <;> simp [hik, hiD, hki]
  rw [hmaj, carlitzStep_succ_castSucc, hsplit_sum]
  by_cases hk : σ k.succ < σ k.castSucc
  · have hkD : k ∈ descIdx σ := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    have hsum_d : σ.majorIndex = (k.val + 1) +
        ∑ i : Fin m, if i = k then 0 else if i ∈ descIdx σ then (i : ℕ) + 1 else 0 := by
      have her : (Finset.univ : Finset (Fin m)).erase k = Finset.univ.filter (· ≠ k) := by
        ext; simp
      rw [hmaj_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), ite_eq_left hkD, her,
        Finset.sum_filter]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ by by_cases hik : i = k <;> simp [hik]
    have hcard_le : ((descIdx σ).filter fun i ↦ k ≤ i).card =
        1 + ((descIdx σ).filter fun i ↦ k < i).card := by
      have heq : ((descIdx σ).filter fun i ↦ k ≤ i) =
          insert k ((descIdx σ).filter fun i ↦ k < i) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_insert]
        refine ⟨fun ⟨hD, hle⟩ ↦ (eq_or_lt_of_le hle).imp Eq.symm (fun h ↦ ⟨hD, h⟩), ?_⟩
        rintro (rfl | ⟨hD, hlt⟩)
        · exact ⟨hkD, le_rfl⟩
        · exact ⟨hD, hlt.le⟩
      rw [heq, Finset.card_insert_of_notMem (by simp), add_comm]
    rw [ite_eq_left hk, hsum_d, hcard_le]; omega
  · have hkD : k ∉ descIdx σ := fun h ↦ hk (Finset.mem_filter.mp h).2
    have hsum_d : σ.majorIndex =
        ∑ i : Fin m, if i = k then 0 else if i ∈ descIdx σ then (i : ℕ) + 1 else 0 := by
      rw [hmaj_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hik : i = k
      · subst hik; simp [hkD]
      · simp [hik]
    have hdisj : Disjoint (descIdx σ) (ascIdx σ) := Finset.disjoint_left.mpr fun i hD hA ↦
      lt_asymm (Finset.mem_filter.mp hD).2 (Finset.mem_filter.mp hA).2
    have hlt_k : k.val =
        ((descIdx σ).filter fun i ↦ i < k).card + ((ascIdx σ).filter fun i ↦ i < k).card := by
      have hcard_lt : (Finset.univ.filter fun i : Fin m ↦ i < k).card = k.val := by
        simp only [Fin.lt_def]; rw [Fin.card_filter_val_lt, Nat.min_eq_right k.isLt.le]
      rw [← hcard_lt, ← Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hi
        rcases (σ.injective.ne (Fin.castSucc_lt_succ (i := i)).ne).lt_or_gt with h | h
        · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩, hi⟩
        · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩, hi⟩
      · rintro (⟨_, hi⟩ | ⟨_, hi⟩) <;> exact hi
    have hD_split : (descIdx σ).card =
        ((descIdx σ).filter fun i ↦ i < k).card + ((descIdx σ).filter fun i ↦ k < i).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i h1 h2 ↦
        lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)]
      congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hD ↦ (lt_trichotomy i k).elim (fun h ↦ Or.inl ⟨hD, h⟩)
        (fun h ↦ h.elim (fun heq ↦ absurd (heq ▸ hD) hkD) (fun h ↦ Or.inr ⟨hD, h⟩)),
        by rintro (⟨hD, _⟩ | ⟨hD, _⟩) <;> exact hD⟩
    have hdes : σ.descentCount = (descIdx σ).card := Equiv.Perm.descentCount_succ_eq_card_filter σ
    rw [ite_eq_right hk, ← hsum_d, hdes, hD_split, hlt_k]; omega

private lemma majorIndex_permInsertMax_eq {m : ℕ} (p : Fin (m + 2)) (σ : Perm (Fin (m + 1))) :
    (permInsertMax p σ).majorIndex = σ.majorIndex + carlitzStep σ p := by
  refine Fin.lastCases ?_ (Fin.cases ?_ (fun k ↦ ?_)) p
  · rw [carlitzStep_last, add_zero]; exact majorIndex_permInsertMax_last σ
  · rw [Fin.castSucc_zero, carlitzStep_zero, majorIndex_permInsertMax_zero, add_assoc]
  · exact majorIndex_permInsertMax_succ_castSucc k σ

private lemma carlitzStep_lt {m : ℕ} (σ : Perm (Fin (m + 1))) (p : Fin (m + 2)) :
    carlitzStep σ p < m + 2 := by
  have hD : σ.descentCount = (descIdx σ).card := Equiv.Perm.descentCount_succ_eq_card_filter σ
  have hA : σ.ascentCount = (ascIdx σ).card := Equiv.Perm.ascentCount_succ_eq_card_filter σ
  have hsum := Equiv.Perm.descentCount_add_ascentCount σ; rw [Nat.add_sub_cancel] at hsum
  refine Fin.lastCases ?_ (Fin.cases ?_ (fun k ↦ ?_)) p
  · rw [carlitzStep_last]; omega
  · rw [Fin.castSucc_zero, carlitzStep_zero]; omega
  · rw [carlitzStep_succ_castSucc]; split_ifs with hk
    · have hle : ((descIdx σ).filter fun i ↦ k ≤ i).card ≤ σ.descentCount :=
        hD ▸ Finset.card_le_card (Finset.filter_subset _ _)
      omega
    · have hkA : k ∈ ascIdx σ := Finset.mem_filter.mpr ⟨Finset.mem_univ k,
        lt_of_le_of_ne (not_lt.mp hk) fun heq ↦ Fin.castSucc_lt_succ.ne (σ.injective heq)⟩
      have hlt : ((ascIdx σ).filter fun i ↦ i < k).card < (ascIdx σ).card := Finset.card_lt_card
        ⟨Finset.filter_subset _ _, fun hsub ↦ lt_irrefl k (Finset.mem_filter.mp (hsub hkA)).2⟩
      omega

private lemma card_filter_ge_inj {m : ℕ} (S : Finset (Fin m)) {k₁ k₂ : Fin m}
    (h1 : k₁ ∈ S) (h2 : k₂ ∈ S)
    (heq : (S.filter fun i ↦ k₁ ≤ i).card = (S.filter fun i ↦ k₂ ≤ i).card) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hsub : S.filter (fun i ↦ k₂ ≤ i) ⊂ S.filter (fun i ↦ k₁ ≤ i) :=
      ⟨fun _ hi ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
          le_trans hlt.le (Finset.mem_filter.mp hi).2⟩,
        fun hsub ↦ absurd (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨h1, le_rfl⟩))).2
          (not_le_of_gt hlt)⟩
    exact absurd heq (Finset.card_lt_card hsub).ne'
  · rfl
  · have hsub : S.filter (fun i ↦ k₁ ≤ i) ⊂ S.filter (fun i ↦ k₂ ≤ i) :=
      ⟨fun _ hi ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
          le_trans hgt.le (Finset.mem_filter.mp hi).2⟩,
        fun hsub ↦ absurd (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨h2, le_rfl⟩))).2
          (not_le_of_gt hgt)⟩
    exact absurd heq (Finset.card_lt_card hsub).ne

private lemma card_filter_lt_inj {m : ℕ} (S : Finset (Fin m)) {k₁ k₂ : Fin m}
    (h1 : k₁ ∈ S) (h2 : k₂ ∈ S)
    (heq : (S.filter fun i ↦ i < k₁).card = (S.filter fun i ↦ i < k₂).card) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hsub : S.filter (fun i ↦ i < k₁) ⊂ S.filter (fun i ↦ i < k₂) :=
      ⟨fun _ hi ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
          lt_trans (Finset.mem_filter.mp hi).2 hlt⟩,
        fun hsub ↦ absurd (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨h1, hlt⟩))).2
          (lt_irrefl _)⟩
    exact absurd heq (Finset.card_lt_card hsub).ne
  · rfl
  · have hsub : S.filter (fun i ↦ i < k₂) ⊂ S.filter (fun i ↦ i < k₁) :=
      ⟨fun _ hi ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
          lt_trans (Finset.mem_filter.mp hi).2 hgt⟩,
        fun hsub ↦ absurd (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨h2, hgt⟩))).2
          (lt_irrefl _)⟩
    exact absurd heq (Finset.card_lt_card hsub).ne'

private lemma carlitzStep_inj {m : ℕ} (σ : Perm (Fin (m + 1))) :
    Function.Injective (carlitzStep σ) := by
  have hD : σ.descentCount = (descIdx σ).card := Equiv.Perm.descentCount_succ_eq_card_filter σ
  have memD : ∀ k, σ k.succ < σ k.castSucc → k ∈ descIdx σ := fun k hk ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
  have memA : ∀ k, ¬ σ k.succ < σ k.castSucc → k ∈ ascIdx σ := fun k hk ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ k,
      lt_of_le_of_ne (not_lt.mp hk) fun he ↦ Fin.castSucc_lt_succ.ne (σ.injective he)⟩
  have hband : ∀ p : Fin (m + 2),
      (p = Fin.last (m + 1) ∧ carlitzStep σ p = 0) ∨
      (p = 0 ∧ carlitzStep σ p = σ.descentCount + 1) ∨
      (∃ k : Fin m, p = k.succ.castSucc ∧ σ k.succ < σ k.castSucc ∧
        carlitzStep σ p = ((descIdx σ).filter fun i ↦ k ≤ i).card ∧
        1 ≤ carlitzStep σ p ∧ carlitzStep σ p ≤ σ.descentCount) ∨
      (∃ k : Fin m, p = k.succ.castSucc ∧ ¬ σ k.succ < σ k.castSucc ∧
        carlitzStep σ p = σ.descentCount + 2 + ((ascIdx σ).filter fun i ↦ i < k).card ∧
        σ.descentCount + 2 ≤ carlitzStep σ p) := by
    refine Fin.lastCases (Or.inl ⟨rfl, carlitzStep_last σ⟩)
      (Fin.cases (Or.inr (Or.inl ⟨Fin.castSucc_zero, by
        rw [Fin.castSucc_zero]; exact carlitzStep_zero σ⟩)) fun k ↦ ?_)
    by_cases hk : σ k.succ < σ k.castSucc
    · have h1 : 1 ≤ ((descIdx σ).filter fun i ↦ k ≤ i).card :=
        Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨memD k hk, le_rfl⟩⟩
      have h2 : ((descIdx σ).filter fun i ↦ k ≤ i).card ≤ σ.descentCount :=
        hD ▸ Finset.card_le_card (Finset.filter_subset _ _)
      have hc : carlitzStep σ k.succ.castSucc = ((descIdx σ).filter fun i ↦ k ≤ i).card := by
        rw [carlitzStep_succ_castSucc, ite_eq_left hk]
      exact Or.inr (Or.inr (Or.inl ⟨k, rfl, hk, hc, hc ▸ h1, hc ▸ h2⟩))
    · have hc : carlitzStep σ k.succ.castSucc =
          σ.descentCount + 2 + ((ascIdx σ).filter fun i ↦ i < k).card := by
        rw [carlitzStep_succ_castSucc, ite_eq_right hk]
      exact Or.inr (Or.inr (Or.inr ⟨k, rfl, hk, hc, by omega⟩))
  intro p₁ p₂ hp
  rcases hband p₁ with ⟨rfl, hp1⟩ | ⟨rfl, hp1⟩ | ⟨k₁, rfl, hk1, hp1, _⟩ | ⟨k₁, rfl, hk1, hp1, _⟩ <;>
    rcases hband p₂ with ⟨rfl, hp2⟩ | ⟨rfl, hp2⟩ | ⟨k₂, rfl, hk2, hp2, _⟩ | ⟨k₂, rfl, hk2, hp2, _⟩
  all_goals try rfl
  all_goals try omega
  · congr 2; exact card_filter_ge_inj _ (memD _ hk1) (memD _ hk2) (by omega)
  · congr 2; exact card_filter_lt_inj _ (memA _ hk1) (memA _ hk2) (by omega)

/-- Major-index $q$-generating polynomial identity over any commutative semiring `R`. -/
theorem sum_pow_majorIndex {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    (∑ σ : Perm (Fin n), q ^ σ.majorIndex) = ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt q i := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have huniv : (Finset.univ : Finset (Perm (Fin 1))) = {1} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun _ _ ↦ Subsingleton.elim _ _⟩
    rw [huniv, Finset.sum_singleton]; simp
  | more m _ ih =>
    rw [← (permInsertMaxEquiv (m + 1)).symm.sum_comp
        (fun σ : Perm (Fin (m + 2)) ↦ q ^ σ.majorIndex),
      Fintype.sum_prod_type_right]
    have hinner : ∀ σ : Perm (Fin (m + 1)),
        (∑ p : Fin (m + 2), q ^ ((permInsertMaxEquiv (m + 1)).symm (p, σ)).majorIndex) =
          q ^ σ.majorIndex * QAnalogue.qInt q (m + 2) := by
      intro σ
      let f : Fin (m + 2) → Fin (m + 2) := fun p ↦ ⟨carlitzStep σ p, carlitzStep_lt σ p⟩
      have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨fun _ _ hab ↦ carlitzStep_inj σ (congrArg Fin.val hab), rfl⟩
      simp_rw [permInsertMaxEquiv_symm_apply, majorIndex_permInsertMax_eq, pow_add,
        ← Finset.mul_sum]
      congr 1
      have hsum : (∑ p : Fin (m + 2), q ^ carlitzStep σ p) =
          ∑ p : Fin (m + 2), q ^ (f p).val := rfl
      rw [hsum, hf_bij.sum_comp (fun j : Fin (m + 2) ↦ q ^ j.val), Fin.sum_univ_eq_sum_range,
        QAnalogue.qInt_def]
    simp_rw [hinner, ← Finset.sum_mul, ih, Finset.prod_Icc_succ_top (Nat.succ_pos (m + 1))]

/-- Inversion-count $q$-generating polynomial identity over any commutative semiring `R`. -/
theorem sum_pow_invCount {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    (∑ σ : Perm (Fin n), q ^ invCount σ) = ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt q i := by
  simp_rw [invCount_eq_permCoxeterSystem_length, TauCeti.sum_pow_permCoxeterSystem_length,
    QAnalogue.qInt_def]

/-- **MacMahon's equidistribution theorem** ($q$-generating function form). -/
theorem sum_pow_majorIndex_eq_sum_pow_invCount {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    (∑ σ : Perm (Fin n), q ^ σ.majorIndex) = ∑ σ : Perm (Fin n), q ^ invCount σ := by
  rw [sum_pow_majorIndex, sum_pow_invCount]

/-- The finset $\mathcal{I}(n, k)$ of permutations of `Fin n` with `k` inversions. -/
def classicalMahonianFinset (n k : ℕ) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun σ : Perm (Fin n) ↦ invCount σ = k

theorem classicalMahonianFinset_def (n k : ℕ) :
    classicalMahonianFinset n k =
      Finset.univ.filter fun σ : Perm (Fin n) ↦ invCount σ = k := by rfl

@[simp, grind =] theorem mem_classicalMahonianFinset_iff (n k : ℕ) (σ : Perm (Fin n)) :
    σ ∈ classicalMahonianFinset n k ↔ invCount σ = k := by simp [classicalMahonianFinset_def]

/-- The classical Mahonian number $i(n, k) = |\mathcal{I}(n, k)|$. -/
def classicalMahonian (n k : ℕ) : ℕ := (classicalMahonianFinset n k).card

theorem classicalMahonian_def (n k : ℕ) :
    classicalMahonian n k = (classicalMahonianFinset n k).card := by rfl

/-- Equidistribution of `Equiv.Perm.majorIndex` and `invCount` in cardinality form. -/
theorem card_filter_majorIndex_eq_classicalMahonian (n k : ℕ) :
    (Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.majorIndex = k).card =
      classicalMahonian n k := by
  have h := congrArg (fun p : Polynomial ℕ ↦ p.coeff k)
    (sum_pow_majorIndex_eq_sum_pow_invCount (Polynomial.X : Polynomial ℕ) n)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow] at h
  simp_rw [@eq_comm ℕ k] at h
  simpa only [Finset.card_filter, classicalMahonian_def, classicalMahonianFinset_def] using h

/-- Generating function for the classical Mahonian numbers over any commutative semiring `R`. -/
theorem sum_classicalMahonian_mul_pow {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    (∑ k ∈ Finset.range (n.choose 2 + 1), (classicalMahonian n k : R) * q ^ k) =
      ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt q i := by
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Perm (Fin n))),
      invCount σ ∈ Finset.range (n.choose 2 + 1) := fun σ _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (invCount_le_choose_two σ))
  rw [← sum_pow_invCount q n, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ q ^ k) (fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]),
    Finset.sum_const, nsmul_eq_mul, classicalMahonian_def, classicalMahonianFinset_def]

/-- Vanishing of $i(n, k)$ above $\binom{n}{2}$. -/
theorem classicalMahonian_eq_zero_of_lt {n k : ℕ} (hk : n.choose 2 < k) :
    classicalMahonian n k = 0 := by
  rw [classicalMahonian_def, classicalMahonianFinset_def, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro σ _ hinv; have := invCount_le_choose_two σ; omega

/-- The classical Mahonian number $i(n, k)$ equals the $X^k$-coefficient of
$\prod_{i=1}^n [i]_X$. -/
theorem classicalMahonian_eq_coeff (n k : ℕ) :
    classicalMahonian n k =
      (∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt (Polynomial.X : Polynomial ℕ) i).coeff k := by
  rw [← sum_classicalMahonian_mul_pow (Polynomial.X : Polynomial ℕ) n, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow]
  by_cases hk : k < n.choose 2 + 1
  · simp [hk]
  · rw [Finset.sum_eq_zero, classicalMahonian_eq_zero_of_lt (by omega)]
    intro j hj; have hj_lt := Finset.mem_range.mp hj
    rw [ite_eq_right (fun he ↦ by omega), mul_zero]

end MacMahon

section ClassicalExamples

private lemma coeff_two_mul_step {p q : Polynomial ℕ} (hp0 : p.coeff 0 = 1) (hq0 : q.coeff 0 = 1) :
    (p * q).coeff 0 = 1 ∧ (p * q).coeff 1 = p.coeff 1 + q.coeff 1 ∧
      (p * q).coeff 2 = p.coeff 2 + p.coeff 1 * q.coeff 1 + q.coeff 2 := by
  refine ⟨by simp [hp0, hq0], by rw [Polynomial.mul_coeff_one, hp0, hq0]; ring, ?_⟩
  have ha : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := rfl
  rw [Polynomial.coeff_mul, ha, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    hp0, hq0]
  ring

/-- The permutation `2314` of `Fin 4` (`[1, 2, 0, 3]` in 0-indexed one-line notation). -/
@[expose] def perm2314 : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2

theorem majorIndex_perm2314 : perm2314.majorIndex = 2 := by
  rw [Equiv.Perm.majorIndex_succ_eq_sum_filter]; decide

theorem invCount_perm2314 : invCount perm2314 = 2 := by rw [invCount_def]; decide

/-- The classical Mahonian number $i(4, 2) = 5$. -/
theorem classicalMahonian_four_two : classicalMahonian 4 2 = 5 := by
  rw [classicalMahonian_eq_coeff]
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := rfl
  rw [hIcc, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton, QAnalogue.qInt_one_right, one_mul]
  let p1 : Polynomial ℕ := 1 + Polynomial.X
  let p2 : Polynomial ℕ := 1 + Polynomial.X + Polynomial.X ^ 2
  let p3 : Polynomial ℕ := 1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3
  have hq2 : QAnalogue.qInt (Polynomial.X : Polynomial ℕ) 2 = p1 := by
    simp [p1, QAnalogue.qInt_def, Finset.sum_range_succ]
  have hq3 : QAnalogue.qInt (Polynomial.X : Polynomial ℕ) 3 = p2 := by
    simp [p2, QAnalogue.qInt_def, Finset.sum_range_succ, add_assoc]
  have hq4 : QAnalogue.qInt (Polynomial.X : Polynomial ℕ) 4 = p3 := by
    simp [p3, QAnalogue.qInt_def, Finset.sum_range_succ, add_assoc]
  have hp1 : p1.coeff 0 = 1 ∧ p1.coeff 1 = 1 ∧ p1.coeff 2 = 0 := by
    simp [p1, Polynomial.coeff_one, Polynomial.coeff_X]
  have hp2 : p2.coeff 0 = 1 ∧ p2.coeff 1 = 1 ∧ p2.coeff 2 = 1 := by
    simp [p2, Polynomial.coeff_one, Polynomial.coeff_X]
  have hp3 : p3.coeff 0 = 1 ∧ p3.coeff 1 = 1 ∧ p3.coeff 2 = 1 := by
    simp [p3, Polynomial.coeff_one, Polynomial.coeff_X]
  have h23 := coeff_two_mul_step hp2.1 hp3.1; have h123 := coeff_two_mul_step hp1.1 h23.1
  rw [hq2, hq3, hq4, h123.2.2, hp1.2.1, hp1.2.2, h23.2.1, h23.2.2,
    hp2.2.1, hp2.2.2, hp3.2.1, hp3.2.2]

/-- The classical Mahonian finset $\mathcal{I}(4, 2) = \{1342, 1423, 2143, 2314, 3124\}$. -/
theorem classicalMahonianFinset_four_two :
    classicalMahonianFinset 4 2 =
      {Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 1 3 * Equiv.swap 2 3,
        Equiv.swap 0 1 * Equiv.swap 2 3, perm2314, Equiv.swap 0 2 * Equiv.swap 1 2} := by
  symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro σ hσ; rw [mem_classicalMahonianFinset_iff, invCount_def]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [← classicalMahonian_def, classicalMahonian_four_two]; decide

end ClassicalExamples

end Papers.arxiv_2505_01550
