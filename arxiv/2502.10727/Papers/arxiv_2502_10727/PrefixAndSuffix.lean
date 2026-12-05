module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Pan, Jeffrey Remmel, "Counting
   alternating permutations with restricted prefix and suffix", arXiv:2502.10727,
   https://arxiv.org/abs/2502.10727. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10727.Defs
public import Papers.arxiv_2502_10727.LengthFourPrefix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Alternating Permutations with Restricted Prefix and Suffix of Length 4: Recurrences

Formalization of the structural symmetries, equivalence classes, inclusion-exclusion recurrences,
and 25-pair partition for up-down alternating permutations with restricted length-4 prefix and
suffix from Section 4 (`main.tex:554-775`) of Ran Pan and Jeffrey Remmel, *"Counting alternating
permutations with restricted prefix and suffix"* (`arXiv:2502.10727`), under standard Lean axioms.

## Main declarations

* `even_of_mem_prefixSuffixAltSet_four`, `prefixSuffixAltSet_four_of_odd`: parity necessity on
  length-4 prefix-suffix sets.
* `card_prefixSuffixAltSet_eq_of_apply_last_eq`,
  `card_prefixSuffixAltSet_eq_of_paperComplement_apply_last_eq`: boundary-value invariance on
  prefixes and suffixes.
* `card_prefixSuffixAltSet_class_1324_1324`, `card_prefixSuffixAltSet_class_1423_1423`,
  `card_prefixSuffixAltSet_class_2413_2413`, `card_prefixSuffixAltSet_class_3412_1324`,
  `card_prefixSuffixAltSet_class_3412_2413`: partition of the 25 pairs into 6 classes of sizes
  $4, 8, 4, 4, 4, 1$.
* `card_prefixSuffixAltSet_pat1324_left`, `card_prefixSuffixAltSet_pat1423_left`: master
  inclusion-exclusion reductions.
* `card_prefixSuffixAltSet_pat1324_pat1324`, `card_prefixSuffixAltSet_pat1423_pat1423`,
  `card_prefixSuffixAltSet_pat2413_pat2413`, `card_prefixSuffixAltSet_pat2413_pat2413_eq_pat1423`,
  `card_prefixSuffixAltSet_pat3412_pat1324`, `card_prefixSuffixAltSet_pat3412_pat2413`,
  `sum_card_prefixSuffixAltSet_four`, `eulerZigzag_eq_weighted_sum_prefixSuffixAltSet_four`,
  `card_prefixSuffixAltSet_pat3412_pat3412`: exact recurrences and 25-pair partition.
-/

public section

namespace Papers.arxiv_2502_10727

open Equiv

/-! ### Parity necessity and boundary-value prefix-suffix invariance -/

private lemma blockStandardize_even_mem_upDownPerms {n p k : ℕ} (hp : Even p) (hpk : p + k ≤ n)
    {σ : Perm (Fin n)} (hσ : σ.IsUpDown) : σ.blockStandardize p k hpk ∈ Perm.upDownPerms k := by
  rw [Perm.mem_upDownPerms_iff, Perm.isUpDown_iff]; intro j hj
  have hpar : Even (p + j) ↔ Even j := by simp [Nat.even_add, hp]
  have h := (Perm.isUpDown_iff σ).mp hσ (p + j) (by omega)
  have ha : (⟨p + (j + 1), by omega⟩ : Fin n) = ⟨p + j + 1, by omega⟩ :=
    Fin.ext (Nat.add_assoc p j 1).symm
  by_cases he : Even j <;>
    simp only [he, hpar, ↓reduceIte, Perm.blockStandardize_lt_iff, ha] at h ⊢ <;> exact h

private lemma blockStandardize_zero_mem_upDownPerms {n k : ℕ} (hk : k ≤ n) {σ : Perm (Fin n)}
    (hσ : σ.IsUpDown) : σ.blockStandardize 0 k (by omega) ∈ Perm.upDownPerms k :=
  blockStandardize_even_mem_upDownPerms Even.zero (by omega) hσ

/-- Any up-down permutation whose length-4 prefix and length-4 suffix both standardize into
`Equiv.Perm.upDownPerms 4` has even length. -/
theorem even_of_mem_prefixSuffixAltSet_four {n : ℕ} {P Q : Perm (Fin 4)}
    (hQ : Q ∈ Perm.upDownPerms 4) {σ : Perm (Fin n)} (hσ : σ ∈ prefixSuffixAltSet P Q n) :
    Even n := by
  rcases mem_prefixSuffixAltSet_iff.mp hσ with ⟨hk, _, hud, _, hQsuf⟩; by_contra hodd
  have hne : ¬ Even (n - 4) := by
    obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hodd; rintro ⟨r, hr⟩; omega
  have hstep := (Perm.isUpDown_iff σ).mp hud (n - 4) (by omega)
  rw [ite_eq_right_iff.mpr fun he ↦ absurd he hne] at hstep
  have hsuf_lt : (σ.blockStandardize (n - 4) 4 (by omega)) 1 <
      (σ.blockStandardize (n - 4) 4 (by omega)) 0 := by
    rw [Perm.blockStandardize_lt_iff]
    rwa [show (⟨n - 4 + (0 : Fin 4).val, by omega⟩ : Fin n) = ⟨n - 4, by omega⟩ from
      Fin.ext (Nat.add_zero _)]
  rw [hQsuf] at hsuf_lt
  have hQ01 := (Perm.isUpDown_iff Q).mp (Perm.mem_upDownPerms_iff.mp hQ) 0 (by decide)
  rw [ite_eq_left_iff.mpr fun hne' ↦ absurd ⟨0, rfl⟩ hne'] at hQ01
  exact lt_asymm hQ01 hsuf_lt

/-- On odd lengths `n`, `prefixSuffixAltSet P Q n` is empty whenever `Q ∈ upDownPerms 4`. -/
theorem prefixSuffixAltSet_four_of_odd {n : ℕ} (hn : Odd n) (P : Perm (Fin 4))
    {Q : Perm (Fin 4)} (hQ : Q ∈ Perm.upDownPerms 4) : prefixSuffixAltSet P Q n = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hσ ↦
    (Nat.not_even_iff_odd.mpr hn) (even_of_mem_prefixSuffixAltSet_four hQ hσ)

private def extendPrefix {k n : ℕ} (hk : k ≤ n) (τ : Perm (Fin k)) : Perm (Fin n) where
  toFun x := if hx : x.val < k then ⟨(τ ⟨x.val, hx⟩).val, by omega⟩ else x
  invFun x := if hx : x.val < k then ⟨(τ.symm ⟨x.val, hx⟩).val, by omega⟩ else x
  left_inv x := by by_cases hx : x.val < k <;> simp [hx]
  right_inv x := by by_cases hx : x.val < k <;> simp [hx]

private lemma extendPrefix_apply_coe {k n : ℕ} (hk : k ≤ n) (τ : Perm (Fin k)) (a : Fin k) :
    extendPrefix hk τ ⟨a.val, by omega⟩ = ⟨(τ a).val, by omega⟩ := by
  simp [extendPrefix, a.isLt]

private lemma extendPrefix_apply_ge {k n : ℕ} (hk : k ≤ n) (τ : Perm (Fin k)) (x : Fin n)
    (hx : k ≤ x.val) : extendPrefix hk τ x = x := by
  simp [extendPrefix, show ¬ x.val < k by omega]

private lemma extendPrefix_mul_symm {k n : ℕ} (hk : k ≤ n) (τ : Perm (Fin k)) :
    extendPrefix hk τ * extendPrefix hk τ.symm = 1 := by
  ext x; simp only [Perm.mul_apply, Perm.one_apply]
  by_cases hx : x.val < k
  · let a : Fin k := ⟨x.val, hx⟩
    rw [show x = ⟨a.val, by omega⟩ from Fin.ext rfl, extendPrefix_apply_coe hk τ.symm a,
      extendPrefix_apply_coe hk τ (τ.symm a)]; simp [a]
  · rw [extendPrefix_apply_ge hk τ.symm x (by omega), extendPrefix_apply_ge hk τ x (by omega)]

private lemma isUpDown_mul_extendPrefix {k n : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    {P P' : Perm (Fin k)} (hP' : P' ∈ Perm.upDownPerms k)
    (hlast : P ⟨k - 1, by omega⟩ = P' ⟨k - 1, by omega⟩)
    {σ : Perm (Fin n)} (hud : σ.IsUpDown) (hstd : σ.blockStandardize 0 k (by omega) = P) :
    (σ * extendPrefix hk (P.symm * P')).IsUpDown := by
  let τ : Perm (Fin k) := P.symm * P'
  have hτ_last : τ ⟨k - 1, by omega⟩ = ⟨k - 1, by omega⟩ := by simp [τ, Perm.mul_apply, ← hlast]
  have hlt (a b : Fin k) : (σ * extendPrefix hk τ) ⟨a.val, by omega⟩ <
      (σ * extendPrefix hk τ) ⟨b.val, by omega⟩ ↔ P' a < P' b := by
    simp only [Perm.mul_apply, extendPrefix_apply_coe hk τ]
    have h1 := Perm.blockStandardize_lt_iff σ 0 k (by omega) (τ a) (τ b)
    simp only [hstd, Nat.zero_add, τ, Perm.mul_apply, Equiv.apply_symm_apply] at h1
    exact h1.symm
  rw [Perm.isUpDown_iff]; intro j hj
  by_cases hjk : j + 1 < k
  · have hP'_step := (Perm.isUpDown_iff P').mp (Perm.mem_upDownPerms_iff.mp hP') j hjk
    have hlt1 := hlt ⟨j, by omega⟩ ⟨j + 1, hjk⟩
    have hlt2 := hlt ⟨j + 1, hjk⟩ ⟨j, by omega⟩
    dsimp only at hlt1 hlt2
    by_cases he : Even j <;> simp only [he, ↓reduceIte] at hP'_step ⊢
    · exact hlt1.mpr hP'_step
    · exact hlt2.mpr hP'_step
  · have hfix (x : Fin n) (hx : k - 1 ≤ x.val) : extendPrefix hk (P.symm * P') x = x := by
      by_cases hxlt : x.val < k
      · have hxeq : x = ⟨(⟨k - 1, by omega⟩ : Fin k).val, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hxeq, extendPrefix_apply_coe hk (P.symm * P') ⟨k - 1, by omega⟩]
        exact Fin.ext (by
          simp [show (P.symm * P') ⟨k - 1, by omega⟩ = ⟨k - 1, by omega⟩ from hτ_last])
      · exact extendPrefix_apply_ge hk (P.symm * P') x (by omega)
    have h1 := hfix ⟨j, by omega⟩ (by dsimp only; omega)
    have h2 := hfix ⟨j + 1, hj⟩ (by dsimp only; omega)
    have hstep := (Perm.isUpDown_iff σ).mp hud j hj
    by_cases he : Even j <;> simpa only [he, ↓reduceIte, Perm.mul_apply, h1, h2] using hstep

private lemma blockStandardize_zero_mul_extendPrefix {k n : ℕ} (hk : k ≤ n)
    {P P' : Perm (Fin k)} {σ : Perm (Fin n)} (hstd : σ.blockStandardize 0 k (by omega) = P) :
    (σ * extendPrefix hk (P.symm * P')).blockStandardize 0 k (by omega) = P' := by
  symm; refine Perm.standardize_eq_of_isOrderIsomorphic _ fun a b ↦ ?_
  simp only [Nat.zero_add, Perm.mul_apply, extendPrefix_apply_coe hk (P.symm * P')]
  have h := Perm.blockStandardize_lt_iff σ 0 k (by omega) ((P.symm * P') a) ((P.symm * P') b)
  simpa only [hstd, Nat.zero_add, Perm.mul_apply, Equiv.apply_symm_apply] using h

/-- Prefix-suffix boundary-value invariance: if `P, P' ∈ upDownPerms k` (`1 ≤ k`) satisfy
`P (k - 1) = P' (k - 1)`, then for any suffix pattern `Q : Perm (Fin l)` and `n ≥ k + l`,
`|A^P_Q(n)| = |A^{P'}_Q(n)|`. -/
theorem card_prefixSuffixAltSet_eq_of_apply_last_eq {k l n : ℕ} (hk1 : 1 ≤ k)
    {P P' : Perm (Fin k)} (hP : P ∈ Perm.upDownPerms k) (hP' : P' ∈ Perm.upDownPerms k)
    (hlast : P ⟨k - 1, by omega⟩ = P' ⟨k - 1, by omega⟩) (Q : Perm (Fin l)) (hkl : k + l ≤ n) :
    (prefixSuffixAltSet P Q n).card = (prefixSuffixAltSet P' Q n).card := by
  have hk : k ≤ n := by omega
  have hl : l ≤ n := by omega
  have hsymm : (P'.symm * P).symm = P.symm * P' :=
    Equiv.ext fun _ ↦ (P'.symm * P).symm_apply_eq.mpr (by simp [Perm.mul_apply])
  have hsuf (τ : Perm (Fin k)) (σ : Perm (Fin n)) :
      (σ * extendPrefix hk τ).blockStandardize (n - l) l (by omega) =
        σ.blockStandardize (n - l) l (by omega) := by
    symm; refine Perm.standardize_eq_of_isOrderIsomorphic _ fun a b ↦ ?_
    simp only [Perm.mul_apply,
      extendPrefix_apply_ge hk τ ⟨n - l + a.val, by omega⟩ (by dsimp only; omega),
      extendPrefix_apply_ge hk τ ⟨n - l + b.val, by omega⟩ (by dsimp only; omega)]
    exact Perm.blockStandardize_lt_iff σ (n - l) l (by omega) a b
  refine Finset.card_bij (fun σ _ ↦ σ * extendPrefix hk (P.symm * P')) ?_ ?_ ?_
  · intro σ hσ; rw [mem_prefixSuffixAltSet_iff_of_le hk hl] at hσ ⊢
    exact ⟨isUpDown_mul_extendPrefix hk1 hk hP' hlast hσ.1 hσ.2.1,
      blockStandardize_zero_mul_extendPrefix hk hσ.2.1, (hsuf _ σ).trans hσ.2.2⟩
  · intro a _ b _ h
    simpa only [mul_assoc, extendPrefix_mul_symm, mul_one] using
      congrArg (· * extendPrefix hk (P.symm * P').symm) h
  · intro τ hτ; rw [mem_prefixSuffixAltSet_iff_of_le hk hl] at hτ
    refine ⟨τ * extendPrefix hk (P'.symm * P), (mem_prefixSuffixAltSet_iff_of_le hk hl).mpr
      ⟨isUpDown_mul_extendPrefix hk1 hk hP hlast.symm hτ.1 hτ.2.1,
        blockStandardize_zero_mul_extendPrefix hk hτ.2.1, (hsuf _ τ).trans hτ.2.2⟩, ?_⟩
    rw [mul_assoc, ← hsymm, extendPrefix_mul_symm, mul_one]

/-- Dual suffix invariance on even lengths `2n ≥ k + l`: if `paperComplement Q` and
`paperComplement Q'` lie in `upDownPerms l` (`1 ≤ l`) and share their last entry, then
`|A^P_Q(2n)| = |A^P_{Q'}(2n)|`. -/
theorem card_prefixSuffixAltSet_eq_of_paperComplement_apply_last_eq {k l n : ℕ} (hl1 : 1 ≤ l)
    (P : Perm (Fin k)) {Q Q' : Perm (Fin l)} (hQc : paperComplement Q ∈ Perm.upDownPerms l)
    (hQ'c : paperComplement Q' ∈ Perm.upDownPerms l)
    (hlast : paperComplement Q ⟨l - 1, by omega⟩ = paperComplement Q' ⟨l - 1, by omega⟩)
    (hkl : k + l ≤ 2 * n) :
    (prefixSuffixAltSet P Q (2 * n)).card = (prefixSuffixAltSet P Q' (2 * n)).card := by
  rw [card_prefixSuffixAltSet_paperComplement P Q, card_prefixSuffixAltSet_paperComplement P Q']
  exact card_prefixSuffixAltSet_eq_of_apply_last_eq hl1 hQc hQ'c hlast (paperComplement P)
    (by omega)

/-! ### Six equivalence classes of the 25 length-4 prefix-suffix pairs -/

private lemma prefix_swap_1324_2314 {n : ℕ} (hn : 4 ≤ n) (Q : Perm (Fin 4)) :
    (prefixSuffixAltSet pat2314 Q (2 * n)).card = (prefixSuffixAltSet pat1324 Q (2 * n)).card :=
  card_prefixSuffixAltSet_eq_of_apply_last_eq (by decide) pat2314_mem_upDownPerms
    pat1324_mem_upDownPerms (Fin.ext (by simp)) Q (by omega)

private lemma prefix_swap_1423_2413 {n : ℕ} (hn : 4 ≤ n) (Q : Perm (Fin 4)) :
    (prefixSuffixAltSet pat2413 Q (2 * n)).card = (prefixSuffixAltSet pat1423 Q (2 * n)).card :=
  card_prefixSuffixAltSet_eq_of_apply_last_eq (by decide) pat2413_mem_upDownPerms
    pat1423_mem_upDownPerms (Fin.ext (by simp)) Q (by omega)

private lemma suffix_swap_1324_1423 {n : ℕ} (hn : 4 ≤ n) (P : Perm (Fin 4)) :
    (prefixSuffixAltSet P pat1423 (2 * n)).card = (prefixSuffixAltSet P pat1324 (2 * n)).card :=
  card_prefixSuffixAltSet_eq_of_paperComplement_apply_last_eq (by decide) P
    (by simpa using pat2314_mem_upDownPerms) (by simpa using pat1324_mem_upDownPerms)
    (Fin.ext (by simp)) (by omega)

private lemma suffix_swap_2314_2413 {n : ℕ} (hn : 4 ≤ n) (P : Perm (Fin 4)) :
    (prefixSuffixAltSet P pat2413 (2 * n)).card = (prefixSuffixAltSet P pat2314 (2 * n)).card :=
  card_prefixSuffixAltSet_eq_of_paperComplement_apply_last_eq (by decide) P
    (by simpa using pat2413_mem_upDownPerms) (by simpa using pat1423_mem_upDownPerms)
    (Fin.ext (by simp)) (by omega)

/-- Equivalence class of `(pat1324, pat1324)` (4 pairs) on even lengths `2n ≥ 8`. -/
theorem card_prefixSuffixAltSet_class_1324_1324 {n : ℕ} (hn : 4 ≤ n) :
    (prefixSuffixAltSet pat1324 pat1423 (2 * n)).card =
      (prefixSuffixAltSet pat1324 pat1324 (2 * n)).card ∧
    (prefixSuffixAltSet pat2314 pat1324 (2 * n)).card =
      (prefixSuffixAltSet pat1324 pat1324 (2 * n)).card ∧
    (prefixSuffixAltSet pat2314 pat1423 (2 * n)).card =
      (prefixSuffixAltSet pat1324 pat1324 (2 * n)).card :=
  ⟨suffix_swap_1324_1423 hn pat1324, prefix_swap_1324_2314 hn pat1324,
    (suffix_swap_1324_1423 hn pat2314).trans (prefix_swap_1324_2314 hn pat1324)⟩

/-- Equivalence class of `(pat1423, pat1423)` (8 pairs) on even lengths `2n ≥ 8`. -/
theorem card_prefixSuffixAltSet_class_1423_1423 {n : ℕ} (hn : 4 ≤ n) :
    (prefixSuffixAltSet pat1423 pat1324 (2 * n)).card =
      (prefixSuffixAltSet pat1423 pat1423 (2 * n)).card ∧
    (prefixSuffixAltSet pat2413 pat1423 (2 * n)).card =
      (prefixSuffixAltSet pat1423 pat1423 (2 * n)).card ∧
    (prefixSuffixAltSet pat2413 pat1324 (2 * n)).card =
      (prefixSuffixAltSet pat1423 pat1423 (2 * n)).card ∧
    (prefixSuffixAltSet pat2314 pat2314 (2 * n)).card =
      (prefixSuffixAltSet pat1423 pat1423 (2 * n)).card ∧
    (prefixSuffixAltSet pat1324 pat2314 (2 * n)).card =
      (prefixSuffixAltSet pat1423 pat1423 (2 * n)).card ∧
    (prefixSuffixAltSet pat1324 pat2413 (2 * n)).card =
      (prefixSuffixAltSet pat1423 pat1423 (2 * n)).card ∧
    (prefixSuffixAltSet pat2314 pat2413 (2 * n)).card =
      (prefixSuffixAltSet pat1423 pat1423 (2 * n)).card := by
  have h1 := (suffix_swap_1324_1423 hn pat1423).symm
  have h4 : (prefixSuffixAltSet pat2314 pat2314 (2 * n)).card =
      (prefixSuffixAltSet pat1423 pat1423 (2 * n)).card := by
    simpa using (card_prefixSuffixAltSet_paperComplement pat1423 pat1423 (n := n)).symm
  have h5 := (prefix_swap_1324_2314 hn pat2314).symm.trans h4
  exact ⟨h1, prefix_swap_1423_2413 hn pat1423, (prefix_swap_1423_2413 hn pat1324).trans h1,
    h4, h5, (suffix_swap_2314_2413 hn pat1324).trans h5,
    (suffix_swap_2314_2413 hn pat2314).trans h4⟩

/-- Equivalence class of `(pat2413, pat2413)` (4 pairs) on even lengths `2n ≥ 8`. -/
theorem card_prefixSuffixAltSet_class_2413_2413 {n : ℕ} (hn : 4 ≤ n) :
    (prefixSuffixAltSet pat1423 pat2413 (2 * n)).card =
      (prefixSuffixAltSet pat2413 pat2413 (2 * n)).card ∧
    (prefixSuffixAltSet pat1423 pat2314 (2 * n)).card =
      (prefixSuffixAltSet pat2413 pat2413 (2 * n)).card ∧
    (prefixSuffixAltSet pat2413 pat2314 (2 * n)).card =
      (prefixSuffixAltSet pat2413 pat2413 (2 * n)).card :=
  ⟨(prefix_swap_1423_2413 hn pat2413).symm,
    (suffix_swap_2314_2413 hn pat1423).symm.trans (prefix_swap_1423_2413 hn pat2413).symm,
    (suffix_swap_2314_2413 hn pat2413).symm⟩

/-- Equivalence class of `(pat3412, pat1324)` (4 pairs) on even lengths `2n ≥ 8`. -/
theorem card_prefixSuffixAltSet_class_3412_1324 {n : ℕ} (hn : 4 ≤ n) :
    (prefixSuffixAltSet pat3412 pat1423 (2 * n)).card =
      (prefixSuffixAltSet pat3412 pat1324 (2 * n)).card ∧
    (prefixSuffixAltSet pat1324 pat3412 (2 * n)).card =
      (prefixSuffixAltSet pat3412 pat1324 (2 * n)).card ∧
    (prefixSuffixAltSet pat2314 pat3412 (2 * n)).card =
      (prefixSuffixAltSet pat3412 pat1324 (2 * n)).card := by
  have h2 : (prefixSuffixAltSet pat1324 pat3412 (2 * n)).card =
      (prefixSuffixAltSet pat3412 pat1324 (2 * n)).card := by
    simpa using (card_prefixSuffixAltSet_paperComplement pat3412 pat1324 (n := n)).symm
  exact ⟨suffix_swap_1324_1423 hn pat3412, h2, (prefix_swap_1324_2314 hn pat3412).trans h2⟩

/-- Equivalence class of `(pat3412, pat2413)` (4 pairs) on even lengths `2n ≥ 8`. -/
theorem card_prefixSuffixAltSet_class_3412_2413 {n : ℕ} (hn : 4 ≤ n) :
    (prefixSuffixAltSet pat3412 pat2314 (2 * n)).card =
      (prefixSuffixAltSet pat3412 pat2413 (2 * n)).card ∧
    (prefixSuffixAltSet pat1423 pat3412 (2 * n)).card =
      (prefixSuffixAltSet pat3412 pat2413 (2 * n)).card ∧
    (prefixSuffixAltSet pat2413 pat3412 (2 * n)).card =
      (prefixSuffixAltSet pat3412 pat2413 (2 * n)).card := by
  have h3 : (prefixSuffixAltSet pat2413 pat3412 (2 * n)).card =
      (prefixSuffixAltSet pat3412 pat2413 (2 * n)).card := by
    simpa using (card_prefixSuffixAltSet_paperComplement pat3412 pat2413 (n := n)).symm
  exact ⟨(suffix_swap_2314_2413 hn pat3412).symm,
    (prefix_swap_1423_2413 hn pat3412).symm.trans h3, h3⟩

/-! ### Inclusion-exclusion master reductions and recurrence formulas -/

private lemma blockStandardize_blockStandardize {n p l q m : ℕ} (hpl : p + l ≤ n)
    (hqm : q + m ≤ l) (σ : Perm (Fin n)) :
    (σ.blockStandardize p l hpl).blockStandardize q m hqm =
      σ.blockStandardize (p + q) m (by omega) := by
  symm; refine Perm.standardize_eq_of_isOrderIsomorphic _ fun a b ↦ ?_
  rw [Perm.blockStandardize_lt_iff, Perm.blockStandardize_lt_iff,
    show (⟨p + (q + a.val), by omega⟩ : Fin n) = ⟨p + q + a.val, by omega⟩ from
      Fin.ext (Nat.add_assoc p q a.val).symm,
    show (⟨p + (q + b.val), by omega⟩ : Fin n) = ⟨p + q + b.val, by omega⟩ from
      Fin.ext (Nat.add_assoc p q b.val).symm]

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x ↦ ¬ p x)).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

private def downUpSuffixSet {m : ℕ} (Q : Perm (Fin m)) (l : ℕ) : Finset (Perm (Fin l)) :=
  if h : m ≤ l then
    (Perm.downUpPerms l).filter fun τ ↦ τ.blockStandardize (l - m) m (by omega) = Q
  else ∅

private lemma mem_downUpSuffixSet_iff_of_le {m l : ℕ} (hm : m ≤ l) {Q : Perm (Fin m)}
    {τ : Perm (Fin l)} :
    τ ∈ downUpSuffixSet Q l ↔ τ.IsDownUp ∧ τ.blockStandardize (l - m) m (by omega) = Q := by
  simp [downUpSuffixSet, hm]

private lemma blockStandardize_suffix_mul_swap {n p m : ℕ} (hpm : p + m ≤ n)
    (i j : Fin n) (hi : i.val < p) (hj : j.val < p) (σ : Perm (Fin n)) :
    (σ * Equiv.swap i j).blockStandardize p m hpm = σ.blockStandardize p m hpm := by
  symm; refine Perm.standardize_eq_of_isOrderIsomorphic _ fun a b ↦ ?_
  have hfix (x : Fin m) : Equiv.swap i j ⟨p + x.val, by omega⟩ = ⟨p + x.val, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp only; omega))
      (Fin.ne_of_val_ne (by dsimp only; omega))
  simp only [Perm.mul_apply, hfix a, hfix b]; exact Perm.blockStandardize_lt_iff σ p m hpm a b

private lemma step_shift_iff {n p l : ℕ} {σ : Perm (Fin n)} (hpl : p + l ≤ n)
    (j : ℕ) (hj : j + 1 < l) (heven : Even p) :
    (if Even j then (σ.blockStandardize p l hpl) ⟨j, by omega⟩ <
        (σ.blockStandardize p l hpl) ⟨j + 1, hj⟩
      else (σ.blockStandardize p l hpl) ⟨j + 1, hj⟩ <
        (σ.blockStandardize p l hpl) ⟨j, by omega⟩) ↔
    (if Even (p + j) then σ ⟨p + j, by omega⟩ < σ ⟨p + j + 1, by omega⟩
      else σ ⟨p + j + 1, by omega⟩ < σ ⟨p + j, by omega⟩) := by
  have hpar : Even (p + j) ↔ Even j := by simp [Nat.even_add, heven]
  have ha : (⟨p + (j + 1), by omega⟩ : Fin n) = ⟨p + j + 1, by omega⟩ :=
    Fin.ext (Nat.add_assoc p j 1).symm
  by_cases he : Even j <;> simp [he, hpar, Perm.blockStandardize_lt_iff, ha]

private lemma step_shift_odd_iff {n p l : ℕ} {σ : Perm (Fin n)} (hpl : p + l ≤ n)
    (j : ℕ) (hj : j + 1 < l) (hodd : Odd p) :
    (if Even j then (σ.blockStandardize p l hpl) ⟨j + 1, hj⟩ <
        (σ.blockStandardize p l hpl) ⟨j, by omega⟩
      else (σ.blockStandardize p l hpl) ⟨j, by omega⟩ <
        (σ.blockStandardize p l hpl) ⟨j + 1, hj⟩) ↔
    (if Even (p + j) then σ ⟨p + j, by omega⟩ < σ ⟨p + j + 1, by omega⟩
      else σ ⟨p + j + 1, by omega⟩ < σ ⟨p + j, by omega⟩) := by
  have hpar : Even (p + j) ↔ ¬ Even j := by
    rw [Nat.even_add, iff_false_intro (Nat.not_even_iff_odd.mpr hodd)]; simp
  have ha : (⟨p + (j + 1), by omega⟩ : Fin n) = ⟨p + j + 1, by omega⟩ :=
    Fin.ext (Nat.add_assoc p j 1).symm
  by_cases he : Even j <;> simp [he, hpar, Perm.blockStandardize_lt_iff, ha]

private lemma swap_adj_invol {n : ℕ} (a : ℕ) (ha : a + 1 < n) (σ : Perm (Fin n)) :
    σ * Equiv.swap (⟨a, by omega⟩ : Fin n) ⟨a + 1, ha⟩ *
      Equiv.swap (⟨a, by omega⟩ : Fin n) ⟨a + 1, ha⟩ = σ := by ext x; simp

private lemma swap_adj_ge {n : ℕ} (a : ℕ) (ha : a + 1 < n) {k : ℕ} (hk : k < n) (hge : a + 2 ≤ k) :
    Equiv.swap (⟨a, by omega⟩ : Fin n) ⟨a + 1, ha⟩ ⟨k, hk⟩ = ⟨k, hk⟩ :=
  Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp only; omega))
    (Fin.ne_of_val_ne (by dsimp only; omega))

private lemma lt_of_not_lt_fin {n : ℕ} (σ : Perm (Fin n)) {i j : Fin n} (hij : i ≠ j)
    (h : ¬ σ i < σ j) : σ j < σ i :=
  lt_of_le_of_ne (not_lt.mp h) fun heq ↦ hij (σ.injective heq).symm

private lemma card_pat1324_add_suffix_aux {m l : ℕ} (hl : 2 ≤ l) (hm : m + 1 ≤ l)
    (Q : Perm (Fin m)) :
    (prefixSuffixAltSet pat1324 Q (2 + l)).card + (suffixAltSet Q (2 + l)).card =
      (2 + l).choose 2 * (suffixAltSet Q l).card := by
  classical
  let M : Finset (Perm (Fin (2 + l))) := Finset.univ.filter fun σ ↦
    σ.blockStandardize 0 2 (by omega) ∈ Perm.upDownPerms 2 ∧
      σ.blockStandardize 2 l le_rfl ∈ suffixAltSet Q l
  have hM_card : M.card = (2 + l).choose 2 * (suffixAltSet Q l).card := by
    have h2 : (Perm.upDownPerms 2).card = 1 := by rw [← Nat.eulerZigzag_def, Nat.eulerZigzag_two]
    simpa [M, h2] using
      Perm.card_filter_blockStandardize_two (Perm.upDownPerms 2) (suffixAltSet Q l)
  have hpart := card_filter_add_not M
    (fun σ : Perm (Fin (2 + l)) ↦ σ ⟨2, by omega⟩ < σ ⟨1, by omega⟩)
  have hM1 : M.filter (fun σ ↦ σ ⟨2, by omega⟩ < σ ⟨1, by omega⟩) = suffixAltSet Q (2 + l) := by
    ext σ; simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, Perm.mem_upDownPerms_iff,
      mem_suffixAltSet_iff_of_le (by omega : m ≤ l),
      mem_suffixAltSet_iff_of_le (by omega : m ≤ 2 + l)]
    refine ⟨fun ⟨⟨h02, h2l, hQsuf⟩, h21⟩ ↦ ⟨(Perm.isUpDown_iff σ).mpr fun j hj ↦ ?_, by
      rw [blockStandardize_blockStandardize] at hQsuf
      simpa [show 2 + l - m = 2 + (l - m) by omega] using hQsuf⟩, fun ⟨hud, hQsuf⟩ ↦
      ⟨⟨Perm.mem_upDownPerms_iff.mp (blockStandardize_zero_mem_upDownPerms (by omega) hud),
        Perm.mem_upDownPerms_iff.mp (blockStandardize_even_mem_upDownPerms ⟨1, rfl⟩ le_rfl hud),
        by rw [blockStandardize_blockStandardize]
           simpa [show 2 + (l - m) = 2 + l - m by omega] using hQsuf⟩,
        by simpa using (Perm.isUpDown_iff σ).mp hud 1 (by omega)⟩⟩
    rcases j with _ | _ | j'
    · simpa [Even.zero, Perm.blockStandardize_lt_iff] using
        (Perm.isUpDown_iff _).mp h02 0 (by decide)
    · simpa using h21
    · simpa only [Nat.add_comm 2 j'] using (step_shift_iff le_rfl j' (by omega) ⟨1, rfl⟩).mp
        ((Perm.isUpDown_iff _).mp h2l j' (by omega))
  let sw : Perm (Fin (2 + l)) := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
  have hsw0 : sw 0 = 0 := Equiv.swap_apply_of_ne_of_ne
    (Fin.ne_of_val_ne (by simp only [Fin.val_zero]; omega))
    (Fin.ne_of_val_ne (by simp only [Fin.val_zero]; omega))
  have hsw1 : sw ⟨1, by omega⟩ = ⟨2, by omega⟩ := Equiv.swap_apply_left _ _
  have hsw2 : sw ⟨2, by omega⟩ = ⟨1, by omega⟩ := Equiv.swap_apply_right _ _
  have hsw_ge (k : ℕ) (hk : k < 2 + l) (hge : 3 ≤ k) : sw ⟨k, hk⟩ = ⟨k, hk⟩ :=
    swap_adj_ge 1 (by omega) hk hge
  have hM2 : (M.filter (fun σ ↦ ¬ σ ⟨2, by omega⟩ < σ ⟨1, by omega⟩)).card =
      (prefixSuffixAltSet pat1324 Q (2 + l)).card := by
    refine Finset.card_bij (fun σ _ ↦ σ * sw) ?_
      (fun _ _ _ _ h ↦ by have h1 := congrArg (· * sw) h; simpa [sw, swap_adj_invol] using h1) ?_
    · intro σ hσ
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, Perm.mem_upDownPerms_iff,
        mem_suffixAltSet_iff_of_le (by omega : m ≤ l)] at hσ
      rcases hσ with ⟨⟨h02, h2l, hQsuf⟩, hnot21⟩
      have h12 : σ ⟨1, by omega⟩ < σ ⟨2, by omega⟩ :=
        lt_of_not_lt_fin σ (Fin.ne_of_val_ne (by dsimp only; omega)) hnot21
      have h01 : σ ⟨0, by omega⟩ < σ ⟨1, by omega⟩ := by
        simpa [Even.zero, Perm.blockStandardize_lt_iff] using
          (Perm.isUpDown_iff _).mp h02 0 (by decide)
      have h23 : σ ⟨2, by omega⟩ < σ ⟨3, by omega⟩ := by
        simpa [Even.zero, Perm.blockStandardize_lt_iff] using
          (Perm.isUpDown_iff _).mp h2l 0 (by omega)
      rw [mem_prefixSuffixAltSet_iff_of_le (by omega) (by omega)]
      refine ⟨(Perm.isUpDown_iff _).mpr fun j hj ↦ ?_,
        (blockStandardize_zero_four_eq_pat1324_iff (by omega) (σ * sw)).mpr ?_,
        by rw [blockStandardize_blockStandardize] at hQsuf
           rw [blockStandardize_suffix_mul_swap (by omega) _ _ (by dsimp only; omega)
             (by dsimp only; omega)]
           simpa [show 2 + (l - m) = 2 + l - m by omega] using hQsuf⟩
      · rcases j with _ | _ | _ | j'
        · simpa [Even.zero, Perm.mul_apply, hsw0, hsw1] using h01.trans h12
        · simpa [Perm.mul_apply, hsw1, hsw2] using h12
        · simpa [Perm.mul_apply, hsw2, hsw_ge 3 hj (by omega)] using h12.trans h23
        · have hs := (step_shift_iff le_rfl (j' + 1) (by omega) ⟨1, rfl⟩).mp
            ((Perm.isUpDown_iff _).mp h2l (j' + 1) (by omega))
          have hpar : Even (j' + 1 + 1 + 1) ↔ Even (2 + (j' + 1)) := by
            rw [show j' + 1 + 1 + 1 = 2 + (j' + 1) by omega]
          have hidx1 : (⟨j' + 1 + 1 + 1, by omega⟩ : Fin (2 + l)) = ⟨j' + 3, by omega⟩ :=
            Fin.ext rfl
          have hidx2 : (⟨j' + 1 + 1 + 1 + 1, hj⟩ : Fin (2 + l)) = ⟨j' + 4, by omega⟩ :=
            Fin.ext rfl
          simp only [Perm.mul_apply, hpar, hidx1, hidx2, hsw_ge (j' + 3) (by omega) (by omega),
            hsw_ge (j' + 4) (by omega) (by omega)]
          simpa only [show 2 + (j' + 1) = j' + 3 by omega] using hs
      · exact ⟨by simpa [Perm.mul_apply, hsw0, hsw2] using h01,
          by simpa [Perm.mul_apply, hsw1, hsw2] using h12,
          by simpa [Perm.mul_apply, hsw1, hsw_ge 3 (by omega) (by omega)] using h23⟩
    · intro τ hτ; rw [mem_prefixSuffixAltSet_iff_of_le (by omega) (by omega)] at hτ
      rcases hτ with ⟨hud, hPstd, hQsuf⟩
      rcases (blockStandardize_zero_four_eq_pat1324_iff (by omega) τ).mp hPstd with
        ⟨h02, h21, h13⟩
      refine ⟨τ * sw, ?_, swap_adj_invol 1 (by omega) τ⟩
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, Perm.mem_upDownPerms_iff,
        mem_suffixAltSet_iff_of_le (by omega : m ≤ l)]
      refine ⟨⟨(Perm.isUpDown_iff _).mpr fun j hj ↦ ?_, (Perm.isUpDown_iff _).mpr fun j hj ↦ ?_,
        by rw [blockStandardize_blockStandardize]
           have h : (τ * sw).blockStandardize (2 + l - m) m (by omega) = Q := by
             rw [blockStandardize_suffix_mul_swap (by omega) _ _ (by dsimp only; omega)
               (by dsimp only; omega), hQsuf]
           simpa [show 2 + (l - m) = 2 + l - m by omega] using h⟩,
        by simp only [Perm.mul_apply, hsw1, hsw2, not_lt]; exact le_of_lt h21⟩
      · obtain rfl : j = 0 := by omega
        simpa [Even.zero, Perm.blockStandardize_lt_iff, Perm.mul_apply, hsw0, hsw1] using h02
      · rcases j with _ | j'
        · simpa [Even.zero, Perm.blockStandardize_lt_iff, Perm.mul_apply, hsw2,
            hsw_ge 3 (by omega) (by omega)] using h13
        · rw [step_shift_iff le_rfl (j' + 1) hj ⟨1, rfl⟩]
          have h := (Perm.isUpDown_iff τ).mp hud (2 + (j' + 1)) (by omega)
          have hidx1 : (⟨2 + (j' + 1), by omega⟩ : Fin (2 + l)) = ⟨j' + 3, by omega⟩ :=
            Fin.ext (by change 2 + (j' + 1) = j' + 3; omega)
          have hidx2 : (⟨2 + (j' + 1) + 1, by omega⟩ : Fin (2 + l)) = ⟨j' + 4, by omega⟩ :=
            Fin.ext (by change 2 + (j' + 1) + 1 = j' + 4; omega)
          simp only [Perm.mul_apply, hidx1, hidx2, hsw_ge (j' + 3) (by omega) (by omega),
            hsw_ge (j' + 4) (by omega) (by omega)]
          simpa only [show 2 + (j' + 1) = j' + 3 by omega] using h
  rw [hM1, hM2, hM_card] at hpart; omega

private lemma card_pat231_add_suffix_aux {m l : ℕ} (hl : 2 ≤ l) (hm : m + 1 ≤ l)
    (Q : Perm (Fin m)) :
    (prefixSuffixAltSet pat231 Q (1 + l)).card + (suffixAltSet Q (1 + l)).card =
      (1 + l) * (downUpSuffixSet Q l).card := by
  classical
  have hodd1 : Odd 1 := by decide
  let M : Finset (Perm (Fin (1 + l))) := Finset.univ.filter fun σ ↦
    σ.blockStandardize 0 1 (by omega) ∈ (Finset.univ : Finset (Perm (Fin 1))) ∧
      σ.blockStandardize 1 l le_rfl ∈ downUpSuffixSet Q l
  have hM_card : M.card = (1 + l) * (downUpSuffixSet Q l).card := by
    have h1 : (Finset.univ : Finset (Perm (Fin 1))).card = 1 := by simp
    simpa [M, h1, Nat.choose_one_right] using
      Perm.card_filter_blockStandardize_two (Finset.univ : Finset (Perm (Fin 1)))
        (downUpSuffixSet Q l)
  have hpart := card_filter_add_not M
    (fun σ : Perm (Fin (1 + l)) ↦ σ ⟨0, by omega⟩ < σ ⟨1, by omega⟩)
  have hM1 : M.filter (fun σ ↦ σ ⟨0, by omega⟩ < σ ⟨1, by omega⟩) = suffixAltSet Q (1 + l) := by
    ext σ; simp only [M, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_downUpSuffixSet_iff_of_le (by omega : m ≤ l),
      mem_suffixAltSet_iff_of_le (by omega : m ≤ 1 + l)]
    refine ⟨fun ⟨⟨h1l, hQsuf⟩, h01⟩ ↦ ⟨(Perm.isUpDown_iff σ).mpr fun j hj ↦ ?_, by
      rw [blockStandardize_blockStandardize] at hQsuf
      simpa [show 1 + l - m = 1 + (l - m) by omega] using hQsuf⟩, fun ⟨hud, hQsuf⟩ ↦
      ⟨⟨(Perm.isDownUp_iff _).mpr fun j hj ↦ by
          rw [step_shift_odd_iff (p := 1) le_rfl j hj hodd1]
          exact (Perm.isUpDown_iff σ).mp hud (1 + j) (by omega),
        by rw [blockStandardize_blockStandardize]
           simpa [show 1 + (l - m) = 1 + l - m by omega] using hQsuf⟩,
        by simpa [Even.zero] using (Perm.isUpDown_iff σ).mp hud 0 (by omega)⟩⟩
    rcases j with _ | j'
    · simpa [Even.zero] using h01
    · simpa only [Nat.add_comm 1 j'] using (step_shift_odd_iff (p := 1) le_rfl j' (by omega)
        hodd1).mp ((Perm.isDownUp_iff _).mp h1l j' (by omega))
  let sw : Perm (Fin (1 + l)) := Equiv.swap 0 ⟨1, by omega⟩
  have hsw0 : sw 0 = ⟨1, by omega⟩ := Equiv.swap_apply_left _ _
  have hsw1 : sw ⟨1, by omega⟩ = 0 := Equiv.swap_apply_right _ _
  have hsw_ge (k : ℕ) (hk : k < 1 + l) (hge : 2 ≤ k) : sw ⟨k, hk⟩ = ⟨k, hk⟩ :=
    swap_adj_ge 0 (by omega) hk hge
  have hM2 : (M.filter (fun σ ↦ ¬ σ ⟨0, by omega⟩ < σ ⟨1, by omega⟩)).card =
      (prefixSuffixAltSet pat231 Q (1 + l)).card := by
    refine Finset.card_bij (fun σ _ ↦ σ * sw) ?_
      (fun _ _ _ _ h ↦ by have h1 := congrArg (· * sw) h; simpa [sw, swap_adj_invol] using h1) ?_
    · intro σ hσ
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_downUpSuffixSet_iff_of_le (by omega : m ≤ l)] at hσ
      rcases hσ with ⟨⟨h1l, hQsuf⟩, hnot01⟩
      have h10 : σ ⟨1, by omega⟩ < σ ⟨0, by omega⟩ :=
        lt_of_not_lt_fin σ (Fin.ne_of_val_ne (by dsimp only; omega)) hnot01
      have h21 : σ ⟨2, by omega⟩ < σ ⟨1, by omega⟩ := by
        simpa [Even.zero, Perm.blockStandardize_lt_iff] using
          (Perm.isDownUp_iff _).mp h1l 0 (by omega)
      rw [mem_prefixSuffixAltSet_iff_of_le (by omega) (by omega)]
      refine ⟨(Perm.isUpDown_iff _).mpr fun j hj ↦ ?_,
        (blockStandardize_zero_three_eq_pat231_iff (by omega) (σ * sw)).mpr ?_,
        by rw [blockStandardize_blockStandardize] at hQsuf
           rw [blockStandardize_suffix_mul_swap (by omega) _ _ (by simp only [Fin.val_zero]; omega)
             (by dsimp only; omega)]
           simpa [show 1 + (l - m) = 1 + l - m by omega] using hQsuf⟩
      · rcases j with _ | _ | j'
        · simpa [Even.zero, Perm.mul_apply, hsw0, hsw1] using h10
        · simpa [Perm.mul_apply, hsw1, hsw_ge 2 hj (by omega)] using h21.trans h10
        · have hs := (step_shift_odd_iff (p := 1) le_rfl (j' + 1) (by omega) hodd1).mp
            ((Perm.isDownUp_iff _).mp h1l (j' + 1) (by omega))
          have hpar : Even (j' + 1 + 1) ↔ Even (1 + (j' + 1)) := by
            rw [show j' + 1 + 1 = 1 + (j' + 1) by omega]
          have hidx1 : (⟨j' + 1 + 1, by omega⟩ : Fin (1 + l)) = ⟨j' + 2, by omega⟩ := Fin.ext rfl
          have hidx2 : (⟨j' + 1 + 1 + 1, hj⟩ : Fin (1 + l)) = ⟨j' + 3, by omega⟩ := Fin.ext rfl
          simp only [Perm.mul_apply, hpar, hidx1, hidx2, hsw_ge (j' + 2) (by omega) (by omega),
            hsw_ge (j' + 3) (by omega) (by omega)]
          simpa only [show 1 + (j' + 1) = j' + 2 by omega] using hs
      · exact ⟨by simpa [Perm.mul_apply, hsw0, hsw_ge 2 (by omega) (by omega)] using h21,
          by simpa [Perm.mul_apply, hsw0, hsw1] using h10⟩
    · intro τ hτ; rw [mem_prefixSuffixAltSet_iff_of_le (by omega) (by omega)] at hτ
      rcases hτ with ⟨hud, hPstd, hQsuf⟩
      rcases (blockStandardize_zero_three_eq_pat231_iff (by omega) τ).mp hPstd with ⟨h20, h01⟩
      refine ⟨τ * sw, ?_, swap_adj_invol 0 (by omega) τ⟩
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_downUpSuffixSet_iff_of_le (by omega : m ≤ l)]
      refine ⟨⟨(Perm.isDownUp_iff _).mpr fun j hj ↦ ?_,
        by rw [blockStandardize_blockStandardize]
           have h : (τ * sw).blockStandardize (1 + l - m) m (by omega) = Q := by
             rw [blockStandardize_suffix_mul_swap (by omega) _ _
               (by simp only [Fin.val_zero]; omega) (by dsimp only; omega), hQsuf]
           simpa [show 1 + (l - m) = 1 + l - m by omega] using h⟩,
        by simp only [Perm.mul_apply, hsw1, not_lt]; exact le_of_lt h01⟩
      rcases j with _ | j'
      · simpa [Even.zero, Perm.blockStandardize_lt_iff, Perm.mul_apply, hsw1,
          hsw_ge 2 (by omega) (by omega)] using h20
      · rw [step_shift_odd_iff (p := 1) le_rfl (j' + 1) hj hodd1]
        have h := (Perm.isUpDown_iff τ).mp hud (1 + (j' + 1)) (by omega)
        have hidx1 : (⟨1 + (j' + 1), by omega⟩ : Fin (1 + l)) = ⟨j' + 2, by omega⟩ :=
          Fin.ext (by change 1 + (j' + 1) = j' + 2; omega)
        have hidx2 : (⟨1 + (j' + 1) + 1, by omega⟩ : Fin (1 + l)) = ⟨j' + 3, by omega⟩ :=
          Fin.ext (by change 1 + (j' + 1) + 1 = j' + 3; omega)
        simp only [Perm.mul_apply, hidx1, hidx2, hsw_ge (j' + 2) (by omega) (by omega),
          hsw_ge (j' + 3) (by omega) (by omega)]
        simpa only [show 1 + (j' + 1) = j' + 2 by omega] using h
  rw [hM1, hM2, hM_card] at hpart; omega

private lemma card_pat132_add_pat231_suffix {m N : ℕ} (hN : 3 ≤ N) (hm : m ≤ N)
    (Q : Perm (Fin m)) :
    (prefixSuffixAltSet pat132 Q N).card + (prefixSuffixAltSet pat231 Q N).card =
      (suffixAltSet Q N).card := by
  classical
  rw [← card_filter_add_not (suffixAltSet Q N)
    (fun σ : Perm (Fin N) ↦ σ ⟨0, by omega⟩ < σ ⟨2, by omega⟩)]
  congr 1
  · congr 1; ext σ; simp only [Finset.mem_filter, mem_suffixAltSet_iff_of_le hm,
      mem_prefixSuffixAltSet_iff_of_le hN hm, blockStandardize_zero_three_eq_pat132_iff hN]
    exact ⟨fun ⟨hud, ⟨h02, _⟩, hQ⟩ ↦ ⟨⟨hud, hQ⟩, h02⟩, fun ⟨⟨hud, hQ⟩, h02⟩ ↦
      ⟨hud, ⟨h02, by simpa using (Perm.isUpDown_iff σ).mp hud 1 (by omega)⟩, hQ⟩⟩
  · congr 1; ext σ; simp only [Finset.mem_filter, mem_suffixAltSet_iff_of_le hm,
      mem_prefixSuffixAltSet_iff_of_le hN hm, blockStandardize_zero_three_eq_pat231_iff hN]
    refine ⟨fun ⟨hud, ⟨h20, _⟩, hQ⟩ ↦ ⟨⟨hud, hQ⟩, not_lt.mpr (le_of_lt h20)⟩,
      fun ⟨⟨hud, hQ⟩, hnot02⟩ ↦ ⟨hud, ⟨lt_of_le_of_ne (not_lt.mp hnot02) fun heq ↦
        absurd (congrArg Fin.val (σ.injective heq)) (by dsimp only; omega),
        by simpa [Even.zero] using (Perm.isUpDown_iff σ).mp hud 0 (by omega)⟩, hQ⟩⟩

private lemma card_pat1324_add_pat1423_suffix {m N : ℕ} (hN : 4 ≤ N) (hm : m ≤ N)
    (Q : Perm (Fin m)) :
    (prefixSuffixAltSet pat1324 Q N).card + (prefixSuffixAltSet pat1423 Q N).card =
      (prefixSuffixAltSet pat132 Q N).card := by
  classical
  have h3 : 3 ≤ N := by omega
  rw [← card_filter_add_not (prefixSuffixAltSet pat132 Q N)
    (fun σ : Perm (Fin N) ↦ σ ⟨1, by omega⟩ < σ ⟨3, by omega⟩)]
  congr 1
  · congr 1; ext σ; simp only [Finset.mem_filter, mem_prefixSuffixAltSet_iff_of_le h3 hm,
      mem_prefixSuffixAltSet_iff_of_le hN hm, blockStandardize_zero_three_eq_pat132_iff h3,
      blockStandardize_zero_four_eq_pat1324_iff hN]; tauto
  · congr 1; ext σ; simp only [Finset.mem_filter, mem_prefixSuffixAltSet_iff_of_le h3 hm,
      mem_prefixSuffixAltSet_iff_of_le hN hm, blockStandardize_zero_three_eq_pat132_iff h3,
      blockStandardize_zero_four_eq_pat1423_iff hN]
    refine ⟨fun ⟨hud, ⟨h02, _, h31⟩, hQ⟩ ↦ ⟨⟨hud, ⟨h02,
      by simpa using (Perm.isUpDown_iff σ).mp hud 1 (by omega)⟩, hQ⟩, not_lt.mpr (le_of_lt h31)⟩,
      fun ⟨⟨hud, ⟨h02, _⟩, hQ⟩, hnot13⟩ ↦ ⟨hud, ⟨h02, ?_,
        lt_of_le_of_ne (not_lt.mp hnot13) fun heq ↦
          absurd (congrArg Fin.val (σ.injective heq)) (by dsimp only; omega)⟩, hQ⟩⟩
    have h23 := (Perm.isUpDown_iff σ).mp hud 2 (by omega)
    rwa [ite_eq_left_iff.mpr fun hne ↦ absurd ⟨1, rfl⟩ hne] at h23

private lemma isUpDown_paperComplement_iff_isDownUp_of_odd {k : ℕ} (τ : Perm (Fin (2 * k + 1))) :
    (paperComplement τ).IsUpDown ↔ τ.IsDownUp := by
  rw [Perm.isUpDown_iff, Perm.isDownUp_iff]
  have hpar (j : ℕ) (hj : j + 1 < 2 * k + 1) : Even (2 * k - 1 - j) ↔ ¬ Even j := by
    have hodd : ¬ Even ((2 * k - 1 - j) + j) := by
      rw [show (2 * k - 1 - j) + j = 2 * (k - 1) + 1 by omega]
      exact Nat.not_even_two_mul_add_one _
    rw [Nat.even_add] at hodd; tauto
  constructor <;> intro h j hj <;>
  · have hj' : 2 * k - 1 - j + 1 < 2 * k + 1 := by omega
    have h1 := h (2 * k - 1 - j) hj'
    have hr1 : Fin.rev (⟨2 * k - 1 - j, by omega⟩ : Fin (2 * k + 1)) = ⟨j + 1, hj⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    have hr2 : Fin.rev (⟨2 * k - 1 - j + 1, hj'⟩ : Fin (2 * k + 1)) = ⟨j, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    have hr3 : Fin.rev (⟨j, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * k - 1 - j + 1, hj'⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    have hr4 : Fin.rev (⟨j + 1, hj⟩ : Fin (2 * k + 1)) = ⟨2 * k - 1 - j, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    by_cases he : Even j <;>
      simp only [he, hpar j hj, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        paperComplement_apply, hr1, hr2, hr3, hr4, Fin.rev_lt_rev] at h1 ⊢ <;> exact h1

private lemma card_downUpSuffixSet_odd {m k : ℕ} (hm : m ≤ 2 * k + 1) (Q : Perm (Fin m)) :
    (downUpSuffixSet Q (2 * k + 1)).card = (prefixAltSet (paperComplement Q) (2 * k + 1)).card := by
  refine Finset.card_bij (fun τ _ ↦ paperComplement τ) ?_
    (fun _ _ _ _ h ↦ paperComplement_injective (2 * k + 1) h) ?_
  · intro τ hτ; rw [mem_downUpSuffixSet_iff_of_le hm] at hτ; rw [mem_prefixAltSet_iff_of_le hm]
    exact ⟨(isUpDown_paperComplement_iff_isDownUp_of_odd τ).mpr hτ.1,
      by rw [blockStandardize_zero_paperComplement hm, hτ.2]⟩
  · intro σ hσ; rw [mem_prefixAltSet_iff_of_le hm] at hσ
    refine ⟨paperComplement σ, (mem_downUpSuffixSet_iff_of_le hm).mpr
      ⟨(isUpDown_paperComplement_iff_isDownUp_of_odd _).mp (by simpa using hσ.1), ?_⟩,
      paperComplement_paperComplement σ⟩
    rw [blockStandardize_suffix_paperComplement hm σ, hσ.2, paperComplement_paperComplement]

private lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]

private lemma pat_ne_pairs :
    pat1324 ≠ pat1423 ∧ pat1324 ≠ pat2314 ∧ pat1324 ≠ pat2413 ∧ pat1324 ≠ pat3412 ∧
    pat1423 ≠ pat2314 ∧ pat1423 ≠ pat2413 ∧ pat1423 ≠ pat3412 ∧
    pat2314 ≠ pat2413 ∧ pat2314 ≠ pat3412 ∧ pat2413 ≠ pat3412 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    first | (have := congrArg (fun π ↦ (π 0).val) h; simp at this; done)
          | (have := congrArg (fun π ↦ (π 1).val) h; simp at this)

/-! #### Master reductions and recurrences for all six classes -/

private lemma card_suffixAltSet_even_eq_prefixAltSet_paperComplement {k : ℕ}
    (Q : Perm (Fin k)) (m : ℕ) :
    (suffixAltSet Q (2 * m)).card = (prefixAltSet (paperComplement Q) (2 * m)).card := by
  simpa using (card_prefixAltSet_eq_card_suffixAltSet_paperComplement (paperComplement Q) m).symm

/-- Additive form of the master inclusion-exclusion reduction for `|A^{1324}_Q(2m + 8)|`. -/
theorem card_prefixSuffixAltSet_pat1324_left_add (Q : Perm (Fin 4)) (m : ℕ) :
    (prefixSuffixAltSet pat1324 Q (2 * m + 8)).card +
      (prefixAltSet (paperComplement Q) (2 * m + 8)).card =
      (2 * m + 8).choose 2 * (prefixAltSet (paperComplement Q) (2 * m + 6)).card := by
  have h := card_pat1324_add_suffix_aux (m := 4) (l := 2 * m + 6) (by omega) (by omega) Q
  have hs8 := card_suffixAltSet_even_eq_prefixAltSet_paperComplement Q (m + 4)
  have hs6 := card_suffixAltSet_even_eq_prefixAltSet_paperComplement Q (m + 3)
  rw [show 2 * (m + 4) = 2 * m + 8 by omega] at hs8
  rw [show 2 * (m + 3) = 2 * m + 6 by omega] at hs6
  rwa [show 2 + (2 * m + 6) = 2 * m + 8 by omega, hs8, hs6] at h

/-- Master inclusion-exclusion reduction for `|A^{1324}_Q(2m + 8)|` for any `Q : Perm (Fin 4)`. -/
theorem card_prefixSuffixAltSet_pat1324_left (Q : Perm (Fin 4)) (m : ℕ) :
    (prefixSuffixAltSet pat1324 Q (2 * m + 8)).card =
      (2 * m + 8).choose 2 * (prefixAltSet (paperComplement Q) (2 * m + 6)).card -
        (prefixAltSet (paperComplement Q) (2 * m + 8)).card := by
  have := card_prefixSuffixAltSet_pat1324_left_add Q m; omega

/-- Additive form of the master inclusion-exclusion reduction for `|A^{1423}_Q(2m + 8)|`. -/
theorem card_prefixSuffixAltSet_pat1423_left_add (Q : Perm (Fin 4)) (m : ℕ) :
    (prefixSuffixAltSet pat1423 Q (2 * m + 8)).card +
      (2 * m + 8) * (prefixAltSet (paperComplement Q) (2 * m + 7)).card +
      3 * (prefixSuffixAltSet pat1324 Q (2 * m + 8)).card =
      (2 * m + 8) * (2 * m + 7) * (prefixAltSet (paperComplement Q) (2 * m + 6)).card := by
  have h1324 := card_prefixSuffixAltSet_pat1324_left_add Q m
  have h231 := card_pat231_add_suffix_aux (m := 4) (l := 2 * m + 7) (by omega) (by omega) Q
  have hd7 := card_downUpSuffixSet_odd (m := 4) (k := m + 3) (by omega) Q
  have hs8 := card_suffixAltSet_even_eq_prefixAltSet_paperComplement Q (m + 4)
  rw [show 2 * (m + 3) + 1 = 2 * m + 7 by omega] at hd7
  rw [show 2 * (m + 4) = 2 * m + 8 by omega] at hs8
  rw [show 1 + (2 * m + 7) = 2 * m + 8 by omega, hs8, hd7] at h231
  have h3 := card_pat132_add_pat231_suffix (m := 4) (N := 2 * m + 8) (by omega) (by omega) Q
  rw [hs8] at h3
  have h4 := card_pat1324_add_pat1423_suffix (m := 4) (N := 2 * m + 8) (by omega) (by omega) Q
  have hch : 2 * ((2 * m + 8).choose 2 * (prefixAltSet (paperComplement Q) (2 * m + 6)).card) =
      (2 * m + 8) * (2 * m + 7) * (prefixAltSet (paperComplement Q) (2 * m + 6)).card := by
    rw [← mul_assoc, two_mul_choose_two (2 * m + 8)]; rfl
  omega

/-- Master inclusion-exclusion reduction for `|A^{1423}_Q(2m + 8)|` for any `Q : Perm (Fin 4)`. -/
theorem card_prefixSuffixAltSet_pat1423_left (Q : Perm (Fin 4)) (m : ℕ) :
    (prefixSuffixAltSet pat1423 Q (2 * m + 8)).card =
      (2 * m + 8) * (2 * m + 7) * (prefixAltSet (paperComplement Q) (2 * m + 6)).card -
        (2 * m + 8) * (prefixAltSet (paperComplement Q) (2 * m + 7)).card -
        3 * (prefixSuffixAltSet pat1324 Q (2 * m + 8)).card := by
  have := card_prefixSuffixAltSet_pat1423_left_add Q m; omega

/-- Recurrence formula for `|A^{1324}_{1324}(2n + 8)|`:
`binom(2n + 8, 2) |A^{1324}(2n + 6)| - |A^{1324}(2n + 8)|`. -/
theorem card_prefixSuffixAltSet_pat1324_pat1324 (n : ℕ) :
    (prefixSuffixAltSet pat1324 pat1324 (2 * n + 8)).card =
      (2 * n + 8).choose 2 * (prefixAltSet pat1324 (2 * n + 6)).card -
        (prefixAltSet pat1324 (2 * n + 8)).card := by
  simpa using card_prefixSuffixAltSet_pat1324_left pat1324 n

/-- Additive recurrence for `|A^{1423}_{1423}(2n + 8)|`. -/
theorem card_prefixSuffixAltSet_pat1423_pat1423_add (n : ℕ) :
    (prefixSuffixAltSet pat1423 pat1423 (2 * n + 8)).card +
      (prefixAltSet pat1423 (2 * n + 8)).card =
      (2 * n + 8).choose 2 * (prefixAltSet pat1423 (2 * n + 6)).card := by
  have hc := (card_prefixSuffixAltSet_class_1423_1423 (n := n + 4) (by omega)).2.2.2.2.1
  rw [show 2 * (n + 4) = 2 * n + 8 by omega] at hc
  rw [← hc]; simpa using card_prefixSuffixAltSet_pat1324_left_add pat2314 n

/-- Recurrence formula for `|A^{1423}_{1423}(2n + 8)|`:
`binom(2n + 8, 2) |A^{1423}(2n + 6)| - |A^{1423}(2n + 8)|`. -/
theorem card_prefixSuffixAltSet_pat1423_pat1423 (n : ℕ) :
    (prefixSuffixAltSet pat1423 pat1423 (2 * n + 8)).card =
      (2 * n + 8).choose 2 * (prefixAltSet pat1423 (2 * n + 6)).card -
        (prefixAltSet pat1423 (2 * n + 8)).card := by
  have := card_prefixSuffixAltSet_pat1423_pat1423_add n; omega

/-- Additive recurrence for `|A^{2413}_{2413}(2n + 8)|` in terms of `pat1423`. -/
theorem card_prefixSuffixAltSet_pat2413_pat2413_add (n : ℕ) :
    (prefixSuffixAltSet pat2413 pat2413 (2 * n + 8)).card +
      (2 * n + 8) * (prefixAltSet pat1423 (2 * n + 7)).card +
      3 * (prefixSuffixAltSet pat1423 pat1423 (2 * n + 8)).card =
      (2 * n + 8) * (2 * n + 7) * (prefixAltSet pat1423 (2 * n + 6)).card := by
  have hc1 := (card_prefixSuffixAltSet_class_2413_2413 (n := n + 4) (by omega)).2.1
  have hc2 := (card_prefixSuffixAltSet_class_1423_1423 (n := n + 4) (by omega)).2.2.2.2.1
  rw [show 2 * (n + 4) = 2 * n + 8 by omega] at hc1 hc2
  have hm := card_prefixSuffixAltSet_pat1423_left_add pat2314 n
  simp only [paperComplement_pat2314] at hm; rwa [hc1, hc2] at hm

/-- Recurrence formula for `|A^{2413}_{2413}(2n + 8)|` in terms of `pat2413` and
`pat2413 / pat1324`. -/
theorem card_prefixSuffixAltSet_pat2413_pat2413 (n : ℕ) :
    (prefixSuffixAltSet pat2413 pat2413 (2 * n + 8)).card =
      (2 * n + 8) * (2 * n + 7) * (prefixAltSet pat2413 (2 * n + 6)).card -
        (2 * n + 8) * (prefixAltSet pat2413 (2 * n + 7)).card -
        3 * (prefixSuffixAltSet pat2413 pat1324 (2 * n + 8)).card := by
  have h := card_prefixSuffixAltSet_pat2413_pat2413_add n
  have hp6 := card_prefixAltSet_pat2413 (2 * n + 6)
  have hp7 := card_prefixAltSet_pat2413 (2 * n + 7)
  have hc := (card_prefixSuffixAltSet_class_1423_1423 (n := n + 4) (by omega)).2.2.1
  rw [show 2 * (n + 4) = 2 * n + 8 by omega] at hc; rw [hp6, hp7, hc]; omega

/-- Equivalent recurrence formula for `|A^{2413}_{2413}(2n + 8)|` in terms of `pat1423`. -/
theorem card_prefixSuffixAltSet_pat2413_pat2413_eq_pat1423 (n : ℕ) :
    (prefixSuffixAltSet pat2413 pat2413 (2 * n + 8)).card =
      (2 * n + 8) * (2 * n + 7) * (prefixAltSet pat1423 (2 * n + 6)).card -
        (2 * n + 8) * (prefixAltSet pat1423 (2 * n + 7)).card -
        3 * (prefixSuffixAltSet pat1423 pat1423 (2 * n + 8)).card := by
  have := card_prefixSuffixAltSet_pat2413_pat2413_add n; omega

/-- Additive recurrence for `|A^{3412}_{1324}(2n + 8)|`. -/
theorem card_prefixSuffixAltSet_pat3412_pat1324_add (n : ℕ) :
    (prefixSuffixAltSet pat3412 pat1324 (2 * n + 8)).card +
      (prefixAltSet pat3412 (2 * n + 8)).card =
      (2 * n + 8).choose 2 * (prefixAltSet pat3412 (2 * n + 6)).card := by
  have hc := (card_prefixSuffixAltSet_class_3412_1324 (n := n + 4) (by omega)).2.1
  rw [show 2 * (n + 4) = 2 * n + 8 by omega] at hc
  rw [← hc]; simpa using card_prefixSuffixAltSet_pat1324_left_add pat3412 n

/-- Recurrence formula for `|A^{3412}_{1324}(2n + 8)|`:
`binom(2n + 8, 2) |A^{3412}(2n + 6)| - |A^{3412}(2n + 8)|`. -/
theorem card_prefixSuffixAltSet_pat3412_pat1324 (n : ℕ) :
    (prefixSuffixAltSet pat3412 pat1324 (2 * n + 8)).card =
      (2 * n + 8).choose 2 * (prefixAltSet pat3412 (2 * n + 6)).card -
        (prefixAltSet pat3412 (2 * n + 8)).card := by
  have := card_prefixSuffixAltSet_pat3412_pat1324_add n; omega

/-- Additive recurrence for `|A^{3412}_{2413}(2n + 8)|`. -/
theorem card_prefixSuffixAltSet_pat3412_pat2413_add (n : ℕ) :
    (prefixSuffixAltSet pat3412 pat2413 (2 * n + 8)).card +
      (2 * n + 8) * (prefixAltSet pat3412 (2 * n + 7)).card +
      3 * (prefixSuffixAltSet pat3412 pat1324 (2 * n + 8)).card =
      (2 * n + 8) * (2 * n + 7) * (prefixAltSet pat3412 (2 * n + 6)).card := by
  have hc1 := (card_prefixSuffixAltSet_class_3412_2413 (n := n + 4) (by omega)).2.1
  have hc2 := (card_prefixSuffixAltSet_class_3412_1324 (n := n + 4) (by omega)).2.1
  rw [show 2 * (n + 4) = 2 * n + 8 by omega] at hc1 hc2
  have hm := card_prefixSuffixAltSet_pat1423_left_add pat3412 n
  simp only [paperComplement_pat3412] at hm; rwa [hc1, hc2] at hm

/-- Recurrence formula for `|A^{3412}_{2413}(2n + 8)|`:
`(2n + 8)(2n + 7)|A^{3412}(2n + 6)| - (2n + 8)|A^{3412}(2n + 7)| - 3|A^{3412}_{1324}(2n + 8)|`. -/
theorem card_prefixSuffixAltSet_pat3412_pat2413 (n : ℕ) :
    (prefixSuffixAltSet pat3412 pat2413 (2 * n + 8)).card =
      (2 * n + 8) * (2 * n + 7) * (prefixAltSet pat3412 (2 * n + 6)).card -
        (2 * n + 8) * (prefixAltSet pat3412 (2 * n + 7)).card -
        3 * (prefixSuffixAltSet pat3412 pat1324 (2 * n + 8)).card := by
  have := card_prefixSuffixAltSet_pat3412_pat2413_add n; omega

/-- Partition of `upDownPerms (2n)` (`n ≥ 2`) over all 25 pairs `(P, Q) ∈ A_4 × A_4`. -/
theorem sum_card_prefixSuffixAltSet_four {n : ℕ} (hn : 2 ≤ n) :
    (∑ P ∈ Perm.upDownPerms 4, ∑ Q ∈ Perm.upDownPerms 4,
      (prefixSuffixAltSet P Q (2 * n)).card) = Nat.eulerZigzag (2 * n) := by
  classical
  have h4 : 4 ≤ 2 * n := by omega
  rw [Nat.eulerZigzag_def, ← Finset.sum_product', Finset.card_eq_sum_card_fiberwise
    (f := fun σ : Perm (Fin (2 * n)) ↦
      (σ.blockStandardize 0 4 (by omega), σ.blockStandardize (2 * n - 4) 4 (by omega)))
    (t := Perm.upDownPerms 4 ×ˢ Perm.upDownPerms 4) (fun σ hσ ↦ Finset.mem_product.mpr
      ⟨blockStandardize_zero_mem_upDownPerms h4 (Perm.mem_upDownPerms_iff.mp hσ),
        blockStandardize_even_mem_upDownPerms ⟨n - 2, by omega⟩ (by omega)
          (Perm.mem_upDownPerms_iff.mp hσ)⟩)]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  congr 1; ext σ; simp [Finset.mem_filter, mem_prefixSuffixAltSet_iff_of_le h4 h4, Prod.ext_iff]

/-- Class-multiplicity decomposition of `E_{2n}` (`n ≥ 4`) across the 6 equivalence classes
(`4 + 8 + 4 + 4 + 4 + 1 = 25`). -/
theorem eulerZigzag_eq_weighted_sum_prefixSuffixAltSet_four {n : ℕ} (hn : 4 ≤ n) :
    Nat.eulerZigzag (2 * n) =
      4 * (prefixSuffixAltSet pat1324 pat1324 (2 * n)).card +
      8 * (prefixSuffixAltSet pat1423 pat1423 (2 * n)).card +
      4 * (prefixSuffixAltSet pat2413 pat2413 (2 * n)).card +
      4 * (prefixSuffixAltSet pat3412 pat1324 (2 * n)).card +
      4 * (prefixSuffixAltSet pat3412 pat2413 (2 * n)).card +
      (prefixSuffixAltSet pat3412 pat3412 (2 * n)).card := by
  rw [← sum_card_prefixSuffixAltSet_four (by omega : 2 ≤ n), upDownPerms_four_eq]
  rcases pat_ne_pairs with ⟨h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    h12, h13, h14, h15, h23, h24, h25, h34, h35, h45, or_false, not_false_eq_true]
  rcases card_prefixSuffixAltSet_class_1324_1324 hn with ⟨c1a, c1b, c1c⟩
  rcases card_prefixSuffixAltSet_class_1423_1423 hn with ⟨c2a, c2b, c2c, c2d, c2e, c2f, c2g⟩
  rcases card_prefixSuffixAltSet_class_2413_2413 hn with ⟨c3a, c3b, c3c⟩
  rcases card_prefixSuffixAltSet_class_3412_1324 hn with ⟨c4a, c4b, c4c⟩
  rcases card_prefixSuffixAltSet_class_3412_2413 hn with ⟨c5a, c5b, c5c⟩; omega

/-- Exact complement formula for `|A^{3412}_{3412}(2n + 8)|` from the 25-pair partition. -/
theorem card_prefixSuffixAltSet_pat3412_pat3412 (n : ℕ) :
    (prefixSuffixAltSet pat3412 pat3412 (2 * n + 8)).card =
      Nat.eulerZigzag (2 * n + 8) -
        4 * (prefixSuffixAltSet pat1324 pat1324 (2 * n + 8)).card -
        8 * (prefixSuffixAltSet pat1423 pat1423 (2 * n + 8)).card -
        4 * (prefixSuffixAltSet pat2413 pat2413 (2 * n + 8)).card -
        4 * (prefixSuffixAltSet pat3412 pat1324 (2 * n + 8)).card -
        4 * (prefixSuffixAltSet pat3412 pat2413 (2 * n + 8)).card := by
  have h := eulerZigzag_eq_weighted_sum_prefixSuffixAltSet_four (n := n + 4) (by omega)
  rw [show 2 * (n + 4) = 2 * n + 8 by omega] at h; omega

end Papers.arxiv_2502_10727
