module

/- Source paper attribution (adapted work):
Title: Novel Constructions of Words with Strong Avoidance Properties and their
Combinatorial Analysis
Authors: Duaa Abdullah, Jasem Hamoud
Source: arXiv:2505.11403 (v1), https://arxiv.org/abs/2505.11403v1
Copyright: Copyright (c) 2025 Duaa Abdullah, Jasem Hamoud
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Combinatorics.Words.Antipower.Basic
public import PaperLib.Combinatorics.Words.BlockSubstitution.Basic
public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import Mathlib.GroupTheory.Perm.Cycle.Basic

import TauCeti.Data.Nat.Digits

/-!
# Twisted Repetitions, Strong Avoidance, and Cyclic Shift Morphisms

Formalization of Definitions 2.1, 2.2, 2.5, Remark 2.3, and Example 2.4 of Duaa Abdullah and
Jasem Hamoud, *Novel Constructions of Words with Strong Avoidance Properties and their Combinatorial
Analysis* (`arXiv:2505.11403v1`, Section 2.1).

## Main declarations

* `Papers.arxiv_2505_11403.twistedWord`: the $\delta$-twisted finite word $w^{(\delta)}$
  obtained by applying a permutation $\delta$ letterwise to $w$.
* `Papers.arxiv_2505_11403.IsStronglyRepetition`, `Papers.arxiv_2505_11403.IsStronglyFree`,
  `Papers.arxiv_2505_11403.IsStronglyFreeInf`: strongly $(k, \delta)$-repetitions and strong
  $(k, \delta)$-freeness for finite and right-infinite words.
* `Papers.arxiv_2505_11403.isStronglyRepetition_one_perm_iff`,
  `Papers.arxiv_2505_11403.isStronglyFree_one_perm_iff`,
  `Papers.arxiv_2505_11403.isStronglyFreeInf_one_perm_iff`: equivalence at $\delta = 1$ with
  classical $k$-powers and $k$-power-freeness.
* `Papers.arxiv_2505_11403.example_strongly_repetition_fin3`: verification of the
  $(3, \delta)$-repetition $[0, 1, 1, 2, 2, 0]$ over $\mathrm{Fin}\, 3$.
* `Papers.arxiv_2505_11403.cyclicShiftMorphism`, `Papers.arxiv_2505_11403.cyclicShiftWord`:
  the 2-uniform cyclic shift morphism $\psi_{A, \sigma}(a) = a \sigma(a)$ and its infinite
  fixed-point word $W_{A, \sigma, a_0}$, with prefix convergence, binary digit-sum
  characterization, and identification with `TauCeti.thueMorse` on a 2-letter alphabet.

## Source correspondence

Corresponds to Section 2.1 of `full_research_paper.tex`
(`arXiv:2505.11403v1`):
* `\label{defTwisted}` (Definition 2.1): `Papers.arxiv_2505_11403.twistedWord`.
* Definition 2.2: `Papers.arxiv_2505_11403.IsStronglyRepetition`,
  `Papers.arxiv_2505_11403.IsStronglyFree`, `Papers.arxiv_2505_11403.IsStronglyFreeInf`.
* Remark 2.3: `Papers.arxiv_2505_11403.isStronglyRepetition_one_perm_iff`,
  `Papers.arxiv_2505_11403.isStronglyFree_one_perm_iff`,
  `Papers.arxiv_2505_11403.isStronglyFreeInf_one_perm_iff`.
* Example 2.4: `Papers.arxiv_2505_11403.example_strongly_repetition_fin3`.
* Definition 2.5: `Papers.arxiv_2505_11403.cyclicShiftMorphism`,
  `Papers.arxiv_2505_11403.expandWord_cyclicShiftMorphism_injective`,
  `Papers.arxiv_2505_11403.twistedWord_expandWord_cyclicShiftMorphism`,
  `Papers.arxiv_2505_11403.isProlongable_cyclicShiftMorphism`,
  `Papers.arxiv_2505_11403.cyclicShiftWord`,
  `Papers.arxiv_2505_11403.iterWord_cyclicShiftMorphism_eq_infPrefix`,
  `Papers.arxiv_2505_11403.cyclicShiftWord_eq_pow_sum_digits`,
  `Papers.arxiv_2505_11403.cyclicShiftWord_bool_swap`.

## Formalization Notes

None for the definitions and examples in this module.
-/

@[expose] public section

namespace Papers.arxiv_2505_11403

open PaperLib

section TwistedWord

variable {α : Type*}

/-- The `δ`-twisted form `w^{(δ)}` of a finite word `w : List α` under a permutation
`δ : Equiv.Perm α`, obtained by applying `δ` to each symbol of `w`. -/
def twistedWord (δ : Equiv.Perm α) (w : List α) : List α :=
  w.map δ

/-- Definitional unfolding of `Papers.arxiv_2505_11403.twistedWord`. -/
theorem twistedWord_def (δ : Equiv.Perm α) (w : List α) :
    twistedWord δ w = w.map δ := rfl

/-- Twisting the empty word yields the empty word. -/
@[simp, grind =]
theorem twistedWord_nil (δ : Equiv.Perm α) : twistedWord δ ([] : List α) = [] := rfl

/-- Twisting a cons word `a :: w` yields `δ a :: twistedWord δ w`. -/
@[simp, grind =]
theorem twistedWord_cons (δ : Equiv.Perm α) (a : α) (w : List α) :
    twistedWord δ (a :: w) = δ a :: twistedWord δ w := rfl

/-- Twisting commutes with word concatenation. -/
@[simp, grind =]
theorem twistedWord_append (δ : Equiv.Perm α) (u v : List α) :
    twistedWord δ (u ++ v) = twistedWord δ u ++ twistedWord δ v :=
  List.map_append

/-- Twisting preserves word length. -/
@[simp, grind =]
theorem length_twistedWord (δ : Equiv.Perm α) (w : List α) :
    (twistedWord δ w).length = w.length :=
  List.length_map _

/-- Indexing into a twisted word applies `δ` to the corresponding symbol. -/
@[simp, grind =]
theorem getElem_twistedWord (δ : Equiv.Perm α) (w : List α) (i : ℕ)
    (hi : i < (twistedWord δ w).length) :
    (twistedWord δ w)[i] = δ (w[i]'(length_twistedWord δ w ▸ hi)) := by
  simp [twistedWord_def]

/-- Twisting by the identity permutation leaves every word unchanged. -/
@[simp, grind =]
theorem twistedWord_one (w : List α) : twistedWord (1 : Equiv.Perm α) w = w := by
  simp [twistedWord_def]

/-- Iterated twisting composes the permutations. -/
@[simp, grind =]
theorem twistedWord_mul (δ₁ δ₂ : Equiv.Perm α) (w : List α) :
    twistedWord δ₁ (twistedWord δ₂ w) = twistedWord (δ₁ * δ₂) w := by
  simp [twistedWord_def, List.map_map, Function.comp_def]

/-- Twisting by `δ ^ i` equals `i`-fold application of `twistedWord δ`. -/
theorem twistedWord_pow (δ : Equiv.Perm α) (i : ℕ) (w : List α) :
    twistedWord (δ ^ i) w = (twistedWord δ)^[i] w := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Function.iterate_succ_apply', ← ih, twistedWord_mul]

/-- Twisting preserves finite-word powers. -/
theorem isWordPower_twistedWord (δ : Equiv.Perm α) {k : ℕ} {w : List α}
    (h : List.IsWordPower k w) : List.IsWordPower k (twistedWord δ w) :=
  h.map δ

end TwistedWord

section StronglyRepetition

variable {α : Type*}

/-- A finite word `U : List α` is a **strongly `(k, δ)`-repetition** if `U` factors as
`X₀ ++ X₀^{(δ)} ++ ... ++ X₀^{(δ ^ (k - 1))}` for some nonempty block `X₀ : List α` (`|X₀| ≥ 1`).
-/
def IsStronglyRepetition (k : ℕ) (δ : Equiv.Perm α) (U : List α) : Prop :=
  ∃ X₀ : List α, 1 ≤ X₀.length ∧
    U = (List.ofFn fun i : Fin k ↦ twistedWord (δ ^ (i : ℕ)) X₀).flatten

/-- Definitional unfolding of `Papers.arxiv_2505_11403.IsStronglyRepetition`. -/
theorem isStronglyRepetition_def (k : ℕ) (δ : Equiv.Perm α) (U : List α) :
    IsStronglyRepetition k δ U =
      (∃ X₀ : List α, 1 ≤ X₀.length ∧
        U = (List.ofFn fun i : Fin k ↦ twistedWord (δ ^ (i : ℕ)) X₀).flatten) := rfl

/-- Characterization of `Papers.arxiv_2505_11403.IsStronglyRepetition`. -/
@[simp, grind =]
theorem isStronglyRepetition_iff {k : ℕ} {δ : Equiv.Perm α} {U : List α} :
    IsStronglyRepetition k δ U ↔
      ∃ X₀ : List α, 1 ≤ X₀.length ∧
        U = (List.ofFn fun i : Fin k ↦ twistedWord (δ ^ (i : ℕ)) X₀).flatten :=
  Iff.rfl

/-- Over a nonempty alphabet, the empty word is a strongly `(0, δ)`-repetition and no nonempty
word is. -/
theorem isStronglyRepetition_zero_iff [Nonempty α] {δ : Equiv.Perm α} {U : List α} :
    IsStronglyRepetition 0 δ U ↔ U = [] := by
  constructor
  · rintro ⟨_, _, hU⟩
    simpa using hU
  · rintro rfl
    obtain ⟨a⟩ := ‹Nonempty α›
    exact ⟨[a], le_rfl, by simp⟩

/-- Every nonempty finite word is a strongly `(1, δ)`-repetition. -/
theorem isStronglyRepetition_one_iff {δ : Equiv.Perm α} {U : List α} :
    IsStronglyRepetition 1 δ U ↔ 1 ≤ U.length := by
  constructor
  · rintro ⟨X₀, hX₀, rfl⟩
    simpa using hX₀
  · intro hU
    exact ⟨U, hU, by simp⟩

/-- Explicit characterization of strongly `(3, δ)`-repetitions: `U = X₀ ++ X₀^{(δ)} ++ X₀^{(δ^2)}`
with `1 ≤ X₀.length`. -/
theorem isStronglyRepetition_three_iff {δ : Equiv.Perm α} {U : List α} :
    IsStronglyRepetition 3 δ U ↔
      ∃ X₀ : List α, 1 ≤ X₀.length ∧
        U = X₀ ++ twistedWord δ X₀ ++ twistedWord (δ ^ 2) X₀ := by
  constructor
  · rintro ⟨X₀, hX₀, rfl⟩
    refine ⟨X₀, hX₀, ?_⟩
    simp [List.ofFn_succ, List.append_assoc]
  · rintro ⟨X₀, hX₀, rfl⟩
    refine ⟨X₀, hX₀, ?_⟩
    simp [List.ofFn_succ, List.append_assoc]

/-- Any strongly `(k, δ)`-repetition with `1 ≤ k` is nonempty. -/
theorem IsStronglyRepetition.ne_nil {k : ℕ} (hk : 1 ≤ k) {δ : Equiv.Perm α} {U : List α}
    (hU : IsStronglyRepetition k δ U) : U ≠ [] := by
  obtain ⟨X₀, hX₀, rfl⟩ := hU
  intro hnil
  have hlen :
      (List.ofFn fun i : Fin k ↦ twistedWord (δ ^ (i : ℕ)) X₀).flatten.length = k * X₀.length :=
    List.length_flatten_ofFn_of_length_eq fun _ ↦ length_twistedWord _ _
  rw [hnil, List.length_nil] at hlen
  have hpos : 0 < k * X₀.length := Nat.mul_pos hk hX₀
  omega

/-- The length of a strongly `(k, δ)`-repetition is `k * m` for some block length `m ≥ 1`. -/
theorem IsStronglyRepetition.exists_length_eq {k : ℕ} {δ : Equiv.Perm α} {U : List α}
    (hU : IsStronglyRepetition k δ U) : ∃ m : ℕ, 1 ≤ m ∧ U.length = k * m := by
  obtain ⟨X₀, hX₀, rfl⟩ := hU
  exact ⟨X₀.length, hX₀,
    List.length_flatten_ofFn_of_length_eq fun _ ↦ length_twistedWord _ _⟩

/-- Equivalence between `IsStronglyRepetition k δ U` for `δ = 1` and nonempty classical
`k`-powers (`List.IsWordPower k U`). -/
theorem isStronglyRepetition_one_perm_iff {k : ℕ} (hk : 1 ≤ k) {U : List α} :
    IsStronglyRepetition k (1 : Equiv.Perm α) U ↔ U ≠ [] ∧ List.IsWordPower k U := by
  constructor
  · intro hU
    refine ⟨hU.ne_nil hk, ?_⟩
    obtain ⟨X₀, _, rfl⟩ := hU
    refine ⟨X₀, ?_⟩
    have hfn : (fun i : Fin k ↦ twistedWord ((1 : Equiv.Perm α) ^ (i : ℕ)) X₀) = fun _ ↦ X₀ :=
      funext fun _ ↦ by simp
    rw [hfn, List.ofFn_const]
  · rintro ⟨hne, X₀, rfl⟩
    have hX₀ : 1 ≤ X₀.length := by
      by_contra! hlt
      have hnil : X₀ = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      exact hne (by simp)
    refine ⟨X₀, hX₀, ?_⟩
    have hfn : (fun i : Fin k ↦ twistedWord ((1 : Equiv.Perm α) ^ (i : ℕ)) X₀) = fun _ ↦ X₀ :=
      funext fun _ ↦ by simp
    rw [hfn, List.ofFn_const]

/-- Coordinate characterization of `IsStronglyRepetition k δ` on a slice `List.infSlice W r (k * m)`
when `1 ≤ k`. -/
theorem isStronglyRepetition_infSlice_iff {k m r : ℕ} (hk : 1 ≤ k) {δ : Equiv.Perm α}
    {W : ℕ → α} :
    IsStronglyRepetition k δ (List.infSlice W r (k * m)) ↔
      1 ≤ m ∧ ∀ (i : ℕ), i < k → ∀ (j : ℕ), j < m →
        W (r + i * m + j) = (δ ^ i) (W (r + j)) := by
  constructor
  · rintro ⟨X₀, hX₀, hflat⟩
    have hlen : X₀.length = m := by
      have hl := congrArg List.length hflat
      rw [List.length_infSlice,
        List.length_flatten_ofFn_of_length_eq fun _ ↦ length_twistedWord _ _] at hl
      exact Nat.eq_of_mul_eq_mul_left hk hl.symm
    refine ⟨hlen ▸ hX₀, fun i hi j hj ↦ ?_⟩
    have hflat_symm := hflat.symm
    have hblk := List.wordBlock_flatten_ofFn
      (f := fun t : Fin k ↦ twistedWord (δ ^ (t : ℕ)) X₀)
      (fun _ ↦ by rw [length_twistedWord, hlen]) ⟨i, hi⟩
    have hblk0 := List.wordBlock_flatten_ofFn
      (f := fun t : Fin k ↦ twistedWord (δ ^ (t : ℕ)) X₀)
      (fun _ ↦ by rw [length_twistedWord, hlen]) ⟨0, hk⟩
    rw [hflat_symm] at hblk hblk0
    have hij_len : j < (List.wordBlock (List.infSlice W r (k * m)) m i).length := by
      rw [List.length_wordBlock (by rw [List.length_infSlice]; exact Nat.mul_le_mul_right m hi)]
      exact hj
    have h0j_len : j < (List.wordBlock (List.infSlice W r (k * m)) m 0).length := by
      rw [List.length_wordBlock (by rw [List.length_infSlice]; exact Nat.mul_le_mul_right m hk)]
      exact hj
    have h1 : (List.wordBlock (List.infSlice W r (k * m)) m i)[j] = W (r + i * m + j) := by
      rw [List.getElem_wordBlock hij_len, List.getElem_infSlice]
      ring_nf
    have h0 : (List.wordBlock (List.infSlice W r (k * m)) m 0)[j] = W (r + j) := by
      rw [List.getElem_wordBlock h0j_len, List.getElem_infSlice]
      ring_nf
    have hget := congrArg (fun l : List α ↦ l[j]?) hblk
    have hget0 := congrArg (fun l : List α ↦ l[j]?) hblk0
    rw [List.getElem?_eq_getElem hij_len, h1, List.getElem?_eq_getElem
      (by rw [length_twistedWord, hlen]; exact hj), getElem_twistedWord] at hget
    rw [List.getElem?_eq_getElem h0j_len, h0, List.getElem?_eq_getElem
      (by rw [length_twistedWord, hlen]; exact hj)] at hget0
    simp only [pow_zero, twistedWord_one, Option.some.injEq] at hget0
    simp only [Option.some.injEq] at hget
    rw [hget, ← hget0]
  · rintro ⟨hm, hcoord⟩
    refine ⟨List.infSlice W r m, by simpa using hm, ?_⟩
    refine List.ext_getElem ?_ fun idx hidx₁ hidx₂ ↦ ?_
    · rw [List.length_infSlice,
        List.length_flatten_ofFn_of_length_eq (n := m) fun _ ↦ by simp]
    · have hidx_lt : idx < k * m := by simpa using hidx₁
      have hdiv : idx / m < k := (Nat.div_lt_iff_lt_mul hm).2 (mul_comm k m ▸ hidx_lt)
      have hmod : idx % m < m := Nat.mod_lt idx hm
      have hblk := List.wordBlock_flatten_ofFn (n := m)
        (f := fun t : Fin k ↦ twistedWord (δ ^ (t : ℕ)) (List.infSlice W r m))
        (fun _ ↦ by simp) ⟨idx / m, hdiv⟩
      have hget_blk :
          (List.wordBlock
            (List.ofFn fun t : Fin k ↦ twistedWord (δ ^ (t : ℕ)) (List.infSlice W r m)).flatten
            m (idx / m))[idx % m]'(by
              rw [hblk, length_twistedWord, List.length_infSlice]; exact hmod) =
            (List.ofFn fun t : Fin k ↦ twistedWord (δ ^ (t : ℕ))
              (List.infSlice W r m)).flatten[idx] := by
        rw [List.getElem_wordBlock]
        congr 1
        rw [mul_comm]
        exact Nat.div_add_mod idx m
      rw [List.getElem_infSlice, ← hget_blk]
      have hget_rhs :
          (List.wordBlock
            (List.ofFn fun t : Fin k ↦ twistedWord (δ ^ (t : ℕ)) (List.infSlice W r m)).flatten
            m (idx / m))[idx % m]'(by
              rw [hblk, length_twistedWord, List.length_infSlice]; exact hmod) =
            (δ ^ (idx / m)) (W (r + idx % m)) := by
        have h' := congrArg (fun l : List α ↦ l[idx % m]?) hblk
        have hlt1 : idx % m < (List.wordBlock
            (List.ofFn fun t : Fin k ↦ twistedWord (δ ^ (t : ℕ)) (List.infSlice W r m)).flatten
            m (idx / m)).length := by
          rw [hblk, length_twistedWord, List.length_infSlice]; exact hmod
        have hlt2 : idx % m < (twistedWord (δ ^ (idx / m)) (List.infSlice W r m)).length := by
          rw [length_twistedWord, List.length_infSlice]; exact hmod
        rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2,
          getElem_twistedWord, List.getElem_infSlice] at h'
        exact Option.some.inj h'
      rw [hget_rhs]
      have hidx_eq : r + idx = r + (idx / m) * m + idx % m := by
        have := Nat.div_add_mod idx m
        rw [mul_comm] at this
        omega
      rw [hidx_eq]
      exact hcoord (idx / m) hdiv (idx % m) hmod

/-- Stepwise characterization of strongly `(3, δ)`-repetitions in a slice
`List.infSlice W r (3 * m)`: for `1 ≤ m`, `List.infSlice W r (3 * m)` is a strongly
`(3, δ)`-repetition iff `W (n + m) = δ (W n)` for all `r ≤ n < r + 2 * m`. -/
theorem isStronglyRepetition_three_infSlice_iff {m r : ℕ} {δ : Equiv.Perm α} {W : ℕ → α} :
    IsStronglyRepetition 3 δ (List.infSlice W r (3 * m)) ↔
      1 ≤ m ∧ ∀ n : ℕ, r ≤ n → n < r + 2 * m → W (n + m) = δ (W n) := by
  rw [isStronglyRepetition_infSlice_iff (by decide : 1 ≤ 3)]
  constructor
  · rintro ⟨hm, hcoord⟩
    refine ⟨hm, fun n hr hn ↦ ?_⟩
    by_cases hlt : n < r + m
    · have h1 := hcoord 1 (by decide) (n - r) (by omega)
      rw [pow_one, show r + 1 * m + (n - r) = n + m by omega,
        show r + (n - r) = n by omega] at h1
      exact h1
    · have h1 := hcoord 1 (by decide) (n - (r + m)) (by omega)
      have h2 := hcoord 2 (by decide) (n - (r + m)) (by omega)
      rw [pow_one, show r + 1 * m + (n - (r + m)) = n by omega] at h1
      rw [pow_two, Equiv.Perm.mul_apply,
        show r + 2 * m + (n - (r + m)) = n + m by omega] at h2
      rw [h2, h1]
  · rintro ⟨hm, hstep⟩
    refine ⟨hm, fun i hi j hj ↦ ?_⟩
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi_cases with rfl | rfl | rfl
    · simp
    · rw [pow_one, show r + 1 * m + j = r + j + m by omega]
      exact hstep (r + j) (by omega) (by omega)
    · have h1 := hstep (r + j) (by omega) (by omega)
      have h2 := hstep (r + j + m) (by omega) (by omega)
      rw [pow_two, Equiv.Perm.mul_apply, ← h1,
        show r + 2 * m + j = r + j + m + m by omega]
      exact h2

/-- A finite word `w : List α` is **strongly `(k, δ)`-free** if it contains no strongly
`(k, δ)`-repetition as a contiguous factor (infix). -/
def IsStronglyFree (k : ℕ) (δ : Equiv.Perm α) (w : List α) : Prop :=
  ∀ U : List α, U <:+: w → ¬ IsStronglyRepetition k δ U

/-- Definitional unfolding of `Papers.arxiv_2505_11403.IsStronglyFree`. -/
theorem isStronglyFree_def (k : ℕ) (δ : Equiv.Perm α) (w : List α) :
    IsStronglyFree k δ w = (∀ U : List α, U <:+: w → ¬ IsStronglyRepetition k δ U) := rfl

/-- Characterization of `Papers.arxiv_2505_11403.IsStronglyFree`. -/
@[simp, grind =]
theorem isStronglyFree_iff {k : ℕ} {δ : Equiv.Perm α} {w : List α} :
    IsStronglyFree k δ w ↔ ∀ U : List α, U <:+: w → ¬ IsStronglyRepetition k δ U :=
  Iff.rfl

/-- An infinite word `W : ℕ → α` is **strongly `(k, δ)`-free** if no factor of `W` is a strongly
`(k, δ)`-repetition. -/
def IsStronglyFreeInf (k : ℕ) (δ : Equiv.Perm α) (W : ℕ → α) : Prop :=
  ∀ U : List α, List.IsFactorOfInf U W → ¬ IsStronglyRepetition k δ U

/-- Definitional unfolding of `Papers.arxiv_2505_11403.IsStronglyFreeInf`. -/
theorem isStronglyFreeInf_def (k : ℕ) (δ : Equiv.Perm α) (W : ℕ → α) :
    IsStronglyFreeInf k δ W =
      (∀ U : List α, List.IsFactorOfInf U W → ¬ IsStronglyRepetition k δ U) := rfl

/-- Characterization of `Papers.arxiv_2505_11403.IsStronglyFreeInf`. -/
@[simp, grind =]
theorem isStronglyFreeInf_iff {k : ℕ} {δ : Equiv.Perm α} {W : ℕ → α} :
    IsStronglyFreeInf k δ W ↔
      ∀ U : List α, List.IsFactorOfInf U W → ¬ IsStronglyRepetition k δ U :=
  Iff.rfl

/-- Characterization of `IsStronglyFreeInf` via `InfiniteWord.oneSidedWordFactors`. -/
theorem isStronglyFreeInf_iff_oneSidedWordFactors {k : ℕ} {δ : Equiv.Perm α} {W : ℕ → α} :
    IsStronglyFreeInf k δ W ↔
      ∀ U ∈ InfiniteWord.oneSidedWordFactors W, ¬ IsStronglyRepetition k δ U := by
  simp only [isStronglyFreeInf_iff, InfiniteWord.mem_oneSidedWordFactors_iff_isFactorOfInf]

/-- Equivalence of strong `(k, 1)`-freeness on finite words with classical `k`-power-freeness. -/
theorem isStronglyFree_one_perm_iff {k : ℕ} (hk : 1 ≤ k) {w : List α} :
    IsStronglyFree k (1 : Equiv.Perm α) w ↔
      ∀ U : List α, U <:+: w → U ≠ [] → ¬ List.IsWordPower k U := by
  simp only [isStronglyFree_iff, isStronglyRepetition_one_perm_iff hk, not_and]

/-- Equivalence of strong `(k, 1)`-freeness on infinite words with classical `k`-power-freeness. -/
theorem isStronglyFreeInf_one_perm_iff {k : ℕ} (hk : 1 ≤ k) {W : ℕ → α} :
    IsStronglyFreeInf k (1 : Equiv.Perm α) W ↔
      ∀ U : List α, List.IsFactorOfInf U W → U ≠ [] → ¬ List.IsWordPower k U := by
  simp only [isStronglyFreeInf_iff, isStronglyRepetition_one_perm_iff hk, not_and]

/-- Over `Fin 3` with the cyclic shift `δ(x) = x + 1`, the word `[0, 1, 1, 2, 2, 0]` is a
strongly `(3, δ)`-repetition of block length `2` generated by `[0, 1]`. -/
theorem example_strongly_repetition_fin3 :
    IsStronglyRepetition 3 (Equiv.addRight (1 : Fin 3)) ([0, 1, 1, 2, 2, 0] : List (Fin 3)) := by
  rw [isStronglyRepetition_three_iff]
  refine ⟨[0, 1], by decide, ?_⟩
  decide

end StronglyRepetition

section CyclicShiftMorphism

variable {α : Type*}

/-- The 2-uniform **cyclic shift morphism** `ψ_{A, σ}` associated to a permutation
`σ : Equiv.Perm α`, mapping each letter `a` to the length-`2` block `[a, σ a]`. -/
def cyclicShiftMorphism (σ : Equiv.Perm α) : TauCeti.UniformMorphism 2 α where
  block a d := if (d : ℕ) = 0 then a else σ a

/-- Definitional unfolding of `Papers.arxiv_2505_11403.cyclicShiftMorphism`. -/
theorem cyclicShiftMorphism_def (σ : Equiv.Perm α) :
    cyclicShiftMorphism σ = ⟨fun a d ↦ if (d : ℕ) = 0 then a else σ a⟩ := rfl

/-- On digit `0`, `cyclicShiftMorphism σ` preserves the letter `a`. -/
@[simp, grind =]
theorem cyclicShiftMorphism_block_zero (σ : Equiv.Perm α) (a : α) :
    (cyclicShiftMorphism σ).block a 0 = a := rfl

/-- On digit `1`, `cyclicShiftMorphism σ` applies `σ` to `a`. -/
@[simp, grind =]
theorem cyclicShiftMorphism_block_one (σ : Equiv.Perm α) (a : α) :
    (cyclicShiftMorphism σ).block a 1 = σ a := rfl

/-- The single-letter block of `cyclicShiftMorphism σ` at `a` is `[a, σ a]`. -/
@[simp, grind =]
theorem cyclicShiftMorphism_wordBlock (σ : Equiv.Perm α) (a : α) :
    (cyclicShiftMorphism σ).wordBlock a = [a, σ a] := by
  simp [TauCeti.UniformMorphism.wordBlock_def, List.finRange_succ, cyclicShiftMorphism]

/-- Word expansion under `cyclicShiftMorphism σ` is injective on `List α`. -/
theorem expandWord_cyclicShiftMorphism_injective (σ : Equiv.Perm α) :
    Function.Injective (cyclicShiftMorphism σ).expandWord := by
  intro w₁
  induction w₁ with
  | nil =>
    rintro (_ | ⟨b, w₂⟩) h
    · rfl
    · simp [TauCeti.UniformMorphism.expandWord_nil, TauCeti.UniformMorphism.expandWord_cons] at h
  | cons a w₁ ih =>
    rintro (_ | ⟨b, w₂⟩) h
    · simp [TauCeti.UniformMorphism.expandWord_nil, TauCeti.UniformMorphism.expandWord_cons] at h
    · simp only [TauCeti.UniformMorphism.expandWord_cons, cyclicShiftMorphism_wordBlock,
        List.cons_append, List.cons.injEq] at h
      exact List.cons_eq_cons.mpr ⟨h.1, ih h.2.2⟩

/-- When permutations `σ` and `δ` commute, `twistedWord δ` commutes with word expansion under
`cyclicShiftMorphism σ`. -/
theorem twistedWord_expandWord_cyclicShiftMorphism {σ δ : Equiv.Perm α} (hcomm : Commute σ δ)
    (w : List α) :
    twistedWord δ ((cyclicShiftMorphism σ).expandWord w) =
      (cyclicShiftMorphism σ).expandWord (twistedWord δ w) := by
  induction w with
  | nil => simp [TauCeti.UniformMorphism.expandWord_nil]
  | cons a w ih =>
    have hδσ : δ (σ a) = σ (δ a) := by
      simpa only [Equiv.Perm.mul_apply] using congrArg (fun π : Equiv.Perm α ↦ π a) hcomm.symm.eq
    simp [TauCeti.UniformMorphism.expandWord_cons, ih, hδσ]

/-- Every cyclic shift morphism `cyclicShiftMorphism σ` is prolongable at every initial symbol
`a₀ : α`. -/
theorem isProlongable_cyclicShiftMorphism (σ : Equiv.Perm α) (a₀ : α) :
    (cyclicShiftMorphism σ).IsProlongable a₀ :=
  (TauCeti.UniformMorphism.isProlongable_iff _ _).mpr rfl

/-- The infinite word `W_{A, σ, a₀}` generated by iterating the cyclic shift morphism
`cyclicShiftMorphism σ` starting from `a₀ : α`. -/
def cyclicShiftWord (σ : Equiv.Perm α) (a₀ : α) : ℕ → α :=
  (cyclicShiftMorphism σ).fixedPoint a₀

/-- Definitional unfolding of `Papers.arxiv_2505_11403.cyclicShiftWord`. -/
theorem cyclicShiftWord_def (σ : Equiv.Perm α) (a₀ : α) :
    cyclicShiftWord σ a₀ = (cyclicShiftMorphism σ).fixedPoint a₀ := rfl

/-- The initial symbol of `cyclicShiftWord σ a₀` at index `0` is `a₀`. -/
@[simp, grind =]
theorem cyclicShiftWord_zero (σ : Equiv.Perm α) (a₀ : α) :
    cyclicShiftWord σ a₀ 0 = a₀ :=
  (cyclicShiftMorphism σ).fixedPoint_zero a₀

/-- Even-index recurrence `W (2 * n) = W n` for `cyclicShiftWord σ a₀`. -/
@[simp, grind =]
theorem cyclicShiftWord_two_mul (σ : Equiv.Perm α) (a₀ : α) (n : ℕ) :
    cyclicShiftWord σ a₀ (2 * n) = cyclicShiftWord σ a₀ n := by
  rw [cyclicShiftWord_def]
  simpa using (isProlongable_cyclicShiftMorphism σ a₀).fixedPoint_mul_add (by decide) 0 n

/-- Odd-index recurrence `W (2 * n + 1) = σ (W n)` for `cyclicShiftWord σ a₀`. -/
@[simp, grind =]
theorem cyclicShiftWord_two_mul_add_one (σ : Equiv.Perm α) (a₀ : α) (n : ℕ) :
    cyclicShiftWord σ a₀ (2 * n + 1) = σ (cyclicShiftWord σ a₀ n) := by
  rw [cyclicShiftWord_def]
  simpa using (isProlongable_cyclicShiftMorphism σ a₀).fixedPoint_mul_add (by decide) 1 n

/-- Prefix convergence: the `n`-th iterate `ψ_{A, σ}^n(a₀)` coincides with the length-`2 ^ n`
prefix of `cyclicShiftWord σ a₀`. -/
theorem iterWord_cyclicShiftMorphism_eq_infPrefix (σ : Equiv.Perm α) (a₀ : α) (n : ℕ) :
    (cyclicShiftMorphism σ).iterWord a₀ n = List.infPrefix (cyclicShiftWord σ a₀) (2 ^ n) := by
  rw [(isProlongable_cyclicShiftMorphism σ a₀).iterWord_eq_map_range (by decide) n,
    List.infPrefix_def, cyclicShiftWord_def]

/-- Binary digit-sum closed form: `cyclicShiftWord σ a₀ n = (σ ^ s₂(n)) a₀`, where `s₂(n)` is
the sum of the binary digits of `n`. -/
theorem cyclicShiftWord_eq_pow_sum_digits (σ : Equiv.Perm α) (a₀ : α) (n : ℕ) :
    cyclicShiftWord σ a₀ n = (σ ^ (Nat.digits 2 n).sum) a₀ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide)
      rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
      · have hdig : (Nat.digits 2 n).sum = (Nat.digits 2 (n / 2)).sum := by
          have h := Nat.sum_digits_add_mul (b := 2) (j := 0) (by decide) (n / 2)
          rw [zero_add, zero_add, show 2 * (n / 2) = n by omega] at h
          exact h
        rw [hdig]
        conv_lhs => rw [show n = 2 * (n / 2) by omega, cyclicShiftWord_two_mul, ih (n / 2) hlt]
      · have hdig : (Nat.digits 2 n).sum = 1 + (Nat.digits 2 (n / 2)).sum := by
          have h := Nat.sum_digits_add_mul (b := 2) (j := 1) (by decide) (n / 2)
          rw [show 1 + 2 * (n / 2) = n by omega] at h
          exact h
        rw [hdig, add_comm, pow_succ', Equiv.Perm.mul_apply]
        conv_lhs =>
          rw [show n = 2 * (n / 2) + 1 by omega, cyclicShiftWord_two_mul_add_one, ih (n / 2) hlt]

/-- On `Bool` with transposition `Equiv.swap false true`, `cyclicShiftMorphism` coincides with
`TauCeti.thueMorseMorphism`. -/
theorem cyclicShiftMorphism_bool_swap :
    cyclicShiftMorphism (Equiv.swap false true) = TauCeti.thueMorseMorphism := by
  ext b d
  fin_cases d <;> cases b <;>
    simp [cyclicShiftMorphism_block_zero, cyclicShiftMorphism_block_one,
      TauCeti.thueMorseMorphism_block_zero, TauCeti.thueMorseMorphism_block_one]

/-- On `Bool` with transposition `Equiv.swap false true` starting from `false`, `cyclicShiftWord`
equals `TauCeti.thueMorse`. -/
theorem cyclicShiftWord_bool_swap :
    cyclicShiftWord (Equiv.swap false true) false = TauCeti.thueMorse := by
  rw [cyclicShiftWord_def, cyclicShiftMorphism_bool_swap, TauCeti.fixedPoint_thueMorseMorphism]

/-- Intended-domain witness: on `Fin 3`, `σ = Equiv.addRight (1 : Fin 3)` is a single-cycle
permutation on `Set.univ`, giving a 3-letter cyclic shift word. -/
theorem isCycleOn_addRight_one_fin3 :
    (Equiv.addRight (1 : Fin 3)).IsCycleOn Set.univ := by
  refine ⟨(Equiv.addRight (1 : Fin 3)).bijective.bijOn_univ, fun {x} _ {y} _ ↦ ?_⟩
  fin_cases x <;> fin_cases y
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩

end CyclicShiftMorphism

end Papers.arxiv_2505_11403
