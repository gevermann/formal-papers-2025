module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pablo Serra, "On the Number of Words of Length $N$ over a Three-Letter Alphabet",
arXiv:2512.22362 (v3), https://arxiv.org/abs/2512.22362v3. Original paper copyright (c) 2026
Pablo Serra, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2512_22362.MultinomialProfiles

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Three-Letter Word Extension Transition Rules

This module formalizes the word-level three-letter block extension symmetry rules described in
Section 2.2 (lines 380–385) and Section 2.3 (lines 538–546 of `SERRA-three_letters_alphabet.tex`)
of Pablo Serra's paper *On the Number of Words of Length $N$ over a Three-Letter Alphabet*
(`arXiv:2512.22362v3`).

## Main declarations

* `Papers.arxiv_2512_22362.appendThree`: extend a `3 * n`-letter word by a three-letter block
  `u : Fin 3 → Fin 3`.
* `Papers.arxiv_2512_22362.one_absent_iff_isProfileD`,
  `Papers.arxiv_2512_22362.threeLetter_block_trichotomy`: characterization of three-letter
  blocks with one absent letter and exhaustive three-way block classification.
* `Papers.arxiv_2512_22362.threeLetter_extension_same`,
  `Papers.arxiv_2512_22362.threeLetter_extension_allDiff`,
  `Papers.arxiv_2512_22362.threeLetter_extension_oneAbsent`,
  `Papers.arxiv_2512_22362.threeLetter_extension_D_reachable`: exact class-transition laws under
  appending three letters (lines 380–385 and 538–546).

## Source correspondence

* Section 2.2 (lines 380–385) and Section 2.3 (lines 538–546):
  `Papers.arxiv_2512_22362.appendThree`,
  `Papers.arxiv_2512_22362.one_absent_iff_isProfileD`,
  `Papers.arxiv_2512_22362.threeLetter_block_trichotomy`,
  `Papers.arxiv_2512_22362.threeLetter_extension_same`,
  `Papers.arxiv_2512_22362.threeLetter_extension_allDiff`,
  `Papers.arxiv_2512_22362.threeLetter_extension_oneAbsent`,
  `Papers.arxiv_2512_22362.threeLetter_extension_D_reachable`.
-/

namespace Papers.arxiv_2512_22362

public section

/-! ### Three-letter word extension symmetry (Section 2.2, 380–385; Section 2.3, 538–546) -/

/-- Append a three-letter block `u : Fin 3 → Fin 3` to a word `w : Fin (3 * n) → Fin 3`,
producing a word of length `3 * (n + 1)`. -/
def appendThree {n : ℕ} (w : Fin (3 * n) → Fin 3) (u : Fin 3 → Fin 3) :
    Fin (3 * (n + 1)) → Fin 3 :=
  fun j ↦ if hj : (j : ℕ) < 3 * n then w ⟨j, hj⟩ else u ⟨(j : ℕ) - 3 * n, by omega⟩

/-- Unfolding formula for `appendThree`. -/
theorem appendThree_def {n : ℕ} (w : Fin (3 * n) → Fin 3) (u : Fin 3 → Fin 3) :
    appendThree w u =
      fun j : Fin (3 * (n + 1)) ↦
        if hj : (j : ℕ) < 3 * n then w ⟨j, hj⟩ else u ⟨(j : ℕ) - 3 * n, by omega⟩ := by
  rfl

/-- Appending three letters adds the letter counts of `u` to those of `w`. -/
@[simp, grind =]
theorem letterCount_appendThree {n : ℕ} (w : Fin (3 * n) → Fin 3) (u : Fin 3 → Fin 3)
    (i : Fin 3) :
    letterCount (appendThree w u) i = letterCount w i + letterCount u i := by
  classical
  let e :
      { j : Fin (3 * (n + 1)) // appendThree w u j = i } ≃
        { a : Fin (3 * n) // w a = i } ⊕ { b : Fin 3 // u b = i } :=
    { toFun := fun j ↦
        if hj : (j.1 : ℕ) < 3 * n then
          Sum.inl ⟨⟨j.1, hj⟩, by
            have hj2 : (if hj' : (j.1 : ℕ) < 3 * n then w ⟨j.1, hj'⟩
                else u ⟨(j.1 : ℕ) - 3 * n, by omega⟩) = i := by
              simpa [appendThree_def] using j.2
            rwa [dite_eq_left hj] at hj2⟩
        else
          Sum.inr ⟨⟨(j.1 : ℕ) - 3 * n, by omega⟩, by
            have hj2 : (if hj' : (j.1 : ℕ) < 3 * n then w ⟨j.1, hj'⟩
                else u ⟨(j.1 : ℕ) - 3 * n, by omega⟩) = i := by
              simpa [appendThree_def] using j.2
            rwa [dite_eq_right hj] at hj2⟩
      invFun := fun s ↦ match s with
        | Sum.inl a => ⟨⟨a.1, by omega⟩, by
            have hlt : ((⟨a.1, by omega⟩ : Fin (3 * (n + 1))) : ℕ) < 3 * n := a.1.isLt
            rw [appendThree_def]
            dsimp only
            rw [dite_eq_left hlt]
            exact a.2⟩
        | Sum.inr b => ⟨⟨3 * n + b.1, by omega⟩, by
            have hge : ¬ ((⟨3 * n + b.1, by omega⟩ : Fin (3 * (n + 1))) : ℕ) < 3 * n := by
              dsimp; omega
            rw [appendThree_def]
            dsimp only
            rw [dite_eq_right hge]
            have hb : (⟨((⟨3 * n + b.1, by omega⟩ : Fin (3 * (n + 1))) : ℕ) - 3 * n,
                by omega⟩ : Fin 3) = b.1 := by
              ext; dsimp; omega
            rw [hb]; exact b.2⟩
      left_inv := fun j ↦ by
        dsimp only
        by_cases hj : (j.1 : ℕ) < 3 * n
        · simp [hj]
        · rw [dite_eq_right hj]
          apply Subtype.ext; apply Fin.ext; dsimp; omega
      right_inv := fun s ↦ by
        rcases s with a | b
        · have ha : a.1.1 < 3 * n := a.1.isLt
          simp [ha]
        · have hge : ¬ (3 * n + b.1.1 < 3 * n) := by omega
          simp only [dite_eq_right hge, Sum.inr.injEq]
          apply Subtype.ext; apply Fin.ext; dsimp; omega }
  have hcard (N m : ℕ) (f : Fin N → Fin m) (c : Fin m) :
      letterCount f c = Fintype.card { j : Fin N // f j = c } := by
    rw [letterCount_def, Fintype.card_subtype]
  rw [hcard, hcard, hcard, Fintype.card_congr e, Fintype.card_sum]

/-- When all three appended letters are identical, `appendThree w u` preserves each of the four
classes `A, B, C, D` (Section 2.2, line 382; Section 2.3, line 542). -/
theorem threeLetter_extension_same {n : ℕ} (w : Fin (3 * n) → Fin 3) {u : Fin 3 → Fin 3}
    (hsame : u 0 = u 1 ∧ u 1 = u 2) :
    (IsCaseA w → IsCaseA (appendThree w u)) ∧
    (IsCaseB w → IsCaseB (appendThree w u)) ∧
    (IsCaseC w → IsCaseC (appendThree w u)) ∧
    (IsCaseD w → IsCaseD (appendThree w u)) := by
  have hdiv3 : ∀ i : Fin 3, 3 ∣ letterCount u i := fun i ↦ by
    have h012 : letterCount u (u 0) = 3 := by
      rw [letterCount_def, Finset.card_eq_three]
      refine ⟨0, 1, 2, by decide, by decide, by decide, ?_⟩
      ext j
      fin_cases j <;> simp [hsame.1, hsame.2]
    have hsum : letterCount u 0 + letterCount u 1 + letterCount u 2 = 3 := by
      simpa only [Fin.sum_univ_three] using sum_letterCount u
    have hle012 : ∀ a : Fin 3, letterCount u a = 3 → ∀ b : Fin 3, b ≠ a → letterCount u b = 0 := by
      intro a ha b hba
      fin_cases a <;> fin_cases b <;>
        first
        | exact absurd rfl hba
        | exact Nat.eq_zero_of_le_zero (by
            have : letterCount u 0 + letterCount u 1 + letterCount u 2 = 3 := hsum
            dsimp at ha ⊢
            omega)
    have hu0 : (u 0 : ℕ) < 3 := (u 0).isLt
    interval_cases h0val : (u 0 : ℕ)
    · have hu0eq : u 0 = 0 := Fin.ext h0val
      rw [hu0eq] at h012
      fin_cases i
      · exact ⟨1, by simpa using h012⟩
      · exact ⟨0, by simpa using hle012 0 h012 1 (by decide)⟩
      · exact ⟨0, by simpa using hle012 0 h012 2 (by decide)⟩
    · have hu0eq : u 0 = 1 := Fin.ext h0val
      rw [hu0eq] at h012
      fin_cases i
      · exact ⟨0, by simpa using hle012 1 h012 0 (by decide)⟩
      · exact ⟨1, by simpa using h012⟩
      · exact ⟨0, by simpa using hle012 1 h012 2 (by decide)⟩
    · have hu0eq : u 0 = 2 := Fin.ext h0val
      rw [hu0eq] at h012
      fin_cases i
      · exact ⟨0, by simpa using hle012 2 h012 0 (by decide)⟩
      · exact ⟨0, by simpa using hle012 2 h012 1 (by decide)⟩
      · exact ⟨1, by simpa using h012⟩
  refine ⟨fun hA ↦ ?_, fun hB ↦ ?_, fun hC ↦ ?_, fun hD ↦ ?_⟩
  · rw [isCaseA_iff] at hA ⊢
    intro i
    rw [letterCount_appendThree]
    exact Nat.dvd_add (hA i) (hdiv3 i)
  · rw [isCaseB_iff] at hB ⊢
    intro i
    rw [letterCount_appendThree]
    obtain ⟨k, hk⟩ := hdiv3 i
    have := hB i
    omega
  · rw [isCaseC_iff] at hC ⊢
    intro i
    rw [letterCount_appendThree]
    obtain ⟨k, hk⟩ := hdiv3 i
    have := hC i
    omega
  · rw [isCaseD_iff] at hD ⊢
    intro i j hij
    dsimp only at hij
    rw [letterCount_appendThree, letterCount_appendThree] at hij
    obtain ⟨k₁, hk₁⟩ := hdiv3 i
    obtain ⟨k₂, hk₂⟩ := hdiv3 j
    apply hD
    dsimp only
    omega

/-- When all three appended letters are distinct, `appendThree w u` induces the cycle
`A → B → C → A` and preserves `D` (Section 2.2, line 383; Section 2.3, line 543). -/
theorem threeLetter_extension_allDiff {n : ℕ} (w : Fin (3 * n) → Fin 3) {u : Fin 3 → Fin 3}
    (hdiff : Function.Injective u) :
    (IsCaseA w → IsCaseB (appendThree w u)) ∧
    (IsCaseB w → IsCaseC (appendThree w u)) ∧
    (IsCaseC w → IsCaseA (appendThree w u)) ∧
    (IsCaseD w → IsCaseD (appendThree w u)) := by
  have hbij : Function.Bijective u := (Fintype.bijective_iff_injective_and_card u).mpr ⟨hdiff, rfl⟩
  have hcnt : ∀ i : Fin 3, letterCount u i = 1 := fun i ↦ by
    obtain ⟨j, hj⟩ := hbij.surjective i
    rw [letterCount_def, Finset.card_eq_one]
    refine ⟨j, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hx ↦ hdiff (hx.trans hj.symm), fun hx ↦ hx ▸ hj⟩
  refine ⟨fun hA ↦ ?_, fun hB ↦ ?_, fun hC ↦ ?_, fun hD ↦ ?_⟩
  · rw [isCaseA_iff] at hA
    rw [isCaseB_iff]
    intro i
    rw [letterCount_appendThree, hcnt i]
    have := Nat.mod_eq_zero_of_dvd (hA i)
    omega
  · rw [isCaseB_iff] at hB
    rw [isCaseC_iff]
    intro i
    rw [letterCount_appendThree, hcnt i]
    have := hB i
    omega
  · rw [isCaseC_iff] at hC
    rw [isCaseA_iff]
    intro i
    rw [letterCount_appendThree, hcnt i]
    have := hC i
    exact Nat.dvd_of_mod_eq_zero (by omega)
  · rw [isCaseD_iff] at hD ⊢
    intro i j hij
    dsimp only at hij
    rw [letterCount_appendThree, letterCount_appendThree, hcnt i, hcnt j] at hij
    apply hD
    dsimp only
    omega

/-- A three-letter word `u : Fin 3 → Fin 3` misses a unique letter of the alphabet `Fin 3` if and
only if its letter-count profile belongs to Case `D` (counts `(2, 1, 0)` up to permutation). -/
theorem one_absent_iff_isProfileD (u : Fin 3 → Fin 3) :
    (∃! a : Fin 3, ∀ j : Fin 3, u j ≠ a) ↔ IsProfileD (letterCount u) := by
  have heq : (∃! a : Fin 3, ∀ j : Fin 3, u j ≠ a) ↔
      ∃ a : Fin 3, (∀ j : Fin 3, u j ≠ a) ∧ ∀ b : Fin 3, (∀ j : Fin 3, u j ≠ b) → b = a :=
    Iff.rfl
  have hinj : IsProfileD (letterCount u) ↔
      ∀ i j : Fin 3, letterCount u i % 3 = letterCount u j % 3 → i = j :=
    isProfileD_iff (letterCount u)
  rw [heq, hinj]
  have hdec : ∀ v : Fin 3 → Fin 3,
      (∃ a : Fin 3, (∀ j : Fin 3, v j ≠ a) ∧ ∀ b : Fin 3, (∀ j : Fin 3, v j ≠ b) → b = a) ↔
        ∀ i j : Fin 3, letterCount v i % 3 = letterCount v j % 3 → i = j := by
    decide
  exact hdec u

/-- Exhaustive three-way classification of three-letter blocks `u : Fin 3 → Fin 3` matching the
three itemize cases of Section 2.2 (lines 381–385) and Section 2.3 (lines 541–545): either all
three letters are identical, all three letters are distinct, or exactly one letter is absent. -/
theorem threeLetter_block_trichotomy (u : Fin 3 → Fin 3) :
    (u 0 = u 1 ∧ u 1 = u 2) ∨ Function.Injective u ∨ (∃! a : Fin 3, ∀ j : Fin 3, u j ≠ a) := by
  have heq : (∃! a : Fin 3, ∀ j : Fin 3, u j ≠ a) ↔
      ∃ a : Fin 3, (∀ j : Fin 3, u j ≠ a) ∧ ∀ b : Fin 3, (∀ j : Fin 3, u j ≠ b) → b = a :=
    Iff.rfl
  have hinj : Function.Injective u ↔ ∀ i j : Fin 3, u i = u j → i = j := Iff.rfl
  rw [heq, hinj]
  have hdec : ∀ v : Fin 3 → Fin 3,
      (v 0 = v 1 ∧ v 1 = v 2) ∨ (∀ i j : Fin 3, v i = v j → i = j) ∨
        ∃ a : Fin 3, (∀ j : Fin 3, v j ≠ a) ∧ ∀ b : Fin 3, (∀ j : Fin 3, v j ≠ b) → b = a := by
    decide
  exact hdec u

/-- When exactly one letter is absent from the three-letter block `u`, `appendThree w u` sends
`A`, `B`, and `C` into `D` (Section 2.2, line 384; Section 2.3, line 544). -/
theorem threeLetter_extension_oneAbsent {n : ℕ} (w : Fin (3 * n) → Fin 3) {u : Fin 3 → Fin 3}
    (hu : ∃! a : Fin 3, ∀ j : Fin 3, u j ≠ a) :
    (IsCaseA w → IsCaseD (appendThree w u)) ∧
    (IsCaseB w → IsCaseD (appendThree w u)) ∧
    (IsCaseC w → IsCaseD (appendThree w u)) := by
  have hprof : Function.Injective (fun i : Fin 3 ↦ letterCount u i % 3) := by
    rw [← isProfileD_iff, ← one_absent_iff_isProfileD]
    exact hu
  refine ⟨fun hA ↦ ?_, fun hB ↦ ?_, fun hC ↦ ?_⟩
  · rw [isCaseA_iff] at hA
    rw [isCaseD_iff]
    intro i j hij
    dsimp only at hij
    rw [letterCount_appendThree, letterCount_appendThree] at hij
    have hi := Nat.mod_eq_zero_of_dvd (hA i)
    have hj := Nat.mod_eq_zero_of_dvd (hA j)
    apply hprof
    dsimp only
    omega
  · rw [isCaseB_iff] at hB
    rw [isCaseD_iff]
    intro i j hij
    dsimp only at hij
    rw [letterCount_appendThree, letterCount_appendThree] at hij
    have hi := hB i
    have hj := hB j
    apply hprof
    dsimp only
    omega
  · rw [isCaseC_iff] at hC
    rw [isCaseD_iff]
    intro i j hij
    dsimp only at hij
    rw [letterCount_appendThree, letterCount_appendThree] at hij
    have hi := hC i
    have hj := hC j
    apply hprof
    dsimp only
    omega

private lemma letterCount_pair_single (a b : Fin 3) (hab : a ≠ b) (i : Fin 3) :
    letterCount ![a, a, b] i = (if i = a then 2 else 0) + (if i = b then 1 else 0) := by
  classical
  fin_cases a <;> fin_cases b <;> fin_cases i <;>
    first | exact absurd rfl hab | decide

/-- Extending a Case `D` word by a one-letter-absent block can reach each of the four classes
`A, B, C, D` depending on the alignment of the missing and repeated letters (Section 2.2, line 384;
Section 2.3, line 544), and every extension falls into one of the four classes. -/
theorem threeLetter_extension_D_reachable {n : ℕ} (w : Fin (3 * n) → Fin 3) :
    (∀ u : Fin 3 → Fin 3, IsCaseA (appendThree w u) ∨ IsCaseB (appendThree w u) ∨
      IsCaseC (appendThree w u) ∨ IsCaseD (appendThree w u)) ∧
    (IsCaseD w →
      (∃ u : Fin 3 → Fin 3, (∃! a : Fin 3, ∀ j : Fin 3, u j ≠ a) ∧
        IsCaseA (appendThree w u)) ∧
      (∃ u : Fin 3 → Fin 3, (∃! a : Fin 3, ∀ j : Fin 3, u j ≠ a) ∧
        IsCaseB (appendThree w u)) ∧
      (∃ u : Fin 3 → Fin 3, (∃! a : Fin 3, ∀ j : Fin 3, u j ≠ a) ∧
        IsCaseC (appendThree w u)) ∧
      (∃ u : Fin 3 → Fin 3, (∃! a : Fin 3, ∀ j : Fin 3, u j ≠ a) ∧
        IsCaseD (appendThree w u))) := by
  refine ⟨fun u ↦ word_mod_three_partition (appendThree w u), fun hw ↦ ?_⟩
  rw [isCaseD_iff] at hw
  have hbij : Function.Bijective (fun i : Fin 3 ↦ (⟨letterCount w i % 3,
      Nat.mod_lt _ (by decide)⟩ : Fin 3)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij ↦ hw (congrArg Fin.val hij), rfl⟩
  let e : Equiv.Perm (Fin 3) := Equiv.ofBijective _ hbij
  let c0 : Fin 3 := e.symm 0
  let c1 : Fin 3 := e.symm 1
  let c2 : Fin 3 := e.symm 2
  have hc0 : letterCount w c0 % 3 = 0 := congrArg Fin.val (e.apply_symm_apply 0)
  have hc1 : letterCount w c1 % 3 = 1 := congrArg Fin.val (e.apply_symm_apply 1)
  have hc2 : letterCount w c2 % 3 = 2 := congrArg Fin.val (e.apply_symm_apply 2)
  have h01 : c0 ≠ c1 := fun h ↦ by
    have he := congrArg e h
    simp only [c0, c1, Equiv.apply_symm_apply] at he
    exact absurd he (by decide)
  have h02 : c0 ≠ c2 := fun h ↦ by
    have he := congrArg e h
    simp only [c0, c2, Equiv.apply_symm_apply] at he
    exact absurd he (by decide)
  have h12 : c1 ≠ c2 := fun h ↦ by
    have he := congrArg e h
    simp only [c1, c2, Equiv.apply_symm_apply] at he
    exact absurd he (by decide)
  have hc_cov : ∀ i : Fin 3, i = c0 ∨ i = c1 ∨ i = c2 := fun i ↦ by
    have he : e i = 0 ∨ e i = 1 ∨ e i = 2 := by
      rcases Fin.eq_zero_or_eq_succ (e i) with h0 | ⟨j, hj⟩
      · exact Or.inl h0
      · rcases Fin.eq_zero_or_eq_succ j with h1 | ⟨k, hk⟩
        · exact Or.inr (Or.inl (by rw [hj, h1]; rfl))
        · have hk0 : k = 0 := Subsingleton.elim k 0
          exact Or.inr (Or.inr (by rw [hj, hk, hk0]; rfl))
    rcases he with h | h | h
    · left; calc i = e.symm (e i) := (e.symm_apply_apply i).symm
        _ = e.symm 0 := congrArg e.symm h
    · right; left; calc i = e.symm (e i) := (e.symm_apply_apply i).symm
        _ = e.symm 1 := congrArg e.symm h
    · right; right; calc i = e.symm (e i) := (e.symm_apply_apply i).symm
        _ = e.symm 2 := congrArg e.symm h
  have habs : ∀ a b : Fin 3, a ≠ b →
      (∃! c : Fin 3, ∀ j : Fin 3, (![a, a, b] : Fin 3 → Fin 3) j ≠ c) := by
    intro a b hab
    rw [one_absent_iff_isProfileD, isProfileD_iff]
    intro i j hij
    dsimp only at hij
    rw [letterCount_pair_single a b hab i, letterCount_pair_single a b hab j] at hij
    fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hab | rfl | exact absurd hij (by decide)
  refine ⟨⟨![c1, c1, c2], habs c1 c2 h12, ?_⟩,
      ⟨![c2, c2, c0], habs c2 c0 h02.symm, ?_⟩,
      ⟨![c0, c0, c1], habs c0 c1 h01, ?_⟩,
      ⟨![c0, c0, c2], habs c0 c2 h02, ?_⟩⟩
  · rw [isCaseA_iff]
    intro i
    rw [letterCount_appendThree, letterCount_pair_single c1 c2 h12]
    rcases hc_cov i with rfl | rfl | rfl
    · rw [ite_eq_right h01, ite_eq_right h02]
      exact Nat.dvd_of_mod_eq_zero (by omega)
    · rw [ite_eq_left rfl, ite_eq_right h12]
      exact Nat.dvd_of_mod_eq_zero (by omega)
    · rw [ite_eq_right h12.symm, ite_eq_left rfl]
      exact Nat.dvd_of_mod_eq_zero (by omega)
  · rw [isCaseB_iff]
    intro i
    rw [letterCount_appendThree, letterCount_pair_single c2 c0 h02.symm]
    rcases hc_cov i with rfl | rfl | rfl
    · rw [ite_eq_right h02, ite_eq_left rfl]; omega
    · rw [ite_eq_right h12, ite_eq_right h01.symm]; omega
    · rw [ite_eq_left rfl, ite_eq_right h02.symm]; omega
  · rw [isCaseC_iff]
    intro i
    rw [letterCount_appendThree, letterCount_pair_single c0 c1 h01]
    rcases hc_cov i with rfl | rfl | rfl
    · rw [ite_eq_left rfl, ite_eq_right h01]; omega
    · rw [ite_eq_right h01.symm, ite_eq_left rfl]; omega
    · rw [ite_eq_right h02.symm, ite_eq_right h12.symm]; omega
  · rw [isCaseD_iff]
    intro i j hij
    have hij' :
        (letterCount w i + letterCount ![c0, c0, c2] i) % 3 =
          (letterCount w j + letterCount ![c0, c0, c2] j) % 3 := by
      dsimp only at hij
      rwa [letterCount_appendThree, letterCount_appendThree] at hij
    rw [letterCount_pair_single c0 c2 h02 i, letterCount_pair_single c0 c2 h02 j] at hij'
    rcases hc_cov i with rfl | rfl | rfl <;> rcases hc_cov j with rfl | rfl | rfl
    · rfl
    · rw [ite_eq_left rfl, ite_eq_right h02, ite_eq_right h01.symm, ite_eq_right h12] at hij'
      omega
    · rw [ite_eq_left rfl, ite_eq_right h02, ite_eq_right h02.symm, ite_eq_left rfl] at hij'
      omega
    · rw [ite_eq_right h01.symm, ite_eq_right h12, ite_eq_left rfl, ite_eq_right h02] at hij'
      omega
    · rfl
    · rw [ite_eq_right h01.symm, ite_eq_right h12, ite_eq_right h02.symm, ite_eq_left rfl]
        at hij'
      omega
    · rw [ite_eq_right h02.symm, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h02] at hij'
      omega
    · rw [ite_eq_right h02.symm, ite_eq_left rfl, ite_eq_right h01.symm, ite_eq_right h12]
        at hij'
      omega
    · rfl

end

end Papers.arxiv_2512_22362
