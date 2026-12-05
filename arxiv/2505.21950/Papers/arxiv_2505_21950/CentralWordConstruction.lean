module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Rooney, "Winning Probabilities of
   Balanced and Nontransitive n-tuples of Dice", arXiv:2505.21950,
   https://arxiv.org/abs/2505.21950. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21950.DiceWords

/-!
# Central Word Construction and Adjacent Transpositions

Formalizes the constructive central-word lemmas of Section 3 and Section 4.1
(`\label{TranspoObs}`, inductive construction) of
Joshua E. Rooney, *Winning Probabilities of Balanced and Nontransitive $n$-tuples of Dice*
(`arXiv:2505.21950v1`), under standard Lean axioms:

1. **Cyclic win counts and letter view**: `wordCyclicCount` ($q_\ell(\sigma)$) and `InView`.
2. **Adjacent transposition observation**: exact `wordWinCount`
   swap identity and `transposition_observation_case1..3`.
3. **Three-die central words**: `exists_two_letter_word` and
   `kklls_central_word_exists`.
4. **Inductive `n`-die construction**: `step_swap_in_block` (Step 2
   non-view swaps and Step 3 minimal-gap adjacent swap) and `exists_centralWord_wordWinCount`.

## Source correspondence

- `bndice-winnings.tex:337-341`: `exists_two_letter_word`,
  `kklls_central_word_exists`.
- `bndice-winnings.tex:434-442`: `wordCyclicCount`, `InView`, `inView_comm`,
  `not_inView_castSucc_of_lt`.
- `bndice-winnings.tex:443-457`: `count_swap_adjacent`,
  `wordWinCount_swap_adjacent`, `transposition_observation_case1..3`.
- `bndice-winnings.tex:345-358, 460-491`: `step_swap_in_block`,
  `exists_centralWord_wordWinCount`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_21950

open PaperLib.ProbabilityTheory
open scoped BigOperators

/-! ### Cyclic Win Counts and Letter View -/

section CyclicCountAndView

/-- Cyclic pairwise win count `q_i(σ) = N_σ(A_i < A_{i+1})` (with cyclic wraparound). -/
def wordCyclicCount {n : ℕ} (σ : List (Fin n)) (i : Fin n) : ℕ :=
  wordWinCount σ i (diceCyclicNext i)

/-- Unfolding formula for `wordCyclicCount`. -/
theorem wordCyclicCount_def {n : ℕ} (σ : List (Fin n)) (i : Fin n) :
    wordCyclicCount σ i = wordWinCount σ i (diceCyclicNext i) := by rfl

/-- Letter `j` is in the *view* of `i` if `j` is the cyclic predecessor or cyclic successor
of `i`. -/
def InView {n : ℕ} (i j : Fin n) : Prop :=
  j = diceCyclicPrev i ∨ j = diceCyclicNext i

/-- Unfolding characterization of `InView`. -/
@[simp]
theorem inView_iff {n : ℕ} (i j : Fin n) :
    InView i j ↔ j = diceCyclicPrev i ∨ j = diceCyclicNext i := Iff.rfl

/-- View is symmetric: `j` is in the view of `i` iff `i` is in the view of `j`. -/
theorem inView_comm {n : ℕ} {i j : Fin n} : InView i j ↔ InView j i := by
  simp only [inView_iff]
  constructor <;> (rintro (rfl | rfl) <;> simp)

/-- For `3 ≤ j`, any letter `α : Fin (j + 1)` with `α.1 < j - 2` is outside the view of
`⟨j - 1, _⟩`. -/
theorem not_inView_castSucc_of_lt {j : ℕ} (hj : 3 ≤ j) {α : Fin (j + 1)} (hα : α.1 < j - 2) :
    ¬ InView ⟨j - 1, by omega⟩ α := by
  rw [inView_iff]
  rintro (h | h) <;> have hv := congrArg Fin.val h
  · rw [val_diceCyclicPrev_of_pos (by dsimp; omega)] at hv; dsimp at hv; omega
  · rw [val_diceCyclicNext_of_lt (by dsimp; omega)] at hv; dsimp at hv; omega

/-- Symmetric version of `not_inView_castSucc_of_lt`: `⟨j - 1, _⟩` is outside the view of
any `α : Fin (j + 1)` with `α.1 < j - 2`. -/
theorem not_inView_of_lt_castSucc {j : ℕ} (hj : 3 ≤ j) {α : Fin (j + 1)} (hα : α.1 < j - 2) :
    ¬ InView α ⟨j - 1, by omega⟩ :=
  fun h ↦ not_inView_castSucc_of_lt hj hα (inView_comm.mpr h)

end CyclicCountAndView

/-! ### Adjacent Transposition Observation -/

section AdjacentTransposition

/-- Transposing an adjacent pair `[a, b]` to `[b, a]` preserves every letter multiplicity. -/
theorem count_swap_adjacent {n : ℕ} (pre suf : List (Fin n)) (a b γ : Fin n) :
    (pre ++ [b, a] ++ suf).count γ = (pre ++ [a, b] ++ suf).count γ := by
  simp only [List.count_append, List.count_cons, List.count_nil]; omega

/-- Master adjacent-transposition identity for `wordWinCount`. -/
theorem wordWinCount_swap_adjacent {n : ℕ} (pre suf : List (Fin n)) (a b α β : Fin n) :
    wordWinCount (pre ++ [b, a] ++ suf) α β + (if α = a ∧ β = b then 1 else 0) =
      wordWinCount (pre ++ [a, b] ++ suf) α β + (if α = b ∧ β = a then 1 else 0) := by
  have hcnt (x y γ : Fin n) : ([x, y] : List (Fin n)).count γ =
      ([y, x] : List (Fin n)).count γ := by
    simp only [List.count_cons, List.count_nil]; omega
  have hpair (x y : Fin n) : wordWinCount ([x, y] : List (Fin n)) α β =
      if α = x ∧ β = y then 1 else 0 := by
    rw [wordWinCount_cons, wordWinCount_singleton, zero_add, List.count_cons, List.count_nil,
      zero_add]
    by_cases hx : α = x
    · subst hx; by_cases hy : β = y <;> simp [hy, Ne.symm]
    · simp [hx, Ne.symm hx]
  rw [List.append_assoc, List.append_assoc, wordWinCount_append, wordWinCount_append,
    wordWinCount_append, wordWinCount_append, List.count_append, List.count_append,
    hcnt a b α, hcnt a b β, hpair a b, hpair b a]
  omega

/-- Transposing `[a, b]` to `[b, a]` (`a ≠ b`) decreases `wordWinCount _ a b` by `1`. -/
theorem wordWinCount_swap_adjacent_of_eq {n : ℕ} (pre suf : List (Fin n)) {a b : Fin n}
    (hab : a ≠ b) :
    wordWinCount (pre ++ [b, a] ++ suf) a b + 1 = wordWinCount (pre ++ [a, b] ++ suf) a b := by
  simpa [hab, hab.symm] using wordWinCount_swap_adjacent pre suf a b a b

/-- Transposing `[a, b]` to `[b, a]` (`a ≠ b`) increases `wordWinCount _ b a` by `1`. -/
theorem wordWinCount_swap_adjacent_of_swap {n : ℕ} (pre suf : List (Fin n)) {a b : Fin n}
    (hab : a ≠ b) :
    wordWinCount (pre ++ [b, a] ++ suf) b a = wordWinCount (pre ++ [a, b] ++ suf) b a + 1 := by
  simpa [hab, hab.symm] using wordWinCount_swap_adjacent pre suf a b b a

/-- Transposing `[a, b]` to `[b, a]` leaves `wordWinCount _ α β` unchanged whenever `(α, β)`
is neither `(a, b)` nor `(b, a)`. -/
theorem wordWinCount_swap_adjacent_of_ne {n : ℕ} (pre suf : List (Fin n)) (a b : Fin n)
    {α β : Fin n} (h₁ : ¬ (α = a ∧ β = b)) (h₂ : ¬ (α = b ∧ β = a)) :
    wordWinCount (pre ++ [b, a] ++ suf) α β = wordWinCount (pre ++ [a, b] ++ suf) α β := by
  simpa [h₁, h₂] using wordWinCount_swap_adjacent pre suf a b α β

private lemma diceCyclicNext_ne_diceCyclicPrev_of_three_le {n : ℕ} (hn : 3 ≤ n) (x : Fin n) :
    diceCyclicNext x ≠ diceCyclicPrev x := by
  intro h
  have hv := congrArg Fin.val (show diceCyclicNext (diceCyclicNext x) = x by
    rw [h, diceCyclicNext_diceCyclicPrev])
  rw [val_diceCyclicNext, val_diceCyclicNext, Nat.mod_add_mod] at hv
  by_cases hx : x.1 + 2 < n
  · rw [Nat.mod_eq_of_lt hx] at hv; omega
  · have hlt : x.1 + 2 - n < n := by omega
    have heq : (x.1 + 2) % n = x.1 + 2 - n := by
      conv_lhs => rw [show x.1 + 2 = (x.1 + 2 - n) + n by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [heq] at hv; omega

/-- Observation (`TranspoObs`), Case 1: if `¬ InView a b`, transposing `[a, b] ↦ [b, a]`
preserves `wordCyclicCount` for all `ℓ`. -/
theorem transposition_observation_case1 {n : ℕ} (_hn : 3 ≤ n) (pre suf : List (Fin n))
    {a b : Fin n} (_hab : a ≠ b) (hview : ¬ InView a b) :
    ∀ ℓ : Fin n,
      wordCyclicCount (pre ++ [b, a] ++ suf) ℓ = wordCyclicCount (pre ++ [a, b] ++ suf) ℓ := by
  intro ℓ; rw [wordCyclicCount_def, wordCyclicCount_def]
  apply wordWinCount_swap_adjacent_of_ne pre suf a b
  · rintro ⟨rfl, rfl⟩; exact hview (Or.inr rfl)
  · rintro ⟨rfl, hnext⟩; exact hview (Or.inl (by rw [← hnext, diceCyclicPrev_diceCyclicNext]))

/-- Observation (`TranspoObs`), Case 2: if `b = diceCyclicPrev a` (and `3 ≤ n`), transposing
`[a, b] ↦ [b, a]` increases `wordCyclicCount _ b` by `1` and preserves all other cyclic
counts. -/
theorem transposition_observation_case2 {n : ℕ} (hn : 3 ≤ n) (pre suf : List (Fin n))
    {a b : Fin n} (hb : b = diceCyclicPrev a) :
    wordCyclicCount (pre ++ [b, a] ++ suf) b = wordCyclicCount (pre ++ [a, b] ++ suf) b + 1 ∧
      ∀ ℓ : Fin n, ℓ ≠ b →
        wordCyclicCount (pre ++ [b, a] ++ suf) ℓ = wordCyclicCount (pre ++ [a, b] ++ suf) ℓ := by
  have hab : a ≠ b := fun h ↦ diceCyclicNext_ne_self_of_two_le (by omega) a (by
    calc diceCyclicNext a = diceCyclicNext (diceCyclicPrev a) :=
          congrArg diceCyclicNext (h.trans hb)
      _ = a := diceCyclicNext_diceCyclicPrev a)
  have hnd : diceCyclicNext a ≠ b := hb ▸ diceCyclicNext_ne_diceCyclicPrev_of_three_le hn a
  refine ⟨?_, fun ℓ hℓ ↦ ?_⟩
  · rw [wordCyclicCount_def, wordCyclicCount_def]
    have hnext : diceCyclicNext b = a := by rw [hb, diceCyclicNext_diceCyclicPrev]
    simpa [hnext] using wordWinCount_swap_adjacent_of_swap pre suf hab
  · rw [wordCyclicCount_def, wordCyclicCount_def]
    exact wordWinCount_swap_adjacent_of_ne pre suf a b
      (fun ⟨h1, h2⟩ ↦ hnd (h1 ▸ h2)) (fun ⟨h1, _⟩ ↦ hℓ h1)

/-- Observation (`TranspoObs`), Case 3: if `b = diceCyclicNext a` (and `3 ≤ n`), transposing
`[a, b] ↦ [b, a]` decreases `wordCyclicCount _ a` by `1` and preserves all other cyclic
counts. -/
theorem transposition_observation_case3 {n : ℕ} (hn : 3 ≤ n) (pre suf : List (Fin n))
    {a b : Fin n} (hb : b = diceCyclicNext a) :
    wordCyclicCount (pre ++ [b, a] ++ suf) a + 1 = wordCyclicCount (pre ++ [a, b] ++ suf) a ∧
      ∀ ℓ : Fin n, ℓ ≠ a →
        wordCyclicCount (pre ++ [b, a] ++ suf) ℓ = wordCyclicCount (pre ++ [a, b] ++ suf) ℓ := by
  have hab : a ≠ b := fun h ↦ diceCyclicNext_ne_self_of_two_le (by omega) a (hb.symm.trans h.symm)
  have hnd : diceCyclicNext b ≠ a := fun h ↦
    diceCyclicNext_ne_diceCyclicPrev_of_three_le hn b
      (h.trans (by rw [hb, diceCyclicPrev_diceCyclicNext]))
  refine ⟨?_, fun ℓ hℓ ↦ ?_⟩
  · rw [wordCyclicCount_def, wordCyclicCount_def]
    simpa [← hb] using wordWinCount_swap_adjacent_of_eq pre suf hab
  · rw [wordCyclicCount_def, wordCyclicCount_def]
    exact wordWinCount_swap_adjacent_of_ne pre suf a b
      (fun ⟨h1, _⟩ ↦ hℓ h1) (fun ⟨h1, h2⟩ ↦ hnd (h1 ▸ h2))

end AdjacentTransposition

/-! ### Three-Die Central Words -/

section KKLLSLemma

/-- Two-letter realization lemma: for distinct `α ≠ β` and `k ≤ u * v`, there is a word
using only `α` and `β` with counts `u`, `v` and `wordWinCount τ α β = k`. -/
theorem exists_two_letter_word {n : ℕ} {α β : Fin n} (hαβ : α ≠ β) (u v k : ℕ)
    (hk : k ≤ u * v) :
    ∃ τ : List (Fin n),
      (∀ x ∈ τ, x = α ∨ x = β) ∧
      τ.count α = u ∧ τ.count β = v ∧ wordWinCount τ α β = k := by
  by_cases hv : v = 0
  · subst hv; obtain rfl : k = 0 := Nat.le_zero.mp (by simpa using hk)
    refine ⟨List.replicate u α, fun x hx ↦ Or.inl (List.mem_replicate.mp hx).2,
      by simp, List.count_eq_zero.mpr fun h ↦ hαβ (List.mem_replicate.mp h).2.symm,
      wordWinCount_replicate_left u hαβ⟩
  · have hv_pos : 0 < v := Nat.pos_of_ne_zero hv
    let q := k / v; let r := k % v; let e := if r = 0 then 0 else 1
    let τ : List (Fin n) := List.replicate q α ++ List.replicate (v - r) β ++
      List.replicate e α ++ List.replicate r β ++ List.replicate (u - q - e) α
    have hdiv : q * v + r = k := by simpa [q, r, mul_comm] using Nat.div_add_mod k v
    have hr_lt : r < v := Nat.mod_lt k hv_pos
    have hqe : q + e ≤ u := by
      by_cases hr0 : r = 0
      · simp only [e, hr0, ↓reduceIte, add_zero]; exact Nat.le_of_mul_le_mul_right (by omega) hv_pos
      · simp only [e, hr0, ↓reduceIte]; exact Nat.lt_of_mul_lt_mul_right (by omega : q * v < u * v)
    refine ⟨τ, fun x hx ↦ ?_, ?_, ?_, ?_⟩
    · simp only [τ, List.mem_append, List.mem_replicate] at hx
      rcases hx with (⟨⟨⟨⟨_, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨_, rfl⟩⟩ | ⟨_, rfl⟩⟩ | ⟨_, rfl⟩) <;> simp
    · simp only [τ, List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
        beq_iff_eq, hαβ.symm]; omega
    · simp only [τ, List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
        beq_iff_eq, hαβ]; omega
    · simp only [τ, wordWinCount_append, wordWinCount_replicate_left _ hαβ,
        wordWinCount_replicate_right _ hαβ, List.count_append, List.count_replicate,
        beq_self_eq_true, ↓reduceIte, beq_iff_eq, hαβ, hαβ.symm]
      by_cases hr0 : r = 0
      · simp only [e, hr0, ↓reduceIte, Nat.sub_zero]; nlinarith
      · have hvr : v - r + r = v := Nat.sub_add_cancel hr_lt.le
        simp only [e, hr0, ↓reduceIte]; nlinarith

/-- Lemma `\label{KKLLSLemma}` (`n = 3`): for `m : Fin 3 → ℕ` positive, `a 0 ≤ m 0`,
`a 1 ≤ m 1`, and `s` in `[a 0 * (m 1 - a 1), a 0 * m 1 + (m 0 - a 0) * (m 1 - a 1)]`, there
exists a central `m`-multiword of type `a` with `wordWinCount σ 0 1 = s`. -/
theorem kklls_central_word_exists (m a : Fin 3 → ℕ) (hm : ∀ i : Fin 3, 0 < m i)
    (ha : ∀ i : Fin 3, i ≠ lastLetter (by omega) → a i ≤ m i) (s : ℕ)
    (hs : a 0 * (m 1 - a 1) ≤ s ∧ s ≤ a 0 * m 1 + (m 0 - a 0) * (m 1 - a 1)) :
    ∃ σ : List (Fin 3),
      IsMultiWord m σ ∧ IsCentralWordOfType (by omega) σ a ∧ wordWinCount σ 0 1 = s := by
  have ha0 : a 0 ≤ m 0 := ha 0 fun h ↦ by have hv := congrArg Fin.val h; simp at hv
  have ha1 : a 1 ≤ m 1 := ha 1 fun h ↦ by have hv := congrArg Fin.val h; simp at hv
  have hlast : (2 : Fin 3) = lastLetter (by omega) := by ext; simp
  have hprod : a 0 * m 1 = a 0 * a 1 + a 0 * (m 1 - a 1) := by
    conv_lhs => rw [← Nat.add_sub_of_le ha1, Nat.mul_add]
  let rem := s - a 0 * (m 1 - a 1); let k₁ := min rem (a 0 * a 1); let k₂ := rem - k₁
  obtain ⟨τ₁, hτ₁_mem, hτ₁_0, hτ₁_1, hτ₁_win⟩ := exists_two_letter_word (α := (0 : Fin 3))
    (β := (1 : Fin 3)) (by decide) (a 0) (a 1) k₁ (min_le_right _ _)
  obtain ⟨τ₂, hτ₂_mem, hτ₂_0, hτ₂_1, hτ₂_win⟩ := exists_two_letter_word (α := (0 : Fin 3))
    (β := (1 : Fin 3)) (by decide) (m 0 - a 0) (m 1 - a 1) k₂ (by dsimp [k₁, k₂, rem]; omega)
  let σ := τ₁ ++ List.replicate (m 2) 2 ++ τ₂
  have h2 (τ : List (Fin 3)) (h : ∀ x ∈ τ, x = 0 ∨ x = 1) : τ.count 2 = 0 :=
    List.count_eq_zero.mpr fun hm ↦ by rcases h 2 hm with h0 | h0 <;> exact absurd h0 (by decide)
  have h20 : ((2 : Fin 3) == (0 : Fin 3)) = false := by decide
  have h21 : ((2 : Fin 3) == (1 : Fin 3)) = false := by decide
  refine ⟨σ, ?_, ?_, ?_⟩
  · rw [isMultiWord_iff]; intro α; fin_cases α
    · change σ.count 0 = m 0
      simp only [σ, List.count_append, List.count_replicate, hτ₁_0, hτ₂_0, h20, Bool.false_eq_true,
        ↓reduceIte, add_zero]; omega
    · change σ.count 1 = m 1
      simp only [σ, List.count_append, List.count_replicate, hτ₁_1, hτ₂_1, h21, Bool.false_eq_true,
        ↓reduceIte, add_zero]; omega
    · change σ.count 2 = m 2
      simp [σ, List.count_append, h2 τ₁ hτ₁_mem, h2 τ₂ hτ₂_mem]
  · rw [isCentralWordOfType_iff]
    refine ⟨τ₁, τ₂, m 2, hm 2, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [← hlast]; rcases hτ₁_mem x hx with rfl | rfl <;> decide
    · intro x hx; rw [← hlast]; rcases hτ₂_mem x hx with rfl | rfl <;> decide
    · rw [← hlast]
    · intro α hα; fin_cases α
      · change τ₁.count 0 = a 0; exact hτ₁_0
      · change τ₁.count 1 = a 1; exact hτ₁_1
      · exact absurd (by ext; simp) hα
  · have hrep0 : wordWinCount (List.replicate (m 2) (2 : Fin 3)) 0 1 = 0 :=
      wordWinCount_replicate_of_ne (m 2) (Or.inl (by decide))
    simp only [σ, wordWinCount_append, hrep0, List.count_append, List.count_replicate, hτ₁_win,
      hτ₂_win, hτ₁_0, hτ₂_1, h20, h21, Bool.false_eq_true, ↓reduceIte, add_zero, mul_zero]
    dsimp [k₁, k₂, rem]; omega

end KKLLSLemma

/-! ### Inductive Construction for `\label{mainLem1}` -/

section InductiveConstruction

private lemma wordWinCount_eq_zero_of_count_right_zero {n : ℕ} {l : List (Fin n)}
    {α β : Fin n} (hβ : l.count β = 0) : wordWinCount l α β = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.count_cons] at hβ
    have hxs : xs.count β = 0 := by split_ifs at hβ; omega
    rw [wordWinCount_cons, ih hxs, hxs]; simp

private lemma list_split_adjacent {X : Type*} (L : List X) (k : ℕ) (hk : k + 1 < L.length) :
    L = L.take k ++ [L[k], L[k + 1]] ++ L.drop (k + 2) := by
  have h1 : L.take (k + 1) = L.take k ++ [L[k]] := by simp
  have h2 : L.take (k + 2) = L.take (k + 1) ++ [L[k + 1]] := by simp
  rw [← show L.take (k + 2) = L.take k ++ [L[k], L[k + 1]] by rw [h2, h1, List.append_assoc]; rfl,
    List.take_append_drop]

private def step2Measure {j : ℕ} (B : List (Fin (j + 1))) : ℕ :=
  ∑ α : Fin (j + 1), if α.1 < j - 2 then wordWinCount B ⟨j - 1, by omega⟩ α else 0

private lemma step2_normalize_block_aux {j : ℕ} (hj : 3 ≤ j) (pre suf : List (Fin (j + 1))) :
    ∀ m : ℕ, ∀ B : List (Fin (j + 1)), step2Measure B = m →
      ∃ B₁ : List (Fin (j + 1)),
        (∀ γ : Fin (j + 1), B₁.count γ = B.count γ) ∧
        (∀ ℓ : Fin (j + 1),
          wordCyclicCount (pre ++ B₁ ++ suf) ℓ = wordCyclicCount (pre ++ B ++ suf) ℓ) ∧
        wordWinCount B₁ ⟨j - 2, by omega⟩ ⟨j - 1, by omega⟩ =
          wordWinCount B ⟨j - 2, by omega⟩ ⟨j - 1, by omega⟩ ∧
        (∀ k : ℕ, ∀ hk : k + 1 < B₁.length,
          B₁[k] = ⟨j - 1, by omega⟩ → ¬ B₁[k + 1].1 < j - 2) := by
  let j_prev : Fin (j + 1) := ⟨j - 1, by omega⟩; let j_pprev : Fin (j + 1) := ⟨j - 2, by omega⟩
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro B hm
    by_cases hex : ∃ k : ℕ, ∃ hk : k + 1 < B.length, B[k] = j_prev ∧ B[k + 1].1 < j - 2
    · obtain ⟨k, hk, hkp, hkα⟩ := hex
      let α := B[k + 1]
      have hsplit : B = B.take k ++ [j_prev, α] ++ B.drop (k + 2) := by
        have hs := list_split_adjacent B k hk; rwa [hkp] at hs
      let B' := B.take k ++ [α, j_prev] ++ B.drop (k + 2)
      have hα_ne_prev : j_prev ≠ α := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [j_prev] at hv; omega
      have hα_ne_pprev : j_pprev ≠ α := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [j_pprev] at hv; omega
      have hcnt' (γ : Fin (j + 1)) : B'.count γ = B.count γ := by
        conv_rhs => rw [hsplit]
        exact count_swap_adjacent (B.take k) (B.drop (k + 2)) j_prev α γ
      have hcyc' (ℓ : Fin (j + 1)) :
          wordCyclicCount (pre ++ B' ++ suf) ℓ = wordCyclicCount (pre ++ B ++ suf) ℓ := by
        have hL : pre ++ B ++ suf =
            (pre ++ B.take k) ++ [j_prev, α] ++ (B.drop (k + 2) ++ suf) := by
          conv_lhs => rw [hsplit]
          simp only [List.append_assoc]
        have hR : pre ++ B' ++ suf =
            (pre ++ B.take k) ++ [α, j_prev] ++ (B.drop (k + 2) ++ suf) := by
          simp only [B', List.append_assoc]
        rw [hL, hR]
        exact transposition_observation_case1 (by omega)
          (pre ++ B.take k) (B.drop (k + 2) ++ suf) hα_ne_prev
          (not_inView_castSucc_of_lt hj hkα) ℓ
      have hwin' : wordWinCount B' j_pprev j_prev = wordWinCount B j_pprev j_prev := by
        conv_rhs => rw [hsplit]
        exact wordWinCount_swap_adjacent_of_ne (B.take k) (B.drop (k + 2)) j_prev α
          (fun h ↦ hα_ne_prev h.2) (fun h ↦ hα_ne_pprev h.1)
      have hmeas : step2Measure B' + 1 = step2Measure B := by
        have h1 : (∑ β : Fin (j + 1), if β = α then (1 : ℕ) else 0) = 1 := by simp
        rw [step2Measure, step2Measure]
        conv_lhs => rhs; rw [← h1]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        by_cases hβ : β.1 < j - 2
        · have hswap := wordWinCount_swap_adjacent (B.take k) (B.drop (k + 2)) j_prev α j_prev β
          have hswap' : wordWinCount B' j_prev β + (if β = α then 1 else 0) =
              wordWinCount B j_prev β := by
            have hsplit' : B' = B.take k ++ [α, j_prev] ++ B.drop (k + 2) := rfl
            rw [hsplit']; conv_rhs => rw [hsplit]
            simpa [hα_ne_prev] using hswap
          simpa [hβ] using hswap'
        · have hβα : β ≠ α := fun h ↦ hβ (h ▸ hkα)
          simp [hβ, hβα]
      obtain ⟨B₁, hB₁_cnt, hB₁_cyc, hB₁_win, hB₁_norm⟩ :=
        ih (step2Measure B') (by omega) B' rfl
      exact ⟨B₁, fun γ ↦ (hB₁_cnt γ).trans (hcnt' γ),
        fun ℓ ↦ (hB₁_cyc ℓ).trans (hcyc' ℓ), hB₁_win.trans hwin', hB₁_norm⟩
    · refine ⟨B, fun _ ↦ rfl, fun _ ↦ rfl, rfl, fun k hk hkp hlt ↦ hex ⟨k, hk, hkp, hlt⟩⟩

/-- One Step 2 + Step 3 advancement inside block `B` (`∀ x ∈ B, x.1 < j`): if
`wordWinCount B j_pprev j_prev < B.count j_pprev * B.count j_prev`, exhaustive non-view
swaps followed by a minimal-gap `[j_prev, j_pprev] ↦ [j_pprev, j_prev]` swap yield `B'`
preserving counts, increasing `wordWinCount B j_pprev j_prev` by `1`, and increasing
`wordCyclicCount (pre ++ B ++ suf) j_pprev` by `1` while preserving all other cyclic counts. -/
theorem step_swap_in_block {j : ℕ} (hj : 3 ≤ j) (pre suf B : List (Fin (j + 1)))
    (hB_lt : ∀ x ∈ B, x.1 < j)
    (hwin : wordWinCount B ⟨j - 2, by omega⟩ ⟨j - 1, by omega⟩ <
      B.count ⟨j - 2, by omega⟩ * B.count ⟨j - 1, by omega⟩) :
    ∃ B' : List (Fin (j + 1)),
      (∀ γ : Fin (j + 1), B'.count γ = B.count γ) ∧
      wordWinCount B' ⟨j - 2, by omega⟩ ⟨j - 1, by omega⟩ =
        wordWinCount B ⟨j - 2, by omega⟩ ⟨j - 1, by omega⟩ + 1 ∧
      wordCyclicCount (pre ++ B' ++ suf) ⟨j - 2, by omega⟩ =
        wordCyclicCount (pre ++ B ++ suf) ⟨j - 2, by omega⟩ + 1 ∧
      (∀ ℓ : Fin (j + 1), ℓ ≠ ⟨j - 2, by omega⟩ →
        wordCyclicCount (pre ++ B' ++ suf) ℓ = wordCyclicCount (pre ++ B ++ suf) ℓ) := by
  let j_prev : Fin (j + 1) := ⟨j - 1, by omega⟩; let j_pprev : Fin (j + 1) := ⟨j - 2, by omega⟩
  change wordWinCount B j_pprev j_prev < B.count j_pprev * B.count j_prev at hwin
  have hne : j_pprev ≠ j_prev := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [j_pprev, j_prev] at hv; omega
  have hprev_eq : j_pprev = diceCyclicPrev j_prev := by
    ext; rw [val_diceCyclicPrev_of_pos (by dsimp [j_prev]; omega)]; dsimp [j_pprev, j_prev]; omega
  obtain ⟨B₁, hB₁_cnt, hB₁_cyc, hB₁_win, hB₁_norm⟩ :=
    step2_normalize_block_aux hj pre suf (step2Measure B) B rfl
  change wordWinCount B₁ j_pprev j_prev = wordWinCount B j_pprev j_prev at hB₁_win
  have hB₁_lt : ∀ x ∈ B₁, x.1 < j := fun x hx ↦
    hB_lt x (List.count_pos_iff.mp (by rw [← hB₁_cnt x]; exact List.count_pos_iff.mpr hx))
  have hpos_rev : 0 < wordWinCount B₁ j_prev j_pprev := by
    have hsum := wordWinCount_add_swap B₁ hne
    rw [hB₁_cnt j_pprev, hB₁_cnt j_prev, hB₁_win] at hsum; omega
  rw [wordWinCount_eq_card_pairs, Finset.card_pos] at hpos_rev
  obtain ⟨⟨p₀, q₀⟩, hpq₀⟩ := hpos_rev
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.getElem_fin] at hpq₀
  classical
  let P : ℕ → Prop := fun d ↦ ∃ p q : ℕ, ∃ (hp : p < B₁.length) (hq : q < B₁.length),
    p < q ∧ q - p = d ∧ B₁[p]'hp = j_prev ∧ B₁[q]'hq = j_pprev
  have hexP : ∃ d, P d := ⟨q₀.1 - p₀.1, p₀.1, q₀.1, p₀.2, q₀.2, hpq₀.1, rfl, hpq₀.2.1, hpq₀.2.2⟩
  obtain ⟨p, q, hp, hq, hpq, hqd, hBp, hBq⟩ := Nat.find_spec hexP
  have hk_lt : p + 1 < B₁.length := by omega
  have hnext_eq : B₁[p + 1]'hk_lt = j_pprev := by
    have hltj : (B₁[p + 1]'hk_lt).1 < j := hB₁_lt _ (List.getElem_mem hk_lt)
    have hnot_prev : B₁[p + 1]'hk_lt ≠ j_prev := fun hpp ↦ by
      have hne_q : p + 1 ≠ q := fun h ↦ hne (by
        have h1 : B₁[p + 1]'hk_lt = B₁[q]'hq := by congr 1
        rw [hpp, hBq] at h1; exact h1.symm)
      exact Nat.find_min hexP (by omega : q - (p + 1) < Nat.find hexP)
        ⟨p + 1, q, hk_lt, hq, by omega, rfl, hpp, hBq⟩
    have hnot_lt : ¬ (B₁[p + 1]'hk_lt).1 < j - 2 := hB₁_norm p hk_lt hBp
    have hne_val : (B₁[p + 1]'hk_lt).1 ≠ j - 1 := fun hv ↦ hnot_prev (Fin.ext hv)
    ext; dsimp [j_pprev]; omega
  have hsplit : B₁ = B₁.take p ++ [j_prev, j_pprev] ++ B₁.drop (p + 2) := by
    have hs := list_split_adjacent B₁ p hk_lt; rwa [hBp, hnext_eq] at hs
  let B' := B₁.take p ++ [j_pprev, j_prev] ++ B₁.drop (p + 2)
  have hL : pre ++ B₁ ++ suf =
      (pre ++ B₁.take p) ++ [j_prev, j_pprev] ++ (B₁.drop (p + 2) ++ suf) := by
    conv_lhs => rw [hsplit]
    simp only [List.append_assoc]
  have hR : pre ++ B' ++ suf =
      (pre ++ B₁.take p) ++ [j_pprev, j_prev] ++ (B₁.drop (p + 2) ++ suf) := by
    simp only [B', List.append_assoc]
  have hobs := transposition_observation_case2 (by omega)
    (pre ++ B₁.take p) (B₁.drop (p + 2) ++ suf) hprev_eq
  rw [← hR, ← hL] at hobs
  refine ⟨B', fun γ ↦ ?_, ?_, by rw [hobs.1, hB₁_cyc j_pprev],
    fun ℓ hℓ ↦ by rw [hobs.2 ℓ hℓ, hB₁_cyc ℓ]⟩
  · rw [← hB₁_cnt γ]; conv_rhs => rw [hsplit]
    exact count_swap_adjacent (B₁.take p) (B₁.drop (p + 2)) j_prev j_pprev γ
  · rw [← hB₁_win]; conv_rhs => rw [hsplit]
    exact wordWinCount_swap_adjacent_of_swap (B₁.take p) (B₁.drop (p + 2)) hne.symm

private lemma block_castSucc_props {j : ℕ} (hj : 3 ≤ j) (τ : List (Fin j))
    (hτ : ∀ x ∈ τ, x ≠ lastLetter (by omega)) (c : ℕ) :
    let j_prev : Fin (j + 1) := ⟨j - 1, by omega⟩
    let j_pprev : Fin (j + 1) := ⟨j - 2, by omega⟩
    let B : List (Fin (j + 1)) := List.replicate c j_prev ++ τ.map Fin.castSucc
    (∀ x ∈ τ.map Fin.castSucc, x.1 < j - 1) ∧ (∀ x ∈ B, x.1 < j) ∧
    (B.count j_prev = c) ∧
    (∀ γ : Fin (j + 1), ∀ hγ : γ.1 < j - 1, B.count γ = τ.count ⟨γ.1, by omega⟩) ∧
    wordWinCount B j_pprev j_prev = 0 := by
  intro j_prev j_pprev B
  have hlt1 : ∀ x ∈ τ.map Fin.castSucc, x.1 < j - 1 := fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hne : y.1 ≠ j - 1 := fun hv ↦ hτ y hy (Fin.ext (by simp [hv]))
    have hy2 := y.2; simp only [Fin.val_castSucc]; omega
  have hltj : ∀ x ∈ B, x.1 < j := fun x hx ↦ by
    simp only [B, List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | hx
    · dsimp [j_prev]; omega
    · exact (hlt1 x hx).trans (by omega)
  have hzero : (τ.map Fin.castSucc).count j_prev = 0 :=
    List.count_eq_zero.mpr fun h ↦ by have := hlt1 j_prev h; dsimp [j_prev] at this; omega
  have hcnt_prev : B.count j_prev = c := by
    simp only [B, List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte, hzero,
      add_zero]
  have hcnt_lt : ∀ γ : Fin (j + 1), ∀ hγ : γ.1 < j - 1, B.count γ = τ.count ⟨γ.1, by omega⟩ := by
    intro γ hγ
    have hne : j_prev ≠ γ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [j_prev] at hv; omega
    have hcast : (⟨γ.1, by omega⟩ : Fin j).castSucc = γ := Fin.ext rfl
    simp only [B, List.count_append, List.count_replicate, beq_iff_eq, hne, ↓reduceIte, zero_add]
    conv_lhs => rw [← hcast, List.count_map_of_injective τ Fin.castSucc (Fin.castSucc_injective j)]
  have hwin0 : wordWinCount B j_pprev j_prev = 0 := by
    have hne : j_prev ≠ j_pprev := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [j_prev, j_pprev] at hv; omega
    rw [wordWinCount_append, wordWinCount_replicate_right _ hne.symm,
      wordWinCount_eq_zero_of_count_right_zero hzero]
    simp [List.count_replicate, hne]
  exact ⟨hlt1, hltj, hcnt_prev, hcnt_lt, hwin0⟩

private lemma exists_centralWord_wordWinCount_step (j : ℕ) (hj : 3 ≤ j)
    (ih : ∀ (m' a' s' : Fin j → ℕ),
      (∀ i, 0 < m' i) → (∀ i ≠ lastLetter (by omega), a' i ≤ m' i) →
      (∀ (i : Fin j) (hi : i.1 + 2 < j), let r : Fin j := ⟨i.1 + 1, by omega⟩
        a' i * (m' r - a' r) ≤ s' i ∧ s' i ≤ a' i * m' r + (m' i - a' i) * (m' r - a' r)) →
      ∃ τ : List (Fin j), IsMultiWord m' τ ∧ IsCentralWordOfType (by omega) τ a' ∧
        ∀ (i : Fin j) (hi : i.1 + 2 < j), wordWinCount τ i ⟨i.1 + 1, by omega⟩ = s' i)
    (m a s : Fin (j + 1) → ℕ) (hm : ∀ i, 0 < m i)
    (ha : ∀ i ≠ lastLetter (by omega), a i ≤ m i)
    (hs : ∀ (i : Fin (j + 1)) (hi : i.1 + 2 < j + 1), let r : Fin (j + 1) := ⟨i.1 + 1, by omega⟩
      a i * (m r - a r) ≤ s i ∧ s i ≤ a i * m r + (m i - a i) * (m r - a r)) :
    ∃ σ : List (Fin (j + 1)), IsMultiWord m σ ∧ IsCentralWordOfType (by omega) σ a ∧
      ∀ (i : Fin (j + 1)) (hi : i.1 + 2 < j + 1), wordWinCount σ i ⟨i.1 + 1, by omega⟩ = s i := by
  let m' : Fin j → ℕ := fun i ↦ m i.castSucc; let a' : Fin j → ℕ := fun i ↦ a i.castSucc
  let s' : Fin j → ℕ := fun i ↦ s i.castSucc
  have ha' : ∀ i : Fin j, i ≠ lastLetter (by omega) → a' i ≤ m' i :=
    fun i _ ↦ ha i.castSucc fun h ↦ by
      have hv := congrArg Fin.val h; have hi2 := i.2
      simp only [Fin.val_castSucc, val_lastLetter] at hv; omega
  obtain ⟨τ, hτ_multi, hτ_central, hτ_win⟩ := ih m' a' s' (fun i ↦ hm i.castSucc) ha'
    fun i hi ↦ hs i.castSucc (by simp only [Fin.val_castSucc]; omega)
  rw [isMultiWord_iff] at hτ_multi; rw [isCentralWordOfType_iff] at hτ_central
  obtain ⟨τ₁, τ₂, mn, _, hτ₁_ne, hτ₂_ne, hτ_split, hτ₁_cnt⟩ := hτ_central
  let j_last : Fin (j + 1) := lastLetter (by omega)
  let j_prev : Fin (j + 1) := ⟨j - 1, by omega⟩; let j_pprev : Fin (j + 1) := ⟨j - 2, by omega⟩
  have ha_prev : a j_prev ≤ m j_prev := ha j_prev fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [j_last, j_prev] at hv; simp at hv; omega
  let L₀ := List.replicate (a j_prev) j_prev ++ τ₁.map Fin.castSucc
  let R₀ := List.replicate (m j_prev - a j_prev) j_prev ++ τ₂.map Fin.castSucc
  obtain ⟨hτ₁'_lt, hL₀_lt, hL₀_prev, hL₀_lt_cnt, hL₀_win0⟩ :=
    block_castSucc_props hj τ₁ hτ₁_ne (a j_prev)
  obtain ⟨hτ₂'_lt, hR₀_lt, hR₀_prev, hR₀_lt_cnt, hR₀_win0⟩ :=
    block_castSucc_props hj τ₂ hτ₂_ne (m j_prev - a j_prev)
  have hL₀_cnt : ∀ γ ≠ j_last, L₀.count γ = a γ := fun γ hγ ↦ by
    have hlt : γ.1 ≤ j - 1 := by
      have hv : γ.1 ≠ j := fun h ↦ hγ (Fin.ext (by simp [j_last, h])); have := γ.2; omega
    by_cases hprev : γ = j_prev
    · exact hprev ▸ hL₀_prev
    · have hlt1 : γ.1 < j - 1 := by have : γ.1 ≠ j - 1 := fun h ↦ hprev (Fin.ext h); omega
      rw [hL₀_lt_cnt γ hlt1]
      exact hτ₁_cnt ⟨γ.1, by omega⟩ fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega
  have hR₀_cnt : ∀ γ ≠ j_last, R₀.count γ = m γ - a γ := fun γ hγ ↦ by
    have hlt : γ.1 ≤ j - 1 := by
      have hv : γ.1 ≠ j := fun h ↦ hγ (Fin.ext (by simp [j_last, h])); have := γ.2; omega
    by_cases hprev : γ = j_prev
    · exact hprev ▸ hR₀_prev
    · have hlt1 : γ.1 < j - 1 := by have : γ.1 ≠ j - 1 := fun h ↦ hprev (Fin.ext h); omega
      rw [hR₀_lt_cnt γ hlt1]
      let γ' : Fin j := ⟨γ.1, by omega⟩
      have hγ'_ne : γ' ≠ lastLetter (by omega) := fun h ↦ by
        have hv := congrArg Fin.val h; simp [γ'] at hv; omega
      have hcast : γ'.castSucc = γ := Fin.ext rfl
      have hc := hτ_multi γ'
      rw [hτ_split, List.count_append, List.count_append, List.count_replicate] at hc
      simp only [beq_iff_eq, hγ'_ne.symm, ↓reduceIte, add_zero] at hc
      have h1 := hτ₁_cnt γ' hγ'_ne; dsimp [m', a'] at hc h1; rw [hcast] at hc h1
      change τ₂.count γ' = m γ - a γ; omega
  have hσ₀_lt : ∀ ℓ : Fin (j + 1), ℓ.1 + 2 < j →
      wordCyclicCount (L₀ ++ List.replicate (m j_last) j_last ++ R₀) ℓ = s ℓ := fun ℓ hℓ ↦ by
    let p : Fin (j + 1) → Bool := fun x ↦ decide (x.1 < j - 1)
    have hnext_val : (diceCyclicNext ℓ).1 = ℓ.1 + 1 := val_diceCyclicNext_of_lt (by omega)
    have hfp (c : ℕ) {x : Fin (j + 1)} (hx : ¬ x.1 < j - 1) :
        (List.replicate c x).filter p = [] :=
      List.filter_eq_nil_iff.mpr fun y hy ↦ by
        rw [List.mem_replicate] at hy; rcases hy with ⟨_, rfl⟩; simp [p, hx]
    have ht1p : (τ₁.map Fin.castSucc).filter p = τ₁.map Fin.castSucc :=
      List.filter_eq_self.mpr fun x hx ↦ by simp [p, hτ₁'_lt x hx]
    have ht2p : (τ₂.map Fin.castSucc).filter p = τ₂.map Fin.castSucc :=
      List.filter_eq_self.mpr fun x hx ↦ by simp [p, hτ₂'_lt x hx]
    let ℓ' : Fin j := ⟨ℓ.1, by omega⟩; have hℓ'_cast : ℓ'.castSucc = ℓ := Fin.ext rfl
    have hnext'_eq : (⟨ℓ'.1 + 1, by dsimp [ℓ']; omega⟩ : Fin j).castSucc = diceCyclicNext ℓ :=
      Fin.ext (by rw [hnext_val]; rfl)
    let q : Fin j → Bool := fun x ↦ decide (x ≠ lastLetter (by omega))
    have ht1q : τ₁.filter q = τ₁ := List.filter_eq_self.mpr fun x hx ↦ by simp [q, hτ₁_ne x hx]
    have ht2q : τ₂.filter q = τ₂ := List.filter_eq_self.mpr fun x hx ↦ by simp [q, hτ₂_ne x hx]
    have hm0 : (List.replicate mn (lastLetter (by omega : 0 < j))).filter q = [] :=
      List.filter_eq_nil_iff.mpr fun x hx ↦ by
        rw [List.mem_replicate] at hx; rcases hx with ⟨_, rfl⟩; simp [q]
    have hfilt_τ : τ.filter q = τ₁ ++ τ₂ := by
      conv_lhs =>
        rw [hτ_split, List.filter_append, List.filter_append, ht1q, hm0, ht2q, List.append_nil]
    have hmap : wordWinCount ((τ₁ ++ τ₂).map Fin.castSucc) ℓ (diceCyclicNext ℓ) =
        wordWinCount (τ₁ ++ τ₂) ℓ' ⟨ℓ'.1 + 1, by dsimp [ℓ']; omega⟩ := by
      rw [← wordWinCount_map_castSucc (τ₁ ++ τ₂) ℓ' ⟨ℓ'.1 + 1, by dsimp [ℓ']; omega⟩]
      exact congrArg₂ (wordWinCount _) hℓ'_cast.symm hnext'_eq.symm
    rw [wordCyclicCount_def, ← wordWinCount_filter_eq_of_mem _ p
      (decide_eq_true_eq.mpr (by omega))
      (decide_eq_true_eq.mpr (by rw [hnext_val]; omega))]
    rw [List.filter_append, List.filter_append, List.filter_append, List.filter_append,
      hfp (a j_prev) (by dsimp [j_prev]; omega), ht1p, hfp (m j_last) (by simp [j_last]),
      hfp (m j_prev - a j_prev) (by dsimp [j_prev]; omega), ht2p,
      List.nil_append, List.append_nil, List.nil_append, ← List.map_append, hmap, ← hfilt_τ,
      wordWinCount_filter_eq_of_mem τ q
        (decide_eq_true_eq.mpr fun h ↦ by have hv := congrArg Fin.val h; simp [ℓ'] at hv; omega)
        (decide_eq_true_eq.mpr fun h ↦ by have hv := congrArg Fin.val h; simp [ℓ'] at hv; omega)]
    simpa [s', hℓ'_cast] using hτ_win ℓ' hℓ
  have hσ₀_pprev : wordCyclicCount (L₀ ++ List.replicate (m j_last) j_last ++ R₀) j_pprev =
      a j_pprev * (m j_prev - a j_prev) := by
    have hnext : diceCyclicNext j_pprev = j_prev := by
      ext; rw [val_diceCyclicNext_of_lt (by dsimp [j_pprev]; omega)]; dsimp [j_pprev, j_prev]; omega
    have hne1 : j_last ≠ j_pprev := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [j_last, j_pprev] at hv; simp at hv; omega
    have hne2 : j_last ≠ j_prev := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [j_last, j_prev] at hv; simp at hv; omega
    have hmid1 : (List.replicate (m j_last) j_last).count j_pprev = 0 := by
      simp [List.count_replicate, hne1]
    have hmid2 : (List.replicate (m j_last) j_last).count j_prev = 0 := by
      simp [List.count_replicate, hne2]
    have hcL : (L₀ ++ List.replicate (m j_last) j_last).count j_pprev = a j_pprev := by
      rw [List.count_append, hL₀_cnt j_pprev hne1.symm, hmid1, add_zero]
    rw [wordCyclicCount_def, hnext, wordWinCount_append, wordWinCount_append,
      wordWinCount_replicate_of_ne _ (Or.inl hne1)]
    change wordWinCount L₀ j_pprev j_prev = 0 at hL₀_win0
    change wordWinCount R₀ j_pprev j_prev = 0 at hR₀_win0
    rw [hL₀_win0, hR₀_win0, hcL, hR₀_cnt j_prev hne2.symm, hmid2]; ring
  let γ₁ := a j_pprev * a j_prev; let γ₂ := (m j_pprev - a j_pprev) * (m j_prev - a j_prev)
  have hiter : ∀ i ≤ γ₁ + γ₂, ∃ L R : List (Fin (j + 1)),
      (∀ x ∈ L, x.1 < j) ∧ (∀ x ∈ R, x.1 < j) ∧
      (∀ γ : Fin (j + 1), L.count γ = L₀.count γ) ∧ (∀ γ : Fin (j + 1), R.count γ = R₀.count γ) ∧
      wordWinCount L j_pprev j_prev + wordWinCount R j_pprev j_prev = i ∧
      wordCyclicCount (L ++ List.replicate (m j_last) j_last ++ R) j_pprev =
        a j_pprev * (m j_prev - a j_prev) + i ∧
      (∀ ℓ : Fin (j + 1), ℓ.1 + 2 < j →
        wordCyclicCount (L ++ List.replicate (m j_last) j_last ++ R) ℓ = s ℓ) := by
    intro i; induction i with
    | zero =>
      intro _; change wordWinCount L₀ j_pprev j_prev = 0 at hL₀_win0
      change wordWinCount R₀ j_pprev j_prev = 0 at hR₀_win0
      exact ⟨L₀, R₀, hL₀_lt, hR₀_lt, fun _ ↦ rfl, fun _ ↦ rfl,
        by omega, by simpa using hσ₀_pprev, hσ₀_lt⟩
    | succ i ihi =>
      intro hi; obtain ⟨L, R, hL_lt, hR_lt, hL_cnt, hR_cnt, hsum, hpprev, hlt⟩ := ihi (by omega)
      have hne_prev : j_pprev ≠ j_prev := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [j_pprev, j_prev] at hv; omega
      have hne1 : j_pprev ≠ j_last := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [j_pprev, j_last] at hv; simp at hv; omega
      have hne2 : j_prev ≠ j_last := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [j_prev, j_last] at hv; simp at hv; omega
      have hL_prod : L.count j_pprev * L.count j_prev = γ₁ := by
        rw [hL_cnt j_pprev, hL_cnt j_prev, hL₀_cnt j_pprev hne1, hL₀_cnt j_prev hne2]
      have hR_prod : R.count j_pprev * R.count j_prev = γ₂ := by
        rw [hR_cnt j_pprev, hR_cnt j_prev, hR₀_cnt j_pprev hne1, hR₀_cnt j_prev hne2]
      have hL_le : wordWinCount L j_pprev j_prev ≤ L.count j_pprev * L.count j_prev := by
        linarith [wordWinCount_add_swap L hne_prev]
      by_cases hL_win : wordWinCount L j_pprev j_prev < L.count j_pprev * L.count j_prev
      · obtain ⟨L', hL'_cnt, hL'_win, hL'_pprev, hL'_other⟩ :=
          step_swap_in_block hj [] (List.replicate (m j_last) j_last ++ R) L hL_lt hL_win
        simp only [List.nil_append] at hL'_pprev hL'_other
        change wordWinCount L' j_pprev j_prev = wordWinCount L j_pprev j_prev + 1 at hL'_win
        have hL'_lt : ∀ x ∈ L', x.1 < j := fun x hx ↦
          hL_lt x (List.count_pos_iff.mp (by rw [← hL'_cnt x]; exact List.count_pos_iff.mpr hx))
        refine ⟨L', R, hL'_lt, hR_lt, fun γ ↦ (hL'_cnt γ).trans (hL_cnt γ), hR_cnt,
          by omega, ?_, fun ℓ hℓ ↦ ?_⟩
        · rw [List.append_assoc, hL'_pprev, ← List.append_assoc, hpprev]; omega
        · have hℓne : ℓ ≠ j_pprev := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp [j_pprev] at hv; omega
          rw [List.append_assoc, hL'_other ℓ hℓne, ← List.append_assoc, hlt ℓ hℓ]
      · have hR_win : wordWinCount R j_pprev j_prev < R.count j_pprev * R.count j_prev := by omega
        obtain ⟨R', hR'_cnt, hR'_win, hR'_pprev, hR'_other⟩ :=
          step_swap_in_block hj (L ++ List.replicate (m j_last) j_last) [] R hR_lt hR_win
        simp only [List.append_nil] at hR'_pprev hR'_other
        change wordWinCount R' j_pprev j_prev = wordWinCount R j_pprev j_prev + 1 at hR'_win
        have hR'_lt : ∀ x ∈ R', x.1 < j := fun x hx ↦
          hR_lt x (List.count_pos_iff.mp (by rw [← hR'_cnt x]; exact List.count_pos_iff.mpr hx))
        refine ⟨L, R', hL_lt, hR'_lt, hL_cnt, fun γ ↦ (hR'_cnt γ).trans (hR_cnt γ),
          by omega, ?_, fun ℓ hℓ ↦ ?_⟩
        · rw [hR'_pprev, hpprev]; omega
        · have hℓne : ℓ ≠ j_pprev := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp [j_pprev] at hv; omega
          rw [hR'_other ℓ hℓne, hlt ℓ hℓ]
  have hpprev_lt : j_pprev.1 + 2 < j + 1 := by dsimp [j_pprev]; omega
  have hbound := hs j_pprev hpprev_lt
  have hr_eq : (⟨j_pprev.1 + 1, by dsimp [j_pprev]; omega⟩ : Fin (j + 1)) = j_prev := by
    ext; dsimp [j_pprev, j_prev]; omega
  rw [hr_eq] at hbound
  have hprod_prev : a j_pprev * m j_prev = a j_pprev * (m j_prev - a j_prev) + γ₁ := by
    conv_lhs => rw [← Nat.sub_add_cancel ha_prev, Nat.mul_add]
  let ψ := s j_pprev - a j_pprev * (m j_prev - a j_prev)
  obtain ⟨L, R, hL_lt, hR_lt, hL_cnt, hR_cnt, _, hpprev, hlt⟩ :=
    hiter ψ (by dsimp [ψ, γ₁, γ₂]; omega)
  let σ := L ++ List.replicate (m j_last) j_last ++ R
  have hL_ne : ∀ x ∈ L, x ≠ j_last := fun x hx heq ↦ by
    have := hL_lt x hx; rw [heq] at this; dsimp [j_last] at this; simp at this
  have hR_ne : ∀ x ∈ R, x ≠ j_last := fun x hx heq ↦ by
    have := hR_lt x hx; rw [heq] at this; dsimp [j_last] at this; simp at this
  refine ⟨σ, ?_, ?_, fun i hi ↦ ?_⟩
  · rw [isMultiWord_iff]; intro γ; by_cases hγ : γ = j_last
    · subst hγ; simp [σ, List.count_append, List.count_eq_zero.mpr (fun h ↦ hL_ne j_last h rfl),
        List.count_eq_zero.mpr (fun h ↦ hR_ne j_last h rfl)]
    · simp only [σ, List.count_append, List.count_replicate, beq_iff_eq, Ne.symm hγ,
        ↓reduceIte, add_zero, hL_cnt γ, hR_cnt γ, hL₀_cnt γ hγ, hR₀_cnt γ hγ]
      have haγ := ha γ hγ; omega
  · rw [isCentralWordOfType_iff]
    exact ⟨L, R, m j_last, hm j_last, hL_ne, hR_ne, rfl, fun γ hγ ↦ (hL_cnt γ).trans (hL₀_cnt γ hγ)⟩
  · by_cases hilt : i.1 + 2 < j
    · have hnext : (⟨i.1 + 1, by omega⟩ : Fin (j + 1)) = diceCyclicNext i := by
        ext; rw [val_diceCyclicNext_of_lt (by omega)]
      rw [hnext, ← wordCyclicCount_def]; exact hlt i hilt
    · have hieq : i = j_pprev := by ext; dsimp [j_pprev]; omega
      subst hieq
      have hnext : (⟨j_pprev.1 + 1, by omega⟩ : Fin (j + 1)) = diceCyclicNext j_pprev := by
        ext; rw [val_diceCyclicNext_of_lt (by dsimp [j_pprev]; omega)]
      rw [hnext, ← wordCyclicCount_def, hpprev]; dsimp [ψ]; omega

private lemma exists_centralWord_wordWinCount_aux :
    ∀ k : ℕ, ∀ (m a s : Fin (k + 3) → ℕ),
      (∀ i, 0 < m i) → (∀ i ≠ lastLetter (by omega), a i ≤ m i) →
      (∀ (i : Fin (k + 3)) (hi : i.1 + 2 < k + 3), let r : Fin (k + 3) := ⟨i.1 + 1, by omega⟩
        a i * (m r - a r) ≤ s i ∧ s i ≤ a i * m r + (m i - a i) * (m r - a r)) →
      ∃ σ : List (Fin (k + 3)), IsMultiWord m σ ∧ IsCentralWordOfType (by omega) σ a ∧
        ∀ (i : Fin (k + 3)) (hi : i.1 + 2 < k + 3), wordWinCount σ i ⟨i.1 + 1, by omega⟩ = s i := by
  intro k; induction k with
  | zero =>
    intro m a s hm ha hs
    obtain ⟨σ, hmulti, hcentral, hwin⟩ :=
      kklls_central_word_exists m a hm ha (s 0) (hs 0 (by decide))
    refine ⟨σ, hmulti, hcentral, fun i hi ↦ ?_⟩
    have hi2 := i.2; have hi0 : i = 0 := by ext; simp; omega
    subst hi0; simpa using hwin
  | succ k ih =>
    exact exists_centralWord_wordWinCount_step (k + 3) (by omega) ih

/-- Lemma `\label{mainLem1}`: for `3 ≤ n`, positive `m`, `a i ≤ m i` for `i ≠ lastLetter`, and
targets `s i` in `[a i * (m (i+1) - a (i+1)), a i * m (i+1) + (m i - a i) * (m (i+1) - a (i+1))]`
for `i = 0, ..., n - 3`, there exists a central `m`-multiword `σ` of type `a` attaining
`wordWinCount σ i ⟨i + 1, _⟩ = s i` for all `i.1 + 2 < n`. -/
theorem exists_centralWord_wordWinCount {n : ℕ} (hn : 3 ≤ n) (m a s : Fin n → ℕ)
    (hm : ∀ i : Fin n, 0 < m i)
    (ha : ∀ i : Fin n, i ≠ lastLetter (by omega) → a i ≤ m i)
    (hs : ∀ (i : Fin n) (hi : i.1 + 2 < n),
      let j : Fin n := ⟨i.1 + 1, by omega⟩
      a i * (m j - a j) ≤ s i ∧ s i ≤ a i * m j + (m i - a i) * (m j - a j)) :
    ∃ σ : List (Fin n),
      IsMultiWord m σ ∧
      IsCentralWordOfType (by omega) σ a ∧
      ∀ (i : Fin n) (hi : i.1 + 2 < n),
        wordWinCount σ i ⟨i.1 + 1, by omega⟩ = s i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact exists_centralWord_wordWinCount_aux k m a s hm ha hs

end InductiveConstruction

end Papers.arxiv_2505_21950
