module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luís Cunha, Mário Medina, "Binary Jumbled
   Indexing: Suffix tree histogram", arXiv:2501.00111, https://arxiv.org/abs/2501.00111.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2501_00111.WindowizeJBM
import CslibFrontier.Foundations.Data.List.Extract
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma 1 and Theorem 2: Optimality of Maximal Run Factors and `Ω(n + ρ^2)` Lower Bound

This module formalizes Section 4 (`main.tex:923-950`) of Luís Cunha and Mário Medina,
*Binary Jumbled Indexing: Suffix tree histogram* (`arXiv:2501.00111`):

- **Lemma 1 (`lm:runs`, `main.tex:923-941`)**:
  - Adjacent step dichotomy `T[i] = T[i - 1] ∨ T[i] = T[i - 1] + 1` (`maxOnes_eq_pred_or_succ`).
  - Boundary-`1` necessity when `T[i] = T[i - 1] + 1` (`max_factor_starts_ends_one_of_step`).
  - Maximal `1`-run-enclosing necessity at every peak length `IsPeakLength w i`
    (`max_factor_isMaximalRunFactor_of_peak`), neighbor-lookup sufficiency and operation savings
    at every non-peak length (`maxOnes_eq_neighbor_of_not_peak`), and combined statement
    `lemma_runs`.
- **Genuine adversary lower bounds**:
  - Bit-query decision tree (`BitQueryTree`) lower bound `n ≤ t.depth` for computing
    `maxOnes` (`bitQueryTree_depth_ge_of_maxOnes`).
  - Comparison decision tree (`ComparisonMaxTree`) lower bound `m - 1 ≤ t.depth` for finding a
    maximum of `m` unordered values (`comparisonMaxTree_depth_ge`), proved via graph connectivity.
  - Realizability of equal-length `k`-run blocks (`exists_equal_length_k_run_word`): for every
    `ρ ≥ 1`, `2 ≤ k ≤ ρ`, and positive `1`-run lengths `A : Fin ρ → ℕ`, there exists a genuine
    binary word `w` with `ρ` runs of `1`s where all `ρ - k + 1` blocks of `k` consecutive `1`-runs
    share a common binary length `s_k` and `maxOnes w s_k = max_i ∑_{r=i}^{i+k-1} A r`.
  - **Theorem 2 (`thm:lowerlimit`, `main.tex:943-949`)**: for every run-comparison indexing
    algorithm `alg : RunComparisonIndexer n ρ`, `n + ρ (ρ - 1) / 2 ≤ alg.worstCaseCost`
    (`theorem_lowerlimit_exact`) and `(1 / 4) (n + ρ^2) ≤ alg.worstCaseCost` for `ρ ≥ 2`
    (`theorem_lowerlimit_omega`), accompanied by an unconditional non-vacuity construction
    (`runComparisonIndexer_nonvacuous`) attaining exact cost `n + ρ (ρ - 1) / 2`, plus the
    simultaneous constant-length obstruction remark (`no_simultaneous_const_len_two_three`).
-/

public section

namespace Papers.arxiv_2501_00111

open scoped BigOperators

/-! ### Lemma 1 (`lm:runs`, `main.tex:923-941`) -/

/-- Adjacent step dichotomy: for `1 ≤ i ≤ w.length`, `maxOnes w i` equals either
`maxOnes w (i - 1)` or `maxOnes w (i - 1) + 1` (`main.tex:926`). -/
theorem maxOnes_eq_pred_or_succ (w : List Bool) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ w.length) :
    maxOnes w i = maxOnes w (i - 1) ∨ maxOnes w i = maxOnes w (i - 1) + 1 := by
  have h1 := maxOnes_le_succ w (l := i - 1) (by omega)
  have h2 := maxOnes_succ_le_succ w (l := i - 1) (by omega)
  have hsub : i - 1 + 1 = i := by omega
  rw [hsub] at h1 h2
  omega

/-- If `maxOnes w i = maxOnes w (i - 1) + 1`, then every maximum-`1` factor of length `i` must
begin with `1` and end with `1` (`main.tex:928`). -/
theorem max_factor_starts_ends_one_of_step (w : List Bool) {i s : ℕ}
    (hi1 : 1 ≤ i) (hsi : s + i ≤ w.length)
    (hstep : maxOnes w i = maxOnes w (i - 1) + 1)
    (hmax : (w.extract s (s + i)).count true = maxOnes w i) :
    w[s]? = some true ∧ w[s + i - 1]? = some true := by
  constructor
  · by_contra hne
    have hfirst : (w.extract s (s + 1)).count true = 0 := by
      have hsing : w.extract s (s + 1) = [w[s]'(by omega)] :=
        List.extract_eq_singleton (List.getElem?_eq_getElem (by omega))
      rw [hsing, List.count_singleton]
      have hval : w[s]'(by omega) = false := by
        cases hv : w[s]'(by omega)
        · rfl
        · exact (hne (by rw [List.getElem?_eq_getElem (by omega), hv])).elim
      simp [hval]
    have hsplit : w.extract s (s + 1) ++ w.extract (s + 1) (s + i) = w.extract s (s + i) :=
      List.extract_append_extract w (by omega) (by omega)
    have hrest : (w.extract (s + 1) ((s + 1) + (i - 1))).count true = maxOnes w i := by
      have hend : (s + 1) + (i - 1) = s + i := by omega
      rw [hend]
      have hc := congrArg (List.count true) hsplit
      rw [List.count_append, hfirst, Nat.zero_add, hmax] at hc
      exact hc
    have hle := count_extract_le_maxOnes w (i := s + 1) (l := i - 1) (by omega)
    omega
  · by_contra hne
    have hlast : (w.extract (s + i - 1) (s + i)).count true = 0 := by
      have hsing : w.extract (s + i - 1) (s + i) = [w[s + i - 1]'(by omega)] := by
        have h1 : (s + i - 1) + 1 = s + i := by omega
        have hs := List.extract_eq_singleton
          (List.getElem?_eq_getElem (l := w) (i := s + i - 1) (by omega))
        rwa [h1] at hs
      rw [hsing, List.count_singleton]
      have hval : w[s + i - 1]'(by omega) = false := by
        cases hv : w[s + i - 1]'(by omega)
        · rfl
        · exact (hne (by rw [List.getElem?_eq_getElem (by omega), hv])).elim
      simp [hval]
    have hsplit : w.extract s (s + i - 1) ++ w.extract (s + i - 1) (s + i) =
        w.extract s (s + i) :=
      List.extract_append_extract w (by omega) (by omega)
    have hrest : (w.extract s (s + (i - 1))).count true = maxOnes w i := by
      have hend : s + (i - 1) = s + i - 1 := by omega
      rw [hend]
      have hc := congrArg (List.count true) hsplit
      rw [List.count_append, hlast, Nat.add_zero, hmax] at hc
      exact hc
    have hle := count_extract_le_maxOnes w (i := s) (l := i - 1) (by omega)
    omega

/-- A length `i` is a *peak length* of `w` if `1 ≤ i ≤ w.length`, `T[i] = T[i - 1] + 1`, and
`T[i]` cannot be inferred from `T[i + 1] - 1` (i.e. `i = w.length` or `T[i + 1] = T[i]`). -/
@[expose]
def IsPeakLength (w : List Bool) (i : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ w.length ∧
    maxOnes w i = maxOnes w (i - 1) + 1 ∧
    (i = w.length ∨ maxOnes w (i + 1) = maxOnes w i)

/-- At every peak length `i`, every maximum-`1` factor of length `i` is a maximal `1`-run-enclosing
factor — it begins and ends in `1` with no immediately adjacent `1`s outside it (Lemma 1,
`main.tex:931-939`). -/
theorem max_factor_isMaximalRunFactor_of_peak (w : List Bool) {i s : ℕ}
    (hpeak : IsPeakLength w i) (hsi : s + i ≤ w.length)
    (hmax : (w.extract s (s + i)).count true = maxOnes w i) :
    IsMaximalRunFactor true w s (s + i) := by
  rcases hpeak with ⟨hi1, hilen, hstep, hflat⟩
  have ⟨hstart, hend⟩ := max_factor_starts_ends_one_of_step w hi1 hsi hstep hmax
  refine ⟨by omega, hsi, hstart, ?_, by simpa using hend, ?_⟩
  · by_cases hs0 : s = 0
    · exact Or.inl hs0
    · right
      intro hprev
      have hflat' : maxOnes w (i + 1) = maxOnes w i := by
        rcases hflat with rfl | h
        · omega
        · exact h
      have hsing : w.extract (s - 1) s = [true] := by
        have h1 : (s - 1) + 1 = s := by omega
        conv_lhs => rw [← h1]
        exact List.extract_eq_singleton hprev
      have hsplit : w.extract (s - 1) s ++ w.extract s (s + i) =
          w.extract (s - 1) ((s - 1) + (i + 1)) := by
        have h2 : (s - 1) + (i + 1) = s + i := by omega
        rw [h2]
        exact List.extract_append_extract w (by omega) (by omega)
      have hcnt : (w.extract (s - 1) ((s - 1) + (i + 1))).count true = maxOnes w i + 1 := by
        rw [← hsplit, List.count_append, hsing, hmax]
        simp [Nat.add_comm]
      have hle := count_extract_le_maxOnes w (i := s - 1) (l := i + 1) (by omega)
      omega
  · intro hnext
    have hsi_lt : s + i < w.length := by
      by_contra hge
      have hnone : w[s + i]? = none := List.getElem?_eq_none (by omega)
      rw [hnone] at hnext
      cases hnext
    have hflat' : maxOnes w (i + 1) = maxOnes w i := by
      rcases hflat with rfl | h
      · omega
      · exact h
    have hsing : w.extract (s + i) (s + i + 1) = [true] :=
      List.extract_eq_singleton hnext
    have hsplit : w.extract s (s + i) ++ w.extract (s + i) (s + i + 1) =
        w.extract s (s + (i + 1)) := by
      have h2 : s + i + 1 = s + (i + 1) := by omega
      rw [← h2]
      exact List.extract_append_extract w (by omega) (by omega)
    have hcnt : (w.extract s (s + (i + 1))).count true = maxOnes w i + 1 := by
      rw [← hsplit, List.count_append, hsing, hmax]
      simp
    have hle := count_extract_le_maxOnes w (i := s) (l := i + 1) (by omega)
    omega

/-- At every non-peak length `1 ≤ i ≤ w.length`, `maxOnes w i` is determined by a single
neighbor value (`maxOnes w (i - 1)` or `maxOnes w (i + 1) - 1`), whereas there are
`w.length - i + 1` starting positions of length-`i` factors in `w` (Lemma 1,
`main.tex:936-938`). -/
theorem maxOnes_eq_neighbor_of_not_peak (w : List Bool) {i : ℕ}
    (hi1 : 1 ≤ i) (hi : i ≤ w.length) (hnp : ¬ IsPeakLength w i) :
    (maxOnes w i = maxOnes w (i - 1) ∨
      (i < w.length ∧ maxOnes w i = maxOnes w (i + 1) - 1)) ∧
    ((Finset.range (w.length + 1)).filter fun s ↦ s + i ≤ w.length).card = w.length - i + 1 := by
  refine ⟨?_, ?_⟩
  · rcases maxOnes_eq_pred_or_succ w hi1 hi with hpred | hstep
    · exact Or.inl hpred
    · right
      by_cases hlt : i < w.length
      · refine ⟨hlt, ?_⟩
        have hsucc := maxOnes_eq_pred_or_succ w (i := i + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hsucc
        rcases hsucc with hflat | hup
        · exact (hnp ⟨hi1, hi, hstep, Or.inr hflat⟩).elim
        · omega
      · exact (hnp ⟨hi1, hi, hstep, Or.inl (by omega)⟩).elim
  · have hEq : ((Finset.range (w.length + 1)).filter fun s ↦ s + i ≤ w.length) =
        Finset.range (w.length - i + 1) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hEq, Finset.card_range]

/-- **Lemma 1 (`lm:runs`, `main.tex:931-939`)**: to build the index table `T_{max_1}` from runs of
`1`s, indexing only maximal `1`-run-enclosing factors (beginning and ending in `1` with no
adjacent `1`s) is both necessary at all peak lengths and sufficient (via `windowize`) to recover
the complete table, while every non-peak length is determined by a single neighbor lookup rather
than checking all `w.length - i + 1` length-`i` factors. -/
theorem lemma_runs (w : List Bool) :
    (∀ i s, IsPeakLength w i → s + i ≤ w.length →
      (w.extract s (s + i)).count true = maxOnes w i →
      IsMaximalRunFactor true w s (s + i)) ∧
    (∀ A : ℕ → ℕ, (∀ l ≤ w.length, A l ≤ maxOnes w l) →
      (∀ i j, IsMaximalRunFactor true w i j → (w.extract i j).count true ≤ A (j - i)) →
      ∀ l ≤ w.length, windowize w.length A l = maxOnes w l) ∧
    (∀ i, 1 ≤ i → i ≤ w.length → ¬ IsPeakLength w i →
      (maxOnes w i = maxOnes w (i - 1) ∨
        (i < w.length ∧ maxOnes w i = maxOnes w (i + 1) - 1)) ∧
      ((Finset.range (w.length + 1)).filter fun s ↦ s + i ≤ w.length).card =
        w.length - i + 1) :=
  ⟨fun _ _ hpeak hsi hmax ↦ max_factor_isMaximalRunFactor_of_peak w hpeak hsi hmax,
   fun _ hup hcov ↦ windowize_eq_maxCount true w hup hcov,
   fun _ hi1 hi hnp ↦ maxOnes_eq_neighbor_of_not_peak w hi1 hi hnp⟩

/-! ### Bit-Query Decision-Tree Lower Bound (`≥ n`) -/

/-- A deterministic bit-query decision tree inspecting positions of an `n`-bit string. -/
inductive BitQueryTree (n : ℕ) (α : Type*) where
  /-- Return a value without further queries. -/
  | leaf (out : α) : BitQueryTree n α
  /-- Query bit `pos : Fin n` and branch on `false` vs `true`. -/
  | query (pos : Fin n) (ifFalse ifTrue : BitQueryTree n α) : BitQueryTree n α

/-- Evaluate a bit-query decision tree on input `w : Fin n → Bool`. -/
@[expose]
def BitQueryTree.eval {n : ℕ} {α : Type*} : BitQueryTree n α → (Fin n → Bool) → α
  | .leaf out, _ => out
  | .query pos ifF ifT, w => if w pos then ifT.eval w else ifF.eval w

/-- Worst-case query depth of a `BitQueryTree`. -/
@[expose]
def BitQueryTree.depth {n : ℕ} {α : Type*} : BitQueryTree n α → ℕ
  | .leaf _ => 0
  | .query _ ifF ifT => 1 + max ifF.depth ifT.depth

/-- Set of input positions queried by `t` on input `w`. -/
@[expose]
def BitQueryTree.queriesOn {n : ℕ} {α : Type*} :
    BitQueryTree n α → (Fin n → Bool) → Finset (Fin n)
  | .leaf _, _ => ∅
  | .query pos ifF ifT, w =>
    insert pos (if w pos then ifT.queriesOn w else ifF.queriesOn w)

/-- Number of positions queried on any input is at most `t.depth`. -/
theorem BitQueryTree.card_queriesOn_le_depth {n : ℕ} {α : Type*}
    (t : BitQueryTree n α) (w : Fin n → Bool) :
    (t.queriesOn w).card ≤ t.depth := by
  induction t with
  | leaf _ => simp [queriesOn, depth]
  | query pos ifF ifT ihF ihT =>
    simp only [queriesOn, depth]
    split_ifs
    · exact (Finset.card_insert_le _ _).trans (by omega)
    · exact (Finset.card_insert_le _ _).trans (by omega)

/-- Adversary invariance: two inputs agreeing on all positions queried along `t`'s path on `w₁`
yield identical outputs. -/
theorem BitQueryTree.eval_eq_of_agree {n : ℕ} {α : Type*}
    (t : BitQueryTree n α) {w₁ w₂ : Fin n → Bool}
    (hagree : ∀ p ∈ t.queriesOn w₁, w₁ p = w₂ p) :
    t.eval w₁ = t.eval w₂ := by
  induction t with
  | leaf _ => rfl
  | query pos ifF ifT ihF ihT =>
    simp only [eval]
    have hpos : w₁ pos = w₂ pos := hagree pos (Finset.mem_insert_self pos _)
    rw [← hpos]
    split_ifs with hb
    · refine ihT fun p hp ↦ hagree p ?_
      simp only [queriesOn, hb, ↓reduceIte]
      exact Finset.mem_insert_of_mem hp
    · refine ihF fun p hp ↦ hagree p ?_
      simp only [queriesOn, hb]
      exact Finset.mem_insert_of_mem hp

/-- Any bit-query decision tree that computes `maxOnes (List.ofFn w)` on `[0, n]` (in particular
at `l = n`) has worst-case depth at least `n`. -/
theorem bitQueryTree_depth_ge_of_maxOnes {n : ℕ} (t : BitQueryTree n (ℕ → ℕ))
    (hcorr : ∀ (w : Fin n → Bool) (l : ℕ), l ≤ n → t.eval w l = maxOnes (List.ofFn w) l) :
    n ≤ t.depth := by
  by_contra hlt
  let w₀ : Fin n → Bool := fun _ ↦ false
  have hcard : (t.queriesOn w₀).card < (Finset.univ : Finset (Fin n)).card := by
    have h1 := t.card_queriesOn_le_depth w₀
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨p, _, hp_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  let w₁ : Fin n → Bool := fun i ↦ if i = p then true else false
  have hagree : ∀ q ∈ t.queriesOn w₀, w₀ q = w₁ q := by
    intro q hq
    have hne : q ≠ p := fun hEq ↦ hp_not (hEq ▸ hq)
    simp [w₀, w₁, hne]
  have heval := congrFun (t.eval_eq_of_agree hagree) n
  rw [hcorr w₀ n (le_refl _), hcorr w₁ n (le_refl _)] at heval
  have h0 : maxOnes (List.ofFn w₀) n = 0 := by
    have hm := maxOnes_length (List.ofFn w₀)
    rw [List.length_ofFn] at hm
    rw [hm, List.count_eq_zero]
    intro hmem
    rw [List.mem_ofFn] at hmem
    rcases hmem with ⟨i, hi⟩
    exact Bool.noConfusion hi
  have h1 : 1 ≤ maxOnes (List.ofFn w₁) n := by
    have hm := maxOnes_length (List.ofFn w₁)
    rw [List.length_ofFn] at hm
    rw [hm]
    have hmem : true ∈ List.ofFn w₁ := by
      rw [List.mem_ofFn]
      exact ⟨p, by simp [w₁]⟩
    exact List.count_pos_iff.mpr hmem
  omega

/-- Recursive builder for `canonicalMaxOnesBitTree`. -/
private def canonicalMaxOnesBitTreeBuild (n k : ℕ) (_hk : k ≤ n + 1) (acc : List Bool) :
    BitQueryTree (n + 1) (ℕ → ℕ) :=
  if h : k < n + 1 then
    .query ⟨k, h⟩
      (canonicalMaxOnesBitTreeBuild n (k + 1) (by omega) (acc ++ [false]))
      (canonicalMaxOnesBitTreeBuild n (k + 1) (by omega) (acc ++ [true]))
  else
    .leaf (maxOnes acc)
termination_by n + 1 - k

/-- Explicit canonical bit-query tree reading all `n` bits and computing `maxOnes (List.ofFn w)`
with exact depth `n`. -/
def canonicalMaxOnesBitTree : ∀ n : ℕ, BitQueryTree n (ℕ → ℕ)
  | 0 => .leaf (maxOnes [])
  | n + 1 => canonicalMaxOnesBitTreeBuild n 0 (Nat.zero_le _) []

/-- Specification of `canonicalMaxOnesBitTree`: exact depth `n` and exact computation of
`maxOnes (List.ofFn w)`. -/
theorem canonicalMaxOnesBitTree_spec (n : ℕ) :
    (canonicalMaxOnesBitTree n).depth = n ∧
      ∀ (w : Fin n → Bool) (l : ℕ), l ≤ n →
        (canonicalMaxOnesBitTree n).eval w l = maxOnes (List.ofFn w) l := by
  cases n with
  | zero =>
    refine ⟨rfl, fun w l hl ↦ ?_⟩
    have hnil : List.ofFn w = [] := List.eq_nil_of_length_eq_zero (by simp)
    rw [hnil]; rfl
  | succ m =>
    have hbuild : ∀ (k : ℕ) (hk : k ≤ m + 1) (acc : List Bool),
        (canonicalMaxOnesBitTreeBuild m k hk acc).depth = m + 1 - k ∧
        ∀ (w : Fin (m + 1) → Bool),
          acc = (List.ofFn w).take k →
          (canonicalMaxOnesBitTreeBuild m k hk acc).eval w = maxOnes (List.ofFn w) := by
      intro k hk
      obtain ⟨d, hd⟩ : ∃ d, m + 1 - k = d := ⟨m + 1 - k, rfl⟩
      induction d generalizing k with
      | zero =>
        intro acc
        have hkeq : k = m + 1 := by omega
        rw [canonicalMaxOnesBitTreeBuild, dite_eq_right_of_eq_false (eq_false (by omega))]
        refine ⟨by simp [BitQueryTree.depth, hkeq], fun w hacc ↦ ?_⟩
        rw [hacc, hkeq, List.take_of_length_le (by simp : (List.ofFn w).length ≤ m + 1)]
        rfl
      | succ d' ih =>
        intro acc
        have hklt : k < m + 1 := by omega
        rw [canonicalMaxOnesBitTreeBuild, dite_eq_left_of_eq_true (eq_true hklt)]
        have ihF := ih (k + 1) (by omega) (by omega) (acc ++ [false])
        have ihT := ih (k + 1) (by omega) (by omega) (acc ++ [true])
        refine ⟨?_, fun w hacc ↦ ?_⟩
        · simp only [BitQueryTree.depth, ihF.1, ihT.1, max_self]
          omega
        · simp only [BitQueryTree.eval]
          have htake_succ : (List.ofFn w).take (k + 1) = acc ++ [w ⟨k, hklt⟩] := by
            have hlt_len : k < (List.ofFn w).length := by simp [hklt]
            rw [List.take_succ_eq_append_getElem hlt_len, hacc, List.getElem_ofFn]
          cases hw : w ⟨k, hklt⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ihF.2 w (by simpa [hw] using htake_succ.symm)
          · simp only [↓reduceIte]
            exact ihT.2 w (by simpa [hw] using htake_succ.symm)
    have h0 := hbuild 0 (Nat.zero_le _) []
    refine ⟨by simpa [canonicalMaxOnesBitTree] using h0.1, fun w l _ ↦ ?_⟩
    exact congrFun (h0.2 w (by simp)) l

/-! ### Comparison Decision-Tree Lower Bound (`≥ m - 1`) via Graph Connectivity -/

/-- A comparison decision tree finding an index maximizing a function `v : Fin m → ℕ`. -/
inductive ComparisonMaxTree (m : ℕ) where
  /-- Output candidate maximizer index `idx : Fin m`. -/
  | leaf (idx : Fin m) : ComparisonMaxTree m
  /-- Compare `v i ≤ v j` and branch accordingly. -/
  | branch (i j : Fin m) (ifLe ifGt : ComparisonMaxTree m) : ComparisonMaxTree m

/-- Evaluate a `ComparisonMaxTree` on an unordered tuple `v : Fin m → ℕ`. -/
@[expose]
def ComparisonMaxTree.eval {m : ℕ} : ComparisonMaxTree m → (Fin m → ℕ) → Fin m
  | .leaf idx, _ => idx
  | .branch i j ifLe ifGt, v => if v i ≤ v j then ifLe.eval v else ifGt.eval v

/-- Worst-case comparison depth of a `ComparisonMaxTree`. -/
@[expose]
def ComparisonMaxTree.depth {m : ℕ} : ComparisonMaxTree m → ℕ
  | .leaf _ => 0
  | .branch _ _ ifLe ifGt => 1 + max ifLe.depth ifGt.depth

/-- List of index pairs compared by `t` when evaluated on `v`. -/
@[expose]
def ComparisonMaxTree.tracePairs {m : ℕ} :
    ComparisonMaxTree m → (Fin m → ℕ) → List (Fin m × Fin m)
  | .leaf _, _ => []
  | .branch i j ifLe ifGt, v =>
    (i, j) :: (if v i ≤ v j then ifLe.tracePairs v else ifGt.tracePairs v)

/-- Length of `t.tracePairs v` is at most `t.depth`. -/
theorem ComparisonMaxTree.length_tracePairs_le_depth {m : ℕ}
    (t : ComparisonMaxTree m) (v : Fin m → ℕ) :
    (t.tracePairs v).length ≤ t.depth := by
  induction t with
  | leaf _ => simp [tracePairs, depth]
  | branch i j ifLe ifGt ihLe ihGt =>
    simp only [tracePairs, depth, List.length_cons]
    split_ifs <;> omega

/-- If two inputs `v₁, v₂` agree on the outcome of every comparison in `t.tracePairs v₁`, then
`t.eval v₁ = t.eval v₂`. -/
theorem ComparisonMaxTree.eval_eq_of_trace_agree {m : ℕ}
    (t : ComparisonMaxTree m) {v₁ v₂ : Fin m → ℕ}
    (hagree : ∀ p ∈ t.tracePairs v₁, (v₁ p.1 ≤ v₁ p.2 ↔ v₂ p.1 ≤ v₂ p.2)) :
    t.eval v₁ = t.eval v₂ := by
  induction t with
  | leaf _ => rfl
  | branch i j ifLe ifGt ihLe ihGt =>
    simp only [eval]
    have hcur : v₁ i ≤ v₁ j ↔ v₂ i ≤ v₂ j := hagree (i, j) List.mem_cons_self
    by_cases h1 : v₁ i ≤ v₁ j
    · have h2 : v₂ i ≤ v₂ j := hcur.mp h1
      simp only [h1, h2, ↓reduceIte]
      refine ihLe fun p hp ↦ hagree p ?_
      simp only [tracePairs, h1, ↓reduceIte]
      exact List.mem_cons_of_mem _ hp
    · have h2 : ¬ v₂ i ≤ v₂ j := fun h ↦ h1 (hcur.mpr h)
      simp only [h1, h2, ↓reduceIte]
      refine ihGt fun p hp ↦ hagree p ?_
      simp only [tracePairs, h1, ↓reduceIte]
      exact List.mem_cons_of_mem _ hp

/-- Undirected adjacency relation induced by a list of compared pairs. -/
private def compAdj {m : ℕ} (E : List (Fin m × Fin m)) (x y : Fin m) : Prop :=
  (x, y) ∈ E ∨ (y, x) ∈ E

/-- Reachability in the undirected comparison graph `E`. -/
private def compReach {m : ℕ} (E : List (Fin m × Fin m)) : Fin m → Fin m → Prop :=
  Relation.ReflTransGen (compAdj E)

private theorem compReach_symm {m : ℕ} {E : List (Fin m × Fin m)} {x y : Fin m}
    (h : compReach E x y) : compReach E y x := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    have hrev : compAdj E _ _ := hstep.symm
    exact Relation.ReflTransGen.head hrev ih

private theorem compReach_mono_cons {m : ℕ} {a b : Fin m} {E : List (Fin m × Fin m)} {x y : Fin m}
    (h : compReach E x y) : compReach ((a, b) :: E) x y := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    exact ih.tail (hstep.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _))

private theorem compReach_cons_iff {m : ℕ} (a b : Fin m) (E : List (Fin m × Fin m))
    (x y : Fin m) :
    compReach ((a, b) :: E) x y ↔
      compReach E x y ∨ (compReach E x a ∧ compReach E b y) ∨
        (compReach E x b ∧ compReach E a y) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl .refl
    | @tail z w _ hstep ih =>
      rcases hstep with hm | hm
      · rw [List.mem_cons] at hm
        rcases hm with hEq | hE
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inl ⟨h1, .refl⟩)
          · exact Or.inr (Or.inl ⟨h1, .refl⟩)
          · exact Or.inl h1
        · have hz : compReach E z w := Relation.ReflTransGen.single (Or.inl hE)
          rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (h1.trans hz)
          · exact Or.inr (Or.inl ⟨h1, h2.trans hz⟩)
          · exact Or.inr (Or.inr ⟨h1, h2.trans hz⟩)
      · rw [List.mem_cons] at hm
        rcases hm with hEq | hE
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inr ⟨h1, .refl⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨h1, .refl⟩)
        · have hz : compReach E z w := Relation.ReflTransGen.single (Or.inr hE)
          rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (h1.trans hz)
          · exact Or.inr (Or.inl ⟨h1, h2.trans hz⟩)
          · exact Or.inr (Or.inr ⟨h1, h2.trans hz⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact compReach_mono_cons h
    · have hab : compReach ((a, b) :: E) a b :=
        Relation.ReflTransGen.single (Or.inl List.mem_cons_self)
      exact (compReach_mono_cons h1).trans (hab.trans (compReach_mono_cons h2))
    · have hba : compReach ((a, b) :: E) b a :=
        Relation.ReflTransGen.single (Or.inr List.mem_cons_self)
      exact (compReach_mono_cons h1).trans (hba.trans (compReach_mono_cons h2))

/-- Adding an edge reduces the number of connected components by at most `1`, so a graph on
`Fin m` with fewer than `m - 1` edges cannot be connected. -/
private theorem exists_not_compReach_of_length_lt {m : ℕ} (E : List (Fin m × Fin m))
    (i₀ : Fin m) (hlt : E.length + 1 < m) :
    ∃ j₀ : Fin m, ¬ compReach E i₀ j₀ := by
  classical
  let comp (F : List (Fin m × Fin m)) (x : Fin m) : Finset (Fin m) :=
    Finset.univ.filter fun y ↦ compReach F x y
  let numComps (F : List (Fin m × Fin m)) : ℕ :=
    (Finset.univ.image (comp F)).card
  have hcomp_eq_of_reach : ∀ F x y, compReach F x y → comp F x = comp F y := by
    intro F x y hxy
    ext z
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hxz ↦ (compReach_symm hxy).trans hxz, fun hyz ↦ hxy.trans hyz⟩
  have hbound : ∀ F : List (Fin m × Fin m), m ≤ numComps F + F.length := by
    intro F
    induction F with
    | nil =>
      have hinj : Function.Injective (comp ([] : List (Fin m × Fin m))) := by
        intro x y hEq
        have hx : x ∈ comp [] y := by
          rw [← hEq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
        simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        cases hx with
        | refl => rfl
        | tail _ hstep => rcases hstep with h | h <;> simp at h
      have hcard : numComps [] = m := by
        dsimp only [numComps]
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      omega
    | cons e rest ih =>
      rcases e with ⟨a, b⟩
      -- Every component in `rest` other than `comp rest a` and `comp rest b` stays identical in
      -- `(a, b) :: rest`, and `comp ((a, b) :: rest) a` is an additional distinct component!
      let oldComps := Finset.univ.image (comp rest)
      let newComps := Finset.univ.image (comp ((a, b) :: rest))
      let untouched := oldComps \ {comp rest a, comp rest b}
      have hsub : untouched ⊆ newComps.erase (comp ((a, b) :: rest) a) := by
        intro K hK
        rw [Finset.mem_sdiff, Finset.mem_image] at hK
        rcases hK with ⟨⟨x, _, rfl⟩, hnot⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hna : ¬ compReach rest x a := fun h ↦ hnot.1 (hcomp_eq_of_reach rest x a h)
        have hnb : ¬ compReach rest x b := fun h ↦ hnot.2 (hcomp_eq_of_reach rest x b h)
        have hsame : comp ((a, b) :: rest) x = comp rest x := by
          ext y
          simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and, compReach_cons_iff]
          constructor
          · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
            · exact h
            · exact (hna h1).elim
            · exact (hnb h1).elim
          · exact Or.inl
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hsame⟩⟩
        intro hEq
        have ha_mem : a ∈ comp rest x := by
          rw [hEq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
        simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at ha_mem
        exact hna ha_mem
      have hmem_a : comp ((a, b) :: rest) a ∈ newComps :=
        Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
      have h1 : oldComps.card ≤ untouched.card + 2 := by
        have hcard2 : ({comp rest a, comp rest b} : Finset (Finset (Fin m))).card ≤ 2 :=
          Finset.card_le_two
        have hsdiff : untouched.card + (oldComps ∩ {comp rest a, comp rest b}).card =
            oldComps.card :=
          Finset.card_sdiff_add_card_inter oldComps {comp rest a, comp rest b}
        have hinter : (oldComps ∩ {comp rest a, comp rest b}).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_right).trans hcard2
        omega
      have h2 : untouched.card ≤ newComps.card - 1 := by
        have := Finset.card_le_card hsub
        rwa [Finset.card_erase_of_mem hmem_a] at this
      have hpos_new : 1 ≤ newComps.card := Finset.card_pos.mpr ⟨_, hmem_a⟩
      have hstep : numComps rest ≤ numComps ((a, b) :: rest) + 1 := by
        dsimp only [numComps, oldComps, newComps] at h1 h2 hpos_new ih ⊢
        omega
      simp only [List.length_cons]
      omega
  have hge2 : 2 ≤ numComps E := by
    have := hbound E
    omega
  by_contra hall
  push Not at hall
  have hconst : ∀ x : Fin m, comp E x = comp E i₀ :=
    fun x ↦ hcomp_eq_of_reach E x i₀ (compReach_symm (hall x))
  have himg_sub : Finset.univ.image (comp E) ⊆ {comp E i₀} := by
    intro K hK
    rw [Finset.mem_image] at hK
    rcases hK with ⟨x, _, rfl⟩
    rw [Finset.mem_singleton]
    exact hconst x
  have hle1 : numComps E ≤ 1 := by
    calc
      numComps E ≤ ({comp E i₀} : Finset (Finset (Fin m))).card := Finset.card_le_card himg_sub
      _ = 1 := Finset.card_singleton _
  omega

/-- Classical comparison-model lower bound (Theorem 2's proof, `main.tex:948`): any comparison
decision tree finding a maximizer of an unordered tuple `v : Fin m → ℕ` has worst-case comparison
depth at least `m - 1`. -/
theorem comparisonMaxTree_depth_ge {m : ℕ} (t : ComparisonMaxTree m)
    (hcorr : ∀ (v : Fin m → ℕ) (i : Fin m), v i ≤ v (t.eval v)) :
    m - 1 ≤ t.depth := by
  by_cases hm : m ≤ 1
  · omega
  · by_contra hlt
    classical
    let v₀ : Fin m → ℕ := fun _ ↦ 0
    let E := t.tracePairs v₀
    have hElen : E.length + 1 < m := by
      have : E.length ≤ t.depth := t.length_tracePairs_le_depth v₀
      omega
    let i₀ := t.eval v₀
    obtain ⟨j₀, hj₀⟩ := exists_not_compReach_of_length_lt E i₀ hElen
    let v₁ : Fin m → ℕ := fun x ↦ if compReach E i₀ x then 0 else 1
    have hagree : ∀ p ∈ E, (v₀ p.1 ≤ v₀ p.2 ↔ v₁ p.1 ≤ v₁ p.2) := by
      intro p hp
      have hreach_iff : compReach E i₀ p.1 ↔ compReach E i₀ p.2 :=
        ⟨fun h ↦ h.trans (Relation.ReflTransGen.single (Or.inl hp)),
         fun h ↦ h.trans (Relation.ReflTransGen.single (Or.inr hp))⟩
      have hv1_eq : v₁ p.1 = v₁ p.2 := by
        dsimp only [v₁]
        by_cases h : compReach E i₀ p.1
        · simp [h, hreach_iff.mp h]
        · simp [h, mt hreach_iff.mpr h]
      simp [v₀, hv1_eq]
    have heval : t.eval v₁ = i₀ := (t.eval_eq_of_trace_agree hagree).symm
    have hmax := hcorr v₁ j₀
    rw [heval] at hmax
    have hi0_val : v₁ i₀ = 0 := by
      simp only [v₁, show compReach E i₀ i₀ from .refl, ↓reduceIte]
    have hj0_val : v₁ j₀ = 1 := by simp [v₁, hj₀]
    omega

/-- Recursive linear-scan helper for `canonicalComparisonMaxTree`. -/
private def canonicalComparisonMaxTreeScan (m k : ℕ) (_hk : k ≤ m) (best : Fin (m + 1)) :
    ComparisonMaxTree (m + 1) :=
  if h : k < m then
    let next : Fin (m + 1) := ⟨k + 1, by omega⟩
    .branch best next
      (canonicalComparisonMaxTreeScan m (k + 1) (by omega) next)
      (canonicalComparisonMaxTreeScan m (k + 1) (by omega) best)
  else
    .leaf best
termination_by m - k

/-- Explicit canonical linear-scan comparison tree maximizing over `Fin m` with exact depth
`m - 1` (for `m ≥ 1`). -/
def canonicalComparisonMaxTree : ∀ m : ℕ, 1 ≤ m → ComparisonMaxTree m
  | 0, hm => (Nat.not_lt_zero _ hm).elim
  | m + 1, _ => canonicalComparisonMaxTreeScan m 0 (Nat.zero_le _) ⟨0, Nat.succ_pos m⟩

/-- Specification of `canonicalComparisonMaxTree`: exact depth `m - 1` and exact maximizer. -/
theorem canonicalComparisonMaxTree_spec {m : ℕ} (hm : 1 ≤ m) :
    (canonicalComparisonMaxTree m hm).depth = m - 1 ∧
      ∀ (v : Fin m → ℕ) (i : Fin m), v i ≤ v ((canonicalComparisonMaxTree m hm).eval v) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hscan : ∀ (k : ℕ) (hk : k ≤ m') (best : Fin (m' + 1)),
      (canonicalComparisonMaxTreeScan m' k hk best).depth = m' - k ∧
      ∀ (v : Fin (m' + 1) → ℕ),
        (∀ j : Fin (m' + 1), j.1 ≤ k → v j ≤ v best) →
        ∀ i : Fin (m' + 1), v i ≤ v ((canonicalComparisonMaxTreeScan m' k hk best).eval v) := by
    intro k hk
    obtain ⟨d, hd⟩ : ∃ d, m' - k = d := ⟨m' - k, rfl⟩
    induction d generalizing k with
    | zero =>
      intro best
      have hkeq : k = m' := by omega
      rw [canonicalComparisonMaxTreeScan, dite_eq_right_of_eq_false (eq_false (by omega))]
      refine ⟨by simp [ComparisonMaxTree.depth, hkeq], fun v hbest i ↦ hbest i (by omega)⟩
    | succ d' ih =>
      intro best
      have hklt : k < m' := by omega
      rw [canonicalComparisonMaxTreeScan, dite_eq_left_of_eq_true (eq_true hklt)]
      have ih1 := ih (k + 1) (by omega) (by omega) ⟨k + 1, by omega⟩
      have ih2 := ih (k + 1) (by omega) (by omega) best
      refine ⟨?_, fun v hbest i ↦ ?_⟩
      · simp only [ComparisonMaxTree.depth, ih1.1, ih2.1, max_self]
        omega
      · simp only [ComparisonMaxTree.eval]
        split_ifs with hle
        · refine ih1.2 v (fun j hj ↦ ?_) i
          by_cases hje : j.1 = k + 1
          · have : j = ⟨k + 1, by omega⟩ := Fin.ext hje
            rw [this]
          · exact (hbest j (by omega)).trans hle
        · refine ih2.2 v (fun j hj ↦ ?_) i
          by_cases hje : j.1 = k + 1
          · have : j = ⟨k + 1, by omega⟩ := Fin.ext hje
            rw [this]; omega
          · exact hbest j (by omega)
  have h0 := hscan 0 (Nat.zero_le _) ⟨0, Nat.succ_pos m'⟩
  refine ⟨by simpa [canonicalComparisonMaxTree] using h0.1, fun v i ↦ ?_⟩
  exact h0.2 v (fun j hj ↦ by
    have : j = ⟨0, Nat.succ_pos m'⟩ := Fin.ext (show j.1 = 0 by omega)
    rw [this]) i

/-! ### Equal-Length `k`-Run Binary Word Realizability (Theorem 2's Proof, `main.tex:948`) -/

/-- Interleaving `ρ` positive `1`-runs `A : Fin ρ → ℕ` and `ρ - 1` positive `0`-runs
`x : Fin (ρ - 1) → ℕ` into an alternating RLE list `[(1, A_0), (0, x_0), ..., (1, A_{ρ-1})]`. -/
@[expose]
def interleaveRuns {ρ : ℕ} (A : Fin ρ → ℕ) (x : Fin (ρ - 1) → ℕ) : List (Bool × ℕ) :=
  (List.finRange ρ).flatMap fun r ↦
    if h : r.1 < ρ - 1 then [(true, A r), (false, x ⟨r.1, h⟩)] else [(true, A r)]

/-- Helper: constructing the `0`-run lengths `x` so that every `k`-run block has the same length. -/
private def equalLenZeroRuns {ρ k : ℕ} (hk2 : 2 ≤ k) (M : ℕ) (A : Fin ρ → ℕ) :
    (j : ℕ) → j < ρ - 1 → ℕ
  | j, hj =>
    if h : j < k - 1 then M
    else equalLenZeroRuns hk2 M A (j - (k - 1)) (by omega) +
      A ⟨j - (k - 1), by omega⟩ - A ⟨j + 1, by omega⟩
termination_by j _ => j

/-- Helper: length of `interleaveRuns A x` is `2 * ρ - 1` for `ρ ≥ 1`. -/
private theorem interleaveRuns_length {ρ : ℕ} (hρ : 1 ≤ ρ)
    (A : Fin ρ → ℕ) (x : Fin (ρ - 1) → ℕ) :
    (interleaveRuns A x).length = 2 * ρ - 1 := by
  have hgen : ∀ (m : ℕ), m ≤ ρ →
      ((List.finRange ρ).take m |>.flatMap fun r ↦
        if h : r.1 < ρ - 1 then [(true, A r), (false, x ⟨r.1, h⟩)] else [(true, A r)]).length =
      if m = ρ then 2 * ρ - 1 else 2 * m := by
    intro m hm
    induction m with
    | zero => simp [show (0 : ℕ) ≠ ρ by omega]
    | succ m' ih =>
      have hlt : m' < (List.finRange ρ).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.length_append,
        ih (by omega)]
      simp only [show m' ≠ ρ by omega, ↓reduceIte, List.getElem_finRange, Fin.cast_mk,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      split_ifs with h1 h2
      · omega
      · simp; omega
      · simp; omega
      · omega
  have hfull := hgen ρ (le_refl _)
  rw [List.take_of_length_le (by simp : (List.finRange ρ).length ≤ ρ)] at hfull
  simpa [interleaveRuns] using hfull

/-- Helper: `t`-th element of `interleaveRuns A x` is `(true, A (t/2))` for even `t` and
`(false, x (t/2))` for odd `t`. -/
private theorem interleaveRuns_getElem {ρ : ℕ} (hρ : 1 ≤ ρ)
    (A : Fin ρ → ℕ) (x : Fin (ρ - 1) → ℕ)
    (t : ℕ) (ht : t < (interleaveRuns A x).length) :
    (interleaveRuns A x)[t]'ht =
      if hpar : t % 2 = 0 then (true, A ⟨t / 2, by
        have := interleaveRuns_length hρ A x; omega⟩)
      else (false, x ⟨t / 2, by
        have := interleaveRuns_length hρ A x; omega⟩) := by
  have hlen := interleaveRuns_length hρ A x
  have hgen : ∀ (m : ℕ) (hm : m ≤ ρ) (t : ℕ) (ht : t < min (2 * m) (2 * ρ - 1)),
      ((List.finRange ρ).take m |>.flatMap fun r ↦
        if h : r.1 < ρ - 1 then [(true, A r), (false, x ⟨r.1, h⟩)] else [(true, A r)])[t]? =
      some (if hpar : t % 2 = 0 then (true, A ⟨t / 2, by omega⟩)
        else (false, x ⟨t / 2, by omega⟩)) := by
    intro m hm
    induction m with
    | zero => intro t ht; omega
    | succ m' ih =>
      intro t ht
      have hlt_fr : m' < (List.finRange ρ).length := by simp; omega
      have hpref_len :
          ((List.finRange ρ).take m' |>.flatMap fun r ↦
            if h : r.1 < ρ - 1 then [(true, A r), (false, x ⟨r.1, h⟩)]
            else [(true, A r)]).length = 2 * m' := by
        have haux : ∀ j, j < ρ →
            ((List.finRange ρ).take j |>.flatMap fun r ↦
              if h : r.1 < ρ - 1 then [(true, A r), (false, x ⟨r.1, h⟩)]
              else [(true, A r)]).length = 2 * j := by
          intro j
          induction j with
          | zero => intro _; simp
          | succ j ihj =>
            intro hj
            have hjlt : j < (List.finRange ρ).length := by simp; omega
            rw [List.take_succ_eq_append_getElem hjlt, List.flatMap_append, List.length_append,
              ihj (by omega)]
            simp only [List.getElem_finRange, Fin.cast_mk, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, show j < ρ - 1 by omega, ↓reduceDIte, List.length_cons,
              List.length_nil]
            omega
        exact haux m' (by omega)
      have hstep :
          ((List.finRange ρ).take (m' + 1) |>.flatMap fun r ↦
            if h : r.1 < ρ - 1 then [(true, A r), (false, x ⟨r.1, h⟩)] else [(true, A r)]) =
          ((List.finRange ρ).take m' |>.flatMap fun r ↦
            if h : r.1 < ρ - 1 then [(true, A r), (false, x ⟨r.1, h⟩)] else [(true, A r)]) ++
          (if h : m' < ρ - 1 then [(true, A ⟨m', by omega⟩), (false, x ⟨m', h⟩)]
            else [(true, A ⟨m', by omega⟩)]) := by
        rw [List.take_succ_eq_append_getElem hlt_fr, List.flatMap_append]
        simp [List.getElem_finRange]
      rw [hstep]
      by_cases htl : t < 2 * m'
      · rw [List.getElem?_append_left (by omega)]
        exact ih (by omega) t (by omega)
      · rw [List.getElem?_append_right (by omega), hpref_len]
        split_ifs with hm' hpar
        · have ht0 : t - 2 * m' = 0 := by omega
          have hdiv : t / 2 = m' := by omega
          simp [ht0, hdiv]
        · have ht1 : t - 2 * m' = 1 := by omega
          have hdiv : t / 2 = m' := by omega
          simp [ht1, hdiv]
        · have ht0 : t - 2 * m' = 0 := by omega
          have hdiv : t / 2 = m' := by omega
          simp [ht0, hdiv]
        · omega
  have hq := hgen ρ (le_refl _) t (by omega)
  rw [List.take_of_length_le (by simp : (List.finRange ρ).length ≤ ρ)] at hq
  change (interleaveRuns A x)[t]? = _ at hq
  rw [List.getElem?_eq_getElem ht] at hq
  exact Option.some.inj hq

/-- Helper: `rle` and `numOneRuns` of `decodeRle (interleaveRuns A x)`. -/
private theorem rle_and_numOneRuns_decodeRle_interleaveRuns {ρ : ℕ} (hρ : 1 ≤ ρ)
    (A : Fin ρ → ℕ) (x : Fin (ρ - 1) → ℕ)
    (hA : ∀ r : Fin ρ, 1 ≤ A r) (hx : ∀ j : Fin (ρ - 1), 1 ≤ x j) :
    rle (decodeRle (interleaveRuns A x)) = interleaveRuns A x ∧
      numOneRuns (decodeRle (interleaveRuns A x)) = ρ := by
  set rs := interleaveRuns A x
  have hrs_len : rs.length = 2 * ρ - 1 := interleaveRuns_length hρ A x
  have hrs_pos : ∀ p ∈ rs, 0 < p.2 := by
    intro p hp
    rcases List.mem_iff_getElem.mp hp with ⟨t, ht, rfl⟩
    rw [interleaveRuns_getElem hρ A x t ht]
    split_ifs
    · exact hA _
    · exact hx _
  have hrs_chain : rs.IsChain fun p q ↦ p.1 ≠ q.1 := by
    rw [List.isChain_iff_getElem]
    intro t ht
    rw [interleaveRuns_getElem hρ A x t (by rw [interleaveRuns_length hρ A x]; omega),
      interleaveRuns_getElem hρ A x (t + 1) (by rw [interleaveRuns_length hρ A x]; omega)]
    split_ifs with h1 h2
    · omega
    · simp
    · simp
    · omega
  have hrle : rle (decodeRle rs) = rs := rle_decodeRle hrs_pos hrs_chain
  refine ⟨hrle, ?_⟩
  rw [numOneRuns_eq_length_filter_rle, hrle]
  have hbij : ((Finset.range rs.length).filter fun t ↦ (rs[t]?.map Prod.fst) = some true).card =
      ρ := by
    rw [← Finset.card_range ρ]
    refine Finset.card_bij (fun t _ ↦ t / 2) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter, Finset.mem_range] at ht
      exact Finset.mem_range.mpr (by omega)
    · intro t₁ h1 t₂ h2 hEq
      rw [Finset.mem_filter, Finset.mem_range] at h1 h2
      have hp1 : t₁ % 2 = 0 := by
        have h := h1.2
        rw [List.getElem?_eq_getElem h1.1, interleaveRuns_getElem hρ A x t₁ h1.1] at h
        by_contra hodd; simp [hodd] at h
      have hp2 : t₂ % 2 = 0 := by
        have h := h2.2
        rw [List.getElem?_eq_getElem h2.1, interleaveRuns_getElem hρ A x t₂ h2.1] at h
        by_contra hodd; simp [hodd] at h
      omega
    · intro r hr
      rw [Finset.mem_range] at hr
      refine ⟨2 * r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      rw [List.getElem?_eq_getElem (by omega),
        interleaveRuns_getElem hρ A x (2 * r) (by rw [interleaveRuns_length hρ A x]; omega)]
      simp
  have hlen_filt :
      rs.countP (fun p ↦ p.1 == true) =
      ((Finset.range rs.length).filter fun t ↦ (rs[t]?.map Prod.fst) = some true).card := by
    clear hbij hrs_pos hrs_chain hrle hrs_len
    induction rs with
    | nil => simp
    | cons p tail ih =>
      rw [List.countP_cons]
      have h0 : Finset.range (p :: tail).length =
          insert 0 ((Finset.range tail.length).map ⟨Nat.succ, Nat.succ_injective⟩) := by
        ext q; cases q <;> simp
      have hmap :
          (Finset.filter (fun t ↦ ((p :: tail)[t]?.map Prod.fst) = some true)
            ((Finset.range tail.length).map ⟨Nat.succ, Nat.succ_injective⟩)).card =
          (Finset.filter (fun t ↦ (tail[t]?.map Prod.fst) = some true)
            (Finset.range tail.length)).card := by
        rw [Finset.filter_map, Finset.card_map]; rfl
      have hnm : 0 ∉ Finset.filter (fun t ↦ ((p :: tail)[t]?.map Prod.fst) = some true)
          ((Finset.range tail.length).map ⟨Nat.succ, Nat.succ_injective⟩) := by
        intro h; have := Finset.mem_of_mem_filter _ h; simp at this
      rw [h0, Finset.filter_insert]
      simp only [beq_true] at ih ⊢
      cases hp : p.1
      · simp [hp, hmap, ih]
      · simp [hp, Finset.card_insert_of_notMem hnm, hmap, ih, Nat.add_comm]
  rw [← List.countP_eq_length_filter, hlen_filt, hbij]

/-- Helper: length and `1`-count of the decoded `m`-run slice `extract (2 * i) (2 * (i + m) - 1)`
of `interleaveRuns A x`. -/
private theorem decodeRle_interleaveRuns_slice {ρ : ℕ} (hρ : 1 ≤ ρ)
    (A : Fin ρ → ℕ) (x : Fin (ρ - 1) → ℕ)
    (i m : ℕ) (hm : i + m ≤ ρ) (hm1 : 1 ≤ m) :
    (decodeRle ((interleaveRuns A x).extract (2 * i) (2 * (i + m) - 1))).length =
      (∑ r : Fin m, A ⟨i + r.1, by omega⟩) +
        (∑ r : Fin (m - 1), x ⟨i + r.1, by omega⟩) ∧
    (decodeRle ((interleaveRuns A x).extract (2 * i) (2 * (i + m) - 1))).count true =
      ∑ r : Fin m, A ⟨i + r.1, by omega⟩ := by
  set rs := interleaveRuns A x
  have hrs_len : rs.length = 2 * ρ - 1 := interleaveRuns_length hρ A x
  induction m with
  | zero => omega
  | succ m' ihm =>
    cases m' with
    | zero =>
      have hsing : rs.extract (2 * i) (2 * (i + 1) - 1) = [rs[2 * i]'(by omega)] := by
        have h1 : 2 * (i + 1) - 1 = 2 * i + 1 := by omega
        rw [h1]
        exact List.extract_eq_singleton (List.getElem?_eq_getElem (by omega))
      rw [hsing, interleaveRuns_getElem hρ A x (2 * i)
        (by rw [interleaveRuns_length hρ A x]; omega)]
      simp [decodeRle_singleton]
    | succ m'' =>
      have hprev := ihm (by omega) (by omega)
      have hsplit : rs.extract (2 * i) (2 * (i + (m'' + 2)) - 1) =
          rs.extract (2 * i) (2 * (i + (m'' + 1)) - 1) ++
          rs.extract (2 * (i + (m'' + 1)) - 1) (2 * (i + (m'' + 1))) ++
          rs.extract (2 * (i + (m'' + 1))) (2 * (i + (m'' + 2)) - 1) := by
        rw [List.extract_append_extract rs (by omega) (by omega),
          List.extract_append_extract rs (by omega) (by omega)]
      have hs1 : rs.extract (2 * (i + (m'' + 1)) - 1) (2 * (i + (m'' + 1))) =
          [rs[2 * (i + (m'' + 1)) - 1]'(by omega)] := by
        have h1 : (2 * (i + (m'' + 1)) - 1) + 1 = 2 * (i + (m'' + 1)) := by omega
        have hs := List.extract_eq_singleton
          (List.getElem?_eq_getElem (l := rs) (i := 2 * (i + (m'' + 1)) - 1) (by omega))
        rwa [h1] at hs
      have hs2 : rs.extract (2 * (i + (m'' + 1))) (2 * (i + (m'' + 2)) - 1) =
          [rs[2 * (i + (m'' + 1))]'(by omega)] := by
        have h1 : 2 * (i + (m'' + 2)) - 1 = 2 * (i + (m'' + 1)) + 1 := by omega
        rw [h1]
        exact List.extract_eq_singleton (List.getElem?_eq_getElem (by omega))
      have hodd : (2 * (i + (m'' + 1)) - 1) % 2 ≠ 0 := by omega
      have hdiv1 : (2 * (i + (m'' + 1)) - 1) / 2 = i + m'' := by omega
      have heven : (2 * (i + (m'' + 1))) % 2 = 0 := by omega
      have hdiv2 : (2 * (i + (m'' + 1))) / 2 = i + (m'' + 1) := by omega
      have hA_step : ∑ r : Fin (m'' + 2), A ⟨i + r.1, by omega⟩ =
          (∑ r : Fin (m'' + 1), A ⟨i + r.1, by omega⟩) + A ⟨i + (m'' + 1), by omega⟩ := by
        rw [Fin.sum_univ_castSucc]; rfl
      have hx_step : ∑ r : Fin (m'' + 1), x ⟨i + r.1, by omega⟩ =
          (∑ r : Fin m'', x ⟨i + r.1, by omega⟩) + x ⟨i + m'', by omega⟩ := by
        rw [Fin.sum_univ_castSucc]; rfl
      have hidx1 : 2 * (i + (m'' + 1)) - 1 < (interleaveRuns A x).length := by
        rw [interleaveRuns_length hρ A x]; omega
      have hidx2 : 2 * (i + (m'' + 1)) < (interleaveRuns A x).length := by
        rw [interleaveRuns_length hρ A x]; omega
      constructor
      · rw [hsplit, decodeRle_append, decodeRle_append, List.length_append, List.length_append,
          hprev.1, hs1, hs2,
          interleaveRuns_getElem hρ A x (2 * (i + (m'' + 1)) - 1) hidx1,
          interleaveRuns_getElem hρ A x (2 * (i + (m'' + 1))) hidx2]
        simp only [hodd, heven, ↓reduceDIte, hdiv1, hdiv2, decodeRle_singleton,
          List.length_replicate]
        have hx_rhs : ∑ r : Fin (m'' + 1 + 1 - 1), x ⟨i + r.1, by omega⟩ =
            (∑ r : Fin (m'' + 1 - 1), x ⟨i + r.1, by omega⟩) + x ⟨i + m'', by omega⟩ := hx_step
        rw [hA_step, hx_rhs]
        omega
      · rw [hsplit, decodeRle_append, decodeRle_append, List.count_append, List.count_append,
          hprev.2, hs1, hs2,
          interleaveRuns_getElem hρ A x (2 * (i + (m'' + 1)) - 1) hidx1,
          interleaveRuns_getElem hρ A x (2 * (i + (m'' + 1))) hidx2]
        simp only [hodd, heven, ↓reduceDIte, hdiv2, decodeRle_singleton,
          List.count_replicate]
        have hf : (false == true) = false := rfl
        simp only [beq_self_eq_true, hf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [hA_step]

/-- Realizability theorem backing Theorem 2's proof (`main.tex:948`): for every `ρ ≥ 1`,
every run-span `k` with `2 ≤ k ≤ ρ`, and every positive `1`-run length vector `A : Fin ρ → ℕ`,
there exist positive `0`-run lengths `x : Fin (ρ - 1) → ℕ` and a common binary length `s_k`
such that the decoded word `w := decodeRle (interleaveRuns A x)` has `ρ` runs of `1`s, every
`k`-run block `A_i x_i ... A_{i+k-1}` has exact binary length `s_k`, and
`maxOnes w s_k = max_{0 ≤ i ≤ ρ - k} ∑_{r=i}^{i+k-1} A_r`. -/
theorem exists_equal_length_k_run_word {ρ k : ℕ} (hk2 : 2 ≤ k) (hkρ : k ≤ ρ)
    (A : Fin ρ → ℕ) (hA : ∀ r : Fin ρ, 1 ≤ A r) :
    ∃ (x : Fin (ρ - 1) → ℕ) (s_k : ℕ),
      (∀ j, 1 ≤ x j) ∧
      let w := decodeRle (interleaveRuns A x)
      numOneRuns w = ρ ∧
      s_k ≤ w.length ∧
      (∀ (i : ℕ) (hi : i + k ≤ ρ),
        (∑ r : Fin k, A ⟨i + r.1, by omega⟩) +
          (∑ r : Fin (k - 1), x ⟨i + r.1, by omega⟩) = s_k) ∧
      maxOnes w s_k =
        (Finset.range (ρ - k + 1)).sup fun i ↦
          if h : i + k ≤ ρ then ∑ r : Fin k, A ⟨i + r.1, by omega⟩ else 0 := by
  let maxA := Finset.univ.sup A
  let M := (ρ + 1) * (ρ + 1) * (maxA + 1)
  have hAle : ∀ r : Fin ρ, A r ≤ maxA := fun r ↦ Finset.le_sup (f := A) (Finset.mem_univ r)
  have hM_bound : ∀ j : ℕ, j < ρ → j * maxA + maxA + 1 ≤ M := by
    intro j hj
    calc
      j * maxA + maxA + 1 = (j + 1) * maxA + 1 := by ring
      _ ≤ ρ * maxA + 1 := by
        have : (j + 1) * maxA ≤ ρ * maxA := Nat.mul_le_mul_right maxA (by omega)
        omega
      _ ≤ (ρ + 1) * (maxA + 1) := by nlinarith
      _ ≤ (ρ + 1) * ((ρ + 1) * (maxA + 1)) := Nat.le_mul_of_pos_left _ (by omega)
      _ = M := by dsimp only [M]; ring
  let x : Fin (ρ - 1) → ℕ := fun j ↦ equalLenZeroRuns hk2 M A j.1 j.2
  have hx_bounds : ∀ (j : ℕ) (hj : j < ρ - 1),
      M - j * maxA ≤ equalLenZeroRuns hk2 M A j hj ∧
      equalLenZeroRuns hk2 M A j hj ≤ M + j * maxA := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rw [equalLenZeroRuns]
      split_ifs with h
      · exact ⟨Nat.sub_le _ _, Nat.le_add_right _ _⟩
      · have hprev := ih (j - (k - 1)) (by omega) (by omega)
        have hA1 : A ⟨j - (k - 1), by omega⟩ ≤ maxA := hAle _
        have hA2 : A ⟨j + 1, by omega⟩ ≤ maxA := hAle _
        have hmul_le : (j - (k - 1)) * maxA + maxA ≤ j * maxA := by
          have : (j - (k - 1) + 1) * maxA ≤ j * maxA :=
            Nat.mul_le_mul_right maxA (by omega)
          linarith
        have hM_ge := hM_bound j (by omega)
        omega
  have hx_pos : ∀ j : Fin (ρ - 1), 1 ≤ x j := by
    intro j
    have hb := (hx_bounds j.1 j.2).1
    have hM_ge := hM_bound j.1 (by omega)
    dsimp only [x]
    omega
  have hx_rec : ∀ (j : ℕ) (hj : j + (k - 1) < ρ - 1),
      x ⟨j + (k - 1), hj⟩ + A ⟨j + k, by omega⟩ = x ⟨j, by omega⟩ + A ⟨j, by omega⟩ := by
    intro j hj
    dsimp only [x]
    conv_lhs => rw [equalLenZeroRuns]
    have hnot : ¬ j + (k - 1) < k - 1 := by omega
    rw [dite_eq_right_of_eq_false (eq_false hnot)]
    have hsub : j + (k - 1) - (k - 1) = j := Nat.add_sub_cancel j (k - 1)
    have hadd : j + (k - 1) + 1 = j + k := by omega
    simp only [hsub, hadd]
    have hlow := (hx_bounds j (by omega)).1
    have hA2 := hAle ⟨j + k, by omega⟩
    have hM_ge := hM_bound j (by omega)
    omega
  let s_k : ℕ :=
    (∑ r : Fin k, A ⟨r.1, by omega⟩) +
      (∑ r : Fin (k - 1), x ⟨r.1, by omega⟩)
  have hconst_len : ∀ (i : ℕ) (hi : i + k ≤ ρ),
      (∑ r : Fin k, A ⟨i + r.1, by omega⟩) +
        (∑ r : Fin (k - 1), x ⟨i + r.1, by omega⟩) = s_k := by
    intro i hi
    induction i with
    | zero =>
      simp only [Nat.zero_add, s_k]
    | succ m ih =>
      rw [← ih (by omega)]
      have hA_diff :
          (∑ r : Fin k, A ⟨m + 1 + r.1, by omega⟩) + A ⟨m, by omega⟩ =
          (∑ r : Fin k, A ⟨m + r.1, by omega⟩) + A ⟨m + k, by omega⟩ := by
        have h1 : ∑ r : Fin (k + 1), A ⟨m + r.1, by omega⟩ =
            (∑ r : Fin k, A ⟨m + r.1, by omega⟩) + A ⟨m + k, by omega⟩ := by
          rw [Fin.sum_univ_castSucc]; rfl
        have h2 : ∑ r : Fin (k + 1), A ⟨m + r.1, by omega⟩ =
            A ⟨m + 0, by omega⟩ + ∑ r : Fin k, A ⟨m + (r.1 + 1), by omega⟩ := by
          rw [Fin.sum_univ_succ]; rfl
        have h3 : ∑ r : Fin k, A ⟨m + (r.1 + 1), by omega⟩ =
            ∑ r : Fin k, A ⟨m + 1 + r.1, by omega⟩ :=
          Finset.sum_congr rfl fun r _ ↦ by congr 1; exact Fin.ext (by dsimp; omega)
        rw [h3] at h2
        have h0 : A ⟨m + 0, by omega⟩ = A ⟨m, by omega⟩ := rfl
        rw [h0] at h2
        omega
      have hx_diff :
          (∑ r : Fin (k - 1), x ⟨m + 1 + r.1, by omega⟩) + x ⟨m, by omega⟩ =
          (∑ r : Fin (k - 1), x ⟨m + r.1, by omega⟩) + x ⟨m + (k - 1), by omega⟩ := by
        have h1 : ∑ r : Fin ((k - 1) + 1), x ⟨m + r.1, by omega⟩ =
            (∑ r : Fin (k - 1), x ⟨m + r.1, by omega⟩) + x ⟨m + (k - 1), by omega⟩ := by
          rw [Fin.sum_univ_castSucc]; rfl
        have h2 : ∑ r : Fin ((k - 1) + 1), x ⟨m + r.1, by omega⟩ =
            x ⟨m + 0, by omega⟩ + ∑ r : Fin (k - 1), x ⟨m + (r.1 + 1), by omega⟩ := by
          rw [Fin.sum_univ_succ]; rfl
        have h3 : ∑ r : Fin (k - 1), x ⟨m + (r.1 + 1), by omega⟩ =
            ∑ r : Fin (k - 1), x ⟨m + 1 + r.1, by omega⟩ :=
          Finset.sum_congr rfl fun r _ ↦ by congr 1; exact Fin.ext (by dsimp; omega)
        rw [h3] at h2
        have h0 : x ⟨m + 0, by omega⟩ = x ⟨m, by omega⟩ := rfl
        rw [h0] at h2
        omega
      have hrec := hx_rec m (by omega)
      omega
  have hρ1 : 1 ≤ ρ := by omega
  let rs := interleaveRuns A x
  let w := decodeRle rs
  have hrs_len : rs.length = 2 * ρ - 1 := interleaveRuns_length hρ1 A x
  have hpair_rle := rle_and_numOneRuns_decodeRle_interleaveRuns hρ1 A x hA hx_pos
  have hrle_w : rle w = rs := hpair_rle.1
  have hnum_runs : numOneRuns w = ρ := hpair_rle.2
  have hsk_le : s_k ≤ w.length := by
    have h0 := (decodeRle_interleaveRuns_slice hρ1 A x 0 k (by omega) (by omega)).1
    have hinf : decodeRle (rs.extract 0 (2 * k - 1)) <:+: w := by
      have hex := extract_rlePrefixLen w (u := 0) (v := 2 * k - 1) (Nat.zero_le _)
      rw [hrle_w] at hex
      rw [← hex]
      exact List.extract_isInfix w _ _
    have hle := hinf.length_le
    have h0' : (decodeRle (rs.extract 0 (2 * k - 1))).length = s_k := by
      simpa [s_k] using h0
    omega
  refine ⟨x, s_k, hx_pos, hnum_runs, hsk_le, hconst_len, ?_⟩
  apply le_antisymm
  · -- Upper bound: any factor of length `s_k` spans at most `k` runs of `1`s.
    obtain ⟨s, hsl, hscount⟩ := exists_extract_count_eq_maxCount true w hsk_le
    change maxCount true w s_k ≤ _
    rw [← hscount]
    by_cases hcz : (w.extract s (s + s_k)).count true = 0
    · rw [hcz]; exact Nat.zero_le _
    · let S : Finset ℕ := (Finset.Ico s (s + s_k)).filter fun p ↦ w[p]? = some true
      have hSne : S.Nonempty := by
        have hmem : true ∈ w.extract s (s + s_k) := List.count_pos_iff.mp (by omega)
        rw [List.mem_extract_iff_getElem?] at hmem
        rcases hmem with ⟨p, hsp, hpl, hwp⟩
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hsp, hpl⟩, hwp⟩⟩
      let s₁ := S.min' hSne
      let e₁ := S.max' hSne + 1
      have hs₁_mem : s₁ ∈ S := Finset.min'_mem S hSne
      have he₁_mem : S.max' hSne ∈ S := Finset.max'_mem S hSne
      have hs_s₁ : s ≤ s₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hs₁_mem).1).1
      have hs₁_e₁ : s₁ < e₁ := Nat.lt_succ_of_le (Finset.min'_le S _ he₁_mem)
      have he₁_le : e₁ ≤ s + s_k := (Finset.mem_Ico.mp (Finset.mem_filter.mp he₁_mem).1).2
      have hws₁ : w[s₁]? = some true := (Finset.mem_filter.mp hs₁_mem).2
      have hwe₁ : w[e₁ - 1]? = some true := by
        simpa [e₁] using (Finset.mem_filter.mp he₁_mem).2
      have hleft_zero : (w.extract s s₁).count true = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        rw [List.mem_extract_iff_getElem?] at hmem
        rcases hmem with ⟨p, hsp, hps₁, hwp⟩
        have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hsp, by omega⟩, hwp⟩
        have := Finset.min'_le S p hpS
        omega
      have hright_zero : (w.extract e₁ (s + s_k)).count true = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        rw [List.mem_extract_iff_getElem?] at hmem
        rcases hmem with ⟨p, he₁p, hpl, hwp⟩
        have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hpl⟩, hwp⟩
        have := Finset.le_max' S p hpS
        omega
      have hcore : (w.extract s (s + s_k)).count true = (w.extract s₁ e₁).count true := by
        have h1 : w.extract s s₁ ++ w.extract s₁ e₁ = w.extract s e₁ :=
          List.extract_append_extract w hs_s₁ (Nat.le_of_lt hs₁_e₁)
        have h2 : w.extract s e₁ ++ w.extract e₁ (s + s_k) = w.extract s (s + s_k) :=
          List.extract_append_extract w (by omega) he₁_le
        rw [← h2, ← h1, List.count_append, List.count_append, hleft_zero, hright_zero]
        omega
      rw [hcore]
      obtain ⟨u, hu, hu_lo, hu_hi⟩ := exists_run_of_lt_length w (by omega : s₁ < w.length)
      obtain ⟨v, hv, hv_lo, hv_hi⟩ := exists_run_of_lt_length w (by omega : e₁ - 1 < w.length)
      have hbu := getElem?_eq_of_mem_run w hu hu_lo hu_hi
      have hbv := getElem?_eq_of_mem_run w hv hv_lo hv_hi
      rw [hws₁, Option.some.injEq] at hbu
      rw [hwe₁, Option.some.injEq] at hbv
      have hu_rs : u < rs.length := hrle_w ▸ hu
      have hv_rs : v < rs.length := hrle_w ▸ hv
      have hbu_rs : (rs[u]'hu_rs).1 = true := by simpa [hrle_w] using hbu.symm
      have hbv_rs : (rs[v]'hv_rs).1 = true := by simpa [hrle_w] using hbv.symm
      have hu_even : u % 2 = 0 := by
        rw [interleaveRuns_getElem hρ1 A x u hu_rs] at hbu_rs
        by_contra hodd; simp [hodd] at hbu_rs
      have hv_even : v % 2 = 0 := by
        rw [interleaveRuns_getElem hρ1 A x v hv_rs] at hbv_rs
        by_contra hodd; simp [hodd] at hbv_rs
      let a := u / 2
      let b := v / 2
      have hua : u = 2 * a := by omega
      have hvb : v = 2 * b := by omega
      have ha_lt : a < ρ := by omega
      have hb_lt : b < ρ := by omega
      have hab : a ≤ b := by
        by_contra hba
        have hmono := rlePrefixLen_mono (rle w) (show v + 1 ≤ u by omega)
        omega
      have hba_lt : b < a + k := by
        by_contra hge
        have hgap : ∀ m : ℕ, a + (m + 1) ≤ b →
            (m + 1) * (M - ρ * maxA) ≤
              rlePrefixLen rs (2 * (a + (m + 1))) - rlePrefixLen rs (2 * a + 1) := by
          intro m
          induction m with
          | zero =>
            intro hm
            have hidx : 2 * a + 1 < rs.length := by omega
            have h2a2 : 2 * (a + 1) = (2 * a + 1) + 1 := by omega
            rw [h2a2, rlePrefixLen_succ rs hidx, Nat.add_sub_cancel_left,
              interleaveRuns_getElem hρ1 A x (2 * a + 1) hidx]
            have hodd : (2 * a + 1) % 2 ≠ 0 := by omega
            have hdiv : (2 * a + 1) / 2 = a := by omega
            simp only [hodd, ↓reduceDIte, hdiv]
            have hlow := (hx_bounds a (by omega)).1
            have haM : a * maxA ≤ ρ * maxA := Nat.mul_le_mul_right maxA (by omega)
            dsimp only [x]
            omega
          | succ m' ih =>
            intro hm
            have hprev := ih (by omega)
            have hidx : 2 * (a + (m' + 1)) + 1 < rs.length := by omega
            have hstep_eq : 2 * (a + (m' + 1 + 1)) = (2 * (a + (m' + 1)) + 1) + 1 := by omega
            rw [hstep_eq, rlePrefixLen_succ rs hidx,
              interleaveRuns_getElem hρ1 A x (2 * (a + (m' + 1)) + 1) hidx]
            have hodd : (2 * (a + (m' + 1)) + 1) % 2 ≠ 0 := by omega
            have hdiv : (2 * (a + (m' + 1)) + 1) / 2 = a + (m' + 1) := by omega
            simp only [hodd, ↓reduceDIte, hdiv]
            have hlow := (hx_bounds (a + (m' + 1)) (by omega)).1
            have haM : (a + (m' + 1)) * maxA ≤ ρ * maxA :=
              Nat.mul_le_mul_right maxA (by omega)
            have hmono1 : rlePrefixLen rs (2 * a + 1) ≤ rlePrefixLen rs (2 * (a + (m' + 1))) :=
              rlePrefixLen_mono rs (by omega)
            have hmono2 : rlePrefixLen rs (2 * (a + (m' + 1))) ≤
                rlePrefixLen rs (2 * (a + (m' + 1)) + 1) :=
              rlePrefixLen_mono rs (by omega)
            have hmul : (m' + 1 + 1) * (M - ρ * maxA) =
                (m' + 1) * (M - ρ * maxA) + (M - ρ * maxA) := by
              ring
            dsimp only [x]
            omega
        have hk_gap := hgap (k - 1) (by omega)
        have hk_sub : k - 1 + 1 = k := by omega
        rw [hk_sub] at hk_gap
        have hmono_b : rlePrefixLen rs (2 * (a + k)) ≤ rlePrefixLen rs (2 * b) :=
          rlePrefixLen_mono rs (by omega)
        rw [hrle_w, hua] at hu_hi
        rw [hrle_w, hvb] at hv_lo
        have hdiff_le : rlePrefixLen rs (2 * (a + k)) - rlePrefixLen rs (2 * a + 1) ≤ s_k := by
          omega
        have hsumA_le : ∑ r : Fin k, A ⟨r.1, by omega⟩ ≤ k * maxA := by
          calc
            ∑ r : Fin k, A ⟨r.1, by omega⟩
                ≤ ∑ _r : Fin k, maxA := Finset.sum_le_sum fun r _ ↦ hAle _
            _ = k * maxA := by simp
        have hsumx_eq : ∑ r : Fin (k - 1), x ⟨r.1, by omega⟩ = (k - 1) * M := by
          have hcongr : ∑ r : Fin (k - 1), x ⟨r.1, by omega⟩ = ∑ _r : Fin (k - 1), M := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            dsimp only [x]
            rw [equalLenZeroRuns, dite_eq_left_of_eq_true (eq_true r.isLt)]
          rw [hcongr]; simp
        have hsk_ub : s_k ≤ k * maxA + (k - 1) * M := by dsimp only [s_k]; omega
        have hρ_le_M : ρ * maxA ≤ M := by
          have := hM_bound (ρ - 1) (by omega)
          have : (ρ - 1) * maxA + maxA = ρ * maxA := by
            have h1 : ρ = (ρ - 1) + 1 := by omega
            conv_rhs => rw [h1, Nat.add_mul, Nat.one_mul]
          omega
        have hmul_sub : k * (M - ρ * maxA) + k * (ρ * maxA) = k * M := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hρ_le_M]
        have hbig : k * maxA + k * (ρ * maxA) < M := by
          have h1 : k * maxA + k * (ρ * maxA) = k * (ρ + 1) * maxA := by ring
          have h2 : k * (ρ + 1) * maxA ≤ ρ * (ρ + 1) * maxA :=
            Nat.mul_le_mul_right maxA (Nat.mul_le_mul_right (ρ + 1) hkρ)
          have h3 : ρ * (ρ + 1) * maxA < (ρ + 1) * (ρ + 1) * (maxA + 1) := by
            have ha : ρ * (ρ + 1) < (ρ + 1) * (ρ + 1) :=
              Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self ρ) (Nat.succ_pos ρ)
            have hb : ρ * (ρ + 1) * maxA ≤ ρ * (ρ + 1) * (maxA + 1) :=
              Nat.mul_le_mul_left _ (Nat.le_succ _)
            have hc : ρ * (ρ + 1) * (maxA + 1) < (ρ + 1) * (ρ + 1) * (maxA + 1) :=
              Nat.mul_lt_mul_of_pos_right ha (Nat.succ_pos _)
            omega
          dsimp only [M]; omega
        have hkM_eq : (k - 1) * M + M = k * M := by
          have : k = (k - 1) + 1 := by omega
          conv_rhs => rw [this, Nat.add_mul, Nat.one_mul]
        omega
      let i := min a (ρ - k)
      have hi_le : i + k ≤ ρ := by omega
      have hi_a : i ≤ a := Nat.min_le_left _ _
      have hb_hi : b < i + k := by omega
      have hL_le : rlePrefixLen (rle w) (2 * i) ≤ s₁ :=
        (rlePrefixLen_mono (rle w) (by omega : 2 * i ≤ u)).trans hu_lo
      have hR_ge : e₁ ≤ rlePrefixLen (rle w) (2 * (i + k) - 1) := by
        have hmono := rlePrefixLen_mono (rle w) (show v + 1 ≤ 2 * (i + k) - 1 by omega)
        omega
      have hcnt_le : (w.extract s₁ e₁).count true ≤
          (w.extract (rlePrefixLen (rle w) (2 * i))
            (rlePrefixLen (rle w) (2 * (i + k) - 1))).count true := by
        have h1 := List.extract_append_extract w hL_le (Nat.le_of_lt hs₁_e₁)
        have h2 := List.extract_append_extract w (hL_le.trans (Nat.le_of_lt hs₁_e₁)) hR_ge
        rw [← h2, ← h1, List.count_append, List.count_append]
        omega
      rw [extract_rlePrefixLen w (by omega), hrle_w,
        (decodeRle_interleaveRuns_slice hρ1 A x i k hi_le (by omega)).2] at hcnt_le
      refine hcnt_le.trans ?_
      have hi_mem : i ∈ Finset.range (ρ - k + 1) := Finset.mem_range.mpr (by omega)
      have hle_sup := Finset.le_sup
        (f := fun j ↦ if h : j + k ≤ ρ then ∑ r : Fin k, A ⟨j + r.1, by omega⟩ else 0)
        hi_mem
      simpa [dite_eq_left_of_eq_true (eq_true hi_le)] using hle_sup
  · -- Lower bound: every `k`-run block `i` (`i + k ≤ ρ`) is a factor of length `s_k`.
    refine Finset.sup_le fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [dite_eq_left_of_eq_true (eq_true (by omega))]
    have hex := extract_rlePrefixLen w (u := 2 * i) (v := 2 * (i + k) - 1) (by omega)
    rw [hrle_w] at hex
    have hinf : decodeRle (rs.extract (2 * i) (2 * (i + k) - 1)) <:+: w := by
      rw [← hex]; exact List.extract_isInfix w _ _
    have hslice := decodeRle_interleaveRuns_slice hρ1 A x i k (by omega) (by omega)
    have hlen : (decodeRle (rs.extract (2 * i) (2 * (i + k) - 1))).length = s_k := by
      rw [hslice.1, hconst_len i (by omega)]
    rw [← hslice.2]
    simpa [hlen] using count_le_maxCount_of_isInfix true hinf

/-! ### Theorem 2 (`thm:lowerlimit`, `main.tex:943-949`) -/

/-- A run-comparison indexing algorithm for binary words of length `n` with `ρ` runs of `1`s:
reads the `n`-bit input via a bit-query decision tree and, for each run-span `k + 1 ∈ {1, ..., ρ}`,
computes the maximum over the `ρ - k` unordered `(k + 1)`-run blocks via pairwise comparisons
(Theorem 2, `main.tex:943-949`). -/
@[ext]
structure RunComparisonIndexer (n ρ : ℕ) where
  /-- Input-scanning bit-query decision tree computing `maxOnes`. -/
  bitTree : BitQueryTree n (ℕ → ℕ)
  /-- Soundness of the input-scanning bit-query tree on all `n`-bit words. -/
  bitTree_correct : ∀ (w : Fin n → Bool) (l : ℕ), l ≤ n →
    bitTree.eval w l = maxOnes (List.ofFn w) l
  /-- For each span index `k : Fin ρ` (representing `(k + 1)`-run blocks), a comparison decision
  tree maximizing over the `ρ - k` unordered blocks. -/
  spanTrees : ∀ k : Fin ρ, ComparisonMaxTree (ρ - k.1)
  /-- Soundness of each span comparison tree on all unordered tuples of block `1`-counts. -/
  spanTrees_correct : ∀ (k : Fin ρ) (v : Fin (ρ - k.1) → ℕ) (i : Fin (ρ - k.1)),
    v i ≤ v ((spanTrees k).eval v)

/-- Total worst-case query + comparison cost of a `RunComparisonIndexer`. -/
@[expose]
def RunComparisonIndexer.worstCaseCost {n ρ : ℕ} (alg : RunComparisonIndexer n ρ) : ℕ :=
  alg.bitTree.depth + ∑ k : Fin ρ, (alg.spanTrees k).depth

/-- Joint non-vacuity of `RunComparisonIndexer n ρ` for all `n, ρ : ℕ`: constructs an explicit
canonical run-comparison indexer achieving exact worst-case cost `n + ρ (ρ - 1) / 2`. -/
theorem runComparisonIndexer_nonvacuous (n ρ : ℕ) :
    ∃ alg : RunComparisonIndexer n ρ, alg.worstCaseCost = n + ρ * (ρ - 1) / 2 := by
  let alg : RunComparisonIndexer n ρ :=
    { bitTree := canonicalMaxOnesBitTree n
      bitTree_correct := (canonicalMaxOnesBitTree_spec n).2
      spanTrees := fun k ↦ canonicalComparisonMaxTree (ρ - k.1) (by omega)
      spanTrees_correct := fun k ↦ (canonicalComparisonMaxTree_spec (m := ρ - k.1) (by omega)).2 }
  refine ⟨alg, ?_⟩
  unfold RunComparisonIndexer.worstCaseCost
  dsimp only [alg]
  rw [(canonicalMaxOnesBitTree_spec n).1]
  congr 1
  have hsum : ∑ k : Fin ρ, (canonicalComparisonMaxTree (ρ - k.1) (by omega)).depth =
      ∑ k : Fin ρ, (ρ - k.1 - 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ (canonicalComparisonMaxTree_spec (by omega)).1
  rw [hsum]
  have htri : ∑ k : Fin ρ, (ρ - k.1 - 1) = ρ * (ρ - 1) / 2 := by
    have hbij : ∑ k : Fin ρ, (ρ - k.1 - 1) = ∑ j ∈ Finset.range ρ, j := by
      refine Finset.sum_bij (fun (k : Fin ρ) _ ↦ ρ - k.1 - 1) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_range.mpr (by omega)
      · intro k₁ _ k₂ _ hEq; exact Fin.ext (by omega)
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨⟨ρ - 1 - j, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_range_id]
  exact htri

/-- **Theorem 2 (`thm:lowerlimit`, exact form, `main.tex:943-949`)**: every run-comparison
indexing algorithm for `n`-bit words with `ρ` runs of `1`s has worst-case cost at least
`n + ρ (ρ - 1) / 2`. -/
theorem theorem_lowerlimit_exact {n ρ : ℕ} (alg : RunComparisonIndexer n ρ) :
    n + ρ * (ρ - 1) / 2 ≤ alg.worstCaseCost := by
  unfold RunComparisonIndexer.worstCaseCost
  have hbit : n ≤ alg.bitTree.depth :=
    bitQueryTree_depth_ge_of_maxOnes alg.bitTree alg.bitTree_correct
  have hspan : ∑ k : Fin ρ, (ρ - k.1 - 1) ≤ ∑ k : Fin ρ, (alg.spanTrees k).depth :=
    Finset.sum_le_sum fun k _ ↦
      comparisonMaxTree_depth_ge (alg.spanTrees k) (alg.spanTrees_correct k)
  have htri : ∑ k : Fin ρ, (ρ - k.1 - 1) = ρ * (ρ - 1) / 2 := by
    have hbij : ∑ k : Fin ρ, (ρ - k.1 - 1) = ∑ j ∈ Finset.range ρ, j := by
      refine Finset.sum_bij (fun (k : Fin ρ) _ ↦ ρ - k.1 - 1) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_range.mpr (by omega)
      · intro k₁ _ k₂ _ hEq; exact Fin.ext (by omega)
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨⟨ρ - 1 - j, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_range_id]
  omega

/-- **Theorem 2 (`thm:lowerlimit`, asymptotic `Ω(n + ρ^2)` form, `main.tex:943-949`)**:
for all `n : ℕ`, all `ρ ≥ 2`, and every `alg : RunComparisonIndexer n ρ`,
`(1 / 4) * (n + ρ^2) ≤ alg.worstCaseCost`. -/
theorem theorem_lowerlimit_omega {n ρ : ℕ} (hρ : 2 ≤ ρ) (alg : RunComparisonIndexer n ρ) :
    (1 / 4 : ℝ) * ((n : ℝ) + (ρ : ℝ) ^ 2) ≤ (alg.worstCaseCost : ℝ) := by
  have hexact := theorem_lowerlimit_exact alg
  have hnat : n + ρ ^ 2 ≤ 4 * (n + ρ * (ρ - 1) / 2) := by
    have heven : 2 ∣ ρ * (ρ - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ρ ≠ 0)
      simpa [Nat.mul_comm] using (Nat.even_mul_succ_self m).two_dvd
    have hmul : 2 * (ρ * (ρ - 1) / 2) = ρ * (ρ - 1) := Nat.mul_div_cancel' heven
    obtain ⟨m, rfl⟩ : ∃ m, ρ = m + 2 := ⟨ρ - 2, by omega⟩
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub] at hmul ⊢
    nlinarith
  have hreal : (n : ℝ) + (ρ : ℝ) ^ 2 ≤ 4 * (alg.worstCaseCost : ℝ) := by
    have hnat' : n + ρ ^ 2 ≤ 4 * alg.worstCaseCost := by omega
    exact_mod_cast hnat'
  linarith

/-- Simultaneous constant-length obstruction remark (Formalization Note for Theorem 2): if a
single run sequence `(A, x)` has constant `2`-run block length `s₂` and simultaneously constant
`3`-run block length `s₃`, then all interior `1`-run lengths `A_i` (`1 ≤ i ≤ ρ - 2`) are forced
to be equal to `2 * s₂ - s₃`. -/
theorem no_simultaneous_const_len_two_three {ρ : ℕ} (A : Fin ρ → ℕ) (x : Fin (ρ - 1) → ℕ)
    (s₂ s₃ : ℕ)
    (h2 : ∀ (i : ℕ) (hi : i + 1 < ρ), A ⟨i, by omega⟩ + x ⟨i, by omega⟩ + A ⟨i + 1, hi⟩ = s₂)
    (h3 : ∀ (i : ℕ) (hi : i + 2 < ρ),
      A ⟨i, by omega⟩ + x ⟨i, by omega⟩ + A ⟨i + 1, by omega⟩ +
        x ⟨i + 1, by omega⟩ + A ⟨i + 2, hi⟩ = s₃) :
    ∀ (i : ℕ), 1 ≤ i → (hi2 : i + 1 < ρ) →
      A ⟨i, by omega⟩ + s₃ = 2 * s₂ := by
  intro i hi1 hi2
  have h2a := h2 (i - 1) (by omega)
  have h2b := h2 i hi2
  have h3a := h3 (i - 1) (by omega)
  have heq1 : (⟨i - 1 + 1, by omega⟩ : Fin ρ) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
  have heq2 : (⟨i - 1 + 2, by omega⟩ : Fin ρ) = ⟨i + 1, hi2⟩ := Fin.ext (by dsimp; omega)
  have heq3 : (⟨i - 1 + 1, by omega⟩ : Fin (ρ - 1)) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
  simp only [heq1, heq2, heq3] at h2a h3a
  omega

end Papers.arxiv_2501_00111

end
