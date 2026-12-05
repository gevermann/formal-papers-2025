module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Barrese, Jennifer Elder, Pamela E.
   Harris, Anthony Simpson, "Enumerating Flat Fubini Rankings", arXiv:2504.06466,
   https://arxiv.org/abs/2504.06466. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2504_06466.WordRuns

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Foundations: Fubini Rankings and the Four Flattened Classes

Core definitions and structural API for Fubini rankings and their flattened subclasses in
*Enumerating Flat Fubini Rankings* (`arXiv:2504.06466`, Sections 1–2):

- **Fubini rankings (`IsFubiniRanking`, `fubiniRankings`, `toWord`, `ofWord`, `IsFubiniWord`)**:
  rankings on `n` competitors allowing ties where `k` competitors tied at rank `i` disallow the
  `k - 1` subsequent ranks `i + 1, ..., i + k - 1`, together with the tie-gap equivalence
  `isFubiniRanking_iff_tie_gaps` and permutation invariance `IsFubiniWord.perm`.
- **The four flattened classes (`flatRunsFR`, `flatWeakRunsFR`, `weakFlatRunsFR`,
  `weakFlatWeakRunsFR`)** and their `k`-run refinements (`flatRunsFRk`, `flatWeakRunsFRk`,
  `weakFlatRunsFRk`, `weakFlatWeakRunsFRk`).

## Main declarations

- `Papers.«arxiv-2504.06466».IsFubiniRanking`, `Papers.«arxiv-2504.06466».fubiniRankings`,
  `Papers.«arxiv-2504.06466».toWord`, `Papers.«arxiv-2504.06466».ofWord`,
  `Papers.«arxiv-2504.06466».IsFubiniWord`,
  `Papers.«arxiv-2504.06466».isFubiniRanking_iff_tie_gaps`:
  Fubini rankings, word representation, and equivalence with the tie-skipping specification.
- `Papers.«arxiv-2504.06466».flatRunsFR`, `Papers.«arxiv-2504.06466».flatWeakRunsFR`,
  `Papers.«arxiv-2504.06466».weakFlatRunsFR`, `Papers.«arxiv-2504.06466».weakFlatWeakRunsFR`,
  `Papers.«arxiv-2504.06466».flatRunsFRk`, `Papers.«arxiv-2504.06466».flatWeakRunsFRk`,
  `Papers.«arxiv-2504.06466».weakFlatRunsFRk`, `Papers.«arxiv-2504.06466».weakFlatWeakRunsFRk`:
  the four classes of flattened Fubini rankings and their `k`-run subsets.

## Source correspondence

Corresponds to `article.tex` (`arXiv:2504.06466`):
- Section 1 (Fubini rankings $\mathrm{FR}_n$): `IsFubiniRanking`, `fubiniRankings`,
  `isFubiniRanking_iff_tie_gaps`.
- Section 2 (`\label{sec:prelim}`, $\texttt{flat\_runs}(\mathrm{FR}_n)$,
  $\texttt{flat\_wruns}(\mathrm{FR}_n)$, $\texttt{wflat\_runs}(\mathrm{FR}_n)$,
  $\texttt{wflat\_wruns}(\mathrm{FR}_n)$): `flatRunsFR`, `flatWeakRunsFR`, `weakFlatRunsFR`,
  `weakFlatWeakRunsFR`, `flatRunsFRk`, `flatWeakRunsFRk`, `weakFlatRunsFRk`,
  `weakFlatWeakRunsFRk`.

-/

public section

namespace Papers.arxiv_2504_06466

/-! ### Fubini rankings and the four flattened classes -/

section FubiniRankings

/-- A ranking `r : Fin n → Fin n` on `n` competitors (0-indexed ranks `0, ..., n - 1`) is a
*Fubini ranking* if whenever at least one competitor has rank `i`, the number of competitors
with rank strictly smaller than `i` equals `i`. Equivalently, if `k` competitors tie at rank
`i`, the `k - 1` subsequent ranks `i + 1, ..., i + k - 1` are skipped. -/
def IsFubiniRanking {n : ℕ} (r : Fin n → Fin n) : Prop :=
  ∀ i : Fin n, (∃ p : Fin n, r p = i) →
    (Finset.univ.filter fun p ↦ r p < i).card = (i : ℕ)

/-- Unfolding identity for `IsFubiniRanking`. -/
theorem isFubiniRanking_def {n : ℕ} (r : Fin n → Fin n) :
    IsFubiniRanking r ↔
      ∀ i : Fin n, (∃ p : Fin n, r p = i) →
        (Finset.univ.filter fun p ↦ r p < i).card = (i : ℕ) := by
  unfold IsFubiniRanking; rfl

instance instDecidablePredIsFubiniRanking (n : ℕ) :
    DecidablePred (IsFubiniRanking (n := n)) :=
  fun r ↦ decidable_of_iff
    (∀ i : Fin n, (∃ p : Fin n, r p = i) → (Finset.univ.filter fun p ↦ r p < i).card = (i : ℕ))
    (isFubiniRanking_def r).symm

/-- Number of competitors assigned rank `i : Fin n` in `r`. -/
def rankMultiplicity {n : ℕ} (r : Fin n → Fin n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun p ↦ r p = i).card

theorem rankMultiplicity_def {n : ℕ} (r : Fin n → Fin n) (i : Fin n) :
    rankMultiplicity r i = (Finset.univ.filter fun p ↦ r p = i).card := by
  unfold rankMultiplicity; rfl

theorem rankMultiplicity_pos_iff {n : ℕ} (r : Fin n → Fin n) (i : Fin n) :
    0 < rankMultiplicity r i ↔ ∃ p : Fin n, r p = i := by
  simp [rankMultiplicity_def, Finset.filter_nonempty_iff]

theorem sum_rankMultiplicity {n : ℕ} (r : Fin n → Fin n) :
    ∑ i : Fin n, rankMultiplicity r i = n := by
  simp only [rankMultiplicity_def]
  rw [← Finset.card_biUnion]
  · have huniv : (Finset.univ.biUnion fun i : Fin n ↦ Finset.univ.filter fun p ↦ r p = i) =
        Finset.univ := by
      ext p
      simp
    simp [huniv]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact hij (h1.symm.trans h2)

theorem card_filter_lt_eq_sum_rankMultiplicity {n : ℕ} (r : Fin n → Fin n) (i : Fin n) :
    (Finset.univ.filter fun p ↦ r p < i).card =
      ∑ j ∈ Finset.univ.filter (· < i), rankMultiplicity r j := by
  simp only [rankMultiplicity_def]
  rw [← Finset.card_biUnion]
  · congr 1
    ext p
    simp
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact hab (h1.symm.trans h2)

private theorem sum_tail_rankMultiplicity_le {n : ℕ} (r : Fin n → Fin n) (m : ℕ)
    (hgap : ∀ i : Fin n, 0 < rankMultiplicity r i →
      (i : ℕ) + rankMultiplicity r i ≤ n ∧
        ∀ j : Fin n, (i : ℕ) < (j : ℕ) → (j : ℕ) < (i : ℕ) + rankMultiplicity r i →
          rankMultiplicity r j = 0) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ m ≤ k.1), rankMultiplicity r k) ≤ n - m := by
  have hsub_ico :
      (Finset.univ.filter (fun k : Fin n ↦ m ≤ k.1)).biUnion
        (fun k ↦ Finset.Ico k.1 (k.1 + rankMultiplicity r k)) ⊆ Finset.Ico m n := by
    intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ico] at hx ⊢
    obtain ⟨k, hmk, hkx, hxk⟩ := hx
    have hkpos : 0 < rankMultiplicity r k := by omega
    have hkbound := (hgap k hkpos).1
    omega
  have hdisj_ico :
      Set.PairwiseDisjoint
        (Finset.univ.filter (fun k : Fin n ↦ m ≤ k.1) : Set (Fin n))
        (fun k ↦ Finset.Ico k.1 (k.1 + rankMultiplicity r k)) := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxa hxb
    simp only [Finset.mem_Ico] at hxa hxb
    have hapos : 0 < rankMultiplicity r a := by omega
    have hbpos : 0 < rankMultiplicity r b := by omega
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have := (hgap a hapos).2 b (Fin.lt_def.mp hlt) (by omega)
      omega
    · have := (hgap b hbpos).2 a (Fin.lt_def.mp hgt) (by omega)
      omega
  have hcard_eq := Finset.card_biUnion hdisj_ico
  have hcard_le := Finset.card_le_card hsub_ico
  simp only [Nat.card_Ico, add_tsub_cancel_left] at hcard_eq hcard_le
  omega

/-- Equivalence between `IsFubiniRanking r` and the standard tie-skipping condition: whenever
`k > 0` competitors tie at rank `i`, the `k - 1` subsequent ranks `i + 1, ..., i + k - 1` do not
occur (and `i + k ≤ n`). -/
theorem isFubiniRanking_iff_tie_gaps {n : ℕ} (r : Fin n → Fin n) :
    IsFubiniRanking r ↔
      ∀ i : Fin n, 0 < rankMultiplicity r i →
        (i : ℕ) + rankMultiplicity r i ≤ n ∧
          ∀ j : Fin n, (i : ℕ) < (j : ℕ) → (j : ℕ) < (i : ℕ) + rankMultiplicity r i →
            rankMultiplicity r j = 0 := by
  constructor
  · intro hr i hi
    rw [isFubiniRanking_def] at hr
    have hlt := hr i ((rankMultiplicity_pos_iff r i).mp hi)
    have hle :
        (Finset.univ.filter fun p ↦ r p ≤ i).card = (i : ℕ) + rankMultiplicity r i := by
      have hunion :
          (Finset.univ.filter fun p ↦ r p ≤ i) =
            (Finset.univ.filter fun p ↦ r p < i) ∪ (Finset.univ.filter fun p ↦ r p = i) := by
        ext p
        simp [le_iff_lt_or_eq]
      rw [hunion, Finset.card_union_of_disjoint, hlt, rankMultiplicity_def]
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact (ne_of_lt h1) h2
    refine ⟨?_, ?_⟩
    · have hsub := Finset.card_le_univ (Finset.univ.filter fun p ↦ r p ≤ i)
      simpa [hle] using hsub
    · intro j hij hjlt
      by_contra hne
      have hjpos : 0 < rankMultiplicity r j := Nat.pos_of_ne_zero hne
      have hjcard := hr j ((rankMultiplicity_pos_iff r j).mp hjpos)
      have hsub :
          (Finset.univ.filter fun p ↦ r p ≤ i) ⊆ (Finset.univ.filter fun p ↦ r p < j) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact lt_of_le_of_lt hp (Fin.lt_def.mpr hij)
      have hcardle := Finset.card_le_card hsub
      rw [hle, hjcard] at hcardle
      omega
  · intro hgap
    by_contra hnot
    rw [isFubiniRanking_def] at hnot
    push Not at hnot
    obtain ⟨i₀, hi₀, hne⟩ := hnot
    have hex : ∃ m : ℕ, ∃ hm : m < n,
        (∃ p : Fin n, r p = ⟨m, hm⟩) ∧
          (Finset.univ.filter fun p ↦ r p < ⟨m, hm⟩).card ≠ m :=
      ⟨i₀.1, i₀.2, hi₀, hne⟩
    let m := Nat.find hex
    obtain ⟨hm, hm_occ, hm_ne⟩ := Nat.find_spec hex
    have hm_lt : m < n := hm
    have hmin : ∀ k < m, ∀ hk : k < n,
        (∃ p : Fin n, r p = ⟨k, hk⟩) →
          (Finset.univ.filter fun p ↦ r p < ⟨k, hk⟩).card = k := by
      intro k hk hkn hk_occ
      by_contra hkne
      exact Nat.find_min hex hk ⟨hkn, hk_occ, hkne⟩
    have hsum_m :
        (Finset.univ.filter fun p ↦ r p < ⟨m, hm⟩).card =
          ∑ j ∈ Finset.univ.filter (· < (⟨m, hm⟩ : Fin n)), rankMultiplicity r j :=
      card_filter_lt_eq_sum_rankMultiplicity r ⟨m, hm⟩
    have htotal := sum_rankMultiplicity r
    have hpart :
        n =
          (∑ k ∈ Finset.univ.filter (· < (⟨m, hm⟩ : Fin n)), rankMultiplicity r k) +
            ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ m ≤ k.1), rankMultiplicity r k := by
      conv_lhs => rw [← htotal]
      rw [← Finset.sum_union]
      · congr 1
        ext k
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, Fin.lt_def]
        exact ⟨fun _ ↦ lt_or_ge k.1 m, fun _ ↦ trivial⟩
      · rw [Finset.disjoint_filter]
        intro k _ h1 h2
        rw [Fin.lt_def] at h1
        change k.1 < m at h1
        omega
    have htail_le := sum_tail_rankMultiplicity_le r m hgap
    by_cases hprev : ∃ j : Fin n, j.1 < m ∧ 0 < rankMultiplicity r j
    · have hm_pos0 : 0 < m := by
        obtain ⟨j₀, hj₀, _⟩ := hprev
        omega
      have hexj : ∃ d : ℕ, d < m ∧ 0 < rankMultiplicity r ⟨m - 1 - d, by omega⟩ := by
        obtain ⟨j₀, hj₀, hjpos⟩ := hprev
        refine ⟨m - 1 - j₀.1, by omega, ?_⟩
        convert hjpos using 2
        exact Fin.ext (by dsimp only; omega)
      let d := Nat.find hexj
      obtain ⟨hdm, hdpos⟩ := Nat.find_spec hexj
      let j : Fin n := ⟨m - 1 - d, by omega⟩
      have hjm : j.1 < m := by simp [j]; omega
      have hj_eq : (Finset.univ.filter fun p ↦ r p < j).card = j.1 :=
        hmin j.1 hjm j.2 ((rankMultiplicity_pos_iff r j).mp hdpos)
      obtain ⟨_, hj_zero⟩ := hgap j hdpos
      have hmid_zero : ∀ k : Fin n, j < k → k < ⟨m, hm⟩ → rankMultiplicity r k = 0 := by
        intro k hjk hkm
        have hjk' : j.1 < k.1 := hjk
        have hkm' : k.1 < m := hkm
        by_contra hkne
        have hkpos : 0 < rankMultiplicity r k := Nat.pos_of_ne_zero hkne
        have hlt_d : m - 1 - k.1 < d := by
          have hj_val : j.1 = m - 1 - d := rfl
          omega
        apply Nat.find_min hexj hlt_d
        refine ⟨by omega, ?_⟩
        convert hkpos using 2
        exact Fin.ext (by dsimp only; omega)
      have hlt_m_eq :
          (Finset.univ.filter fun p ↦ r p < ⟨m, hm⟩).card = j.1 + rankMultiplicity r j := by
        rw [hsum_m]
        have hsplit :
            (Finset.univ.filter (· < (⟨m, hm⟩ : Fin n))) =
              insert j (Finset.univ.filter (· < j)) ∪
                (Finset.univ.filter fun k ↦ j < k ∧ k < ⟨m, hm⟩) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_insert, Fin.lt_def]
          rw [Fin.ext_iff]
          omega
        have hzero_mid :
            ∑ k ∈ Finset.univ.filter (fun k ↦ j < k ∧ k < ⟨m, hm⟩), rankMultiplicity r k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact hmid_zero k hk.1 hk.2
        rw [hsplit, Finset.sum_union, Finset.sum_insert, hzero_mid, add_zero,
          ← card_filter_lt_eq_sum_rankMultiplicity, hj_eq]
        · omega
        · simp
        · rw [Finset.disjoint_left]
          intro k hk1 hk2
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
          rcases hk1 with rfl | hk1
          · exact lt_irrefl _ hk2.1
          · exact lt_asymm hk1 hk2.1
      have hm_pos : 0 < rankMultiplicity r ⟨m, hm⟩ :=
        (rankMultiplicity_pos_iff r ⟨m, hm⟩).mpr hm_occ
      have hj_le_m : j.1 + rankMultiplicity r j ≤ m := by
        by_contra hgt
        have := hj_zero ⟨m, hm⟩ hjm (by change m < j.1 + rankMultiplicity r j; omega)
        omega
      have hlt_ne : j.1 + rankMultiplicity r j ≠ m := by
        rw [← hlt_m_eq]
        exact hm_ne
      rw [← hsum_m, hlt_m_eq] at hpart
      omega
    · have hzero_lt : (Finset.univ.filter fun p ↦ r p < ⟨m, hm⟩).card = 0 := by
        rw [hsum_m]
        apply Finset.sum_eq_zero
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
        change j.1 < m at hj
        by_contra hne0
        exact hprev ⟨j, hj, Nat.pos_of_ne_zero hne0⟩
      have hm_pos : 0 < m := by
        have hne0 : 0 ≠ m := by rw [← hzero_lt]; exact hm_ne
        omega
      rw [← hsum_m, hzero_lt] at hpart
      omega

/-- The finite set $\mathrm{FR}_n$ of all Fubini rankings on `n` competitors. -/
def fubiniRankings (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter IsFubiniRanking

@[simp]
theorem mem_fubiniRankings {n : ℕ} {r : Fin n → Fin n} :
    r ∈ fubiniRankings n ↔ IsFubiniRanking r := by
  unfold fubiniRankings
  simp

/-- Convert a ranking `r : Fin n → Fin n` to its 1-indexed word `(r 0 + 1, ..., r (n-1) + 1)`. -/
def toWord {n : ℕ} (r : Fin n → Fin n) : List ℕ :=
  List.ofFn fun i ↦ (r i : ℕ) + 1

theorem toWord_def {n : ℕ} (r : Fin n → Fin n) :
    toWord r = List.ofFn fun i ↦ (r i : ℕ) + 1 := by
  unfold toWord; rfl

@[simp]
theorem length_toWord {n : ℕ} (r : Fin n → Fin n) :
    (toWord r).length = n := by
  simp [toWord_def]

@[simp]
theorem getElem_toWord {n : ℕ} (r : Fin n → Fin n) (i : ℕ) (hi : i < (toWord r).length) :
    (toWord r)[i] = (r ⟨i, by simpa [length_toWord] using hi⟩ : ℕ) + 1 := by
  simp [toWord_def]

@[simp]
theorem mem_toWord_iff {n : ℕ} (r : Fin n → Fin n) (x : ℕ) :
    x ∈ toWord r ↔ ∃ i : Fin n, (r i : ℕ) + 1 = x := by
  simp [toWord_def]

theorem toWord_injective (n : ℕ) :
    Function.Injective (toWord (n := n)) := by
  intro r₁ r₂ h
  funext i
  have hi := congrArg (fun l : List ℕ ↦ l[i.1]?) h
  simp only [toWord_def, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hi
  ext
  have : (r₁ ⟨i.1, i.isLt⟩ : ℕ) = (r₂ ⟨i.1, i.isLt⟩ : ℕ) := by omega
  simpa using this

/-- A word `w : List ℕ` is a *Fubini word* if every entry `x ∈ w` satisfies `1 ≤ x ≤ w.length`
and the number of entries of `w` strictly less than `x` equals `x - 1`. -/
def IsFubiniWord (w : List ℕ) : Prop :=
  ∀ x ∈ w, 1 ≤ x ∧ x ≤ w.length ∧ (w.filter (· < x)).length = x - 1

theorem isFubiniWord_def (w : List ℕ) :
    IsFubiniWord w ↔ ∀ x ∈ w, 1 ≤ x ∧ x ≤ w.length ∧ (w.filter (· < x)).length = x - 1 := by
  unfold IsFubiniWord; rfl

instance instDecidablePredIsFubiniWord : DecidablePred IsFubiniWord :=
  fun w ↦ decidable_of_iff
    (∀ x ∈ w, 1 ≤ x ∧ x ≤ w.length ∧ (w.filter (· < x)).length = x - 1)
    (isFubiniWord_def w).symm

/-- Convert a bounded positive word `w : List ℕ` back to a ranking `Fin w.length → Fin w.length`.
-/
def ofWord (w : List ℕ) (hw : ∀ x ∈ w, 1 ≤ x ∧ x ≤ w.length) :
    Fin w.length → Fin w.length :=
  fun i ↦ ⟨w[i.1] - 1, by have h := hw w[i.1] (List.getElem_mem i.2); omega⟩

theorem ofWord_apply (w : List ℕ) (hw : ∀ x ∈ w, 1 ≤ x ∧ x ≤ w.length) (i : Fin w.length) :
    ((ofWord w hw i : Fin w.length) : ℕ) = w[i.1] - 1 := by
  unfold ofWord; rfl

@[simp]
theorem toWord_ofWord (w : List ℕ) (hw : ∀ x ∈ w, 1 ≤ x ∧ x ≤ w.length) :
    toWord (ofWord w hw) = w := by
  apply List.ext_getElem
  · simp [length_toWord]
  · intro i hi1 hi2
    have hmem := hw w[i] (List.getElem_mem hi2)
    rw [getElem_toWord]
    simp only [ofWord_apply]
    omega

@[simp]
theorem ofWord_toWord {n : ℕ} (r : Fin n → Fin n)
    (hw : ∀ x ∈ toWord r, 1 ≤ x ∧ x ≤ (toWord r).length) (i : Fin (toWord r).length) :
    ((ofWord (toWord r) hw i : Fin (toWord r).length) : ℕ) =
      (r ⟨i.1, by simpa using i.2⟩ : ℕ) := by
  simp [ofWord_apply, getElem_toWord]

private theorem length_filter_ofFn {n : ℕ} (f : Fin n → ℕ) (p : ℕ → Bool) :
    ((List.ofFn f).filter p).length = (Finset.univ.filter fun i ↦ p (f i)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.filter_cons, Fin.card_filter_univ_succ]
    cases hp : p (f 0) <;> simp [ih (fun i ↦ f i.succ), add_comm]

theorem isFubiniRanking_iff_isFubiniWord_toWord {n : ℕ} (r : Fin n → Fin n) :
    IsFubiniRanking r ↔ IsFubiniWord (toWord r) := by
  rw [isFubiniRanking_def, isFubiniWord_def]
  constructor
  · intro hr x hx
    rw [mem_toWord_iff] at hx
    obtain ⟨p, rfl⟩ := hx
    refine ⟨by omega, by rw [length_toWord]; have := (r p).isLt; omega, ?_⟩
    have hlt := hr (r p) ⟨p, rfl⟩
    have hfilter :
        ((List.ofFn fun i : Fin n ↦ (r i : ℕ) + 1).filter (· < (r p : ℕ) + 1)).length =
          (Finset.univ.filter fun i : Fin n ↦ r i < r p).card := by
      rw [length_filter_ofFn]
      refine congrArg Finset.card ?_
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Fin.lt_def]
      omega
    rw [toWord_def, hfilter, hlt]
    simp
  · intro hw i ⟨p, hp⟩
    have hmem : (i : ℕ) + 1 ∈ toWord r := (mem_toWord_iff r ((i : ℕ) + 1)).mpr ⟨p, by simp [hp]⟩
    obtain ⟨_, _, hcard⟩ := hw ((i : ℕ) + 1) hmem
    have hfilter :
        ((List.ofFn fun j : Fin n ↦ (r j : ℕ) + 1).filter (· < (i : ℕ) + 1)).length =
          (Finset.univ.filter fun j : Fin n ↦ r j < i).card := by
      rw [length_filter_ofFn]
      refine congrArg Finset.card ?_
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Fin.lt_def]
      omega
    rw [toWord_def, hfilter] at hcard
    simpa using hcard

theorem isFubiniRanking_ofWord {w : List ℕ} (hw : IsFubiniWord w) :
    IsFubiniRanking (ofWord w fun x hx ↦ ⟨(by rw [isFubiniWord_def] at hw; exact (hw x hx).1),
      (by rw [isFubiniWord_def] at hw; exact (hw x hx).2.1)⟩) := by
  rw [isFubiniRanking_iff_isFubiniWord_toWord, toWord_ofWord]
  exact hw

/-- Permuting a Fubini word preserves `IsFubiniWord`. -/
theorem IsFubiniWord.perm {w₁ w₂ : List ℕ} (hperm : w₁.Perm w₂) (hw₁ : IsFubiniWord w₁) :
    IsFubiniWord w₂ := by
  rw [isFubiniWord_def] at hw₁ ⊢
  intro x hx
  have hx₁ : x ∈ w₁ := hperm.symm.mem_iff.mp hx
  obtain ⟨h1, hlen, hfilt⟩ := hw₁ x hx₁
  refine ⟨h1, hperm.length_eq ▸ hlen, ?_⟩
  have hfp : (w₁.filter (· < x)).Perm (w₂.filter (· < x)) := hperm.filter _
  rw [← hfp.length_eq, hfilt]

/-- Flattened Fubini rankings with runs of strict ascents: $\texttt{flat\_runs}(\mathrm{FR}_n)$. -/
def flatRunsFR (n : ℕ) : Finset (Fin n → Fin n) :=
  (fubiniRankings n).filter fun r ↦ IsFlattenedAscent (toWord r)

@[simp]
theorem mem_flatRunsFR {n : ℕ} {r : Fin n → Fin n} :
    r ∈ flatRunsFR n ↔ IsFubiniRanking r ∧ IsFlattenedAscent (toWord r) := by
  unfold flatRunsFR
  simp

/-- Flattened Fubini rankings with runs of weak ascents: $\texttt{flat\_wruns}(\mathrm{FR}_n)$. -/
def flatWeakRunsFR (n : ℕ) : Finset (Fin n → Fin n) :=
  (fubiniRankings n).filter fun r ↦ IsFlattenedWeakAscent (toWord r)

@[simp]
theorem mem_flatWeakRunsFR {n : ℕ} {r : Fin n → Fin n} :
    r ∈ flatWeakRunsFR n ↔ IsFubiniRanking r ∧ IsFlattenedWeakAscent (toWord r) := by
  unfold flatWeakRunsFR
  simp

/-- Weakly flattened Fubini rankings with runs of strict ascents:
$\texttt{wflat\_runs}(\mathrm{FR}_n)$. -/
def weakFlatRunsFR (n : ℕ) : Finset (Fin n → Fin n) :=
  (fubiniRankings n).filter fun r ↦ IsWeaklyFlattenedAscent (toWord r)

@[simp]
theorem mem_weakFlatRunsFR {n : ℕ} {r : Fin n → Fin n} :
    r ∈ weakFlatRunsFR n ↔ IsFubiniRanking r ∧ IsWeaklyFlattenedAscent (toWord r) := by
  unfold weakFlatRunsFR
  simp

/-- Weakly flattened Fubini rankings with runs of weak ascents:
$\texttt{wflat\_wruns}(\mathrm{FR}_n)$. -/
def weakFlatWeakRunsFR (n : ℕ) : Finset (Fin n → Fin n) :=
  (fubiniRankings n).filter fun r ↦ IsWeaklyFlattenedWeakAscent (toWord r)

@[simp]
theorem mem_weakFlatWeakRunsFR {n : ℕ} {r : Fin n → Fin n} :
    r ∈ weakFlatWeakRunsFR n ↔ IsFubiniRanking r ∧ IsWeaklyFlattenedWeakAscent (toWord r) := by
  unfold weakFlatWeakRunsFR
  simp

/-- Flattened Fubini rankings with `k` runs of strict ascents:
$\texttt{flat\_runs}_k(\mathrm{FR}_n)$. -/
def flatRunsFRk (n k : ℕ) : Finset (Fin n → Fin n) :=
  (flatRunsFR n).filter fun r ↦ ascentRunCount (toWord r) = k

@[simp]
theorem mem_flatRunsFRk {n k : ℕ} {r : Fin n → Fin n} :
    r ∈ flatRunsFRk n k ↔
      IsFubiniRanking r ∧ IsFlattenedAscent (toWord r) ∧ ascentRunCount (toWord r) = k := by
  unfold flatRunsFRk
  simp [and_assoc]

/-- Flattened Fubini rankings with `k` runs of weak ascents:
$\texttt{flat\_wruns}_k(\mathrm{FR}_n)$. -/
def flatWeakRunsFRk (n k : ℕ) : Finset (Fin n → Fin n) :=
  (flatWeakRunsFR n).filter fun r ↦ weakAscentRunCount (toWord r) = k

@[simp]
theorem mem_flatWeakRunsFRk {n k : ℕ} {r : Fin n → Fin n} :
    r ∈ flatWeakRunsFRk n k ↔
      IsFubiniRanking r ∧ IsFlattenedWeakAscent (toWord r) ∧ weakAscentRunCount (toWord r) = k := by
  unfold flatWeakRunsFRk
  simp [and_assoc]

/-- Weakly flattened Fubini rankings with `k` runs of strict ascents:
$\texttt{wflat\_runs}_k(\mathrm{FR}_n)$. -/
def weakFlatRunsFRk (n k : ℕ) : Finset (Fin n → Fin n) :=
  (weakFlatRunsFR n).filter fun r ↦ ascentRunCount (toWord r) = k

@[simp]
theorem mem_weakFlatRunsFRk {n k : ℕ} {r : Fin n → Fin n} :
    r ∈ weakFlatRunsFRk n k ↔
      IsFubiniRanking r ∧ IsWeaklyFlattenedAscent (toWord r) ∧ ascentRunCount (toWord r) = k := by
  unfold weakFlatRunsFRk
  simp [and_assoc]

/-- Weakly flattened Fubini rankings with `k` runs of weak ascents:
$\texttt{wflat\_wruns}_k(\mathrm{FR}_n)$. -/
def weakFlatWeakRunsFRk (n k : ℕ) : Finset (Fin n → Fin n) :=
  (weakFlatWeakRunsFR n).filter fun r ↦ weakAscentRunCount (toWord r) = k

@[simp]
theorem mem_weakFlatWeakRunsFRk {n k : ℕ} {r : Fin n → Fin n} :
    r ∈ weakFlatWeakRunsFRk n k ↔
      IsFubiniRanking r ∧ IsWeaklyFlattenedWeakAscent (toWord r) ∧
        weakAscentRunCount (toWord r) = k := by
  unfold weakFlatWeakRunsFRk
  simp [and_assoc]

end FubiniRankings

end Papers.arxiv_2504_06466
