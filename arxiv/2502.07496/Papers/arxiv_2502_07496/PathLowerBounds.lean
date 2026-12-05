module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, "Exploring
   Word-Representable Temporal Graphs", arXiv:2502.07496, https://arxiv.org/abs/2502.07496.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07496.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Section 4.1 (Part 1): Path Word Construction and Exact Timestep Decomposition

This module formalizes the path-graph word construction and exact timestep-factor analysis of
Section 4.1 of Duncan Adamson, *Exploring Word-Representable Temporal Graphs* (`arXiv:2502.07496`).
The shared layered block-potential bound, **Theorem 3**, the
general layer construction (**Lemmas 10–11**, **Corollary 5**), and **Theorem 4** are formalized in
`Papers.arxiv_2502_07496.LayerLowerBounds`.

## Main definitions
- `pathLetter`, `pathWord`: 0-indexed length-`2 * n` word representing `SimpleGraph.pathGraph n`
  (`1 2 1 3 2 4 3 ... n (n-1) n`).
- `pathFirstPos`, `pathSecondPos`: exact 0-indexed positions of the two occurrences of each vertex
  in `pathWord n`.
- `pathFactor`, `pathFactorStart`: explicit timestep factors and 0-indexed start positions of
  `wordPow (pathWord n) k` for `n ≥ 3, k ≥ 1`.

## Main results
- **Observation 1**: Counterexample to the literal
  stride/parity typo (`not_obs_positional_value_literal`) and sharp repaired formula
  (`positional_value_pathWord_pow`).
- **Lemma 7**: Exact representation of
  `SimpleGraph.pathGraph n` (`wordGraph_pathWord_eq_pathGraph`,
  `wordGraph_pathWord_pow_eq_pathGraph`, `pathWord_pow_represents`).
- **Observation 2**: Counterexample at path endpoints
  (`not_alternating_paths_endpoints`) and sharp gap-`3` formula for interior vertices
  (`alternating_paths_interior`).
- **Lemma 8, Corollary 4, and
  Lemma 9**: Counterexamples to the literal sign/endpoint
  formulas (`not_path_timesteps_literal`, `not_path_timesteps_general_literal`) together with the
  exact timestep-factor decomposition (`timestepFactors_pathWord_pow`, `startPoint1_pathWord_pow`)
  and sharp repaired statements (`path_timesteps_repaired`, `last_timesteps_repaired`,
  `path_timesteps_general_repaired`).
-/

public section

namespace Papers.arxiv_2502_07496

/-! ### 1. Path Word Construction and Static Characterization -/

section PathConstruction

/-- The `p`-th letter (0-indexed, `p < 2 * n`) of the path word `pathWord n` over `Fin n`
(`n ≥ 1`). For `n ≥ 2` this produces `0, 1, 0, 2, 1, 3, 2, ..., n - 1, n - 2, n - 1`
(the 0-indexed counterpart of `1 2 1 3 2 4 3 ... n (n-1) n`). -/
def pathLetter {n : ℕ} (hn : 1 ≤ n) (p : ℕ) : Fin n :=
  if p % 2 = 0 then ⟨min (p / 2 - 1) (n - 1), by omega⟩
  else ⟨min ((p + 1) / 2) (n - 1), by omega⟩

/-- The length-`2 * n` word representing the path graph `SimpleGraph.pathGraph n`
from Section 4.1 (`Path Graph Construction`). -/
def pathWord (n : ℕ) : List (Fin n) :=
  if hn : 1 ≤ n then
    (List.finRange (2 * n)).map fun p ↦ pathLetter hn p.val
  else
    []

/-- Length of `pathWord n` is `2 * n` for `n ≥ 1`. -/
@[simp] theorem length_pathWord {n : ℕ} (hn : 1 ≤ n) : (pathWord n).length = 2 * n := by
  simp [pathWord, hn]

/-- Indexing into `pathWord n` at `p < 2 * n` yields `pathLetter hn p`. -/
theorem getElem_pathWord {n : ℕ} (hn : 1 ≤ n) {p : ℕ} (hp : p < 2 * n) :
    (pathWord n)[p]'(by rw [length_pathWord hn]; exact hp) = pathLetter hn p := by
  simp [pathWord, hn]

/-- Expansion of `pathWord n` as a `List.map` of `pathLetter` over `List.finRange (2 * n)`. -/
theorem pathWord_eq_map_pathLetter {n : ℕ} (hn : 1 ≤ n) :
    pathWord n = (List.finRange (2 * n)).map fun p ↦ pathLetter hn p.val := by
  simp [pathWord, hn]

/-- First 0-indexed position of symbol `x : Fin n` in `pathWord n`. -/
def pathFirstPos {n : ℕ} (x : Fin n) : ℕ :=
  if x.val = 0 then 0 else 2 * x.val - 1

/-- Second 0-indexed position of symbol `x : Fin n` in `pathWord n`. -/
def pathSecondPos {n : ℕ} (x : Fin n) : ℕ :=
  if x.val + 1 = n then 2 * n - 1 else 2 * x.val + 2

/-- The first position of vertex `0` in `pathWord n` is `0`. -/
@[simp] theorem pathFirstPos_zero {n : ℕ} (hn : 1 ≤ n) :
    pathFirstPos (⟨0, by omega⟩ : Fin n) = 0 := by
  unfold pathFirstPos; rfl

/-- The second position of vertex `0` in `pathWord n` (`n ≥ 2`) is `2`. -/
@[simp] theorem pathSecondPos_zero {n : ℕ} (hn : 2 ≤ n) :
    pathSecondPos (⟨0, by omega⟩ : Fin n) = 2 := by
  unfold pathSecondPos; simp [show 0 + 1 ≠ n by omega]

/-- Characterization of when `pathLetter` equals `x : Fin n` (for `n ≥ 2` and `p < 2 * n`). -/
theorem pathLetter_eq_iff {n : ℕ} (hn : 2 ≤ n) {p : ℕ} (hp : p < 2 * n) (x : Fin n) :
    pathLetter (by omega) p = x ↔ p = pathFirstPos x ∨ p = pathSecondPos x := by
  unfold pathLetter pathFirstPos pathSecondPos
  rw [Fin.ext_iff]
  have hx := x.isLt
  split_ifs <;> dsimp only <;> omega

/-- The first position of `x` in `pathWord n` strictly precedes its second position (`n ≥ 2`). -/
theorem pathFirstPos_lt_pathSecondPos {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    pathFirstPos x < pathSecondPos x := by
  unfold pathFirstPos pathSecondPos
  have hx := x.isLt
  split_ifs <;> omega

/-- The second position of `x` in `pathWord n` is strictly less than `2 * n` (`n ≥ 2`). -/
theorem pathSecondPos_lt {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    pathSecondPos x < 2 * n := by
  unfold pathSecondPos
  have hx := x.isLt
  split_ifs <;> omega

private lemma card_filter_fin_eq_count {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    ((Finset.univ : Finset (Fin l.length)).filter fun p ↦ l[p.val] = x).card = l.count x := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have hsplit :
        ((Finset.univ : Finset (Fin (a :: as).length)).filter fun k ↦ (a :: as)[k.val] = x) =
        (if a = x then {0} else ∅) ∪
          (((Finset.univ : Finset (Fin as.length)).filter
            fun k ↦ as[k.val] = x).image Fin.succ) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      cases k using Fin.cases with
      | zero =>
        split_ifs with hax <;> simp [hax]
      | succ j =>
        split_ifs <;> simp
    rw [hsplit, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (Fin.succ_injective _), ih, List.count_cons]
    · simp only [beq_iff_eq]
      split_ifs <;> simp; omega
    · split_ifs <;> simp

/-- Every vertex `x : Fin n` occurs exactly twice in `pathWord n` (for `n ≥ 2`). -/
theorem count_pathWord {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    (pathWord n).count x = 2 := by
  rw [← card_filter_fin_eq_count]
  have hlen : (pathWord n).length = 2 * n := length_pathWord (by omega)
  have h1lt : pathFirstPos x < (pathWord n).length := by
    have := pathFirstPos_lt_pathSecondPos hn x
    have := pathSecondPos_lt hn x
    omega
  have h2lt : pathSecondPos x < (pathWord n).length := by
    have := pathSecondPos_lt hn x; omega
  let p₁ : Fin (pathWord n).length := ⟨pathFirstPos x, h1lt⟩
  let p₂ : Fin (pathWord n).length := ⟨pathSecondPos x, h2lt⟩
  have hne : p₁ ≠ p₂ := by
    intro h
    have hval : pathFirstPos x = pathSecondPos x := congrArg Fin.val h
    have hlt := pathFirstPos_lt_pathSecondPos hn x
    omega
  have hset :
      ((Finset.univ : Finset (Fin (pathWord n).length)).filter fun p ↦ (pathWord n)[p.val] = x) =
      {p₁, p₂} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have hp : p.val < 2 * n := hlen ▸ p.isLt
    rw [getElem_pathWord (by omega) hp, pathLetter_eq_iff hn hp, Fin.ext_iff, Fin.ext_iff]
  rw [hset, Finset.card_pair hne]

/-- The 0-th occurrence of `x : Fin n` in `pathWord n` is at `pathFirstPos x` (`n ≥ 2`). -/
theorem occPos_pathWord_zero {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    SimpleGraph.occPos (pathWord n) x 0 = pathFirstPos x := by
  have hlt1 : pathFirstPos x < pathSecondPos x := pathFirstPos_lt_pathSecondPos hn x
  have hlt2 : pathSecondPos x < 2 * n := pathSecondPos_lt hn x
  have hp_lt : pathFirstPos x < (pathWord n).length := by rw [length_pathWord (by omega)]; omega
  have hget : (pathWord n)[pathFirstPos x]'hp_lt = x := by
    rw [getElem_pathWord (by omega) (by omega), pathLetter_eq_iff hn (by omega)]
    exact Or.inl rfl
  have hcnt : ((pathWord n).take (pathFirstPos x)).count x = 0 := by
    rw [List.count_eq_zero]
    intro hmem
    obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem hmem
    have hj_lt : j < pathFirstPos x := by
      have := hj; rw [List.length_take, length_pathWord (by omega)] at this; omega
    have hgetj' : (pathWord n)[j]'(by rw [length_pathWord (by omega)]; omega) = x := by
      simpa [List.getElem_take] using hgetj
    rw [getElem_pathWord (by omega) (by omega), pathLetter_eq_iff hn (by omega)] at hgetj'
    omega
  exact ((SimpleGraph.occPos_eq_iff).mpr ⟨hp_lt, hget, hcnt⟩).2

/-- The 1-st occurrence of `x : Fin n` in `pathWord n` is at `pathSecondPos x` (`n ≥ 2`). -/
theorem occPos_pathWord_one {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    SimpleGraph.occPos (pathWord n) x 1 = pathSecondPos x := by
  have hlt1 : pathFirstPos x < pathSecondPos x := pathFirstPos_lt_pathSecondPos hn x
  have hlt2 : pathSecondPos x < 2 * n := pathSecondPos_lt hn x
  have hp_lt : pathSecondPos x < (pathWord n).length := by rw [length_pathWord (by omega)]; omega
  have hget : (pathWord n)[pathSecondPos x]'hp_lt = x := by
    rw [getElem_pathWord (by omega) (by omega), pathLetter_eq_iff hn (by omega)]
    exact Or.inr rfl
  have hcnt : ((pathWord n).take (pathSecondPos x)).count x = 1 := by
    rw [← card_filter_fin_eq_count]
    have htlen : ((pathWord n).take (pathSecondPos x)).length = pathSecondPos x := by
      rw [List.length_take, length_pathWord (by omega)]; omega
    let p₁ : Fin ((pathWord n).take (pathSecondPos x)).length := ⟨pathFirstPos x, by omega⟩
    have hset :
        ((Finset.univ : Finset (Fin ((pathWord n).take (pathSecondPos x)).length)).filter
          fun p ↦ ((pathWord n).take (pathSecondPos x))[p.val] = x) = {p₁} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        List.getElem_take]
      have hp_lt2 : p.val < pathSecondPos x := by have := p.isLt; omega
      rw [getElem_pathWord (by omega) (by omega), pathLetter_eq_iff hn (by omega), Fin.ext_iff]
      change (p.val = pathFirstPos x ∨ p.val = pathSecondPos x) ↔ p.val = pathFirstPos x
      omega
    rw [hset, Finset.card_singleton]
  exact ((SimpleGraph.occPos_eq_iff).mpr ⟨hp_lt, hget, hcnt⟩).2

/-- **Counterexample to literal Observation 1** (`\label{obs:positional_value_of_w_k}`, L393–396):
At `n = 4, k = 2, k' = 1, ℓ = 4`, the literal formula claims `w^2[k' * n + ℓ] = (ℓ/2) + 1 = 3`
(1-indexed position `1 * 4 + 4 = 8`, 0-indexed `7`), whereas the actual symbol at 1-indexed
position `8` of `w^2` is `4` (0-indexed `3`), because the stride between copies of `w` is `2 * n`
rather than `n` (and parity depends on `ℓ` rather than `k`). -/
theorem not_obs_positional_value_literal :
    (wordPow (pathWord 4) 2)[1 * 4 + 4 - 1]'(by
        rw [length_wordPow, length_pathWord (by omega)]; omega) ≠ ⟨4 / 2 + 1 - 1, by omega⟩ := by
  have hget : (wordPow (pathWord 4) 2)[1 * 4 + 4 - 1]'(by
        rw [length_wordPow, length_pathWord (by omega)]; omega) =
      (pathWord 4)[7]'(by rw [length_pathWord (by omega)]; omega) := by
    have h := getElem_wordPow (w := pathWord 4) (k := 2) (q := 0) (r := 7) (by omega)
      (by rw [length_pathWord (by omega)]; omega)
    simpa only [Nat.zero_mul, Nat.zero_add] using h
  rw [hget, getElem_pathWord (by omega) (by omega)]
  decide

/-- **Observation 1 (repaired)**:
For `n ≥ 2`, `k ≥ 1`, copy index `k' < k`, and 1-indexed offset `ℓ ∈ [4, 2 * n - 1]`,
the symbol at 1-indexed position `k' * (2 * n) + ℓ` (0-indexed `k' * (2 * n) + (ℓ - 1)`) of
`(pathWord n)^k` has 1-indexed value `ℓ / 2 + 1` when `ℓ` is even and `(ℓ - 1) / 2` when `ℓ` is
odd. -/
theorem positional_value_pathWord_pow {n k k' ℓ : ℕ} (hn : 2 ≤ n) (hk' : k' < k)
    (hℓ_lo : 4 ≤ ℓ) (hℓ_hi : ℓ ≤ 2 * n - 1) :
    ((wordPow (pathWord n) k)[k' * (2 * n) + (ℓ - 1)]'(by
        rw [length_wordPow, length_pathWord (by omega)]
        have hmul : (k' + 1) * (2 * n) ≤ k * (2 * n) := Nat.mul_le_mul_right _ hk'
        rw [Nat.succ_mul] at hmul
        omega)).val + 1 =
      if ℓ % 2 = 0 then ℓ / 2 + 1 else (ℓ - 1) / 2 := by
  have hlen : (pathWord n).length = 2 * n := length_pathWord (by omega)
  have hidx : k' * (2 * n) + (ℓ - 1) = k' * (pathWord n).length + (ℓ - 1) := by rw [hlen]
  have hget : (wordPow (pathWord n) k)[k' * (2 * n) + (ℓ - 1)]'(by
        rw [length_wordPow, hlen]
        have hmul : (k' + 1) * (2 * n) ≤ k * (2 * n) := Nat.mul_le_mul_right _ hk'
        rw [Nat.succ_mul] at hmul
        omega) = (pathWord n)[ℓ - 1]'(by rw [hlen]; omega) := by
    simpa only [hidx] using getElem_wordPow (w := pathWord n) hk' (by rw [hlen]; omega)
  rw [hget, getElem_pathWord (by omega) (by omega)]
  unfold pathLetter
  split_ifs <;> simp <;> omega

/-- **Lemma 7**:
For every `n ≥ 2`, `wordGraph (pathWord n)` equals Mathlib's `SimpleGraph.pathGraph n`. -/
theorem wordGraph_pathWord_eq_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    wordGraph (pathWord n) = SimpleGraph.pathGraph n := by
  ext x y
  rw [wordGraph_adj_iff, SimpleGraph.pathGraph_adj,
    SimpleGraph.alternatesIn_iff_occPos_two (count_pathWord hn x) (count_pathWord hn y),
    occPos_pathWord_zero hn x, occPos_pathWord_one hn x,
    occPos_pathWord_zero hn y, occPos_pathWord_one hn y]
  unfold pathFirstPos pathSecondPos
  have hx := x.isLt
  have hy := y.isLt
  constructor
  · intro ⟨_, h⟩
    split_ifs at h <;> omega
  · intro h
    refine ⟨fun heq ↦ by rw [heq] at h; omega, ?_⟩
    rcases h with hxy | hyx
    · left; split_ifs <;> omega
    · right; split_ifs <;> omega

/-- **Lemma 7 (power form)**: for every `n ≥ 2` and `k ≥ 1`, `wordGraph (wordPow (pathWord n) k)`
equals `SimpleGraph.pathGraph n`. -/
theorem wordGraph_pathWord_pow_eq_pathGraph {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    wordGraph (wordPow (pathWord n) k) = SimpleGraph.pathGraph n := by
  have hunif : ∀ x y : Fin n, (pathWord n).count x = (pathWord n).count y :=
    fun x y ↦ by rw [count_pathWord hn, count_pathWord hn]
  rw [wordGraph_wordPow_eq hk hunif, wordGraph_pathWord_eq_pathGraph hn]

/-- Every vertex of `Fin n` appears in `wordPow (pathWord n) k` (for `n ≥ 2, k ≥ 1`). -/
theorem pathWord_pow_represents {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (wordGraph (wordPow (pathWord n) k)).Represents (wordPow (pathWord n) k) :=
  wordGraph_represents fun v ↦
    (mem_wordPow_iff hk).mpr (List.count_pos_iff.mp (by rw [count_pathWord hn]; omega))

/-- **Counterexample to literal Observation 2** (`\label{obs:alternating_paths}`, L528–531):
At the path endpoints `x = 0` and `x = n - 1` (`n ≥ 2`), the index gap between the two occurrences
of `x` in `pathWord n` is `2`, not `3`. -/
theorem not_alternating_paths_endpoints {n : ℕ} (hn : 2 ≤ n) :
    SimpleGraph.occPos (pathWord n) ⟨0, by omega⟩ 1 -
      SimpleGraph.occPos (pathWord n) ⟨0, by omega⟩ 0 = 2 ∧
    SimpleGraph.occPos (pathWord n) ⟨n - 1, by omega⟩ 1 -
      SimpleGraph.occPos (pathWord n) ⟨n - 1, by omega⟩ 0 = 2 := by
  rw [occPos_pathWord_zero hn, occPos_pathWord_one hn,
    occPos_pathWord_zero hn, occPos_pathWord_one hn]
  unfold pathFirstPos pathSecondPos
  dsimp only
  constructor <;> (split_ifs <;> omega)

/-- **Observation 2 (repaired)**:
For every interior vertex `x : Fin n` (`1 ≤ x.val ∧ x.val + 1 < n`), the index gap between the
two occurrences of `x` in `pathWord n` is exactly `3`. -/
theorem alternating_paths_interior {n : ℕ} (hn : 3 ≤ n) {x : Fin n}
    (hx_lo : 1 ≤ x.val) (hx_hi : x.val + 1 < n) :
    SimpleGraph.occPos (pathWord n) x 1 - SimpleGraph.occPos (pathWord n) x 0 = 3 := by
  rw [occPos_pathWord_zero (by omega), occPos_pathWord_one (by omega)]
  unfold pathFirstPos pathSecondPos
  split_ifs <;> omega

end PathConstruction

/-! ### 2. Exact Timestep Decomposition (Lemma 8, Corollary 4, Lemma 9) -/

section PathTimesteps

private lemma start_mono_of_step {N : ℕ} {start : ℕ → ℕ}
    (hstep : ∀ t < N, start t ≤ start (t + 1)) {a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N) :
    start a ≤ start b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact le_rfl
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; exact le_rfl
    · exact (ih (by omega) (by omega)).trans (hstep b (by omega))

/-- Generic slice-flattening helper: if `N` blocks `f 0, ..., f (N - 1)` match consecutive slices
`L[start t .. start (t + 1))` partitioning `L`, then their concatenation equals `L`. -/
theorem flatten_eq_of_slices {α : Type*} (L : List α) (N : ℕ)
    (f : ℕ → List α) (start : ℕ → ℕ)
    (h0 : start 0 = 0) (hN : start N = L.length)
    (hlen : ∀ t < N, start t + (f t).length = start (t + 1))
    (hget : ∀ (t : ℕ) (ht : t < N) (j : ℕ) (hj : j < (f t).length),
      (f t)[j]'hj = L[start t + j]'(by
        have hstep : ∀ s < N, start s ≤ start (s + 1) := fun s hs ↦ by
          have := hlen s hs; omega
        have h1 := hlen t ht
        have h2 := start_mono_of_step hstep (by omega : t + 1 ≤ N) le_rfl
        omega)) :
    ((List.finRange N).map fun t ↦ f t.val).flatten = L := by
  have hmono : ∀ a b, a ≤ b → b ≤ N → start a ≤ start b :=
    fun a b hab hbN ↦ start_mono_of_step (fun s hs ↦ by have := hlen s hs; omega) hab hbN
  have htake : ∀ m ≤ N,
      ((List.finRange m).map fun t ↦ f t.val).flatten = L.take (start m) := by
    intro m hm
    induction m with
    | zero => simp [h0]
    | succ m ih =>
      have hfr : List.finRange (m + 1) =
          (List.finRange m).map (Fin.castLE (Nat.le_succ m)) ++ [⟨m, Nat.lt_succ_self m⟩] := by
        apply List.ext_getElem
        · simp
        · intro idx h1 h2
          simp only [List.length_finRange] at h1
          simp only [List.getElem_finRange]
          by_cases hlt : idx < m
          · rw [List.getElem_append_left (by simp [hlt])]; simp
          · rw [List.getElem_append_right (by simp; omega)]
            have hlen_m : ((List.finRange m).map (Fin.castLE (Nat.le_succ m))).length = m := by
              simp
            have hsub0 : idx - ((List.finRange m).map (Fin.castLE (Nat.le_succ m))).length = 0 := by
              omega
            simp only [hsub0, List.getElem_singleton]
            exact Fin.ext (by simp only [Fin.val_cast]; omega)
      rw [hfr, List.map_append, List.flatten_append, List.map_map]
      have hleft :
          ((List.finRange m).map
            ((fun t : Fin (m + 1) ↦ f t.val) ∘ Fin.castLE (Nat.le_succ m))).flatten =
          ((List.finRange m).map fun t : Fin m ↦ f t.val).flatten := rfl
      rw [hleft, ih (by omega)]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
      apply List.ext_getElem
      · have hm_le : start (m + 1) ≤ L.length := hN ▸ hmono (m + 1) N hm le_rfl
        have hm0_le : start m ≤ L.length := hN ▸ hmono m N (by omega) le_rfl
        have hstep := hlen m (by omega)
        simp only [List.length_append, List.length_take]
        omega
      · intro idx h1 h2
        have hstep := hlen m (by omega)
        have hm0_le : start m ≤ L.length := hN ▸ hmono m N (by omega) le_rfl
        have htlen : (L.take (start m)).length = start m := by rw [List.length_take]; omega
        by_cases hlt : idx < start m
        · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_take]
        · rw [List.getElem_append_right (by omega), List.getElem_take]
          have hsub : idx - (L.take (start m)).length < (f m).length := by
            rw [List.length_append, htlen] at h1; omega
          have heq_idx : start m + (idx - (L.take (start m)).length) = idx := by omega
          have h := hget m (by omega) (idx - (L.take (start m)).length) hsub
          simpa only [heq_idx] using h
  have hfull := htake N le_rfl
  rw [hN, List.take_length] at hfull
  exact hfull

/-- Explicit timestep factor `t` of `wordPow (pathWord n) k` (for `n ≥ 3, k ≥ 1`,
`t ≤ k * ((n + 1) / 2)`). -/
def pathFactor {n : ℕ} (hn : 3 ≤ n) (k t : ℕ) : List (Fin n) :=
  if t = 0 then
    [⟨0, by omega⟩, ⟨1, by omega⟩]
  else if t = k * ((n + 1) / 2) then
    if n % 2 = 0 then [⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩]
    else [⟨n - 1, by omega⟩]
  else if t % ((n + 1) / 2) = 0 then
    if n % 2 = 0 then [⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩]
    else [⟨n - 1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩]
  else if h : 2 * (t % ((n + 1) / 2)) + 1 < n then
    [⟨2 * (t % ((n + 1) / 2)) - 2, by omega⟩, ⟨2 * (t % ((n + 1) / 2)), by omega⟩,
      ⟨2 * (t % ((n + 1) / 2)) - 1, by omega⟩, ⟨2 * (t % ((n + 1) / 2)) + 1, h⟩]
  else
    [⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩]

/-- Exact 0-indexed start position of factor `t` (`0 ≤ t ≤ k * ((n + 1) / 2) + 1`) in
`wordPow (pathWord n) k` (`n ≥ 3`). -/
def pathFactorStart (n k t : ℕ) : ℕ :=
  if t = 0 then 0
  else if t = k * ((n + 1) / 2) + 1 then 2 * k * n
  else if t % ((n + 1) / 2) = 0 then
    2 * (t / ((n + 1) / 2)) * n - (if n % 2 = 0 then 2 else 1)
  else
    2 * (t / ((n + 1) / 2)) * n + 4 * (t % ((n + 1) / 2)) - 2

/-- Every `pathFactor` is nonempty (`n ≥ 3`). -/
theorem pathFactor_ne_nil {n : ℕ} (hn : 3 ≤ n) (k t : ℕ) :
    pathFactor hn k t ≠ [] := by
  unfold pathFactor
  split_ifs <;> simp

/-- Every `pathFactor` is duplicate-free (`n ≥ 3`). -/
theorem pathFactor_nodup {n : ℕ} (hn : 3 ≤ n) (k t : ℕ) :
    (pathFactor hn k t).Nodup := by
  unfold pathFactor
  split_ifs <;> simp [Fin.ext_iff] <;> omega

/-- Exact multiplicity of vertex `0` in `pathFactor hn k t` (`n ≥ 3, k ≥ 1`). -/
theorem count_pathFactor_zero {n k t : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    (pathFactor hn k t).count ⟨0, by omega⟩ =
      if t = k * ((n + 1) / 2) then 0
      else if t % ((n + 1) / 2) = 0 ∨ t % ((n + 1) / 2) = 1 then 1 else 0 := by
  have hp2 : 2 ≤ (n + 1) / 2 := by omega
  have hmod_lt : t % ((n + 1) / 2) < (n + 1) / 2 := Nat.mod_lt t (by omega)
  unfold pathFactor
  by_cases ht0 : t = 0
  · subst ht0
    have hkp : 0 ≠ k * ((n + 1) / 2) := by
      have := Nat.mul_pos (show 0 < k by omega) (show 0 < (n + 1) / 2 by omega); omega
    simp [hkp, Fin.ext_iff]
  · by_cases htkp : t = k * ((n + 1) / 2)
    · subst htkp
      simp only [ht0, ↓reduceIte]
      split_ifs <;> simp [List.count_cons, Fin.ext_iff] <;> omega
    · by_cases hs0 : t % ((n + 1) / 2) = 0
      · simp only [ht0, htkp, hs0, true_or, ↓reduceIte]
        have hn1 : n - 1 ≠ 0 := by omega
        have hn2 : n - 2 ≠ 0 := by omega
        by_cases hev : n % 2 = 0
        · simp [hev, Fin.ext_iff, hn1, hn2]
        · simp [hev, Fin.ext_iff, hn1]
      · by_cases hs1 : t % ((n + 1) / 2) = 1
        · simp only [ht0, htkp, hs1, or_true, ↓reduceIte]
          by_cases h3 : 2 * 1 + 1 < n
          · simp [h3, Fin.ext_iff]
          · have hn1 : n - 1 ≠ 0 := by omega
            have hn2 : n - 2 ≠ 0 := by omega
            have hn3 : n - 3 = 0 := by omega
            simp [h3, Fin.ext_iff, hn1, hn2, hn3]
        · simp only [ht0, htkp, hs0, hs1, or_self, ↓reduceIte]
          split_ifs <;> simp [List.count_cons, Fin.ext_iff] <;> omega

/-- Interior timestep factor vertex bounds: whenever `t % ((n + 1) / 2) ≠ 0`, every vertex `x`
appearing in `pathFactor hn k t` lies in `[2 * (t % p) - 2, 2 * (t % p) + 1]`. -/
theorem pathFactor_mem_interior_bounds {n : ℕ} (hn : 3 ≤ n) (k t : ℕ)
    (htmod : t % ((n + 1) / 2) ≠ 0) {x : Fin n} (hx : x ∈ pathFactor hn k t) :
    2 * (t % ((n + 1) / 2)) ≤ x.val + 2 ∧ x.val ≤ 2 * (t % ((n + 1) / 2)) + 1 := by
  have ht_ne0 : t ≠ 0 := by intro h0; rw [h0] at htmod; simp at htmod
  have ht_nekp : t ≠ k * ((n + 1) / 2) := by
    intro hkp; rw [hkp, Nat.mul_mod_left] at htmod; exact htmod rfl
  unfold pathFactor at hx
  simp only [ht_ne0, ht_nekp, htmod, ↓reduceIte] at hx
  by_cases h2s : 2 * (t % ((n + 1) / 2)) + 1 < n
  · simp only [h2s, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff] at hx
    omega
  · simp only [h2s, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff] at hx
    have hmod_lt : t % ((n + 1) / 2) < (n + 1) / 2 := Nat.mod_lt t (by omega)
    omega

/-- In every period `q < k`, every vertex `v : Fin n` occurs in `pathFactor hn k (q * p + s)` for
some `s < (n + 1) / 2` (`n ≥ 3`). -/
theorem exists_mem_pathFactor_in_period {n k : ℕ} (hn : 3 ≤ n) {q : ℕ} (hq : q < k) (v : Fin n) :
    ∃ s : Fin ((n + 1) / 2), v ∈ pathFactor hn k (q * ((n + 1) / 2) + s.val) := by
  have hp2 : 2 ≤ (n + 1) / 2 := by omega
  by_cases hv0 : v.val = 0
  · refine ⟨⟨0, by omega⟩, ?_⟩
    have hv_eq : v = ⟨0, by omega⟩ := Fin.ext hv0
    rw [hv_eq]
    have hne_kp : q * ((n + 1) / 2) + 0 ≠ k * ((n + 1) / 2) := by
      have := Nat.mul_lt_mul_of_pos_right hq (show 0 < (n + 1) / 2 by omega); omega
    unfold pathFactor
    by_cases hq0 : q = 0
    · subst hq0; simp
    · have hne0 : q * ((n + 1) / 2) + 0 ≠ 0 := by
        have := Nat.mul_pos (show 0 < q by omega) (show 0 < (n + 1) / 2 by omega); omega
      have hmod0 : (q * ((n + 1) / 2) + 0) % ((n + 1) / 2) = 0 := by simp
      simp only [hne0, hne_kp, hmod0, ↓reduceIte]
      split_ifs <;> simp
  · by_cases hv1 : v.val = 1
    · refine ⟨⟨0, by omega⟩, ?_⟩
      have hv_eq : v = ⟨1, by omega⟩ := Fin.ext hv1
      rw [hv_eq]
      have hne_kp : q * ((n + 1) / 2) + 0 ≠ k * ((n + 1) / 2) := by
        have := Nat.mul_lt_mul_of_pos_right hq (show 0 < (n + 1) / 2 by omega); omega
      unfold pathFactor
      by_cases hq0 : q = 0
      · subst hq0; simp
      · have hne0 : q * ((n + 1) / 2) + 0 ≠ 0 := by
          have := Nat.mul_pos (show 0 < q by omega) (show 0 < (n + 1) / 2 by omega); omega
        have hmod0 : (q * ((n + 1) / 2) + 0) % ((n + 1) / 2) = 0 := by simp
        simp only [hne0, hne_kp, hmod0, ↓reduceIte]
        split_ifs <;> simp
    · let s : Fin ((n + 1) / 2) := ⟨v.val / 2, by omega⟩
      refine ⟨s, ?_⟩
      have hs_pos : 1 ≤ s.val := by change 1 ≤ v.val / 2; omega
      have hne0 : q * ((n + 1) / 2) + s.val ≠ 0 := by omega
      have hne_kp : q * ((n + 1) / 2) + s.val ≠ k * ((n + 1) / 2) := by
        have hmul : (q + 1) * ((n + 1) / 2) ≤ k * ((n + 1) / 2) := Nat.mul_le_mul_right _ hq
        rw [Nat.succ_mul] at hmul; omega
      have hmod : (q * ((n + 1) / 2) + s.val) % ((n + 1) / 2) = s.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt s.isLt]
      unfold pathFactor
      simp only [hne0, hne_kp, hmod, show s.val ≠ 0 by omega, ↓reduceIte]
      by_cases h2s : 2 * s.val + 1 < n
      · simp only [h2s, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
        have : s.val = v.val / 2 := rfl
        omega
      · simp only [h2s, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
        have : s.val = v.val / 2 := rfl
        omega

private lemma pathFactor_length_add {n : ℕ} (hn : 3 ≤ n) {k t : ℕ}
    (hk : 1 ≤ k) (ht : t < k * ((n + 1) / 2) + 1) :
    pathFactorStart n k t + (pathFactor hn k t).length = pathFactorStart n k (t + 1) := by
  have hp2 : 2 ≤ (n + 1) / 2 := by omega
  have hdiv_mod : t = (t / ((n + 1) / 2)) * ((n + 1) / 2) + t % ((n + 1) / 2) := by
    have h := (Nat.div_add_mod t ((n + 1) / 2)).symm; rw [Nat.mul_comm] at h; exact h
  have hmod_lt : t % ((n + 1) / 2) < (n + 1) / 2 := Nat.mod_lt t (by omega)
  have hkp : 2 ≤ k * ((n + 1) / 2) := by
    have := Nat.mul_le_mul hk hp2; omega
  unfold pathFactorStart pathFactor
  by_cases ht0 : t = 0
  · subst ht0
    have h1_mod : 1 % ((n + 1) / 2) = 1 := Nat.mod_eq_of_lt (by omega)
    have h1_div : 1 / ((n + 1) / 2) = 0 := Nat.div_eq_of_lt (by omega)
    have h1_ne : 1 ≠ k * ((n + 1) / 2) + 1 := by omega
    simp only [Nat.zero_add, ↓reduceIte, Nat.one_ne_zero, h1_ne, h1_mod, h1_div,
      List.length_cons, List.length_nil]
    omega
  · by_cases htkp : t = k * ((n + 1) / 2)
    · subst htkp
      have hmod0 : (k * ((n + 1) / 2)) % ((n + 1) / 2) = 0 := Nat.mul_mod_left k _
      have hdivk : (k * ((n + 1) / 2)) / ((n + 1) / 2) = k := Nat.mul_div_cancel k (by omega)
      have hkn : 2 ≤ 2 * k * n := by
        have h1 : 1 * n ≤ k * n := Nat.mul_le_mul_right n hk
        have h2 : 2 * k * n = 2 * (k * n) := by ring
        omega
      simp only [ht0, ↓reduceIte, show k * ((n + 1) / 2) ≠ k * ((n + 1) / 2) + 1 by omega,
        hmod0, hdivk, Nat.succ_ne_zero]
      split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
    · have ht1_ne : t + 1 ≠ k * ((n + 1) / 2) + 1 := by omega
      have ht_ne : t ≠ k * ((n + 1) / 2) + 1 := by omega
      by_cases hs0 : t % ((n + 1) / 2) = 0
      · have hq_pos : 1 ≤ t / ((n + 1) / 2) := by
          by_cases hq0 : t / ((n + 1) / 2) = 0
          · rw [hq0, Nat.zero_mul] at hdiv_mod; omega
          · exact Nat.pos_of_ne_zero hq0
        have ht1_eq : t + 1 = (t / ((n + 1) / 2)) * ((n + 1) / 2) + 1 := by omega
        have hmod1 : (t + 1) % ((n + 1) / 2) = 1 := by
          rw [ht1_eq, Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have hdiv1 : (t + 1) / ((n + 1) / 2) = t / ((n + 1) / 2) := by
          rw [ht1_eq, Nat.mul_comm (t / _), Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt (show 1 < (n + 1) / 2 by omega), Nat.add_zero]
        have h2qn : 2 ≤ 2 * (t / ((n + 1) / 2)) * n := by
          have h1 : 1 * n ≤ (t / ((n + 1) / 2)) * n := Nat.mul_le_mul_right n hq_pos
          have h2 : 2 * (t / ((n + 1) / 2)) * n = 2 * ((t / ((n + 1) / 2)) * n) := by ring
          omega
        simp only [ht0, ht_ne, htkp, ht1_ne, hs0, hmod1, hdiv1, ↓reduceIte, Nat.succ_ne_zero]
        split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
      · by_cases hsp : t % ((n + 1) / 2) + 1 = (n + 1) / 2
        · have ht1_eq : t + 1 = (t / ((n + 1) / 2) + 1) * ((n + 1) / 2) := by
            rw [Nat.succ_mul]; omega
          have hmod1 : (t + 1) % ((n + 1) / 2) = 0 := by
            rw [ht1_eq]; exact Nat.mul_mod_left _ _
          have hdiv1 : (t + 1) / ((n + 1) / 2) = t / ((n + 1) / 2) + 1 := by
            rw [ht1_eq, Nat.mul_div_cancel _ (by omega)]
          have h2mul : 2 * (t / ((n + 1) / 2) + 1) * n = 2 * (t / ((n + 1) / 2)) * n + 2 * n := by
            ring
          simp only [ht0, ht_ne, htkp, ht1_ne, hs0, hmod1, hdiv1, ↓reduceIte, Nat.succ_ne_zero]
          split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
        · have hs1_lt : t % ((n + 1) / 2) + 1 < (n + 1) / 2 := by omega
          have ht1_eq : t + 1 = (t / ((n + 1) / 2)) * ((n + 1) / 2) + (t % ((n + 1) / 2) + 1) := by
            omega
          have hmod1 : (t + 1) % ((n + 1) / 2) = t % ((n + 1) / 2) + 1 := by
            rw [ht1_eq, Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hs1_lt]
          have hdiv1 : (t + 1) / ((n + 1) / 2) = t / ((n + 1) / 2) := by
            rw [ht1_eq, Nat.mul_comm (t / _), Nat.mul_add_div (by omega),
              Nat.div_eq_of_lt hs1_lt, Nat.add_zero]
          have h2s_lt : 2 * (t % ((n + 1) / 2)) + 1 < n := by omega
          simp only [ht0, ht_ne, htkp, ht1_ne, hs0, hmod1, hdiv1, h2s_lt, ↓reduceIte, ↓reduceDIte,
            Nat.succ_ne_zero, show t % ((n + 1) / 2) + 1 ≠ 0 by omega,
            List.length_cons, List.length_nil]
          omega

private lemma pathFactor_getElem_eq {n : ℕ} (hn : 3 ≤ n) {k t : ℕ}
    (hk : 1 ≤ k) (ht : t < k * ((n + 1) / 2) + 1)
    (j : ℕ) (hj : j < (pathFactor hn k t).length) :
    (pathFactor hn k t)[j]'hj =
      (wordPow (pathWord n) k)[pathFactorStart n k t + j]'(by
        have hlen_w : (wordPow (pathWord n) k).length = 2 * k * n := by
          rw [length_wordPow, length_pathWord (by omega)]; ring_nf
        have hmono : ∀ a b, a ≤ b → b ≤ k * ((n + 1) / 2) + 1 →
            pathFactorStart n k a ≤ pathFactorStart n k b := by
          intro a b hab hb
          induction b with
          | zero =>
            have ha0 : a = 0 := by omega
            subst ha0; exact le_rfl
          | succ b ih =>
            by_cases heq : a = b + 1
            · subst heq; exact le_rfl
            · have h1 := ih (by omega) (by omega)
              have h2 := pathFactor_length_add hn hk (by omega : b < k * ((n + 1) / 2) + 1)
              omega
        have hstep := pathFactor_length_add hn hk ht
        have hend := hmono (t + 1) (k * ((n + 1) / 2) + 1) (by omega) le_rfl
        have hlast : pathFactorStart n k (k * ((n + 1) / 2) + 1) = 2 * k * n := by
          unfold pathFactorStart; simp
        omega) := by
  have hp2 : 2 ≤ (n + 1) / 2 := by omega
  have hlen_pw : (pathWord n).length = 2 * n := length_pathWord (by omega)
  have hget_pow : ∀ (q r : ℕ) (hq : q < k) (hr : r < 2 * n),
      (wordPow (pathWord n) k)[2 * q * n + r]'(by
          rw [length_wordPow, hlen_pw]
          have hmul : (q + 1) * (2 * n) ≤ k * (2 * n) := Nat.mul_le_mul_right _ hq
          have hring : 2 * q * n = q * (2 * n) := by ring
          rw [Nat.succ_mul] at hmul; omega) = pathLetter (by omega) r := by
    intro q r hq hr
    have hidx : 2 * q * n + r = q * (pathWord n).length + r := by rw [hlen_pw]; ring_nf
    have h := getElem_wordPow (w := pathWord n) hq (by rw [hlen_pw]; exact hr)
    rw [getElem_pathWord (by omega) hr] at h
    simpa only [hidx] using h
  have hdiv_mod : t = (t / ((n + 1) / 2)) * ((n + 1) / 2) + t % ((n + 1) / 2) := by
    have h := (Nat.div_add_mod t ((n + 1) / 2)).symm; rw [Nat.mul_comm] at h; exact h
  have hmod_lt : t % ((n + 1) / 2) < (n + 1) / 2 := Nat.mod_lt t (by omega)
  have hq_lt : t < k * ((n + 1) / 2) → t / ((n + 1) / 2) < k := by
    intro hlt
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
  by_cases ht0 : t = 0
  · subst ht0
    have hst : pathFactorStart n k 0 = 0 := by unfold pathFactorStart; simp
    have hfac : pathFactor hn k 0 = [⟨0, by omega⟩, ⟨1, by omega⟩] := by unfold pathFactor; simp
    have hj2 : j < 2 := by rw [hfac] at hj; simpa using hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simp only [hfac, List.getElem_cons_zero, hst, Nat.zero_add]
      have h := hget_pow 0 0 hk (by omega)
      simpa [pathLetter] using h.symm
    · simp only [hfac, List.getElem_cons_succ, List.getElem_cons_zero, hst, Nat.zero_add]
      have h := hget_pow 0 1 hk (by omega)
      have hgoal : (⟨1, by omega⟩ : Fin n) = pathLetter (by omega) 1 := by
        apply Fin.ext; unfold pathLetter; simp; omega
      simpa only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add] using hgoal.trans h.symm
  · by_cases htkp : t = k * ((n + 1) / 2)
    · subst htkp
      have hmod0 : (k * ((n + 1) / 2)) % ((n + 1) / 2) = 0 := Nat.mul_mod_left k _
      have hdivk : (k * ((n + 1) / 2)) / ((n + 1) / 2) = k := Nat.mul_div_cancel k (by omega)
      have hst : pathFactorStart n k (k * ((n + 1) / 2)) =
          2 * k * n - (if n % 2 = 0 then 2 else 1) := by
        unfold pathFactorStart
        simp [ht0, hmod0, hdivk]
      have hkmul : 2 * (k - 1) * n + 2 * n = 2 * k * n := by
        have h1 : (k - 1) * n + n = k * n := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
        have h2 : 2 * (k - 1) * n = 2 * ((k - 1) * n) := by ring
        have h3 : 2 * k * n = 2 * (k * n) := by ring
        omega
      by_cases hev : n % 2 = 0
      · have hfac : pathFactor hn k (k * ((n + 1) / 2)) =
            [⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩] := by
          unfold pathFactor; simp [ht0, hev]
        have hj2 : j < 2 := by rw [hfac] at hj; simpa using hj
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · simp only [hfac, List.getElem_cons_zero]
          have hpos : pathFactorStart n k (k * ((n + 1) / 2)) + 0 =
              2 * (k - 1) * n + (2 * n - 2) := by
            simp only [hst, hev, ↓reduceIte]; omega
          have h := hget_pow (k - 1) (2 * n - 2) (by omega) (by omega)
          have hgoal : (⟨n - 2, by omega⟩ : Fin n) = pathLetter (by omega) (2 * n - 2) := by
            apply Fin.ext; unfold pathLetter; split_ifs <;> simp <;> omega
          simpa only [hpos] using hgoal.trans h.symm
        · simp only [hfac, List.getElem_cons_succ, List.getElem_cons_zero]
          have hpos : pathFactorStart n k (k * ((n + 1) / 2)) + 1 =
              2 * (k - 1) * n + (2 * n - 1) := by
            simp only [hst, hev, ↓reduceIte]; omega
          have h := hget_pow (k - 1) (2 * n - 1) (by omega) (by omega)
          have hgoal : (⟨n - 1, by omega⟩ : Fin n) = pathLetter (by omega) (2 * n - 1) := by
            apply Fin.ext; unfold pathLetter; split_ifs <;> simp <;> omega
          simpa only [hpos] using hgoal.trans h.symm
      · have hfac : pathFactor hn k (k * ((n + 1) / 2)) = [⟨n - 1, by omega⟩] := by
          unfold pathFactor; simp [ht0, hev]
        have hj1 : j = 0 := by rw [hfac] at hj; simp at hj; omega
        subst hj1
        simp only [hfac, List.getElem_cons_zero]
        have hpos : pathFactorStart n k (k * ((n + 1) / 2)) + 0 =
            2 * (k - 1) * n + (2 * n - 1) := by
          simp only [hst, hev, ↓reduceIte]; omega
        have h := hget_pow (k - 1) (2 * n - 1) (by omega) (by omega)
        have hgoal : (⟨n - 1, by omega⟩ : Fin n) = pathLetter (by omega) (2 * n - 1) := by
          apply Fin.ext; unfold pathLetter; split_ifs <;> simp <;> omega
        simpa only [hpos] using hgoal.trans h.symm
    · have ht_lt : t < k * ((n + 1) / 2) := by omega
      have hq_k : t / ((n + 1) / 2) < k := hq_lt ht_lt
      by_cases hs0 : t % ((n + 1) / 2) = 0
      · have hq_pos : 1 ≤ t / ((n + 1) / 2) := by
          by_cases hq0 : t / ((n + 1) / 2) = 0
          · rw [hq0, Nat.zero_mul] at hdiv_mod; omega
          · exact Nat.pos_of_ne_zero hq0
        have hst : pathFactorStart n k t =
            2 * (t / ((n + 1) / 2)) * n - (if n % 2 = 0 then 2 else 1) := by
          unfold pathFactorStart
          simp [ht0, show t ≠ k * ((n + 1) / 2) + 1 by omega, hs0]
        have hqmul : 2 * (t / ((n + 1) / 2) - 1) * n + 2 * n = 2 * (t / ((n + 1) / 2)) * n := by
          have h1 : (t / ((n + 1) / 2) - 1) * n + n = (t / ((n + 1) / 2)) * n := by
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hq_pos]
          have h2 : 2 * (t / ((n + 1) / 2) - 1) * n = 2 * ((t / ((n + 1) / 2) - 1) * n) := by ring
          have h3 : 2 * (t / ((n + 1) / 2)) * n = 2 * ((t / ((n + 1) / 2)) * n) := by ring
          omega
        by_cases hev : n % 2 = 0
        · have hfac : pathFactor hn k t =
              [⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩] := by
            unfold pathFactor; simp [ht0, htkp, hs0, hev]
          have hj4 : j < 4 := by rw [hfac] at hj; simpa using hj
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
          · simp only [hfac, List.getElem_cons_zero]
            have hpos : pathFactorStart n k t + 0 =
                2 * (t / ((n + 1) / 2) - 1) * n + (2 * n - 2) := by
              simp only [hst, hev, ↓reduceIte]; omega
            have h := hget_pow (t / ((n + 1) / 2) - 1) (2 * n - 2) (by omega) (by omega)
            have hgoal : (⟨n - 2, by omega⟩ : Fin n) = pathLetter (by omega) (2 * n - 2) := by
              apply Fin.ext; unfold pathLetter; split_ifs <;> simp <;> omega
            simpa only [hpos] using hgoal.trans h.symm
          · simp only [hfac, List.getElem_cons_succ, List.getElem_cons_zero]
            have hpos : pathFactorStart n k t + 1 =
                2 * (t / ((n + 1) / 2) - 1) * n + (2 * n - 1) := by
              simp only [hst, hev, ↓reduceIte]; omega
            have h := hget_pow (t / ((n + 1) / 2) - 1) (2 * n - 1) (by omega) (by omega)
            have hgoal : (⟨n - 1, by omega⟩ : Fin n) = pathLetter (by omega) (2 * n - 1) := by
              apply Fin.ext; unfold pathLetter; split_ifs <;> simp <;> omega
            simpa only [hpos] using hgoal.trans h.symm
          · simp only [hfac, List.getElem_cons_succ, List.getElem_cons_zero]
            have hpos : pathFactorStart n k t + 2 = 2 * (t / ((n + 1) / 2)) * n + 0 := by
              simp only [hst, hev, ↓reduceIte]; omega
            have h := hget_pow (t / ((n + 1) / 2)) 0 hq_k (by omega)
            have hgoal : (⟨0, by omega⟩ : Fin n) = pathLetter (by omega) 0 := by
              apply Fin.ext; unfold pathLetter; simp
            simpa only [hpos] using hgoal.trans h.symm
          · simp only [hfac, List.getElem_cons_succ, List.getElem_cons_zero]
            have hpos : pathFactorStart n k t + 3 = 2 * (t / ((n + 1) / 2)) * n + 1 := by
              simp only [hst, hev, ↓reduceIte]; omega
            have h := hget_pow (t / ((n + 1) / 2)) 1 hq_k (by omega)
            have hgoal : (⟨1, by omega⟩ : Fin n) = pathLetter (by omega) 1 := by
              apply Fin.ext; unfold pathLetter; simp; omega
            simpa only [hpos] using hgoal.trans h.symm
        · have hfac : pathFactor hn k t =
              [⟨n - 1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩] := by
            unfold pathFactor; simp [ht0, htkp, hs0, hev]
          have hj3 : j < 3 := by rw [hfac] at hj; simpa using hj
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
          · simp only [hfac, List.getElem_cons_zero]
            have hpos : pathFactorStart n k t + 0 =
                2 * (t / ((n + 1) / 2) - 1) * n + (2 * n - 1) := by
              simp only [hst, hev, ↓reduceIte]; omega
            have h := hget_pow (t / ((n + 1) / 2) - 1) (2 * n - 1) (by omega) (by omega)
            have hgoal : (⟨n - 1, by omega⟩ : Fin n) = pathLetter (by omega) (2 * n - 1) := by
              apply Fin.ext; unfold pathLetter; split_ifs <;> simp <;> omega
            simpa only [hpos] using hgoal.trans h.symm
          · simp only [hfac, List.getElem_cons_succ, List.getElem_cons_zero]
            have hpos : pathFactorStart n k t + 1 = 2 * (t / ((n + 1) / 2)) * n + 0 := by
              simp only [hst, hev, ↓reduceIte]; omega
            have h := hget_pow (t / ((n + 1) / 2)) 0 hq_k (by omega)
            have hgoal : (⟨0, by omega⟩ : Fin n) = pathLetter (by omega) 0 := by
              apply Fin.ext; unfold pathLetter; simp
            simpa only [hpos] using hgoal.trans h.symm
          · simp only [hfac, List.getElem_cons_succ, List.getElem_cons_zero]
            have hpos : pathFactorStart n k t + 2 = 2 * (t / ((n + 1) / 2)) * n + 1 := by
              simp only [hst, hev, ↓reduceIte]; omega
            have h := hget_pow (t / ((n + 1) / 2)) 1 hq_k (by omega)
            have hgoal : (⟨1, by omega⟩ : Fin n) = pathLetter (by omega) 1 := by
              apply Fin.ext; unfold pathLetter; simp; omega
            simpa only [hpos] using hgoal.trans h.symm
      · have hs_pos : 1 ≤ t % ((n + 1) / 2) := by omega
        have hst : pathFactorStart n k t =
            2 * (t / ((n + 1) / 2)) * n + (4 * (t % ((n + 1) / 2)) - 2) := by
          unfold pathFactorStart
          simp [ht0, show t ≠ k * ((n + 1) / 2) + 1 by omega, hs0]; omega
        by_cases h2s : 2 * (t % ((n + 1) / 2)) + 1 < n
        · have hfac : pathFactor hn k t =
              [⟨2 * (t % ((n + 1) / 2)) - 2, by omega⟩, ⟨2 * (t % ((n + 1) / 2)), by omega⟩,
                ⟨2 * (t % ((n + 1) / 2)) - 1, by omega⟩, ⟨2 * (t % ((n + 1) / 2)) + 1, h2s⟩] := by
            unfold pathFactor; simp [ht0, htkp, hs0, h2s]
          have hj4 : j < 4 := by rw [hfac] at hj; simpa using hj
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
          · simp only [hfac, List.getElem_cons_zero]
            have hpos : pathFactorStart n k t + 0 =
                2 * (t / ((n + 1) / 2)) * n + (4 * (t % ((n + 1) / 2)) - 2) := by
              rw [hst]; omega
            have h := hget_pow (t / ((n + 1) / 2)) (4 * (t % ((n + 1) / 2)) - 2) hq_k (by omega)
            have hgoal : (⟨2 * (t % ((n + 1) / 2)) - 2, by omega⟩ : Fin n) =
                pathLetter (by omega) (4 * (t % ((n + 1) / 2)) - 2) := by
              apply Fin.ext; unfold pathLetter; split_ifs <;> simp <;> omega
            simpa only [hpos] using hgoal.trans h.symm
          · simp only [hfac, List.getElem_cons_succ, List.getElem_cons_zero]
            have hpos : pathFactorStart n k t + 1 =
                2 * (t / ((n + 1) / 2)) * n + (4 * (t % ((n + 1) / 2)) - 1) := by
              rw [hst]; omega
            have h := hget_pow (t / ((n + 1) / 2)) (4 * (t % ((n + 1) / 2)) - 1) hq_k (by omega)
            have hgoal : (⟨2 * (t % ((n + 1) / 2)), by omega⟩ : Fin n) =
                pathLetter (by omega) (4 * (t % ((n + 1) / 2)) - 1) := by
              apply Fin.ext; unfold pathLetter; split_ifs <;> simp <;> omega
            simpa only [hpos] using hgoal.trans h.symm
          · simp only [hfac, List.getElem_cons_succ, List.getElem_cons_zero]
            have hpos : pathFactorStart n k t + 2 =
                2 * (t / ((n + 1) / 2)) * n + (4 * (t % ((n + 1) / 2))) := by
              rw [hst]; omega
            have h := hget_pow (t / ((n + 1) / 2)) (4 * (t % ((n + 1) / 2))) hq_k (by omega)
            have hgoal : (⟨2 * (t % ((n + 1) / 2)) - 1, by omega⟩ : Fin n) =
                pathLetter (by omega) (4 * (t % ((n + 1) / 2))) := by
              apply Fin.ext; unfold pathLetter; split_ifs <;> simp <;> omega
            simpa only [hpos] using hgoal.trans h.symm
          · simp only [hfac, List.getElem_cons_succ, List.getElem_cons_zero]
            have hpos : pathFactorStart n k t + 3 =
                2 * (t / ((n + 1) / 2)) * n + (4 * (t % ((n + 1) / 2)) + 1) := by
              rw [hst]; omega
            have h := hget_pow (t / ((n + 1) / 2)) (4 * (t % ((n + 1) / 2)) + 1) hq_k (by omega)
            have hgoal : (⟨2 * (t % ((n + 1) / 2)) + 1, h2s⟩ : Fin n) =
                pathLetter (by omega) (4 * (t % ((n + 1) / 2)) + 1) := by
              apply Fin.ext; unfold pathLetter; split_ifs <;> simp <;> omega
            simpa only [hpos] using hgoal.trans h.symm
        · have hfac : pathFactor hn k t =
              [⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩] := by
            unfold pathFactor; simp [ht0, htkp, hs0, h2s]
          have hj3 : j < 3 := by rw [hfac] at hj; simpa using hj
          have hs_eq : 2 * (t % ((n + 1) / 2)) + 1 = n := by omega
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
          · simp only [hfac, List.getElem_cons_zero]
            have hpos : pathFactorStart n k t + 0 =
                2 * (t / ((n + 1) / 2)) * n + (2 * n - 4) := by
              rw [hst]; omega
            have h := hget_pow (t / ((n + 1) / 2)) (2 * n - 4) hq_k (by omega)
            have hgoal : (⟨n - 3, by omega⟩ : Fin n) = pathLetter (by omega) (2 * n - 4) := by
              apply Fin.ext; unfold pathLetter; split_ifs <;> simp <;> omega
            simpa only [hpos] using hgoal.trans h.symm
          · simp only [hfac, List.getElem_cons_succ, List.getElem_cons_zero]
            have hpos : pathFactorStart n k t + 1 =
                2 * (t / ((n + 1) / 2)) * n + (2 * n - 3) := by
              rw [hst]; omega
            have h := hget_pow (t / ((n + 1) / 2)) (2 * n - 3) hq_k (by omega)
            have hgoal : (⟨n - 1, by omega⟩ : Fin n) = pathLetter (by omega) (2 * n - 3) := by
              apply Fin.ext; unfold pathLetter; split_ifs <;> simp <;> omega
            simpa only [hpos] using hgoal.trans h.symm
          · simp only [hfac, List.getElem_cons_succ, List.getElem_cons_zero]
            have hpos : pathFactorStart n k t + 2 =
                2 * (t / ((n + 1) / 2)) * n + (2 * n - 2) := by
              rw [hst]; omega
            have h := hget_pow (t / ((n + 1) / 2)) (2 * n - 2) hq_k (by omega)
            have hgoal : (⟨n - 2, by omega⟩ : Fin n) = pathLetter (by omega) (2 * n - 2) := by
              apply Fin.ext; unfold pathLetter; split_ifs <;> simp <;> omega
            simpa only [hpos] using hgoal.trans h.symm

/-- Exact timestep-factor decomposition of `wordPow (pathWord n) k` for all `n ≥ 3` and `k ≥ 1`:
lifetime `k * ((n + 1) / 2) + 1`, with factor `t` equal to `pathFactor hn k t`. -/
theorem timestepFactors_pathWord_pow {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    timestepFactors (wordPow (pathWord n) k) =
      (List.finRange (k * ((n + 1) / 2) + 1)).map fun t ↦ pathFactor hn k t.val := by
  symm
  have hp2 : 2 ≤ (n + 1) / 2 := by omega
  set fs := (List.finRange (k * ((n + 1) / 2) + 1)).map fun t ↦ pathFactor hn k t.val
  refine timestepFactors_eq_of_partition ?_ ?_ ?_
  · exact flatten_eq_of_slices (wordPow (pathWord n) k) (k * ((n + 1) / 2) + 1)
      (pathFactor hn k) (pathFactorStart n k)
      (by unfold pathFactorStart; simp)
      (by
        unfold pathFactorStart
        simp only [Nat.succ_ne_zero, ↓reduceIte, length_wordPow]
        rw [length_pathWord (by omega)]
        ring)
      (fun t ht ↦ pathFactor_length_add hn hk ht)
      (fun t ht j hj ↦ pathFactor_getElem_eq hn hk ht j hj)
  · intro f hf
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
    exact ⟨pathFactor_ne_nil hn k t.val, pathFactor_nodup hn k t.val⟩
  · intro i hi
    have hi' : i + 1 < k * ((n + 1) / 2) + 1 := by simpa [fs] using hi
    have hget1 : fs[i + 1]'hi = pathFactor hn k (i + 1) := by simp [fs]
    have hget0 : fs[i]'(Nat.lt_of_succ_lt hi) = pathFactor hn k i := by simp [fs]
    refine ⟨by rw [hget1]; exact pathFactor_ne_nil hn k (i + 1), ?_⟩
    have hhead_eq : ∀ (l₁ l₂ : List (Fin n)) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
        l₁ = l₂ → l₁.head h₁ = l₂.head h₂ := fun _ _ _ _ h ↦ by subst h; rfl
    rw [hhead_eq (fs[i + 1]'hi) (pathFactor hn k (i + 1)) _ (pathFactor_ne_nil hn k (i + 1))
      hget1, hget0]
    have hdiv_mod : i = (i / ((n + 1) / 2)) * ((n + 1) / 2) + i % ((n + 1) / 2) := by
      have h := (Nat.div_add_mod i ((n + 1) / 2)).symm; rw [Nat.mul_comm] at h; exact h
    have hmod_lt : i % ((n + 1) / 2) < (n + 1) / 2 := Nat.mod_lt i (by omega)
    by_cases hi0 : i = 0
    · subst hi0
      have h1_mod : 1 % ((n + 1) / 2) = 1 := Nat.mod_eq_of_lt (by omega)
      have h1_ne_kp : 1 ≠ k * ((n + 1) / 2) := by
        have := Nat.mul_le_mul hk hp2; omega
      have hhd : (pathFactor hn k 1).head (pathFactor_ne_nil hn k 1) = ⟨0, by omega⟩ := by
        by_cases h3 : 2 * 1 + 1 < n
        · have hfac : pathFactor hn k 1 =
              [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨3, h3⟩] := by
            unfold pathFactor; simp [h1_ne_kp, h1_mod, h3]
          exact hhead_eq _ _ _ (List.cons_ne_nil _ _) hfac
        · have hfac : pathFactor hn k 1 = [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩] := by
            unfold pathFactor
            simp only [Nat.one_ne_zero, h1_ne_kp, h1_mod, h3, ↓reduceIte, ↓reduceDIte,
              List.cons.injEq, Fin.ext_iff, and_true]
            omega
          exact hhead_eq _ _ _ (List.cons_ne_nil _ _) hfac
      rw [hhd]
      unfold pathFactor; simp
    · by_cases hlast : i + 1 = k * ((n + 1) / 2)
      · have hmod_i : i % ((n + 1) / 2) = (n + 1) / 2 - 1 := by
          have h1 : i = (k - 1) * ((n + 1) / 2) + ((n + 1) / 2 - 1) := by
            have : (k - 1) * ((n + 1) / 2) + ((n + 1) / 2) = k * ((n + 1) / 2) := by
              rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
            omega
          rw [h1, Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have hkp0 : k * ((n + 1) / 2) ≠ 0 := by
          have := Nat.mul_pos (show 0 < k by omega) (show 0 < (n + 1) / 2 by omega); omega
        by_cases hev : n % 2 = 0
        · have hhd : (pathFactor hn k (i + 1)).head (pathFactor_ne_nil hn k (i + 1)) =
              ⟨n - 2, by omega⟩ := by
            have hfac : pathFactor hn k (i + 1) = [⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩] := by
              unfold pathFactor; simp only [hlast, hkp0, hev, ↓reduceIte]
            exact hhead_eq _ _ _ (List.cons_ne_nil _ _) hfac
          rw [hhd]
          have h2s : 2 * (i % ((n + 1) / 2)) + 1 < n := by omega
          have hi_ne : i ≠ k * ((n + 1) / 2) := by omega
          have hs_ne : i % ((n + 1) / 2) ≠ 0 := by omega
          unfold pathFactor
          simp only [hi0, hi_ne, hs_ne, h2s, ↓reduceIte, ↓reduceDIte, List.mem_cons,
            List.not_mem_nil, or_false, Fin.ext_iff]
          omega
        · have hhd : (pathFactor hn k (i + 1)).head (pathFactor_ne_nil hn k (i + 1)) =
              ⟨n - 1, by omega⟩ := by
            have hfac : pathFactor hn k (i + 1) = [⟨n - 1, by omega⟩] := by
              unfold pathFactor; simp only [hlast, hkp0, hev, ↓reduceIte]
            exact hhead_eq _ _ _ (List.cons_ne_nil _ _) hfac
          rw [hhd]
          have h2s : ¬ 2 * (i % ((n + 1) / 2)) + 1 < n := by omega
          have hi_ne : i ≠ k * ((n + 1) / 2) := by omega
          have hs_ne : i % ((n + 1) / 2) ≠ 0 := by omega
          unfold pathFactor
          simp only [hi0, hi_ne, hs_ne, h2s, ↓reduceIte, ↓reduceDIte, List.mem_cons]
          exact Or.inr (Or.inl trivial)
      · have hi_ne : i ≠ k * ((n + 1) / 2) := by omega
        by_cases hs0 : i % ((n + 1) / 2) = 0
        · have hi1_eq : i + 1 = (i / ((n + 1) / 2)) * ((n + 1) / 2) + 1 := by omega
          have hmod1 : (i + 1) % ((n + 1) / 2) = 1 := by
            rw [hi1_eq, Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          have hhd : (pathFactor hn k (i + 1)).head (pathFactor_ne_nil hn k (i + 1)) =
              ⟨0, by omega⟩ := by
            by_cases h3 : 2 * 1 + 1 < n
            · have hfac : pathFactor hn k (i + 1) =
                  [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨3, h3⟩] := by
                unfold pathFactor; simp [hlast, hmod1, h3]
              exact hhead_eq _ _ _ (List.cons_ne_nil _ _) hfac
            · have hfac : pathFactor hn k (i + 1) =
                  [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩] := by
                unfold pathFactor
                simp only [Nat.succ_ne_zero, hlast, hmod1, h3, ↓reduceIte, ↓reduceDIte,
                  List.cons.injEq, Fin.ext_iff, and_true]
                omega
              exact hhead_eq _ _ _ (List.cons_ne_nil _ _) hfac
          rw [hhd]
          unfold pathFactor
          simp only [hi0, hi_ne, hs0, ↓reduceIte]
          split_ifs <;> simp
        · by_cases hsp : i % ((n + 1) / 2) + 1 = (n + 1) / 2
          · have hi1_eq : i + 1 = (i / ((n + 1) / 2) + 1) * ((n + 1) / 2) := by
              rw [Nat.succ_mul]; omega
            have hmod1 : (i + 1) % ((n + 1) / 2) = 0 := by
              rw [hi1_eq]; exact Nat.mul_mod_left _ _
            by_cases hev : n % 2 = 0
            · have hhd : (pathFactor hn k (i + 1)).head (pathFactor_ne_nil hn k (i + 1)) =
                  ⟨n - 2, by omega⟩ := by
                have hfac : pathFactor hn k (i + 1) =
                    [⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩] := by
                  unfold pathFactor; simp only [Nat.succ_ne_zero, hlast, hmod1, hev, ↓reduceIte]
                exact hhead_eq _ _ _ (List.cons_ne_nil _ _) hfac
              rw [hhd]
              have h2s : 2 * (i % ((n + 1) / 2)) + 1 < n := by omega
              unfold pathFactor
              simp only [hi0, hi_ne, hs0, h2s, ↓reduceIte, ↓reduceDIte, List.mem_cons,
                List.not_mem_nil, or_false, Fin.ext_iff]
              omega
            · have hhd : (pathFactor hn k (i + 1)).head (pathFactor_ne_nil hn k (i + 1)) =
                  ⟨n - 1, by omega⟩ := by
                have hfac : pathFactor hn k (i + 1) =
                    [⟨n - 1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩] := by
                  unfold pathFactor; simp only [Nat.succ_ne_zero, hlast, hmod1, hev, ↓reduceIte]
                exact hhead_eq _ _ _ (List.cons_ne_nil _ _) hfac
              rw [hhd]
              have h2s : ¬ 2 * (i % ((n + 1) / 2)) + 1 < n := by omega
              unfold pathFactor
              simp only [hi0, hi_ne, hs0, h2s, ↓reduceIte, ↓reduceDIte, List.mem_cons]
              exact Or.inr (Or.inl trivial)
          · have hs1_lt : i % ((n + 1) / 2) + 1 < (n + 1) / 2 := by omega
            have hi1_eq : i + 1 =
                (i / ((n + 1) / 2)) * ((n + 1) / 2) + (i % ((n + 1) / 2) + 1) := by omega
            have hmod1 : (i + 1) % ((n + 1) / 2) = i % ((n + 1) / 2) + 1 := by
              rw [hi1_eq, Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hs1_lt]
            have h2s_i : 2 * (i % ((n + 1) / 2)) + 1 < n := by omega
            have hhd : (pathFactor hn k (i + 1)).head (pathFactor_ne_nil hn k (i + 1)) =
                ⟨2 * (i % ((n + 1) / 2)), by omega⟩ := by
              by_cases h2s1 : 2 * (i % ((n + 1) / 2) + 1) + 1 < n
              · have hfac : pathFactor hn k (i + 1) =
                    [⟨2 * (i % ((n + 1) / 2)), by omega⟩,
                      ⟨2 * (i % ((n + 1) / 2) + 1), by omega⟩,
                      ⟨2 * (i % ((n + 1) / 2) + 1) - 1, by omega⟩,
                      ⟨2 * (i % ((n + 1) / 2) + 1) + 1, h2s1⟩] := by
                  have hne0 : i % ((n + 1) / 2) + 1 ≠ 0 := by omega
                  unfold pathFactor
                  simp only [hlast, Nat.succ_ne_zero, hmod1, hne0, h2s1, ↓reduceIte, ↓reduceDIte]
                  refine congrArg₂ List.cons (Fin.ext (by dsimp only; omega)) rfl
                exact hhead_eq _ _ _ (List.cons_ne_nil _ _) hfac
              · have hfac : pathFactor hn k (i + 1) =
                    [⟨2 * (i % ((n + 1) / 2)), by omega⟩,
                      ⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩] := by
                  have hne0 : i % ((n + 1) / 2) + 1 ≠ 0 := by omega
                  unfold pathFactor
                  simp only [hlast, Nat.succ_ne_zero, hmod1, hne0, h2s1, ↓reduceIte, ↓reduceDIte]
                  refine congrArg₂ List.cons (Fin.ext (by dsimp only; omega)) rfl
                exact hhead_eq _ _ _ (List.cons_ne_nil _ _) hfac
            rw [hhd]
            unfold pathFactor
            simp only [hi0, hi_ne, hs0, h2s_i, ↓reduceIte, ↓reduceDIte, List.mem_cons]
            exact Or.inr (Or.inl trivial)

/-- Exact timestep-factor decomposition of `wordPow (pathWord 2) k` for `k ≥ 1`. -/
theorem timestepFactors_pathWord_two_pow {k : ℕ} (hk : 1 ≤ k) :
    timestepFactors (wordPow (pathWord 2) k) =
      List.replicate (2 * k) ([0, 1] : List (Fin 2)) := by
  symm
  refine timestepFactors_eq_of_partition ?_ ?_ ?_
  · induction k with
    | zero => omega
    | succ k' ih =>
      cases k' with
      | zero =>
        rw [wordPow_one]
        decide
      | succ k'' =>
        rw [wordPow_succ]
        have hrep : List.replicate (2 * (k'' + 2)) ([0, 1] : List (Fin 2)) =
            List.replicate (2 * (k'' + 1)) [0, 1] ++ [[0, 1], [0, 1]] := by
          have h2 : 2 * (k'' + 2) = 2 * (k'' + 1) + 2 := by omega
          rw [h2, List.replicate_add]
          rfl
        rw [hrep, List.flatten_append, ih (by omega)]
        have hp2 : pathWord 2 = [0, 1, 0, 1] := by decide
        rw [hp2]; rfl
  · intro f hf
    rw [List.mem_replicate] at hf
    rw [hf.2]; decide
  · intro i hi
    have h1 : (List.replicate (2 * k) ([0, 1] : List (Fin 2)))[i + 1]'hi = [0, 1] := by simp
    have h0 : (List.replicate (2 * k) ([0, 1] : List (Fin 2)))[i]'(Nat.lt_of_succ_lt hi) =
        [0, 1] := by simp
    refine ⟨by rw [h1]; decide, ?_⟩
    have hhd : ((List.replicate (2 * k) ([0, 1] : List (Fin 2)))[i + 1]'hi).head
        (by rw [h1]; decide) = 0 := by
      have : ∀ (l₁ l₂ : List (Fin 2)) (ha : l₁ ≠ []) (hb : l₂ ≠ []),
          l₁ = l₂ → l₁.head ha = l₂.head hb := fun _ _ _ _ h ↦ by subst h; rfl
      exact this _ [0, 1] _ (by decide) h1
    rw [hhd, h0]; decide

private lemma prefixLengths_pathFactor {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    ∀ t ≤ k * ((n + 1) / 2) + 1,
      ((timestepFactors (wordPow (pathWord n) k)).take t).flatten.length =
        pathFactorStart n k t := by
  intro t ht
  induction t with
  | zero => unfold pathFactorStart; simp
  | succ t ih =>
    have hfac := timestepFactors_pathWord_pow hn hk
    have hlen : (timestepFactors (wordPow (pathWord n) k)).length = k * ((n + 1) / 2) + 1 := by
      rw [hfac]; simp
    have ht_lt : t < (timestepFactors (wordPow (pathWord n) k)).length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem ht_lt, Option.toList_some,
      List.flatten_append, List.length_append, ih (by omega), List.flatten_singleton]
    have hget : (timestepFactors (wordPow (pathWord n) k))[t]'ht_lt = pathFactor hn k t := by
      simp [hfac]
    rw [hget]
    exact pathFactor_length_add hn hk (by omega)

/-- Exact 1-indexed start point `startPoint1` of 1-indexed timestep `i ∈ [1, T_k]` in
`wordPow (pathWord n) k` (`n ≥ 3, k ≥ 1`). -/
theorem startPoint1_pathWord_pow {n k i : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hi1 : 1 ≤ i) (hiT : i ≤ k * ((n + 1) / 2) + 1) :
    startPoint1 (wordPow (pathWord n) k) i hi1 (by
        rw [timestepFactors_pathWord_pow hn hk]
        simp only [List.length_map, List.length_finRange]; exact hiT) =
      pathFactorStart n k (i - 1) + 1 := by
  rw [startPoint1_eq, prefixLengths_pathFactor hn hk (i - 1) (by omega)]

/-- **Counterexample to literal Lemma 8 & Corollary 4** (`\label{lem:path_timesteps}`, L414 &
L423): for `n = 4`, `TG(pathWord 4)` has `3` timesteps
(not `(2 * 4 - 5) / 4 = 0`) and its last 1-indexed start point is `7 = 2 * 4 - 1`
(not `6 = 2 * 4 - 2`). -/
theorem not_path_timesteps_literal :
    (wordTemporalGraph (pathWord 4)).lifetime = 3 ∧
    (wordTemporalGraph (pathWord 4)).lifetime ≠ (2 * 4 - 5) / 4 ∧
    ∃ h : 3 ≤ (timestepFactors (pathWord 4)).length,
      startPoint1 (pathWord 4) 3 (by omega) h = 7 ∧ 7 ≠ 2 * 4 - 2 := by
  have hfac : timestepFactors (pathWord 4) = [[0, 1], [0, 2, 1, 3], [2, 3]] := by
    have h := timestepFactors_pathWord_pow (n := 4) (k := 1) (by omega) le_rfl
    rw [wordPow_one] at h
    rw [h]
    decide
  have hlife : (wordTemporalGraph (pathWord 4)).lifetime = 3 := by
    rw [lifetime_wordTemporalGraph, hfac]; rfl
  refine ⟨hlife, by omega, by rw [hfac]; simp, ?_, by omega⟩
  rw [startPoint1_eq, hfac]
  rfl

/-- **Counterexample to literal Lemma 9** (`\label{lem:path_timesteps_general}`, L433):
At `n = 4, k = 2`, `TG((pathWord 4)^2)` has lifetime `5 ≠ 2 * ((2 * 4 - 5) / 4 - 1) + 1 = 1`;
moreover at `n = 2, k = 2`, `TG((pathWord 2)^2)` has lifetime `4 ≠ 2 * ((2 + 3) / 2 - 1) + 1 = 3`,
showing that the general recurrence `T_k = k * (T_1 - 1) + 1` requires `n ≥ 3`. -/
theorem not_path_timesteps_general_literal :
    (wordTemporalGraph (wordPow (pathWord 4) 2)).lifetime = 5 ∧
    (wordTemporalGraph (wordPow (pathWord 4) 2)).lifetime ≠ 2 * ((2 * 4 - 5) / 4 - 1) + 1 ∧
    (wordTemporalGraph (wordPow (pathWord 2) 2)).lifetime = 4 ∧
    (wordTemporalGraph (wordPow (pathWord 2) 2)).lifetime ≠ 2 * ((2 + 3) / 2 - 1) + 1 := by
  have h4 : (wordTemporalGraph (wordPow (pathWord 4) 2)).lifetime = 5 := by
    rw [lifetime_wordTemporalGraph, timestepFactors_pathWord_pow (by omega) (by omega)]; simp
  have h2 : (wordTemporalGraph (wordPow (pathWord 2) 2)).lifetime = 4 := by
    rw [lifetime_wordTemporalGraph, timestepFactors_pathWord_two_pow (by omega)]; simp
  omega

/-- **Lemma 8 (repaired)**:
For every `n ≥ 2`, `TG(pathWord n)` has exact lifetime `T₁ = (n + 3) / 2`, and for every
1-indexed timestep `i ∈ [2, T₁ - 1]`, its 1-indexed start point `startPoint1` is `4 * i - 5`. -/
theorem path_timesteps_repaired {n : ℕ} (hn : 2 ≤ n) :
    (wordTemporalGraph (pathWord n)).lifetime = (n + 3) / 2 ∧
    ∀ (i : ℕ) (hi_lo : 2 ≤ i) (hi_hi : i ≤ (n + 3) / 2 - 1),
      startPoint1 (pathWord n) i (by omega) (by
          rw [← lifetime_wordTemporalGraph]
          have : (wordTemporalGraph (pathWord n)).lifetime = (n + 3) / 2 := by
            by_cases h2 : n = 2
            · subst h2
              rw [lifetime_wordTemporalGraph, ← wordPow_one (pathWord 2),
                timestepFactors_pathWord_two_pow le_rfl]; rfl
            · rw [lifetime_wordTemporalGraph, ← wordPow_one (pathWord n),
                timestepFactors_pathWord_pow (by omega) le_rfl]
              simp; omega
          omega) = 4 * i - 5 := by
  by_cases h2 : n = 2
  · subst h2
    refine ⟨?_, fun i hi_lo hi_hi ↦ by omega⟩
    rw [lifetime_wordTemporalGraph, ← wordPow_one (pathWord 2),
      timestepFactors_pathWord_two_pow le_rfl]; rfl
  · have hn3 : 3 ≤ n := by omega
    have hlife : (wordTemporalGraph (pathWord n)).lifetime = (n + 3) / 2 := by
      rw [lifetime_wordTemporalGraph, ← wordPow_one (pathWord n),
        timestepFactors_pathWord_pow hn3 le_rfl]
      simp; omega
    refine ⟨hlife, fun i hi_lo hi_hi ↦ ?_⟩
    rw [startPoint1_eq, ← wordPow_one (pathWord n), prefixLengths_pathFactor hn3 le_rfl (i - 1)
      (by omega)]
    unfold pathFactorStart
    have hp : (n + 1) / 2 = (n + 3) / 2 - 1 := by omega
    have hmod : (i - 1) % ((n + 1) / 2) = i - 1 := Nat.mod_eq_of_lt (by omega)
    have hdiv : (i - 1) / ((n + 1) / 2) = 0 := Nat.div_eq_of_lt (by omega)
    simp only [show i - 1 ≠ 0 by omega, show i - 1 ≠ 1 * ((n + 1) / 2) + 1 by omega, hmod, hdiv,
      ↓reduceIte]
    omega

/-- **Corollary 4 (repaired)**:
For every `n ≥ 2`, the 1-indexed start point of the final timestep `T₁ = (n + 3) / 2` of
`TG(pathWord n)` is `2 * n - 1` when `n` is even and `2 * n` when `n` is odd. -/
theorem last_timesteps_repaired {n : ℕ} (hn : 2 ≤ n) :
    startPoint1 (pathWord n) ((n + 3) / 2) (by omega) (by
        rw [← lifetime_wordTemporalGraph, (path_timesteps_repaired hn).1]) =
      if n % 2 = 0 then 2 * n - 1 else 2 * n := by
  by_cases h2 : n = 2
  · subst h2
    have hfac2 : timestepFactors (pathWord 2) = [[0, 1], [0, 1]] := by
      rw [← wordPow_one (pathWord 2), timestepFactors_pathWord_two_pow le_rfl]; rfl
    rw [startPoint1_eq, hfac2]
    rfl
  · have hn3 : 3 ≤ n := by omega
    rw [startPoint1_eq, ← wordPow_one (pathWord n),
      prefixLengths_pathFactor hn3 le_rfl ((n + 3) / 2 - 1) (by omega)]
    unfold pathFactorStart
    have ht_eq : (n + 3) / 2 - 1 = (n + 1) / 2 := by omega
    have hmod : ((n + 3) / 2 - 1) % ((n + 1) / 2) = 0 := by rw [ht_eq]; exact Nat.mod_self _
    have hdiv : ((n + 3) / 2 - 1) / ((n + 1) / 2) = 1 := by
      rw [ht_eq]; exact Nat.div_self (by omega)
    simp only [show (n + 3) / 2 - 1 ≠ 0 by omega,
      show (n + 3) / 2 - 1 ≠ 1 * ((n + 1) / 2) + 1 by omega, hmod, hdiv, ↓reduceIte]
    split_ifs <;> omega

/-- **Lemma 9 (repaired)**:
For every `n ≥ 3` and `k ≥ 1`, `TG((pathWord n)^k)` has exact lifetime
`T_k = k * ((n + 3) / 2 - 1) + 1`, and for every copy `j < k` and 1-indexed interior offset
`i ∈ [2, (n + 3) / 2 - 1]`, the 1-indexed start point of timestep `T_j + i - 1`
(`j * ((n + 3) / 2 - 1) + i`) is `2 * j * n + 4 * i - 5`. -/
theorem path_timesteps_general_repaired {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    (wordTemporalGraph (wordPow (pathWord n) k)).lifetime = k * ((n + 3) / 2 - 1) + 1 ∧
    ∀ (j i : ℕ) (hj : j < k) (hi_lo : 2 ≤ i) (hi_hi : i ≤ (n + 3) / 2 - 1),
      startPoint1 (wordPow (pathWord n) k) (j * ((n + 3) / 2 - 1) + i) (by omega) (by
          rw [timestepFactors_pathWord_pow hn hk]
          simp only [List.length_map, List.length_finRange]
          have hp : (n + 3) / 2 - 1 = (n + 1) / 2 := by omega
          rw [hp]
          have hmul : (j + 1) * ((n + 1) / 2) ≤ k * ((n + 1) / 2) := Nat.mul_le_mul_right _ hj
          rw [Nat.succ_mul] at hmul
          omega) =
        2 * j * n + 4 * i - 5 := by
  have hp : (n + 3) / 2 - 1 = (n + 1) / 2 := by omega
  refine ⟨?_, ?_⟩
  · rw [lifetime_wordTemporalGraph, timestepFactors_pathWord_pow hn hk]
    simp [hp]
  · intro j i hj hi_lo hi_hi
    have hidx_le : j * ((n + 1) / 2) + i ≤ k * ((n + 1) / 2) + 1 := by
      have hmul : (j + 1) * ((n + 1) / 2) ≤ k * ((n + 1) / 2) := Nat.mul_le_mul_right _ hj
      rw [Nat.succ_mul] at hmul; omega
    have h := startPoint1_pathWord_pow hn hk (i := j * ((n + 1) / 2) + i) (by omega) hidx_le
    simp only [hp]
    rw [h]
    unfold pathFactorStart
    have hsub : j * ((n + 1) / 2) + i - 1 = j * ((n + 1) / 2) + (i - 1) := by omega
    rw [hsub]
    have hmod : (j * ((n + 1) / 2) + (i - 1)) % ((n + 1) / 2) = i - 1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hdiv : (j * ((n + 1) / 2) + (i - 1)) / ((n + 1) / 2) = j := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hne0 : j * ((n + 1) / 2) + (i - 1) ≠ 0 := by omega
    have hne_end : j * ((n + 1) / 2) + (i - 1) ≠ k * ((n + 1) / 2) + 1 := by omega
    simp only [hne0, hne_end, hmod, hdiv, show i - 1 ≠ 0 by omega, ↓reduceIte]
    omega

end PathTimesteps

end Papers.arxiv_2502_07496
