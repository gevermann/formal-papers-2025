module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwei Zhang, Jiayu Shen, Niraj Kumar,
   Marco Pistoia, "New Improvements in Solving Large LABS Instances Using Massively
   Parallelizable Memetic Tabu Search", arXiv:2504.00987, https://arxiv.org/abs/2504.00987.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00987.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Incremental `tableC`/`vectorC` Data Structures, Compact Storage, and Memetic Tabu Search

This module formalizes Sections 3 and 4 (`sec:methodology`, `sec:gpu-parallelism`,
`main.tex:179-331`, Table `combinedTable`, and Algorithms 1–4) of `arXiv:2504.00987`.

## Main definitions

* `Papers.«arxiv-2504.00987».TriIndex`: upper-left triangular index set $(k, i)$ with
  $1 \le k$ and $i + k < N$ for `tableC(S)` (`combinedTable`, `main.tex:238-252`).
* `tableC`, `vectorC`, `energyFromVectorC`: the incremental energy evaluation tables of
  Section 3.3 (`main.tex:234-252`).
* `flipDelta`, `flipVectorC`, `flipEnergyFromTable`, `updateTableC`: $O(N)$ single-bit-flip
  neighborhood evaluation and incremental table updates.
* `TabuState`, `TabuInvariant`, `tabuStep`, `tabuSearch`: deterministic step-indexed model of
  Tabu Search (`alg:ts`, `alg:tsgpu`).
* `MemeticGPUState`, `MemeticGPUInvariant`, `memeticGPUBlockStep`: block-parallel GPU Memetic
  Tabu Search with Global Termination Flag (`GLF`, `algo:memetabuGPU`).

## Main results

* `vectorC_eq_aperiodicAutocorr`, `energyFromVectorC_eq_sidelobeEnergy`: exact agreement of
  `tableC`/`vectorC` with `aperiodicAutocorr` and `sidelobeEnergy`.
* `updateTableC_eq_tableC_flipBit`, `flipVectorC_eq_vectorC_flipBit`,
  `flipEnergyFromTable_eq_sidelobeEnergy_flipBit`: exact $O(N)$ incremental evaluation and update
  correctness (`main.tex:235-236`).
* `card_affected_triIndex`: flipping any spin coordinate $j \in \mathrm{Fin}\, N$ modifies
  exact $N - 1$ entries of `tableC` (`main.tex:236`).
* `card_triIndex`, `packed_binary_tables_fit_5kb`: exact $\binom{N}{2}$ entry count for
  upper-left triangular `tableC`, 8-fold bit-vector compression, and packed binary storage bound
  for $K = 100$ and $N \le 187$ (`main.tex:329-330`).
* `tabuStep_preserves_invariant`, `tabuSearch_sound`,
  `threadParallel_min_energy_eq_sequential`, `memeticGPUBlockStep_preserves_invariant`,
  `glf_sound`: algorithmic safety, monotonicity, thread-parallel equivalence, and early
  termination soundness for Algorithms 1–4.
-/

public section

namespace Papers.arxiv_2504_00987

/-! ### 1. Upper-Left Triangular `tableC` and `vectorC` (Section 3.3, Table `combinedTable`) -/

/-- Valid entry index $(k, i)$ of the upper-left triangular matrix `tableC(S)`, representing the
pair $(s_i, s_{i+k})$ with lag $k \ge 1$ and $i + k < N$ (`combinedTable`, `main.tex:238-252`). -/
@[ext]
structure TriIndex (n : ℕ) where
  /-- Autocorrelation lag $k \ge 1$. -/
  lag : ℕ
  /-- Starting coordinate $i$ ($0$-indexed). -/
  pos : ℕ
  /-- Lag is strictly positive. -/
  lag_pos : 1 ≤ lag
  /-- Upper index $i + k$ stays within length $n$. -/
  bound : pos + lag < n
deriving DecidableEq

/-- The starting coordinate `t.pos` of any triangular entry is strictly less than `n`. -/
theorem TriIndex.pos_lt {n : ℕ} (t : TriIndex n) : t.pos < n := by
  have := t.bound
  omega

/-- The lag `t.lag` of any triangular entry is strictly less than `n`. -/
theorem TriIndex.lag_lt {n : ℕ} (t : TriIndex n) : t.lag < n := by
  have := t.bound
  omega

/-- Canonical equivalence between `TriIndex n` and strictly ordered pairs in `Fin n`. -/
def triIndexEquivOrderedPair (n : ℕ) :
    TriIndex n ≃ {p : Fin n × Fin n // p.1.1 < p.2.1} where
  toFun t := ⟨(⟨t.pos, t.pos_lt⟩, ⟨t.pos + t.lag, t.bound⟩), by have := t.lag_pos; dsimp; omega⟩
  invFun p :=
    ⟨p.1.2.1 - p.1.1.1, p.1.1.1, by have := p.2; omega, by have := p.2; have := p.1.2.2; omega⟩
  left_inv t := by
    ext
    · dsimp; omega
    · rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> dsimp
    have := p.2; omega

/-- Finite enumeration of `TriIndex n`. -/
instance instFintypeTriIndex (n : ℕ) : Fintype (TriIndex n) :=
  Fintype.ofEquiv {p : Fin n × Fin n // p.1.1 < p.2.1} (triIndexEquivOrderedPair n).symm

/-- The upper-left triangular matrix `tableC` has exactly $\binom{N}{2}$ entries
(Section 4.2, `main.tex:330`). -/
theorem card_triIndex (n : ℕ) : Fintype.card (TriIndex n) = n.choose 2 := by
  let e : TriIndex n ≃ Σ k : Finset.Ico 1 n, Fin (n - k.1) :=
    { toFun := fun t ↦
        ⟨⟨t.lag, Finset.mem_Ico.mpr ⟨t.lag_pos, t.lag_lt⟩⟩,
          ⟨t.pos, by have := t.bound; dsimp; omega⟩⟩
      invFun := fun s ↦
        ⟨s.1.1, s.2.1, (Finset.mem_Ico.mp s.1.2).1, by
          have hk := (Finset.mem_Ico.mp s.1.2).2
          have hi := s.2.2
          omega⟩
      left_inv := fun t ↦ by ext <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨⟨k, hk⟩, ⟨i, hi⟩⟩
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin, Finset.univ_eq_attach]
  rw [Finset.sum_attach (Finset.Ico 1 n) (fun k ↦ n - k)]
  exact sum_sub_eq_choose_two n

/-- The binary upper-left triangular matrix `tableC(S)` with entry $T_{k,i} = s_i s_{i+k}$
(`combinedTable`, `main.tex:238-252`). -/
def tableC {n : ℕ} (x : Fin n → ℤ) (t : TriIndex n) : ℤ :=
  x ⟨t.pos, t.pos_lt⟩ * x ⟨t.pos + t.lag, t.bound⟩

/-- Every entry of `tableC(S)` is binary ($\pm 1$) whenever $S$ is binary. -/
theorem tableC_isBinary {n : ℕ} {x : Fin n → ℤ} (hx : IsBinarySeq x) (t : TriIndex n) :
    tableC x t = 1 ∨ tableC x t = -1 := by
  rcases CodingTheory.isBinarySeq_iff.mp hx ⟨t.pos, t.pos_lt⟩ with h1 | h1 <;>
    rcases CodingTheory.isBinarySeq_iff.mp hx ⟨t.pos + t.lag, t.bound⟩ with h2 | h2 <;>
    simp [tableC, h1, h2]

/-- The autocorrelation vector `vectorC(S)` storing row sums of `tableC(S)` for lags
$k = 1, \dots, N - 1$ (`combinedTable`, `main.tex:238-252`). -/
def vectorC {n : ℕ} (x : Fin n → ℤ) (k : Fin (n - 1)) : ℤ :=
  ∑ i : Fin (n - (k.1 + 1)), tableC x ⟨k.1 + 1, i.1, by omega, by omega⟩

/-- Every entry $k$ ($0$-indexed lag $k + 1$) of `vectorC(S)` equals the aperiodic autocorrelation
$C_{k+1}(S)$ (`main.tex:238-252`). -/
theorem vectorC_eq_aperiodicAutocorr {n : ℕ} (x : Fin n → ℤ) (k : Fin (n - 1)) :
    vectorC x k = aperiodicAutocorr x (k.1 + 1) := by
  dsimp only [vectorC, tableC]
  rw [aperiodicAutocorr_apply]

/-- Energy computed from `vectorC` in $O(N)$ arithmetic operations:
$\sum_{k=1}^{N-1} (\texttt{vectorC}[k])^2$. -/
def energyFromVectorC {n : ℕ} (v : Fin (n - 1) → ℤ) : ℤ :=
  ∑ k : Fin (n - 1), v k ^ 2

/-- `energyFromVectorC (vectorC S)` recovers the exact LABS sidelobe energy $E_N(S)$. -/
theorem energyFromVectorC_eq_sidelobeEnergy {n : ℕ} (x : Fin n → ℤ) :
    energyFromVectorC (vectorC x) = sidelobeEnergy x := by
  dsimp only [energyFromVectorC]
  rw [sidelobeEnergy_eq_sum]
  refine Finset.sum_bij (fun k _ ↦ k.1 + 1) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro k₁ _ k₂ _ h
    exact Fin.ext (by omega)
  · intro u hu
    have hu' := Finset.mem_Ico.mp hu
    exact ⟨⟨u - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro k _
    rw [vectorC_eq_aperiodicAutocorr]

/-! ### 2. $O(N)$ Single-Bit Flip Delta Evaluation & Incremental Updates (Section 3.3) -/

/-- Exact change contribution $\Delta_{k, j}$ to lag $k + 1$ when flipping spin $j$: the sum of
the (at most two) `tableC` entries in row $k + 1$ incident to coordinate $j$. -/
def flipDelta {n : ℕ} (T : TriIndex n → ℤ) (j : Fin n) (k : Fin (n - 1)) : ℤ :=
  (if h₁ : j.1 + (k.1 + 1) < n then T ⟨k.1 + 1, j.1, by omega, h₁⟩ else 0) +
  (if h₂ : k.1 + 1 ≤ j.1 then T ⟨k.1 + 1, j.1 - (k.1 + 1), by omega, by omega⟩ else 0)

/-- Updated autocorrelation vector after flipping spin $j$, computed in $O(N)$ operations from
`(tableC, vectorC)` (`main.tex:235-236`). -/
def flipVectorC {n : ℕ} (T : TriIndex n → ℤ) (v : Fin (n - 1) → ℤ) (j : Fin n)
    (k : Fin (n - 1)) : ℤ :=
  v k - 2 * flipDelta T j k

/-- Neighborhood energy $E_N(\mathrm{flip}(S, j))$ evaluated in $O(N)$ operations from
`(tableC, vectorC)` (`main.tex:235-236`). -/
def flipEnergyFromTable {n : ℕ} (T : TriIndex n → ℤ) (v : Fin (n - 1) → ℤ) (j : Fin n) : ℤ :=
  energyFromVectorC (flipVectorC T v j)

/-- Incremental update of `tableC` after flipping spin $j$: negates precisely the entries incident
to coordinate $j$ (`main.tex:236`). -/
def updateTableC {n : ℕ} (T : TriIndex n → ℤ) (j : Fin n) (t : TriIndex n) : ℤ :=
  if t.pos = j.1 ∨ t.pos + t.lag = j.1 then -T t else T t

/-- `updateTableC (tableC S) j` equals `tableC (flipBit S j)` (`main.tex:236`). -/
theorem updateTableC_eq_tableC_flipBit {n : ℕ} (x : Fin n → ℤ) (j : Fin n) :
    updateTableC (tableC x) j = tableC (flipBit x j) := by
  ext t
  have hlag := t.lag_pos
  dsimp only [updateTableC, tableC]
  by_cases h1 : t.pos = j.1
  · have h2 : t.pos + t.lag ≠ j.1 := by omega
    have hf1 : (⟨t.pos, t.pos_lt⟩ : Fin n) = j := Fin.ext h1
    have hf2 : (⟨t.pos + t.lag, t.bound⟩ : Fin n) ≠ j := fun h ↦ h2 (congrArg Fin.val h)
    have hor : t.pos = j.1 ∨ t.pos + t.lag = j.1 := Or.inl h1
    simp only [hor, ↓reduceIte]
    rw [hf1, flipBit_apply_self, flipBit_apply_ne _ hf2]
    ring
  · by_cases h2 : t.pos + t.lag = j.1
    · have hf1 : (⟨t.pos, t.pos_lt⟩ : Fin n) ≠ j := fun h ↦ h1 (congrArg Fin.val h)
      have hf2 : (⟨t.pos + t.lag, t.bound⟩ : Fin n) = j := Fin.ext h2
      have hor : t.pos = j.1 ∨ t.pos + t.lag = j.1 := Or.inr h2
      simp only [hor, ↓reduceIte]
      rw [hf2, flipBit_apply_ne _ hf1, flipBit_apply_self]
      ring
    · have hf1 : (⟨t.pos, t.pos_lt⟩ : Fin n) ≠ j := fun h ↦ h1 (congrArg Fin.val h)
      have hf2 : (⟨t.pos + t.lag, t.bound⟩ : Fin n) ≠ j := fun h ↦ h2 (congrArg Fin.val h)
      have hnor : ¬(t.pos = j.1 ∨ t.pos + t.lag = j.1) := not_or.mpr ⟨h1, h2⟩
      simp only [hnor, ↓reduceIte]
      rw [flipBit_apply_ne _ hf1, flipBit_apply_ne _ hf2]

/-- `flipVectorC (tableC S) (vectorC S) j` equals `vectorC (flipBit S j)` (`main.tex:235-236`). -/
theorem flipVectorC_eq_vectorC_flipBit {n : ℕ} (x : Fin n → ℤ) (j : Fin n) :
    flipVectorC (tableC x) (vectorC x) j = vectorC (flipBit x j) := by
  ext k
  dsimp only [flipVectorC, vectorC]
  rw [← updateTableC_eq_tableC_flipBit]
  have hdiff :
      ∑ i : Fin (n - (k.1 + 1)),
          (tableC x ⟨k.1 + 1, i.1, by omega, by omega⟩ -
            updateTableC (tableC x) j ⟨k.1 + 1, i.1, by omega, by omega⟩) =
        2 * flipDelta (tableC x) j k := by
    let g : Fin (n - (k.1 + 1)) → ℤ := fun i ↦
      (if i.1 = j.1 then 2 * tableC x ⟨k.1 + 1, i.1, by omega, by omega⟩ else 0) +
      (if i.1 + (k.1 + 1) = j.1 then 2 * tableC x ⟨k.1 + 1, i.1, by omega, by omega⟩ else 0)
    have hpt :
        ∀ i : Fin (n - (k.1 + 1)),
          tableC x ⟨k.1 + 1, i.1, by omega, by omega⟩ -
            updateTableC (tableC x) j ⟨k.1 + 1, i.1, by omega, by omega⟩ = g i := by
      intro i
      dsimp only [updateTableC, g]
      split_ifs <;> first | (exfalso; omega) | ring
    rw [Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_add_distrib]
    have hsum1 :
        ∑ i : Fin (n - (k.1 + 1)),
            (if i.1 = j.1 then 2 * tableC x ⟨k.1 + 1, i.1, by omega, by omega⟩ else 0) =
          if h₁ : j.1 + (k.1 + 1) < n then
            2 * tableC x ⟨k.1 + 1, j.1, by omega, h₁⟩
          else 0 := by
      by_cases h₁ : j.1 + (k.1 + 1) < n
      · simp only [h₁, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨j.1, by omega⟩]
        · simp
        · intro i _ hne
          have hv : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
          simp [hv]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [h₁, ↓reduceDIte]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hv : i.1 ≠ j.1 := by omega
        simp [hv]
    have hsum2 :
        ∑ i : Fin (n - (k.1 + 1)),
            (if i.1 + (k.1 + 1) = j.1 then
              2 * tableC x ⟨k.1 + 1, i.1, by omega, by omega⟩
            else 0) =
          if h₂ : k.1 + 1 ≤ j.1 then
            2 * tableC x ⟨k.1 + 1, j.1 - (k.1 + 1), by omega, by omega⟩
          else 0 := by
      by_cases h₂ : k.1 + 1 ≤ j.1
      · simp only [h₂, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨j.1 - (k.1 + 1), by omega⟩]
        · have heq : j.1 - (k.1 + 1) + (k.1 + 1) = j.1 := by omega
          simp [heq]
        · intro i _ hne
          have hv : i.1 + (k.1 + 1) ≠ j.1 := fun h ↦ hne (Fin.ext (by dsimp; omega))
          simp [hv]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [h₂, ↓reduceDIte]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hv : i.1 + (k.1 + 1) ≠ j.1 := by omega
        simp [hv]
    rw [hsum1, hsum2, flipDelta]
    split_ifs <;> ring
  rw [Finset.sum_sub_distrib] at hdiff
  linarith

/-- Evaluating the energy of single-bit-flip neighbor $\mathrm{flip}(S, j)$ via
`flipEnergyFromTable` in $O(N)$ operations matches the true LABS energy
$E_N(\mathrm{flip}(S, j))$ (`main.tex:235-236`). -/
theorem flipEnergyFromTable_eq_sidelobeEnergy_flipBit {n : ℕ} (x : Fin n → ℤ) (j : Fin n) :
    flipEnergyFromTable (tableC x) (vectorC x) j = sidelobeEnergy (flipBit x j) := by
  rw [flipEnergyFromTable, flipVectorC_eq_vectorC_flipBit, energyFromVectorC_eq_sidelobeEnergy]

/-- Flipping any spin coordinate $j \in \mathrm{Fin}\, N$ changes **exact** $N - 1$ entries of the
upper-left triangular matrix `tableC` (one column and one anti-diagonal, establishing linear
$O(N)$ update work; `main.tex:236`). -/
theorem card_affected_triIndex {n : ℕ} (j : Fin n) :
    (Finset.univ.filter (fun t : TriIndex n ↦ t.pos = j.1 ∨ t.pos + t.lag = j.1)).card =
      n - 1 := by
  let S := Finset.univ.filter (fun t : TriIndex n ↦ t.pos = j.1 ∨ t.pos + t.lag = j.1)
  let other : Finset (Fin n) := Finset.univ.erase j
  have hcard : S.card = other.card := by
    refine Finset.card_bij
      (fun t _ ↦
        if t.pos = j.1 then ⟨t.pos + t.lag, t.bound⟩ else ⟨t.pos, t.pos_lt⟩) ?_ ?_ ?_
    · intro t _
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      by_cases h1 : t.pos = j.1
      · simp only [h1, ↓reduceIte]
        intro heq
        have hv : j.1 + t.lag = j.1 := by
          simpa [h1] using congrArg Fin.val heq
        have := t.lag_pos
        omega
      · simp only [h1, ↓reduceIte]
        intro heq
        exact h1 (congrArg Fin.val heq)
    · intro t₁ ht₁ t₂ ht₂ heq
      have hmem1 := (Finset.mem_filter.mp ht₁).2
      have hmem2 := (Finset.mem_filter.mp ht₂).2
      by_cases h1 : t₁.pos = j.1 <;> by_cases h2 : t₂.pos = j.1
      · simp only [h1, h2, ↓reduceIte] at heq
        have hv : t₁.pos + t₁.lag = t₂.pos + t₂.lag := by
          simpa [h1, h2] using congrArg Fin.val heq
        ext <;> omega
      · simp only [h1, h2, ↓reduceIte] at heq
        have hv : t₁.pos + t₁.lag = t₂.pos := by
          simpa [h1] using congrArg Fin.val heq
        have h2' : t₂.pos + t₂.lag = j.1 := hmem2.resolve_left h2
        have := t₁.lag_pos; have := t₂.lag_pos
        omega
      · simp only [h1, h2, ↓reduceIte] at heq
        have hv : t₁.pos = t₂.pos + t₂.lag := by
          simpa [h2] using congrArg Fin.val heq
        have h1' : t₁.pos + t₁.lag = j.1 := hmem1.resolve_left h1
        have := t₁.lag_pos; have := t₂.lag_pos
        omega
      · simp only [h1, h2, ↓reduceIte] at heq
        have hv : t₁.pos = t₂.pos := by
          simpa using congrArg Fin.val heq
        have h1' : t₁.pos + t₁.lag = j.1 := hmem1.resolve_left h1
        have h2' : t₂.pos + t₂.lag = j.1 := hmem2.resolve_left h2
        ext <;> omega
    · intro r hr
      have hne : r ≠ j := (Finset.mem_erase.mp hr).1
      have hval : r.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
      by_cases hlt : j.1 < r.1
      · refine ⟨⟨r.1 - j.1, j.1, by omega, by omega⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
        · simp only [↓reduceIte]
          exact Fin.ext (by dsimp; omega)
      · refine ⟨⟨j.1 - r.1, r.1, by omega, by omega⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by dsimp; omega)⟩
        · simp only [hval, ↓reduceIte]
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]

/-! ### 3. Compact Bit-Vector & Triangular Storage Bounds (Section 4.2, `main.tex:329-330`) -/

/-- Exact total binary bits needed to store a population of $K$ binary sequences of length $N$ and
the upper-left triangular matrix `tableC` of size $\binom{N}{2}$ (`main.tex:329-330`). -/
def packedBinaryTableBits (K N : ℕ) : ℕ :=
  K * N + N.choose 2

/-- Bit-vector packing saves an exact factor of $8$ in bits relative to 1-byte-per-entry binary
storage (`main.tex:329`). -/
theorem bitVector_eightfold_reduction (K N : ℕ) :
    8 * packedBinaryTableBits K N = K * (8 * N) + 8 * N.choose 2 := by
  dsimp only [packedBinaryTableBits]
  ring

/-- Storing only the upper-left triangle of `tableC` saves exact $\binom{N}{2}$ bits compared to
a full $N \times (N - 1)$ binary matrix (`main.tex:330`). -/
theorem triangular_tableC_saves_choose_two (N : ℕ) :
    N * (N - 1) = Fintype.card (TriIndex N) + N.choose 2 := by
  rw [card_triIndex, ← two_mul, Nat.choose_two_right, Nat.mul_div_cancel']
  exact Nat.even_mul_pred_self N |>.two_dvd

/-- For population size $K = 100$ and every problem size $N \le 187$, the bit-packed binary
structures `population` and upper-left triangular `tableC` occupy at most $4512$ bytes
(well within the $5\text{ KB} = 5120\text{ byte}$ per-block shared-memory budget on Nvidia A100;
`main.tex:330`). -/
theorem packed_binary_tables_fit_5kb {N : ℕ} (hN : N ≤ 187) :
    (packedBinaryTableBits 100 N + 7) / 8 ≤ 4512 ∧ 4512 ≤ 5 * 1024 := by
  have hch : N.choose 2 ≤ Nat.choose 187 2 := Nat.choose_le_choose 2 hN
  have hbits : packedBinaryTableBits 100 N ≤ packedBinaryTableBits 100 187 := by
    dsimp only [packedBinaryTableBits]
    omega
  have h187 : (packedBinaryTableBits 100 187 + 7) / 8 = 4512 := by
    rw [packedBinaryTableBits, Nat.choose_two_right]
  constructor <;> omega

/-! ### 4. Tabu Search & Parallel GPU Memetic Tabu Invariants (Algorithms 1–4) -/

/-- State of Tabu Search (`alg:ts`, `alg:tsgpu`, `main.tex:213-230, 305-323`) maintaining the
current pivot sequence, best sequence found, tabu expiration table, and cached
`tableC`/`vectorC`. -/
@[ext]
structure TabuState (n : ℕ) where
  /-- Current pivot sequence. -/
  pivot : Fin n → ℤ
  /-- Lowest-energy sequence visited so far (`bestSeqTS`). -/
  bestSeq : Fin n → ℤ
  /-- Tabu list mapping each coordinate to its unlock iteration. -/
  tabuList : Fin n → ℕ
  /-- Cached upper-left triangular table `tableC(pivot)`. -/
  tbl : TriIndex n → ℤ
  /-- Cached autocorrelation vector `vectorC(pivot)`. -/
  vec : Fin (n - 1) → ℤ

/-- Representation and optimality invariant for `TabuState` (`alg:ts`). -/
def TabuInvariant {n : ℕ} (st : TabuState n) : Prop :=
  IsBinarySeq st.pivot ∧
    IsBinarySeq st.bestSeq ∧
    st.tbl = tableC st.pivot ∧
    st.vec = vectorC st.pivot ∧
    sidelobeEnergy st.bestSeq ≤ sidelobeEnergy st.pivot

/-- Initial Tabu Search state starting from sequence `seq` (`alg:ts`, lines 1–2). -/
def initTabuState {n : ℕ} (seq : Fin n → ℤ) : TabuState n where
  pivot := seq
  bestSeq := seq
  tabuList := fun _ ↦ 0
  tbl := tableC seq
  vec := vectorC seq

/-- Initializing Tabu Search from any binary sequence satisfies `TabuInvariant`. -/
theorem initTabuState_invariant {n : ℕ} {seq : Fin n → ℤ} (hseq : IsBinarySeq seq) :
    TabuInvariant (initTabuState seq) :=
  ⟨hseq, hseq, rfl, rfl, le_rfl⟩

/-- Coordinates admissible (non-tabu) at iteration `t`: $\{i \mid \texttt{tabuList}[i] < t\}$
(`alg:ts`, line 4). -/
def admissibleMoves {n : ℕ} (tabuList : Fin n → ℕ) (t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ tabuList i < t)

/-- Specification that coordinate `i` is a greedy admissible move minimizing the $O(N)$
table-based neighborhood energy over all non-tabu coordinates at iteration `t`
(`alg:ts`, lines 4–5). -/
def IsGreedyAdmissibleMove {n : ℕ} (st : TabuState n) (t : ℕ) (i : Fin n) : Prop :=
  i ∈ admissibleMoves st.tabuList t ∧
    ∀ j ∈ admissibleMoves st.tabuList t,
      flipEnergyFromTable st.tbl st.vec i ≤ flipEnergyFromTable st.tbl st.vec j

/-- Under `TabuInvariant`, a greedy move selected using `tableC`/`vectorC` minimizes the true LABS
energy `sidelobeEnergy (flipBit pivot j)` over all non-tabu coordinates (`alg:ts`, lines 4–5). -/
theorem isGreedyAdmissibleMove_iff_true_energy {n : ℕ} {st : TabuState n}
    (hinv : TabuInvariant st) (t : ℕ) (i : Fin n) :
    IsGreedyAdmissibleMove st t i ↔
      i ∈ admissibleMoves st.tabuList t ∧
        ∀ j ∈ admissibleMoves st.tabuList t,
          sidelobeEnergy (flipBit st.pivot i) ≤ sidelobeEnergy (flipBit st.pivot j) := by
  rcases hinv with ⟨_, _, htbl, hvec, _⟩
  simp only [IsGreedyAdmissibleMove, htbl, hvec, flipEnergyFromTable_eq_sidelobeEnergy_flipBit]

/-- One iteration of Tabu Search (`alg:ts`, lines 6–9): flips `pivot` at `i`, updates `tabuList[i]`
to `t + tenure`, incrementally updates `tableC` and `vectorC`, and updates `bestSeqTS` if the new
pivot strictly improves its energy. -/
def tabuStep {n : ℕ} (st : TabuState n) (t : ℕ) (i : Fin n) (tenure : ℕ) : TabuState n :=
  let nextPivot := flipBit st.pivot i
  let nextTbl := updateTableC st.tbl i
  let nextVec := flipVectorC st.tbl st.vec i
  let nextBest :=
    if energyFromVectorC nextVec < sidelobeEnergy st.bestSeq then nextPivot else st.bestSeq
  { pivot := nextPivot
    bestSeq := nextBest
    tabuList := Function.update st.tabuList i (t + tenure)
    tbl := nextTbl
    vec := nextVec }

/-- Each Tabu Search iteration preserves `TabuInvariant` (including exact `tableC`/`vectorC`
synchronization and binary validity). -/
theorem tabuStep_preserves_invariant {n : ℕ} {st : TabuState n}
    (hinv : TabuInvariant st) (t : ℕ) (i : Fin n) (tenure : ℕ) :
    TabuInvariant (tabuStep st t i tenure) := by
  rcases hinv with ⟨hpiv, hbest, htbl, hvec, _⟩
  have hnext_bin : IsBinarySeq (flipBit st.pivot i) := isBinarySeq_flipBit hpiv i
  have hnext_tbl : updateTableC st.tbl i = tableC (flipBit st.pivot i) := by
    rw [htbl, updateTableC_eq_tableC_flipBit]
  have hnext_vec : flipVectorC st.tbl st.vec i = vectorC (flipBit st.pivot i) := by
    rw [htbl, hvec, flipVectorC_eq_vectorC_flipBit]
  have hnext_E : energyFromVectorC (flipVectorC st.tbl st.vec i) =
      sidelobeEnergy (flipBit st.pivot i) := by
    rw [hnext_vec, energyFromVectorC_eq_sidelobeEnergy]
  refine ⟨hnext_bin, ?_, hnext_tbl, hnext_vec, ?_⟩
  · dsimp only [tabuStep]
    split_ifs
    · exact hnext_bin
    · exact hbest
  · dsimp only [tabuStep]
    rw [hnext_E]
    split_ifs with hlt
    · exact le_rfl
    · omega

/-- The energy of `bestSeqTS` is monotonically non-increasing across Tabu Search steps. -/
theorem tabuStep_best_energy_le {n : ℕ} {st : TabuState n} (hinv : TabuInvariant st)
    (t : ℕ) (i : Fin n) (tenure : ℕ) :
    sidelobeEnergy (tabuStep st t i tenure).bestSeq ≤ sidelobeEnergy st.bestSeq := by
  rcases hinv with ⟨_, _, htbl, hvec, _⟩
  have hnext_E : energyFromVectorC (flipVectorC st.tbl st.vec i) =
      sidelobeEnergy (flipBit st.pivot i) := by
    rw [htbl, hvec, flipVectorC_eq_vectorC_flipBit, energyFromVectorC_eq_sidelobeEnergy]
  dsimp only [tabuStep]
  rw [hnext_E]
  split_ifs with hlt
  · exact le_of_lt hlt
  · exact le_rfl

/-- Iterated Tabu Search (`alg:ts`, lines 3–10) given a schedule of `(move, tenure)` pairs for
iterations $t = 1, \dots, \texttt{maxIter}$. -/
def tabuSearch {n : ℕ} (init : Fin n → ℤ) (schedule : List (Fin n × ℕ)) : TabuState n :=
  (schedule.zipIdx 1).foldl (fun st p ↦ tabuStep st p.2 p.1.1 p.1.2) (initTabuState init)

/-- Iterated Tabu Search preserves `TabuInvariant` and guarantees that the returned sequence
`bestSeqTS` is binary and has energy no worse than the input sequence `init` (`alg:ts`). -/
theorem tabuSearch_sound {n : ℕ} {init : Fin n → ℤ} (hinit : IsBinarySeq init)
    (schedule : List (Fin n × ℕ)) :
    TabuInvariant (tabuSearch init schedule) ∧
      sidelobeEnergy (tabuSearch init schedule).bestSeq ≤ sidelobeEnergy init := by
  have hfold :
      ∀ (l : List ((Fin n × ℕ) × ℕ)) (st : TabuState n),
        TabuInvariant st →
        TabuInvariant (l.foldl (fun s p ↦ tabuStep s p.2 p.1.1 p.1.2) st) ∧
          sidelobeEnergy (l.foldl (fun s p ↦ tabuStep s p.2 p.1.1 p.1.2) st).bestSeq ≤
            sidelobeEnergy st.bestSeq := by
    intro l
    induction l with
    | nil =>
      intro st hst
      exact ⟨hst, le_rfl⟩
    | cons hd tl ih =>
      intro st hst
      have h1 := tabuStep_preserves_invariant hst hd.2 hd.1.1 hd.1.2
      have h2 := tabuStep_best_energy_le hst hd.2 hd.1.1 hd.1.2
      rcases ih (tabuStep st hd.2 hd.1.1 hd.1.2) h1 with ⟨htl_inv, htl_le⟩
      exact ⟨htl_inv, le_trans htl_le h2⟩
  exact hfold (schedule.zipIdx 1) (initTabuState init) (initTabuState_invariant hinit)

/-- Thread-level parallelism equivalence (`alg:ts` vs `alg:tsgpu`, `main.tex:299-323`):
partitioning the $N$ neighborhood coordinates across $P$ GPU threads
(`shard : Fin P → Finset (Fin n)` covering `Finset.univ`) and reducing per-thread minimum
admissible energies yields the exact same global minimum neighborhood energy as sequential
evaluation. -/
theorem threadParallel_min_energy_eq_sequential {n P : ℕ} (T : TriIndex n → ℤ)
    (v : Fin (n - 1) → ℤ) (tabuList : Fin n → ℕ) (t : ℕ)
    (shard : Fin P → Finset (Fin n)) (hcover : ∀ i : Fin n, ∃ p : Fin P, i ∈ shard p)
    (iBest : Fin n) (hiBest : iBest ∈ admissibleMoves tabuList t)
    (hmin : ∀ j ∈ admissibleMoves tabuList t,
      flipEnergyFromTable T v iBest ≤ flipEnergyFromTable T v j)
    (threadBest : Fin P → Option (Fin n))
    (hthread : ∀ p : Fin P,
      match threadBest p with
      | none => ∀ j ∈ shard p, j ∉ admissibleMoves tabuList t
      | some j =>
          j ∈ shard p ∧ j ∈ admissibleMoves tabuList t ∧
            ∀ k ∈ shard p, k ∈ admissibleMoves tabuList t →
              flipEnergyFromTable T v j ≤ flipEnergyFromTable T v k) :
    ∃ p : Fin P, ∃ j : Fin n, threadBest p = some j ∧
      flipEnergyFromTable T v j = flipEnergyFromTable T v iBest ∧
      ∀ p' : Fin P, ∀ j' : Fin n, threadBest p' = some j' →
        flipEnergyFromTable T v j ≤ flipEnergyFromTable T v j' := by
  obtain ⟨p, hp⟩ := hcover iBest
  have htp := hthread p
  cases hopt : threadBest p with
  | none =>
    rw [hopt] at htp
    exact absurd hiBest (htp iBest hp)
  | some j =>
    rw [hopt] at htp
    rcases htp with ⟨_, hj_adm, hj_min⟩
    have hle1 : flipEnergyFromTable T v j ≤ flipEnergyFromTable T v iBest :=
      hj_min iBest hp hiBest
    have hle2 : flipEnergyFromTable T v iBest ≤ flipEnergyFromTable T v j :=
      hmin j hj_adm
    have heq : flipEnergyFromTable T v j = flipEnergyFromTable T v iBest := le_antisymm hle1 hle2
    refine ⟨p, j, hopt, heq, fun p' j' hp' ↦ ?_⟩
    have htp' := hthread p'
    rw [hp'] at htp'
    rw [heq]
    exact hmin j' htp'.2.1

/-- State of block-parallel GPU Memetic Tabu Search (`algo:memetabuGPU`, `main.tex:276-298`) with
$B$ GPU thread blocks, population size $K$ per block, target energy `targetE`, and shared Global
Termination Flag `glf`. -/
@[ext]
structure MemeticGPUState (n K B : ℕ) where
  /-- Per-block population of $K$ candidate sequences. -/
  population : Fin B → Fin K → Fin n → ℤ
  /-- Per-block lowest-energy sequence seen (`bestSeq`). -/
  bestSeq : Fin B → Fin n → ℤ
  /-- Target energy threshold (`targetE`). -/
  targetE : ℤ
  /-- Global Termination Flag (`GLF`) in GPU global memory. -/
  glf : Bool

/-- Soundness invariant for `MemeticGPUState`: all population and best sequences are binary,
and whenever `glf = true`, some block holds a witness with energy $\le \texttt{targetE}$. -/
def MemeticGPUInvariant {n K B : ℕ} (st : MemeticGPUState n K B) : Prop :=
  (∀ b i, IsBinarySeq (st.population b i)) ∧
    (∀ b, IsBinarySeq (st.bestSeq b)) ∧
    (st.glf = true → ∃ b : Fin B, sidelobeEnergy (st.bestSeq b) ≤ st.targetE)

/-- One block-level Memetic Tabu iteration on block `b` (`algo:memetabuGPU`, lines 12–15):
takes a binary child sequence (after combine/mutate + `Tabu-Search`), updates block `b`'s `bestSeq`
if improved, replaces population slot `slot`, and sets `GLF := true` if `E(child) ≤ targetE`. -/
def memeticGPUBlockStep {n K B : ℕ} (st : MemeticGPUState n K B) (b : Fin B) (slot : Fin K)
    (child : Fin n → ℤ) : MemeticGPUState n K B where
  population := Function.update st.population b (Function.update (st.population b) slot child)
  bestSeq := Function.update st.bestSeq b
    (if sidelobeEnergy child < sidelobeEnergy (st.bestSeq b) then child else st.bestSeq b)
  targetE := st.targetE
  glf := st.glf || decide (sidelobeEnergy child ≤ st.targetE)

/-- A block-level Memetic Tabu update preserves `MemeticGPUInvariant` and monotonically lowers (or
preserves) every block's best energy (`algo:memetabuGPU`). -/
theorem memeticGPUBlockStep_preserves_invariant {n K B : ℕ} {st : MemeticGPUState n K B}
    (hinv : MemeticGPUInvariant st) (b : Fin B) (slot : Fin K) {child : Fin n → ℤ}
    (hchild : IsBinarySeq child) :
    MemeticGPUInvariant (memeticGPUBlockStep st b slot child) ∧
      ∀ b' : Fin B,
        sidelobeEnergy ((memeticGPUBlockStep st b slot child).bestSeq b') ≤
          sidelobeEnergy (st.bestSeq b') := by
  rcases hinv with ⟨hpop, hbest, hglf⟩
  have hbest_mono : ∀ b' : Fin B,
      sidelobeEnergy ((memeticGPUBlockStep st b slot child).bestSeq b') ≤
        sidelobeEnergy (st.bestSeq b') := by
    intro b'
    dsimp only [memeticGPUBlockStep]
    by_cases hbb : b' = b
    · subst hbb
      simp only [Function.update_self]
      split_ifs with hlt
      · exact le_of_lt hlt
      · exact le_rfl
    · simp only [Function.update_of_ne hbb]
      exact le_rfl
  refine ⟨⟨?_, ?_, ?_⟩, hbest_mono⟩
  · intro b' i
    dsimp only [memeticGPUBlockStep]
    by_cases hbb : b' = b
    · subst hbb
      rw [Function.update_self]
      by_cases hi : i = slot
      · subst hi
        rw [Function.update_self]
        exact hchild
      · rw [Function.update_of_ne hi]
        exact hpop b' i
    · rw [Function.update_of_ne hbb]
      exact hpop b' i
  · intro b'
    dsimp only [memeticGPUBlockStep]
    by_cases hbb : b' = b
    · subst hbb
      rw [Function.update_self]
      split_ifs
      · exact hchild
      · exact hbest b'
    · rw [Function.update_of_ne hbb]
      exact hbest b'
  · intro hglf'
    dsimp only [memeticGPUBlockStep] at hglf'
    rcases Bool.or_eq_true_iff.mp hglf' with hprev | hnew
    · obtain ⟨b₀, hb₀⟩ := hglf hprev
      exact ⟨b₀, le_trans (hbest_mono b₀) hb₀⟩
    · have hle : sidelobeEnergy child ≤ st.targetE := of_decide_eq_true hnew
      refine ⟨b, ?_⟩
      dsimp only [memeticGPUBlockStep]
      simp only [Function.update_self]
      split_ifs with hlt
      · exact hle
      · omega

/-- Early-termination soundness of the Global Termination Flag (`GLF`, `algo:memetabuGPU`, lines
15–16): whenever `GLF = true` under `MemeticGPUInvariant`, some thread block holds a certified
binary sequence achieving energy $\le \texttt{targetE}$. -/
theorem glf_sound {n K B : ℕ} {st : MemeticGPUState n K B} (hinv : MemeticGPUInvariant st)
    (hglf : st.glf = true) :
    ∃ b : Fin B, IsBinarySeq (st.bestSeq b) ∧ sidelobeEnergy (st.bestSeq b) ≤ st.targetE := by
  obtain ⟨b, hb⟩ := hinv.2.2 hglf
  exact ⟨b, hinv.2.1 b, hb⟩

/-! ### 5. Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-degenerate witness showing `TabuInvariant` and `IsGreedyAdmissibleMove` are jointly
inhabited on the length-$5$ Barker sequence (`N = 5`, energy $2$). -/
theorem tabuInvariant_barkerFive_witness :
    let st := initTabuState CodingTheory.barkerFiveSeq
    TabuInvariant st ∧
      ∃ i : Fin 5, IsGreedyAdmissibleMove st 1 i := by
  refine ⟨initTabuState_invariant CodingTheory.isBinarySeq_barkerFiveSeq, ?_⟩
  have hne : (admissibleMoves (initTabuState CodingTheory.barkerFiveSeq).tabuList 1).Nonempty := by
    refine ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image
    (admissibleMoves (initTabuState CodingTheory.barkerFiveSeq).tabuList 1)
    (fun j ↦ flipEnergyFromTable (initTabuState CodingTheory.barkerFiveSeq).tbl
      (initTabuState CodingTheory.barkerFiveSeq).vec j) hne
  exact ⟨i, hi, hmin⟩

/-- Non-degenerate witness showing `MemeticGPUInvariant` is inhabited with `glf = true` on a
multi-block GPU configuration (`N = 5`, `K = 4`, `B = 2`, `targetE = 2`). -/
theorem memeticGPUInvariant_barkerFive_witness :
    ∃ st : MemeticGPUState 5 4 2, MemeticGPUInvariant st ∧ st.glf = true := by
  let st0 : MemeticGPUState 5 4 2 :=
    { population := fun _ _ ↦ CodingTheory.barkerFiveSeq
      bestSeq := fun _ ↦ CodingTheory.barkerFiveSeq
      targetE := 2
      glf := false }
  have h0 : MemeticGPUInvariant st0 :=
    ⟨fun _ _ ↦ CodingTheory.isBinarySeq_barkerFiveSeq,
      fun _ ↦ CodingTheory.isBinarySeq_barkerFiveSeq,
      fun h ↦ Bool.noConfusion h⟩
  have h1 := (memeticGPUBlockStep_preserves_invariant h0 ⟨0, by omega⟩ ⟨0, by omega⟩
    CodingTheory.isBinarySeq_barkerFiveSeq).1
  refine ⟨memeticGPUBlockStep st0 ⟨0, by omega⟩ ⟨0, by omega⟩ CodingTheory.barkerFiveSeq, h1, ?_⟩
  simp [memeticGPUBlockStep, st0, sidelobeEnergy_barkerFiveSeq]

end Papers.arxiv_2504_00987
