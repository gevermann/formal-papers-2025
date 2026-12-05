module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeganeh Alimohammadi, Kiana Asgari,
   "Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation",
   arXiv:2507.08108, https://arxiv.org/abs/2507.08108. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation
Authors: Yeganeh Alimohammadi, Kiana Asgari
Source: arXiv:2507.08108 (v1), https://arxiv.org/abs/2507.08108
Copyright: Copyright © 2025 Yeganeh Alimohammadi, Kiana Asgari
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
Disclaimer of warranties: Provided as-is without warranties (see CC BY 4.0 Section 5).
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source.
Non-endorsement notice: Neither the authors nor the licensor endorse this adaptation.
-/

public import «Papers».arxiv_2507_08108.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Permutation Slice Decompositions and Transposition Mappings (`arXiv:2507.08108v1`)

This module formalizes the combinatorial slice decompositions and the two rounds of transposition
mappings used to compare adjacent marginal probabilities $P_n(i, j+1)$ and $P_n(i, j)$ in the
$L_\alpha$-Mallows ranking model under standard Lean axioms:

1. **Permutation slice sets, weights, and marginal symmetries**: `permSlice` ($S^{(i, j)}$),
   `permPairSlice` ($S^{(i, j)}_{(l, m)}$), `permUpperSlice` ($S^{(i, j)}_{(j^+, j+1)}$),
   `permLowerSlice` ($S^{(i, j)}_{(j^-, j+1)}$), and `setMallowsWeight`, expressing
   `mallowsMarginal` and adjacent marginal ratios via slice weights together with inverse
   symmetry `mallowsMarginal_comm` and reversal invariance `mallowsMarginal_rev`.
2. **First round of transposition mappings**: involution bijection `firstRoundMap` swapping indices
   `i` and `l`, establishing slice weight-ratio bounds between $S^{(i, j+1)}_{(l, j)}$ and
   $S^{(i, j)}_{(l, j+1)}$ (`setMallowsWeight_permPairSlice_le_firstRound_gt`,
   `setMallowsWeight_permPairSlice_le_firstRound_gt'`,
   `setMallowsWeight_permPairSlice_le_firstRound_le`).
3. **Second round of pigeonhole mappings**: earliest below-$j$ witness `earliestBelowIdx` above $j$
   guaranteed by pigeonhole (`belowAfterFinset_nonempty`), injective mapping `secondRoundMap` into
   `permUpperSlice` (`injOn_secondRoundMap`), distance-drop lower bound
   `mallowsDist_sub_secondRoundMap_ge`, exact $L_1$ distance identity
   `mallowsDist_one_sub_secondRoundMap_eq`, and upper slice-ratio bound
   `setMallowsWeight_permPairSlice_le_secondRound`.

## Main declarations

* `Papers.«arxiv-2507.08108».permSlice`,
  `Papers.«arxiv-2507.08108».permPairSlice`,
  `Papers.«arxiv-2507.08108».permUpperSlice`,
  `Papers.«arxiv-2507.08108».permLowerSlice`,
  `Papers.«arxiv-2507.08108».setMallowsWeight`,
  `Papers.«arxiv-2507.08108».mallowsMarginal_comm`,
  `Papers.«arxiv-2507.08108».mallowsMarginal_rev`.
* `Papers.«arxiv-2507.08108».firstRoundMap`,
  `Papers.«arxiv-2507.08108».bijOn_firstRoundMap`,
  `Papers.«arxiv-2507.08108».setMallowsWeight_permPairSlice_le_firstRound_gt`,
  `Papers.«arxiv-2507.08108».setMallowsWeight_permPairSlice_le_firstRound_le`.
* `Papers.«arxiv-2507.08108».belowAfterFinset`,
  `Papers.«arxiv-2507.08108».earliestBelowIdx`,
  `Papers.«arxiv-2507.08108».secondRoundMap`,
  `Papers.«arxiv-2507.08108».injOn_secondRoundMap`,
  `Papers.«arxiv-2507.08108».setMallowsWeight_permPairSlice_le_secondRound`.

## Source correspondence

Corresponds to `arXiv:2507.08108v1`:

* `text/appendix.tex` (`\label{proof: marginal}`, lines 786–832): slice sets $S^{(i, j)}$,
  $S^{(i, j)}_{(l, m)}$, $S^{(i, j)}_{(j^+, j+1)}$, and slice weight sums $w(S)$.
* `text/appendix.tex` (`\label{prop:first-mapping}`, lines 833–921): first round of transposition
  mappings $\varphi_l$.
* `text/appendix.tex` (`\label{prop:second-mapping}`, lines 1024–1090): second round of pigeonhole
  mappings $\rho_l$ via $\eta_\pi$.

## Formalization notes

None in this module (note that in `\label{prop:first-mapping}` for $l > j$, the printed exponent
$(j + 1 - l)^\alpha - (j - l)^\alpha$ represents $|j - l|^\alpha - |j + 1 - l|^\alpha =
(l - j)^\alpha - (l - 1 - j)^\alpha$ as written in the proof on line 918; and in
`\label{prop:second-mapping}`, the printed statement exponent $-(j - l)^\alpha$ represents
$-(j + 1 - l)^\alpha$ as written in the proof on lines 1066 and 1086).
-/

@[expose] public section

namespace Papers.arxiv_2507_08108

open scoped BigOperators
open Finset

/-! ### 1. Permutation Slice Sets, Weights, and Marginal Symmetries -/

/-- Slice set $S^{(i, j)} = \{\pi \in S_n \mid \pi(i) = j\}$. -/
def permSlice (n : ℕ) (i j : Fin n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π ↦ π i = j

/-- Definitional unfolding of `permSlice`. -/
theorem permSlice_def (n : ℕ) (i j : Fin n) :
    permSlice n i j = Finset.univ.filter fun π ↦ π i = j :=
  rfl

@[simp, grind =]
theorem mem_permSlice {n : ℕ} {i j : Fin n} {π : Equiv.Perm (Fin n)} :
    π ∈ permSlice n i j ↔ π i = j := by
  simp [permSlice_def]

/-- Every slice `permSlice n i j` is nonempty, witnessed by `Equiv.swap i j`. -/
theorem permSlice_nonempty (n : ℕ) (i j : Fin n) : (permSlice n i j).Nonempty :=
  ⟨Equiv.swap i j, by simp⟩

/-- Pair slice $S^{(i, j)}_{(l, m)} = \{\pi \in S_n \mid \pi(i) = j \wedge \pi(l) = m\}$. -/
def permPairSlice (n : ℕ) (i j l m : Fin n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π ↦ π i = j ∧ π l = m

/-- Definitional unfolding of `permPairSlice`. -/
theorem permPairSlice_def (n : ℕ) (i j l m : Fin n) :
    permPairSlice n i j l m = Finset.univ.filter fun π ↦ π i = j ∧ π l = m :=
  rfl

@[simp, grind =]
theorem mem_permPairSlice {n : ℕ} {i j l m : Fin n} {π : Equiv.Perm (Fin n)} :
    π ∈ permPairSlice n i j l m ↔ π i = j ∧ π l = m := by
  simp [permPairSlice_def]

/-- When $j \ne m$, the diagonal pair slice `permPairSlice n i j i m` is empty. -/
theorem permPairSlice_self_eq_empty {n : ℕ} (i : Fin n) {j m : Fin n} (hjm : j ≠ m) :
    permPairSlice n i j i m = ∅ := by
  ext π
  simp only [mem_permPairSlice, Finset.notMem_empty, iff_false, not_and]
  intro h1 h2
  exact hjm (h1.symm.trans h2)

/-- Upper slice $S^{(i, j)}_{(j^+, j_1)} = \{\pi \in S_n \mid \pi(i) = j \wedge
\exists l > j,\, \pi(l) = j_1\}$. -/
def permUpperSlice (n : ℕ) (i j j1 : Fin n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π ↦ π i = j ∧ ∃ l : Fin n, j < l ∧ π l = j1

/-- Definitional unfolding of `permUpperSlice`. -/
theorem permUpperSlice_def (n : ℕ) (i j j1 : Fin n) :
    permUpperSlice n i j j1 =
      Finset.univ.filter fun π ↦ π i = j ∧ ∃ l : Fin n, j < l ∧ π l = j1 :=
  rfl

@[simp, grind =]
theorem mem_permUpperSlice {n : ℕ} {i j j1 : Fin n} {π : Equiv.Perm (Fin n)} :
    π ∈ permUpperSlice n i j j1 ↔ π i = j ∧ ∃ l : Fin n, j < l ∧ π l = j1 := by
  simp [permUpperSlice_def]

/-- Lower slice $S^{(i, j)}_{(j^-, j_1)} = \{\pi \in S_n \mid \pi(i) = j \wedge
\exists l \le j,\, \pi(l) = j_1\}$. -/
def permLowerSlice (n : ℕ) (i j j1 : Fin n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π ↦ π i = j ∧ ∃ l : Fin n, l ≤ j ∧ π l = j1

/-- Definitional unfolding of `permLowerSlice`. -/
theorem permLowerSlice_def (n : ℕ) (i j j1 : Fin n) :
    permLowerSlice n i j j1 =
      Finset.univ.filter fun π ↦ π i = j ∧ ∃ l : Fin n, l ≤ j ∧ π l = j1 :=
  rfl

@[simp, grind =]
theorem mem_permLowerSlice {n : ℕ} {i j j1 : Fin n} {π : Equiv.Perm (Fin n)} :
    π ∈ permLowerSlice n i j j1 ↔ π i = j ∧ ∃ l : Fin n, l ≤ j ∧ π l = j1 := by
  simp [permLowerSlice_def]

/-- Total unnormalized Mallows weight $w(S) = \sum_{\pi \in S} w(\pi)$ of a permutation subset. -/
noncomputable def setMallowsWeight (n : ℕ) (α β : ℝ) (S : Finset (Equiv.Perm (Fin n))) : ℝ :=
  ∑ π ∈ S, mallowsWeight α β π 1

/-- Definitional unfolding of `setMallowsWeight`. -/
theorem setMallowsWeight_def (n : ℕ) (α β : ℝ) (S : Finset (Equiv.Perm (Fin n))) :
    setMallowsWeight n α β S = ∑ π ∈ S, mallowsWeight α β π 1 :=
  rfl

/-- Nonnegativity of `setMallowsWeight`. -/
theorem setMallowsWeight_nonneg (n : ℕ) (α β : ℝ) (S : Finset (Equiv.Perm (Fin n))) :
    0 ≤ setMallowsWeight n α β S :=
  Finset.sum_nonneg fun π _ ↦ mallowsWeight_nonneg α β π 1

/-- Strict positivity of `setMallowsWeight` on any nonempty slice. -/
theorem setMallowsWeight_pos_of_nonempty {n : ℕ} (α β : ℝ) {S : Finset (Equiv.Perm (Fin n))}
    (hS : S.Nonempty) : 0 < setMallowsWeight n α β S :=
  Finset.sum_pos (fun π _ ↦ mallowsWeight_pos α β π 1) hS

/-- Expression of `mallowsMarginal` as slice weight divided by the partition function. -/
theorem mallowsMarginal_eq_setMallowsWeight_div (n : ℕ) (α β : ℝ) (i j : Fin n) :
    mallowsMarginal n α β i j =
      setMallowsWeight n α β (permSlice n i j) / mallowsPartition n α β 1 := by
  rw [mallowsMarginal_def, setMallowsWeight_def, permSlice_def, Finset.sum_div, Finset.sum_filter]

/-- Ratio of marginal probabilities cancels the partition function `mallowsPartition`. -/
theorem mallowsMarginal_div_eq_setMallowsWeight_div (n : ℕ) (α β : ℝ) (i j₁ j₂ : Fin n) :
    mallowsMarginal n α β i j₁ / mallowsMarginal n α β i j₂ =
      setMallowsWeight n α β (permSlice n i j₁) / setMallowsWeight n α β (permSlice n i j₂) := by
  rw [mallowsMarginal_eq_setMallowsWeight_div, mallowsMarginal_eq_setMallowsWeight_div,
    div_div_div_cancel_right₀ (mallowsPartition_ne_zero n α β 1)]

/-- Every marginal probability is at most $1$. -/
theorem mallowsMarginal_le_one (n : ℕ) (α β : ℝ) (i j : Fin n) :
    mallowsMarginal n α β i j ≤ 1 := by
  rw [mallowsMarginal_eq_setMallowsWeight_div, div_le_one (mallowsPartition_pos n α β 1),
    setMallowsWeight_def, mallowsPartition_def]
  exact Finset.sum_le_univ_sum_of_nonneg fun π ↦ mallowsWeight_nonneg α β π 1

/-- Inverse-permutation symmetry $P_n(i, j) = P_n(j, i)$ of identity-centered marginals. -/
theorem mallowsMarginal_comm (n : ℕ) (α β : ℝ) (i j : Fin n) :
    mallowsMarginal n α β i j = mallowsMarginal n α β j i := by
  rw [mallowsMarginal_def, mallowsMarginal_def]
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) fun π ↦
    if π j = i then mallowsWeight α β π 1 / mallowsPartition n α β 1 else 0]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hev : π⁻¹ j = i ↔ π i = j :=
    ⟨fun h ↦ by rw [← h, Equiv.Perm.inv_def, π.apply_symm_apply],
      fun h ↦ by rw [← h, Equiv.Perm.inv_def, π.symm_apply_apply]⟩
  simp only [Equiv.inv_apply, mallowsWeight_inv_one, hev]

/-- Order-reversal invariance $P_n(\mathrm{rev}\, i, \mathrm{rev}\, j) = P_n(i, j)$. -/
theorem mallowsMarginal_rev (n : ℕ) (α β : ℝ) (i j : Fin n) :
    mallowsMarginal n α β (Fin.rev i) (Fin.rev j) = mallowsMarginal n α β i j := by
  rw [mallowsMarginal_symm n α β i j, mallowsMarginal_comm]

private lemma pairwiseDisjoint_permPairSlice {n : ℕ} (S : Set (Fin n)) (i j m : Fin n) :
    S.PairwiseDisjoint (fun l ↦ permPairSlice n i j l m) := fun _ _ _ _ hne ↦
  Finset.disjoint_left.mpr fun π h₁ h₂ ↦
    hne (π.injective ((mem_permPairSlice.mp h₁).2.trans (mem_permPairSlice.mp h₂).2.symm))

/-- Decomposition of `permSlice` weight by the preimage position `l` of `m`. -/
theorem setMallowsWeight_permSlice_eq_sum_pairSlice {n : ℕ} (α β : ℝ) (i j m : Fin n) :
    setMallowsWeight n α β (permSlice n i j) =
      ∑ l : Fin n, setMallowsWeight n α β (permPairSlice n i j l m) := by
  simp only [setMallowsWeight_def]
  have hbi : permSlice n i j = Finset.univ.biUnion fun l ↦ permPairSlice n i j l m := by
    ext π
    simp only [mem_permSlice, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_permPairSlice]
    exact ⟨fun h ↦ ⟨π⁻¹ m, h, by rw [Equiv.Perm.inv_def, π.apply_symm_apply]⟩,
      fun ⟨_, h, _⟩ ↦ h⟩
  rw [hbi, Finset.sum_biUnion (pairwiseDisjoint_permPairSlice _ i j m)]

/-- Decomposition of `permUpperSlice` weight over $l > j$. -/
theorem setMallowsWeight_permUpperSlice_eq_sum {n : ℕ} (α β : ℝ) (i j j1 : Fin n) :
    setMallowsWeight n α β (permUpperSlice n i j j1) =
      ∑ l ∈ Finset.univ.filter (j < ·), setMallowsWeight n α β (permPairSlice n i j l j1) := by
  simp only [setMallowsWeight_def]
  have hbi : permUpperSlice n i j j1 =
      (Finset.univ.filter (j < ·)).biUnion fun l ↦ permPairSlice n i j l j1 := by
    ext π
    simp only [mem_permUpperSlice, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_permPairSlice]
    exact ⟨fun ⟨h1, l, hl, h2⟩ ↦ ⟨l, hl, h1, h2⟩, fun ⟨l, hl, h1, h2⟩ ↦ ⟨h1, l, hl, h2⟩⟩
  rw [hbi, Finset.sum_biUnion (pairwiseDisjoint_permPairSlice _ i j j1)]

/-- Decomposition of `permLowerSlice` weight over $l \le j$. -/
theorem setMallowsWeight_permLowerSlice_eq_sum {n : ℕ} (α β : ℝ) (i j j1 : Fin n) :
    setMallowsWeight n α β (permLowerSlice n i j j1) =
      ∑ l ∈ Finset.univ.filter (· ≤ j), setMallowsWeight n α β (permPairSlice n i j l j1) := by
  simp only [setMallowsWeight_def]
  have hbi : permLowerSlice n i j j1 =
      (Finset.univ.filter (· ≤ j)).biUnion fun l ↦ permPairSlice n i j l j1 := by
    ext π
    simp only [mem_permLowerSlice, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_permPairSlice]
    exact ⟨fun ⟨h1, l, hl, h2⟩ ↦ ⟨l, hl, h1, h2⟩, fun ⟨l, hl, h1, h2⟩ ↦ ⟨h1, l, hl, h2⟩⟩
  rw [hbi, Finset.sum_biUnion (pairwiseDisjoint_permPairSlice _ i j j1)]

/-! ### 2. First Round of Transposition Mappings -/

private lemma rpow_shift_mono {α x y h : ℝ} (hα : 1 ≤ α) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hh : 0 ≤ h) : (x + h) ^ α - x ^ α ≤ (y + h) ^ α - y ^ α := by
  by_cases hs : y - x + h = 0
  · have hh0 : h = 0 := by linarith
    simp [hh0]
  · have hs_pos : 0 < y - x + h := lt_of_le_of_ne (by linarith) (Ne.symm hs)
    let u := (y - x) / (y - x + h)
    let v := h / (y - x + h)
    have hu : 0 ≤ u := div_nonneg (by linarith) hs_pos.le
    have hv : 0 ≤ v := div_nonneg hh hs_pos.le
    have huv : u + v = 1 := by
      dsimp [u, v]
      rw [← add_div, div_self hs_pos.ne']
    have hconv := convexOn_rpow hα
    have hx_mem : x ∈ Set.Ici (0 : ℝ) := hx
    have hyh_mem : y + h ∈ Set.Ici (0 : ℝ) := show 0 ≤ y + h by linarith
    have hi1 := hconv.2 hx_mem hyh_mem hu hv huv
    have hi2 := hconv.2 hx_mem hyh_mem hv hu (by linarith)
    simp only [smul_eq_mul] at hi1 hi2
    have hc1 : u * x + v * (y + h) = x + h := by
      dsimp [u, v]
      field_simp [hs_pos.ne']
      ring
    have hc2 : v * x + u * (y + h) = y := by
      dsimp [u, v]
      field_simp [hs_pos.ne']
      ring
    rw [hc1] at hi1
    rw [hc2] at hi2
    have hsum := add_le_add hi1 hi2
    have hrhs : u * x ^ α + v * (y + h) ^ α + (v * x ^ α + u * (y + h) ^ α) =
        (u + v) * x ^ α + (u + v) * (y + h) ^ α := by ring
    rw [hrhs, huv, one_mul, one_mul] at hsum
    linarith

private lemma coordAbsDiff_eq_sub_of_le {n : ℕ} {a b : Fin n} (hab : a ≤ b) :
    coordAbsDiff b a = (b.val : ℝ) - (a.val : ℝ) := by
  rw [coordAbsDiff_def, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hab))]

private lemma mallowsDist_mul_swap_sub {n : ℕ} (α : ℝ) {u v : Fin n} (huv : u ≠ v)
    (π : Equiv.Perm (Fin n)) :
    mallowsDist α π 1 - mallowsDist α (π * Equiv.swap u v) 1 =
      mallowsCoordDist α (π u) u + mallowsCoordDist α (π v) v -
        mallowsCoordDist α (π v) u - mallowsCoordDist α (π u) v := by
  rw [mallowsDist_def, mallowsDist_def]
  have h1 : ∀ S : Finset (Fin n), ∀ f : Fin n → ℝ, u ∈ S → v ∈ S.erase u →
      ∑ m ∈ S, f m = f u + f v + ∑ m ∈ (S.erase u).erase v, f m := by
    intro S f hu hv
    rw [← Finset.add_sum_erase S f hu, ← Finset.add_sum_erase (S.erase u) f hv, add_assoc]
  have hu : u ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ u
  have hv : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
    Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  rw [h1 Finset.univ _ hu hv, h1 Finset.univ _ hu hv]
  have hrest : ∑ m ∈ (Finset.univ.erase u).erase v,
        mallowsCoordDist α ((π * Equiv.swap u v) m) ((1 : Equiv.Perm (Fin n)) m) =
      ∑ m ∈ (Finset.univ.erase u).erase v,
        mallowsCoordDist α (π m) ((1 : Equiv.Perm (Fin n)) m) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmv : m ≠ v := (Finset.mem_erase.mp hm).1
    have hmu : m ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hmu hmv]
  rw [hrest]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.Perm.one_apply]
  ring

/-- First-round transposition mapping $\varphi_l(\pi) = \pi \cdot (i \; l)$, swapping the images
of `i` and `l`. -/
def firstRoundMap {n : ℕ} (i l : Fin n) (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  π * Equiv.swap i l

/-- Definitional unfolding of `firstRoundMap`. -/
theorem firstRoundMap_def {n : ℕ} (i l : Fin n) (π : Equiv.Perm (Fin n)) :
    firstRoundMap i l π = π * Equiv.swap i l :=
  rfl

@[simp]
theorem firstRoundMap_firstRoundMap {n : ℕ} (i l : Fin n) (π : Equiv.Perm (Fin n)) :
    firstRoundMap i l (firstRoundMap i l π) = π := by
  simp [firstRoundMap_def, mul_assoc]

/-- `firstRoundMap i l` maps `permPairSlice n i j1 l j` bijectively onto
`permPairSlice n i j l j1`. -/
theorem bijOn_firstRoundMap {n : ℕ} (i j j1 l : Fin n) :
    Set.BijOn (firstRoundMap i l)
      (permPairSlice n i j1 l j : Set (Equiv.Perm (Fin n)))
      (permPairSlice n i j l j1 : Set (Equiv.Perm (Fin n))) := by
  refine ⟨fun π hπ ↦ ?_, fun π₁ _ π₂ _ h ↦ ?_, fun π' hπ' ↦ ?_⟩
  · rw [Finset.mem_coe, mem_permPairSlice] at hπ ⊢
    simp [firstRoundMap_def, Equiv.Perm.mul_apply, hπ.1, hπ.2]
  · simpa using congrArg (firstRoundMap i l) h
  · refine ⟨firstRoundMap i l π', ?_, firstRoundMap_firstRoundMap i l π'⟩
    rw [Finset.mem_coe, mem_permPairSlice] at hπ' ⊢
    simp [firstRoundMap_def, Equiv.Perm.mul_apply, hπ'.1, hπ'.2]

private lemma sum_permPairSlice_firstRoundMap {n : ℕ} (α β : ℝ) (i j j1 l : Fin n) :
    ∑ π' ∈ permPairSlice n i j l j1, mallowsWeight α β π' 1 =
      ∑ π ∈ permPairSlice n i j1 l j, mallowsWeight α β (firstRoundMap i l π) 1 :=
  (Finset.sum_nbij' (firstRoundMap i l) (firstRoundMap i l)
    (fun _ hπ ↦ (bijOn_firstRoundMap i j j1 l).1 hπ)
    (fun _ hπ' ↦ (bijOn_firstRoundMap i j1 j l).1 hπ')
    (fun π _ ↦ firstRoundMap_firstRoundMap i l π)
    (fun π' _ ↦ firstRoundMap_firstRoundMap i l π')
    (fun _ _ ↦ rfl)).symm

/-- First-round slice weight bound when $l > j$: for $\alpha \ge 1, \beta > 0, i \le j$,
$j_1 = j + 1$, and $k \le j - i$, swapping `i` and `l` contracts the slice weight by at least
$\exp(-\beta((k+1)^\alpha - k^\alpha)) \exp(-\beta((l - j)^\alpha - (l - 1 - j)^\alpha))$. -/
theorem setMallowsWeight_permPairSlice_le_firstRound_gt {n : ℕ} {α β : ℝ} (hα : 1 ≤ α)
    (hβ : 0 < β) {i j j1 l : Fin n} (hij : i ≤ j) (hj1 : j1.val = j.val + 1) (hl : j < l)
    {k : ℕ} (hk : k ≤ j.val - i.val) :
    setMallowsWeight n α β (permPairSlice n i j1 l j) ≤
      Real.exp (-β * (((k : ℝ) + 1) ^ α - (k : ℝ) ^ α)) *
        Real.exp (-β * (((l.val - j.val : ℕ) : ℝ) ^ α - ((l.val - 1 - j.val : ℕ) : ℝ) ^ α)) *
        setMallowsWeight n α β (permPairSlice n i j l j1) := by
  have hli : l ≠ i := (lt_of_le_of_lt hij hl).ne'
  rw [setMallowsWeight_def, setMallowsWeight_def, sum_permPairSlice_firstRoundMap, Finset.mul_sum]
  refine Finset.sum_le_sum fun π hπ ↦ ?_
  obtain ⟨hπi, hπl⟩ := mem_permPairSlice.mp hπ
  rw [← Real.exp_add, mallowsWeight_def, mallowsWeight_def, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hdiff := mallowsDist_mul_swap_sub α hli.symm π
  rw [hπi, hπl, ← firstRoundMap_def] at hdiff
  have hij_sub : coordAbsDiff j i = ((j.val - i.val : ℕ) : ℝ) := by
    rw [coordAbsDiff_eq_sub_of_le hij, Nat.cast_sub hij]
  have hij1_sub : coordAbsDiff j1 i = ((j.val - i.val : ℕ) : ℝ) + 1 := by
    have hij1_le : i ≤ j1 := le_trans hij (by rw [Fin.le_def]; omega)
    rw [coordAbsDiff_eq_sub_of_le hij1_le,
      show (j1.val : ℝ) = (j.val : ℝ) + 1 by exact_mod_cast hj1, Nat.cast_sub hij]
    ring
  have hjl_sub : coordAbsDiff j l = ((l.val - j.val : ℕ) : ℝ) := by
    rw [coordAbsDiff_comm, coordAbsDiff_eq_sub_of_le hl.le, Nat.cast_sub hl.le]
  have hj1l_sub : coordAbsDiff j1 l = ((l.val - 1 - j.val : ℕ) : ℝ) := by
    have hj1l : j1 ≤ l := by rw [Fin.le_def]; omega
    have hnat : l.val - j1.val = l.val - 1 - j.val := by omega
    rw [coordAbsDiff_comm, coordAbsDiff_eq_sub_of_le hj1l, ← Nat.cast_sub hj1l, hnat]
  have hk_mono : ((k : ℝ) + 1) ^ α - (k : ℝ) ^ α ≤
      (((j.val - i.val : ℕ) : ℝ) + 1) ^ α - ((j.val - i.val : ℕ) : ℝ) ^ α :=
    rpow_shift_mono hα (Nat.cast_nonneg k) (by exact_mod_cast hk) zero_le_one
  simp only [mallowsCoordDist_def, hij_sub, hij1_sub, hjl_sub, hj1l_sub] at hdiff
  nlinarith

/-- Simplified first-round slice weight bound when $l > j$, dropping the contractive second
exponential factor. -/
theorem setMallowsWeight_permPairSlice_le_firstRound_gt' {n : ℕ} {α β : ℝ} (hα : 1 ≤ α)
    (hβ : 0 < β) {i j j1 l : Fin n} (hij : i ≤ j) (hj1 : j1.val = j.val + 1) (hl : j < l)
    {k : ℕ} (hk : k ≤ j.val - i.val) :
    setMallowsWeight n α β (permPairSlice n i j1 l j) ≤
      Real.exp (-β * (((k : ℝ) + 1) ^ α - (k : ℝ) ^ α)) *
        setMallowsWeight n α β (permPairSlice n i j l j1) := by
  refine (setMallowsWeight_permPairSlice_le_firstRound_gt hα hβ hij hj1 hl hk).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  have hsub_le : l.val - 1 - j.val ≤ l.val - j.val := by omega
  have hle : ((l.val - 1 - j.val : ℕ) : ℝ) ^ α ≤ ((l.val - j.val : ℕ) : ℝ) ^ α :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hsub_le) (by linarith)
  have hexp :
      Real.exp (-β * (((l.val - j.val : ℕ) : ℝ) ^ α - ((l.val - 1 - j.val : ℕ) : ℝ) ^ α)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  exact mul_le_of_le_one_left (setMallowsWeight_nonneg n α β _) hexp

/-- First-round slice weight bound when $l \le j$ and $l \ne i$: for $\alpha \ge 1, \beta > 0$,
$i \le j$, $j_1 = j + 1$, and $k \le j - i$, swapping `i` and `l` bounds the slice weight ratio by
$\exp(-\beta((k+1)^\alpha - k^\alpha)) \exp(\beta((j + 1 - l)^\alpha - (j - l)^\alpha))$. -/
theorem setMallowsWeight_permPairSlice_le_firstRound_le {n : ℕ} {α β : ℝ} (hα : 1 ≤ α)
    (hβ : 0 < β) {i j j1 l : Fin n} (hij : i ≤ j) (hj1 : j1.val = j.val + 1) (hl : l ≤ j)
    (hli : l ≠ i) {k : ℕ} (hk : k ≤ j.val - i.val) :
    setMallowsWeight n α β (permPairSlice n i j1 l j) ≤
      Real.exp (-β * (((k : ℝ) + 1) ^ α - (k : ℝ) ^ α)) *
        Real.exp (β * (((j.val + 1 - l.val : ℕ) : ℝ) ^ α - ((j.val - l.val : ℕ) : ℝ) ^ α)) *
        setMallowsWeight n α β (permPairSlice n i j l j1) := by
  rw [setMallowsWeight_def, setMallowsWeight_def, sum_permPairSlice_firstRoundMap, Finset.mul_sum]
  refine Finset.sum_le_sum fun π hπ ↦ ?_
  obtain ⟨hπi, hπl⟩ := mem_permPairSlice.mp hπ
  rw [← Real.exp_add, mallowsWeight_def, mallowsWeight_def, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hdiff := mallowsDist_mul_swap_sub α hli.symm π
  rw [hπi, hπl, ← firstRoundMap_def] at hdiff
  have hij_sub : coordAbsDiff j i = ((j.val - i.val : ℕ) : ℝ) := by
    rw [coordAbsDiff_eq_sub_of_le hij, Nat.cast_sub hij]
  have hij1_sub : coordAbsDiff j1 i = ((j.val - i.val : ℕ) : ℝ) + 1 := by
    have hij1_le : i ≤ j1 := le_trans hij (by rw [Fin.le_def]; omega)
    rw [coordAbsDiff_eq_sub_of_le hij1_le,
      show (j1.val : ℝ) = (j.val : ℝ) + 1 by exact_mod_cast hj1, Nat.cast_sub hij]
    ring
  have hjl_sub : coordAbsDiff j l = ((j.val - l.val : ℕ) : ℝ) := by
    rw [coordAbsDiff_eq_sub_of_le hl, Nat.cast_sub hl]
  have hj1l_sub : coordAbsDiff j1 l = ((j.val + 1 - l.val : ℕ) : ℝ) := by
    have hlj1 : l ≤ j1 := le_trans hl (by rw [Fin.le_def]; omega)
    rw [coordAbsDiff_eq_sub_of_le hlj1, ← Nat.cast_sub hlj1, hj1]
  have hk_mono : ((k : ℝ) + 1) ^ α - (k : ℝ) ^ α ≤
      (((j.val - i.val : ℕ) : ℝ) + 1) ^ α - ((j.val - i.val : ℕ) : ℝ) ^ α :=
    rpow_shift_mono hα (Nat.cast_nonneg k) (by exact_mod_cast hk) zero_le_one
  simp only [mallowsCoordDist_def, hij_sub, hij1_sub, hjl_sub, hj1l_sub] at hdiff
  nlinarith

/-! ### 3. Second Round of Pigeonhole Mappings -/

/-- Candidate indices strictly above `j` mapped strictly below `j` by $\pi$. -/
def belowAfterFinset {n : ℕ} (j : Fin n) (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun m ↦ j < m ∧ π m < j

/-- Definitional unfolding of `belowAfterFinset`. -/
theorem belowAfterFinset_def {n : ℕ} (j : Fin n) (π : Equiv.Perm (Fin n)) :
    belowAfterFinset j π = Finset.univ.filter fun m ↦ j < m ∧ π m < j :=
  rfl

@[simp, grind =]
theorem mem_belowAfterFinset {n : ℕ} {j m : Fin n} {π : Equiv.Perm (Fin n)} :
    m ∈ belowAfterFinset j π ↔ j < m ∧ π m < j := by
  simp [belowAfterFinset_def]

/-- Pigeonhole witness: for $i \le j$, $l \le j$, $j < j_1$, and $\pi \in S^{(i, j)}_{(l, j_1)}$,
there is at least one index $m > j$ with $\pi(m) < j$. -/
theorem belowAfterFinset_nonempty {n : ℕ} {i j j1 l : Fin n} (hij : i ≤ j) (hl : l ≤ j)
    (hj1 : j < j1) {π : Equiv.Perm (Fin n)} (hπ : π ∈ permPairSlice n i j l j1) :
    (belowAfterFinset j π).Nonempty := by
  obtain ⟨hπi, hπl⟩ := mem_permPairSlice.mp hπ
  have hli : l ≠ i := fun h ↦ hj1.ne (hπi.symm.trans (h ▸ hπl))
  let P := Finset.univ.filter fun m : Fin n ↦ π m < j
  let L := Finset.univ.filter fun m : Fin n ↦ m ≤ j
  have hP_card : P.card = (Finset.univ.filter fun y : Fin n ↦ y < j).card := by
    refine Finset.card_bij (fun m _ ↦ π m) (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ π.injective h)
      fun y hy ↦ ⟨π⁻¹ y, ?_, by rw [Equiv.Perm.inv_def, π.apply_symm_apply]⟩
    · simpa [P] using hm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hy ⊢
      rwa [Equiv.Perm.inv_def, π.apply_symm_apply]
  have hL_eq : L = insert j (Finset.univ.filter fun y : Fin n ↦ y < j) := by
    ext m
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨eq_or_lt_of_le, fun h ↦ h.elim (fun hm ↦ hm ▸ le_rfl) le_of_lt⟩
  have hL_card : L.card = P.card + 1 := by
    rw [hL_eq, Finset.card_insert_of_notMem (by simp), hP_card]
  have hiL : i ∈ L := by simp [L, hij]
  have hlL : l ∈ L.erase i := Finset.mem_erase.mpr ⟨hli, by simp [L, hl]⟩
  have hcard_ge : 2 ≤ L.card := by
    have hsub : ({i, l} : Finset (Fin n)) ⊆ L := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hiL
      · rw [Finset.mem_singleton.mp hx']
        exact (Finset.mem_erase.mp hlL).2
    have h2 : ({i, l} : Finset (Fin n)).card = 2 := Finset.card_pair hli.symm
    exact h2 ▸ Finset.card_le_card hsub
  by_contra h_empty
  rw [Finset.not_nonempty_iff_eq_empty] at h_empty
  have hsub : P ⊆ (L.erase i).erase l := by
    intro m hm
    have hmP : π m < j := (Finset.mem_filter.mp hm).2
    have hmj : m ≤ j := by
      by_contra hgt
      have hmem : m ∈ belowAfterFinset j π :=
        mem_belowAfterFinset.mpr ⟨lt_of_not_ge hgt, hmP⟩
      rw [h_empty] at hmem
      exact Finset.notMem_empty m hmem
    have hmi : m ≠ i := fun h ↦ (h ▸ hmP).ne hπi
    have hml : m ≠ l := fun h ↦ not_lt_of_gt hj1 (hπl ▸ h ▸ hmP)
    exact Finset.mem_erase.mpr ⟨hml, Finset.mem_erase.mpr ⟨hmi, by simp [L, hmj]⟩⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hlL, Finset.card_erase_of_mem hiL] at hle
  omega

/-- Smallest index $\eta_\pi > j$ mapped strictly below $j$ by $\pi$ (defaulting to `j` when no
such index exists). -/
def earliestBelowIdx {n : ℕ} (j : Fin n) (π : Equiv.Perm (Fin n)) : Fin n :=
  if h : (belowAfterFinset j π).Nonempty then (belowAfterFinset j π).min' h else j

/-- For $\pi \in S^{(i, j)}_{(l, j_1)}$ with $i \le j, l \le j, j < j_1$, `earliestBelowIdx j π`
lies strictly above `j` and maps strictly below `j`. -/
theorem earliestBelowIdx_mem_belowAfterFinset {n : ℕ} {i j j1 l : Fin n} (hij : i ≤ j)
    (hl : l ≤ j) (hj1 : j < j1) {π : Equiv.Perm (Fin n)} (hπ : π ∈ permPairSlice n i j l j1) :
    earliestBelowIdx j π ∈ belowAfterFinset j π := by
  have hne := belowAfterFinset_nonempty hij hl hj1 hπ
  simp [earliestBelowIdx, hne, Finset.min'_mem]

/-- Second-round mapping $\rho_l(\pi) = \pi \cdot (l \; \eta_\pi)$, swapping `l` with
`earliestBelowIdx j π`. -/
def secondRoundMap {n : ℕ} (j l : Fin n) (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  π * Equiv.swap l (earliestBelowIdx j π)

/-- Definitional unfolding of `secondRoundMap`. -/
theorem secondRoundMap_def {n : ℕ} (j l : Fin n) (π : Equiv.Perm (Fin n)) :
    secondRoundMap j l π = π * Equiv.swap l (earliestBelowIdx j π) :=
  rfl

/-- `secondRoundMap j l` maps `permPairSlice n i j l j1` into `permUpperSlice n i j j1`. -/
theorem secondRoundMap_mem_permUpperSlice {n : ℕ} {i j j1 l : Fin n} (hij : i ≤ j) (hl : l ≤ j)
    (hj1 : j < j1) {π : Equiv.Perm (Fin n)} (hπ : π ∈ permPairSlice n i j l j1) :
    secondRoundMap j l π ∈ permUpperSlice n i j j1 := by
  obtain ⟨hπi, hπl⟩ := mem_permPairSlice.mp hπ
  obtain ⟨hη_gt, _⟩ :=
    mem_belowAfterFinset.mp (earliestBelowIdx_mem_belowAfterFinset hij hl hj1 hπ)
  have hli : i ≠ l := fun h ↦ hj1.ne (hπi.symm.trans (h ▸ hπl))
  have hiη : i ≠ earliestBelowIdx j π := (lt_of_le_of_lt hij hη_gt).ne
  rw [mem_permUpperSlice]
  refine ⟨?_, earliestBelowIdx j π, hη_gt, ?_⟩
  · simp [secondRoundMap_def, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hli hiη, hπi]
  · simp [secondRoundMap_def, Equiv.Perm.mul_apply, hπl]

/-- `secondRoundMap j l` is injective on `permPairSlice n i j l j1`. -/
theorem injOn_secondRoundMap {n : ℕ} (i j j1 l : Fin n) :
    Set.InjOn (secondRoundMap j l) (permPairSlice n i j l j1 : Set (Equiv.Perm (Fin n))) := by
  intro π₁ hπ₁ π₂ hπ₂ heq
  rw [Finset.mem_coe] at hπ₁ hπ₂
  have h1 : secondRoundMap j l π₁ (earliestBelowIdx j π₁) = j1 := by
    simp [secondRoundMap_def, Equiv.Perm.mul_apply, (mem_permPairSlice.mp hπ₁).2]
  have h2 : secondRoundMap j l π₂ (earliestBelowIdx j π₂) = j1 := by
    simp [secondRoundMap_def, Equiv.Perm.mul_apply, (mem_permPairSlice.mp hπ₂).2]
  rw [heq] at h1
  have hη : earliestBelowIdx j π₁ = earliestBelowIdx j π₂ :=
    (secondRoundMap j l π₂).injective (h1.trans h2.symm)
  have hmul := congrArg (· * Equiv.swap l (earliestBelowIdx j π₂)) heq
  simpa [secondRoundMap_def, hη, mul_assoc] using hmul

private lemma mallowsDist_sub_secondRoundMap_raw {n : ℕ} (α : ℝ) {i j j1 l : Fin n}
    (hij : i ≤ j) (hl : l ≤ j) (hj1 : j1.val = j.val + 1) {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ permPairSlice n i j l j1) :
    mallowsDist α π 1 - mallowsDist α (secondRoundMap j l π) 1 =
      ((j.val : ℝ) + 1 - (l.val : ℝ)) ^ α +
        (((earliestBelowIdx j π).val : ℝ) - ((π (earliestBelowIdx j π)).val : ℝ)) ^ α -
        (((earliestBelowIdx j π).val : ℝ) - ((j.val : ℝ) + 1)) ^ α -
        |(l.val : ℝ) - ((π (earliestBelowIdx j π)).val : ℝ)| ^ α := by
  have hj1_lt : j < j1 := by rw [Fin.lt_def]; omega
  obtain ⟨_, hπl⟩ := mem_permPairSlice.mp hπ
  set η := earliestBelowIdx j π
  obtain ⟨hη_gt, hy_lt⟩ :=
    mem_belowAfterFinset.mp (earliestBelowIdx_mem_belowAfterFinset hij hl hj1_lt hπ)
  have hlη : l ≠ η := (lt_of_le_of_lt hl hη_gt).ne
  have hdiff := mallowsDist_mul_swap_sub α hlη π
  rw [← secondRoundMap_def, hπl] at hdiff
  have hη_ge : j1 ≤ η := by rw [Fin.le_def]; have : j.val < η.val := hη_gt; omega
  have hc1 : coordAbsDiff j1 l = (j.val : ℝ) + 1 - (l.val : ℝ) := by
    rw [coordAbsDiff_eq_sub_of_le (le_trans hl hj1_lt.le),
      show (j1.val : ℝ) = (j.val : ℝ) + 1 by exact_mod_cast hj1]
  have hc2 : coordAbsDiff (π η) η = (η.val : ℝ) - ((π η).val : ℝ) := by
    rw [coordAbsDiff_comm, coordAbsDiff_eq_sub_of_le (lt_trans hy_lt hη_gt).le]
  have hc3 : coordAbsDiff j1 η = (η.val : ℝ) - ((j.val : ℝ) + 1) := by
    rw [coordAbsDiff_comm, coordAbsDiff_eq_sub_of_le hη_ge,
      show (j1.val : ℝ) = (j.val : ℝ) + 1 by exact_mod_cast hj1]
  have hc4 : coordAbsDiff (π η) l = |(l.val : ℝ) - ((π η).val : ℝ)| := by
    rw [coordAbsDiff_comm, coordAbsDiff_def]
  simp only [mallowsCoordDist_def, hc1, hc2, hc3, hc4] at hdiff
  linarith

/-- Sharp distance-drop lower bound under `secondRoundMap j l` for $\alpha \ge 1$. -/
theorem mallowsDist_sub_secondRoundMap_ge {n : ℕ} {α : ℝ} (hα : 1 ≤ α) {i j j1 l : Fin n}
    (hij : i ≤ j) (hl : l ≤ j) (hj1 : j1.val = j.val + 1) {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ permPairSlice n i j l j1) :
    ((j.val : ℝ) + 1 - (l.val : ℝ)) ^ α + (2 : ℝ) ^ α - |(j.val : ℝ) - 1 - (l.val : ℝ)| ^ α ≤
      mallowsDist α π 1 - mallowsDist α (secondRoundMap j l π) 1 := by
  have hj1_lt : j < j1 := by rw [Fin.lt_def]; omega
  obtain ⟨hπi, hπl⟩ := mem_permPairSlice.mp hπ
  have hli : l ≠ i := fun h ↦ hj1_lt.ne (hπi.symm.trans (h ▸ hπl))
  have hj_ge_one : 1 ≤ j.val := by
    have : i.val ≠ l.val := Fin.val_ne_of_ne hli.symm
    have : i.val ≤ j.val := hij; have : l.val ≤ j.val := hl; omega
  have hdiff := mallowsDist_sub_secondRoundMap_raw α hij hl hj1 hπ
  set η := earliestBelowIdx j π
  set y := π η
  obtain ⟨hη_gt, hy_lt⟩ :=
    mem_belowAfterFinset.mp (earliestBelowIdx_mem_belowAfterFinset hij hl hj1_lt hπ)
  have hstep1 : ((j.val : ℝ) + 1 - (y.val : ℝ)) ^ α ≤
      ((η.val : ℝ) - (y.val : ℝ)) ^ α - ((η.val : ℝ) - ((j.val : ℝ) + 1)) ^ α := by
    have hη_ge : j.val + 1 ≤ η.val := hη_gt
    have hm := rpow_shift_mono hα le_rfl
      (show (0 : ℝ) ≤ (η.val : ℝ) - ((j.val : ℝ) + 1) by
        have : (j.val : ℝ) + 1 ≤ (η.val : ℝ) := by exact_mod_cast hη_ge
        linarith)
      (show (0 : ℝ) ≤ (j.val : ℝ) + 1 - (y.val : ℝ) by
        have : (y.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hy_lt
        linarith)
    rw [zero_add, Real.zero_rpow (by linarith), sub_zero, show (η.val : ℝ) - ((j.val : ℝ) + 1) +
      ((j.val : ℝ) + 1 - (y.val : ℝ)) = (η.val : ℝ) - (y.val : ℝ) by ring] at hm
    exact hm
  have hstep2 : (2 : ℝ) ^ α - |(j.val : ℝ) - 1 - (l.val : ℝ)| ^ α ≤
      ((j.val : ℝ) + 1 - (y.val : ℝ)) ^ α - |(l.val : ℝ) - (y.val : ℝ)| ^ α := by
    have hyR : (y.val : ℝ) ≤ (j.val : ℝ) - 1 := by
      have hy_le : y.val ≤ j.val - 1 := by have : y.val < j.val := hy_lt; omega
      rw [← Nat.cast_one, ← Nat.cast_sub hj_ge_one]; exact_mod_cast hy_le
    rcases eq_or_lt_of_le hl with rfl | hlj_lt
    · rw [abs_of_nonneg (by linarith : 0 ≤ (l.val : ℝ) - (y.val : ℝ)),
        show (l.val : ℝ) - 1 - (l.val : ℝ) = -1 by ring, abs_neg, abs_one, Real.one_rpow]
      have hm := rpow_shift_mono hα zero_le_one (by linarith : (1 : ℝ) ≤ (l.val : ℝ) - (y.val : ℝ))
        zero_le_one
      rw [show (1 : ℝ) + 1 = 2 by ring, Real.one_rpow,
        show (l.val : ℝ) - (y.val : ℝ) + 1 = (l.val : ℝ) + 1 - (y.val : ℝ) by ring] at hm
      exact hm
    · have hljR : (l.val : ℝ) ≤ (j.val : ℝ) - 1 := by
        have hl_le : l.val ≤ j.val - 1 := by have : l.val < j.val := hlj_lt; omega
        rw [← Nat.cast_one, ← Nat.cast_sub hj_ge_one]; exact_mod_cast hl_le
      rw [abs_of_nonneg (by linarith : 0 ≤ (j.val : ℝ) - 1 - (l.val : ℝ))]
      rcases le_total (l.val : ℝ) (y.val : ℝ) with hly | hyl
      · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        have hdec1 : (2 : ℝ) ^ α ≤ ((j.val : ℝ) + 1 - (y.val : ℝ)) ^ α :=
          Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith)
        have hdec2 : ((y.val : ℝ) - (l.val : ℝ)) ^ α ≤ ((j.val : ℝ) - 1 - (l.val : ℝ)) ^ α :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
        linarith
      · rw [abs_of_nonneg (by linarith)]
        have hm := rpow_shift_mono hα le_rfl (by linarith : (0 : ℝ) ≤ (l.val : ℝ) - (y.val : ℝ))
          (by linarith : (0 : ℝ) ≤ (j.val : ℝ) + 1 - (l.val : ℝ))
        rw [zero_add, Real.zero_rpow (by linarith), sub_zero,
          show (l.val : ℝ) - (y.val : ℝ) + ((j.val : ℝ) + 1 - (l.val : ℝ)) =
            (j.val : ℝ) + 1 - (y.val : ℝ) by ring] at hm
        have hdec1 : (2 : ℝ) ^ α ≤ ((j.val : ℝ) + 1 - (l.val : ℝ)) ^ α :=
          Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith)
        have hnn : 0 ≤ ((j.val : ℝ) - 1 - (l.val : ℝ)) ^ α := Real.rpow_nonneg (by linarith) α
        linarith
  linarith

/-- Exact $L_1$ distance identity under `secondRoundMap j l` at $\alpha = 1$:
$d_1(\pi, 1) - d_1(\rho_l(\pi), 1) = 2(j + 1 - \max(l, \rho_l(\pi)(l)))$. -/
theorem mallowsDist_one_sub_secondRoundMap_eq {n : ℕ} {i j j1 l : Fin n} (hij : i ≤ j)
    (hl : l ≤ j) (hj1 : j1.val = j.val + 1) {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ permPairSlice n i j l j1) :
    mallowsDist 1 π 1 - mallowsDist 1 (secondRoundMap j l π) 1 =
      2 * ((j.val : ℝ) + 1 - max (l.val : ℝ) ((secondRoundMap j l π l).val : ℝ)) := by
  rw [mallowsDist_sub_secondRoundMap_raw 1 hij hl hj1 hπ]
  simp only [Real.rpow_one]
  have hπ'l : secondRoundMap j l π l = π (earliestBelowIdx j π) := by
    simp [secondRoundMap_def, Equiv.Perm.mul_apply]
  rw [hπ'l]
  set y := π (earliestBelowIdx j π)
  rcases le_total (l.val : ℝ) (y.val : ℝ) with hly | hyl
  · rw [max_eq_right hly, abs_sub_comm, abs_of_nonneg (by linarith)]
    ring
  · rw [max_eq_left hyl, abs_of_nonneg (by linarith)]
    ring

/-- Second-round slice weight bound: for $\alpha \ge 1, \beta > 0, i \le j, l \le j$, and
$j_1 = j + 1$, the weight of $S^{(i, j)}_{(l, j+1)}$ is at most
$\exp(-\beta(j + 1 - l)^\alpha + \beta |j - 1 - l|^\alpha) \, w(S^{(i, j)}_{(j^+, j+1)})$. -/
theorem setMallowsWeight_permPairSlice_le_secondRound {n : ℕ} {α β : ℝ} (hα : 1 ≤ α)
    (hβ : 0 < β) {i j j1 l : Fin n} (hij : i ≤ j) (hj1 : j1.val = j.val + 1) (hl : l ≤ j) :
    setMallowsWeight n α β (permPairSlice n i j l j1) ≤
      Real.exp (-β * ((j.val : ℝ) + 1 - (l.val : ℝ)) ^ α +
          β * |(j.val : ℝ) - 1 - (l.val : ℝ)| ^ α) *
        setMallowsWeight n α β (permUpperSlice n i j j1) := by
  have hj1_lt : j < j1 := by rw [Fin.lt_def]; omega
  by_cases hli : l = i
  · subst hli
    rw [permPairSlice_self_eq_empty l hj1_lt.ne, setMallowsWeight_def, Finset.sum_empty]
    exact mul_nonneg (Real.exp_nonneg _) (setMallowsWeight_nonneg n α β _)
  · rw [setMallowsWeight_def]
    have hpt : ∀ π ∈ permPairSlice n i j l j1,
        mallowsWeight α β π 1 ≤
          Real.exp (-β * ((j.val : ℝ) + 1 - (l.val : ℝ)) ^ α +
              β * |(j.val : ℝ) - 1 - (l.val : ℝ)| ^ α) *
            mallowsWeight α β (secondRoundMap j l π) 1 := by
      intro π hπ
      rw [mallowsWeight_def, mallowsWeight_def, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hd := mallowsDist_sub_secondRoundMap_ge hα hij hl hj1 hπ
      have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ α := Real.rpow_nonneg zero_le_two α
      nlinarith
    calc
      ∑ π ∈ permPairSlice n i j l j1, mallowsWeight α β π 1
        ≤ ∑ π ∈ permPairSlice n i j l j1,
            Real.exp (-β * ((j.val : ℝ) + 1 - (l.val : ℝ)) ^ α +
                β * |(j.val : ℝ) - 1 - (l.val : ℝ)| ^ α) *
              mallowsWeight α β (secondRoundMap j l π) 1 :=
        Finset.sum_le_sum hpt
      _ = Real.exp (-β * ((j.val : ℝ) + 1 - (l.val : ℝ)) ^ α +
            β * |(j.val : ℝ) - 1 - (l.val : ℝ)| ^ α) *
          ∑ π' ∈ (permPairSlice n i j l j1).image (secondRoundMap j l),
            mallowsWeight α β π' 1 := by
        rw [← Finset.mul_sum, Finset.sum_image (injOn_secondRoundMap i j j1 l)]
      _ ≤ Real.exp (-β * ((j.val : ℝ) + 1 - (l.val : ℝ)) ^ α +
            β * |(j.val : ℝ) - 1 - (l.val : ℝ)| ^ α) *
          setMallowsWeight n α β (permUpperSlice n i j j1) := by
        rw [setMallowsWeight_def]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun π _ _ ↦ mallowsWeight_nonneg α β π 1) (Real.exp_nonneg _)
        intro π' hπ'
        obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hπ'
        exact secondRoundMap_mem_permUpperSlice hij hl hj1_lt hπ

end Papers.arxiv_2507_08108

end
