module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Kalinowski, Monika Pilśniak,
   Magdalena Prorok, "Distinguishing symmetric digraphs by proper arc-colourings of type I",
   arXiv:2506.13979, https://arxiv.org/abs/2506.13979, DOI:
   https://doi.org/10.1016/j.disc.2025.114816. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.ArcColoring
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# List-Colouring Framework and Rooted BFS Stage Engine

This module formalizes the list-assignment rule `(*)`, the square-root ceiling, binomial, and
inclusion-exclusion list estimates (including the `Δ = 9` duplicate-pair lemma), and the reusable
rooted BFS equivalence-class stage engine for distinguishing type I arc-colourings of symmetric
digraphs, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_13979.four_mul_le_sq_ceil_two_sqrt`,
  `Papers.arxiv_2506_13979.le_half_mul_compl_ceil_two_sqrt`,
  `Papers.arxiv_2506_13979.pred_half_mul_compl_lt_of_pos`,
  `Papers.arxiv_2506_13979.choose_sub_two_ge_sq_div_four_add_one`,
  `Papers.arxiv_2506_13979.delta_add_one_le_choose_of_ge_thirteen`
- `Papers.arxiv_2506_13979.rootList`, `Papers.arxiv_2506_13979.admissibleLists`,
  `Papers.arxiv_2506_13979.card_admissibleLists`,
  `Papers.arxiv_2506_13979.card_inter_admissibleLists`,
  `Papers.arxiv_2506_13979.card_union_admissibleLists`,
  `Papers.arxiv_2506_13979.delta_add_one_le_card_union_admissibleLists`,
  `Papers.arxiv_2506_13979.exists_duplicate_pair_of_union_eq_nine`
- `Papers.arxiv_2506_13979.BFSState`, `Papers.arxiv_2506_13979.BFSStageSlice`,
  `Papers.arxiv_2506_13979.BFSState.init`, `Papers.arxiv_2506_13979.BFSState.initCeil`,
  `Papers.arxiv_2506_13979.BFSState.nextSlice`, `Papers.arxiv_2506_13979.BFSState.extend`,
  `Papers.arxiv_2506_13979.BFSState.extendSimple`,
  `Papers.arxiv_2506_13979.BFSState.distTypeIArcColorable_of_step`
-/

public section

open Finset Function

namespace Papers.arxiv_2506_13979

/-! ### Square-root ceiling and binomial bounds -/

/-- For every natural number `Δ`, `4 * Δ ≤ ⌈2 * √Δ⌉₊ ^ 2`. -/
theorem four_mul_le_sq_ceil_two_sqrt (Δ : ℕ) : 4 * Δ ≤ ⌈2 * Real.sqrt Δ⌉₊ ^ 2 := by
  have h0 : (0 : ℝ) ≤ 2 * Real.sqrt Δ := by positivity
  have hle : 2 * Real.sqrt Δ ≤ (⌈2 * Real.sqrt Δ⌉₊ : ℝ) := Nat.le_ceil _
  have hsq : (4 * Δ : ℝ) ≤ ((⌈2 * Real.sqrt Δ⌉₊ ^ 2 : ℕ) : ℝ) := by
    calc
      (4 * Δ : ℝ) = (2 * Real.sqrt Δ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Δ)]
        ring
      _ ≤ (⌈2 * Real.sqrt Δ⌉₊ : ℝ) ^ 2 := pow_le_pow_left₀ h0 hle 2
      _ = ((⌈2 * Real.sqrt Δ⌉₊ ^ 2 : ℕ) : ℝ) := by push_cast; rfl
  exact_mod_cast hsq

/-- Characterization of `k ≤ ⌈2 * √Δ⌉₊` in pure natural-number arithmetic for `1 ≤ k`. -/
theorem le_ceil_two_sqrt_iff {Δ k : ℕ} (hk : 1 ≤ k) :
    k ≤ ⌈2 * Real.sqrt Δ⌉₊ ↔ (k - 1) ^ 2 < 4 * Δ := by
  have hk_lt : k ≤ ⌈2 * Real.sqrt Δ⌉₊ ↔ k - 1 < ⌈2 * Real.sqrt Δ⌉₊ := by omega
  rw [hk_lt, Nat.lt_ceil]
  have h0 : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hr : (0 : ℝ) ≤ 2 * Real.sqrt Δ := by positivity
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsq : (((k - 1) ^ 2 : ℕ) : ℝ) < (4 * Δ : ℝ) := by
      calc
        (((k - 1) ^ 2 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) ^ 2 := by push_cast; rfl
        _ < (2 * Real.sqrt Δ) ^ 2 := pow_lt_pow_left₀ h h0 (by omega)
        _ = (4 * Δ : ℝ) := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Δ)]; ring
    exact_mod_cast hsq
  · by_contra! hle
    have hsq : (4 * Δ : ℝ) ≤ (((k - 1) ^ 2 : ℕ) : ℝ) := by
      calc
        (4 * Δ : ℝ) = (2 * Real.sqrt Δ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Δ)]; ring
        _ ≤ ((k - 1 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ hr hle 2
        _ = (((k - 1) ^ 2 : ℕ) : ℝ) := by push_cast; rfl
    have hnat : 4 * Δ ≤ (k - 1) ^ 2 := by exact_mod_cast hsq
    omega

/-- Exact characterization of `⌈2 * √Δ⌉₊ = k` in pure natural-number arithmetic for `1 ≤ k`. -/
theorem ceil_two_sqrt_eq_iff {Δ k : ℕ} (hk : 1 ≤ k) :
    ⌈2 * Real.sqrt Δ⌉₊ = k ↔ (k - 1) ^ 2 < 4 * Δ ∧ 4 * Δ ≤ k ^ 2 := by
  constructor
  · rintro rfl
    exact ⟨(le_ceil_two_sqrt_iff hk).mp le_rfl, four_mul_le_sq_ceil_two_sqrt Δ⟩
  · rintro ⟨hlt, hle⟩
    apply le_antisymm
    · by_contra! hgt
      have hlt' : k ^ 2 < 4 * Δ := by
        simpa using (le_ceil_two_sqrt_iff (k := k + 1) (by omega)).mp hgt
      omega
    · exact (le_ceil_two_sqrt_iff hk).mpr hlt

/-- For every `Δ : ℕ`, `Δ ≤ ⌊k / 2⌋ * ⌈k / 2⌉` where `k = ⌈2 * √Δ⌉₊`. -/
theorem le_half_mul_compl_ceil_two_sqrt (Δ : ℕ) :
    Δ ≤ (⌈2 * Real.sqrt Δ⌉₊ / 2) * (⌈2 * Real.sqrt Δ⌉₊ - ⌈2 * Real.sqrt Δ⌉₊ / 2) := by
  set k := ⌈2 * Real.sqrt Δ⌉₊
  have hsq : 4 * Δ ≤ k ^ 2 := four_mul_le_sq_ceil_two_sqrt Δ
  set m := k / 2
  have hpar : k = 2 * m ∨ k = 2 * m + 1 := by omega
  rcases hpar with hk | hk
  · have hsub : k - m = m := by omega
    rw [hsub]; nlinarith
  · have hsub : k - m = m + 1 := by omega
    rw [hsub]; nlinarith

/-- Strict lower-half product bound `(⌊k / 2⌋ - 1) * ⌈k / 2⌉ < Δ` for `1 ≤ Δ` and `k = ⌈2 * √Δ⌉₊`,
ensuring that every colour in `L(w)` appears on at least one incoming arc at the root `w`. -/
theorem pred_half_mul_compl_lt_of_pos {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    (⌈2 * Real.sqrt Δ⌉₊ / 2 - 1) * (⌈2 * Real.sqrt Δ⌉₊ - ⌈2 * Real.sqrt Δ⌉₊ / 2) < Δ := by
  set k := ⌈2 * Real.sqrt Δ⌉₊
  have hk2 : 2 ≤ k := by
    rw [le_ceil_two_sqrt_iff (by omega)]
    omega
  have hlt : (k - 1) ^ 2 < 4 * Δ := (le_ceil_two_sqrt_iff (by omega)).mp le_rfl
  set m := k / 2
  have hm : 1 ≤ m := by omega
  have hpar : k = 2 * m ∨ k = 2 * m + 1 := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hm
  rcases hpar with hk | hk
  · have hsub1 : m - 1 = d := by omega
    have hsub2 : k - m = d + 1 := by omega
    have hk1 : k - 1 = 2 * d + 1 := by omega
    rw [hsub1, hsub2]; rw [hk1] at hlt; nlinarith
  · have hsub1 : m - 1 = d := by omega
    have hsub2 : k - m = d + 2 := by omega
    have hk1 : k - 1 = 2 * d + 2 := by omega
    rw [hsub1, hsub2]; rw [hk1] at hlt; nlinarith

private lemma choose_even_step (r : ℕ) (hr : 1 ≤ r) :
    r * (2 * r).choose r = 2 * (2 * r - 1) * (2 * r - 2).choose (r - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have h1 : (2 * m + 2).choose (m + 1) * (m + 1) = (2 * m + 2) * (2 * m + 1).choose m :=
    (Nat.add_one_mul_choose_eq (2 * m + 1) m).symm
  have hsymm : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
    rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
    congr 1; omega
  have h2 : (2 * m + 1).choose (m + 1) * (m + 1) = (2 * m + 1) * (2 * m).choose m :=
    (Nat.add_one_mul_choose_eq (2 * m) m).symm
  have hsub0 : 2 * (m + 1) = 2 * m + 2 := by omega
  have hsub1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have hsub2 : 2 * (m + 1) - 2 = 2 * m := by omega
  have hsub3 : m + 1 - 1 = m := by omega
  rw [hsub1, hsub2, hsub3, hsub0]
  have h1' : (m + 1) * (2 * m + 2).choose (m + 1) =
      2 * ((2 * m + 1).choose (m + 1) * (m + 1)) := by
    rw [← hsymm]; linarith [h1]
  linarith [h1', h2]

private lemma choose_odd_step (r : ℕ) (hr : 1 ≤ r) :
    (r + 1) * (2 * r + 1).choose r = 2 * (2 * r + 1) * (2 * r - 1).choose (r - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have h1 : (2 * m + 3).choose (m + 1) * (m + 1) = (2 * m + 3) * (2 * m + 2).choose m :=
    (Nat.add_one_mul_choose_eq (2 * m + 2) m).symm
  have hsymm : (2 * m + 2).choose m = (2 * m + 2).choose (m + 2) := by
    rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 2)]
    congr 1; omega
  have h2 : (2 * m + 2).choose (m + 2) * (m + 2) = (2 * m + 2) * (2 * m + 1).choose (m + 1) :=
    (Nat.add_one_mul_choose_eq (2 * m + 1) (m + 1)).symm
  have hsymm2 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
    congr 1; omega
  have hmul : (m + 1) * ((m + 2) * (2 * m + 3).choose (m + 1)) =
      (m + 1) * (2 * (2 * m + 3) * (2 * m + 1).choose m) := by
    calc
      (m + 1) * ((m + 2) * (2 * m + 3).choose (m + 1))
          = (m + 2) * ((2 * m + 3).choose (m + 1) * (m + 1)) := by ring
      _ = (2 * m + 3) * ((2 * m + 2).choose (m + 2) * (m + 2)) := by rw [h1, hsymm]; ring
      _ = (2 * m + 3) * ((2 * m + 2) * (2 * m + 1).choose m) := by rw [h2, hsymm2]
      _ = (m + 1) * (2 * (2 * m + 3) * (2 * m + 1).choose m) := by ring
  have hcancel := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m + 1) hmul
  have hsub1 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
  have hsub2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have hsub3 : m + 1 - 1 = m := by omega
  simpa [hsub1, hsub2, hsub3] using hcancel

private lemma sq_add_eight_le_choose_even :
    ∀ r : ℕ, 4 ≤ r → (2 * r) ^ 2 + 8 ≤ 4 * (2 * r - 2).choose (r - 1) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have hstep := choose_even_step r (by omega)
    have hsub1 : 2 * (r + 1) - 2 = 2 * r := by omega
    have hsub2 : r + 1 - 1 = r := by omega
    rw [hsub1, hsub2]
    have hmul : r * ((2 * (r + 1)) ^ 2 + 8) ≤ r * (4 * (2 * r).choose r) := by
      have hrhs : r * (4 * (2 * r).choose r) =
          2 * (2 * r - 1) * (4 * (2 * r - 2).choose (r - 1)) := by linarith [hstep]
      rw [hrhs]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr
      have h2d : 2 * (d + 4) - 1 = 2 * d + 7 := by omega
      rw [h2d]
      nlinarith [ih]
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

private lemma sq_add_eight_le_choose_odd :
    ∀ r : ℕ, 4 ≤ r → (2 * r + 1) ^ 2 + 8 ≤ 4 * (2 * r - 1).choose (r - 1) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have hstep := choose_odd_step r (by omega)
    have hsub1 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
    have hsub2 : r + 1 - 1 = r := by omega
    rw [hsub1, hsub2]
    have hmul : (r + 1) * ((2 * (r + 1) + 1) ^ 2 + 8) ≤
        (r + 1) * (4 * (2 * r + 1).choose r) := by
      have hrhs : (r + 1) * (4 * (2 * r + 1).choose r) =
          2 * (2 * r + 1) * (4 * (2 * r - 1).choose (r - 1)) := by linarith [hstep]
      rw [hrhs]
      nlinarith [ih]
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Strengthened clearing-denominators form of the list-count inequality for `8 ≤ k`:
`k ^ 2 + 8 ≤ 4 * (k - 2).choose (k / 2 - 1)`. -/
theorem sq_add_eight_le_four_mul_choose_sub_two {k : ℕ} (hk : 8 ≤ k) :
    k ^ 2 + 8 ≤ 4 * (k - 2).choose (k / 2 - 1) := by
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hr : 4 ≤ r := by omega
    have hdiv : 2 * r / 2 = r := by omega
    rw [hdiv]
    exact sq_add_eight_le_choose_even r hr
  · have hr : 4 ≤ r := by omega
    have hdiv : (2 * r + 1) / 2 = r := by omega
    rw [hdiv]
    exact sq_add_eight_le_choose_odd r hr

/-- Clearing-denominators form of the list-count inequality for `8 ≤ k`:
`k ^ 2 + 4 ≤ 4 * (k - 2).choose (k / 2 - 1)`. -/
theorem sq_add_four_le_four_mul_choose_sub_two {k : ℕ} (hk : 8 ≤ k) :
    k ^ 2 + 4 ≤ 4 * (k - 2).choose (k / 2 - 1) := by
  have h := sq_add_eight_le_four_mul_choose_sub_two hk
  omega

/-- Binomial lower bound `(k - 2).choose (k / 2 - 1) ≥ k ^ 2 / 4 + 1` for all `k ≥ 8`. -/
theorem choose_sub_two_ge_sq_div_four_add_one {k : ℕ} (hk : 8 ≤ k) :
    k ^ 2 / 4 + 1 ≤ (k - 2).choose (k / 2 - 1) := by
  have h := sq_add_four_le_four_mul_choose_sub_two hk
  omega

/-- For every `Δ ≥ 13` and `k = ⌈2 * √Δ⌉₊`, `Δ + 2 ≤ (k - 2).choose (k / 2 - 1)`. -/
theorem delta_add_two_le_choose_of_ge_thirteen {Δ : ℕ} (hΔ : 13 ≤ Δ) :
    Δ + 2 ≤ (⌈2 * Real.sqrt Δ⌉₊ - 2).choose (⌈2 * Real.sqrt Δ⌉₊ / 2 - 1) := by
  set k := ⌈2 * Real.sqrt Δ⌉₊
  have hk : 8 ≤ k := by
    rw [le_ceil_two_sqrt_iff (by omega)]
    omega
  have hsq : 4 * Δ ≤ k ^ 2 := four_mul_le_sq_ceil_two_sqrt Δ
  have hch := sq_add_eight_le_four_mul_choose_sub_two hk
  omega

/-- For every `Δ ≥ 13` and `k = ⌈2 * √Δ⌉₊`, `Δ + 1 ≤ (k - 2).choose (k / 2 - 1)`. -/
theorem delta_add_one_le_choose_of_ge_thirteen {Δ : ℕ} (hΔ : 13 ≤ Δ) :
    Δ + 1 ≤ (⌈2 * Real.sqrt Δ⌉₊ - 2).choose (⌈2 * Real.sqrt Δ⌉₊ / 2 - 1) := by
  have h := delta_add_two_le_choose_of_ge_thirteen hΔ
  omega

/-! ### Root list, admissible lists, and inclusion-exclusion estimates -/

/-- The canonical root colour list `L(w) = {⌈k / 2⌉, ..., k - 1} ⊆ Fin k` of cardinality
`⌊k / 2⌋`. -/
def rootList (k : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun i : Fin k ↦ k - k / 2 ≤ i.1)

theorem rootList_def (k : ℕ) :
    rootList k = Finset.univ.filter (fun i : Fin k ↦ k - k / 2 ≤ i.1) := by rfl

@[simp, grind =] theorem mem_rootList_iff {k : ℕ} {i : Fin k} :
    i ∈ rootList k ↔ k - k / 2 ≤ i.1 := by
  simp [rootList]

@[simp] theorem card_rootList (k : ℕ) : #(rootList k) = k / 2 := by
  have hbij : #(rootList k) = #(Finset.range (k / 2)) := by
    refine Finset.card_bij (fun i _ ↦ i.1 - (k - k / 2)) ?_ ?_ ?_
    · intro i hi
      rw [mem_rootList_iff] at hi
      rw [Finset.mem_range]; omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [mem_rootList_iff] at hi₁ hi₂
      ext; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨⟨k - k / 2 + j, by omega⟩, ?_, ?_⟩
      · rw [mem_rootList_iff]; dsimp; omega
      · dsimp; omega
  simpa using hbij

@[simp] theorem card_sdiff_rootList (k : ℕ) :
    #(Finset.univ \ rootList k) = k - k / 2 := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]
  simp

/-- The family of `⌊k / 2⌋`-element colour lists `L ⊆ Fin k` containing `α` and excluding `β`. -/
def admissibleLists (k : ℕ) (α β : Fin k) : Finset (Finset (Fin k)) :=
  (Finset.univ.powersetCard (k / 2)).filter (fun L ↦ α ∈ L ∧ β ∉ L)

theorem admissibleLists_def (k : ℕ) (α β : Fin k) :
    admissibleLists k α β =
      (Finset.univ.powersetCard (k / 2)).filter (fun L ↦ α ∈ L ∧ β ∉ L) := by rfl

@[simp, grind =] theorem mem_admissibleLists_iff {k : ℕ} {α β : Fin k} {L : Finset (Fin k)} :
    L ∈ admissibleLists k α β ↔ #L = k / 2 ∧ α ∈ L ∧ β ∉ L := by
  simp [admissibleLists, Finset.mem_powersetCard]

private def constrainedLists (k : ℕ) (P Q : Finset (Fin k)) : Finset (Finset (Fin k)) :=
  (Finset.univ.powersetCard (k / 2)).filter (fun L ↦ P ⊆ L ∧ Disjoint L Q)

private lemma constrainedLists_eq_empty_of_not_disjoint {k : ℕ} {P Q : Finset (Fin k)}
    (h : ¬ Disjoint P Q) : constrainedLists k P Q = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro L hL
  simp only [constrainedLists, Finset.mem_filter] at hL
  exact h (hL.2.2.mono_left hL.2.1)

private lemma card_constrainedLists_of_disjoint {k : ℕ} {P Q : Finset (Fin k)}
    (hPQ : Disjoint P Q) (hP : #P ≤ k / 2) :
    #(constrainedLists k P Q) = (k - (#P + #Q)).choose (k / 2 - #P) := by
  have hbij : #(constrainedLists k P Q) =
      #((Finset.univ \ (P ∪ Q)).powersetCard (k / 2 - #P)) := by
    refine Finset.card_bij (fun L _ ↦ L \ P) ?_ ?_ ?_
    · intro L hL
      simp only [constrainedLists, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hL
      rcases hL with ⟨hcard, hPL, hLQ⟩
      rw [Finset.mem_powersetCard]
      refine ⟨?_, by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPL, hcard]⟩
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      refine ⟨Finset.mem_univ _, fun hxPQ ↦ ?_⟩
      rcases Finset.mem_union.mp hxPQ with hxP | hxQ
      · exact hx.2 hxP
      · exact Finset.disjoint_left.mp hLQ hx.1 hxQ
    · intro L₁ hL₁ L₂ hL₂ heq
      simp only [constrainedLists, Finset.mem_filter] at hL₁ hL₂
      rw [← Finset.sdiff_union_of_subset hL₁.2.1, ← Finset.sdiff_union_of_subset hL₂.2.1, heq]
    · intro R hR
      rw [Finset.mem_powersetCard] at hR
      rcases hR with ⟨hRsub, hRcard⟩
      have hRP : Disjoint R P := by
        rw [Finset.disjoint_left]
        intro x hxR hxP
        exact (Finset.mem_sdiff.mp (hRsub hxR)).2 (Finset.mem_union_left _ hxP)
      have hRQ : Disjoint R Q := by
        rw [Finset.disjoint_left]
        intro x hxR hxQ
        exact (Finset.mem_sdiff.mp (hRsub hxR)).2 (Finset.mem_union_right _ hxQ)
      refine ⟨R ∪ P, ?_, Finset.union_sdiff_cancel_right hRP⟩
      rw [constrainedLists, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right,
        Finset.disjoint_union_left.mpr ⟨hRQ, hPQ⟩⟩
      rw [Finset.card_union_of_disjoint hRP, hRcard]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff,
    Finset.inter_eq_left.mpr (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hPQ]

/-- For distinct colours `α ≠ β` in `Fin k` (`2 ≤ k`), there are `(k - 2).choose (k / 2 - 1)`
admissible lists containing `α` and excluding `β`. -/
theorem card_admissibleLists {k : ℕ} {α β : Fin k} (hαβ : α ≠ β) (hk : 2 ≤ k) :
    #(admissibleLists k α β) = (k - 2).choose (k / 2 - 1) := by
  have heq : admissibleLists k α β = constrainedLists k {α} {β} := by
    ext L; simp [admissibleLists, constrainedLists]
  rw [heq, card_constrainedLists_of_disjoint (by simp [hαβ]) (by simp; omega)]
  simp

/-- Exact 4-case cardinality of `admissibleLists k α β ∩ admissibleLists k α₁ β₁` for distinct
valid pairs `(α, β) ≠ (α₁, β₁)` and `4 ≤ k`. -/
theorem card_inter_admissibleLists {k : ℕ} {α β α₁ β₁ : Fin k}
    (hαβ : α ≠ β) (hα₁β₁ : α₁ ≠ β₁) (hne : (α, β) ≠ (α₁, β₁)) (hk : 4 ≤ k) :
    #(admissibleLists k α β ∩ admissibleLists k α₁ β₁) =
      if α = β₁ ∨ β = α₁ then 0
      else if α = α₁ then (k - 3).choose (k / 2 - 1)
      else if β = β₁ then (k - 3).choose (k / 2 - 2)
      else (k - 4).choose (k / 2 - 2) := by
  have heq : admissibleLists k α β ∩ admissibleLists k α₁ β₁ =
      constrainedLists k {α, α₁} {β, β₁} := by
    ext L
    simp only [Finset.mem_inter, mem_admissibleLists_iff, constrainedLists,
      Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.disjoint_insert_right,
      Finset.disjoint_singleton_right]
    tauto
  rw [heq]
  split_ifs with hcross hα hβ
  · rw [constrainedLists_eq_empty_of_not_disjoint]
    · simp
    · rw [Finset.not_disjoint_iff]
      rcases hcross with rfl | rfl
      · exact ⟨α, by simp, by simp⟩
      · exact ⟨β, by simp, by simp⟩
  · push Not at hcross
    subst hα
    have hβne : β ≠ β₁ := fun h ↦ hne (Prod.ext rfl h)
    have hdisj : Disjoint ({α} : Finset (Fin k)) {β, β₁} := by simp [hαβ, hcross.1]
    have hpair : ({α, α} : Finset (Fin k)) = {α} := by simp
    rw [hpair, card_constrainedLists_of_disjoint hdisj (by simp; omega)]
    simp [Finset.card_pair hβne]
  · push Not at hcross
    subst hβ
    have hdisj : Disjoint ({α, α₁} : Finset (Fin k)) {β} := by
      rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
      simp [hαβ, hα₁β₁]
    have hpair : ({β, β} : Finset (Fin k)) = {β} := by simp
    rw [hpair, card_constrainedLists_of_disjoint hdisj
      (by rw [Finset.card_pair hα]; omega)]
    simp [Finset.card_pair hα]
  · push Not at hcross
    have hdisj : Disjoint ({α, α₁} : Finset (Fin k)) {β, β₁} := by
      rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
      simp [hαβ, hcross.1, hcross.2.symm, hα₁β₁]
    rw [card_constrainedLists_of_disjoint hdisj (by rw [Finset.card_pair hα]; omega)]
    simp [Finset.card_pair hα, Finset.card_pair hβ]

/-- Inclusion-exclusion formula for `#(admissibleLists k α β ∪ admissibleLists k α₁ β₁)` across
all four intersection cases. -/
theorem card_union_admissibleLists {k : ℕ} {α β α₁ β₁ : Fin k}
    (hαβ : α ≠ β) (hα₁β₁ : α₁ ≠ β₁) (hne : (α, β) ≠ (α₁, β₁)) (hk : 4 ≤ k) :
    #(admissibleLists k α β ∪ admissibleLists k α₁ β₁) =
      2 * (k - 2).choose (k / 2 - 1) -
        (if α = β₁ ∨ β = α₁ then 0
        else if α = α₁ then (k - 3).choose (k / 2 - 1)
        else if β = β₁ then (k - 3).choose (k / 2 - 2)
        else (k - 4).choose (k / 2 - 2)) := by
  have hunion := Finset.card_union_add_card_inter (admissibleLists k α β)
    (admissibleLists k α₁ β₁)
  have hc1 := card_admissibleLists hαβ (by omega)
  have hc2 := card_admissibleLists hα₁β₁ (by omega)
  rw [← card_inter_admissibleLists hαβ hα₁β₁ hne hk]
  omega

/-- Concrete witness at `k = 6` for disjoint pairs `(3, 0)` and `(4, 1)` (`{3, 0} ∩ {4, 1} = ∅`):
`#(admissibleLists 6 3 0 ∩ admissibleLists 6 4 1) = 2` (namely `{2, 3, 4}` and `{3, 4, 5}`). -/
theorem card_inter_admissibleLists_six_disjoint_eq_two :
    #(admissibleLists 6 3 0 ∩ admissibleLists 6 4 1) = 2 := by
  decide

private lemma card_union_admissibleLists_of_mem_sdiff {k : ℕ} (hk : 4 ≤ k)
    {Lv : Finset (Fin k)} {α β α₁ β₁ : Fin k}
    (hα : α ∉ Lv) (hβ : β ∈ Lv) (hα₁ : α₁ ∉ Lv) (hβ₁ : β₁ ∈ Lv)
    (hne : (α, β) ≠ (α₁, β₁)) :
    #(admissibleLists k α β ∪ admissibleLists k α₁ β₁) =
      2 * (k - 2).choose (k / 2 - 1) -
        (if α = α₁ then (k - 3).choose (k / 2 - 1)
        else if β = β₁ then (k - 3).choose (k / 2 - 2)
        else (k - 4).choose (k / 2 - 2)) := by
  have hαβ : α ≠ β := fun h ↦ hα (h ▸ hβ)
  have hα₁β₁ : α₁ ≠ β₁ := fun h ↦ hα₁ (h ▸ hβ₁)
  have hcross1 : α ≠ β₁ := fun h ↦ hα (h ▸ hβ₁)
  have hcross2 : β ≠ α₁ := fun h ↦ hα₁ (h ▸ hβ)
  rw [card_union_admissibleLists hαβ hα₁β₁ hne hk]
  simp only [hcross1, hcross2, or_self, ↓reduceIte]

/-- At `k = 6` (`Δ = 9`), for any `Lv` and two distinct pairs `(α, β) ≠ (α₁, β₁)` in
`(univ \ Lv) ×ˢ Lv`, the union of their admissible lists has cardinality at least `9`. -/
theorem nine_le_card_union_admissibleLists_six {Lv : Finset (Fin 6)}
    {α β α₁ β₁ : Fin 6} (hα : α ∉ Lv) (hβ : β ∈ Lv) (hα₁ : α₁ ∉ Lv) (hβ₁ : β₁ ∈ Lv)
    (hne : (α, β) ≠ (α₁, β₁)) :
    9 ≤ #(admissibleLists 6 α β ∪ admissibleLists 6 α₁ β₁) := by
  rw [card_union_admissibleLists_of_mem_sdiff (by omega) hα hβ hα₁ hβ₁ hne]
  split_ifs <;> decide

/-- At `k = 6` (`Δ = 9`), for two distinct pairs `(α, β) ≠ (α₁, β₁)` in `(univ \ Lv) ×ˢ Lv`,
`#(admissibleLists 6 α β ∪ admissibleLists 6 α₁ β₁) = 9` holds if and only if `α = α₁ ∨ β = β₁`. -/
theorem card_union_admissibleLists_six_eq_nine_iff {Lv : Finset (Fin 6)}
    {α β α₁ β₁ : Fin 6} (hα : α ∉ Lv) (hβ : β ∈ Lv) (hα₁ : α₁ ∉ Lv) (hβ₁ : β₁ ∈ Lv)
    (hne : (α, β) ≠ (α₁, β₁)) :
    #(admissibleLists 6 α β ∪ admissibleLists 6 α₁ β₁) = 9 ↔ α = α₁ ∨ β = β₁ := by
  rw [card_union_admissibleLists_of_mem_sdiff (by omega) hα hβ hα₁ hβ₁ hne]
  by_cases h1 : α = α₁ <;> by_cases h2 : β = β₁ <;>
    simp only [h1, h2, ↓reduceIte, true_or, or_true, or_self] <;> decide

private lemma fourteen_le_card_union_admissibleLists_seven {Lv : Finset (Fin 7)}
    {α β α₁ β₁ : Fin 7} (hα : α ∉ Lv) (hβ : β ∈ Lv) (hα₁ : α₁ ∉ Lv) (hβ₁ : β₁ ∈ Lv)
    (hne : (α, β) ≠ (α₁, β₁)) :
    14 ≤ #(admissibleLists 7 α β ∪ admissibleLists 7 α₁ β₁) := by
  rw [card_union_admissibleLists_of_mem_sdiff (by omega) hα hβ hα₁ hβ₁ hne]
  split_ifs <;> decide

/-- Unified union lower bound `#(admissibleLists k α β ∪ admissibleLists k α₁ β₁) ≥ Δ + 1` for
all `Δ ≥ 7` with `Δ ≠ 9` and `⌈2 * √Δ⌉₊ = k`. -/
theorem delta_add_one_le_card_union_of_ceil_eq {Δ k : ℕ}
    (hk : ⌈2 * Real.sqrt Δ⌉₊ = k) (hΔ : 7 ≤ Δ) (hne9 : Δ ≠ 9)
    {Lv : Finset (Fin k)} {α β α₁ β₁ : Fin k}
    (hα : α ∉ Lv) (hβ : β ∈ Lv) (hα₁ : α₁ ∉ Lv) (hβ₁ : β₁ ∈ Lv)
    (hne : (α, β) ≠ (α₁, β₁)) :
    Δ + 1 ≤ #(admissibleLists k α β ∪ admissibleLists k α₁ β₁) := by
  by_cases h13 : 13 ≤ Δ
  · have hch : Δ + 1 ≤ (k - 2).choose (k / 2 - 1) := by
      simpa [hk] using delta_add_one_le_choose_of_ge_thirteen h13
    have hk8 : 8 ≤ k := by rw [← hk, le_ceil_two_sqrt_iff (by omega)]; omega
    have hαβ : α ≠ β := fun h ↦ hα (h ▸ hβ)
    have hc1 : #(admissibleLists k α β) = (k - 2).choose (k / 2 - 1) :=
      card_admissibleLists hαβ (by omega)
    exact hch.trans (hc1 ▸ Finset.card_le_card Finset.subset_union_left)
  · have hle12 : Δ ≤ 12 := by omega
    interval_cases Δ
    · have hk6 : k = 6 := hk.symm.trans ((ceil_two_sqrt_eq_iff (Δ := 7) (by omega)).mpr (by omega))
      subst hk6
      have h9 := nine_le_card_union_admissibleLists_six hα hβ hα₁ hβ₁ hne
      omega
    · have hk6 : k = 6 := hk.symm.trans ((ceil_two_sqrt_eq_iff (Δ := 8) (by omega)).mpr (by omega))
      subst hk6
      exact nine_le_card_union_admissibleLists_six hα hβ hα₁ hβ₁ hne
    · contradiction
    · have hk7 : k = 7 :=
        hk.symm.trans ((ceil_two_sqrt_eq_iff (Δ := 10) (by omega)).mpr (by omega))
      subst hk7
      have h14 := fourteen_le_card_union_admissibleLists_seven hα hβ hα₁ hβ₁ hne
      omega
    · have hk7 : k = 7 :=
        hk.symm.trans ((ceil_two_sqrt_eq_iff (Δ := 11) (by omega)).mpr (by omega))
      subst hk7
      have h14 := fourteen_le_card_union_admissibleLists_seven hα hβ hα₁ hβ₁ hne
      omega
    · have hk7 : k = 7 :=
        hk.symm.trans ((ceil_two_sqrt_eq_iff (Δ := 12) (by omega)).mpr (by omega))
      subst hk7
      have h14 := fourteen_le_card_union_admissibleLists_seven hα hβ hα₁ hβ₁ hne
      omega

/-- Inclusion-exclusion lower bound `#(admissibleLists k α β ∪ admissibleLists k α₁ β₁) ≥ Δ + 1`
for all `Δ ∈ {7, 8, 10, 11, 12}` with `k = ⌈2 * √Δ⌉₊` and distinct valid pairs from
`(univ \ Lv) ×ˢ Lv`. -/
theorem delta_add_one_le_card_union_admissibleLists {Δ : ℕ}
    (hΔ : Δ ∈ ({7, 8, 10, 11, 12} : Set ℕ)) {Lv : Finset (Fin ⌈2 * Real.sqrt Δ⌉₊)}
    {α β α₁ β₁ : Fin ⌈2 * Real.sqrt Δ⌉₊}
    (hα : α ∉ Lv) (hβ : β ∈ Lv) (hα₁ : α₁ ∉ Lv) (hβ₁ : β₁ ∈ Lv)
    (hne : (α, β) ≠ (α₁, β₁)) :
    Δ + 1 ≤ #(admissibleLists ⌈2 * Real.sqrt Δ⌉₊ α β ∪
      admissibleLists ⌈2 * Real.sqrt Δ⌉₊ α₁ β₁) := by
  have hge7 : 7 ≤ Δ := by rcases hΔ with rfl | rfl | rfl | rfl | rfl <;> omega
  have hne9 : Δ ≠ 9 := by rcases hΔ with rfl | rfl | rfl | rfl | rfl <;> omega
  exact delta_add_one_le_card_union_of_ceil_eq rfl hge7 hne9 hα hβ hα₁ hβ₁ hne

/-- At `k = 6` (`Δ = 9`), whenever two distinct pairs `p₁ ≠ p₂` in `(univ \ Lv) ×ˢ Lv` (`#Lv = 3`)
have admissible-list union `U` of cardinality `9` containing `rootList 6`, there exist two
distinct lists `L₁ ≠ L₂` in `U \ {rootList 6}` sharing a colour `γ ∈ (L₁ ∩ L₂) \ rootList 6` and
a colour `δ ∈ rootList 6 \ (L₁ ∪ L₂)`. -/
theorem exists_duplicate_pair_of_union_eq_nine {Lv : Finset (Fin 6)} (hLv : #Lv = 3)
    {p₁ p₂ : Fin 6 × Fin 6} (hp₁ : p₁ ∈ (Finset.univ \ Lv) ×ˢ Lv)
    (hp₂ : p₂ ∈ (Finset.univ \ Lv) ×ˢ Lv) (hne : p₁ ≠ p₂)
    (hcard : #(admissibleLists 6 p₁.1 p₁.2 ∪ admissibleLists 6 p₂.1 p₂.2) = 9)
    (hroot : rootList 6 ∈ admissibleLists 6 p₁.1 p₁.2 ∪ admissibleLists 6 p₂.1 p₂.2) :
    ∃ L₁ ∈ (admissibleLists 6 p₁.1 p₁.2 ∪ admissibleLists 6 p₂.1 p₂.2) \ {rootList 6},
    ∃ L₂ ∈ (admissibleLists 6 p₁.1 p₁.2 ∪ admissibleLists 6 p₂.1 p₂.2) \ {rootList 6},
      L₁ ≠ L₂ ∧ ∃ γ ∈ (L₁ ∩ L₂) \ rootList 6, ∃ δ ∈ rootList 6 \ (L₁ ∪ L₂), True := by
  have hdec :
      ∀ Lv' ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
      ∀ q₁ ∈ (Finset.univ \ Lv') ×ˢ Lv',
      ∀ q₂ ∈ (Finset.univ \ Lv') ×ˢ Lv',
        q₁ ≠ q₂ →
        #(admissibleLists 6 q₁.1 q₁.2 ∪ admissibleLists 6 q₂.1 q₂.2) = 9 →
        rootList 6 ∈ admissibleLists 6 q₁.1 q₁.2 ∪ admissibleLists 6 q₂.1 q₂.2 →
        ∃ L₁ ∈ (admissibleLists 6 q₁.1 q₁.2 ∪ admissibleLists 6 q₂.1 q₂.2) \ {rootList 6},
        ∃ L₂ ∈ (admissibleLists 6 q₁.1 q₁.2 ∪ admissibleLists 6 q₂.1 q₂.2) \ {rootList 6},
          L₁ ≠ L₂ ∧ ∃ γ ∈ (L₁ ∩ L₂) \ rootList 6, ∃ δ ∈ rootList 6 \ (L₁ ∪ L₂), True := by
    decide
  exact hdec Lv (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hLv⟩) p₁ hp₁ p₂ hp₂
    hne hcard hroot

/-! ### Root star initialization and BFS equivalence-class stage engine -/

/-- Concrete partial list-and-arc colouring state on a listed vertex subset `S` rooted at `w`. -/
structure BFSState {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (w : V) where
  /-- Currently listed vertex subset. -/
  S : Finset V
  /-- The root `w` belongs to `S`. -/
  w_mem : w ∈ S
  /-- Every neighbour of `w` belongs to `S`. -/
  neighbors_w_subset : G.neighborFinset w ⊆ S
  /-- Assigned colour list `L x ⊆ Fin k` for each vertex `x`. -/
  L : V → Finset (Fin k)
  /-- Current arc-colouring (valid on all arcs with both endpoints in `S`). -/
  c : G.toDigraph.arcSet → Fin k
  /-- Every listed vertex receives a list of cardinality `k / 2`. -/
  card_L : ∀ x ∈ S, #(L x) = k / 2
  /-- Set-difference list rule `(*)` holds on all arcs with both endpoints in `S`. -/
  mem_sdiff : ∀ ⦃x y : V⦄, x ∈ S → y ∈ S → (hxy : G.Adj x y) → c ⟨(x, y), hxy⟩ ∈ L y \ L x
  /-- The root `w` receives `rootList k`. -/
  w_list : L w = rootList k
  /-- Every colour in `rootList k` occurs on at least one incoming arc at `w`. -/
  w_incoming : ∀ col ∈ rootList k, ∃ u, ∃ hwu : G.Adj w u, c ⟨(u, w), hwu.symm⟩ = col
  /-- Opposite arc-colour pairs incident to `w` are pairwise distinct across `N_G(w)`. -/
  w_pairs_inj : ∀ ⦃u₁ u₂ : V⦄ (h₁ : G.Adj w u₁) (h₂ : G.Adj w u₂),
    c ⟨(w, u₁), h₁⟩ = c ⟨(w, u₂), h₂⟩ →
    c ⟨(u₁, w), h₁.symm⟩ = c ⟨(u₂, w), h₂.symm⟩ → u₁ = u₂
  /-- Any listed non-root vertex `x ≠ w` whose list equals `rootList k` has all its neighbours in
  `S` and has two distinct neighbours sharing the same opposite arc-colour pair. -/
  root_unique : ∀ x ∈ S, x ≠ w → L x = rootList k →
    G.neighborFinset x ⊆ S ∧ ∃ y₁ y₂ : V, ∃ h₁ : G.Adj x y₁, ∃ h₂ : G.Adj x y₂,
      y₁ ≠ y₂ ∧ c ⟨(x, y₁), h₁⟩ = c ⟨(x, y₂), h₂⟩ ∧
      c ⟨(y₁, x), h₁.symm⟩ = c ⟨(y₂, x), h₂.symm⟩
  /-- Every digraph automorphism fixing `w` and preserving `c` on `S`-internal arcs fixes `S`
  pointwise. -/
  fixes_S : ∀ φ : G.toDigraph.Iso G.toDigraph, φ w = w →
    (∀ ⦃x y : V⦄, x ∈ S → y ∈ S → φ x ∈ S → φ y ∈ S → (hxy : G.Adj x y) →
      c ⟨(φ x, φ y), φ.map_rel_iff.mpr hxy⟩ = c ⟨(x, y), hxy⟩) →
    ∀ x ∈ S, φ x = x

/-- When a `BFSState` covers `Finset.univ`, its colouring `c` is a distinguishing type I
`k`-arc-colouring of `G.toDigraph`. -/
theorem BFSState.distTypeIArcColorable_of_univ {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {w : V}
    (st : BFSState G k w) (hS : st.S = Finset.univ) :
    G.toDigraph.DistTypeIArcColorable k := by
  rw [Digraph.distTypeIArcColorable_iff]
  refine ⟨st.c, ?_, ?_⟩
  · exact G.toDigraph_isTypeIArcColoring_of_mem_sdiff st.L fun u v huv ↦
      st.mem_sdiff (hS ▸ Finset.mem_univ u) (hS ▸ Finset.mem_univ v) huv
  · rw [Digraph.isDistinguishingArcColoring_iff_forall_fixed]
    intro z
    rw [Digraph.isFixedByArcColoring_iff]
    intro φ hφ
    rw [Digraph.arcColoringPreservedBy_iff] at hφ
    have hφw : φ w = w := by
      by_contra hne
      set x := φ w
      have hsub : rootList k ⊆ st.L x := by
        intro col hcol
        obtain ⟨u, hwu, hc_eq⟩ := st.w_incoming col hcol
        have hadj : G.Adj (φ u) x := φ.map_rel_iff.mpr hwu.symm
        have hpres : st.c ⟨(φ u, x), hadj⟩ = col := (hφ hwu.symm).trans hc_eq
        have hmem := st.mem_sdiff (hS ▸ Finset.mem_univ (φ u)) (hS ▸ Finset.mem_univ x) hadj
        exact (Finset.mem_sdiff.mp (hpres ▸ hmem)).1
      have hLx : st.L x = rootList k :=
        (Finset.eq_of_subset_of_card_le hsub
          (by rw [st.card_L x (hS ▸ Finset.mem_univ x), card_rootList])).symm
      obtain ⟨_, y₁, y₂, h₁, h₂, hy_ne, heq₁, heq₂⟩ :=
        st.root_unique x (hS ▸ Finset.mem_univ x) hne hLx
      have hw₁ : G.Adj w (φ.symm y₁) := by
        have h' : G.Adj (φ.symm x) (φ.symm y₁) := φ.symm.map_rel_iff.mpr h₁
        simpa [x] using h'
      have hw₂ : G.Adj w (φ.symm y₂) := by
        have h' : G.Adj (φ.symm x) (φ.symm y₂) := φ.symm.map_rel_iff.mpr h₂
        simpa [x] using h'
      have hc_out₁ : st.c ⟨(w, φ.symm y₁), hw₁⟩ = st.c ⟨(x, y₁), h₁⟩ :=
        (hφ hw₁).symm.trans (congrArg st.c (Subtype.ext (Prod.ext rfl (φ.apply_symm_apply y₁))))
      have hc_out₂ : st.c ⟨(w, φ.symm y₂), hw₂⟩ = st.c ⟨(x, y₂), h₂⟩ :=
        (hφ hw₂).symm.trans (congrArg st.c (Subtype.ext (Prod.ext rfl (φ.apply_symm_apply y₂))))
      have hc_in₁ : st.c ⟨(φ.symm y₁, w), hw₁.symm⟩ = st.c ⟨(y₁, x), h₁.symm⟩ :=
        (hφ hw₁.symm).symm.trans
          (congrArg st.c (Subtype.ext (Prod.ext (φ.apply_symm_apply y₁) rfl)))
      have hc_in₂ : st.c ⟨(φ.symm y₂, w), hw₂.symm⟩ = st.c ⟨(y₂, x), h₂.symm⟩ :=
        (hφ hw₂.symm).symm.trans
          (congrArg st.c (Subtype.ext (Prod.ext (φ.apply_symm_apply y₂) rfl)))
      exact hy_ne (φ.symm.injective (st.w_pairs_inj hw₁ hw₂
        (hc_out₁.trans (heq₁.trans hc_out₂.symm))
        (hc_in₁.trans (heq₂.trans hc_in₂.symm))))
    exact st.fixes_S φ hφw (fun _ _ _ _ _ _ hxy ↦ hφ hxy) z (hS ▸ Finset.mem_univ z)

private lemma dite_pos {P : Prop} [Decidable P] {α : Sort*} {t : P → α} {e : ¬ P → α}
    (h : P) : dite P t e = t h := by
  split
  · rfl
  · contradiction

private lemma dite_neg {P : Prop} [Decidable P] {α : Sort*} {t : P → α} {e : ¬ P → α}
    (h : ¬ P) : dite P t e = e h := by
  split
  · contradiction
  · rfl

/-- Helper producing an injection `s → t` whenever `#s ≤ #t`. -/
noncomputable def finsetInjOfCardLe {α β : Type*} {s : Finset α} {t : Finset β}
    (h : #s ≤ #t) : {f : s → t // Function.Injective f} := by
  have hcard : Fintype.card s ≤ Fintype.card t := by simpa using h
  refine ⟨fun x ↦ (Fintype.equivFin t).symm (Fin.castLE hcard (Fintype.equivFin s x)), ?_⟩
  exact (Fintype.equivFin t).symm.injective.comp
    ((Fin.castLE_injective hcard).comp (Fintype.equivFin s).injective)

/-- Root-star initialization of `BFSState` on `insert w (G.neighborFinset w)` for a maximum-degree
root `w`. -/
noncomputable def BFSState.init {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {w : V}
    (hw : G.degree w = G.maxDegree) (hk2 : 2 ≤ k)
    (hk_prod : G.maxDegree ≤ (k - k / 2) * (k / 2))
    (hk_pred : (k / 2 - 1) * (k - k / 2) < G.maxDegree) :
    BFSState G k w := by
  let P : Finset (Fin k × Fin k) := (Finset.univ \ rootList k) ×ˢ rootList k
  have hcardP : #(G.neighborFinset w) ≤ #P := by
    rw [G.card_neighborFinset_eq_degree, hw, Finset.card_product, card_sdiff_rootList,
      card_rootList]
    exact hk_prod
  let emb := (finsetInjOfCardLe hcardP).1
  have hemb_inj : Function.Injective emb := (finsetInjOfCardLe hcardP).2
  let pairOf : ∀ u ∈ G.neighborFinset w, Fin k × Fin k := fun u hu ↦ (emb ⟨u, hu⟩).1
  have hp_mem : ∀ u (hu : u ∈ G.neighborFinset w), pairOf u hu ∈ P := fun u hu ↦ (emb ⟨u, hu⟩).2
  let L₀ : V → Finset (Fin k) := fun x ↦
    if x = w then rootList k
    else if hx : x ∈ G.neighborFinset w then
      insert (pairOf x hx).1 (rootList k \ {(pairOf x hx).2})
    else ∅
  have hL₀_w : L₀ w = rootList k := by simp [L₀]
  have hL₀_nbr : ∀ u (hu : u ∈ G.neighborFinset w),
      L₀ u = insert (pairOf u hu).1 (rootList k \ {(pairOf u hu).2}) := by
    intro u hu
    have hne : u ≠ w := fun h ↦ G.notMem_neighborFinset_self w (h ▸ hu)
    change (if u = w then rootList k else dite (u ∈ G.neighborFinset w) _ _) = _
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, dite_pos hu]
  have hL₀_card_nbr : ∀ u (hu : u ∈ G.neighborFinset w), #(L₀ u) = k / 2 := by
    intro u hu
    rw [hL₀_nbr u hu]
    have hp := Finset.mem_product.mp (hp_mem u hu)
    have hout : (pairOf u hu).1 ∉ rootList k := (Finset.mem_sdiff.mp hp.1).2
    have hin : (pairOf u hu).2 ∈ rootList k := hp.2
    have hnot : (pairOf u hu).1 ∉ rootList k \ {(pairOf u hu).2} :=
      fun h ↦ hout (Finset.sdiff_subset h)
    rw [Finset.card_insert_of_notMem hnot, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hin),
      card_rootList, Finset.card_singleton]
    omega
  have hL₀_ne_root : ∀ u (hu : u ∈ G.neighborFinset w), L₀ u ≠ rootList k := by
    intro u hu heq
    have hp := Finset.mem_product.mp (hp_mem u hu)
    have hout : (pairOf u hu).1 ∉ rootList k := (Finset.mem_sdiff.mp hp.1).2
    have hmem : (pairOf u hu).1 ∈ L₀ u := by rw [hL₀_nbr u hu]; exact Finset.mem_insert_self _ _
    exact hout (heq ▸ hmem)
  have hL₀_inj : ∀ u₁ (hu₁ : u₁ ∈ G.neighborFinset w) u₂ (hu₂ : u₂ ∈ G.neighborFinset w),
      L₀ u₁ = L₀ u₂ → u₁ = u₂ := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hp₁ := Finset.mem_product.mp (hp_mem u₁ hu₁)
    have hout₁ : (pairOf u₁ hu₁).1 ∉ rootList k := (Finset.mem_sdiff.mp hp₁.1).2
    have hin₁ : (pairOf u₁ hu₁).2 ∈ rootList k := hp₁.2
    have h1 : (pairOf u₁ hu₁).1 = (pairOf u₂ hu₂).1 := by
      have hm : (pairOf u₁ hu₁).1 ∈ L₀ u₂ := heq ▸ (by rw [hL₀_nbr u₁ hu₁]; simp)
      rw [hL₀_nbr u₂ hu₂, Finset.mem_insert] at hm
      exact hm.resolve_right fun h ↦ hout₁ (Finset.sdiff_subset h)
    have h2 : (pairOf u₁ hu₁).2 = (pairOf u₂ hu₂).2 := by
      have hnm : (pairOf u₁ hu₁).2 ∉ L₀ u₁ := by
        rw [hL₀_nbr u₁ hu₁, Finset.mem_insert]
        push Not
        exact ⟨fun h ↦ hout₁ (h ▸ hin₁), by simp⟩
      have hnm₂ : (pairOf u₁ hu₁).2 ∉ L₀ u₂ := heq ▸ hnm
      rw [hL₀_nbr u₂ hu₂, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at hnm₂
      push Not at hnm₂
      exact hnm₂.2 hin₁
    exact congrArg Subtype.val (hemb_inj (Subtype.ext (Prod.ext h1 h2)))
  let c₀ : G.toDigraph.arcSet → Fin k := fun e ↦
    if hx : e.1.1 = w then
      (pairOf e.1.2 ((G.mem_neighborFinset w e.1.2).mpr
        (by have hadj : G.Adj e.1.1 e.1.2 := e.2; exact hx ▸ hadj))).1
    else if hy : e.1.2 = w then
      (pairOf e.1.1 ((G.mem_neighborFinset w e.1.1).mpr
        (by have hadj : G.Adj e.1.1 e.1.2 := e.2; exact (hy ▸ hadj).symm))).2
    else if hne : (L₀ e.1.2 \ L₀ e.1.1).Nonempty then
      hne.choose
    else ⟨0, by omega⟩
  have hc₀_out : ∀ y (hy : G.Adj w y),
      c₀ ⟨(w, y), hy⟩ = (pairOf y ((G.mem_neighborFinset w y).mpr hy)).1 :=
    fun y hy ↦ dite_pos (P := w = w) rfl
  have hc₀_in : ∀ x (hx : G.Adj x w),
      c₀ ⟨(x, w), hx⟩ = (pairOf x ((G.mem_neighborFinset w x).mpr hx.symm)).2 := by
    intro x hx
    exact (dite_neg (P := x = w) hx.ne).trans (dite_pos (P := w = w) rfl)
  have hw_pairs : ∀ ⦃u₁ u₂ : V⦄ (h₁ : G.Adj w u₁) (h₂ : G.Adj w u₂),
      c₀ ⟨(w, u₁), h₁⟩ = c₀ ⟨(w, u₂), h₂⟩ →
      c₀ ⟨(u₁, w), h₁.symm⟩ = c₀ ⟨(u₂, w), h₂.symm⟩ → u₁ = u₂ := by
    intro u₁ u₂ h₁ h₂ hout hin
    rw [hc₀_out u₁ h₁, hc₀_out u₂ h₂] at hout
    rw [hc₀_in u₁ h₁.symm, hc₀_in u₂ h₂.symm] at hin
    exact congrArg Subtype.val (hemb_inj (Subtype.ext (Prod.ext hout hin)))
  refine
    { S := insert w (G.neighborFinset w)
      w_mem := Finset.mem_insert_self _ _
      neighbors_w_subset := Finset.subset_insert _ _
      L := L₀
      c := c₀
      card_L := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rw [hL₀_w, card_rootList]
        · exact hL₀_card_nbr x hx
      mem_sdiff := ?_
      w_list := hL₀_w
      w_incoming := ?_
      w_pairs_inj := hw_pairs
      root_unique := fun x hx hxw hLx ↦
        absurd hLx (hL₀_ne_root x ((Finset.mem_insert.mp hx).resolve_left hxw))
      fixes_S := ?_ }
  · intro x y hx hy hxy
    by_cases hxw : x = w
    · subst hxw
      have hy_nbr : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
      have hout : (pairOf y hy_nbr).1 ∉ rootList k :=
        (Finset.mem_sdiff.mp (Finset.mem_product.mp (hp_mem y hy_nbr)).1).2
      rw [hc₀_out y hxy, hL₀_w, hL₀_nbr y hy_nbr, Finset.mem_sdiff]
      exact ⟨Finset.mem_insert_self _ _, hout⟩
    · by_cases hyw : y = w
      · subst hyw
        have hx_nbr : x ∈ G.neighborFinset y := (G.mem_neighborFinset y x).mpr hxy.symm
        have hp := Finset.mem_product.mp (hp_mem x hx_nbr)
        have hout : (pairOf x hx_nbr).1 ∉ rootList k := (Finset.mem_sdiff.mp hp.1).2
        have hin : (pairOf x hx_nbr).2 ∈ rootList k := hp.2
        rw [hc₀_in x hxy, hL₀_w, hL₀_nbr x hx_nbr, Finset.mem_sdiff]
        refine ⟨hin, ?_⟩
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h ↦ hout (h ▸ hin), by simp⟩
      · have hx_nbr : x ∈ G.neighborFinset w := (Finset.mem_insert.mp hx).resolve_left hxw
        have hy_nbr : y ∈ G.neighborFinset w := (Finset.mem_insert.mp hy).resolve_left hyw
        have hLne : L₀ y ≠ L₀ x := fun heq ↦ hxy.ne (hL₀_inj y hy_nbr x hx_nbr heq).symm
        have hne_sdiff : (L₀ y \ L₀ x).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          exact hLne (Finset.eq_of_subset_of_card_le
            (Finset.sdiff_eq_empty_iff_subset.mp hemp)
            (by rw [hL₀_card_nbr x hx_nbr, hL₀_card_nbr y hy_nbr]))
        have hc_eq : c₀ ⟨(x, y), hxy⟩ = hne_sdiff.choose :=
          (dite_neg (P := x = w) hxw).trans
            ((dite_neg (P := y = w) hyw).trans (dite_pos hne_sdiff))
        exact hc_eq ▸ hne_sdiff.choose_spec
  · intro col hcol
    by_contra! hmiss
    let Q : Finset (Fin k × Fin k) := (Finset.univ \ rootList k) ×ˢ (rootList k \ {col})
    let f : V → Fin k × Fin k := fun u ↦
      if hu : u ∈ G.neighborFinset w then pairOf u hu else (⟨0, by omega⟩, ⟨0, by omega⟩)
    have hle : #(G.neighborFinset w) ≤ #Q := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro u hu
        rw [Finset.mem_coe] at hu ⊢
        have hf_eq : f u = pairOf u hu := dite_pos hu
        rw [hf_eq, Finset.mem_product]
        have hp := Finset.mem_product.mp (hp_mem u hu)
        refine ⟨hp.1, Finset.mem_sdiff.mpr ⟨hp.2, Finset.mem_singleton.not.mpr ?_⟩⟩
        have hadj : G.Adj w u := (G.mem_neighborFinset w u).mp hu
        have hc_eq := hc₀_in u hadj.symm
        exact hc_eq ▸ hmiss u hadj
      · intro u₁ hu₁ u₂ hu₂ heq
        rw [Finset.mem_coe] at hu₁ hu₂
        have hf₁ : f u₁ = pairOf u₁ hu₁ := dite_pos hu₁
        have hf₂ : f u₂ = pairOf u₂ hu₂ := dite_pos hu₂
        exact congrArg Subtype.val (hemb_inj (Subtype.ext (hf₁.symm.trans (heq.trans hf₂))))
    have hcard_Q : #Q = (k - k / 2) * (k / 2 - 1) := by
      rw [Finset.card_product, card_sdiff_rootList, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hcol), card_rootList,
        Finset.card_singleton]
    rw [G.card_neighborFinset_eq_degree, hw, hcard_Q, Nat.mul_comm] at hle
    omega
  · intro φ hφw hpres x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_nbr
    · exact hφw
    · have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp hx_nbr
      have hwφx : G.Adj w (φ x) := hφw ▸ (φ.map_rel_iff.mpr hwx)
      have hφx_mem : φ x ∈ insert w (G.neighborFinset w) :=
        Finset.mem_insert_of_mem ((G.mem_neighborFinset w (φ x)).mpr hwφx)
      have hw_mem : w ∈ insert w (G.neighborFinset w) := Finset.mem_insert_self _ _
      have hφw_mem : φ w ∈ insert w (G.neighborFinset w) := by rw [hφw]; exact hw_mem
      have hout : c₀ ⟨(w, φ x), hwφx⟩ = c₀ ⟨(w, x), hwx⟩ := by
        refine Eq.trans ?_ (hpres hw_mem hx hφw_mem hφx_mem hwx)
        exact congrArg c₀ (Subtype.ext (Prod.ext hφw.symm rfl))
      have hin : c₀ ⟨(φ x, w), hwφx.symm⟩ = c₀ ⟨(x, w), hwx.symm⟩ := by
        refine Eq.trans ?_ (hpres hx hw_mem hφx_mem hφw_mem hwx.symm)
        exact congrArg c₀ (Subtype.ext (Prod.ext rfl hφw.symm))
      exact hw_pairs hwφx hwx hout hin

@[simp] theorem BFSState.init_S {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {w : V}
    (hw : G.degree w = G.maxDegree) (hk2 : 2 ≤ k)
    (hk_prod : G.maxDegree ≤ (k - k / 2) * (k / 2))
    (hk_pred : (k / 2 - 1) * (k - k / 2) < G.maxDegree) :
    (BFSState.init G hw hk2 hk_prod hk_pred).S = insert w (G.neighborFinset w) := by
  unfold BFSState.init
  rfl

/-- Canonical root-star initialization of `BFSState` with `k = ⌈2 * √(G.maxDegree)⌉₊` for
`1 ≤ G.maxDegree`. -/
noncomputable def BFSState.initCeil {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V}
    (hw : G.degree w = G.maxDegree) (hΔ : 1 ≤ G.maxDegree) :
    BFSState G ⌈2 * Real.sqrt G.maxDegree⌉₊ w :=
  BFSState.init G hw
    (by rw [le_ceil_two_sqrt_iff (by omega)]; omega)
    (by rw [Nat.mul_comm]; exact le_half_mul_compl_ceil_two_sqrt G.maxDegree)
    (pred_half_mul_compl_lt_of_pos hΔ)

@[simp] theorem BFSState.initCeil_S {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V}
    (hw : G.degree w = G.maxDegree) (hΔ : 1 ≤ G.maxDegree) :
    (BFSState.initCeil G hw hΔ).S = insert w (G.neighborFinset w) := by
  unfold BFSState.initCeil
  exact BFSState.init_S G hw _ _ _

/-- Data of the next BFS parent `v ∈ S` and maximal unlisted child equivalence class `A` outside
`S`. -/
structure BFSStageSlice {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (S : Finset V) where
  /-- Parent vertex in `S` of minimum distance from `w` having an unlisted neighbour. -/
  v : V
  /-- Maximal equivalence class of unlisted children of `v` sharing degree and `S`-neighbourhood. -/
  A : Finset V
  /-- Common `S`-neighbourhood `N^L(A) = N_G(u) ∩ S` for all `u ∈ A`. -/
  NL : Finset V
  v_mem : v ∈ S
  v_ne_w : v ≠ w
  not_neighbors_v_subset : ¬ G.neighborFinset v ⊆ S
  dist_lt_mem_S : ∀ z : V, G.dist w z < G.dist w v → z ∈ S
  A_nonempty : A.Nonempty
  A_subset : A ⊆ G.neighborFinset v \ S
  disjoint_A_S : Disjoint A S
  card_sdiff_neighbors_v_le : #(G.neighborFinset v \ S) ≤ G.degree v - 1
  card_A_le : #A ≤ G.maxDegree - 1
  v_mem_NL : v ∈ NL
  NL_subset_S : NL ⊆ S
  w_notMem_NL : w ∉ NL
  neighbors_inter_S_eq : ∀ u ∈ A, G.neighborFinset u ∩ S = NL
  degree_eq : ∀ u₁ ∈ A, ∀ u₂ ∈ A, G.degree u₁ = G.degree u₂
  card_NL_add_card_inter_A_le : ∀ u ∈ A, #NL + #(G.neighborFinset u ∩ A) ≤ G.degree u
  map_mem_A : ∀ φ : G.toDigraph.Iso G.toDigraph, (∀ x ∈ S, φ x = x) → ∀ u ∈ A, φ u ∈ A

private lemma exists_adj_dist_lt {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {w z : V} (hd : 1 ≤ G.dist w z) : ∃ x : V, G.Adj z x ∧ G.dist w x < G.dist w z := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist z w
  rw [SimpleGraph.dist_comm] at hp
  cases p with
  | nil =>
    rw [SimpleGraph.dist_self] at hd
    omega
  | cons hzx q =>
    refine ⟨_, hzx, ?_⟩
    have hq : G.dist _ w ≤ q.length := G.dist_le q
    rw [SimpleGraph.dist_comm] at hq
    simp only [SimpleGraph.Walk.length_cons] at hp
    omega

private lemma walk_exists_step_out {V : Type*} {G : SimpleGraph V}
    {S : Finset V} : ∀ {x z : V} (_ : G.Walk x z), x ∈ S → z ∉ S →
      ∃ a ∈ S, ∃ b ∉ S, G.Adj a b
  | _, _, .nil, hx, hz => absurd hx hz
  | x, _, .cons (v := y) hxy q, hx, hz => by
    by_cases hy : y ∈ S
    · exact walk_exists_step_out q hy hz
    · exact ⟨x, hx, y, hy, hxy⟩

/-- Constructs the canonical `BFSStageSlice` from any non-full `BFSState` on a connected graph. -/
noncomputable def BFSState.nextSlice {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {w : V}
    (st : BFSState G k w) (hG : G.Connected) (hS : st.S ≠ Finset.univ) :
    BFSStageSlice G w st.S := by
  let frontier := st.S.filter (fun x ↦ ¬ G.neighborFinset x ⊆ st.S)
  have hfront : frontier.Nonempty := by
    have hcompl : (Finset.univ \ st.S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hS (Finset.eq_univ_of_forall fun z ↦ by
        by_contra hz
        exact Finset.notMem_empty z (hemp ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩))
    obtain ⟨z, hz⟩ := hcompl
    obtain ⟨p⟩ := hG w z
    obtain ⟨a, haS, b, hbS, hab⟩ := walk_exists_step_out p st.w_mem (Finset.mem_sdiff.mp hz).2
    exact ⟨a, Finset.mem_filter.mpr
      ⟨haS, fun hsub ↦ hbS (hsub ((G.mem_neighborFinset a b).mpr hab))⟩⟩
  have hmin := Finset.exists_min_image frontier (G.dist w) hfront
  let v := hmin.choose
  have hv_front : v ∈ frontier := hmin.choose_spec.1
  have hv_min : ∀ x ∈ frontier, G.dist w v ≤ G.dist w x := hmin.choose_spec.2
  have hv_mem : v ∈ st.S := (Finset.mem_filter.mp hv_front).1
  have hv_nsub : ¬ G.neighborFinset v ⊆ st.S := (Finset.mem_filter.mp hv_front).2
  have hv_ne_w : v ≠ w := fun h ↦ hv_nsub (by rw [h]; exact st.neighbors_w_subset)
  have hball : ∀ d : ℕ, ∀ z : V, G.dist w z = d → d < G.dist w v → z ∈ st.S := fun d ↦
    Nat.strongRecOn (motive := fun m ↦ ∀ z : V, G.dist w z = m → m < G.dist w v → z ∈ st.S) d
      fun m ih z hdz hm ↦ by
        by_cases hm0 : m = 0
        · have hzw : w = z := hG.dist_eq_zero_iff.mp (hdz.trans hm0)
          exact hzw ▸ st.w_mem
        · obtain ⟨x, hzx, hdx⟩ := exists_adj_dist_lt hG (by omega : 1 ≤ G.dist w z)
          have hxS : x ∈ st.S := ih (G.dist w x) (by omega) x rfl (by omega)
          have hx_sub : G.neighborFinset x ⊆ st.S := by
            by_contra hx_nsub
            have hle := hv_min x (Finset.mem_filter.mpr ⟨hxS, hx_nsub⟩)
            omega
          exact hx_sub ((G.mem_neighborFinset x z).mpr hzx.symm)
  have hdist_lt : ∀ z : V, G.dist w z < G.dist w v → z ∈ st.S :=
    fun z hz ↦ hball (G.dist w z) z rfl hz
  have hsdiff_le : #(G.neighborFinset v \ st.S) ≤ G.degree v - 1 := by
    have hdv_pos : 1 ≤ G.dist w v := by
      by_contra! h0
      exact hv_ne_w (hG.dist_eq_zero_iff.mp (by omega)).symm
    obtain ⟨p_pred, hvp, hdp⟩ := exists_adj_dist_lt hG hdv_pos
    have hp_mem : p_pred ∈ st.S := hdist_lt p_pred hdp
    have hsub : G.neighborFinset v \ st.S ⊆ G.neighborFinset v \ {p_pred} := by
      intro y hy
      rw [Finset.mem_sdiff] at hy ⊢
      exact ⟨hy.1, Finset.mem_singleton.not.mpr fun h ↦ hy.2 (h ▸ hp_mem)⟩
    calc
      #(G.neighborFinset v \ st.S) ≤ #(G.neighborFinset v \ {p_pred}) :=
        Finset.card_le_card hsub
      _ = G.degree v - 1 := by
        rw [Finset.card_sdiff,
          Finset.inter_eq_left.mpr
            (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset v p_pred).mpr hvp)),
          G.card_neighborFinset_eq_degree, Finset.card_singleton]
  have hsdiff_ne : (G.neighborFinset v \ st.S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    exact fun hemp ↦ hv_nsub (Finset.sdiff_eq_empty_iff_subset.mp hemp)
  let u₀ := hsdiff_ne.choose
  have hu₀ : u₀ ∈ G.neighborFinset v \ st.S := hsdiff_ne.choose_spec
  let NL := G.neighborFinset u₀ ∩ st.S
  let A := (G.neighborFinset v \ st.S).filter
    (fun u ↦ G.degree u = G.degree u₀ ∧ G.neighborFinset u ∩ st.S = NL)
  have hu₀A : u₀ ∈ A := Finset.mem_filter.mpr ⟨hu₀, rfl, rfl⟩
  have hA_sub : A ⊆ G.neighborFinset v \ st.S := Finset.filter_subset _ _
  have hdisj : Disjoint A st.S := by
    rw [Finset.disjoint_left]
    exact fun u huA huS ↦ (Finset.mem_sdiff.mp (hA_sub huA)).2 huS
  refine
    { v := v
      A := A
      NL := NL
      v_mem := hv_mem
      v_ne_w := hv_ne_w
      not_neighbors_v_subset := hv_nsub
      dist_lt_mem_S := hdist_lt
      A_nonempty := ⟨u₀, hu₀A⟩
      A_subset := hA_sub
      disjoint_A_S := hdisj
      card_sdiff_neighbors_v_le := hsdiff_le
      card_A_le := by
        have h1 := (Finset.card_le_card hA_sub).trans hsdiff_le
        have h2 := G.degree_le_maxDegree v
        omega
      v_mem_NL := Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset u₀ v).mpr
          ((G.mem_neighborFinset v u₀).mp (Finset.mem_sdiff.mp hu₀).1).symm, hv_mem⟩
      NL_subset_S := Finset.inter_subset_right
      w_notMem_NL := fun hwNL ↦
        (Finset.mem_sdiff.mp hu₀).2 (st.neighbors_w_subset
          ((G.mem_neighborFinset w u₀).mpr
            ((G.mem_neighborFinset u₀ w).mp (Finset.mem_inter.mp hwNL).1).symm))
      neighbors_inter_S_eq := fun u hu ↦ (Finset.mem_filter.mp hu).2.2
      degree_eq := fun u₁ hu₁ u₂ hu₂ ↦
        (Finset.mem_filter.mp hu₁).2.1.trans (Finset.mem_filter.mp hu₂).2.1.symm
      card_NL_add_card_inter_A_le := ?_
      map_mem_A := ?_ }
  · intro u hu
    have hNLeq : NL = G.neighborFinset u ∩ st.S := ((Finset.mem_filter.mp hu).2.2).symm
    have hdisj_inter : Disjoint (G.neighborFinset u ∩ st.S) (G.neighborFinset u ∩ A) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hz2).2 (Finset.mem_inter.mp hz1).2
    have hle := Finset.card_le_card
      (Finset.union_subset (s := G.neighborFinset u ∩ st.S)
        (t := G.neighborFinset u ∩ A) Finset.inter_subset_left Finset.inter_subset_left)
    rw [Finset.card_union_of_disjoint hdisj_inter, ← hNLeq,
      G.card_neighborFinset_eq_degree] at hle
    exact hle
  · intro φ hfixS u hu
    have hu_mem := Finset.mem_filter.mp hu
    have hu_sdiff := Finset.mem_sdiff.mp hu_mem.1
    have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu_sdiff.1
    have hv_fix : φ v = v := hfixS v hv_mem
    have hvφu : G.Adj v (φ u) := hv_fix ▸ (φ.map_rel_iff.mpr hvu)
    have hφu_notS : φ u ∉ st.S := fun hmem ↦
      hu_sdiff.2 (φ.injective (hfixS (φ u) hmem) ▸ hmem)
    have hdeg_eq : G.degree (φ u) = G.degree u := by
      rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ ↦ φ.symm y) ?_ ?_ ?_
      · intro y hy
        rw [G.mem_neighborFinset] at hy ⊢
        simpa using (φ.symm.map_rel_iff.mpr hy : G.Adj (φ.symm (φ u)) (φ.symm y))
      · exact fun _ _ _ _ heq ↦ φ.symm.injective heq
      · intro z hz
        refine ⟨φ z, ?_, φ.symm_apply_apply z⟩
        rw [G.mem_neighborFinset] at hz ⊢
        exact φ.map_rel_iff.mpr hz
    have hinter_eq : G.neighborFinset (φ u) ∩ st.S = NL := by
      rw [← hu_mem.2.2]
      ext z
      simp only [Finset.mem_inter, G.mem_neighborFinset]
      refine ⟨fun ⟨hadj, hzS⟩ ↦ ⟨?_, hzS⟩, fun ⟨hadj, hzS⟩ ↦ ⟨?_, hzS⟩⟩
      · exact φ.map_rel_iff.mp (by simpa [hfixS z hzS] using hadj)
      · simpa [hfixS z hzS] using (φ.map_rel_iff.mpr hadj)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v (φ u)).mpr hvφu, hφu_notS⟩,
        hdeg_eq.trans hu_mem.2.1, hinter_eq⟩

/-- General stage-extension constructor on `st.S ∪ slice.A` preserving `st.L` and `st.c` on
`st.S`. -/
def BFSState.extend {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {w : V}
    (st : BFSState G k w) (slice : BFSStageSlice G w st.S)
    (L' : V → Finset (Fin k)) (c' : G.toDigraph.arcSet → Fin k)
    (hL_old : ∀ x ∈ st.S, L' x = st.L x)
    (hc_old : ∀ ⦃x y : V⦄, x ∈ st.S → y ∈ st.S → (hxy : G.Adj x y) →
      c' ⟨(x, y), hxy⟩ = st.c ⟨(x, y), hxy⟩)
    (hcard_A : ∀ u ∈ slice.A, #(L' u) = k / 2)
    (hsdiff_SA : ∀ ⦃z u : V⦄, z ∈ slice.NL → u ∈ slice.A → (hzu : G.Adj z u) →
      c' ⟨(z, u), hzu⟩ ∈ L' u \ L' z ∧ c' ⟨(u, z), hzu.symm⟩ ∈ L' z \ L' u)
    (hsdiff_AA : ∀ ⦃u₁ u₂ : V⦄, u₁ ∈ slice.A → u₂ ∈ slice.A → (hu : G.Adj u₁ u₂) →
      c' ⟨(u₁, u₂), hu⟩ ∈ L' u₂ \ L' u₁)
    (hroot_A : ∀ u ∈ slice.A, L' u = rootList k →
      G.neighborFinset u ⊆ st.S ∪ slice.A ∧
      ∃ y₁ y₂ : V, ∃ h₁ : G.Adj u y₁, ∃ h₂ : G.Adj u y₂,
        y₁ ≠ y₂ ∧ c' ⟨(u, y₁), h₁⟩ = c' ⟨(u, y₂), h₂⟩ ∧
        c' ⟨(y₁, u), h₁.symm⟩ = c' ⟨(y₂, u), h₂.symm⟩)
    (hfix_A : ∀ ⦃u₁ u₂ : V⦄, u₁ ∈ slice.A → u₂ ∈ slice.A →
      (∀ z ∈ slice.NL, ∀ h₁ : G.Adj z u₁, ∀ h₂ : G.Adj z u₂,
        c' ⟨(z, u₁), h₁⟩ = c' ⟨(z, u₂), h₂⟩ ∧
        c' ⟨(u₁, z), h₁.symm⟩ = c' ⟨(u₂, z), h₂.symm⟩) → u₁ = u₂) :
    BFSState G k w where
  S := st.S ∪ slice.A
  w_mem := Finset.mem_union_left _ st.w_mem
  neighbors_w_subset := st.neighbors_w_subset.trans Finset.subset_union_left
  L := L'
  c := c'
  card_L x hx := by
    rcases Finset.mem_union.mp hx with hxS | hxA
    · rw [hL_old x hxS]; exact st.card_L x hxS
    · exact hcard_A x hxA
  mem_sdiff x y hx hy hxy := by
    rcases Finset.mem_union.mp hx with hxS | hxA <;>
    rcases Finset.mem_union.mp hy with hyS | hyA
    · rw [hc_old hxS hyS hxy, hL_old x hxS, hL_old y hyS]
      exact st.mem_sdiff hxS hyS hxy
    · have hxNL : x ∈ slice.NL := by
        rw [← slice.neighbors_inter_S_eq y hyA]
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr hxy.symm, hxS⟩
      exact (hsdiff_SA hxNL hyA hxy).1
    · have hyNL : y ∈ slice.NL := by
        rw [← slice.neighbors_inter_S_eq x hxA]
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, hyS⟩
      exact (hsdiff_SA hyNL hxA hxy.symm).2
    · exact hsdiff_AA hxA hyA hxy
  w_list := (hL_old w st.w_mem).trans st.w_list
  w_incoming col hcol := by
    obtain ⟨u, hwu, hc_eq⟩ := st.w_incoming col hcol
    have huS : u ∈ st.S := st.neighbors_w_subset ((G.mem_neighborFinset w u).mpr hwu)
    exact ⟨u, hwu, (hc_old huS st.w_mem hwu.symm).trans hc_eq⟩
  w_pairs_inj u₁ u₂ h₁ h₂ hout hin := by
    have hu₁ : u₁ ∈ st.S := st.neighbors_w_subset ((G.mem_neighborFinset w u₁).mpr h₁)
    have hu₂ : u₂ ∈ st.S := st.neighbors_w_subset ((G.mem_neighborFinset w u₂).mpr h₂)
    exact st.w_pairs_inj h₁ h₂
      ((hc_old st.w_mem hu₁ h₁).symm.trans (hout.trans (hc_old st.w_mem hu₂ h₂)))
      ((hc_old hu₁ st.w_mem h₁.symm).symm.trans (hin.trans (hc_old hu₂ st.w_mem h₂.symm)))
  root_unique x hx hxw hLx := by
    rcases Finset.mem_union.mp hx with hxS | hxA
    · obtain ⟨hsub, y₁, y₂, h₁, h₂, hne, ho, hi⟩ :=
        st.root_unique x hxS hxw ((hL_old x hxS).symm.trans hLx)
      have hy₁ : y₁ ∈ st.S := hsub ((G.mem_neighborFinset x y₁).mpr h₁)
      have hy₂ : y₂ ∈ st.S := hsub ((G.mem_neighborFinset x y₂).mpr h₂)
      refine ⟨hsub.trans Finset.subset_union_left, y₁, y₂, h₁, h₂, hne, ?_, ?_⟩
      · exact (hc_old hxS hy₁ h₁).trans (ho.trans (hc_old hxS hy₂ h₂).symm)
      · exact (hc_old hy₁ hxS h₁.symm).trans (hi.trans (hc_old hy₂ hxS h₂.symm).symm)
    · exact hroot_A x hxA hLx
  fixes_S φ hφw hpres x hx := by
    have hfixS : ∀ z ∈ st.S, φ z = z := by
      refine st.fixes_S φ hφw fun a b ha hb hφa hφb hab ↦ ?_
      have h1 := hc_old hφa hφb (φ.map_rel_iff.mpr hab)
      have h2 := hc_old ha hb hab
      have h3 := hpres (Finset.mem_union_left _ ha) (Finset.mem_union_left _ hb)
        (Finset.mem_union_left _ hφa) (Finset.mem_union_left _ hφb) hab
      exact h1.symm.trans (h3.trans h2)
    rcases Finset.mem_union.mp hx with hxS | hxA
    · exact hfixS x hxS
    · have hφxA : φ x ∈ slice.A := slice.map_mem_A φ hfixS x hxA
      refine hfix_A hφxA hxA fun z hzNL h₁ h₂ ↦ ?_
      have hzS : z ∈ st.S := slice.NL_subset_S hzNL
      have hz_fix : φ z = z := hfixS z hzS
      have hφz_mem : φ z ∈ st.S ∪ slice.A := by
        rw [hz_fix]; exact Finset.mem_union_left _ hzS
      have hout : c' ⟨(z, φ x), h₁⟩ = c' ⟨(z, x), h₂⟩ := by
        refine Eq.trans ?_ (hpres (Finset.mem_union_left _ hzS) (Finset.mem_union_right _ hxA)
          hφz_mem (Finset.mem_union_right _ hφxA) h₂)
        exact congrArg c' (Subtype.ext (Prod.ext hz_fix.symm rfl))
      have hin : c' ⟨(φ x, z), h₁.symm⟩ = c' ⟨(x, z), h₂.symm⟩ := by
        refine Eq.trans ?_ (hpres (Finset.mem_union_right _ hxA) (Finset.mem_union_left _ hzS)
          (Finset.mem_union_right _ hφxA) hφz_mem h₂.symm)
        exact congrArg c' (Subtype.ext (Prod.ext rfl hz_fix.symm))
      exact ⟨hout, hin⟩

@[simp] theorem BFSState.extend_S {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {w : V}
    (st : BFSState G k w) (slice : BFSStageSlice G w st.S)
    (L' : V → Finset (Fin k)) (c' : G.toDigraph.arcSet → Fin k)
    (hL_old hc_old hcard_A hsdiff_SA hsdiff_AA hroot_A hfix_A) :
    (st.extend slice L' c' hL_old hc_old hcard_A hsdiff_SA hsdiff_AA hroot_A hfix_A).S =
      st.S ∪ slice.A := by
  unfold BFSState.extend
  rfl

theorem BFSState.lt_card_extend_S {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {w : V}
    (st : BFSState G k w) (slice : BFSStageSlice G w st.S) :
    #st.S < #(st.S ∪ slice.A) := by
  rw [Finset.card_union_of_disjoint slice.disjoint_A_S.symm]
  have hpos : 0 < #slice.A := Finset.card_pos.mpr slice.A_nonempty
  omega

/-- Simplified `(*)` stage-extension helper when every `u ∈ slice.A` receives `L_A u ≠ rootList k`
distinct from its neighbours' lists and is uniquely determined by its arc-colour pairs to
`slice.NL` (reused across `Δ ∈ {3, 4, 5, 6}` as well). -/
noncomputable def BFSState.extendSimple {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {w : V}
    (st : BFSState G k w) (slice : BFSStageSlice G w st.S) (hk1 : 1 ≤ k)
    (L_A : V → Finset (Fin k))
    (c_out c_in : V → V → Fin k)
    (hcard_A : ∀ u ∈ slice.A, #(L_A u) = k / 2)
    (hne_root : ∀ u ∈ slice.A, L_A u ≠ rootList k)
    (hc_out : ∀ z ∈ slice.NL, ∀ u ∈ slice.A, c_out z u ∈ L_A u \ st.L z)
    (hc_in : ∀ z ∈ slice.NL, ∀ u ∈ slice.A, c_in u z ∈ st.L z \ L_A u)
    (hadj_A : ∀ u₁ ∈ slice.A, ∀ u₂ ∈ slice.A, G.Adj u₁ u₂ → L_A u₁ ≠ L_A u₂)
    (hfix : ∀ u₁ ∈ slice.A, ∀ u₂ ∈ slice.A,
      (∀ z ∈ slice.NL, c_out z u₁ = c_out z u₂ ∧ c_in u₁ z = c_in u₂ z) → u₁ = u₂) :
    BFSState G k w := by
  let L' : V → Finset (Fin k) := fun x ↦ if x ∈ st.S then st.L x else L_A x
  have hL_S : ∀ x ∈ st.S, L' x = st.L x := fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h
  have hL_A : ∀ u ∈ slice.A, L' u = L_A u := fun u hu ↦
    ite_eq_right_iff.mpr fun hxS ↦ absurd hxS (Finset.disjoint_left.mp slice.disjoint_A_S hu)
  let c' : G.toDigraph.arcSet → Fin k := fun e ↦
    if e.1.1 ∈ st.S ∧ e.1.2 ∈ st.S then st.c e
    else if e.1.1 ∈ slice.NL ∧ e.1.2 ∈ slice.A then c_out e.1.1 e.1.2
    else if e.1.1 ∈ slice.A ∧ e.1.2 ∈ slice.NL then c_in e.1.1 e.1.2
    else if hne : (L' e.1.2 \ L' e.1.1).Nonempty then hne.choose
    else ⟨0, by omega⟩
  refine st.extend slice L' c' hL_S
    (fun x y hx hy hxy ↦ ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx, hy⟩ h)
    (fun u hu ↦ by rw [hL_A u hu]; exact hcard_A u hu) ?_ ?_ ?_ ?_
  · intro z u hzNL huA hzu
    have hzS : z ∈ st.S := slice.NL_subset_S hzNL
    have hu_notS : u ∉ st.S := Finset.disjoint_left.mp slice.disjoint_A_S huA
    have hz_notA : z ∉ slice.A := Finset.disjoint_right.mp slice.disjoint_A_S hzS
    have ho : c' ⟨(z, u), hzu⟩ = c_out z u := by simp [c', hzS, hu_notS, hzNL, huA]
    have hi : c' ⟨(u, z), hzu.symm⟩ = c_in u z := by
      simp [c', hu_notS, hzS, hz_notA, huA, hzNL]
    rw [ho, hi, hL_S z hzS, hL_A u huA]
    exact ⟨hc_out z hzNL u huA, hc_in z hzNL u huA⟩
  · intro u₁ u₂ hu₁ hu₂ hu
    have hu₁_notS : u₁ ∉ st.S := Finset.disjoint_left.mp slice.disjoint_A_S hu₁
    have hu₂_notS : u₂ ∉ st.S := Finset.disjoint_left.mp slice.disjoint_A_S hu₂
    have hu₁_notNL : u₁ ∉ slice.NL := fun h ↦ hu₁_notS (slice.NL_subset_S h)
    have hu₂_notNL : u₂ ∉ slice.NL := fun h ↦ hu₂_notS (slice.NL_subset_S h)
    have hne : (L' u₂ \ L' u₁).Nonempty := by
      rw [hL_A u₁ hu₁, hL_A u₂ hu₂, Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hadj_A u₂ hu₂ u₁ hu₁ hu.symm
        (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          (by rw [hcard_A u₁ hu₁, hcard_A u₂ hu₂]))
    have hc_eq : c' ⟨(u₁, u₂), hu⟩ = hne.choose := by
      simp [c', hu₁_notS, hu₂_notS, hu₁_notNL, hu₂_notNL, hne]
    exact hc_eq ▸ hne.choose_spec
  · intro u hu hLu
    rw [hL_A u hu] at hLu
    exact absurd hLu (hne_root u hu)
  · intro u₁ u₂ hu₁ hu₂ hprof
    refine hfix u₁ hu₁ u₂ hu₂ fun z hzNL ↦ ?_
    have hzS : z ∈ st.S := slice.NL_subset_S hzNL
    have hu₁_notS : u₁ ∉ st.S := Finset.disjoint_left.mp slice.disjoint_A_S hu₁
    have hu₂_notS : u₂ ∉ st.S := Finset.disjoint_left.mp slice.disjoint_A_S hu₂
    have hz_notA : z ∉ slice.A := Finset.disjoint_right.mp slice.disjoint_A_S hzS
    have h₁ : G.Adj z u₁ := by
      have hm : z ∈ G.neighborFinset u₁ ∩ st.S := (slice.neighbors_inter_S_eq u₁ hu₁).symm ▸ hzNL
      exact ((G.mem_neighborFinset u₁ z).mp (Finset.mem_inter.mp hm).1).symm
    have h₂ : G.Adj z u₂ := by
      have hm : z ∈ G.neighborFinset u₂ ∩ st.S := (slice.neighbors_inter_S_eq u₂ hu₂).symm ▸ hzNL
      exact ((G.mem_neighborFinset u₂ z).mp (Finset.mem_inter.mp hm).1).symm
    have hp := hprof z hzNL h₁ h₂
    have ho₁ : c' ⟨(z, u₁), h₁⟩ = c_out z u₁ := by simp [c', hzS, hu₁_notS, hzNL, hu₁]
    have ho₂ : c' ⟨(z, u₂), h₂⟩ = c_out z u₂ := by simp [c', hzS, hu₂_notS, hzNL, hu₂]
    have hi₁ : c' ⟨(u₁, z), h₁.symm⟩ = c_in u₁ z := by
      simp [c', hu₁_notS, hzS, hz_notA, hu₁, hzNL]
    have hi₂ : c' ⟨(u₂, z), h₂.symm⟩ = c_in u₂ z := by
      simp [c', hu₂_notS, hzS, hz_notA, hu₂, hzNL]
    exact ⟨ho₁.symm.trans (hp.1.trans ho₂), hi₁.symm.trans (hp.2.trans hi₂)⟩

@[simp] theorem BFSState.extendSimple_S {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {w : V}
    (st : BFSState G k w) (slice : BFSStageSlice G w st.S) (hk1 : 1 ≤ k)
    (L_A : V → Finset (Fin k)) (c_out c_in : V → V → Fin k)
    (hcard_A hne_root hc_out hc_in hadj_A hfix) :
    (st.extendSimple slice hk1 L_A c_out c_in hcard_A hne_root hc_out hc_in hadj_A hfix).S =
      st.S ∪ slice.A := by
  unfold BFSState.extendSimple
  exact BFSState.extend_S _ _ _ _ _ _ _ _ _ _ _

/-- Stage-by-stage BFS induction principle: if every non-full `BFSState` admits another `BFSState`
with strictly more listed vertices, then a full `BFSState` (`S = Finset.univ`) exists. -/
theorem BFSState.exists_univ_of_step {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {w : V}
    (st₀ : BFSState G k w)
    (hstep : ∀ st : BFSState G k w, st.S ≠ Finset.univ →
      ∃ st' : BFSState G k w, #st.S < #st'.S) :
    ∃ st : BFSState G k w, st.S = Finset.univ := by
  have hind : ∀ rem : ℕ, ∀ st : BFSState G k w, Fintype.card V - #st.S ≤ rem →
      ∃ st_f : BFSState G k w, st_f.S = Finset.univ := by
    intro rem
    induction rem with
    | zero =>
      intro st hrem
      have hcard : #st.S = Fintype.card V := by
        have hle : #st.S ≤ Fintype.card V := st.S.card_le_univ
        omega
      exact ⟨st, Finset.eq_univ_of_card st.S hcard⟩
    | succ rem ih =>
      intro st hrem
      by_cases hS : st.S = Finset.univ
      · exact ⟨st, hS⟩
      · obtain ⟨st', hlt⟩ := hstep st hS
        have hle : #st'.S ≤ Fintype.card V := st'.S.card_le_univ
        exact ih st' (by omega)
  exact hind (Fintype.card V - #st₀.S) st₀ le_rfl

/-- Corollary of `BFSState.exists_univ_of_step` yielding `G.toDigraph.DistTypeIArcColorable k`
directly. -/
theorem BFSState.distTypeIArcColorable_of_step {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {w : V}
    (st₀ : BFSState G k w)
    (hstep : ∀ st : BFSState G k w, st.S ≠ Finset.univ →
      ∃ st' : BFSState G k w, #st.S < #st'.S) :
    G.toDigraph.DistTypeIArcColorable k := by
  obtain ⟨st_f, hS⟩ := BFSState.exists_univ_of_step st₀ hstep
  exact st_f.distTypeIArcColorable_of_univ hS

end Papers.arxiv_2506_13979
