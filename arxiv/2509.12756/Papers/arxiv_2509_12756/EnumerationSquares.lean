module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Mehiri, Mohammed L. Nadji, "The
   Power Contamination Problem on Grids Revisited: Optimality, Combinatorics, and Links to
   Integer Sequences", arXiv:2509.12756, https://arxiv.org/abs/2509.12756. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12756.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm

/-!
# Sections 5.3 & 5.4: Odd Square Grids, Permutations, General Bounds, and Extensions

This module formalizes Subsections 5.3 and 5.4 (`main.tex:3517-6029`) of El-Mehdi Mehiri and
Mohammed L. Nadji, *"The Power Contamination Problem on Grids Revisited: Optimality,
Combinatorics, and Links to Integer Sequences"* (`arXiv:2509.12756`), under standard Lean axioms.

## Main declarations

- **Permutation pattern preliminaries and concrete subsequence examples**:
  `exPerm1573462`, `exPerm43125`, `exPerm35124`, `example1_subseq5362_eq_perm3241`,
  `example1_perm3241_le_1573462`, `example1_1573462_avoids_perm3142`,
  `example1_43125_avoids_perm2413`, `example1_perm2413_le_35124`,
  `example1_embeddingCount_perm2413_43125`, `example1_embeddingCount_perm2413_35124`.
- **Odd-square permutation correspondence**:
  `oddSquarePermFinset`, `oddSquarePermFinset_injective`, `optimal_odd_square_row_col_unique`,
  `optimal_odd_square_eq_oddSquarePermFinset`, `optimalPowerContamCount_odd_square_eq_card_perm`.
- **Large Schröder pattern-avoidance verifications on small odd squares**:
  `isPowerContaminatingFinset_oddSquarePermFinset_five`, `optimalPowerContamCount_five_five`,
  `isPowerContaminatingFinset_oddSquarePermFinset_seven_iff`,
  `optimalPowerContamCount_seven_seven`.
- **General upper bounds and right-column extension mechanisms**:
  `optimalPowerContamCount_odd_le_pow`, `optimalPowerContamCount_odd_square_le_min`,
  `embedLeftSubgrid`, `restrictLeftSubgrid`, `extendOptimalRight`, `extendOptimalRight_injective`,
  `isOptimalPowerContamFinset_extendOptimalRight`, `mul_optimalPowerContamCount_sub_two_le`,
  `fig12Solution`, `isOptimalPowerContamFinset_fig12Solution`,
  `not_isPowerContaminatingFinset_restrictLeftSubgrid_fig12Solution`,
  `exists_optimal_not_contaminating_restrictLeftSubgrid`, `mul_optimalPowerContamCount_sub_two_lt`.

## Source correspondence

`main.tex`:
- Definition 1 (`main.tex:3527-3530`): reused directly from
  `PaperLib.Combinatorics.PermutationPattern` (`PatternPerm`, `≤`, `PatternPerm.Avoids`,
  `Equiv.Perm.ContainsPattern`, `Equiv.Perm.AvoidsPattern`).
- Example 1 & Table 1 (`\label{tab:subsequences-images}`, `main.tex:3532-3560`):
  `exPerm1573462`, `exPerm43125`, `exPerm35124`, `example1_subseq5362_eq_perm3241`,
  `example1_perm3241_le_1573462`, `example1_1573462_avoids_perm3142`,
  `example1_43125_avoids_perm2413`, `example1_perm2413_le_35124`,
  `example1_embeddingCount_perm2413_43125`, `example1_embeddingCount_perm2413_35124`.
- Proposition 9 (`\label{prop:odd-square-permutations}`, `main.tex:3567-3587`):
  `oddSquarePermFinset`, `oddSquarePermFinset_injective`, `optimal_odd_square_row_col_unique`,
  `optimal_odd_square_eq_oddSquarePermFinset`.
- Conjecture 3 (`\label{conj:schroder}`, `main.tex:3591-3620`, Figure 11
  `\label{fig:solutions_of_7_by_7}`, Table 2 `\label{tab:sol_of_7_7}`, `main.tex:5870-5889`):
  canonical predicate `Combinatorics.Grid.PowerContamOddSquareSchroderConjecture` (with $k = 1$ in
  `Combinatorics.Grid.optimalPowerContamCount_three_three`), plus
  `optimalPowerContamCount_odd_square_eq_card_perm`,
  `isPowerContaminatingFinset_oddSquarePermFinset_five`, `optimalPowerContamCount_five_five`,
  `isPowerContaminatingFinset_oddSquarePermFinset_seven_iff`,
  `optimalPowerContamCount_seven_seven`.
- Proposition 10 (`\label{prop:odd-m-upper-bound}`, `main.tex:5895-5914`):
  `optimalPowerContamCount_odd_le_pow`.
- Proposition 11 (`\label{prop:square-upper-bounds}`, `main.tex:5917-5941`):
  `optimalPowerContamCount_odd_square_le_min`.
- Proposition 12 & Figure 12 (`\label{fig:solution_for_n3_m5}`, `main.tex:5947-6009`):
  `embedLeftSubgrid`, `restrictLeftSubgrid`, `extendOptimalRight`, `extendOptimalRight_injective`,
  `isOptimalPowerContamFinset_extendOptimalRight`, `mul_optimalPowerContamCount_sub_two_le`,
  `fig12Solution`, `isOptimalPowerContamFinset_fig12Solution`,
  `not_isPowerContaminatingFinset_restrictLeftSubgrid_fig12Solution`,
  `exists_optimal_not_contaminating_restrictLeftSubgrid`, `mul_optimalPowerContamCount_sub_two_lt`.

## Formalization notes

- In Example 1 (`main.tex:3532`), the prose states that `3142` is contained in `1573462` via the
  subsequence `5362`. Ranking `(5, 3, 6, 2)` by relative order yields `3241` rather than `3142`
  (`example1_subseq5362_eq_perm3241`, `example1_perm3241_le_1573462`), and `1573462` in fact avoids
  `3142` altogether (`example1_1573462_avoids_perm3142`). All remaining claims of Example 1 and
  Table 1 (`43125` and `35124` with respect to `2413`) hold verbatim.
-/

public section

namespace Papers.arxiv_2509_12756

open Combinatorics.Grid

/-! ### Internal Bitmask Evaluator and Structural/Contamination-Number Helpers -/

section PrivateHelpers

private def cellBitIdx {n m : ℕ} (u : Fin n × Fin m) : ℕ :=
  u.1.val * m + u.2.val

private lemma cellBitIdx_injective (n m : ℕ) : Function.Injective (@cellBitIdx n m) := by
  rintro ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩ heq
  dsimp [cellBitIdx] at heq
  have hm : 0 < m := by omega
  have hdiv1 : (m * i₁ + j₁) / m = i₁ := by
    rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hj₁, add_zero]
  have hdiv2 : (m * i₂ + j₂) / m = i₂ := by
    rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hj₂, add_zero]
  have heq' : m * i₁ + j₁ = m * i₂ + j₂ := by
    rwa [mul_comm m i₁, mul_comm m i₂]
  have hi : i₁ = i₂ := by rw [← hdiv1, heq', hdiv2]
  subst hi
  exact Prod.ext rfl (Fin.ext (by dsimp; omega))

private def listToMask {n m : ℕ} (L : List (Fin n × Fin m)) : ℕ :=
  L.foldr (fun u acc ↦ 2 ^ cellBitIdx u ||| acc) 0

private lemma testBit_listToMask {n m : ℕ} (L : List (Fin n × Fin m)) (u : Fin n × Fin m) :
    (listToMask L).testBit (cellBitIdx u) = decide (u ∈ L) := by
  induction L with
  | nil => simp [listToMask]
  | cons a tl ih =>
    rw [listToMask, List.foldr_cons, Nat.testBit_or, Nat.testBit_two_pow, ← listToMask, ih]
    have heq : decide (cellBitIdx a = cellBitIdx u) = decide (u = a) :=
      decide_eq_decide.mpr ⟨fun h ↦ (cellBitIdx_injective n m h).symm, fun h ↦ h ▸ rfl⟩
    rw [heq]
    simp

private def localCellsList (n m : ℕ) : List (Fin n × Fin m) :=
  (List.finRange n).flatMap fun i ↦ (List.finRange m).map fun j ↦ (i, j)

private lemma mem_localCellsList (n m : ℕ) (u : Fin n × Fin m) : u ∈ localCellsList n m := by
  rcases u with ⟨i, j⟩
  simp [localCellsList]

private def maskStep (n m : ℕ) (mask : ℕ) : ℕ :=
  let p : Fin n × Fin m → Bool := fun u ↦ mask.testBit (cellBitIdx u)
  (localCellsList n m).foldr
    (fun u acc ↦ if p u || gridHasRuleBool p u then 2 ^ cellBitIdx u ||| acc else acc) 0

private lemma testBit_foldr_cells {n m : ℕ} (cs : List (Fin n × Fin m))
    (q : Fin n × Fin m → Bool) (u : Fin n × Fin m) :
    (cs.foldr (fun v acc ↦ if q v then 2 ^ cellBitIdx v ||| acc else acc) 0).testBit
        (cellBitIdx u) =
      (decide (u ∈ cs) && q u) := by
  induction cs with
  | nil => simp
  | cons v tl ih =>
    dsimp only [List.foldr_cons]
    by_cases huv : u = v
    · subst huv
      cases hqv : q u <;> simp [hqv, ih]
    · have hne : cellBitIdx v ≠ cellBitIdx u := fun h ↦ huv (cellBitIdx_injective n m h).symm
      cases hqv : q v <;> simp [huv, hne, ih]

private lemma testBit_maskStep {n m : ℕ} (mask : ℕ) (u : Fin n × Fin m) :
    (maskStep n m mask).testBit (cellBitIdx u) =
      gridContamStepBool (fun x ↦ mask.testBit (cellBitIdx x)) u := by
  let p : Fin n × Fin m → Bool := fun x ↦ mask.testBit (cellBitIdx x)
  change ((localCellsList n m).foldr
      (fun v acc ↦ if p v || gridHasRuleBool p v then 2 ^ cellBitIdx v ||| acc else acc) 0).testBit
      (cellBitIdx u) = (p u || gridHasRuleBool p u)
  rw [testBit_foldr_cells]
  simp [mem_localCellsList n m u]

private def maskIter (n m : ℕ) : ℕ → ℕ → ℕ
  | 0, mask => mask
  | t + 1, mask =>
    let next := maskStep n m mask
    if next == mask then mask else maskIter n m t next

private lemma maskIter_eq_iterate (n m t : ℕ) (mask : ℕ) :
    maskIter n m t mask = ((maskStep n m)^[t]) mask := by
  induction t generalizing mask with
  | zero => rfl
  | succ t ih =>
    dsimp [maskIter]
    by_cases hfix : maskStep n m mask = mask
    · have hbeq : (maskStep n m mask == mask) = true := beq_iff_eq.mpr hfix
      rw [hbeq]
      simp only [↓reduceIte]
      symm
      clear ih
      induction t with
      | zero => exact hfix
      | succ k ihk => rw [Function.iterate_succ_apply', ihk, hfix]
    · have hbeq : (maskStep n m mask == mask) = false := beq_false_of_ne hfix
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, ih]

private lemma testBit_iterate_maskStep {n m : ℕ} (L : List (Fin n × Fin m)) (t : ℕ) :
    ∀ u, (((maskStep n m)^[t]) (listToMask L)).testBit (cellBitIdx u) =
      (gridContamStepBool^[t]) (fun x ↦ decide (x ∈ L)) u := by
  induction t with
  | zero => exact testBit_listToMask L
  | succ t ih =>
    intro u
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', testBit_maskStep]
    have hfun : (fun x ↦ (((maskStep n m)^[t]) (listToMask L)).testBit (cellBitIdx x)) =
        (gridContamStepBool^[t]) (fun x ↦ decide (x ∈ L)) := funext ih
    rw [hfun]

private def fastGridContamBool (n m : ℕ) (L : List (Fin n × Fin m)) : Bool :=
  let finalMask := maskIter n m (n * m) (listToMask L)
  (List.finRange n).all fun i ↦ (List.finRange m).all fun j ↦ finalMask.testBit (cellBitIdx (i, j))

private lemma fastGridContamBool_iff_finset {n m : ℕ} (L : List (Fin n × Fin m)) :
    fastGridContamBool n m L = true ↔ IsPowerContaminatingFinset L.toFinset := by
  rw [← gridContaminatesBool_finset_iff]
  have hpred : (fun x ↦ decide (x ∈ L.toFinset)) = (fun x ↦ decide (x ∈ L)) := by
    ext x; simp
  rw [hpred]
  have heq : fastGridContamBool n m L = gridContaminatesBool (fun x ↦ decide (x ∈ L)) := by
    change ((List.finRange n).all fun i ↦ (List.finRange m).all fun j ↦
        (maskIter n m (n * m) (listToMask L)).testBit (cellBitIdx (i, j))) =
      ((List.finRange n).all fun i ↦ (List.finRange m).all fun j ↦
        ((gridContamStepBool^[n * m]) (fun x ↦ decide (x ∈ L))) (i, j))
    rw [maskIter_eq_iterate]
    simp only [testBit_iterate_maskStep]
  rw [heq]

private lemma gridSubgridEmbed_eq {n m n' m' : ℕ} (r₀ c₀ : ℕ) (hr : r₀ + n' ≤ n)
    (hc : c₀ + m' ≤ m) (u : Fin n' × Fin m') :
    gridSubgridEmbed r₀ c₀ hr hc u =
      (⟨r₀ + u.1.val, by omega⟩, ⟨c₀ + u.2.val, by omega⟩) := by
  ext <;> simp

private lemma col_step_of_threatened {n m : ℕ} {u v w : Fin n × Fin m}
    (h : IsPowerThreatenedBy u v w) :
    ((v.2 : ℤ) - u.2).natAbs ≤ 1 ∧ ((w.2 : ℤ) - u.2).natAbs ≤ 1 := by
  rcases isPowerThreatenedBy_iff_rulePair.mp h with hr | hr <;>
  · rw [isPowerContamRulePair_def] at hr
    rcases hr with c | c | c | c | c | c | c | c <;> omega

private lemma not_contaminating_of_clean_col_zero {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {S : Set (Fin n × Fin m)} (hclean : ∀ i : Fin n, (i, ⟨0, by omega⟩) ∉ S) :
    ¬ IsPowerContaminatingSet S := by
  intro hS
  let T : Set (Fin n × Fin m) := { u | 0 < u.2.val }
  have hST : S ⊆ T := fun u hu ↦ by
    change 0 < u.2.val
    by_contra h0
    have hj : u.2 = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    exact hclean u.1 (hj ▸ hu)
  have hclosed : IsPowerContamClosed T := (isPowerContamClosed_def T).mpr fun u v w hv hw hth ↦ by
    have hb := (isPowerThreatenedBy_bounding_box hth).2.2.1
    change 0 < v.2.val at hv
    change 0 < w.2.val at hw
    change 0 < u.2.val
    omega
  have hmem : (⟨0, by omega⟩, ⟨0, by omega⟩) ∈ T :=
    powerContamClosure_minimal hST hclosed (isPowerContaminatingSet_iff_forall.mp hS _)
  change 0 < 0 at hmem
  omega

private lemma not_contaminating_of_clean_col_last {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {S : Set (Fin n × Fin m)} (hclean : ∀ i : Fin n, (i, ⟨m - 1, by omega⟩) ∉ S) :
    ¬ IsPowerContaminatingSet S := by
  intro hS
  let T : Set (Fin n × Fin m) := { u | u.2.val < m - 1 }
  have hST : S ⊆ T := fun u hu ↦ by
    change u.2.val < m - 1
    have hlt := u.2.isLt
    by_contra hge
    have hj : u.2 = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    exact hclean u.1 (hj ▸ hu)
  have hclosed : IsPowerContamClosed T := (isPowerContamClosed_def T).mpr fun u v w hv hw hth ↦ by
    have hb := (isPowerThreatenedBy_bounding_box hth).2.2.2
    change v.2.val < m - 1 at hv
    change w.2.val < m - 1 at hw
    change u.2.val < m - 1
    omega
  have hmem : (⟨0, by omega⟩, ⟨m - 1, by omega⟩) ∈ T :=
    powerContamClosure_minimal hST hclosed (isPowerContaminatingSet_iff_forall.mp hS _)
  change m - 1 < m - 1 at hmem
  omega

private lemma not_contaminating_of_empty_row_last {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {S : Set (Fin n × Fin m)} (hempty : ∀ j : Fin m, (⟨n - 1, by omega⟩, j) ∉ S) :
    ¬ IsPowerContaminatingSet S := by
  intro hS
  let T : Set (Fin n × Fin m) := { u | u.1.val < n - 1 }
  have hST : S ⊆ T := fun u hu ↦ by
    change u.1.val < n - 1
    have hlt := u.1.isLt
    by_contra hge
    have hi : u.1 = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    exact hempty u.2 (hi ▸ hu)
  have hclosed : IsPowerContamClosed T := (isPowerContamClosed_def T).mpr fun u v w hv hw hth ↦ by
    have hb := (isPowerThreatenedBy_bounding_box hth).2.1
    change v.1.val < n - 1 at hv
    change w.1.val < n - 1 at hw
    change u.1.val < n - 1
    omega
  have hmem : (⟨n - 1, by omega⟩, ⟨0, by omega⟩) ∈ T :=
    powerContamClosure_minimal hST hclosed (isPowerContaminatingSet_iff_forall.mp hS _)
  change n - 1 < n - 1 at hmem
  omega

private lemma not_contaminating_of_two_clean_cols {n m j : ℕ} (hn : 1 ≤ n) (hj : j + 1 < m)
    {S : Set (Fin n × Fin m)}
    (hc1 : ∀ i : Fin n, (i, ⟨j, by omega⟩) ∉ S)
    (hc2 : ∀ i : Fin n, (i, ⟨j + 1, hj⟩) ∉ S) :
    ¬ IsPowerContaminatingSet S := by
  intro hS
  let T : Set (Fin n × Fin m) := { u | u.2.val ≠ j ∧ u.2.val ≠ j + 1 }
  have hST : S ⊆ T := fun u hu ↦ by
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · have heq : u.2 = ⟨j, by omega⟩ := Fin.ext h1
      exact hc1 u.1 (heq ▸ hu)
    · have heq : u.2 = ⟨j + 1, hj⟩ := Fin.ext h2
      exact hc2 u.1 (heq ▸ hu)
  have hclosed : IsPowerContamClosed T := (isPowerContamClosed_def T).mpr fun u v w hv hw hth ↦ by
    have hb := isPowerThreatenedBy_bounding_box hth
    have hc := col_step_of_threatened hth
    change v.2.val ≠ j ∧ v.2.val ≠ j + 1 at hv
    change w.2.val ≠ j ∧ w.2.val ≠ j + 1 at hw
    change u.2.val ≠ j ∧ u.2.val ≠ j + 1
    omega
  have hmem : (⟨0, by omega⟩, ⟨j, by omega⟩) ∈ T :=
    powerContamClosure_minimal hST hclosed (isPowerContaminatingSet_iff_forall.mp hS _)
  exact hmem.1 rfl

private lemma odd_cols_card_and_parity {k : ℕ} {P : Finset (Fin (2 * k + 1))}
    (h0 : ⟨0, by omega⟩ ∈ P) (hlast : ⟨2 * k, by omega⟩ ∈ P)
    (hadj : ∀ j : ℕ, (hj : j + 1 < 2 * k + 1) → ⟨j, by omega⟩ ∈ P ∨ ⟨j + 1, hj⟩ ∈ P) :
    k + 1 ≤ P.card ∧
      (P.card = k + 1 → ∀ (t : ℕ) (ht : t ≤ k), (⟨2 * t, by omega⟩ : Fin (2 * k + 1)) ∈ P) := by
  let pick : Fin (k + 1) → { x // x ∈ P } := fun t ↦
    have := t.isLt
    if ht : t.val < k then
      if hmem : (⟨2 * t.val, by omega⟩ : Fin (2 * k + 1)) ∈ P then
        ⟨⟨2 * t.val, by omega⟩, hmem⟩
      else
        ⟨⟨2 * t.val + 1, by omega⟩, (hadj (2 * t.val) (by omega)).resolve_left hmem⟩
    else
      ⟨⟨2 * k, by omega⟩, hlast⟩
  have hdiv : ∀ t : Fin (k + 1), (pick t).1.val / 2 = t.val := fun t ↦ by
    have ht_lt := t.isLt
    dsimp [pick]
    split_ifs <;> (dsimp; omega)
  have hinj : Function.Injective pick := fun t₁ t₂ heq ↦ Fin.ext <| by
    have h1 := hdiv t₁
    have h2 := hdiv t₂
    rw [heq] at h1
    exact h1.symm.trans h2
  have hcard_ge : k + 1 ≤ P.card := by
    have hle := Fintype.card_le_of_injective pick hinj
    simpa [Fintype.card_coe] using hle
  refine ⟨hcard_ge, fun hcard_eq ↦ ?_⟩
  have hbij : Function.Bijective pick :=
    (Fintype.bijective_iff_injective_and_card pick).mpr ⟨hinj, by simp [hcard_eq]⟩
  have hpair_excl : ∀ x ∈ P, ∀ y ∈ P, x.val / 2 = y.val / 2 → x = y := by
    intro x hx y hy hxy
    obtain ⟨t₁, ht₁⟩ := hbij.2 ⟨x, hx⟩
    obtain ⟨t₂, ht₂⟩ := hbij.2 ⟨y, hy⟩
    have d1 : x.val / 2 = t₁.val := by
      have h := hdiv t₁
      rwa [ht₁] at h
    have d2 : y.val / 2 = t₂.val := by
      have h := hdiv t₂
      rwa [ht₂] at h
    have ht_eq : t₁ = t₂ := Fin.ext (by omega)
    subst ht_eq
    exact congrArg Subtype.val (ht₁.symm.trans ht₂)
  intro t ht
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    have heven : (⟨2 * t, by omega⟩ : Fin (2 * k + 1)) ∈ P := ih (by omega)
    have hodd_not : (⟨2 * t + 1, by omega⟩ : Fin (2 * k + 1)) ∉ P := fun hodd ↦ by
      have heq := hpair_excl ⟨2 * t, by omega⟩ heven ⟨2 * t + 1, by omega⟩ hodd (by dsimp; omega)
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega
    simpa [Nat.mul_add] using (hadj (2 * t + 1) (by omega)).resolve_left hodd_not

private lemma nonempty_cols_props_of_contaminating {n k : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin n × Fin (2 * k + 1))} (hS : IsPowerContaminatingFinset S) :
    ⟨0, by omega⟩ ∈ S.image Prod.snd ∧
      ⟨2 * k, by omega⟩ ∈ S.image Prod.snd ∧
      ∀ j : ℕ, (hj : j + 1 < 2 * k + 1) →
        ⟨j, by omega⟩ ∈ S.image Prod.snd ∨ ⟨j + 1, hj⟩ ∈ S.image Prod.snd := by
  have hS_set : IsPowerContaminatingSet (S : Set (Fin n × Fin (2 * k + 1))) :=
    (isPowerContaminatingFinset_iff_coe S).mp hS
  refine ⟨?_, ?_, fun j hj ↦ ?_⟩
  · by_contra h0
    refine not_contaminating_of_clean_col_zero hn (by omega) (fun i hi ↦ h0 ?_) hS_set
    exact Finset.mem_image.mpr ⟨(i, ⟨0, by omega⟩), hi, rfl⟩
  · by_contra hlast
    refine not_contaminating_of_clean_col_last hn (by omega) (fun i hi ↦ hlast ?_) hS_set
    have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    exact Finset.mem_image.mpr ⟨(i, ⟨2 * k, by omega⟩), by simpa [hsub] using hi, rfl⟩
  · by_contra hboth
    push Not at hboth
    refine not_contaminating_of_two_clean_cols hn hj (fun i hi ↦ hboth.1 ?_)
      (fun i hi ↦ hboth.2 ?_) hS_set
    · exact Finset.mem_image.mpr ⟨(i, ⟨j, by omega⟩), hi, rfl⟩
    · exact Finset.mem_image.mpr ⟨(i, ⟨j + 1, hj⟩), hi, rfl⟩

private lemma card_odd_width_contaminating_ge {n k : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin n × Fin (2 * k + 1))} (hS : IsPowerContaminatingFinset S) :
    k + 1 ≤ S.card := by
  obtain ⟨h0, hlast, hadj⟩ := nonempty_cols_props_of_contaminating hn hS
  exact (odd_cols_card_and_parity h0 hlast hadj).1.trans Finset.card_image_le

private lemma eq_oddColWordFinset_of_contaminating_of_card {n k : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin n × Fin (2 * k + 1))} (hS : IsPowerContaminatingFinset S)
    (hcard : S.card = k + 1) :
    ∃! w : Fin (k + 1) → Fin n, S = oddColWordFinset w := by
  obtain ⟨h0, hlast, hadj⟩ := nonempty_cols_props_of_contaminating hn hS
  have hP := odd_cols_card_and_parity h0 hlast hadj
  have hP_card : (S.image Prod.snd).card = k + 1 :=
    le_antisymm (Finset.card_image_le.trans_eq hcard) hP.1
  have hall : ∀ t : Fin (k + 1), ∃ r : Fin n, (r, ⟨2 * t.val, by omega⟩) ∈ S := fun t ↦ by
    have hmem := hP.2 hP_card t.val (by omega)
    rcases Finset.mem_image.mp hmem with ⟨⟨r, c⟩, hrc, hc⟩
    exact ⟨r, hc ▸ hrc⟩
  let w : Fin (k + 1) → Fin n := fun t ↦ Classical.choose (hall t)
  have hw_sub : oddColWordFinset w ⊆ S := by
    intro u hu
    rcases mem_oddColWordFinset.mp hu with ⟨t, rfl⟩
    exact Classical.choose_spec (hall t)
  have hw_eq : S = oddColWordFinset w :=
    (Finset.eq_of_subset_of_card_le hw_sub (by rw [hcard, card_oddColWordFinset])).symm
  refine ⟨w, hw_eq, fun w' hw' ↦ funext fun t ↦ ?_⟩
  have hmem : (w' t, ⟨2 * t.val, by omega⟩) ∈ oddColWordFinset w := by
    rw [← Finset.ext_iff.mp hw_eq, Finset.ext_iff.mp hw', mem_oddColWordFinset]
    exact ⟨t, rfl⟩
  rcases mem_oddColWordFinset.mp hmem with ⟨t₀, ht₀⟩
  have ht_eq : t = t₀ := Fin.ext (by have := Fin.mk.inj (Prod.mk.inj ht₀).2; omega)
  subst ht_eq
  exact (Prod.mk.inj ht₀).1

private lemma full_col_propagate_right {n m j : ℕ} (hj : j + 1 < m) {S : Set (Fin n × Fin m)}
    (hfull : ∀ i : Fin n, (i, ⟨j, by omega⟩) ∈ powerContamClosure n m S)
    {r : Fin n} (hr : (r, ⟨j + 1, hj⟩) ∈ powerContamClosure n m S) :
    ∀ i : Fin n, (i, ⟨j + 1, hj⟩) ∈ powerContamClosure n m S := by
  have hdown : ∀ d : ℕ, (hd : r.val + d < n) →
      (⟨r.val + d, hd⟩, ⟨j + 1, hj⟩) ∈ powerContamClosure n m S := by
    intro d
    induction d with
    | zero => intro hd; simpa using hr
    | succ d ih =>
      intro hd
      refine mem_powerContamClosure_of_rulePair (hfull ⟨r.val + d + 1, hd⟩)
        (ih (by omega)) ?_
      rw [isPowerContamRulePair_def]
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega, rfl⟩
  have hup : ∀ d : ℕ, (hd : d ≤ r.val) →
      (⟨r.val - d, by omega⟩, ⟨j + 1, hj⟩) ∈ powerContamClosure n m S := by
    intro d
    induction d with
    | zero => intro _; simpa using hr
    | succ d ih =>
      intro hd
      refine mem_powerContamClosure_of_rulePair (hfull ⟨r.val - (d + 1), by omega⟩)
        (ih (by omega)) ?_
      rw [isPowerContamRulePair_def]
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega, rfl⟩
  intro i
  by_cases hle : r.val ≤ i.val
  · have h := hdown (i.val - r.val) (by omega)
    convert h using 2
    ext; dsimp; omega
  · have h := hup (r.val - i.val) (by omega)
    convert h using 2
    ext; dsimp; omega

private lemma full_col_propagate_left {n m j : ℕ} (hj : j + 1 < m) {S : Set (Fin n × Fin m)}
    (hfull : ∀ i : Fin n, (i, ⟨j + 1, hj⟩) ∈ powerContamClosure n m S)
    {r : Fin n} (hr : (r, ⟨j, by omega⟩) ∈ powerContamClosure n m S) :
    ∀ i : Fin n, (i, ⟨j, by omega⟩) ∈ powerContamClosure n m S := by
  have hdown : ∀ d : ℕ, (hd : r.val + d < n) →
      (⟨r.val + d, hd⟩, ⟨j, by omega⟩) ∈ powerContamClosure n m S := by
    intro d
    induction d with
    | zero => intro hd; simpa using hr
    | succ d ih =>
      intro hd
      refine mem_powerContamClosure_of_rulePair (ih (by omega))
        (hfull ⟨r.val + d + 1, hd⟩) ?_
      rw [isPowerContamRulePair_def]
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        ⟨by dsimp; omega, rfl, rfl, rfl⟩
  have hup : ∀ d : ℕ, (hd : d ≤ r.val) →
      (⟨r.val - d, by omega⟩, ⟨j, by omega⟩) ∈ powerContamClosure n m S := by
    intro d
    induction d with
    | zero => intro _; simpa using hr
    | succ d ih =>
      intro hd
      refine mem_powerContamClosure_of_rulePair (ih (by omega))
        (hfull ⟨r.val - (d + 1), by omega⟩) ?_
      rw [isPowerContamRulePair_def]
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inl ⟨by dsimp; omega, rfl, rfl, rfl⟩
  intro i
  by_cases hle : r.val ≤ i.val
  · have h := hdown (i.val - r.val) (by omega)
    convert h using 2
    ext; dsimp; omega
  · have h := hup (r.val - i.val) (by omega)
    convert h using 2
    ext; dsimp; omega

private lemma isPowerContaminatingSet_diag3 :
    IsPowerContaminatingSet ({((0 : Fin 3), (0 : Fin 3)), ((2 : Fin 3), (2 : Fin 3))} :
      Set (Fin 3 × Fin 3)) := by
  let L : List (Fin 3 × Fin 3) := [(0, 0), (2, 2)]
  have hfin : IsPowerContaminatingFinset L.toFinset :=
    (fastGridContamBool_iff_finset L).mp (by decide)
  rw [isPowerContaminatingFinset_iff_coe] at hfin
  convert hfin using 1
  ext u
  simp [L]

private lemma block3x3_of_diag_corners {n m r₀ c₀ : ℕ} (hr : r₀ + 3 ≤ n) (hc : c₀ + 3 ≤ m)
    {S : Set (Fin n × Fin m)}
    (h00 : (⟨r₀, by omega⟩, ⟨c₀, by omega⟩) ∈ powerContamClosure n m S)
    (h22 : (⟨r₀ + 2, by omega⟩, ⟨c₀ + 2, by omega⟩) ∈ powerContamClosure n m S)
    {dr dc : ℕ} (hdr : dr < 3) (hdc : dc < 3) :
    (⟨r₀ + dr, by omega⟩, ⟨c₀ + dc, by omega⟩) ∈ powerContamClosure n m S := by
  have himg : gridSubgridEmbed r₀ c₀ hr hc ''
      ({((0 : Fin 3), (0 : Fin 3)), ((2 : Fin 3), (2 : Fin 3))} : Set (Fin 3 × Fin 3)) ⊆
      powerContamClosure n m S := by
    rintro _ ⟨u, hu, rfl⟩
    rw [gridSubgridEmbed_eq]
    rcases hu with rfl | rfl
    · convert h00 using 2
    · convert h22 using 2
  have hmem := range_subgridEmbed_subset_powerContamClosure r₀ c₀ hr hc
    isPowerContaminatingSet_diag3 himg ⟨(⟨dr, hdr⟩, ⟨dc, hdc⟩), rfl⟩
  rwa [gridSubgridEmbed_eq] at hmem

private lemma isPowerContaminatingSet_mainDiagonal_local {m : ℕ} (hm : 3 ≤ m) :
    IsPowerContaminatingSet (mainDiagonal m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine isPowerContaminatingSet_diag3.mono ?_
    rintro u (rfl | rfl) <;> simp
  | succ m hm ih =>
    rw [isPowerContaminatingSet_iff_forall]
    have hsub : ∀ (i j : ℕ) (hi : i < m) (hj : j < m),
        (⟨i, by omega⟩, ⟨j, by omega⟩) ∈
          powerContamClosure (m + 1) (m + 1) (mainDiagonal (m + 1)) :=
      fun i j hi hj ↦ by
        have himg : gridSubgridEmbed 0 0 (by omega) (by omega) '' mainDiagonal m ⊆
            powerContamClosure (m + 1) (m + 1) (mainDiagonal (m + 1)) := by
          rintro _ ⟨⟨a, b⟩, hab, rfl⟩
          rw [mem_mainDiagonal] at hab
          dsimp at hab
          subst hab
          rw [gridSubgridEmbed_eq]
          exact subset_powerContamClosure _ (by simp)
        have hmem := range_subgridEmbed_subset_powerContamClosure 0 0
          (by omega) (by omega) ih himg ⟨(⟨i, hi⟩, ⟨j, hj⟩), rfl⟩
        rw [gridSubgridEmbed_eq] at hmem
        convert hmem using 2 <;> (ext; dsimp; omega)
    have hmm : (⟨m, by omega⟩, ⟨m, by omega⟩) ∈
        powerContamClosure (m + 1) (m + 1) (mainDiagonal (m + 1)) :=
      subset_powerContamClosure _ (by simp)
    have hcorner : (⟨m, by omega⟩, ⟨m - 1, by omega⟩) ∈
        powerContamClosure (m + 1) (m + 1) (mainDiagonal (m + 1)) := by
      have hb := block3x3_of_diag_corners (r₀ := m - 2) (c₀ := m - 2) (by omega) (by omega)
        (hsub (m - 2) (m - 2) (by omega) (by omega))
        (by convert hmm using 2 <;> (ext; dsimp; omega)) (dr := 2) (dc := 1) (by omega) (by omega)
      convert hb using 2 <;> (ext; dsimp; omega)
    have hcol_pred : ∀ i : Fin (m + 1),
        (i, ⟨m - 1, by omega⟩) ∈ powerContamClosure (m + 1) (m + 1) (mainDiagonal (m + 1)) := by
      intro i
      by_cases hi : i.val < m
      · exact hsub i.val (m - 1) hi (by omega)
      · have hi_lt := i.isLt
        have hieq : i = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
        exact hieq ▸ hcorner
    have hcol_last : ∀ i : Fin (m + 1),
        (i, ⟨m, by omega⟩) ∈ powerContamClosure (m + 1) (m + 1) (mainDiagonal (m + 1)) := by
      have hp := full_col_propagate_right (j := m - 1) (by omega) hcol_pred
        (r := ⟨m, by omega⟩) (by convert hmm using 2; ext; dsimp; omega)
      intro i
      convert hp i using 2
      ext; dsimp; omega
    have hcols_left : ∀ d : ℕ, (hd : d ≤ m - 1) → ∀ i : Fin (m + 1),
        (i, ⟨m - 1 - d, by omega⟩) ∈
          powerContamClosure (m + 1) (m + 1) (mainDiagonal (m + 1)) := by
      intro d
      induction d with
      | zero => intro _; simpa using hcol_pred
      | succ d ihd =>
        intro hd
        refine full_col_propagate_left (j := m - 1 - (d + 1)) (by omega) ?_
          (hsub 0 (m - 1 - (d + 1)) (by omega) (by omega))
        intro i
        convert ihd (by omega) i using 2
        ext; dsimp; omega
    rintro ⟨i, j⟩
    by_cases hj : j.val = m
    · have hjeq : j = ⟨m, by omega⟩ := Fin.ext hj
      exact hjeq ▸ hcol_last i
    · have hj_lt := j.isLt
      have h := hcols_left (m - 1 - j.val) (by omega) i
      convert h using 2
      ext; dsimp; omega

private def tailDiagWord (n k : ℕ) (hn : 3 ≤ n) (hmn : n ≤ 2 * k + 1)
    (t : Fin (k + 1)) : Fin n :=
  if ht1 : t.val ≤ k - n / 2 then
    ⟨0, by omega⟩
  else if ht2 : t.val < k then
    ⟨2 * (t.val - (k - n / 2)), by omega⟩
  else
    ⟨n - 1, by omega⟩

private lemma isPowerContaminatingFinset_tailDiagWord {n k : ℕ} (hn : 3 ≤ n)
    (hmn : n ≤ 2 * k + 1) :
    IsPowerContaminatingFinset (oddColWordFinset (tailDiagWord n k hn hmn)) := by
  rw [isPowerContaminatingFinset_iff_coe, isPowerContaminatingSet_iff_forall]
  set S : Set (Fin n × Fin (2 * k + 1)) :=
    (oddColWordFinset (tailDiagWord n k hn hmn) : Set (Fin n × Fin (2 * k + 1)))
  set d := n / 2
  have hd_le : d ≤ k := by omega
  have hmem_word : ∀ (t : ℕ) (ht : t ≤ k),
      (tailDiagWord n k hn hmn ⟨t, by omega⟩, ⟨2 * t, by omega⟩) ∈
        powerContamClosure n (2 * k + 1) S := fun t ht ↦
    subset_powerContamClosure S (mem_oddColWordFinset.mpr ⟨⟨t, by omega⟩, rfl⟩)
  have hright_full : ∀ (c : ℕ) (hc1 : 2 * (k - d) ≤ c) (hc2 : c < 2 * k + 1) (i : Fin n),
      (i, ⟨c, hc2⟩) ∈ powerContamClosure n (2 * k + 1) S := by
    by_cases hpar : n % 2 = 1
    · have hn_eq : n = 2 * d + 1 := by omega
      have hpts : ∀ (idx : ℕ) (hidx : idx ≤ d),
          (⟨2 * idx, by omega⟩, ⟨2 * (k - d) + 2 * idx, by omega⟩) ∈
            powerContamClosure n (2 * k + 1) S := by
        intro idx hidx
        have hm := hmem_word (k - d + idx) (by omega)
        convert hm using 2
        · dsimp [tailDiagWord]
          split_ifs <;> (ext; dsimp at *; omega)
        · ext; dsimp; omega
      have hdiag : gridSubgridEmbed 0 (2 * (k - d)) (by omega) (by omega) '' mainDiagonal n ⊆
          powerContamClosure n (2 * k + 1) S := by
        rintro _ ⟨⟨a, b⟩, hab, rfl⟩
        rw [mem_mainDiagonal] at hab
        dsimp at hab
        subst hab
        rw [gridSubgridEmbed_eq]
        have ha_lt := a.isLt
        by_cases ha_even : a.val % 2 = 0
        · have hp := hpts (a.val / 2) (by omega)
          convert hp using 2 <;> (ext; dsimp; omega)
        · refine mem_powerContamClosure_of_rulePair (hpts (a.val / 2) (by omega))
            (hpts (a.val / 2 + 1) (by omega)) ?_
          rw [isPowerContamRulePair_def]
          exact Or.inl ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
      intro c hc1 hc2 i
      have hmem := range_subgridEmbed_subset_powerContamClosure 0 (2 * (k - d))
        (by omega) (by omega) (isPowerContaminatingSet_mainDiagonal_local hn) hdiag
        ⟨(i, ⟨c - 2 * (k - d), by omega⟩), rfl⟩
      rw [gridSubgridEmbed_eq] at hmem
      convert hmem using 2 <;> (ext; dsimp; omega)
    · have hn_eq : n = 2 * d := by omega
      have hn4 : 4 ≤ n := by omega
      have hpts : ∀ (idx : ℕ) (hidx : idx < d),
          (⟨2 * idx, by omega⟩, ⟨2 * (k - d) + 2 * idx, by omega⟩) ∈
            powerContamClosure n (2 * k + 1) S := by
        intro idx hidx
        have hm := hmem_word (k - d + idx) (by omega)
        convert hm using 2
        · dsimp [tailDiagWord]
          split_ifs <;> (ext; dsimp at *; omega)
        · ext; dsimp; omega
      have hdiag : gridSubgridEmbed 0 (2 * (k - d)) (by omega) (by omega) ''
          mainDiagonal (n - 1) ⊆ powerContamClosure n (2 * k + 1) S := by
        rintro _ ⟨⟨a, b⟩, hab, rfl⟩
        rw [mem_mainDiagonal] at hab
        dsimp at hab
        subst hab
        rw [gridSubgridEmbed_eq]
        have ha_lt : a.val < 2 * d - 1 := by have := a.isLt; omega
        by_cases ha_even : a.val % 2 = 0
        · have hp := hpts (a.val / 2) (by omega)
          convert hp using 2 <;> (ext; dsimp; omega)
        · refine mem_powerContamClosure_of_rulePair (hpts (a.val / 2) (by omega))
            (hpts (a.val / 2 + 1) (by omega)) ?_
          rw [isPowerContamRulePair_def]
          exact Or.inl ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
      have hbox : ∀ (r c : ℕ) (hr : r < n - 1) (hc1 : 2 * (k - d) ≤ c) (hc2 : c ≤ 2 * k - 2),
          (⟨r, by omega⟩, ⟨c, by omega⟩) ∈ powerContamClosure n (2 * k + 1) S := by
        intro r c hr hc1 hc2
        have hmem := range_subgridEmbed_subset_powerContamClosure 0 (2 * (k - d))
          (by omega) (by omega) (isPowerContaminatingSet_mainDiagonal_local (by omega)) hdiag
          ⟨(⟨r, hr⟩, ⟨c - 2 * (k - d), by omega⟩), rfl⟩
        rw [gridSubgridEmbed_eq] at hmem
        convert hmem using 2 <;> (ext; dsimp; omega)
      have hlast_pt : (⟨n - 1, by omega⟩, ⟨2 * k, by omega⟩) ∈
          powerContamClosure n (2 * k + 1) S := by
        have hm := hmem_word k le_rfl
        convert hm using 2
        dsimp [tailDiagWord]
        split_ifs
        · exfalso; omega
        · exfalso; omega
        · rfl
      have hblk := fun {dr dc : ℕ} (hdr : dr < 3) (hdc : dc < 3) ↦
        block3x3_of_diag_corners (r₀ := n - 3) (c₀ := 2 * k - 2) (by omega) (by omega)
          (hbox (n - 3) (2 * k - 2) (by omega) (by omega) le_rfl)
          (by convert hlast_pt using 2 <;> (ext; dsimp; omega)) hdr hdc
      have hcol_2km2 : ∀ i : Fin n,
          (i, ⟨2 * k - 2, by omega⟩) ∈ powerContamClosure n (2 * k + 1) S := by
        intro i
        by_cases hi : i.val < n - 1
        · exact hbox i.val (2 * k - 2) hi (by omega) le_rfl
        · have hi_lt := i.isLt
          have hb := hblk (dr := 2) (dc := 0) (by omega) (by omega)
          convert hb using 2; ext; dsimp; omega
      have hcol_2km1 : ∀ i : Fin n,
          (i, ⟨2 * k - 1, by omega⟩) ∈ powerContamClosure n (2 * k + 1) S := by
        have hb := hblk (dr := 1) (dc := 1) (by omega) (by omega)
        have hp := full_col_propagate_right (j := 2 * k - 2) (by omega) hcol_2km2
          (r := ⟨n - 2, by omega⟩) (by convert hb using 2; ext; dsimp; omega)
        intro i
        convert hp i using 2
        ext; dsimp; omega
      have hcol_2k : ∀ i : Fin n,
          (i, ⟨2 * k, by omega⟩) ∈ powerContamClosure n (2 * k + 1) S := by
        have hp := full_col_propagate_right (j := 2 * k - 1) (by omega) hcol_2km1
          (r := ⟨n - 1, by omega⟩) (by convert hlast_pt using 2; ext; dsimp; omega)
        intro i
        convert hp i using 2
        ext; dsimp; omega
      have hleft_mid : ∀ s : ℕ, (hs : s ≤ 2 * k - 2 - 2 * (k - d)) → ∀ i : Fin n,
          (i, ⟨2 * k - 2 - s, by omega⟩) ∈ powerContamClosure n (2 * k + 1) S := by
        intro s
        induction s with
        | zero => intro _; simpa using hcol_2km2
        | succ s ihs =>
          intro hs
          refine full_col_propagate_left (j := 2 * k - 2 - (s + 1)) (by omega) ?_
            (hbox 0 (2 * k - 2 - (s + 1)) (by omega) (by omega) (by omega))
          intro i
          convert ihs (by omega) i using 2
          ext; dsimp; omega
      intro c hc1 hc2 i
      by_cases hc_gt : 2 * k - 2 < c
      · by_cases hc_eq : c = 2 * k - 1
        · subst hc_eq; exact hcol_2km1 i
        · have hceq : c = 2 * k := by omega
          subst hceq; exact hcol_2k i
      · have h := hleft_mid (2 * k - 2 - c) (by omega) i
        convert h using 2
        ext; dsimp; omega
  have hsweep_left : ∀ s : ℕ, (hs : s ≤ 2 * (k - d)) → ∀ i : Fin n,
      (i, ⟨2 * (k - d) - s, by omega⟩) ∈ powerContamClosure n (2 * k + 1) S := by
    intro s
    refine Nat.strongRecOn s fun s ih hs ↦ ?_
    by_cases hs0 : s = 0
    · subst hs0
      exact hright_full (2 * (k - d)) le_rfl (by omega)
    · by_cases hs_odd : s % 2 = 1
      · let t := k - d - (s + 1) / 2
        have hprev : ∀ i : Fin n,
            (i, ⟨2 * t + 2, by omega⟩) ∈ powerContamClosure n (2 * k + 1) S := by
          intro i
          convert ih (s - 1) (by omega) (by omega) i using 2
          ext; dsimp; omega
        have hleft_pt : (⟨0, by omega⟩, ⟨2 * t, by omega⟩) ∈
            powerContamClosure n (2 * k + 1) S := by
          have hm := hmem_word t (by omega)
          convert hm using 2
          dsimp [tailDiagWord]
          split_ifs
          · rfl
          · exfalso; omega
          · exfalso; omega
        have hmid : (⟨0, by omega⟩, ⟨2 * t + 1, by omega⟩) ∈
            powerContamClosure n (2 * k + 1) S := by
          refine mem_powerContamClosure_of_rulePair hleft_pt (hprev ⟨0, by omega⟩) ?_
          rw [isPowerContamRulePair_def]
          exact Or.inr <| Or.inr <| Or.inr <|
            Or.inl ⟨rfl, by dsimp; omega, rfl, by dsimp; omega⟩
        have hp := full_col_propagate_left (j := 2 * t + 1) (by omega) hprev hmid
        intro i
        convert hp i using 2
        ext; dsimp; omega
      · let c := 2 * (k - d) - s
        have hprev : ∀ i : Fin n,
            (i, ⟨c + 1, by omega⟩) ∈ powerContamClosure n (2 * k + 1) S := by
          intro i
          convert ih (s - 1) (by omega) (by omega) i using 2
          ext; dsimp; omega
        have hpt : (⟨0, by omega⟩, ⟨c, by omega⟩) ∈
            powerContamClosure n (2 * k + 1) S := by
          have hm := hmem_word (c / 2) (by omega)
          convert hm using 2
          · dsimp [tailDiagWord]
            split_ifs
            · rfl
            · exfalso; omega
            · exfalso; omega
          · ext; dsimp; omega
        exact full_col_propagate_left (j := c) (by omega) hprev hpt
  rintro ⟨i, j⟩
  by_cases hj : 2 * (k - d) ≤ j.val
  · exact hright_full j.val hj j.isLt i
  · have h := hsweep_left (2 * (k - d) - j.val) (by omega) i
    convert h using 2
    ext; dsimp; omega

private lemma powerContamNumber_odd_width_eq {n k : ℕ} (hn : 3 ≤ n) (hmn : n ≤ 2 * k + 1) :
    powerContamNumber n (2 * k + 1) = k + 1 := by
  rw [powerContamNumber_eq_iff]
  exact ⟨⟨oddColWordFinset (tailDiagWord n k hn hmn),
    isPowerContaminatingFinset_tailDiagWord hn hmn, card_oddColWordFinset _⟩,
    fun S hS ↦ card_odd_width_contaminating_ge (by omega) hS⟩

private lemma isPowerContaminatingFinset_map_swap_local {a b : ℕ} {S : Finset (Fin a × Fin b)}
    (hS : IsPowerContaminatingFinset S) :
    IsPowerContaminatingFinset (S.map ⟨Prod.swap, Prod.swap_injective⟩) := by
  rw [isPowerContaminatingFinset_iff_coe] at hS ⊢
  have hcoe : ((S.map ⟨Prod.swap, Prod.swap_injective⟩ : Finset (Fin b × Fin a)) :
      Set (Fin b × Fin a)) = Prod.swap '' (S : Set (Fin a × Fin b)) := by
    ext x; simp
  rwa [hcoe, isPowerContaminatingSet_image_swap]

end PrivateHelpers

/-! ### Subsection 5.3: Odd Square Grids, Permutations, and Large Schröder Numbers -/

section OddSquarePermutations

/-- The length-7 permutation `1573462`. -/
def exPerm1573462 : PatternPerm :=
  PatternPerm.ofList [1, 5, 7, 3, 4, 6, 2] (by decide) (by decide) (by decide)

/-- The length-5 permutation `43125` avoiding `2413`. -/
def exPerm43125 : PatternPerm :=
  PatternPerm.ofList [4, 3, 1, 2, 5] (by decide) (by decide) (by decide)

/-- The length-5 permutation `35124` containing `2413` with multiplicity `2`. -/
def exPerm35124 : PatternPerm :=
  PatternPerm.ofList [3, 5, 1, 2, 4] (by decide) (by decide) (by decide)

/-- Standardizing the subsequence `(5, 3, 6, 2)` of `1573462` yields the pattern `3241` (rather
than `3142`). -/
theorem example1_subseq5362_eq_perm3241 :
    PatternPerm.ofTuple (by decide : 0 < 4) (fun i : Fin 4 ↦ ([5, 3, 6, 2] : List ℕ)[i.val])
      (by decide) = PatternPerm.perm3241 := by decide

/-- The permutation `3241` (the standardization of subsequence `5362`) is contained in `1573462`. -/
theorem example1_perm3241_le_1573462 : PatternPerm.perm3241 ≤ exPerm1573462 := by decide

/-- The permutation `1573462` avoids the pattern `3142`. -/
theorem example1_1573462_avoids_perm3142 : exPerm1573462.Avoids PatternPerm.perm3142 := by decide

/-- The permutation `43125` avoids the pattern `2413`. -/
theorem example1_43125_avoids_perm2413 : exPerm43125.Avoids PatternPerm.perm2413 := by decide

/-- The permutation `35124` contains the pattern `2413`. -/
theorem example1_perm2413_le_35124 : PatternPerm.perm2413 ≤ exPerm35124 := by decide

/-- None of the five length-4 subsequences of `43125` standardizes to `2413`. -/
theorem example1_embeddingCount_perm2413_43125 :
    PatternPerm.embeddingCount PatternPerm.perm2413 exPerm43125 = 0 := by decide

/-- Exactly two of the five length-4 subsequences of `35124` (`3514` and `3524`) standardize to
`2413`. -/
theorem example1_embeddingCount_perm2413_35124 :
    PatternPerm.embeddingCount PatternPerm.perm2413 exPerm35124 = 2 := by decide

/-- The odd-row/odd-column configuration on `Fin (2 * k + 1) × Fin (2 * k + 1)` associated with a
permutation `σ : Equiv.Perm (Fin (k + 1))`, placing cell `(2 * σ(t), 2 * t)` in each 1-indexed odd
column `2 * t + 1`. -/
def oddSquarePermFinset {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    Finset (Fin (2 * k + 1) × Fin (2 * k + 1)) :=
  oddColWordFinset fun t : Fin (k + 1) ↦ ⟨2 * (σ t).val, by omega⟩

lemma oddSquarePermFinset_def {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    oddSquarePermFinset σ =
      oddColWordFinset fun t : Fin (k + 1) ↦ ⟨2 * (σ t).val, by omega⟩ := by rfl

@[simp, grind =]
lemma card_oddSquarePermFinset {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    (oddSquarePermFinset σ).card = k + 1 := by
  rw [oddSquarePermFinset_def, card_oddColWordFinset]

@[simp, grind =]
lemma mem_oddSquarePermFinset {k : ℕ} {σ : Equiv.Perm (Fin (k + 1))}
    {u : Fin (2 * k + 1) × Fin (2 * k + 1)} :
    u ∈ oddSquarePermFinset σ ↔
      ∃ t : Fin (k + 1), u = (⟨2 * (σ t).val, by omega⟩, ⟨2 * t.val, by omega⟩) := by
  rw [oddSquarePermFinset_def, mem_oddColWordFinset]

/-- Distinct permutations of `Fin (k + 1)` induce distinct odd-row/odd-column cell configurations
on `Fin (2 * k + 1) × Fin (2 * k + 1)`. -/
theorem oddSquarePermFinset_injective (k : ℕ) :
    Function.Injective (@oddSquarePermFinset k) := by
  intro σ₁ σ₂ heq
  ext t
  have hmem : (⟨2 * (σ₁ t).val, by omega⟩, ⟨2 * t.val, by omega⟩) ∈ oddSquarePermFinset σ₂ := by
    rw [← heq, mem_oddSquarePermFinset]
    exact ⟨t, rfl⟩
  rcases mem_oddSquarePermFinset.mp hmem with ⟨t', ht'⟩
  have ht_eq : t = t' := Fin.ext (by have := Fin.mk.inj (Prod.mk.inj ht').2; omega)
  subst ht_eq
  have hval := Fin.mk.inj (Prod.mk.inj ht').1
  omega

/-- In any optimal power contaminating set of an odd square grid $G(2k + 1, 2k + 1)$ with
$k \ge 1$, every 1-indexed odd column and odd row contains a unique cell of $S$, while every
1-indexed even column and even row contains no cell of $S$. -/
theorem optimal_odd_square_row_col_unique {k : ℕ} (hk : 1 ≤ k)
    {S : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))} (hS : IsOptimalPowerContamFinset S) :
    (∀ t : Fin (k + 1), ∃! r : Fin (2 * k + 1), (r, ⟨2 * t.val, by omega⟩) ∈ S) ∧
      (∀ u ∈ S, Even u.2.val) ∧
      (∀ r : Fin (k + 1), ∃! c : Fin (2 * k + 1), (⟨2 * r.val, by omega⟩, c) ∈ S) ∧
      (∀ u ∈ S, Even u.1.val) := by
  rcases (isOptimalPowerContamFinset_def S).mp hS with ⟨hcont, hcard⟩
  rw [powerContamNumber_odd_width_eq (by omega) le_rfl] at hcard
  obtain ⟨w, hw_eq, _⟩ := eq_oddColWordFinset_of_contaminating_of_card (by omega) hcont hcard
  have hmem_w : ∀ u, u ∈ S ↔ u ∈ oddColWordFinset w := Finset.ext_iff.mp hw_eq
  have hswap_cont := isPowerContaminatingFinset_map_swap_local hcont
  have hswap_card : (S.map ⟨Prod.swap, Prod.swap_injective⟩).card = k + 1 := by
    rw [Finset.card_map, hcard]
  obtain ⟨w', hw'_eq, _⟩ :=
    eq_oddColWordFinset_of_contaminating_of_card (by omega) hswap_cont hswap_card
  have hmem_w' : ∀ u, u ∈ S.map ⟨Prod.swap, Prod.swap_injective⟩ ↔ u ∈ oddColWordFinset w' :=
    Finset.ext_iff.mp hw'_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    refine ⟨w t, ?_, fun r hr ↦ ?_⟩
    · dsimp only
      rw [hmem_w, mem_oddColWordFinset]
      exact ⟨t, rfl⟩
    · dsimp only at hr
      rw [hmem_w, mem_oddColWordFinset] at hr
      rcases hr with ⟨t₀, ht₀⟩
      have ht_eq : t = t₀ := Fin.ext (by have := Fin.mk.inj (Prod.mk.inj ht₀).2; omega)
      subst ht_eq
      exact (Prod.mk.inj ht₀).1
  · intro u hu
    rw [hmem_w, mem_oddColWordFinset] at hu
    rcases hu with ⟨t, rfl⟩
    exact ⟨t.val, by simp [two_mul]⟩
  · intro r
    refine ⟨w' r, ?_, fun c hc ↦ ?_⟩
    · dsimp only
      have hmem : (w' r, ⟨2 * r.val, by omega⟩) ∈ S.map ⟨Prod.swap, Prod.swap_injective⟩ := by
        rw [hmem_w', mem_oddColWordFinset]
        exact ⟨r, rfl⟩
      simpa using hmem
    · dsimp only at hc
      have hmem : (c, ⟨2 * r.val, by omega⟩) ∈ S.map ⟨Prod.swap, Prod.swap_injective⟩ := by
        simpa using hc
      rw [hmem_w', mem_oddColWordFinset] at hmem
      rcases hmem with ⟨r₀, hr₀⟩
      have hr_eq : r = r₀ := Fin.ext (by have := Fin.mk.inj (Prod.mk.inj hr₀).2; omega)
      subst hr_eq
      exact (Prod.mk.inj hr₀).1
  · intro u hu
    have hmem : u.swap ∈ S.map ⟨Prod.swap, Prod.swap_injective⟩ := by simpa using hu
    rw [hmem_w', mem_oddColWordFinset] at hmem
    rcases hmem with ⟨r, hr⟩
    have hu1 : u.1.val = 2 * r.val := by
      have := congrArg (fun p ↦ p.2.val) hr
      simpa using this
    exact ⟨r.val, by omega⟩

/-- Every optimal power contaminating set of the odd square grid $G(2k + 1, 2k + 1)$ ($k \ge 1$)
corresponds to a unique permutation $\sigma \in \mathfrak{S}_{k + 1}$ via `oddSquarePermFinset`. -/
theorem optimal_odd_square_eq_oddSquarePermFinset {k : ℕ} (hk : 1 ≤ k)
    {S : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))} (hS : IsOptimalPowerContamFinset S) :
    ∃! σ : Equiv.Perm (Fin (k + 1)), S = oddSquarePermFinset σ := by
  obtain ⟨_, _, hrow, heven_row⟩ := optimal_odd_square_row_col_unique hk hS
  rcases (isOptimalPowerContamFinset_def S).mp hS with ⟨hcont, hcard⟩
  rw [powerContamNumber_odd_width_eq (by omega) le_rfl] at hcard
  obtain ⟨w, hw_eq, _⟩ := eq_oddColWordFinset_of_contaminating_of_card (by omega) hcont hcard
  have hmem_w : ∀ u, u ∈ S ↔ u ∈ oddColWordFinset w := Finset.ext_iff.mp hw_eq
  have hw_in_S : ∀ t : Fin (k + 1), (w t, ⟨2 * t.val, by omega⟩) ∈ S := fun t ↦ by
    rw [hmem_w, mem_oddColWordFinset]
    exact ⟨t, rfl⟩
  have hw_even : ∀ t : Fin (k + 1), Even (w t).val := fun t ↦
    heven_row (w t, ⟨2 * t.val, by omega⟩) (hw_in_S t)
  let f : Fin (k + 1) → Fin (k + 1) := fun t ↦
    ⟨(w t).val / 2, by have := (w t).isLt; rcases hw_even t with ⟨r, hr⟩; omega⟩
  have hf_mul : ∀ t : Fin (k + 1), 2 * (f t).val = (w t).val := fun t ↦ by
    dsimp [f]
    rcases hw_even t with ⟨r, hr⟩
    omega
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ hfeq
    have hm1 : (⟨2 * (f t₁).val, by omega⟩, ⟨2 * t₁.val, by omega⟩) ∈ S := by
      convert hw_in_S t₁ using 2
      ext; dsimp; exact hf_mul t₁
    have hm2 : (⟨2 * (f t₁).val, by omega⟩, ⟨2 * t₂.val, by omega⟩) ∈ S := by
      convert hw_in_S t₂ using 2
      ext; dsimp; rw [hfeq, hf_mul t₂]
    have hc_eq := (hrow (f t₁)).unique hm1 hm2
    exact Fin.ext (by have := Fin.mk.inj hc_eq; omega)
  let σ : Equiv.Perm (Fin (k + 1)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hS_eq : S = oddSquarePermFinset σ := by
    rw [hw_eq, oddSquarePermFinset_def]
    congr 1
    ext t
    exact (hf_mul t).symm
  exact ⟨σ, hS_eq, fun τ hτ ↦ oddSquarePermFinset_injective k (hτ.symm.trans hS_eq)⟩

/-- For every $k \ge 1$, the number $\alpha_{2k+1, 2k+1}$ of optimal solutions of
$G(2k + 1, 2k + 1)$ equals the number of permutations $\sigma \in \mathfrak{S}_{k + 1}$ whose
odd-row/odd-column configuration `oddSquarePermFinset σ` contaminates the grid. -/
theorem optimalPowerContamCount_odd_square_eq_card_perm {k : ℕ} (hk : 1 ≤ k) :
    optimalPowerContamCount (2 * k + 1) (2 * k + 1) =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (k + 1)) ↦
        IsPowerContaminatingFinset (oddSquarePermFinset σ)).card := by
  classical
  rw [optimalPowerContamCount_eq_card_filter_univ]
  symm
  refine Finset.card_bij (fun σ _ ↦ oddSquarePermFinset σ) ?_ ?_ ?_
  · intro σ hσ
    rw [Finset.mem_filter] at hσ ⊢
    refine ⟨Finset.mem_univ _, (isOptimalPowerContamFinset_def _).mpr ⟨hσ.2, ?_⟩⟩
    rw [card_oddSquarePermFinset, powerContamNumber_odd_width_eq (by omega) le_rfl]
  · intro σ₁ _ σ₂ _ heq
    exact oddSquarePermFinset_injective k heq
  · intro S hS
    rw [Finset.mem_filter] at hS
    obtain ⟨σ, rfl, _⟩ := optimal_odd_square_eq_oddSquarePermFinset hk hS.2
    exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((isOptimalPowerContamFinset_def _).mp hS.2).1⟩, rfl⟩

private def oddSquarePermList {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    List (Fin (2 * k + 1) × Fin (2 * k + 1)) :=
  (List.finRange (k + 1)).map fun t ↦ (⟨2 * (σ t).val, by omega⟩, ⟨2 * t.val, by omega⟩)

private lemma toFinset_oddSquarePermList {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    (oddSquarePermList σ).toFinset = oddSquarePermFinset σ := by
  ext u
  simp only [oddSquarePermList, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and,
    mem_oddSquarePermFinset]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, ht.symm⟩, fun ⟨t, ht⟩ ↦ ⟨t, ht.symm⟩⟩

private lemma isPowerContaminatingFinset_oddSquarePermFinset_iff_bool {k : ℕ}
    (σ : Equiv.Perm (Fin (k + 1))) :
    IsPowerContaminatingFinset (oddSquarePermFinset σ) ↔
      fastGridContamBool (2 * k + 1) (2 * k + 1) (oddSquarePermList σ) = true := by
  rw [← toFinset_oddSquarePermList σ, fastGridContamBool_iff_finset]

/-- On $G(5, 5)$, every permutation $\sigma \in \mathfrak{S}_3$ yields a power contaminating
odd-row/odd-column configuration. -/
theorem isPowerContaminatingFinset_oddSquarePermFinset_five (σ : Equiv.Perm (Fin 3)) :
    IsPowerContaminatingFinset (oddSquarePermFinset (k := 2) σ) := by
  rw [isPowerContaminatingFinset_oddSquarePermFinset_iff_bool]
  revert σ
  decide

/-- The $5 \times 5$ grid ($k = 2$) has $\alpha_{5, 5} = 6 = \mathrm{largeSchroder}(2)$ optimal
power contaminating sets. -/
theorem optimalPowerContamCount_five_five :
    optimalPowerContamCount 5 5 = Nat.largeSchroder 2 := by
  have h5 : optimalPowerContamCount 5 5 = optimalPowerContamCount (2 * 2 + 1) (2 * 2 + 1) := rfl
  rw [h5, optimalPowerContamCount_odd_square_eq_card_perm (by omega), Nat.largeSchroder_two]
  have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) ↦
      IsPowerContaminatingFinset (oddSquarePermFinset (k := 2) σ)) = Finset.univ :=
    Finset.filter_true_of_mem fun σ _ ↦ isPowerContaminatingFinset_oddSquarePermFinset_five σ
  rw [hfilt, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  decide

/-- On $G(7, 7)$, a permutation $\sigma \in \mathfrak{S}_4$ yields a power contaminating
odd-row/odd-column configuration if and only if $\sigma$ avoids both `2413` and `3142` (i.e. all
$24$ permutations except `2413` and `3142`, corresponding to `3715` and `5173`). -/
theorem isPowerContaminatingFinset_oddSquarePermFinset_seven_iff (σ : Equiv.Perm (Fin 4)) :
    IsPowerContaminatingFinset (oddSquarePermFinset (k := 3) σ) ↔
      σ.AvoidsPattern PatternPerm.perm2413 ∧ σ.AvoidsPattern PatternPerm.perm3142 := by
  rw [isPowerContaminatingFinset_oddSquarePermFinset_iff_bool]
  revert σ
  decide

/-- The $7 \times 7$ grid ($k = 3$) has $\alpha_{7, 7} = 22 = \mathrm{largeSchroder}(3)$ optimal
power contaminating sets. -/
theorem optimalPowerContamCount_seven_seven :
    optimalPowerContamCount 7 7 = Nat.largeSchroder 3 := by
  have h7 : optimalPowerContamCount 7 7 = optimalPowerContamCount (2 * 3 + 1) (2 * 3 + 1) := rfl
  rw [h7, optimalPowerContamCount_odd_square_eq_card_perm (by omega), Nat.largeSchroder_three]
  have hcongr : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
        IsPowerContaminatingFinset (oddSquarePermFinset (k := 3) σ)) =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
        σ.AvoidsPattern PatternPerm.perm2413 ∧ σ.AvoidsPattern PatternPerm.perm3142) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      isPowerContaminatingFinset_oddSquarePermFinset_seven_iff]
  rw [hcongr]
  decide

end OddSquarePermutations

/-! ### Subsection 5.4: General Bounds and Extension Mechanisms -/

section BoundsAndExtensions

/-- For every odd-width rectangular grid $G(n, m)$ with $3 \le n \le m$, the number of optimal
power contaminating sets satisfies $\alpha_{n, m} \le n^{\gamma_c(G(n, m))}$. -/
theorem optimalPowerContamCount_odd_le_pow {n m : ℕ} (hn : 3 ≤ n) (hmn : n ≤ m) (hm : Odd m) :
    optimalPowerContamCount n m ≤ n ^ powerContamNumber n m := by
  classical
  rcases hm with ⟨k, rfl⟩
  have hgam : powerContamNumber n (2 * k + 1) = k + 1 := powerContamNumber_odd_width_eq hn hmn
  rw [optimalPowerContamCount_eq_card_filter_univ, hgam]
  have hsub : (Finset.univ.filter (@IsOptimalPowerContamFinset n (2 * k + 1))) ⊆
      (Finset.univ : Finset (Fin (k + 1) → Fin n)).image oddColWordFinset := by
    intro S hS
    rcases (isOptimalPowerContamFinset_def S).mp (Finset.mem_filter.mp hS).2 with ⟨hcont, hcard⟩
    rw [hgam] at hcard
    obtain ⟨w, rfl, _⟩ := eq_oddColWordFinset_of_contaminating_of_card (by omega) hcont hcard
    exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩
  calc
    (Finset.univ.filter (@IsOptimalPowerContamFinset n (2 * k + 1))).card ≤
        ((Finset.univ : Finset (Fin (k + 1) → Fin n)).image oddColWordFinset).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin (k + 1) → Fin n)).card := Finset.card_image_le
    _ = n ^ (k + 1) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- For every odd square grid $G(m, m)$ with $m \ge 3$, the number of optimal power contaminating
sets satisfies $\alpha_{m, m} \le \min\{m^{\gamma_c(G(m, m))},\ \gamma_c(G(m, m))!\}$. -/
theorem optimalPowerContamCount_odd_square_le_min {m : ℕ} (hm3 : 3 ≤ m) (hm : Odd m) :
    optimalPowerContamCount m m ≤
      min (m ^ powerContamNumber m m) (Nat.factorial (powerContamNumber m m)) := by
  refine le_min (optimalPowerContamCount_odd_le_pow hm3 le_rfl hm) ?_
  rcases hm with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  rw [powerContamNumber_odd_width_eq hm3 le_rfl, optimalPowerContamCount_odd_square_eq_card_perm hk]
  calc
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (k + 1)) ↦
        IsPowerContaminatingFinset (oddSquarePermFinset σ)).card ≤
        (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).card :=
      Finset.card_filter_le _ _
    _ = Nat.factorial (k + 1) := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Embedding of the left $n \times (m - 2)$ subgrid into $G(n, m)$ at offset $(0, 0)$. -/
def embedLeftSubgrid (n m : ℕ) : Fin n × Fin (m - 2) ↪ Fin n × Fin m :=
  gridSubgridEmbed 0 0 (by omega) (by omega)

@[simp, grind =]
lemma embedLeftSubgrid_fst (n m : ℕ) (u : Fin n × Fin (m - 2)) :
    (embedLeftSubgrid n m u).1 = u.1 := by
  ext; simp [embedLeftSubgrid]

@[simp, grind =]
lemma embedLeftSubgrid_snd_val (n m : ℕ) (u : Fin n × Fin (m - 2)) :
    (embedLeftSubgrid n m u).2.val = u.2.val := by
  simp [embedLeftSubgrid]

/-- Restriction of a configuration $S \subseteq \mathrm{Fin}\,n \times \mathrm{Fin}\,m$ to the
first $m - 2$ columns, obtained by removing the last two columns. -/
def restrictLeftSubgrid {n m : ℕ} (S : Finset (Fin n × Fin m)) : Finset (Fin n × Fin (m - 2)) :=
  Finset.univ.filter fun u ↦ embedLeftSubgrid n m u ∈ S

@[simp, grind =]
lemma mem_restrictLeftSubgrid {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {u : Fin n × Fin (m - 2)} :
    u ∈ restrictLeftSubgrid S ↔ embedLeftSubgrid n m u ∈ S := by
  simp [restrictLeftSubgrid]

/-- Right-column extension of a configuration $S_0$ on $G(n, m - 2)$ to $G(n, m)$ ($m \ge 1$) by
adjoining cell `(r, m - 1)` in the last column. -/
def extendOptimalRight {n m : ℕ} (hm : 1 ≤ m) (S₀ : Finset (Fin n × Fin (m - 2))) (r : Fin n) :
    Finset (Fin n × Fin m) :=
  S₀.map (embedLeftSubgrid n m) ∪ {(r, ⟨m - 1, by omega⟩)}

lemma extendOptimalRight_def {n m : ℕ} (hm : 1 ≤ m) (S₀ : Finset (Fin n × Fin (m - 2)))
    (r : Fin n) :
    extendOptimalRight hm S₀ r =
      S₀.map (embedLeftSubgrid n m) ∪ {(r, ⟨m - 1, by omega⟩)} := by rfl

@[simp, grind =]
lemma restrictLeftSubgrid_extendOptimalRight {n m : ℕ} (hm : 2 ≤ m)
    (S₀ : Finset (Fin n × Fin (m - 2))) (r : Fin n) :
    restrictLeftSubgrid (extendOptimalRight (by omega) S₀ r) = S₀ := by
  ext u
  rw [mem_restrictLeftSubgrid, extendOptimalRight_def, Finset.mem_union, Finset.mem_map,
    Finset.mem_singleton]
  constructor
  · rintro (⟨v, hv, heq⟩ | heq)
    · exact (embedLeftSubgrid n m).injective heq ▸ hv
    · exfalso
      have hval := congrArg (fun p ↦ p.2.val) heq
      have hu := u.2.isLt
      simp only [embedLeftSubgrid_snd_val] at hval
      omega
  · intro hu
    exact Or.inl ⟨u, hu, rfl⟩

/-- The right-column extension map $(S_0, r) \mapsto \mathrm{extendOptimalRight}\ S_0\ r$ is
injective whenever $m \ge 2$. -/
theorem extendOptimalRight_injective {n m : ℕ} (hm : 2 ≤ m) :
    Function.Injective
      (fun p : Finset (Fin n × Fin (m - 2)) × Fin n ↦
        extendOptimalRight (by omega) p.1 p.2) := by
  rintro ⟨S₁, r₁⟩ ⟨S₂, r₂⟩ heq
  dsimp only at heq
  have hS : S₁ = S₂ := by
    have h := congrArg restrictLeftSubgrid heq
    rwa [restrictLeftSubgrid_extendOptimalRight hm,
      restrictLeftSubgrid_extendOptimalRight hm] at h
  subst hS
  have hmem : (r₁, ⟨m - 1, by omega⟩) ∈ extendOptimalRight (by omega) S₁ r₂ := by
    rw [← heq, extendOptimalRight_def]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  rw [extendOptimalRight_def, Finset.mem_union, Finset.mem_map, Finset.mem_singleton] at hmem
  rcases hmem with ⟨u, _, hu⟩ | hr
  · exfalso
    have hval := congrArg (fun p ↦ p.2.val) hu
    have hu_lt := u.2.isLt
    simp only [embedLeftSubgrid_snd_val] at hval
    omega
  · exact Prod.ext rfl (Prod.mk.inj hr).1

/-- For $m$ odd with $3 \le n \le m - 2$, extending any optimal solution $S_0$ of $G(n, m - 2)$ by
placing one cell `(r, m - 1)` in any of the $n$ rows of the last column yields an optimal solution
of $G(n, m)$. -/
theorem isOptimalPowerContamFinset_extendOptimalRight {n m : ℕ}
    (hn : 3 ≤ n) (hmn : n ≤ m - 2) (hm : Odd m)
    {S₀ : Finset (Fin n × Fin (m - 2))} (hS₀ : IsOptimalPowerContamFinset S₀) (r : Fin n) :
    IsOptimalPowerContamFinset (extendOptimalRight (by omega) S₀ r) := by
  rcases hm with ⟨k, rfl⟩
  have hk2 : 2 ≤ k := by omega
  have hm_sub : 2 * k + 1 - 2 = 2 * (k - 1) + 1 := by omega
  rcases (isOptimalPowerContamFinset_def S₀).mp hS₀ with ⟨hcont₀, hcard₀⟩
  have hgam₀ : powerContamNumber n (2 * k + 1 - 2) = k := by
    rw [hm_sub, powerContamNumber_odd_width_eq hn (by omega)]
    omega
  have hgam : powerContamNumber n (2 * k + 1) = k + 1 :=
    powerContamNumber_odd_width_eq hn (by omega)
  refine (isOptimalPowerContamFinset_def _).mpr ⟨?_, ?_⟩
  · rw [isPowerContaminatingFinset_iff_coe, isPowerContaminatingSet_iff_forall]
    set T : Set (Fin n × Fin (2 * k + 1)) :=
      (extendOptimalRight (by omega) S₀ r : Set (Fin n × Fin (2 * k + 1)))
    have himg : gridSubgridEmbed 0 0 (by omega) (by omega) ''
        (S₀ : Set (Fin n × Fin (2 * k + 1 - 2))) ⊆
        powerContamClosure n (2 * k + 1) T := by
      rintro _ ⟨u, hu, rfl⟩
      apply subset_powerContamClosure
      change embedLeftSubgrid n (2 * k + 1) u ∈ extendOptimalRight (by omega) S₀ r
      rw [extendOptimalRight_def]
      exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
    have hleft_cols : ∀ (i : Fin n) (c : ℕ) (hc : c < 2 * k - 1),
        (i, ⟨c, by omega⟩) ∈ powerContamClosure n (2 * k + 1) T := fun i c hc ↦ by
      have hmem := range_subgridEmbed_subset_powerContamClosure 0 0 (by omega) (by omega)
        ((isPowerContaminatingFinset_iff_coe S₀).mp hcont₀) himg
        ⟨(i, ⟨c, by omega⟩), rfl⟩
      rw [gridSubgridEmbed_eq] at hmem
      convert hmem using 2 <;> (ext; dsimp; omega)
    have hcol_2km2 : ∀ i : Fin n,
        (i, ⟨2 * k - 2, by omega⟩) ∈ powerContamClosure n (2 * k + 1) T :=
      fun i ↦ hleft_cols i (2 * k - 2) (by omega)
    have hr_last : (r, ⟨2 * k, by omega⟩) ∈ powerContamClosure n (2 * k + 1) T := by
      apply subset_powerContamClosure
      change (r, ⟨2 * k, by omega⟩) ∈ extendOptimalRight (by omega) S₀ r
      rw [extendOptimalRight_def]
      exact Finset.mem_union_right _ (by simp)
    have hr_mid : (r, ⟨2 * k - 1, by omega⟩) ∈ powerContamClosure n (2 * k + 1) T := by
      refine mem_powerContamClosure_of_rulePair (hcol_2km2 r) hr_last ?_
      rw [isPowerContamRulePair_def]
      exact Or.inr <| Or.inr <| Or.inr <|
        Or.inl ⟨rfl, by dsimp; omega, rfl, by dsimp; omega⟩
    have hcol_2km1 : ∀ i : Fin n,
        (i, ⟨2 * k - 1, by omega⟩) ∈ powerContamClosure n (2 * k + 1) T := by
      have hp := full_col_propagate_right (j := 2 * k - 2) (by omega) hcol_2km2
        (by convert hr_mid using 2; ext; dsimp; omega)
      intro i
      convert hp i using 2
      ext; dsimp; omega
    have hcol_2k : ∀ i : Fin n,
        (i, ⟨2 * k, by omega⟩) ∈ powerContamClosure n (2 * k + 1) T := by
      have hp := full_col_propagate_right (j := 2 * k - 1) (by omega) hcol_2km1
        (by convert hr_last using 2; ext; dsimp; omega)
      intro i
      convert hp i using 2
      ext; dsimp; omega
    rintro ⟨i, j⟩
    by_cases hj1 : j.val < 2 * k - 1
    · exact hleft_cols i j.val hj1
    · by_cases hj2 : j.val = 2 * k - 1
      · have hjeq : j = ⟨2 * k - 1, by omega⟩ := Fin.ext hj2
        exact hjeq ▸ hcol_2km1 i
      · have hj_lt := j.isLt
        have hjeq : j = ⟨2 * k, by omega⟩ := Fin.ext (by dsimp; omega)
        exact hjeq ▸ hcol_2k i
  · rw [extendOptimalRight_def, Finset.card_union_of_disjoint, Finset.card_map,
      Finset.card_singleton, hcard₀, hgam₀, hgam]
    rw [Finset.disjoint_singleton_right, Finset.mem_map]
    rintro ⟨u, _, hu⟩
    have hval := congrArg (fun p ↦ p.2.val) hu
    have hu_lt := u.2.isLt
    simp only [embedLeftSubgrid_snd_val] at hval
    omega

/-- Since each optimal solution of $G(n, m - 2)$ generates $n$ distinct optimal solutions of
$G(n, m)$ via `extendOptimalRight`, $\alpha_{n, m} \ge n \cdot \alpha_{n, m - 2}$ whenever
$3 \le n \le m - 2$ and $m$ is odd. -/
theorem mul_optimalPowerContamCount_sub_two_le {n m : ℕ}
    (hn : 3 ≤ n) (hmn : n ≤ m - 2) (hm : Odd m) :
    n * optimalPowerContamCount n (m - 2) ≤ optimalPowerContamCount n m := by
  classical
  rw [optimalPowerContamCount_eq_card_filter_univ n (m - 2),
    optimalPowerContamCount_eq_card_filter_univ n m, mul_comm]
  let src := (Finset.univ.filter (@IsOptimalPowerContamFinset n (m - 2))) ×ˢ
    (Finset.univ : Finset (Fin n))
  have hsrc_card : src.card =
      (Finset.univ.filter (@IsOptimalPowerContamFinset n (m - 2))).card * n := by
    simp [src]
  rw [← hsrc_card]
  have hsub : src.image (fun p ↦ extendOptimalRight (by omega) p.1 p.2) ⊆
      Finset.univ.filter (@IsOptimalPowerContamFinset n m) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨S₀, r⟩, hp, rfl⟩
    rw [Finset.mem_product, Finset.mem_filter] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isOptimalPowerContamFinset_extendOptimalRight hn hmn hm hp.1.2 r⟩
  calc
    src.card = (src.image (fun p ↦ extendOptimalRight (by omega) p.1 p.2)).card :=
      (Finset.card_image_of_injective src (extendOptimalRight_injective (by omega))).symm
    _ ≤ (Finset.univ.filter (@IsOptimalPowerContamFinset n m)).card :=
      Finset.card_le_card hsub

/-- Concrete 3-cell optimal configuration `{(0, 0), (0, 2), (2, 4)}` on $G(3, 5)$ (1-indexed
`{(1, 1), (1, 3), (3, 5)}`) whose restriction to the first three columns does not contaminate
$G(3, 3)$. -/
def fig12Solution : Finset (Fin 3 × Fin 5) :=
  {(0, 0), (0, 2), (2, 4)}

lemma fig12Solution_def : fig12Solution = ({(0, 0), (0, 2), (2, 4)} : Finset (Fin 3 × Fin 5)) := by
  rfl

/-- `fig12Solution` is an optimal power contaminating set of $G(3, 5)$. -/
theorem isOptimalPowerContamFinset_fig12Solution :
    IsOptimalPowerContamFinset fig12Solution := by
  rw [isOptimalPowerContamFinset_def]
  have hgam : powerContamNumber 3 5 = 3 :=
    powerContamNumber_odd_width_eq (n := 3) (k := 2) (by omega) (by omega)
  let L : List (Fin 3 × Fin 5) := [(0, 0), (0, 2), (2, 4)]
  have hL : L.toFinset = fig12Solution := by decide
  refine ⟨hL ▸ (fastGridContamBool_iff_finset L).mp (by decide), ?_⟩
  rw [hgam]
  decide

/-- Removing the last two columns from `fig12Solution` leaves `{(0, 0), (0, 2)}`, which does not
contaminate $G(3, 3)$. -/
theorem not_isPowerContaminatingFinset_restrictLeftSubgrid_fig12Solution :
    ¬ IsPowerContaminatingFinset (restrictLeftSubgrid fig12Solution) := by
  let L : List (Fin 3 × Fin 3) := [(0, 0), (0, 2)]
  have hL : L.toFinset = restrictLeftSubgrid fig12Solution := by
    ext u
    rw [List.mem_toFinset, mem_restrictLeftSubgrid, fig12Solution_def]
    have hemb : embedLeftSubgrid 3 5 u = (u.1, ⟨u.2.val, by omega⟩) :=
      Prod.ext (embedLeftSubgrid_fst 3 5 u) (Fin.ext (embedLeftSubgrid_snd_val 3 5 u))
    rw [hemb]
    clear hemb
    revert u
    decide
  rw [← hL, ← fastGridContamBool_iff_finset]
  decide

/-- For every grid $G(n, m)$ with $m$ odd and $3 \le n \le m - 2$, there exists an optimal power
contaminating set $S$ of $G(n, m)$ whose restriction to the first $m - 2$ columns is not a power
contaminating set of $G(n, m - 2)$. -/
theorem exists_optimal_not_contaminating_restrictLeftSubgrid {n m : ℕ}
    (hn : 3 ≤ n) (hmn : n ≤ m - 2) (hm : Odd m) :
    ∃ S : Finset (Fin n × Fin m),
      IsOptimalPowerContamFinset S ∧ ¬ IsPowerContaminatingFinset (restrictLeftSubgrid S) := by
  rcases hm with ⟨k, rfl⟩
  let S : Finset (Fin n × Fin (2 * k + 1)) :=
    oddColWordFinset (tailDiagWord n k hn (by omega))
  refine ⟨S, (isOptimalPowerContamFinset_def S).mpr
    ⟨isPowerContaminatingFinset_tailDiagWord hn (by omega),
      by rw [card_oddColWordFinset, powerContamNumber_odd_width_eq hn (by omega)]⟩, ?_⟩
  rw [isPowerContaminatingFinset_iff_coe]
  refine not_contaminating_of_empty_row_last (by omega) (by omega) fun j hj ↦ ?_
  rw [Finset.mem_coe, mem_restrictLeftSubgrid, mem_oddColWordFinset] at hj
  rcases hj with ⟨t, ht⟩
  have hr_eq := congrArg (fun p ↦ p.1.val) ht
  have hc_eq := congrArg (fun p ↦ p.2.val) ht
  have hj_lt := j.isLt
  simp only [embedLeftSubgrid_fst, embedLeftSubgrid_snd_val] at hr_eq hc_eq
  have ht_lt : t.val < k := by omega
  dsimp [tailDiagWord] at hr_eq
  split_ifs at hr_eq <;> (dsimp at hr_eq; omega)

/-- Because at least one optimal solution of $G(n, m)$ fails to restrict to a contaminating set of
$G(n, m - 2)$, the right-extension lower bound is strict:
$n \cdot \alpha_{n, m - 2} < \alpha_{n, m}$ whenever $3 \le n \le m - 2$ and $m$ is odd. -/
theorem mul_optimalPowerContamCount_sub_two_lt {n m : ℕ}
    (hn : 3 ≤ n) (hmn : n ≤ m - 2) (hm : Odd m) :
    n * optimalPowerContamCount n (m - 2) < optimalPowerContamCount n m := by
  classical
  rw [optimalPowerContamCount_eq_card_filter_univ n (m - 2),
    optimalPowerContamCount_eq_card_filter_univ n m, mul_comm]
  let src := (Finset.univ.filter (@IsOptimalPowerContamFinset n (m - 2))) ×ˢ
    (Finset.univ : Finset (Fin n))
  let img := src.image (fun p ↦ extendOptimalRight (by omega) p.1 p.2)
  have hsrc_card : src.card =
      (Finset.univ.filter (@IsOptimalPowerContamFinset n (m - 2))).card * n := by
    simp [src]
  have hcard_img : img.card = src.card :=
    Finset.card_image_of_injective src (extendOptimalRight_injective (by omega))
  rw [← hsrc_card, ← hcard_img]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨S₀, r⟩, hp, rfl⟩
    rw [Finset.mem_product, Finset.mem_filter] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isOptimalPowerContamFinset_extendOptimalRight hn hmn hm hp.1.2 r⟩
  · intro heq
    obtain ⟨S, hS_opt, hS_not⟩ := exists_optimal_not_contaminating_restrictLeftSubgrid hn hmn hm
    have hmem : S ∈ img := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_opt⟩
    rcases Finset.mem_image.mp hmem with ⟨⟨S₀, r⟩, hp, rfl⟩
    rw [Finset.mem_product, Finset.mem_filter] at hp
    rw [restrictLeftSubgrid_extendOptimalRight (by omega)] at hS_not
    exact hS_not ((isOptimalPowerContamFinset_def S₀).mp hp.1.2).1

end BoundsAndExtensions

end Papers.arxiv_2509_12756
