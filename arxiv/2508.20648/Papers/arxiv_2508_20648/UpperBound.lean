module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarosław Grytczuk, Andrzej P. Kisielewicz,
   Krzysztof Przesławski, "Neighborly boxes and strings with jokers; constructions and
   asymptotics", arXiv:2508.20648v1, https://arxiv.org/abs/2508.20648v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20648.Defs
public import PaperLib.Combinatorics.SetFamily.KleitmanDiameter

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper Bound for $n(k, d)$ and Exact Evaluation of $n(d - 1, d)$

Formalization of the Section 3 upper bound on the maximum size $n(k, d)$ of a family of pairwise
$k$-neighborly boxes in $\mathbb{R}^d$, proved under standard Lean axioms using Kleitman's
isodiametric inequality (`Finset.card_le_kleitmanBallBound_of_hammingDist_le`) and subcube
antipodal packing.

## Main declarations

- `jokerCount`, `ternarySubcube`, `card_ternarySubcube`,
  `disjoint_ternarySubcube_of_isKNeighborlyCode`, `disjoint_ternarySubcube_setAntipode`:
  subcube sizes and disjointness/antipodal disjointness for $k$-neighborly ternary codes.
- `jokerSlice`, `subcubeSlice`, `sum_card_jokerSlice_eq`, `card_subcubeSlice`,
  `sum_two_pow_mul_card_jokerSlice_le`, `antipodal_packing_ineq`, `antipodal_packing_zero`,
  `antipodal_packing_one`, `card_jokerSlice_zero_le_kleitmanBallBound`, `two_pow_sub_mul_card_le`:
  joker-count slice decomposition, antipodal packing bounds, Kleitman slice bound, and core
  combinatorial inequality.
- `neighborlyBoxNumber_le_kleitman`, `neighborlyBoxNumber_le_of_even`,
  `neighborlyBoxNumber_le_of_odd`: Cheng–Wang–Xu–Yip upper bounds on $n(k, d)$.
- `two_mul_sum_choose_le_two_pow`, `kleitmanBallBound_le_two_pow_pred`,
  `two_mul_neighborlyBoxNumber_le`, `neighborlyBoxNumber_le_two_pow_add_div_two`,
  `neighborlyBoxNumber_pred_eq`, `neighborlyBoxNumber_sub_le`: half-cube binomial bound,
  Section 3 corollary $n(k, d) \le \frac{1}{2}(2^d + 2^k)$, exact formula
  $n(d - 1, d) = 3 \cdot 2^{d - 2}$, and unified upper bound for $n(d - s, d)$.

## Source correspondence

- Section 1 (`Boxes_n_d-s,d__28.08.tex`): `neighborlyBoxNumber_pred_eq`.
- Section 3 (`Boxes_n_d-s,d__28.08.tex`, Cheng–Wang–Xu–Yip `arXiv:2301.06485v1` Corollary 1.6
  and following corollary): `neighborlyBoxNumber_le_kleitman`, `neighborlyBoxNumber_le_of_even`,
  `neighborlyBoxNumber_le_of_odd`, `two_mul_neighborlyBoxNumber_le`,
  `neighborlyBoxNumber_le_two_pow_add_div_two`, `neighborlyBoxNumber_sub_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_20648

open PaperLib.NeighborlyBox Finset

/-! ### Subcube Size and Antipodal Disjointness -/

/-- Decidability of binary-ternary matching `MatchesBinary`. -/
@[instance_reducible]
def instDecidableMatchesBinary {d : ℕ} (w : BinaryWord d) (u : TernaryWord d) :
    Decidable (MatchesBinary w u) :=
  decidable_of_iff (∀ i : Fin d, u i ≠ .joker → TernarySymbol.ofBool (w i) = u i)
    matchesBinary_iff.symm

attribute [local instance] instDecidableMatchesBinary

/-- Number of joker coordinates `u i = .joker` in a ternary word `u : TernaryWord d`. -/
def jokerCount {d : ℕ} (u : TernaryWord d) : ℕ :=
  #{i : Fin d | u i = .joker}

/-- Definitional equation for `jokerCount`. -/
theorem jokerCount_def {d : ℕ} (u : TernaryWord d) :
    jokerCount u = #{i : Fin d | u i = .joker} := by rfl

/-- The number of joker coordinates in a length-`d` ternary word is at most `d`. -/
theorem jokerCount_le {d : ℕ} (u : TernaryWord d) : jokerCount u ≤ d :=
  (card_filter_le _ _).trans_eq (Fintype.card_fin d)

/-- The binary subcube $C_u \subseteq I^d$ of binary words matching `u : TernaryWord d`. -/
def ternarySubcube {d : ℕ} (u : TernaryWord d) : Finset (BinaryWord d) :=
  univ.filter fun x ↦ MatchesBinary x u

/-- Definitional equation for `ternarySubcube`. -/
theorem ternarySubcube_def {d : ℕ} (u : TernaryWord d) :
    ternarySubcube u = univ.filter fun x ↦ MatchesBinary x u := by rfl

/-- Membership in `ternarySubcube u` is equivalent to `MatchesBinary x u`. -/
@[simp]
theorem mem_ternarySubcube {d : ℕ} {u : TernaryWord d} {x : BinaryWord d} :
    x ∈ ternarySubcube u ↔ MatchesBinary x u := by
  simp [ternarySubcube_def]

/-- A ternary word with `j` jokers covers a binary subcube of cardinality `2 ^ j`. -/
theorem card_ternarySubcube {d : ℕ} (u : TernaryWord d) :
    #(ternarySubcube u) = 2 ^ jokerCount u := by
  let J : Finset (Fin d) := univ.filter fun i ↦ u i = .joker
  have hJcard : #J = jokerCount u := by rw [jokerCount_def]
  have hdom : #(univ : Finset (J → Bool)) = 2 ^ jokerCount u := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hJcard]
  rw [← hdom]
  symm
  refine card_bij
    (fun (g : J → Bool) _ ↦ (fun i : Fin d ↦
      if hi : i ∈ J then g ⟨i, hi⟩ else decide (u i = .one) : BinaryWord d))
    (fun g _ ↦ ?_) (fun g₁ _ g₂ _ h ↦ ?_) (fun x hx ↦ ?_)
  · rw [mem_ternarySubcube, matchesBinary_iff]
    intro i hui
    have hi : i ∉ J := by simp [J, hui]
    simp only [hi, ↓reduceDIte]
    cases hu : u i <;> simp_all
  · funext ⟨i, hi⟩
    have hfun := congrFun h i
    simpa [hi] using hfun
  · rw [mem_ternarySubcube, matchesBinary_iff] at hx
    refine ⟨fun i ↦ x i.1, mem_univ _, funext fun i ↦ ?_⟩
    by_cases hi : i ∈ J
    · simp [hi]
    · have hui : u i ≠ .joker := by simpa [J] using hi
      have hxi := hx i hui
      simp only [hi, ↓reduceDIte]
      cases hu : u i <;> cases hbx : x i <;> simp_all

/-- Distinct words in a `k`-neighborly code have disjoint binary subcubes. -/
theorem disjoint_ternarySubcube_of_isKNeighborlyCode {d k : ℕ}
    {U : Finset (TernaryWord d)} (hU : IsKNeighborlyCode k U) {u v : TernaryWord d}
    (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v) :
    Disjoint (ternarySubcube u) (ternarySubcube v) := by
  rw [disjoint_left]
  intro x hxu hxv
  rw [mem_ternarySubcube] at hxu hxv
  have hzero : ternaryDist u v = 0 :=
    (ternaryDist_eq_zero_iff_exists_matchesBinary u v).mpr ⟨x, hxu, hxv⟩
  have hpos := (isKNeighborlyCode_iff.mp hU hu hv huv).1
  omega

/-- Antipodal disjointness lemma: if `u, v ∈ U` belong to a `k`-neighborly code and
`jokerCount u + jokerCount v < d - k`, then `ternarySubcube u` is disjoint from
`setAntipode (ternarySubcube v)`. -/
theorem disjoint_ternarySubcube_setAntipode {d k : ℕ}
    {U : Finset (TernaryWord d)} (hU : IsKNeighborlyCode k U) {u v : TernaryWord d}
    (hu : u ∈ U) (hv : v ∈ U) (hsum : jokerCount u + jokerCount v < d - k) :
    Disjoint (ternarySubcube u) (setAntipode (ternarySubcube v)) := by
  rw [disjoint_left]
  intro x hxu hxv
  rw [mem_setAntipode, mem_ternarySubcube, matchesBinary_iff] at hxv
  rw [mem_ternarySubcube, matchesBinary_iff] at hxu
  let both : Finset (Fin d) := univ.filter fun i ↦ u i ≠ .joker ∧ v i ≠ .joker
  have hdist_le : ternaryDist u v ≤ k := by
    by_cases huv : u = v
    · subst huv; simp
    · exact (isKNeighborlyCode_iff.mp hU hu hv huv).2
  have hboth_le_dist : #both ≤ ternaryDist u v := by
    rw [ternaryDist_eq_card_filter]
    refine card_le_card fun i hi ↦ ?_
    simp only [both, mem_filter, mem_univ, true_and] at hi ⊢
    refine ⟨fun heq ↦ ?_, hi.1, hi.2⟩
    have h1 := hxu i hi.1
    have h2 := hxv i hi.2
    rw [binAntipode_apply] at h2
    have hof : TernarySymbol.ofBool (x i) = TernarySymbol.ofBool (!(x i)) :=
      h1.trans (heq.trans h2.symm)
    cases hxi : x i <;> simp [hxi] at hof
  have hcomp : univ \ both ⊆
      (univ.filter fun i : Fin d ↦ u i = .joker) ∪
        (univ.filter fun i : Fin d ↦ v i = .joker) := by
    intro i hi
    simp only [both, mem_sdiff, mem_univ, mem_filter, true_and, not_and, not_not,
      mem_union] at hi ⊢
    exact by_cases Or.inl (fun hu0 ↦ Or.inr (hi hu0))
  have hcard_sdiff : d - #both ≤ jokerCount u + jokerCount v := by
    rw [show d - #both = #(univ \ both) by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin], jokerCount_def, jokerCount_def]
    exact (card_le_card hcomp).trans (card_union_le _ _)
  have hle_both : #both ≤ d := (card_filter_le _ _).trans_eq (Fintype.card_fin d)
  omega

/-! ### Joker-Count Slice Decomposition and Antipodal Packing -/

/-- Slice of a ternary code `U` consisting of words with exactly `j` joker coordinates. -/
def jokerSlice {d : ℕ} (U : Finset (TernaryWord d)) (j : ℕ) : Finset (TernaryWord d) :=
  U.filter fun u ↦ jokerCount u = j

/-- Definitional equation for `jokerSlice`. -/
theorem jokerSlice_def {d : ℕ} (U : Finset (TernaryWord d)) (j : ℕ) :
    jokerSlice U j = U.filter fun u ↦ jokerCount u = j := by rfl

/-- Membership characterization for `jokerSlice`. -/
@[simp]
theorem mem_jokerSlice {d : ℕ} {U : Finset (TernaryWord d)} {j : ℕ} {u : TernaryWord d} :
    u ∈ jokerSlice U j ↔ u ∈ U ∧ jokerCount u = j := by
  simp [jokerSlice_def]

/-- Union of binary subcubes covered by words in `jokerSlice U j`. -/
def subcubeSlice {d : ℕ} (U : Finset (TernaryWord d)) (j : ℕ) : Finset (BinaryWord d) :=
  (jokerSlice U j).biUnion ternarySubcube

/-- Definitional equation for `subcubeSlice`. -/
theorem subcubeSlice_def {d : ℕ} (U : Finset (TernaryWord d)) (j : ℕ) :
    subcubeSlice U j = (jokerSlice U j).biUnion ternarySubcube := by rfl

/-- Membership characterization for `subcubeSlice`. -/
@[simp]
theorem mem_subcubeSlice {d : ℕ} {U : Finset (TernaryWord d)} {j : ℕ} {x : BinaryWord d} :
    x ∈ subcubeSlice U j ↔ ∃ u ∈ jokerSlice U j, x ∈ ternarySubcube u := by
  simp [subcubeSlice_def]

/-- In any `k`-neighborly code of size at least `2`, every codeword has strictly fewer than `d`
jokers. -/
theorem jokerCount_lt_of_isKNeighborlyCode {d k : ℕ} {U : Finset (TernaryWord d)}
    (hU : IsKNeighborlyCode k U) (hcard : 2 ≤ #U) {u : TernaryWord d} (hu : u ∈ U) :
    jokerCount u < d := by
  by_contra! hge
  have hall : univ.filter (fun i : Fin d ↦ u i = .joker) = univ := by
    rw [← card_eq_iff_eq_univ, Fintype.card_fin, ← jokerCount_def]
    exact le_antisymm (jokerCount_le u) hge
  obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.mp (by omega : 1 < #U)
  obtain ⟨y, hy, hyu⟩ : ∃ y ∈ U, y ≠ u :=
    if hvu : v = u then ⟨w, hw, fun h ↦ hvw (hvu.trans h.symm)⟩ else ⟨v, hv, hvu⟩
  have hdist_pos : 1 ≤ ternaryDist u y := (isKNeighborlyCode_iff.mp hU hu hy hyu.symm).1
  have hdist_zero : ternaryDist u y = 0 := by
    rw [ternaryDist_eq_card_filter, card_eq_zero, eq_empty_iff_forall_notMem]
    intro i hi
    have himem : i ∈ univ.filter (fun j : Fin d ↦ u j = .joker) := by rw [hall]; exact mem_univ i
    exact (mem_filter.mp hi).2.2.1 (mem_filter.mp himem).2
  omega

/-- A `k`-neighborly code of size at least `2` is partitioned by its `jokerSlice`s for `j < d`. -/
theorem sum_card_jokerSlice_eq {d k : ℕ} {U : Finset (TernaryWord d)}
    (hU : IsKNeighborlyCode k U) (hcard : 2 ≤ #U) :
    ∑ j ∈ range d, #(jokerSlice U j) = #U := by
  symm
  simpa [jokerSlice_def] using
    Finset.card_eq_sum_card_fiberwise (f := jokerCount) (s := U) (t := range d)
      fun u hu ↦ mem_range.mpr (jokerCount_lt_of_isKNeighborlyCode hU hcard hu)

/-- Cardinality of `subcubeSlice U j` equals `2 ^ j * #(jokerSlice U j)`. -/
theorem card_subcubeSlice {d k : ℕ} {U : Finset (TernaryWord d)}
    (hU : IsKNeighborlyCode k U) (j : ℕ) :
    #(subcubeSlice U j) = 2 ^ j * #(jokerSlice U j) := by
  rw [subcubeSlice_def, card_biUnion]
  · calc
      ∑ u ∈ jokerSlice U j, #(ternarySubcube u)
        = ∑ u ∈ jokerSlice U j, 2 ^ j := by
          refine sum_congr rfl fun u hu ↦ ?_
          rw [card_ternarySubcube, (mem_jokerSlice.mp hu).2]
      _ = #(jokerSlice U j) * 2 ^ j := by simp
      _ = 2 ^ j * #(jokerSlice U j) := Nat.mul_comm _ _
  · intro u₁ hu₁ u₂ hu₂ hne
    exact disjoint_ternarySubcube_of_isKNeighborlyCode hU
      (mem_jokerSlice.mp hu₁).1 (mem_jokerSlice.mp hu₂).1 hne

/-- Subcube slices for distinct joker counts are disjoint. -/
theorem disjoint_subcubeSlice {d k : ℕ} {U : Finset (TernaryWord d)}
    (hU : IsKNeighborlyCode k U) {j₁ j₂ : ℕ} (hj : j₁ ≠ j₂) :
    Disjoint (subcubeSlice U j₁) (subcubeSlice U j₂) := by
  rw [disjoint_left]
  intro x hx₁ hx₂
  rw [mem_subcubeSlice] at hx₁ hx₂
  obtain ⟨u₁, hu₁, hxu₁⟩ := hx₁
  obtain ⟨u₂, hu₂, hxu₂⟩ := hx₂
  have h1 := mem_jokerSlice.mp hu₁
  have h2 := mem_jokerSlice.mp hu₂
  have hne : u₁ ≠ u₂ := fun h ↦ hj (h1.2.symm.trans (h ▸ h2.2))
  exact disjoint_left.mp (disjoint_ternarySubcube_of_isKNeighborlyCode hU h1.1 h2.1 hne) hxu₁ hxu₂

/-- Antipodal images of subcube slices for distinct joker counts are disjoint. -/
theorem disjoint_setAntipode_subcubeSlice {d k : ℕ} {U : Finset (TernaryWord d)}
    (hU : IsKNeighborlyCode k U) {j₁ j₂ : ℕ} (hj : j₁ ≠ j₂) :
    Disjoint (setAntipode (subcubeSlice U j₁)) (setAntipode (subcubeSlice U j₂)) := by
  rw [disjoint_left]
  intro x hx₁ hx₂
  rw [mem_setAntipode] at hx₁ hx₂
  exact disjoint_left.mp (disjoint_subcubeSlice hU hj) hx₁ hx₂

/-- A subcube slice `j₁` and the antipodal subcube slice `j₂` are disjoint whenever
`j₁ + j₂ < d - k`. -/
theorem disjoint_subcubeSlice_setAntipode {d k : ℕ} {U : Finset (TernaryWord d)}
    (hU : IsKNeighborlyCode k U) {j₁ j₂ : ℕ} (hsum : j₁ + j₂ < d - k) :
    Disjoint (subcubeSlice U j₁) (setAntipode (subcubeSlice U j₂)) := by
  rw [disjoint_left]
  intro x hx₁ hx₂
  rw [mem_subcubeSlice] at hx₁
  rw [mem_setAntipode, mem_subcubeSlice] at hx₂
  obtain ⟨u₁, hu₁, hxu₁⟩ := hx₁
  obtain ⟨u₂, hu₂, hxu₂⟩ := hx₂
  have h1 := mem_jokerSlice.mp hu₁
  have h2 := mem_jokerSlice.mp hu₂
  have hsum' : jokerCount u₁ + jokerCount u₂ < d - k := by rw [h1.2, h2.2]; exact hsum
  have hdisj := disjoint_ternarySubcube_setAntipode hU h1.1 h2.1 hsum'
  exact disjoint_left.mp hdisj hxu₁ (mem_setAntipode.mpr hxu₂)

/-- Total subcube packing bound `I_total`: `∑ j < d, 2 ^ j * #(jokerSlice U j) ≤ 2 ^ d`. -/
theorem sum_two_pow_mul_card_jokerSlice_le {d k : ℕ} {U : Finset (TernaryWord d)}
    (hU : IsKNeighborlyCode k U) :
    ∑ j ∈ range d, 2 ^ j * #(jokerSlice U j) ≤ 2 ^ d := by
  have hcard_eq :
      ∑ j ∈ range d, 2 ^ j * #(jokerSlice U j) = #((range d).biUnion (subcubeSlice U)) := by
    rw [card_biUnion]
    · exact sum_congr rfl fun j _ ↦ (card_subcubeSlice hU j).symm
    · intro j₁ _ j₂ _ hj
      exact disjoint_subcubeSlice hU hj
  rw [hcard_eq]
  calc
    #((range d).biUnion (subcubeSlice U))
      ≤ #(univ : Finset (BinaryWord d)) := card_le_univ _
    _ = 2 ^ d := by simp

/-- General antipodal packing inequality: for any `r < d - k`,
`(∑ j ≤ r, 2 ^ j * N_j) + (∑ j < d - k - r, 2 ^ j * N_j) ≤ 2 ^ d`. -/
theorem antipodal_packing_ineq {d k r : ℕ} {U : Finset (TernaryWord d)}
    (hU : IsKNeighborlyCode k U) (hr : r < d - k) :
    (∑ j ∈ range (r + 1), 2 ^ j * #(jokerSlice U j)) +
        (∑ j ∈ range (d - k - r), 2 ^ j * #(jokerSlice U j)) ≤
      2 ^ d := by
  let A : Finset (BinaryWord d) := (range (r + 1)).biUnion fun j ↦ setAntipode (subcubeSlice U j)
  let B : Finset (BinaryWord d) := (range (d - k - r)).biUnion (subcubeSlice U)
  have hA : #A = ∑ j ∈ range (r + 1), 2 ^ j * #(jokerSlice U j) := by
    rw [card_biUnion]
    · refine sum_congr rfl fun j _ ↦ ?_
      rw [card_setAntipode, card_subcubeSlice hU j]
    · intro j₁ _ j₂ _ hj
      exact disjoint_setAntipode_subcubeSlice hU hj
  have hB : #B = ∑ j ∈ range (d - k - r), 2 ^ j * #(jokerSlice U j) := by
    rw [card_biUnion]
    · exact sum_congr rfl fun j _ ↦ card_subcubeSlice hU j
    · intro j₁ _ j₂ _ hj
      exact disjoint_subcubeSlice hU hj
  have hdisj : Disjoint A B := by
    rw [disjoint_left]
    intro x hxA hxB
    simp only [A, mem_biUnion, mem_range] at hxA
    simp only [B, mem_biUnion, mem_range] at hxB
    obtain ⟨j₁, hj₁, hx₁⟩ := hxA
    obtain ⟨j₂, hj₂, hx₂⟩ := hxB
    have hsum : j₂ + j₁ < d - k := by omega
    exact disjoint_left.mp (disjoint_subcubeSlice_setAntipode hU hsum) hx₂ hx₁
  rw [← hA, ← hB, ← card_union_of_disjoint hdisj]
  calc
    #(A ∪ B) ≤ #(univ : Finset (BinaryWord d)) := card_le_univ _
    _ = 2 ^ d := by simp

/-- Antipodal packing inequality instantiated at `r = 0` (`I_0`). -/
theorem antipodal_packing_zero {d k : ℕ} {U : Finset (TernaryWord d)}
    (hU : IsKNeighborlyCode k U) (hdk : 1 ≤ d - k) :
    #(jokerSlice U 0) + ∑ j ∈ range (d - k), 2 ^ j * #(jokerSlice U j) ≤ 2 ^ d := by
  simpa using antipodal_packing_ineq hU (r := 0) (by omega)

/-- Antipodal packing inequality instantiated at `r = 1` (`I_1`). -/
theorem antipodal_packing_one {d k : ℕ} {U : Finset (TernaryWord d)}
    (hU : IsKNeighborlyCode k U) (hdk : 3 ≤ d - k) :
    #(jokerSlice U 0) + 2 * #(jokerSlice U 1) +
        ∑ j ∈ range (d - k - 1), 2 ^ j * #(jokerSlice U j) ≤
      2 ^ d := by
  have h := antipodal_packing_ineq hU (r := 1) (by omega)
  rw [sum_range_succ, sum_range_one] at h
  simpa [pow_zero, pow_one, one_mul, add_assoc] using h

/-- Kleitman's isodiametric bound on the zero-joker slice `jokerSlice U 0` whenever `k < d`. -/
theorem card_jokerSlice_zero_le_kleitmanBallBound {d k : ℕ} {U : Finset (TernaryWord d)}
    (hU : IsKNeighborlyCode k U) (hk : k < d) :
    #(jokerSlice U 0) ≤ Finset.kleitmanBallBound d k := by
  let toBin : TernaryWord d → BinaryWord d := fun u i ↦ decide (u i = .one)
  have hrecover : ∀ u ∈ jokerSlice U 0, binToTernary (toBin u) = u := by
    intro u hu
    have hj0 : jokerCount u = 0 := (mem_jokerSlice.mp hu).2
    ext i
    have hneq : u i ≠ .joker := by
      intro hi
      have hpos : 0 < jokerCount u := by
        rw [jokerCount_def]
        exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
      omega
    rw [binToTernary_apply]
    cases h : u i <;> simp_all [toBin]
  let A : Finset (BinaryWord d) := (jokerSlice U 0).image toBin
  have hinj : Set.InjOn toBin (jokerSlice U 0 : Set (TernaryWord d)) := by
    intro u hu v hv huv
    rw [← hrecover u hu, ← hrecover v hv, huv]
  have hcard : #A = #(jokerSlice U 0) := card_image_of_injOn hinj
  have hdiam : ∀ x ∈ A, ∀ y ∈ A, hammingDist x y ≤ k := by
    intro x hx y hy
    simp only [A, mem_image] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    rw [← ternaryDist_binToTernary, hrecover u hu, hrecover v hv]
    by_cases huv : u = v
    · subst huv; simp
    · exact (isKNeighborlyCode_iff.mp hU (mem_jokerSlice.mp hu).1
        (mem_jokerSlice.mp hv).1 huv).2
  have hkleit := Finset.card_le_kleitmanBallBound_of_hammingDist_le
    (by simpa [Fintype.card_fin] using hk) hdiam
  rw [Fintype.card_fin] at hkleit
  exact hcard ▸ hkleit

/-- Core `ℕ`-inequality combining `I_total`, `I_0`, and `I_1` for `1 ≤ k` and `k ≤ d - 2`. -/
theorem two_pow_sub_mul_card_le {d k : ℕ} {U : Finset (TernaryWord d)}
    (hU : IsKNeighborlyCode k U) (hk1 : 1 ≤ k) (hkd : k ≤ d - 2) :
    2 ^ (d - k) * #U ≤
      2 ^ (d - k) * (2 ^ (d - 2) + 2 ^ k) + (2 ^ (d - k - 1) - 1) * #(jokerSlice U 0) := by
  set s := d - k
  have hs2 : 2 ≤ s := by omega
  have hsd : s < d := by omega
  have hd2 : 2 ≤ d := by omega
  by_cases hcard : #U < 2
  · have hU1 : #U ≤ 1 := by omega
    have hpow : 1 ≤ 2 ^ (d - 2) + 2 ^ k :=
      le_trans (Nat.one_le_pow _ _ (by omega)) (Nat.le_add_right _ _)
    calc
      2 ^ s * #U ≤ 2 ^ s * 1 := Nat.mul_le_mul_left _ hU1
      _ ≤ 2 ^ s * (2 ^ (d - 2) + 2 ^ k) := Nat.mul_le_mul_left _ hpow
      _ ≤ 2 ^ s * (2 ^ (d - 2) + 2 ^ k) + (2 ^ (s - 1) - 1) * #(jokerSlice U 0) :=
        Nat.le_add_right _ _
  · push Not at hcard
    have hsumU : ∑ j ∈ range d, #(jokerSlice U j) = #U := sum_card_jokerSlice_eq hU hcard
    have hItot : ∑ j ∈ range d, 2 ^ j * #(jokerSlice U j) ≤ 2 ^ d :=
      sum_two_pow_mul_card_jokerSlice_le hU
    have hI0 : #(jokerSlice U 0) + ∑ j ∈ range s, 2 ^ j * #(jokerSlice U j) ≤ 2 ^ d :=
      antipodal_packing_zero hU (by omega)
    have hrhs_id : 2 ^ s * (2 ^ (d - 2) + 2 ^ k) = (2 ^ (s - 2) + 1) * 2 ^ d := by
      have hpow1 : 2 ^ s * 2 ^ (d - 2) = 2 ^ (s - 2) * 2 ^ d := by
        rw [← pow_add, ← pow_add, show s + (d - 2) = (s - 2) + d by omega]
      have hpow2 : 2 ^ s * 2 ^ k = 2 ^ d := by rw [← pow_add, show s + k = d by omega]
      rw [Nat.mul_add, hpow1, hpow2, Nat.add_mul, Nat.one_mul]
    have hsplit : ∀ (r : ℕ) (f : ℕ → ℕ), r ≤ d →
        ∑ j ∈ range r, f j = ∑ j ∈ range d, (if j < r then f j else 0) := by
      intro r f hr
      rw [← sum_filter, show (range d).filter (· < r) = range r from by
        ext j; simp only [mem_filter, mem_range]; omega]
    have hN0_sum : #(jokerSlice U 0) =
        ∑ j ∈ range d, if j = 0 then #(jokerSlice U j) else 0 := by
      simp [mem_range.mpr (by omega : 0 < d)]
    have hN0_rem : (2 ^ (s - 1) - 1) * #(jokerSlice U 0) =
        ∑ j ∈ range d, (if j = 0 then 2 ^ (s - 1) - 1 else 0) * #(jokerSlice U j) := by
      rw [hN0_sum, mul_sum]; refine sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
    have hterm_s : #(jokerSlice U 0) + ∑ j ∈ range s, 2 ^ j * #(jokerSlice U j) =
        ∑ j ∈ range d,
          ((if j = 0 then 1 else 0) + (if j < s then 2 ^ j else 0)) * #(jokerSlice U j) := by
      rw [hN0_sum, hsplit s _ hsd.le, ← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
    rcases eq_or_lt_of_le hs2 with hs_eq | hs3
    · have hs' : s = 2 := hs_eq.symm
      have hsum_ineq :
          2 ^ s * #U ≤
            (∑ j ∈ range d, 2 ^ j * #(jokerSlice U j)) +
              (#(jokerSlice U 0) + ∑ j ∈ range s, 2 ^ j * #(jokerSlice U j)) +
              (2 ^ (s - 1) - 1) * #(jokerSlice U 0) := by
        rw [← hsumU, mul_sum, hterm_s, hN0_rem]
        simp only [← sum_add_distrib]
        refine sum_le_sum fun j _ ↦ ?_
        have hcoeff :
            2 ^ s ≤
              2 ^ j + ((if j = 0 then 1 else 0) + (if j < s then 2 ^ j else 0)) +
                (if j = 0 then 2 ^ (s - 1) - 1 else 0) := by
          rcases eq_or_ne j 0 with rfl | hj0
          · simp [hs']
          · by_cases hjs : j < s
            · obtain rfl : j = 1 := by omega
              simp [hs']
            · have hpow_ge : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
              simp only [hj0, ↓reduceIte, hjs, add_zero]; rw [hs']; omega
        exact (Nat.mul_le_mul_right _ hcoeff).trans_eq (by ring)
      rw [hrhs_id]
      exact hsum_ineq.trans (Nat.add_le_add_right (calc
        _ ≤ 2 ^ d + 2 ^ d := Nat.add_le_add hItot hI0
        _ = (2 ^ (s - 2) + 1) * 2 ^ d := by rw [hs']; ring) _)
    · have hI1 := antipodal_packing_one hU (by omega : 3 ≤ d - k)
      let M := 2 ^ (s - 2) - 1
      have hM1 : M + 1 = 2 ^ (s - 2) := by
        have hpos : 1 ≤ 2 ^ (s - 2) := Nat.one_le_pow _ _ (by omega); omega
      have hN1_sum : #(jokerSlice U 1) =
          ∑ j ∈ range d, if j = 1 then #(jokerSlice U j) else 0 := by
        simp [mem_range.mpr (by omega : 1 < d)]
      have hterm_s1 :
          M * (#(jokerSlice U 0) + 2 * #(jokerSlice U 1) +
              ∑ j ∈ range (s - 1), 2 ^ j * #(jokerSlice U j)) =
            ∑ j ∈ range d,
              (M * ((if j = 0 then 1 else 0) + (if j = 1 then 2 else 0) +
                (if j < s - 1 then 2 ^ j else 0))) * #(jokerSlice U j) := by
        rw [hN0_sum, hN1_sum, hsplit (s - 1) _ (by omega)]
        simp only [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
      have hsum_ineq :
          2 ^ s * #U ≤
            (∑ j ∈ range d, 2 ^ j * #(jokerSlice U j)) +
              (#(jokerSlice U 0) + ∑ j ∈ range s, 2 ^ j * #(jokerSlice U j)) +
              M * (#(jokerSlice U 0) + 2 * #(jokerSlice U 1) +
                ∑ j ∈ range (s - 1), 2 ^ j * #(jokerSlice U j)) +
              (2 ^ (s - 1) - 1) * #(jokerSlice U 0) := by
        rw [← hsumU, mul_sum, hterm_s, hterm_s1, hN0_rem]
        simp only [← sum_add_distrib]
        refine sum_le_sum fun j _ ↦ ?_
        have hpow_pred : 2 * 2 ^ (s - 1) = 2 ^ s := by
          rw [mul_comm, ← pow_succ, show s - 1 + 1 = s by omega]
        have hpow_sub2 : 2 * 2 ^ (s - 2) = 2 ^ (s - 1) := by
          rw [mul_comm, ← pow_succ, show s - 2 + 1 = s - 1 by omega]
        have hpos1 : 1 ≤ 2 ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
        have hcoeff :
            2 ^ s ≤
              2 ^ j + ((if j = 0 then 1 else 0) + (if j < s then 2 ^ j else 0)) +
                M * ((if j = 0 then 1 else 0) + (if j = 1 then 2 else 0) +
                  (if j < s - 1 then 2 ^ j else 0)) +
                (if j = 0 then 2 ^ (s - 1) - 1 else 0) := by
          by_cases hj0 : j = 0
          · subst hj0
            simp only [↓reduceIte, pow_zero, show 0 < s by omega, show 0 < s - 1 by omega,
              zero_ne_one, add_zero]
            omega
          · by_cases hj1 : j = 1
            · subst hj1
              simp only [hj0, ↓reduceIte, pow_one, show 1 < s by omega, show 1 < s - 1 by omega,
                zero_add]
              omega
            · by_cases hjs1 : j < s - 1
              · have hpow4 : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
                have hpow_s : 2 ^ s = 2 ^ (s - 2) * 2 ^ 2 := by
                  rw [← pow_add, show s - 2 + 2 = s by omega]
                simp only [hj0, ↓reduceIte, hj1, show j < s by omega, hjs1, zero_add, add_zero]
                calc
                  2 ^ s = 2 ^ (s - 2) * 2 ^ 2 := hpow_s
                  _ ≤ (2 + M) * 2 ^ j := Nat.mul_le_mul (by omega) hpow4
                  _ = 2 ^ j + 2 ^ j + M * 2 ^ j := by ring
              · by_cases hjs : j < s
                · obtain rfl : j = s - 1 := by omega
                  simp only [hj0, ↓reduceIte, hj1, hjs, hjs1, zero_add, add_zero, mul_zero]; omega
                · simp only [hj0, ↓reduceIte, hj1, hjs, hjs1, add_zero, mul_zero]
                  exact Nat.pow_le_pow_right (by omega) (by omega)
        exact (Nat.mul_le_mul_right _ hcoeff).trans_eq (by ring)
      rw [hrhs_id]
      exact hsum_ineq.trans (Nat.add_le_add_right (calc
        _ ≤ 2 ^ d + 2 ^ d + M * 2 ^ d :=
          Nat.add_le_add (Nat.add_le_add hItot hI0) (Nat.mul_le_mul_left M hI1)
        _ = (M + 2) * 2 ^ d := by ring
        _ = (2 ^ (s - 2) + 1) * 2 ^ d := by rw [show M + 2 = 2 ^ (s - 2) + 1 by omega]) _)

/-! ### Cheng–Wang–Xu–Yip Upper Bounds on `n(k, d)` -/

/-- Cheng–Wang–Xu–Yip upper bound on `neighborlyBoxNumber k d` in terms of Kleitman's
isodiametric bound for `1 ≤ k` and `k ≤ d - 2`. -/
theorem neighborlyBoxNumber_le_kleitman {k d : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d - 2) :
    (neighborlyBoxNumber k d : ℝ) ≤
      (2 : ℝ) ^ (d - 2) + (2 : ℝ) ^ k +
        (1 / 2 - 1 / (2 : ℝ) ^ (d - k)) * (Finset.kleitmanBallBound d k : ℝ) := by
  rw [neighborlyBoxNumber_eq_neighborlyCodeNumber]
  obtain ⟨U, hU, hcard⟩ := exists_isKNeighborlyCode_card_eq k d
  have hcore := two_pow_sub_mul_card_le hU hk1 hkd
  have hkleit := card_jokerSlice_zero_le_kleitmanBallBound hU (by omega : k < d)
  have hcomb :
      2 ^ (d - k) * neighborlyCodeNumber k d ≤
        2 ^ (d - k) * (2 ^ (d - 2) + 2 ^ k) +
          (2 ^ (d - k - 1) - 1) * Finset.kleitmanBallBound d k := by
    rw [← hcard]
    exact hcore.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hkleit) _)
  have hcast :
      ((2 : ℝ) ^ (d - k)) * (neighborlyCodeNumber k d : ℝ) ≤
        ((2 : ℝ) ^ (d - k)) * ((2 : ℝ) ^ (d - 2) + (2 : ℝ) ^ k) +
          ((2 : ℝ) ^ (d - k - 1) - 1) * (Finset.kleitmanBallBound d k : ℝ) := by
    have h1 : 1 ≤ 2 ^ (d - k - 1) := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast (by
      simpa [Nat.cast_sub h1] using hcomb)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (d - k) := by positivity
  have hpow : (2 : ℝ) ^ (d - k) = 2 * (2 : ℝ) ^ (d - k - 1) := by
    rw [← pow_succ', show d - k - 1 + 1 = d - k by omega]
  refine le_of_mul_le_mul_left ?_ hpos
  calc
    (2 : ℝ) ^ (d - k) * (neighborlyCodeNumber k d : ℝ)
      ≤ (2 : ℝ) ^ (d - k) * ((2 : ℝ) ^ (d - 2) + (2 : ℝ) ^ k) +
          ((2 : ℝ) ^ (d - k - 1) - 1) * (Finset.kleitmanBallBound d k : ℝ) := hcast
    _ = (2 : ℝ) ^ (d - k) *
          ((2 : ℝ) ^ (d - 2) + (2 : ℝ) ^ k +
            (1 / 2 - 1 / (2 : ℝ) ^ (d - k)) * (Finset.kleitmanBallBound d k : ℝ)) := by
      rw [hpow]
      have hne : (2 : ℝ) ^ (d - k - 1) ≠ 0 := by positivity
      field_simp

/-- Even-$k$ form of the Cheng–Wang–Xu–Yip upper bound for `1 ≤ 2 * t` and `2 * t ≤ d - 2`. -/
theorem neighborlyBoxNumber_le_of_even {t d : ℕ} (hk1 : 1 ≤ 2 * t) (hkd : 2 * t ≤ d - 2) :
    (neighborlyBoxNumber (2 * t) d : ℝ) ≤
      (2 : ℝ) ^ (d - 2) + (2 : ℝ) ^ (2 * t) +
        (1 / 2 - 1 / (2 : ℝ) ^ (d - 2 * t)) * ∑ i ∈ Finset.Icc 0 t, (d.choose i : ℝ) := by
  have h := neighborlyBoxNumber_le_kleitman hk1 hkd
  have hsum :
      (Finset.kleitmanBallBound d (2 * t) : ℝ) = ∑ i ∈ Finset.Icc 0 t, (d.choose i : ℝ) := by
    rw [Finset.kleitmanBallBound_two_mul,
      show range (t + 1) = Icc 0 t from by ext; simp, Nat.cast_sum]
  rwa [hsum] at h

/-- Odd-$k$ form of the Cheng–Wang–Xu–Yip upper bound for `2 * t + 1 ≤ d - 2`. -/
theorem neighborlyBoxNumber_le_of_odd {t d : ℕ} (hkd : 2 * t + 1 ≤ d - 2) :
    (neighborlyBoxNumber (2 * t + 1) d : ℝ) ≤
      (2 : ℝ) ^ (d - 2) + (2 : ℝ) ^ (2 * t + 1) +
        (1 - 1 / (2 : ℝ) ^ (d - (2 * t + 1) - 1)) *
          ∑ i ∈ Finset.Icc 0 t, ((d - 1).choose i : ℝ) := by
  have h := neighborlyBoxNumber_le_kleitman (by omega : 1 ≤ 2 * t + 1) hkd
  have hsum :
      (Finset.kleitmanBallBound d (2 * t + 1) : ℝ) =
        2 * ∑ i ∈ Finset.Icc 0 t, ((d - 1).choose i : ℝ) := by
    rw [Finset.kleitmanBallBound_two_mul_add_one,
      show range (t + 1) = Icc 0 t from by ext; simp, Nat.cast_mul, Nat.cast_sum]
    norm_num
  have hpow : (2 : ℝ) ^ (d - (2 * t + 1)) = 2 * (2 : ℝ) ^ (d - (2 * t + 1) - 1) := by
    rw [← pow_succ', show d - (2 * t + 1) - 1 + 1 = d - (2 * t + 1) by omega]
  rw [hsum] at h
  refine h.trans_eq ?_
  rw [hpow]
  have hne : (2 : ℝ) ^ (d - (2 * t + 1) - 1) ≠ 0 := by positivity
  field_simp

/-! ### Half-Cube Binomial Bound, Corollary, and Exact Evaluation `n(d - 1, d)` -/

/-- Half-cube binomial sum bound: if `2 * t < n`, then `2 * ∑ i ∈ Icc 0 t, n.choose i ≤ 2 ^ n`. -/
theorem two_mul_sum_choose_le_two_pow {n t : ℕ} (ht : 2 * t < n) :
    2 * ∑ i ∈ Finset.Icc 0 t, n.choose i ≤ 2 ^ n := by
  let S : Finset ℕ := Icc 0 t
  let T : Finset ℕ := S.image (n - ·)
  have hS_sub : S ⊆ range (n + 1) := by
    intro i hi
    rw [mem_Icc] at hi
    rw [mem_range]
    omega
  have hT_sub : T ⊆ range (n + 1) := by
    intro j hj
    rw [mem_image] at hj
    obtain ⟨i, _, rfl⟩ := hj
    rw [mem_range]
    omega
  have hdisj : Disjoint S T := by
    rw [disjoint_left]
    intro x hxS hxT
    rw [mem_Icc] at hxS
    rw [mem_image] at hxT
    obtain ⟨y, hyS, hy⟩ := hxT
    rw [mem_Icc] at hyS
    omega
  have hinj : Set.InjOn (n - ·) (S : Set ℕ) := by
    intro a ha b hb hab
    rw [mem_coe, mem_Icc] at ha hb
    dsimp only at hab
    omega
  have hsumT : ∑ j ∈ T, n.choose j = ∑ i ∈ S, n.choose i := by
    rw [sum_image (fun a ha b hb hab ↦ hinj ha hb hab)]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mem_Icc] at hi
    exact Nat.choose_symm (by omega)
  calc
    2 * ∑ i ∈ S, n.choose i
      = (∑ i ∈ S, n.choose i) + ∑ j ∈ T, n.choose j := by rw [two_mul, hsumT]
    _ = ∑ i ∈ S ∪ T, n.choose i := (sum_union hdisj).symm
    _ ≤ ∑ i ∈ range (n + 1), n.choose i := sum_le_sum_of_subset (union_subset hS_sub hT_sub)
    _ = 2 ^ n := Nat.sum_range_choose n

/-- Half-cube upper bound on Kleitman's bound: `2 * kleitmanBallBound d k ≤ 2 ^ d` for `1 ≤ k`
and `k ≤ d - 2`. -/
theorem kleitmanBallBound_le_two_pow_pred {k d : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d - 2) :
    2 * Finset.kleitmanBallBound d k ≤ 2 ^ d := by
  rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩ <;> subst ht
  · rw [← two_mul] at hk1 hkd ⊢
    rw [Finset.kleitmanBallBound_two_mul,
      show range (t + 1) = Icc 0 t from by ext; simp]
    exact two_mul_sum_choose_le_two_pow (by omega : 2 * t < d)
  · rw [Finset.kleitmanBallBound_two_mul_add_one,
      show range (t + 1) = Icc 0 t from by ext; simp]
    have hhalf := two_mul_sum_choose_le_two_pow (n := d - 1) (t := t) (by omega : 2 * t < d - 1)
    have hpow : 2 * 2 ^ (d - 1) = 2 ^ d := by
      rw [mul_comm, ← pow_succ, show d - 1 + 1 = d by omega]
    calc
      2 * (2 * ∑ i ∈ Icc 0 t, (d - 1).choose i)
        ≤ 2 * 2 ^ (d - 1) := Nat.mul_le_mul_left 2 hhalf
      _ = 2 ^ d := hpow

/-- Real-valued Section 3 corollary:
`neighborlyBoxNumber k d ≤ (2 ^ d + 2 ^ k) / 2` for `1 ≤ k` and `k ≤ d - 2`. -/
theorem neighborlyBoxNumber_le_two_pow_add_div_two {k d : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d - 2) :
    (neighborlyBoxNumber k d : ℝ) ≤ ((2 : ℝ) ^ d + (2 : ℝ) ^ k) / 2 := by
  have h1 := neighborlyBoxNumber_le_kleitman hk1 hkd
  have h2 : (Finset.kleitmanBallBound d k : ℝ) ≤ (2 : ℝ) ^ d / 2 := by
    have hnat : (2 * Finset.kleitmanBallBound d k : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by
      exact_mod_cast kleitmanBallBound_le_two_pow_pred hk1 hkd
    push_cast at hnat; linarith
  have hcoeff : 0 ≤ (1 / 2 - 1 / (2 : ℝ) ^ (d - k)) := by
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (d - k) := by
      exact_mod_cast (show 2 ^ 1 ≤ 2 ^ (d - k) from Nat.pow_le_pow_right (by omega) (by omega))
    have hinv : 1 / (2 : ℝ) ^ (d - k) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpow
    linarith
  have hmul := mul_le_mul_of_nonneg_left h2 hcoeff
  have hpowd : (2 : ℝ) ^ d = 4 * (2 : ℝ) ^ (d - 2) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, mul_comm, ← pow_add, show d - 2 + 2 = d by omega]
  have hpowk : (2 : ℝ) ^ d = (2 : ℝ) ^ (d - k) * (2 : ℝ) ^ k := by
    rw [← pow_add, show d - k + k = d by omega]
  have hne : (2 : ℝ) ^ (d - k) ≠ 0 := by positivity
  have hid :
      (2 : ℝ) ^ (d - 2) + (2 : ℝ) ^ k + (1 / 2 - 1 / (2 : ℝ) ^ (d - k)) * ((2 : ℝ) ^ d / 2) =
        ((2 : ℝ) ^ d + (2 : ℝ) ^ k) / 2 := by
    rw [hpowk]
    have h4 : (2 : ℝ) ^ (d - 2) = (2 : ℝ) ^ (d - k) * (2 : ℝ) ^ k / 4 := by
      rw [← hpowk, hpowd]; ring
    rw [h4]; field_simp; ring
  linarith [h1, hmul, hid.le]

/-- Integer form of the Section 3 corollary:
`2 * neighborlyBoxNumber k d ≤ 2 ^ d + 2 ^ k` for `1 ≤ k` and `k ≤ d - 2`. -/
theorem two_mul_neighborlyBoxNumber_le {k d : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d - 2) :
    2 * neighborlyBoxNumber k d ≤ 2 ^ d + 2 ^ k := by
  have hR : (2 * neighborlyBoxNumber k d : ℝ) ≤ ((2 ^ d + 2 ^ k : ℕ) : ℝ) := by
    have := neighborlyBoxNumber_le_two_pow_add_div_two hk1 hkd
    push_cast; linarith
  exact_mod_cast hR

private def predWitnessA (d : ℕ) (x : BinaryWord (d - 1)) : TernaryWord d :=
  fun i ↦ if hi : i.val = 0 then .zero else TernarySymbol.ofBool (x ⟨i.val - 1, by omega⟩)

private def predWitnessB (d : ℕ) (y : BinaryWord (d - 2)) : TernaryWord d :=
  fun i ↦
    if hi0 : i.val = 0 then .one
    else if hi1 : i.val = 1 then .joker
    else TernarySymbol.ofBool (y ⟨i.val - 2, by omega⟩)

private lemma predWitnessA_injective (d : ℕ) : Function.Injective (predWitnessA d) := by
  intro x₁ x₂ h; funext j
  have hj := congrFun h ⟨j.val + 1, by omega⟩
  simp only [predWitnessA, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
    Nat.add_sub_cancel] at hj
  cases hx₁ : x₁ j <;> cases hx₂ : x₂ j <;> simp_all

private lemma predWitnessB_injective (d : ℕ) : Function.Injective (predWitnessB d) := by
  intro y₁ y₂ h; funext j
  have hj := congrFun h ⟨j.val + 2, by omega⟩
  simp only [predWitnessB, show j.val + 2 ≠ 0 by omega, ↓reduceDIte,
    show j.val + 2 ≠ 1 by omega, Nat.add_sub_cancel] at hj
  cases hy₁ : y₁ j <;> cases hy₂ : y₂ j <;> simp_all

/-- Exact evaluation `neighborlyBoxNumber (d - 1) d = 3 * 2 ^ (d - 2)` for all `d ≥ 2`. -/
theorem neighborlyBoxNumber_pred_eq {d : ℕ} (hd : 2 ≤ d) :
    neighborlyBoxNumber (d - 1) d = 3 * 2 ^ (d - 2) := by
  rw [neighborlyBoxNumber_eq_neighborlyCodeNumber]
  refine le_antisymm ?_ ?_
  · obtain ⟨U, hU, hcard⟩ := exists_isKNeighborlyCode_card_eq (d - 1) d
    rw [← hcard]
    by_cases h2 : #U < 2
    · have hpow : 1 ≤ 2 ^ (d - 2) := Nat.one_le_pow _ _ (by omega); omega
    · push Not at h2
      have hsumU := sum_card_jokerSlice_eq hU h2
      have hItot := sum_two_pow_mul_card_jokerSlice_le hU
      have hI0 := antipodal_packing_zero hU (by omega : 1 ≤ d - (d - 1))
      have hN0_le : 2 * #(jokerSlice U 0) ≤ 2 ^ d := by
        rw [show d - (d - 1) = 1 by omega, sum_range_one, pow_zero, one_mul, ← two_mul] at hI0
        exact hI0
      have hN0_half : #(jokerSlice U 0) ≤ 2 ^ (d - 1) := by
        have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
          rw [mul_comm, ← pow_succ, show d - 1 + 1 = d by omega]
        omega
      have hN0_sum : #(jokerSlice U 0) =
          ∑ j ∈ range d, if j = 0 then #(jokerSlice U j) else 0 := by
        simp [mem_range.mpr (by omega : 0 < d)]
      have h2U : 2 * #U ≤ #(jokerSlice U 0) + ∑ j ∈ range d, 2 ^ j * #(jokerSlice U j) := by
        rw [← hsumU, mul_sum, hN0_sum, ← sum_add_distrib]
        refine sum_le_sum fun j _ ↦ ?_
        by_cases hj0 : j = 0
        · subst hj0; simp only [↓reduceIte, pow_zero, one_mul]; omega
        · have hpow2 : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
          simp only [hj0, ↓reduceIte, zero_add]
          exact Nat.mul_le_mul_right _ hpow2
      have hrhs : 2 ^ (d - 1) + 2 ^ d = 2 * (3 * 2 ^ (d - 2)) := by
        have h1 : 2 ^ (d - 1) = 2 * 2 ^ (d - 2) := by
          rw [mul_comm, ← pow_succ, show d - 2 + 1 = d - 1 by omega]
        have h2' : 2 ^ d = 4 * 2 ^ (d - 2) := by
          rw [show (4 : ℕ) = 2 ^ 2 by rfl, mul_comm, ← pow_add, show d - 2 + 2 = d by omega]
        omega
      omega
  · let A : Finset (TernaryWord d) := univ.image (predWitnessA d)
    let B : Finset (TernaryWord d) := univ.image (predWitnessB d)
    have hdisj : Disjoint A B := by
      rw [disjoint_left]; intro u huA huB
      simp only [A, mem_image, mem_univ, true_and] at huA
      simp only [B, mem_image, mem_univ, true_and] at huB
      obtain ⟨x, rfl⟩ := huA; obtain ⟨y, hy⟩ := huB
      have h0 := congrFun hy ⟨0, by omega⟩
      simp [predWitnessA, predWitnessB] at h0
    have hcardAB : #(A ∪ B) = 3 * 2 ^ (d - 2) := by
      rw [card_union_of_disjoint hdisj,
        card_image_of_injective _ (predWitnessA_injective d),
        card_image_of_injective _ (predWitnessB_injective d),
        card_univ, card_univ, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
      have h1 : 2 ^ (d - 1) = 2 * 2 ^ (d - 2) := by
        rw [mul_comm, ← pow_succ, show d - 2 + 1 = d - 1 by omega]
      omega
    have hcode : IsKNeighborlyCode (d - 1) (A ∪ B) := by
      rw [isKNeighborlyCode_iff]
      intro u hu v hv huv
      simp only [mem_union, A, B, mem_image, mem_univ, true_and] at hu hv
      have hpos : 1 ≤ ternaryDist u v := by
        rw [ternaryDist_eq_card_filter, Finset.one_le_card]
        rcases hu with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> rcases hv with ⟨x', rfl⟩ | ⟨y', rfl⟩
        · obtain ⟨j, hj⟩ := Function.ne_iff.mp fun h ↦ huv (congrArg (predWitnessA d) h)
          refine ⟨⟨j.val + 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          simp only [predWitnessA, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            Nat.add_sub_cancel, Fin.eta]
          cases hx : x j <;> cases hx' : x' j <;> simp_all
        · refine ⟨⟨0, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          simp [predWitnessA, predWitnessB]
        · refine ⟨⟨0, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          simp [predWitnessA, predWitnessB]
        · obtain ⟨j, hj⟩ := Function.ne_iff.mp fun h ↦ huv (congrArg (predWitnessB d) h)
          refine ⟨⟨j.val + 2, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          simp only [predWitnessB, show j.val + 2 ≠ 0 by omega, ↓reduceDIte,
            show j.val + 2 ≠ 1 by omega, Nat.add_sub_cancel, Fin.eta]
          cases hy : y j <;> cases hy' : y' j <;> simp_all
      have hle : ternaryDist u v ≤ d - 1 := by
        have hle_of_i0 : ∀ i₀ : Fin d, (u i₀ = .joker ∨ v i₀ = .joker ∨ u i₀ = v i₀) →
            ternaryDist u v ≤ d - 1 := by
          intro i₀ hi₀
          rw [ternaryDist_eq_card_filter]
          refine (card_le_card (t := univ.erase i₀) fun i hi ↦ ?_).trans_eq
            (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
          rw [mem_filter] at hi; rw [mem_erase]
          refine ⟨fun heq ↦ ?_, mem_univ i⟩
          subst heq; rcases hi₀ with h | h | h <;> simp_all
        rcases hu with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> rcases hv with ⟨x', rfl⟩ | ⟨y', rfl⟩
        · exact hle_of_i0 ⟨0, by omega⟩ (Or.inr <| Or.inr <| by simp [predWitnessA])
        · exact hle_of_i0 ⟨1, by omega⟩ (Or.inr <| Or.inl <| by simp [predWitnessB])
        · exact hle_of_i0 ⟨1, by omega⟩ (Or.inl <| by simp [predWitnessB])
        · exact hle_of_i0 ⟨0, by omega⟩ (Or.inr <| Or.inr <| by simp [predWitnessB])
      exact ⟨hpos, hle⟩
    exact hcardAB ▸ hcode.card_le_neighborlyCodeNumber

/-- Unified Section 3 upper bound on `n(d - s, d)` for all `1 ≤ s` and `2 * s ≤ d`:
`n(d - s, d) ≤ (1 / 2 + 1 / 2 ^ (s + 1)) * 2 ^ d`. -/
theorem neighborlyBoxNumber_sub_le {d s : ℕ} (hs : 1 ≤ s) (hds : 2 * s ≤ d) :
    (neighborlyBoxNumber (d - s) d : ℝ) ≤ (1 / 2 + 1 / (2 : ℝ) ^ (s + 1)) * (2 : ℝ) ^ d := by
  rcases eq_or_lt_of_le hs with rfl | hs2
  · have hd2 : 2 ≤ d := by omega
    rw [neighborlyBoxNumber_pred_eq hd2]
    have hpow : (2 : ℝ) ^ d = 4 * (2 : ℝ) ^ (d - 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, mul_comm, ← pow_add,
        show d - 2 + 2 = d by omega]
    push_cast
    rw [hpow]
    ring_nf
    norm_num
  · have hk1 : 1 ≤ d - s := by omega
    have hkd : d - s ≤ d - 2 := by omega
    have hcor := neighborlyBoxNumber_le_two_pow_add_div_two hk1 hkd
    have hpow : (2 : ℝ) ^ d = (2 : ℝ) ^ s * (2 : ℝ) ^ (d - s) := by
      rw [← pow_add, show s + (d - s) = d by omega]
    have hne : (2 : ℝ) ^ s ≠ 0 := by positivity
    refine hcor.trans_eq ?_
    calc
      ((2 : ℝ) ^ d + (2 : ℝ) ^ (d - s)) / 2
        = ((2 : ℝ) ^ s * (2 : ℝ) ^ (d - s) + (2 : ℝ) ^ (d - s)) / 2 := by rw [hpow]
      _ = (1 / 2 + 1 / (2 : ℝ) ^ (s + 1)) * ((2 : ℝ) ^ s * (2 : ℝ) ^ (d - s)) := by
        rw [pow_succ]
        field_simp
      _ = (1 / 2 + 1 / (2 : ℝ) ^ (s + 1)) * (2 : ℝ) ^ d := by rw [← hpow]

end Papers.arxiv_2508_20648
