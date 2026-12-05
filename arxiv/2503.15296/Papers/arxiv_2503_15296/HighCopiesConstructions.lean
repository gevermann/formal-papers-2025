module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Tian Li, Po-Wen Yang, "Constructing the
   antimagic labelings for double stars union paths on three vertices", arXiv:2503.15296 (v1),
   https://arxiv.org/abs/2503.15296v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15296.DoubleStarPartition
public import Papers.arxiv_2503_15296.SubsetSums

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# High-Copy Antimagic Labeling Constructions for $S_{a,b} + c P_3$ ($2m + 2 \le c \le 2m + 6$)

Constructive antimagic edge labelings under standard Lean axioms for the disjoint union
$S_{a,b} + c P_3$ in the five high-copy regimes $2m + 2 \le c \le 2m + 6$ (where $m = a + b + 1$,
$1 \le a \le b$, and $c \le \tau(S_{a,b})$), formalizing the second half of Section 3 of
Wei-Tian Li and Po-Wen Yang, *Constructing the antimagic labelings for double stars union paths on
three vertices* (`arXiv:2503.15296v1`).

When $2m + 2 \le c \le 2m + 6$ and $k = m + 2c$, only $c - 1$ disjoint label pairs
$\{\alpha_i, \beta_i\}$ are available from `[1, k]` with sums $k + 1, \dots, k + c - 1$, leaving a
residual label set $X = [1, k] \setminus \bigcup_{i=1}^{c-1} \{\alpha_i, \beta_i\}$ of cardinality
$m + 2 = a + b + 3$. Selecting an $(a + 1)$-element subset $W \subseteq X$ with minimum element
$w_0 \ge 3$ and assigning $\{1, w_0 - 1\}$ to the $c$-th copy of $P_3$, $w_0$ to the internal
double-star edge, $W \setminus \{w_0\}$ to the left star, and
$X \setminus (W \cup \{1, w_0 - 1\})$ to the right star yields an antimagic labeling either when
$\sum W = k + c$ or when $W = [3, a + 3]$ has sum strictly exceeding $k + c$.

## Main declarations

- **Unified $W$-set labeling templates**:
  `isAntimagic_of_high_c_exact_sum`, `isAntimagic_of_high_c_min_interval`.
- **Quadratic floor threshold bounds on `tauZero`**:
  `sixteen_le_of_two_mul_add_two_le_tauZero`, `nineteen_le_of_two_mul_add_three_le_tauZero`,
  `twenty_one_le_of_two_mul_add_four_le_tauZero`, `twenty_four_le_of_two_mul_add_five_le_tauZero`,
  `twenty_six_le_of_two_mul_add_six_le_tauZero`.
- **Individual high-copy regime constructions**:
  `isAntimagic_doubleStar_two_mul_add_two`, `isAntimagic_doubleStar_two_mul_add_three`,
  `isAntimagic_doubleStar_two_mul_add_four`, `isAntimagic_doubleStar_two_mul_add_five`,
  `isAntimagic_doubleStar_two_mul_add_six`.
- **Combined high-copies theorem**:
  `isAntimagic_doubleStar_unionThreePaths_of_two_mul_add_two_le`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (`lines 762–888`):
- Unified residual-$W$ labeling template (`lines 762–778`):
  `isAntimagic_of_high_c_exact_sum`, `isAntimagic_of_high_c_min_interval`.
- Case $c = 2m + 2$ (`lines 781–805`): `isAntimagic_doubleStar_two_mul_add_two`.
- Case $c = 2m + 3$ (`lines 807–830`): `isAntimagic_doubleStar_two_mul_add_three`.
- Case $c = 2m + 4$ (`lines 832–850`): `isAntimagic_doubleStar_two_mul_add_four`.
- Case $c = 2m + 5$ (`lines 852–871`): `isAntimagic_doubleStar_two_mul_add_five`.
- Case $c = 2m + 6$ (`lines 872–888`): `isAntimagic_doubleStar_two_mul_add_six`.
- Combined range $2m + 2 \le c \le \tau(S_{a,b})$:
  `isAntimagic_doubleStar_unionThreePaths_of_two_mul_add_two_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_15296

/-! ### 1. Unified Residual-$W$ Labeling Templates -/

private def highCopiesPair (k c d : ℕ) (i : Fin c) : Finset ℕ :=
  if i.val + 1 < c then pairFinset k (i.val + 1) else {1, d}

private lemma highCopiesPair_apply (k c d : ℕ) (i : Fin c) :
    highCopiesPair k c d i = if i.val + 1 < c then pairFinset k (i.val + 1) else {1, d} := rfl

private lemma card_highCopiesPair {m c d : ℕ} (hlo : 2 * m + 2 ≤ c) (hhi : c ≤ 2 * m + 6)
    (hd : 2 ≤ d) (i : Fin c) :
    (highCopiesPair (m + 2 * c) c d i).card = 2 := by
  have hp : pairCount (m + 2 * c) = c - 1 := pairCount_eq_sub_one_of_mem_Icc hlo hhi
  rw [highCopiesPair_apply]
  split_ifs with hi
  · exact card_pairFinset (by omega) (by omega)
  · exact Finset.card_pair (by omega)

private lemma sum_highCopiesPair {m c d : ℕ} (hlo : 2 * m + 2 ≤ c) (hhi : c ≤ 2 * m + 6)
    (hd : 2 ≤ d) (i : Fin c) :
    ∑ x ∈ highCopiesPair (m + 2 * c) c d i, x =
      if i.val + 1 < c then m + 2 * c + (i.val + 1) else 1 + d := by
  have hp : pairCount (m + 2 * c) = c - 1 := pairCount_eq_sub_one_of_mem_Icc hlo hhi
  rw [highCopiesPair_apply]
  split_ifs with hi
  · exact sum_pairFinset (by omega) (by omega)
  · exact Finset.sum_pair (by omega)

private lemma biUnion_highCopiesPair {k c d : ℕ} (hc : 1 ≤ c) :
    Finset.univ.biUnion (highCopiesPair k c d) = {1, d} ∪ usedPairsUnion k (c - 1) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, mem_usedPairsUnion,
    Finset.mem_Icc, highCopiesPair_apply]
  constructor
  · rintro ⟨i, hi⟩
    split_ifs at hi with hlt
    · exact Or.inr ⟨i.val + 1, ⟨by omega, by omega⟩, hi⟩
    · exact Or.inl hi
  · rintro (hx | ⟨j, ⟨hj1, hj2⟩, hxj⟩)
    · refine ⟨⟨c - 1, by omega⟩, ?_⟩
      dsimp only
      split_ifs with hlt
      · omega
      · exact hx
    · refine ⟨⟨j - 1, by omega⟩, ?_⟩
      dsimp only
      have hsub : j - 1 + 1 = j := by omega
      rw [hsub]
      split_ifs with hlt
      · exact hxj
      · omega

private lemma highCopies_partition_union {m c d eI : ℕ} {EA W : Finset ℕ}
    (hlo : 2 * m + 2 ≤ c) (hhi : c ≤ 2 * m + 6) (heI : insert eI EA = W)
    (hsub : W ∪ {1, d} ⊆ unusedLabels (m + 2 * c) (c - 1)) :
    insert eI (EA ∪ (unusedLabels (m + 2 * c) (c - 1) \ (W ∪ {1, d})) ∪
        Finset.univ.biUnion (highCopiesPair (m + 2 * c) c d)) =
      Finset.Icc 1 (m + 2 * c) := by
  set k := m + 2 * c
  set X := unusedLabels k (c - 1)
  have hp : pairCount k = c - 1 := pairCount_eq_sub_one_of_mem_Icc hlo hhi
  have hc1 : 1 ≤ c := by omega
  have hbi : Finset.univ.biUnion (highCopiesPair k c d) = {1, d} ∪ usedPairsUnion k (c - 1) :=
    biUnion_highCopiesPair hc1
  have hins : insert eI (EA ∪ (X \ (W ∪ {1, d})) ∪ Finset.univ.biUnion (highCopiesPair k c d)) =
      ((W ∪ {1, d}) ∪ (X \ (W ∪ {1, d}))) ∪ usedPairsUnion k (c - 1) := by
    rw [hbi]
    ext x
    have hxW : x = eI ∨ x ∈ EA ↔ x ∈ W := by
      rw [← heI, Finset.mem_insert]
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [hins, Finset.union_sdiff_of_subset hsub]
  dsimp only [X]
  rw [unusedLabels_def, Finset.sdiff_union_of_subset (usedPairsUnion_subset_Icc hp.symm.le)]

/-- **Exact-sum residual-$W$ template** for $2m + 2 \le c \le 2m + 6$ ($m = a + b + 1$):
if $W \subseteq X = \mathrm{unusedLabels}\,(m + 2c)\,(c - 1)$ has cardinality $a + 1$, element sum
$m + 3c$, and minimum element $w_0 \ge 3$ with $1 \in X$ and $w_0 - 1 \in X$, then
`unionThreePaths (SimpleGraph.doubleStar a b) c` is antimagic. -/
theorem isAntimagic_of_high_c_exact_sum {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc_lo : 2 * (a + b + 1) + 2 ≤ c) (hc_hi : c ≤ 2 * (a + b + 1) + 6)
    (hc_tau : (c : ℤ) ≤ tauZero (a + b + 1))
    {W : Finset ℕ} (hW_ne : W.Nonempty)
    (hW_sub : W ⊆ unusedLabels (a + b + 1 + 2 * c) (c - 1))
    (hW_card : W.card = a + 1) (hW_sum : ∑ x ∈ W, x = a + b + 1 + 3 * c)
    (hw0_ge : 3 ≤ W.min' hW_ne)
    (h1_mem : 1 ∈ unusedLabels (a + b + 1 + 2 * c) (c - 1))
    (hw0_pred_mem : W.min' hW_ne - 1 ∈ unusedLabels (a + b + 1 + 2 * c) (c - 1)) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagic := by
  set m := a + b + 1
  set k := m + 2 * c
  set X := unusedLabels k (c - 1)
  set w₀ := W.min' hW_ne
  have hc1 : 1 ≤ c := by omega
  have hp : pairCount k = c - 1 := pairCount_eq_sub_one_of_mem_Icc hc_lo hc_hi
  have hw0_mem : w₀ ∈ W := W.min'_mem hW_ne
  have hP_sub : ({1, w₀ - 1} : Finset ℕ) ⊆ X := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1_mem
    · exact hw0_pred_mem
  have hWP_sub : W ∪ {1, w₀ - 1} ⊆ X := Finset.union_subset hW_sub hP_sub
  have hWP_disj : Disjoint W ({1, w₀ - 1} : Finset ℕ) := by
    rw [Finset.disjoint_right]
    intro x hx hxW
    have hle : w₀ ≤ x := W.min'_le x hxW
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    omega
  have hX_card : X.card = a + b + 3 := by
    dsimp only [X]
    rw [card_unusedLabels hp.symm.le]
    dsimp only [k, m]
    omega
  have hWP_card : (W ∪ {1, w₀ - 1}).card = a + 3 := by
    rw [Finset.card_union_of_disjoint hWP_disj, hW_card, Finset.card_pair (by omega)]
  let EA := W.erase w₀
  let EB := X \ (W ∪ {1, w₀ - 1})
  let Ep := highCopiesPair k c (w₀ - 1)
  have hEA_card : EA.card = a := by
    dsimp only [EA]
    rw [Finset.card_erase_of_mem hw0_mem, hW_card]
    omega
  have hEB_card : EB.card = b := by
    dsimp only [EB]
    rw [Finset.card_sdiff_of_subset hWP_sub, hX_card, hWP_card]
    omega
  have hEp_card : ∀ i : Fin c, (Ep i).card = 2 :=
    card_highCopiesPair hc_lo hc_hi (by omega)
  have hunion : insert w₀ (EA ∪ EB ∪ Finset.univ.biUnion Ep) = Finset.Icc 1 k :=
    highCopies_partition_union hc_lo hc_hi (Finset.insert_erase hw0_mem) hWP_sub
  have hwA_eq : w₀ + ∑ x ∈ EA, x = a + b + 1 + 3 * c := by
    have hadd : w₀ + ∑ x ∈ W.erase w₀, x = ∑ x ∈ W, x := Finset.add_sum_erase W id hw0_mem
    exact hadd.trans hW_sum
  have himg_Ep :
      (Finset.univ.image fun i : Fin c ↦ ∑ x ∈ Ep i, x) =
        insert w₀ (Finset.Icc (k + 1) (k + (c - 1))) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_Icc]
    constructor
    · rintro ⟨i, rfl⟩
      dsimp only [Ep]
      rw [sum_highCopiesPair hc_lo hc_hi (by omega) i]
      split_ifs with hlt
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inl (by omega)
    · rintro (rfl | ⟨hy1, hy2⟩)
      · refine ⟨⟨c - 1, by omega⟩, ?_⟩
        dsimp only [Ep]
        rw [sum_highCopiesPair hc_lo hc_hi (by omega)]
        dsimp only
        split_ifs with hlt <;> omega
      · refine ⟨⟨y - k - 1, by omega⟩, ?_⟩
        dsimp only [Ep]
        rw [sum_highCopiesPair hc_lo hc_hi (by omega)]
        dsimp only
        split_ifs with hlt <;> omega
  have hw_finset :
      insert (w₀ + ∑ x ∈ EA, x) (Finset.univ.image fun i : Fin c ↦ ∑ x ∈ Ep i, x) =
        insert w₀ (Finset.Icc (k + 1) (a + b + 1 + 3 * c)) := by
    rw [hwA_eq, himg_Ep]
    ext y
    simp only [Finset.mem_insert, Finset.mem_Icc]
    dsimp only [k, m]
    omega
  exact isAntimagic_of_prop5_partition ha hb hc1 hc_tau w₀ EA EB Ep
    hEA_card hEB_card hEp_card hunion hw_finset

/-- **Minimum-interval residual-$W$ template** for $2m + 2 \le c \le 2m + 6$ ($m = a + b + 1$):
if $2 \le a \le b$, $[1, m] \subseteq X = \mathrm{unusedLabels}\,(m + 2c)\,(c - 1)$, and
$m + 3c < \sum_{x=3}^{a+3} x$, then `unionThreePaths (SimpleGraph.doubleStar a b) c` is
antimagic. -/
theorem isAntimagic_of_high_c_min_interval {a b c : ℕ}
    (ha : 2 ≤ a) (hab : a ≤ b)
    (hc_lo : 2 * (a + b + 1) + 2 ≤ c) (hc_hi : c ≤ 2 * (a + b + 1) + 6)
    (hIcc_sub : Finset.Icc 1 (a + b + 1) ⊆ unusedLabels (a + b + 1 + 2 * c) (c - 1))
    (hsum_gt : a + b + 1 + 3 * c < ∑ x ∈ Finset.Icc 3 (a + 3), x) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagic := by
  set m := a + b + 1
  set k := m + 2 * c
  set X := unusedLabels k (c - 1)
  set W := Finset.Icc 3 (a + 3)
  have hp : pairCount k = c - 1 := pairCount_eq_sub_one_of_mem_Icc hc_lo hc_hi
  have ha3_le_m : a + 3 ≤ m := by dsimp only [m]; omega
  have hWP_eq : W ∪ ({1, 2} : Finset ℕ) = Finset.Icc 1 (a + 3) := by
    ext x
    simp only [W, Finset.mem_union, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hIcc_a3_sub : Finset.Icc 1 (a + 3) ⊆ X :=
    (Finset.Icc_subset_Icc_right ha3_le_m).trans hIcc_sub
  have hWP_sub : W ∪ ({1, 2} : Finset ℕ) ⊆ X := hWP_eq ▸ hIcc_a3_sub
  let EA := Finset.Icc 4 (a + 3)
  let EB := X \ (W ∪ ({1, 2} : Finset ℕ))
  let Ep := highCopiesPair k c 2
  have hins_EA : insert 3 EA = W := by
    ext x
    simp only [EA, W, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hEA_card : EA.card = a := by
    dsimp only [EA]
    rw [Nat.card_Icc]
    omega
  have hX_card : X.card = a + b + 3 := by
    dsimp only [X]
    rw [card_unusedLabels hp.symm.le]
    dsimp only [k, m]
    omega
  have hEB_card : EB.card = b := by
    dsimp only [EB]
    rw [hWP_eq, Finset.card_sdiff_of_subset hIcc_a3_sub, hX_card, Nat.card_Icc]
    omega
  have hEp_card : ∀ i : Fin c, (Ep i).card = 2 :=
    card_highCopiesPair hc_lo hc_hi (by omega)
  have hunion : insert 3 (EA ∪ EB ∪ Finset.univ.biUnion Ep) = Finset.Icc 1 k :=
    highCopies_partition_union hc_lo hc_hi hins_EA hWP_sub
  have hwA_eq : 3 + ∑ x ∈ EA, x = ∑ x ∈ W, x := by
    have hnot : (3 : ℕ) ∉ EA := by simp [EA]
    rw [← hins_EA, Finset.sum_insert hnot]
  have hEA_ub : ∑ x ∈ EA, x ≤ a * (a + 3) := by
    have hle := Finset.sum_le_card_nsmul EA id (a + 3) fun x hx ↦ (Finset.mem_Icc.mp hx).2
    simpa only [hEA_card, Nat.nsmul_eq_mul, id_eq] using hle
  have hEB_lb : b * (a + 4) ≤ ∑ x ∈ EB, x := by
    have hge := Finset.card_nsmul_le_sum EB (fun x ↦ x) (a + 4) fun x hx ↦ by
      dsimp only [EB] at hx
      rw [hWP_eq, Finset.mem_sdiff, Finset.mem_Icc] at hx
      have hxX : x ∈ Finset.Icc 1 k := by
        dsimp only [X] at hx
        rw [unusedLabels_def, Finset.mem_sdiff] at hx
        exact hx.1.1
      rw [Finset.mem_Icc] at hxX
      omega
    simpa only [hEB_card, Nat.nsmul_eq_mul] using hge
  have hEA_lt_EB : ∑ x ∈ EA, x < ∑ x ∈ EB, x := by
    have hstrict : a * (a + 3) < b * (a + 4) := by nlinarith
    exact lt_of_le_of_lt hEA_ub (lt_of_lt_of_le hstrict hEB_lb)
  have hwA_gt_kc : k + c < 3 + ∑ x ∈ EA, x := by
    rw [hwA_eq]
    dsimp only [k, m]
    omega
  refine isAntimagic_of_partition_weights 3 EA EB Ep hEA_card hEB_card hEp_card hunion
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro i₁ i₂ heq
    dsimp only [Ep] at heq
    rw [sum_highCopiesPair hc_lo hc_hi (by omega) i₁,
      sum_highCopiesPair hc_lo hc_hi (by omega) i₂] at heq
    apply Fin.ext
    dsimp only [k, m] at heq
    split_ifs at heq <;> omega
  · omega
  · intro i
    dsimp only [Ep]
    rw [sum_highCopiesPair hc_lo hc_hi (by omega) i]
    split_ifs with hlt <;> exact ⟨by omega, by omega⟩
  · intro i
    dsimp only [Ep]
    rw [sum_highCopiesPair hc_lo hc_hi (by omega) i]
    split_ifs with hlt
    · exact Or.inr (by dsimp only [k, m]; omega)
    · exact Or.inl rfl
  · exact Or.inr (by dsimp only [k, m] at hwA_gt_kc; omega)
  · exact Or.inr (by dsimp only [k, m] at hwA_gt_kc; omega)

private lemma isAntimagic_of_high_c_stSet {a b c u : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc_lo : 2 * (a + b + 1) + 2 ≤ c) (hc_hi : c ≤ 2 * (a + b + 1) + 6)
    (hc_tau : (c : ℤ) ≤ tauZero (a + b + 1))
    (hu_pos : 1 ≤ u)
    (hIcc_sub : Finset.Icc 1 u ⊆ unusedLabels (a + b + 1 + 2 * c) (c - 1))
    {W : Finset ℕ} (hW_sub : W ⊆ unusedLabels (a + b + 1 + 2 * c) (c - 1))
    (hW_st : IsSTSet W (a + 1) (a + b + 1 + 3 * c))
    (hW_ge3 : ∀ x ∈ W, 3 ≤ x) (hW_le_u : ∃ y ∈ W, y ≤ u) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagic := by
  rw [isSTSet_iff] at hW_st
  have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
  have hw0_ge : 3 ≤ W.min' hW_ne := hW_ge3 _ (W.min'_mem hW_ne)
  obtain ⟨y, hyW, hyu⟩ := hW_le_u
  have hw0_le : W.min' hW_ne ≤ u := (W.min'_le y hyW).trans hyu
  have h1_mem : 1 ∈ unusedLabels (a + b + 1 + 2 * c) (c - 1) :=
    hIcc_sub (Finset.mem_Icc.mpr ⟨le_rfl, hu_pos⟩)
  have hw0_pred_mem : W.min' hW_ne - 1 ∈ unusedLabels (a + b + 1 + 2 * c) (c - 1) :=
    hIcc_sub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  exact isAntimagic_of_high_c_exact_sum ha hb hc_lo hc_hi hc_tau hW_ne hW_sub
    hW_st.1 hW_st.2 hw0_ge h1_mem hw0_pred_mem

private lemma isAntimagic_of_high_c_min_or_stSet {a b c u : ℕ}
    (ha : 2 ≤ a) (hab : a ≤ b)
    (hc_lo : 2 * (a + b + 1) + 2 ≤ c) (hc_hi : c ≤ 2 * (a + b + 1) + 6)
    (hc_tau : (c : ℤ) ≤ tauZero (a + b + 1))
    (hu_m : a + b + 1 ≤ u)
    (hIcc_sub : Finset.Icc 1 u ⊆ unusedLabels (a + b + 1 + 2 * c) (c - 1))
    (hs_le : a + 1 ≤ (Finset.Icc 3 u).card)
    (hmax : a + b + 1 + 3 * c ≤ ∑ x ∈ maxSubset (Finset.Icc 3 u) (a + 1), x) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagic := by
  by_cases hmin : ∑ x ∈ minSubset (Finset.Icc 3 u) (a + 1), x ≤ a + b + 1 + 3 * c
  · obtain ⟨W, hWZ, hW_st⟩ := exists_isSTSet_subset_Icc hs_le hmin hmax
    have hW_ne : W.Nonempty := by
      rw [isSTSet_iff] at hW_st
      exact Finset.card_pos.mp (by omega)
    obtain ⟨y, hyW⟩ := hW_ne
    refine isAntimagic_of_high_c_stSet (by omega) (by omega) hc_lo hc_hi hc_tau (by omega)
      hIcc_sub (hWZ.trans ((Finset.Icc_subset_Icc_left (by omega)).trans hIcc_sub)) hW_st
      (fun x hx ↦ (Finset.mem_Icc.mp (hWZ hx)).1) ⟨y, hyW, (Finset.mem_Icc.mp (hWZ hyW)).2⟩
  · push Not at hmin
    have hmin_eq : minSubset (Finset.Icc 3 u) (a + 1) = Finset.Icc 3 (a + 3) := by
      rw [minSubset_Icc (by omega) hs_le]
      congr 1
      omega
    rw [hmin_eq] at hmin
    exact isAntimagic_of_high_c_min_interval ha hab hc_lo hc_hi
      ((Finset.Icc_subset_Icc_right hu_m).trans hIcc_sub) hmin

private lemma isAntimagic_of_high_c_insert_stSet {a b c u t r : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc_lo : 2 * (a + b + 1) + 2 ≤ c) (hc_hi : c ≤ 2 * (a + b + 1) + 6)
    (hc_tau : (c : ℤ) ≤ tauZero (a + b + 1))
    (hIcc_sub : Finset.Icc 1 u ⊆ unusedLabels (a + b + 1 + 2 * c) (c - 1))
    (hr_mem : r ∈ unusedLabels (a + b + 1 + 2 * c) (c - 1))
    (hur : u < r) (htr : t + r = a + b + 1 + 3 * c)
    (hs_le : a ≤ (Finset.Icc 3 u).card)
    (hlo : ∑ x ∈ minSubset (Finset.Icc 3 u) a, x ≤ t)
    (hhi : t ≤ ∑ x ∈ maxSubset (Finset.Icc 3 u) a, x) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagic := by
  obtain ⟨Y, hYZ, hY_st⟩ := exists_isSTSet_subset_Icc hs_le hlo hhi
  have hnot : r ∉ Y := fun hmem ↦ by
    have hle := (Finset.mem_Icc.mp (hYZ hmem)).2
    omega
  have hW_st : IsSTSet (insert r Y) (a + 1) (a + b + 1 + 3 * c) :=
    htr ▸ hY_st.insert hnot
  have hY_ne : Y.Nonempty := by
    rw [isSTSet_iff] at hY_st
    exact Finset.card_pos.mp (by omega)
  obtain ⟨y, hyY⟩ := hY_ne
  have hy_Icc := Finset.mem_Icc.mp (hYZ hyY)
  refine isAntimagic_of_high_c_stSet ha hb hc_lo hc_hi hc_tau (by omega) hIcc_sub ?_ hW_st ?_
    ⟨y, Finset.mem_insert_of_mem hyY, hy_Icc.2⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxY
    · exact hr_mem
    · exact hIcc_sub (Finset.Icc_subset_Icc_left (by omega) (hYZ hxY))
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxY
    · omega
    · exact (Finset.mem_Icc.mp (hYZ hxY)).1

private lemma isAntimagic_of_high_c_pair_union_stSet {a b c u t r₁ r₂ : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hc_lo : 2 * (a + b + 1) + 2 ≤ c) (hc_hi : c ≤ 2 * (a + b + 1) + 6)
    (hc_tau : (c : ℤ) ≤ tauZero (a + b + 1))
    (hIcc_sub : Finset.Icc 1 u ⊆ unusedLabels (a + b + 1 + 2 * c) (c - 1))
    (hr_sub : ({r₁, r₂} : Finset ℕ) ⊆ unusedLabels (a + b + 1 + 2 * c) (c - 1))
    (hur : u < r₁) (hr12 : r₁ < r₂) (htr : t + (r₁ + r₂) = a + b + 1 + 3 * c)
    (hs_le : a - 1 ≤ (Finset.Icc 3 u).card)
    (hlo : ∑ x ∈ minSubset (Finset.Icc 3 u) (a - 1), x ≤ t)
    (hhi : t ≤ ∑ x ∈ maxSubset (Finset.Icc 3 u) (a - 1), x) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagic := by
  obtain ⟨Y, hYZ, hY_st⟩ := exists_isSTSet_subset_Icc hs_le hlo hhi
  let R : Finset ℕ := {r₁, r₂}
  have hR_st : IsSTSet R 2 (r₁ + r₂) := by
    rw [isSTSet_iff]
    exact ⟨Finset.card_pair hr12.ne, Finset.sum_pair hr12.ne⟩
  have hdisj : Disjoint Y R := by
    rw [Finset.disjoint_right]
    intro x hxR hxY
    have hx_le := (Finset.mem_Icc.mp (hYZ hxY)).2
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hxR
    omega
  have hW_st : IsSTSet (Y ∪ R) (a + 1) (a + b + 1 + 3 * c) := by
    have hu := hY_st.union hR_st hdisj
    have hcard_eq : a - 1 + 2 = a + 1 := by omega
    rwa [hcard_eq, htr] at hu
  have hY_ne : Y.Nonempty := by
    rw [isSTSet_iff] at hY_st
    exact Finset.card_pos.mp (by omega)
  obtain ⟨y, hyY⟩ := hY_ne
  have hy_Icc := Finset.mem_Icc.mp (hYZ hyY)
  refine isAntimagic_of_high_c_stSet (by omega) hb hc_lo hc_hi hc_tau (by omega) hIcc_sub ?_
    hW_st ?_ ⟨y, Finset.mem_union_left _ hyY, hy_Icc.2⟩
  · exact Finset.union_subset ((hYZ.trans (Finset.Icc_subset_Icc_left (by omega))).trans hIcc_sub)
      hr_sub
  · intro x hx
    rcases Finset.mem_union.mp hx with hxY | hxR
    · exact (Finset.mem_Icc.mp (hYZ hxY)).1
    · simp only [R, Finset.mem_insert, Finset.mem_singleton] at hxR
      omega

/-! ### 2. Threshold Floor Bounds for `tauZero` -/

private lemma two_mul_add_five_sq_le_of_le_tauZero {m r : ℕ}
    (htau : 2 * (m : ℤ) + (r : ℤ) ≤ tauZero m) :
    (2 * (m : ℝ) + 2 * (r : ℝ) + 5) ^ 2 ≤ 2 * (2 * (m : ℝ) - 3) ^ 2 := by
  rw [tauZero_def] at htau
  have hfl : 2 * (m : ℤ) + (r : ℤ) + 1 ≤ ⌊(1 + Real.sqrt 2) * ((m : ℝ) - 3 / 2)⌋ := by omega
  have hreal : ((2 * (m : ℤ) + (r : ℤ) + 1 : ℤ) : ℝ) ≤
      (1 + Real.sqrt 2) * ((m : ℝ) - 3 / 2) := Int.le_floor.mp hfl
  push_cast at hreal
  have hlin : 2 * (m : ℝ) + 2 * (r : ℝ) + 5 ≤ Real.sqrt 2 * (2 * (m : ℝ) - 3) := by linarith
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2m3_pos : (0 : ℝ) < 2 * (m : ℝ) - 3 := by nlinarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hprod : (2 * (m : ℝ) + 2 * (r : ℝ) + 5) ^ 2 ≤
      (Real.sqrt 2 * (2 * (m : ℝ) - 3)) ^ 2 := by nlinarith
  rwa [mul_pow, hsq2] at hprod

/-- If $2m + 2 \le \tau_0(m)$, then $16 \le m$. -/
theorem sixteen_le_of_two_mul_add_two_le_tauZero {m : ℕ}
    (h : 2 * (m : ℤ) + 2 ≤ tauZero m) : 16 ≤ m := by
  have hsq := two_mul_add_five_sq_le_of_le_tauZero (m := m) (r := 2) h
  by_contra hlt; norm_num at hsq
  nlinarith [Nat.cast_nonneg (α := ℝ) m, show (m : ℝ) ≤ 15 by exact_mod_cast (by omega : m ≤ 15)]

/-- If $2m + 3 \le \tau_0(m)$, then $19 \le m$. -/
theorem nineteen_le_of_two_mul_add_three_le_tauZero {m : ℕ}
    (h : 2 * (m : ℤ) + 3 ≤ tauZero m) : 19 ≤ m := by
  have hsq := two_mul_add_five_sq_le_of_le_tauZero (m := m) (r := 3) h
  by_contra hlt; norm_num at hsq
  nlinarith [Nat.cast_nonneg (α := ℝ) m, show (m : ℝ) ≤ 18 by exact_mod_cast (by omega : m ≤ 18)]

/-- If $2m + 4 \le \tau_0(m)$, then $21 \le m$. -/
theorem twenty_one_le_of_two_mul_add_four_le_tauZero {m : ℕ}
    (h : 2 * (m : ℤ) + 4 ≤ tauZero m) : 21 ≤ m := by
  have hsq := two_mul_add_five_sq_le_of_le_tauZero (m := m) (r := 4) h
  by_contra hlt; norm_num at hsq
  nlinarith [Nat.cast_nonneg (α := ℝ) m, show (m : ℝ) ≤ 20 by exact_mod_cast (by omega : m ≤ 20)]

/-- If $2m + 5 \le \tau_0(m)$, then $24 \le m$. -/
theorem twenty_four_le_of_two_mul_add_five_le_tauZero {m : ℕ}
    (h : 2 * (m : ℤ) + 5 ≤ tauZero m) : 24 ≤ m := by
  have hsq := two_mul_add_five_sq_le_of_le_tauZero (m := m) (r := 5) h
  by_contra hlt; norm_num at hsq
  nlinarith [Nat.cast_nonneg (α := ℝ) m, show (m : ℝ) ≤ 23 by exact_mod_cast (by omega : m ≤ 23)]

/-- If $2m + 6 \le \tau_0(m)$, then $26 \le m$. -/
theorem twenty_six_le_of_two_mul_add_six_le_tauZero {m : ℕ}
    (h : 2 * (m : ℤ) + 6 ≤ tauZero m) : 26 ≤ m := by
  have hsq := two_mul_add_five_sq_le_of_le_tauZero (m := m) (r := 6) h
  by_contra hlt; norm_num at hsq
  nlinarith [Nat.cast_nonneg (α := ℝ) m, show (m : ℝ) ≤ 25 by exact_mod_cast (by omega : m ≤ 25)]

/-! ### 3. Antimagic Constructions for Each High-Copy Regime -/

/-- Antimagic labeling construction for $S_{a,b} + c P_3$ at $c = 2m + 2$ ($m = a + b + 1$),
when $3 \le a \le b$ and $2m + 2 \le \tau_0(m)$. -/
theorem isAntimagic_doubleStar_two_mul_add_two {a b : ℕ}
    (ha : 3 ≤ a) (hab : a ≤ b)
    (hc_tau : 2 * ((a + b + 1 : ℕ) : ℤ) + 2 ≤ tauZero (a + b + 1)) :
    (unionThreePaths (SimpleGraph.doubleStar a b) (2 * (a + b + 1) + 2)).IsAntimagic := by
  set m := a + b + 1
  have hm : 16 ≤ m := sixteen_le_of_two_mul_add_two_le_tauZero hc_tau
  set c := 2 * m + 2
  have hc_tau' : (c : ℤ) ≤ tauZero m := by push_cast [c]; exact hc_tau
  have hX_eq : unusedLabels (m + 2 * c) (c - 1) = Finset.Icc 1 m ∪ {3 * m + 2, 3 * m + 3} := by
    have hsub : c - 1 = 2 * m + 1 := by omega
    rw [hsub]
    exact unusedLabels_two_mul_add_two (by omega)
  have hIcc_sub : Finset.Icc 1 m ⊆ unusedLabels (m + 2 * c) (c - 1) :=
    hX_eq ▸ Finset.subset_union_left
  set Z := Finset.Icc 3 m
  have hZ_card : Z.card = m - 2 := by dsimp only [Z]; rw [Nat.card_Icc]; omega
  by_cases ha4 : a ≤ 4
  · have hs_le : a - 1 ≤ Z.card := by omega
    have ha_cases : a = 3 ∨ a = 4 := by omega
    exact isAntimagic_of_high_c_pair_union_stSet (u := m) (t := m + 1)
      (r₁ := 3 * m + 2) (r₂ := 3 * m + 3) (by omega) (by omega) (by omega) (by omega) hc_tau'
      hIcc_sub (hX_eq ▸ Finset.subset_union_right) (by omega) (by omega) (by dsimp only [c]; omega)
      hs_le
      (by rw [sum_minSubset_Icc hs_le]; rcases ha_cases with rfl | rfl <;> omega)
      (by rw [sum_maxSubset_Icc hs_le]; rcases ha_cases with rfl | rfl <;> omega)
  · by_cases ha9 : a ≤ 9
    · have hs_le : a ≤ Z.card := by omega
      have ha_cases : a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 := by omega
      have hr_mem : 3 * m + 2 ∈ unusedLabels (m + 2 * c) (c - 1) := by
        rw [hX_eq]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      exact isAntimagic_of_high_c_insert_stSet (u := m) (t := 4 * m + 4) (r := 3 * m + 2)
        (by omega) (by omega) (by omega) (by omega) hc_tau' hIcc_sub hr_mem (by omega)
        (by dsimp only [c]; omega) hs_le
        (by
          rw [sum_minSubset_Icc hs_le]
          rcases ha_cases with rfl | rfl | rfl | rfl | rfl <;> omega)
        (by
          rw [sum_maxSubset_Icc hs_le]
          rcases ha_cases with rfl | rfl | rfl | rfl | rfl <;> omega)
    · have hs_le : a + 1 ≤ Z.card := by dsimp only [m] at hZ_card; omega
      have h11_le : 11 ≤ Z.card := by dsimp only [m] at hZ_card; omega
      have hmax11 : m + 3 * c ≤ ∑ x ∈ maxSubset Z 11, x := by
        dsimp only [Z, c, m]
        rw [sum_maxSubset_Icc h11_le]
        omega
      exact isAntimagic_of_high_c_min_or_stSet (by omega) hab (by omega) (by omega) hc_tau'
        le_rfl hIcc_sub hs_le (hmax11.trans (sum_maxSubset_mono (by omega)))

/-- Antimagic labeling construction for $S_{a,b} + c P_3$ at $c = 2m + 3$ ($m = a + b + 1$),
when $4 \le a \le b$ and $2m + 3 \le \tau_0(m)$. -/
theorem isAntimagic_doubleStar_two_mul_add_three {a b : ℕ}
    (ha : 4 ≤ a) (hab : a ≤ b)
    (hc_tau : 2 * ((a + b + 1 : ℕ) : ℤ) + 3 ≤ tauZero (a + b + 1)) :
    (unionThreePaths (SimpleGraph.doubleStar a b) (2 * (a + b + 1) + 3)).IsAntimagic := by
  set m := a + b + 1
  have hm : 19 ≤ m := nineteen_le_of_two_mul_add_three_le_tauZero hc_tau
  set c := 2 * m + 3
  have hc_tau' : (c : ℤ) ≤ tauZero m := by push_cast [c]; exact hc_tau
  have hX_eq : unusedLabels (m + 2 * c) (c - 1) = Finset.Icc 1 m ∪ {2 * m + 2, 3 * m + 4} := by
    have hsub : c - 1 = 2 * m + 2 := by omega
    rw [hsub]
    exact unusedLabels_two_mul_add_three (by omega)
  have hIcc_sub : Finset.Icc 1 m ⊆ unusedLabels (m + 2 * c) (c - 1) :=
    hX_eq ▸ Finset.subset_union_left
  set Z := Finset.Icc 3 m
  have hZ_card : Z.card = m - 2 := by dsimp only [Z]; rw [Nat.card_Icc]; omega
  by_cases ha7 : a ≤ 7
  · have hs_le : a - 1 ≤ Z.card := by omega
    have ha_cases : a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
    exact isAntimagic_of_high_c_pair_union_stSet (u := m) (t := 2 * m + 3)
      (r₁ := 2 * m + 2) (r₂ := 3 * m + 4) (by omega) (by omega) (by omega) (by omega) hc_tau'
      hIcc_sub (hX_eq ▸ Finset.subset_union_right) (by omega) (by omega) (by dsimp only [c]; omega)
      hs_le
      (by rw [sum_minSubset_Icc hs_le]; rcases ha_cases with rfl | rfl | rfl | rfl <;> omega)
      (by rw [sum_maxSubset_Icc hs_le]; rcases ha_cases with rfl | rfl | rfl | rfl <;> omega)
  · by_cases ha12 : a ≤ 12
    · have hs_le : a ≤ Z.card := by omega
      have ha_cases : a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 := by omega
      have hr_mem : 2 * m + 2 ∈ unusedLabels (m + 2 * c) (c - 1) := by
        rw [hX_eq]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      exact isAntimagic_of_high_c_insert_stSet (u := m) (t := 5 * m + 7) (r := 2 * m + 2)
        (by omega) (by omega) (by omega) (by omega) hc_tau' hIcc_sub hr_mem (by omega)
        (by dsimp only [c]; omega) hs_le
        (by
          rw [sum_minSubset_Icc hs_le]
          rcases ha_cases with rfl | rfl | rfl | rfl | rfl <;> omega)
        (by
          rw [sum_maxSubset_Icc hs_le]
          rcases ha_cases with rfl | rfl | rfl | rfl | rfl <;> omega)
    · have hs_le : a + 1 ≤ Z.card := by dsimp only [m] at hZ_card; omega
      have h14_le : 14 ≤ Z.card := by dsimp only [m] at hZ_card; omega
      have hmax14 : m + 3 * c ≤ ∑ x ∈ maxSubset Z 14, x := by
        dsimp only [Z, c, m]
        rw [sum_maxSubset_Icc h14_le]
        omega
      exact isAntimagic_of_high_c_min_or_stSet (by omega) hab (by omega) (by omega) hc_tau'
        le_rfl hIcc_sub hs_le (hmax14.trans (sum_maxSubset_mono (by omega)))

/-- Antimagic labeling construction for $S_{a,b} + c P_3$ at $c = 2m + 4$ ($m = a + b + 1$),
when $5 \le a \le b$ and $2m + 4 \le \tau_0(m)$. -/
theorem isAntimagic_doubleStar_two_mul_add_four {a b : ℕ}
    (ha : 5 ≤ a) (hab : a ≤ b)
    (hc_tau : 2 * ((a + b + 1 : ℕ) : ℤ) + 4 ≤ tauZero (a + b + 1)) :
    (unionThreePaths (SimpleGraph.doubleStar a b) (2 * (a + b + 1) + 4)).IsAntimagic := by
  set m := a + b + 1
  have hm : 21 ≤ m := twenty_one_le_of_two_mul_add_four_le_tauZero hc_tau
  set c := 2 * m + 4
  have hc_tau' : (c : ℤ) ≤ tauZero m := by push_cast [c]; exact hc_tau
  have hX_eq : unusedLabels (m + 2 * c) (c - 1) = Finset.Icc 1 (m + 1) ∪ {3 * m + 5} := by
    have hsub : c - 1 = 2 * m + 3 := by omega
    rw [hsub]
    exact unusedLabels_two_mul_add_four (by omega)
  have hIcc_sub : Finset.Icc 1 (m + 1) ⊆ unusedLabels (m + 2 * c) (c - 1) :=
    hX_eq ▸ Finset.subset_union_left
  set Z := Finset.Icc 3 (m + 1)
  have hZ_card : Z.card = m - 1 := by dsimp only [Z]; rw [Nat.card_Icc]; omega
  by_cases ha11 : a ≤ 11
  · have hs_le : a ≤ Z.card := by omega
    have ha_cases : a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 := by omega
    have hr_mem : 3 * m + 5 ∈ unusedLabels (m + 2 * c) (c - 1) :=
      hX_eq ▸ Finset.mem_union_right _ (Finset.mem_singleton_self _)
    exact isAntimagic_of_high_c_insert_stSet (u := m + 1) (t := 4 * m + 7) (r := 3 * m + 5)
      (by omega) (by omega) (by omega) (by omega) hc_tau' hIcc_sub hr_mem (by omega)
      (by dsimp only [c]; omega) hs_le
      (by
        rw [sum_minSubset_Icc hs_le]
        rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      (by
        rw [sum_maxSubset_Icc hs_le]
        rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  · have hs_le : a + 1 ≤ Z.card := by dsimp only [m] at hZ_card; omega
    have h13_le : 13 ≤ Z.card := by dsimp only [m] at hZ_card; omega
    have hmax13 : m + 3 * c ≤ ∑ x ∈ maxSubset Z 13, x := by
      dsimp only [Z, c, m]
      rw [sum_maxSubset_Icc h13_le]
      omega
    exact isAntimagic_of_high_c_min_or_stSet (by omega) hab (by omega) (by omega) hc_tau'
      (by omega) hIcc_sub hs_le (hmax13.trans (sum_maxSubset_mono (by omega)))

/-- Antimagic labeling construction for $S_{a,b} + c P_3$ at $c = 2m + 5$ ($m = a + b + 1$),
when $6 \le a \le b$ and $2m + 5 \le \tau_0(m)$. -/
theorem isAntimagic_doubleStar_two_mul_add_five {a b : ℕ}
    (ha : 6 ≤ a) (hab : a ≤ b)
    (hc_tau : 2 * ((a + b + 1 : ℕ) : ℤ) + 5 ≤ tauZero (a + b + 1)) :
    (unionThreePaths (SimpleGraph.doubleStar a b) (2 * (a + b + 1) + 5)).IsAntimagic := by
  set m := a + b + 1
  have hm : 24 ≤ m := twenty_four_le_of_two_mul_add_five_le_tauZero hc_tau
  set c := 2 * m + 5
  have hc_tau' : (c : ℤ) ≤ tauZero m := by push_cast [c]; exact hc_tau
  have hX_eq : unusedLabels (m + 2 * c) (c - 1) = Finset.Icc 1 (m + 1) ∪ {2 * m + 4} := by
    have hsub : c - 1 = 2 * m + 4 := by omega
    rw [hsub]
    exact unusedLabels_two_mul_add_five (by omega)
  have hIcc_sub : Finset.Icc 1 (m + 1) ⊆ unusedLabels (m + 2 * c) (c - 1) :=
    hX_eq ▸ Finset.subset_union_left
  set Z := Finset.Icc 3 (m + 1)
  have hZ_card : Z.card = m - 1 := by dsimp only [Z]; rw [Nat.card_Icc]; omega
  by_cases ha13 : a ≤ 13
  · have hs_le : a ≤ Z.card := by omega
    have ha_cases :
        a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 := by omega
    have hr_mem : 2 * m + 4 ∈ unusedLabels (m + 2 * c) (c - 1) :=
      hX_eq ▸ Finset.mem_union_right _ (Finset.mem_singleton_self _)
    exact isAntimagic_of_high_c_insert_stSet (u := m + 1) (t := 5 * m + 11) (r := 2 * m + 4)
      (by omega) (by omega) (by omega) (by omega) hc_tau' hIcc_sub hr_mem (by omega)
      (by dsimp only [c]; omega) hs_le
      (by
        rw [sum_minSubset_Icc hs_le]
        rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      (by
        rw [sum_maxSubset_Icc hs_le]
        rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  · have hs_le : a + 1 ≤ Z.card := by dsimp only [m] at hZ_card; omega
    have h15_le : 15 ≤ Z.card := by dsimp only [m] at hZ_card; omega
    have hmax15 : m + 3 * c ≤ ∑ x ∈ maxSubset Z 15, x := by
      dsimp only [Z, c, m]
      rw [sum_maxSubset_Icc h15_le]
      omega
    exact isAntimagic_of_high_c_min_or_stSet (by omega) hab (by omega) (by omega) hc_tau'
      (by omega) hIcc_sub hs_le (hmax15.trans (sum_maxSubset_mono (by omega)))

/-- Antimagic labeling construction for $S_{a,b} + c P_3$ at $c = 2m + 6$ ($m = a + b + 1$),
when $a \le b$, either $(a = 7 \land 22 \le b)$ or $8 \le a$, and $2m + 6 \le \tau_0(m)$. -/
theorem isAntimagic_doubleStar_two_mul_add_six {a b : ℕ}
    (hab : a ≤ b) (ha : (a = 7 ∧ 22 ≤ b) ∨ 8 ≤ a)
    (hc_tau : 2 * ((a + b + 1 : ℕ) : ℤ) + 6 ≤ tauZero (a + b + 1)) :
    (unionThreePaths (SimpleGraph.doubleStar a b) (2 * (a + b + 1) + 6)).IsAntimagic := by
  set m := a + b + 1
  have hm : 26 ≤ m := twenty_six_le_of_two_mul_add_six_le_tauZero hc_tau
  set c := 2 * m + 6
  have hc_tau' : (c : ℤ) ≤ tauZero m := by push_cast [c]; exact hc_tau
  have hX_eq : unusedLabels (m + 2 * c) (c - 1) = Finset.Icc 1 (m + 2) := by
    have hsub : c - 1 = 2 * m + 5 := by omega
    rw [hsub]
    exact unusedLabels_two_mul_add_six (by omega)
  have hIcc_sub : Finset.Icc 1 (m + 2) ⊆ unusedLabels (m + 2 * c) (c - 1) := by
    rw [hX_eq]
  set Z := Finset.Icc 3 (m + 2)
  have hZ_card : Z.card = m := by dsimp only [Z]; rw [Nat.card_Icc]; omega
  rcases ha with ⟨rfl, hb22⟩ | ha8
  · have h8_le : 8 ≤ Z.card := by dsimp only [m] at hZ_card; omega
    have hmax8 : m + 3 * c ≤ ∑ x ∈ maxSubset Z 8, x := by
      dsimp only [Z, c, m]
      rw [sum_maxSubset_Icc h8_le]
      omega
    exact isAntimagic_of_high_c_min_or_stSet (by omega) hab (by omega) (by omega) hc_tau'
      (by omega) hIcc_sub h8_le hmax8
  · have hs_le : a + 1 ≤ Z.card := by dsimp only [m] at hZ_card; omega
    have h9_le : 9 ≤ Z.card := by dsimp only [m] at hZ_card; omega
    have hmax9 : m + 3 * c ≤ ∑ x ∈ maxSubset Z 9, x := by
      dsimp only [Z, c, m]
      rw [sum_maxSubset_Icc h9_le]
      omega
    exact isAntimagic_of_high_c_min_or_stSet (by omega) hab (by omega) (by omega) hc_tau'
      (by omega) hIcc_sub hs_le (hmax9.trans (sum_maxSubset_mono (by omega)))

/-! ### 4. Combined High-Copies Theorem ($2m + 2 \le c \le \tau(S_{a,b})$) -/

/-- **Combined high-copies theorem for $S_{a,b} + c P_3$**: for every double star with
$1 \le a \le b$ ($m = a + b + 1$) and every $c$ satisfying $2m + 2 \le c \le \tau(S_{a,b})$,
the disjoint union `unionThreePaths (SimpleGraph.doubleStar a b) c` is antimagic. -/
theorem isAntimagic_doubleStar_unionThreePaths_of_two_mul_add_two_le {a b c : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hc_lo : 2 * (a + b + 1) + 2 ≤ c)
    (hc_ub : (c : ℤ) ≤ doubleStarTauFormula a b) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagic := by
  set m := a + b + 1
  rcases le_or_gt a 2 with ha2 | ha3
  · rw [doubleStarTauFormula_of_le_two ha2] at hc_ub
    have hlin := le_min_iff.mp hc_ub |>.2
    rw [tauLinear_def] at hlin
    omega
  · rw [doubleStarTauFormula_def] at hc_ub
    dsimp only at hc_ub
    have htau : (c : ℤ) ≤ tauZero m := by
      split_ifs at hc_ub <;> exact le_of_le_min_left hc_ub
    have hlin_cases :
        (3 ≤ a ∧ a ≤ 6 ∧ c ≤ 2 * m + (a - 1)) ∨
        (a = 7 ∧ b ≤ 21 ∧ c ≤ 2 * m + 5) ∨
        (((a = 7 ∧ 22 ≤ b) ∨ 8 ≤ a) ∧ c ≤ 2 * m + 6) := by
      split_ifs at hc_ub with h2 h6 h7
      · omega
      · have hlin := le_min_iff.mp hc_ub |>.2
        rw [tauLinear_def] at hlin
        exact Or.inl ⟨ha3, h6, by omega⟩
      · have hlin := le_min_iff.mp hc_ub |>.2
        rw [tauLinear_def] at hlin
        exact Or.inr (Or.inl ⟨h7.1, h7.2, by omega⟩)
      · have hlin := le_min_iff.mp hc_ub |>.2
        rw [tauLinear_def] at hlin
        exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    have hc_hi : c ≤ 2 * m + 6 := by
      rcases hlin_cases with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
    have hc_cases :
        c = 2 * m + 2 ∨ c = 2 * m + 3 ∨ c = 2 * m + 4 ∨ c = 2 * m + 5 ∨ c = 2 * m + 6 := by omega
    rcases hc_cases with rfl | rfl | rfl | rfl | rfl
    · refine isAntimagic_doubleStar_two_mul_add_two ?_ hab (by push_cast at htau; exact htau)
      rcases hlin_cases with ⟨h, _, _⟩ | ⟨rfl, _, _⟩ | ⟨h, _⟩ <;> omega
    · refine isAntimagic_doubleStar_two_mul_add_three ?_ hab (by push_cast at htau; exact htau)
      rcases hlin_cases with ⟨_, _, h⟩ | ⟨rfl, _, _⟩ | ⟨h, _⟩ <;> omega
    · refine isAntimagic_doubleStar_two_mul_add_four ?_ hab (by push_cast at htau; exact htau)
      rcases hlin_cases with ⟨_, _, h⟩ | ⟨rfl, _, _⟩ | ⟨h, _⟩ <;> omega
    · refine isAntimagic_doubleStar_two_mul_add_five ?_ hab (by push_cast at htau; exact htau)
      rcases hlin_cases with ⟨_, _, h⟩ | ⟨rfl, _, _⟩ | ⟨h, _⟩ <;> omega
    · refine isAntimagic_doubleStar_two_mul_add_six hab ?_ (by push_cast at htau; exact htau)
      rcases hlin_cases with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h, _⟩ <;> omega

end Papers.arxiv_2503_15296

end
