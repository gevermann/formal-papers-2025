module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Rammenstein, "On the Existence of
   Optimal Strategies in a Combinatorial Game", arXiv:2508.00246 (v1),
   https://arxiv.org/abs/2508.00246. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00246.PlayerA
public import Papers.arxiv_2508_00246.PlayerB

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Zahlenschlacht: Winning Strategies for Player $B$ Under Suboptimal Play by Player $A$

Formalization of Player $B$'s winning response when Player $A$ fails to play optimally in
*Zahlenschlacht* $Z(n, d)$ for odd $n \geq 5$ and
$d \in \{(n - 1) / 2, (n + 1) / 2, n, n + 1, n + 2\}$ with $d \neq 2$, from Section 3.2 of Tim
Rammenstein, *On the Existence of Optimal Strategies in a Combinatorial Game*
(`arXiv:2508.00246v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_00246.destroyCost_erase_lt_of_le`: removing an element $a \in M$ whose
  residue satisfies $a \bmod d \in I_d$ with $a_{a \bmod d}(M) \geq 2$, or $a \bmod d \notin I_d$
  with $a_{a \bmod d}(M) \leq a_{d - a \bmod d}(M)$, strictly decreases `destroyCost d M`.
- `Papers.arxiv_2508_00246.two_mul_destroyCost_eq_card_of_isASituation`,
  `Papers.arxiv_2508_00246.two_mul_destroyCost_le_card_of_isASituation`,
  `Papers.arxiv_2508_00246.two_mul_destroyCost_le_card_of_selfInv_le_two`,
  `Papers.arxiv_2508_00246.two_mul_destroyCost_eq_card_iff_isASituation`: whenever
  $a_{\hat{r}}(M) \leq 2$ for all $\hat{r} \in I_d$, $2 \cdot \mathrm{destroyCost}(d, M) \leq |M|$
  with equality if and only if $M$ is an $A$-situation.
- `Papers.arxiv_2508_00246.destroyCost_eq_of_isASituation_erase`: when $M \setminus \{a_0\}$ is
  an $A$-situation and $a_{\hat{r}}(M) \leq 2$ for all $\hat{r} \in I_d$, erasing $a_0$ leaves
  `destroyCost` unchanged.
- `Papers.arxiv_2508_00246.bWinsFrom_of_suboptimal_move_of_selfInv_le_two`: general optimal-play
  rigidity theorem — whenever Player $A$ can create an $A$-situation from $M$ (with $|M| \geq 3$
  and $a_{\hat{r}}(M) \leq 2$ for $\hat{r} \in I_d$) yet removes $a \in M$ failing to create an
  $A$-situation, Player $B$ forces a win from $M \setminus \{a\}$.
- `Papers.arxiv_2508_00246.resCount_initBoard_selfInv_le_two`,
  `Papers.arxiv_2508_00246.destroyCost_initBoard_basic`: for odd $n \geq 5$, $d \neq 2$, and
  $d \in \{(n - 1) / 2, (n + 1) / 2, n, n + 1, n + 2\}$, every self-inverse residue has initial
  count at most $2$ and `destroyCost d (initBoard n) = (n - 1) / 2`.
- `Papers.arxiv_2508_00246.IsGreedyDestroyMove`,
  `Papers.arxiv_2508_00246.BWinsByGreedyDestroy`,
  `Papers.arxiv_2508_00246.BWinsByGreedyDestroy.to_bWinsFrom`,
  `Papers.arxiv_2508_00246.bWinsByGreedyDestroy_of_destroyCost_le`,
  `Papers.arxiv_2508_00246.bWinsByGreedyDestroy_of_not_isASituation_of_selfInv_le_two`,
  `Papers.arxiv_2508_00246.aWinsFrom_iff_isASituation_of_even_card`: explicit inductive
  formulation of Player $B$'s greedy superfluous-creation strategy and exact $A$-situation
  characterization on even-cardinality boards with $a_{\hat{r}}(M) \leq 2$.
- `Papers.arxiv_2508_00246.bWinsFrom_of_suboptimal_move`,
  `Papers.arxiv_2508_00246.bWinsByGreedyDestroy_of_suboptimal_move`,
  `Papers.arxiv_2508_00246.bWinsByGreedyDestroy_of_nonwinning_move`,
  `Papers.arxiv_2508_00246.bWinsFrom_of_suboptimal_first_move`,
  `Papers.arxiv_2508_00246.exists_suboptimal_first_move`,
  `Papers.arxiv_2508_00246.bWinsFrom_add_one_of_half`,
  `Papers.arxiv_2508_00246.bWinsFrom_of_suboptimal_midgame_move`: Player $B$ forces a win (via
  `BWinsByGreedyDestroy`) after any suboptimal or non-winning move by Player $A$, together with
  joint non-vacuity of suboptimal play across all covered $(n, d)$ pairs.
- `Papers.arxiv_2508_00246.isASituation_erase_iff_mod_eq`,
  `Papers.arxiv_2508_00246.aWinsFrom_erase_iff_isASituation`,
  `Papers.arxiv_2508_00246.aWinsFrom_erase_iff_isASituation_of_odd_card`,
  `Papers.arxiv_2508_00246.aWinsFrom_erase_initBoard_iff_isASituation`: creating an $A$-situation
  is uniquely determined modulo $d$ and is both necessary and sufficient for a move by Player $A$
  to be winning.

## Source correspondence

References are to Tim Rammenstein, *On the Existence of Optimal Strategies in a Combinatorial
Game*, `arXiv:2508.00246v1`
(`Section_3-Optimal_Strategies/Optimal_Strategies.tex`):
- Theorem `\label{3.2.6}`: `destroyCost_erase_lt_of_le`, `IsGreedyDestroyMove`,
  `BWinsByGreedyDestroy`, `bWinsByGreedyDestroy_of_destroyCost_le`,
  `two_mul_destroyCost_le_card_of_isASituation`,
  `two_mul_destroyCost_le_card_of_selfInv_le_two`,
  `two_mul_destroyCost_eq_card_iff_isASituation`, `destroyCost_eq_of_isASituation_erase`,
  `bWinsFrom_of_suboptimal_move_of_selfInv_le_two`, `resCount_initBoard_selfInv_le_two`,
  `destroyCost_initBoard_basic`,
  `bWinsByGreedyDestroy_of_not_isASituation_of_selfInv_le_two`,
  `aWinsFrom_iff_isASituation_of_even_card`, `bWinsFrom_of_suboptimal_move`,
  `bWinsByGreedyDestroy_of_suboptimal_move`, `bWinsByGreedyDestroy_of_nonwinning_move`,
  `bWinsFrom_of_suboptimal_first_move`, `exists_suboptimal_first_move`,
  `bWinsFrom_add_one_of_half`, `bWinsFrom_of_suboptimal_midgame_move`,
  `isASituation_erase_iff_mod_eq`, `aWinsFrom_erase_iff_isASituation`,
  `aWinsFrom_erase_iff_isASituation_of_odd_card`, `aWinsFrom_erase_initBoard_iff_isASituation`.
-/

public section

namespace Papers.arxiv_2508_00246

/-! ### Destruction-cost drop under suboptimal moves and $A$-situation invariants -/

/-- For $d > 0$ and $a \in M$, if either $a \bmod d \in I_d$ with $a_{a \bmod d}(M) \geq 2$ or
$a \bmod d \notin I_d$ with $a_{a \bmod d}(M) \leq a_{d - a \bmod d}(M)$, then removing $a$ from
$M$ strictly decreases `destroyCost d M` by at least $1$. -/
theorem destroyCost_erase_lt_of_le {d : ℕ} (hd : 0 < d) {M : Finset ℕ} {a : ℕ} (ha : a ∈ M)
    (hcond : (a % d ∈ selfInvRes d ∧ 2 ≤ resCount d M (a % d)) ∨
      (a % d ∉ selfInvRes d ∧ resCount d M (a % d) ≤ resCount d M (d - a % d))) :
    destroyCost d (M.erase a) + 1 ≤ destroyCost d M := by
  have hamod : a % d < d := Nat.mod_lt a hd
  have hapos : 0 < resCount d M (a % d) := resCount_pos_iff.mpr ⟨a, ha, rfl⟩
  rcases hcond with ⟨haI, hge2⟩ | ⟨haI, hle⟩
  · have hr : a % d ∈ (Finset.range d).filter (· ∈ selfInvRes d) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hamod, haI⟩
    rw [destroyCost_def, destroyCost_def]
    have hsum2 : ∑ s ∈ (Finset.range d).filter (fun s ↦ 0 < s ∧ s < d - s),
          min (resCount d (M.erase a) s) (resCount d (M.erase a) (d - s)) ≤
        ∑ s ∈ (Finset.range d).filter (fun s ↦ 0 < s ∧ s < d - s),
          min (resCount d M s) (resCount d M (d - s)) :=
      Finset.sum_le_sum fun s _ ↦
        min_le_min (resCount_le_of_subset (Finset.erase_subset a M) s)
          (resCount_le_of_subset (Finset.erase_subset a M) (d - s))
    have hsum1 :
        (∑ s ∈ (Finset.range d).filter (· ∈ selfInvRes d), (resCount d (M.erase a) s - 1)) + 1 ≤
        ∑ s ∈ (Finset.range d).filter (· ∈ selfInvRes d), (resCount d M s - 1) := by
      have hterm : (resCount d (M.erase a) (a % d) - 1) + 1 = resCount d M (a % d) - 1 := by
        rw [resCount_erase_same ha]; omega
      have hle_rest :
          ∑ s ∈ ((Finset.range d).filter (· ∈ selfInvRes d)).erase (a % d),
            (resCount d (M.erase a) s - 1) ≤
          ∑ s ∈ ((Finset.range d).filter (· ∈ selfInvRes d)).erase (a % d),
            (resCount d M s - 1) :=
        Finset.sum_le_sum fun s _ ↦
          Nat.sub_le_sub_right (resCount_le_of_subset (Finset.erase_subset a M) s) 1
      rw [← Finset.add_sum_erase _ _ hr, ← Finset.add_sum_erase _ _ hr]
      omega
    omega
  · have ha0 : 0 < a % d := Nat.pos_of_ne_zero fun h0 ↦ haI (h0 ▸ zero_mem_selfInvRes d)
    have hne : a % d ≠ d - a % d := fun h ↦
      haI ((mem_selfInvRes_iff_eq_sub hamod).mpr (Or.inr h))
    set r₀ := min (a % d) (d - a % d)
    have hr₀_mem : r₀ ∈ (Finset.range d).filter (fun s ↦ 0 < s ∧ s < d - s) := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega, by omega⟩
    have hterm : min (resCount d (M.erase a) r₀) (resCount d (M.erase a) (d - r₀)) + 1 =
        min (resCount d M r₀) (resCount d M (d - r₀)) := by
      by_cases hlt : a % d < d - a % d
      · have hr0 : r₀ = a % d := Nat.min_eq_left (by omega)
        rw [hr0, resCount_erase_same ha, resCount_erase_ne hne]
        omega
      · have hr0 : r₀ = d - a % d := Nat.min_eq_right (by omega)
        have hdd : d - (d - a % d) = a % d := by omega
        rw [hr0, hdd, resCount_erase_ne hne, resCount_erase_same ha]
        omega
    rw [destroyCost_def, destroyCost_def]
    have hsum1 : ∑ s ∈ (Finset.range d).filter (· ∈ selfInvRes d), (resCount d (M.erase a) s - 1) ≤
        ∑ s ∈ (Finset.range d).filter (· ∈ selfInvRes d), (resCount d M s - 1) :=
      Finset.sum_le_sum fun s _ ↦
        Nat.sub_le_sub_right (resCount_le_of_subset (Finset.erase_subset a M) s) 1
    have hsum2 :
        (∑ s ∈ (Finset.range d).filter (fun s ↦ 0 < s ∧ s < d - s),
          min (resCount d (M.erase a) s) (resCount d (M.erase a) (d - s))) + 1 ≤
        ∑ s ∈ (Finset.range d).filter (fun s ↦ 0 < s ∧ s < d - s),
          min (resCount d M s) (resCount d M (d - s)) := by
      have hle_rest :
          ∑ s ∈ ((Finset.range d).filter (fun s ↦ 0 < s ∧ s < d - s)).erase r₀,
            min (resCount d (M.erase a) s) (resCount d (M.erase a) (d - s)) ≤
          ∑ s ∈ ((Finset.range d).filter (fun s ↦ 0 < s ∧ s < d - s)).erase r₀,
            min (resCount d M s) (resCount d M (d - s)) :=
        Finset.sum_le_sum fun s _ ↦
          min_le_min (resCount_le_of_subset (Finset.erase_subset a M) s)
            (resCount_le_of_subset (Finset.erase_subset a M) (d - s))
      rw [← Finset.add_sum_erase _ _ hr₀_mem, ← Finset.add_sum_erase _ _ hr₀_mem]
      omega
    omega

/-- For $d > 0$, in any $A$-situation $M$ where every self-inverse residue $\hat{r} \in I_d$ has
count $a_{\hat{r}}(M) \leq 2$, twice `destroyCost d M` equals $|M|$. -/
theorem two_mul_destroyCost_eq_card_of_isASituation {d : ℕ} (hd : 0 < d) {M : Finset ℕ}
    (hA : IsASituation d M) (hI_le2 : ∀ r ∈ selfInvRes d, resCount d M r ≤ 2) :
    2 * destroyCost d M = M.card := by
  rcases (isASituation_def d M).mp hA with ⟨hnonI, hI⟩
  have hsum_all : ∑ r ∈ Finset.range d, resCount d M r = M.card := sum_resCount_eq_card hd M
  rw [← hsum_all, sum_resCount_split_selfInv_complementary d M, destroyCost_def, Nat.mul_add]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrI := (Finset.mem_filter.mp hr).2
    have hle2 := hI_le2 r hrI
    obtain ⟨m, hm⟩ := hI r hrI
    omega
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rcases Finset.mem_filter.mp hr with ⟨hrd, _, hrlt⟩
    rw [Finset.mem_range] at hrd
    have hr_notI : r ∉ selfInvRes d := by
      intro h
      have := (mem_selfInvRes_iff_eq_sub hrd).mp h
      omega
    have heq := hnonI r hrd hr_notI
    omega

/-- For $d > 0$, in any $A$-situation $M$ where every self-inverse residue $\hat{r} \in I_d$ has
count $a_{\hat{r}}(M) \leq 2$, `2 * destroyCost d M ≤ M.card`. -/
theorem two_mul_destroyCost_le_card_of_isASituation {d : ℕ} (hd : 0 < d) {M : Finset ℕ}
    (hA : IsASituation d M) (hI_le2 : ∀ r ∈ selfInvRes d, resCount d M r ≤ 2) :
    2 * destroyCost d M ≤ M.card :=
  le_of_eq (two_mul_destroyCost_eq_card_of_isASituation hd hA hI_le2)

/-- For $d > 0$ and any finite board $M$ where every self-inverse residue $\hat{r} \in I_d$
satisfies $a_{\hat{r}}(M) \leq 2$, we have `2 * destroyCost d M ≤ M.card`. -/
theorem two_mul_destroyCost_le_card_of_selfInv_le_two {d : ℕ} (hd : 0 < d) {M : Finset ℕ}
    (hI_le2 : ∀ r ∈ selfInvRes d, resCount d M r ≤ 2) :
    2 * destroyCost d M ≤ M.card := by
  rw [← sum_resCount_eq_card hd M, sum_resCount_split_selfInv_complementary d M,
      destroyCost_def, Nat.mul_add, Finset.mul_sum, Finset.mul_sum]
  refine Nat.add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun r hr ↦ ?_
    have hrI := (Finset.mem_filter.mp hr).2
    have hle2 := hI_le2 r hrI
    omega
  · refine Finset.sum_le_sum fun r _ ↦ ?_
    omega

/-- For $d > 0$ and any finite board $M$ where every self-inverse residue $\hat{r} \in I_d$
satisfies $a_{\hat{r}}(M) \leq 2$, `2 * destroyCost d M = M.card` holds if and only if $M$ is
an $A$-situation. -/
theorem two_mul_destroyCost_eq_card_iff_isASituation {d : ℕ} (hd : 0 < d) {M : Finset ℕ}
    (hI_le2 : ∀ r ∈ selfInvRes d, resCount d M r ≤ 2) :
    2 * destroyCost d M = M.card ↔ IsASituation d M := by
  constructor
  · intro heq
    rw [← sum_resCount_eq_card hd M, sum_resCount_split_selfInv_complementary d M,
        destroyCost_def, Nat.mul_add, Finset.mul_sum, Finset.mul_sum] at heq
    set SI := (Finset.range d).filter (· ∈ selfInvRes d)
    set SL := (Finset.range d).filter (fun r ↦ 0 < r ∧ r < d - r)
    have hSI_le : ∀ r ∈ SI, 2 * (resCount d M r - 1) ≤ resCount d M r := by
      intro r hr
      have hle2 := hI_le2 r (Finset.mem_filter.mp hr).2
      omega
    have hSL_le : ∀ r ∈ SL,
        2 * min (resCount d M r) (resCount d M (d - r)) ≤
          resCount d M r + resCount d M (d - r) := fun _ _ ↦ by omega
    have hsum1_le : ∑ r ∈ SI, 2 * (resCount d M r - 1) ≤ ∑ r ∈ SI, resCount d M r :=
      Finset.sum_le_sum hSI_le
    have hsum2_le :
        ∑ r ∈ SL, 2 * min (resCount d M r) (resCount d M (d - r)) ≤
          ∑ r ∈ SL, (resCount d M r + resCount d M (d - r)) :=
      Finset.sum_le_sum hSL_le
    have hsum1_eq : ∑ r ∈ SI, 2 * (resCount d M r - 1) = ∑ r ∈ SI, resCount d M r := by omega
    have hsum2_eq :
        ∑ r ∈ SL, 2 * min (resCount d M r) (resCount d M (d - r)) =
          ∑ r ∈ SL, (resCount d M r + resCount d M (d - r)) := by omega
    have hterm1 : ∀ r ∈ SI, 2 * (resCount d M r - 1) = resCount d M r := by
      intro r hr
      have hrest : ∑ s ∈ SI.erase r, 2 * (resCount d M s - 1) ≤
          ∑ s ∈ SI.erase r, resCount d M s :=
        Finset.sum_le_sum fun s hs ↦ hSI_le s (Finset.mem_of_mem_erase hs)
      have hfx := hSI_le r hr
      rw [← Finset.add_sum_erase _ _ hr, ← Finset.add_sum_erase _ _ hr] at hsum1_eq
      omega
    have hterm2 : ∀ r ∈ SL,
        2 * min (resCount d M r) (resCount d M (d - r)) =
          resCount d M r + resCount d M (d - r) := by
      intro r hr
      have hrest : ∑ s ∈ SL.erase r, 2 * min (resCount d M s) (resCount d M (d - s)) ≤
          ∑ s ∈ SL.erase r, (resCount d M s + resCount d M (d - s)) :=
        Finset.sum_le_sum fun s hs ↦ hSL_le s (Finset.mem_of_mem_erase hs)
      have hfx := hSL_le r hr
      rw [← Finset.add_sum_erase _ _ hr, ← Finset.add_sum_erase _ _ hr] at hsum2_eq
      omega
    refine (isASituation_def d M).mpr ⟨?_, ?_⟩
    · intro r hrd hrI
      have hr0 : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ hrI (h0 ▸ zero_mem_selfInvRes d)
      have hne : r ≠ d - r := fun h ↦
        hrI ((mem_selfInvRes_iff_eq_sub hrd).mpr (Or.inr h))
      by_cases hlt : r < d - r
      · have hrSL : r ∈ SL := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrd, hr0, hlt⟩
        have ht := hterm2 r hrSL
        omega
      · have hsubSL : d - r ∈ SL :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
        have ht := hterm2 (d - r) hsubSL
        have hdd : d - (d - r) = r := by omega
        rw [hdd] at ht
        omega
    · intro r hrI
      have hrd : r < d := mem_selfInvRes_lt hd hrI
      have hrSI : r ∈ SI := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrd, hrI⟩
      have ht := hterm1 r hrSI
      have hle2 := hI_le2 r hrI
      have hcases : resCount d M r = 0 ∨ resCount d M r = 2 := by omega
      rcases hcases with h0 | h2
      · exact h0 ▸ ⟨0, rfl⟩
      · exact h2 ▸ ⟨1, rfl⟩
  · intro hA
    exact two_mul_destroyCost_eq_card_of_isASituation hd hA hI_le2

/-- For $d > 0$, if $a_0 \in M$ is a move such that $M \setminus \{a_0\}$ is an $A$-situation and
every self-inverse residue $\hat{r} \in I_d$ satisfies $a_{\hat{r}}(M) \leq 2$, then erasing $a_0$
preserves `destroyCost`. -/
theorem destroyCost_eq_of_isASituation_erase {d : ℕ} (hd : 0 < d) {M : Finset ℕ} {a₀ : ℕ}
    (ha₀ : a₀ ∈ M) (hA₀ : IsASituation d (M.erase a₀))
    (hI_le2 : ∀ r ∈ selfInvRes d, resCount d M r ≤ 2) :
    destroyCost d M = destroyCost d (M.erase a₀) := by
  rcases (isASituation_def d (M.erase a₀)).mp hA₀ with ⟨hnonI, hI⟩
  let r₀ := a₀ % d
  have hr₀_lt : r₀ < d := Nat.mod_lt a₀ hd
  have hr₀_pos : 0 < resCount d M r₀ := resCount_pos_iff.mpr ⟨a₀, ha₀, rfl⟩
  have hr₀_er : resCount d (M.erase a₀) r₀ = resCount d M r₀ - 1 := resCount_erase_same ha₀
  have hne_er : ∀ s, r₀ ≠ s → resCount d (M.erase a₀) s = resCount d M s :=
    fun _ h ↦ resCount_erase_ne h
  rw [destroyCost_def, destroyCost_def]
  by_cases hr₀I : r₀ ∈ selfInvRes d
  · congr 1
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      by_cases hrr : r = r₀
      · subst hrr
        have hev := hI r₀ hr₀I
        rw [hr₀_er] at hev ⊢
        have hle2 := hI_le2 r₀ hr₀I
        obtain ⟨m, hm⟩ := hev
        omega
      · rw [hne_er r (Ne.symm hrr)]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rcases Finset.mem_filter.mp hr with ⟨hrd, _, hrlt⟩
      rw [Finset.mem_range] at hrd
      have hne1 : r₀ ≠ r := by
        rintro rfl
        have := (mem_selfInvRes_iff_eq_sub hrd).mp hr₀I
        omega
      have hne2 : r₀ ≠ d - r := by
        intro heq
        have := (mem_selfInvRes_iff_eq_sub (by omega : d - r < d)).mp (heq ▸ hr₀I)
        omega
      rw [hne_er r hne1, hne_er (d - r) hne2]
  · have hr₀_ne0 : r₀ ≠ 0 := fun h ↦ hr₀I (h ▸ zero_mem_selfInvRes d)
    have hr₀_ne_sub : r₀ ≠ d - r₀ := fun h ↦
      hr₀I ((mem_selfInvRes_iff_eq_sub hr₀_lt).mpr (Or.inr h))
    have hbal := hnonI r₀ hr₀_lt hr₀I
    rw [hr₀_er, hne_er (d - r₀) hr₀_ne_sub] at hbal
    congr 1
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrI := (Finset.mem_filter.mp hr).2
      rw [hne_er r (fun h ↦ hr₀I (h ▸ hrI))]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rcases Finset.mem_filter.mp hr with ⟨hrd, _, _⟩
      rw [Finset.mem_range] at hrd
      by_cases h1 : r = r₀
      · subst h1
        rw [hr₀_er, hne_er (d - r₀) hr₀_ne_sub]
        omega
      · by_cases h2 : d - r = r₀
        · have hr_eq : d - r₀ = r := by omega
          rw [hne_er r (Ne.symm h1), h2, hr₀_er]
          rw [hr_eq] at hbal
          omega
        · rw [hne_er r (Ne.symm h1), hne_er (d - r) (Ne.symm h2)]

/-- Unified suboptimal-move theorem: for $d > 0$ and any board $M$ with $|M| \geq 3$ and
$a_{\hat{r}}(M) \leq 2$ for every $\hat{r} \in I_d$, if Player $A$ has a move creating an
$A$-situation from $M$ yet instead removes $a \in M$ such that $M \setminus \{a\}$ is not an
$A$-situation, then Player $B$ has a winning strategy from $M \setminus \{a\}$ with Player $B$ to
move. -/
theorem bWinsFrom_of_suboptimal_move_of_selfInv_le_two {d : ℕ} (hd : 0 < d) {M : Finset ℕ}
    (hM : 3 ≤ M.card) (hI_le2 : ∀ r ∈ selfInvRes d, resCount d M r ≤ 2)
    (hcan : ∃ a₀ ∈ M, IsASituation d (M.erase a₀))
    {a : ℕ} (ha : a ∈ M) (hnotA : ¬ IsASituation d (M.erase a)) :
    BWinsFrom d (M.erase a) .B := by
  obtain ⟨a₀, ha₀, hA₀⟩ := hcan
  set M₁ := M.erase a₀
  have hM₁_card : M₁.card = M.card - 1 := Finset.card_erase_of_mem ha₀
  obtain ⟨m, hm⟩ := card_even_of_isASituation hd hA₀
  have hm_pos : 1 ≤ m := by omega
  have hI_M₁ : ∀ r ∈ selfInvRes d, resCount d M₁ r ≤ 2 := fun r hr ↦
    le_trans (resCount_le_of_subset (Finset.erase_subset a₀ M) r) (hI_le2 r hr)
  have hcost_eq : destroyCost d M = destroyCost d M₁ :=
    destroyCost_eq_of_isASituation_erase hd ha₀ hA₀ hI_le2
  have h2cost : 2 * destroyCost d M₁ ≤ M₁.card :=
    two_mul_destroyCost_le_card_of_isASituation hd hA₀ hI_M₁
  have hne_mod : a % d ≠ a₀ % d := by
    intro heq
    apply hnotA
    refine (isASituation_congr hd ?_).mpr hA₀
    intro r _
    rw [resCount_erase_eq ha, resCount_erase_eq ha₀, heq]
  have hcond : (a % d ∈ selfInvRes d ∧ 2 ≤ resCount d M (a % d)) ∨
      (a % d ∉ selfInvRes d ∧ resCount d M (a % d) ≤ resCount d M (d - a % d)) := by
    rcases (isASituation_def d M₁).mp hA₀ with ⟨hnonI, hI⟩
    have hamod : a % d < d := Nat.mod_lt a hd
    have hapos : 0 < resCount d M (a % d) := resCount_pos_iff.mpr ⟨a, ha, rfl⟩
    have heq_cnt : resCount d M₁ (a % d) = resCount d M (a % d) :=
      resCount_erase_ne hne_mod.symm
    by_cases haI : a % d ∈ selfInvRes d
    · left
      have hev : Even (resCount d M (a % d)) := heq_cnt ▸ hI (a % d) haI
      obtain ⟨k, hk⟩ := hev
      exact ⟨haI, by omega⟩
    · right
      refine ⟨haI, ?_⟩
      calc resCount d M (a % d)
          = resCount d M₁ (a % d) := heq_cnt.symm
        _ = resCount d M₁ (d - a % d) := hnonI (a % d) hamod haI
        _ ≤ resCount d M (d - a % d) :=
            resCount_le_of_subset (Finset.erase_subset a₀ M) (d - a % d)
  have hdec := destroyCost_erase_lt_of_le hd ha hcond
  have hcard_a : (M.erase a).card = 2 * (m - 1) + 2 := by
    rw [Finset.card_erase_of_mem ha]; omega
  exact (bWinsFrom_of_destroyCost_le hd (m - 1)).1 (M.erase a) hcard_a (by omega)

/-! ### Initial-board bounds and Player $B$'s winning strategy under suboptimal play -/

/-- On `initBoard n` for odd $n \geq 5$, $d \neq 2$, and
$d \in \{(n - 1) / 2, (n + 1) / 2, n, n + 1, n + 2\}$, every self-inverse residue
$\hat{r} \in I_d$ has residue count at most $2$. -/
theorem resCount_initBoard_selfInv_le_two {n d : ℕ} (hn_ge : 5 ≤ n) (hn_odd : Odd n)
    (hd_ne2 : d ≠ 2)
    (hd : d = (n - 1) / 2 ∨ d = (n + 1) / 2 ∨ d = n ∨ d = n + 1 ∨ d = n + 2) :
    ∀ r ∈ selfInvRes d, resCount d (initBoard n) r ≤ 2 := by
  rcases hd with rfl | hd_hi
  · set d := (n - 1) / 2
    have h2d : 2 * d + 1 = n := by obtain ⟨k, rfl⟩ := hn_odd; omega
    have hd3 : 3 ≤ d := by omega
    have hd_pos : 0 < d := by omega
    have hdiv : n / d = 2 := by
      have h1 : n = 1 + d * 2 := by omega
      rw [h1, Nat.add_mul_div_left _ _ hd_pos, Nat.div_eq_of_lt (by omega : 1 < d), Nat.zero_add]
    have hrem : rem n d = 1 := by
      rw [rem_apply]
      have h1 : n = 1 + d * 2 := by omega
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < d)]
    intro r hrI
    have hrd : r < d := mem_selfInvRes_lt hd_pos hrI
    have hr1 : r ≠ 1 := by
      rintro rfl
      have hdvd := (mem_selfInvRes_iff hrd).mp hrI
      have hle := Nat.le_of_dvd (by omega : 0 < 1 + 1) hdvd
      omega
    rw [resCount_initBoard n d r hd_pos hrd, hdiv, hrem,
        ite_eq_right (by omega : ¬ (1 ≤ r ∧ r ≤ 1))]
  · have hd_pos : 0 < d := by rcases hd_hi with rfl | rfl | rfl | rfl <;> omega
    have hn_lt : n < 2 * d := by
      obtain ⟨k, rfl⟩ := hn_odd
      rcases hd_hi with rfl | rfl | rfl | rfl <;> omega
    have hdiv_le : n / d ≤ 1 := by
      by_contra hgt
      have hmul : d * 2 ≤ d * (n / d) := Nat.mul_le_mul_left d (by omega : 2 ≤ n / d)
      have hdm := Nat.div_add_mod n d
      omega
    intro r hrI
    have hrd : r < d := mem_selfInvRes_lt hd_pos hrI
    rw [resCount_initBoard n d r hd_pos hrd]
    split_ifs <;> omega

/-- For odd $n \geq 5$, $d \neq 2$, and $d \in \{(n - 1) / 2, (n + 1) / 2, n, n + 1, n + 2\}$, the
initial destruction cost `destroyCost d (initBoard n)` equals $(n - 1) / 2$. -/
theorem destroyCost_initBoard_basic {n d : ℕ} (hn_ge : 5 ≤ n) (hn_odd : Odd n)
    (hd_ne2 : d ≠ 2)
    (hd : d = (n - 1) / 2 ∨ d = (n + 1) / 2 ∨ d = n ∨ d = n + 1 ∨ d = n + 2) :
    destroyCost d (initBoard n) = (n - 1) / 2 := by
  have hd_pos : 0 < d := by rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
  have hI_le2 := resCount_initBoard_selfInv_le_two hn_ge hn_odd hd_ne2 hd
  obtain ⟨a₀, ha₀, hA₀⟩ := exists_erase_isASituation_of_d_mem_basic hn_ge hn_odd hd
  have hcost_eq := destroyCost_eq_of_isASituation_erase hd_pos ha₀ hA₀ hI_le2
  have hI_er : ∀ r ∈ selfInvRes d, resCount d ((initBoard n).erase a₀) r ≤ 2 := fun r hr ↦
    le_trans (resCount_le_of_subset (Finset.erase_subset a₀ _) r) (hI_le2 r hr)
  have h2 := two_mul_destroyCost_eq_card_of_isASituation hd_pos hA₀ hI_er
  rw [Finset.card_erase_of_mem ha₀, card_initBoard] at h2
  omega

/-- For odd $n \geq 5$ and $d \in \{(n - 1) / 2, (n + 1) / 2, n, n + 1, n + 2\}$ with $d \neq 2$,
from any board $M \subseteq \{1, \dots, n\}$ with $|M| \geq 3$ from which Player $A$ has a move
creating an $A$-situation, if Player $A$ removes $a \in M$ failing to create an $A$-situation, then
Player $B$ has a winning strategy from $M \setminus \{a\}$ with Player $B$ to move. -/
theorem bWinsFrom_of_suboptimal_move {n d : ℕ} (hn_ge : 5 ≤ n) (hn_odd : Odd n)
    (hd_ne2 : d ≠ 2)
    (hd : d = (n - 1) / 2 ∨ d = (n + 1) / 2 ∨ d = n ∨ d = n + 1 ∨ d = n + 2)
    {M : Finset ℕ} (hM_sub : M ⊆ initBoard n) (hM_card : 3 ≤ M.card)
    (hcan : ∃ a₀ ∈ M, IsASituation d (M.erase a₀))
    {a : ℕ} (ha : a ∈ M) (hnotA : ¬ IsASituation d (M.erase a)) :
    BWinsFrom d (M.erase a) .B := by
  have hd_pos : 0 < d := by rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
  have hI_init := resCount_initBoard_selfInv_le_two hn_ge hn_odd hd_ne2 hd
  have hI_M : ∀ r ∈ selfInvRes d, resCount d M r ≤ 2 := fun r hr ↦
    le_trans (resCount_le_of_subset hM_sub r) (hI_init r hr)
  exact bWinsFrom_of_suboptimal_move_of_selfInv_le_two hd_pos hM_card hI_M hcan ha hnotA

/-- For odd $n \geq 5$ and $d \in \{(n - 1) / 2, (n + 1) / 2, n, n + 1, n + 2\}$ with $d \neq 2$,
if Player $A$'s opening move $a \in \{1, \dots, n\}$ fails to create an $A$-situation, then Player
$B$ has a winning strategy from $(\{1, \dots, n\} \setminus \{a\}, B)$. -/
theorem bWinsFrom_of_suboptimal_first_move {n d a : ℕ} (hn_ge : 5 ≤ n) (hn_odd : Odd n)
    (hd_ne2 : d ≠ 2)
    (hd : d = (n - 1) / 2 ∨ d = (n + 1) / 2 ∨ d = n ∨ d = n + 1 ∨ d = n + 2)
    (ha : a ∈ initBoard n) (hnotA : ¬ IsASituation d ((initBoard n).erase a)) :
    BWinsFrom d ((initBoard n).erase a) .B :=
  bWinsFrom_of_suboptimal_move hn_ge hn_odd hd_ne2 hd (Finset.Subset.refl _)
    (by rw [card_initBoard]; omega)
    (exists_erase_isASituation_of_d_mem_basic hn_ge hn_odd hd) ha hnotA

/-- For odd $n$, since $(n + 1) / 2$ divides $n + 1$, any winning strategy for Player $B$ for
divisor $(n + 1) / 2$ from board $M$ and turn `turn` immediately yields a winning strategy for
Player $B$ for divisor $n + 1$. -/
theorem bWinsFrom_add_one_of_half {n : ℕ} (hn_odd : Odd n) {M : Finset ℕ} {turn : Player}
    (h : BWinsFrom ((n + 1) / 2) M turn) :
    BWinsFrom (n + 1) M turn := by
  have hdvd : (n + 1) / 2 ∣ (n + 1) := by obtain ⟨k, rfl⟩ := hn_odd; exact ⟨2, by omega⟩
  exact BWinsFrom.of_dvd hdvd h

/-- Mid-game suboptimal-move theorem: for $d > 0$, if $M_0$ is an $A$-situation with $|M_0| \geq 4$
and $a_{\hat{r}}(M_0) \leq 2$ for every $\hat{r} \in I_d$, then after any move $b \in M_0$ by
Player $B$, any response $a \in M_0 \setminus \{b\}$ by Player $A$ that fails to restore an
$A$-situation allows Player $B$ to force a win from $(M_0 \setminus \{b\}) \setminus \{a\}$. -/
theorem bWinsFrom_of_suboptimal_midgame_move {d : ℕ} (hd : 0 < d) {M₀ : Finset ℕ}
    (hM₀_card : 4 ≤ M₀.card) (hA₀ : IsASituation d M₀)
    (hI_le2 : ∀ r ∈ selfInvRes d, resCount d M₀ r ≤ 2)
    {b : ℕ} (hb : b ∈ M₀) {a : ℕ} (ha : a ∈ M₀.erase b)
    (hnotA : ¬ IsASituation d ((M₀.erase b).erase a)) :
    BWinsFrom d ((M₀.erase b).erase a) .B := by
  have hcard : 3 ≤ (M₀.erase b).card := by rw [Finset.card_erase_of_mem hb]; omega
  have hI_er : ∀ r ∈ selfInvRes d, resCount d (M₀.erase b) r ≤ 2 := fun r hr ↦
    le_trans (resCount_le_of_subset (Finset.erase_subset b M₀) r) (hI_le2 r hr)
  exact bWinsFrom_of_suboptimal_move_of_selfInv_le_two hd hcard hI_er
    (exists_erase_isASituation_of_isASituation_erase hd hA₀ hb) ha hnotA

/-- Necessary and sufficient optimality characterization: for odd $n \geq 5$, $d \neq 2$,
$d \in \{(n - 1) / 2, (n + 1) / 2, n, n + 1, n + 2\}$, and any board $M \subseteq \{1, \dots, n\}$
with $|M| \geq 3$ from which Player $A$ can create an $A$-situation in one move, removing $a \in M$
gives a winning position for Player $A$ if and only if $M \setminus \{a\}$ is an $A$-situation. -/
theorem aWinsFrom_erase_iff_isASituation {n d : ℕ} (hn_ge : 5 ≤ n) (hn_odd : Odd n)
    (hd_ne2 : d ≠ 2)
    (hd : d = (n - 1) / 2 ∨ d = (n + 1) / 2 ∨ d = n ∨ d = n + 1 ∨ d = n + 2)
    {M : Finset ℕ} (hM_sub : M ⊆ initBoard n) (hM_card : 3 ≤ M.card)
    (hcan : ∃ a₀ ∈ M, IsASituation d (M.erase a₀)) {a : ℕ} (ha : a ∈ M) :
    AWinsFrom d (M.erase a) .B ↔ IsASituation d (M.erase a) := by
  have hd_pos : 0 < d := by rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
  have hcard_er : 2 ≤ (M.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  constructor
  · intro hAwin
    by_contra hnotA
    have hBwin := bWinsFrom_of_suboptimal_move hn_ge hn_odd hd_ne2 hd hM_sub hM_card hcan ha hnotA
    exact not_aWinsFrom_and_bWinsFrom hAwin hBwin
  · exact aWinsFrom_of_isASituation hd_pos hcard_er

/-- Opening-move optimality characterization: for odd $n \geq 5$, $d \neq 2$,
$d \in \{(n - 1) / 2, (n + 1) / 2, n, n + 1, n + 2\}$, and any $a \in \{1, \dots, n\}$, Player $A$
has a winning strategy after opening with $a$ if and only if $\{1, \dots, n\} \setminus \{a\}$ is
an $A$-situation. -/
theorem aWinsFrom_erase_initBoard_iff_isASituation {n d a : ℕ} (hn_ge : 5 ≤ n) (hn_odd : Odd n)
    (hd_ne2 : d ≠ 2)
    (hd : d = (n - 1) / 2 ∨ d = (n + 1) / 2 ∨ d = n ∨ d = n + 1 ∨ d = n + 2)
    (ha : a ∈ initBoard n) :
    AWinsFrom d ((initBoard n).erase a) .B ↔ IsASituation d ((initBoard n).erase a) :=
  aWinsFrom_erase_iff_isASituation hn_ge hn_odd hd_ne2 hd (Finset.Subset.refl _)
    (by rw [card_initBoard]; omega)
    (exists_erase_isASituation_of_d_mem_basic hn_ge hn_odd hd) ha

/-! ### Explicit greedy destruction strategy and non-vacuity of suboptimal play -/

/-- Explicit greedy move predicate for Player $B$: either every board element is already
superfluous (`destroyCost d M = 0`), or `b % d ∈ I_d` with `a_{b % d}(M) ≥ 2`, or
`b % d ∉ I_d` with `a_{b % d}(M) ≤ a_{d - (b % d)}(M)`. -/
def IsGreedyDestroyMove (d : ℕ) (M : Finset ℕ) (b : ℕ) : Prop :=
  destroyCost d M = 0 ∨
  (b % d ∈ selfInvRes d ∧ 2 ≤ resCount d M (b % d)) ∨
  (b % d ∉ selfInvRes d ∧ resCount d M (b % d) ≤ resCount d M (d - b % d))

theorem isGreedyDestroyMove_def (d : ℕ) (M : Finset ℕ) (b : ℕ) :
    IsGreedyDestroyMove d M b ↔
      destroyCost d M = 0 ∨
      (b % d ∈ selfInvRes d ∧ 2 ≤ resCount d M (b % d)) ∨
      (b % d ∉ selfInvRes d ∧ resCount d M (b % d) ≤ resCount d M (d - b % d)) := Iff.rfl

/-- Explicit inductive formulation of Player $B$'s greedy superfluous-creation strategy:
at every Player $B$ turn, Player $B$ removes an element `b ∈ M` satisfying
`IsGreedyDestroyMove d M b`. -/
inductive BWinsByGreedyDestroy (d : ℕ) : Finset ℕ → Player → Prop
  | term {M : Finset ℕ} {turn : Player} :
      M.card = 2 → ¬ d ∣ M.sum id → BWinsByGreedyDestroy d M turn
  | stepA {M : Finset ℕ} :
      2 < M.card → (∀ a ∈ M, BWinsByGreedyDestroy d (M.erase a) .B) →
      BWinsByGreedyDestroy d M .A
  | stepB {M : Finset ℕ} {b : ℕ} :
      2 < M.card → b ∈ M → IsGreedyDestroyMove d M b →
      BWinsByGreedyDestroy d (M.erase b) .A → BWinsByGreedyDestroy d M .B

/-- Any board from which Player $B$ wins via `BWinsByGreedyDestroy` gives a winning strategy
`BWinsFrom d M turn` for Player $B$. -/
theorem BWinsByGreedyDestroy.to_bWinsFrom {d : ℕ} {M : Finset ℕ} {turn : Player}
    (h : BWinsByGreedyDestroy d M turn) : BWinsFrom d M turn := by
  induction h with
  | term h2 hndvd => exact .term h2 hndvd
  | stepA hgt _ ih => exact .stepA hgt fun a ha ↦ ih a ha
  | stepB hgt hb _ _ ih => exact .stepB hgt hb ih

private lemma exists_isGreedyDestroyMove_lt {d : ℕ} (hd : 0 < d) {M : Finset ℕ}
    (hpos : 0 < destroyCost d M) :
    ∃ b ∈ M, IsGreedyDestroyMove d M b ∧ destroyCost d (M.erase b) + 1 ≤ destroyCost d M := by
  have hpos_def := hpos
  rw [destroyCost_def] at hpos_def
  by_cases h1 : 0 < ∑ r ∈ (Finset.range d).filter (· ∈ selfInvRes d), (resCount d M r - 1)
  · obtain ⟨r, hr, hrne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h1)
    have hrI : r ∈ selfInvRes d := (Finset.mem_filter.mp hr).2
    have hge2 : 2 ≤ resCount d M r := by omega
    obtain ⟨b, hb, hbmod⟩ := resCount_pos_iff.mp (by omega : 0 < resCount d M r)
    have hcond : b % d ∈ selfInvRes d ∧ 2 ≤ resCount d M (b % d) := ⟨hbmod ▸ hrI, hbmod ▸ hge2⟩
    exact ⟨b, hb, Or.inr (Or.inl hcond), destroyCost_erase_lt_of_le hd hb (Or.inl hcond)⟩
  · have h2 : 0 < ∑ r ∈ (Finset.range d).filter (fun r ↦ 0 < r ∧ r < d - r),
        min (resCount d M r) (resCount d M (d - r)) := by omega
    obtain ⟨r, hr, hrne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h2)
    have hmin_pos : 0 < min (resCount d M r) (resCount d M (d - r)) := Nat.pos_of_ne_zero hrne
    rcases Finset.mem_filter.mp hr with ⟨hrd, hr0, hrlt⟩
    rw [Finset.mem_range] at hrd
    have hr_notI : r ∉ selfInvRes d := fun hI ↦ by
      have := (mem_selfInvRes_iff_eq_sub hrd).mp hI; omega
    have hsub_notI : d - r ∉ selfInvRes d := fun hI ↦ by
      have := (mem_selfInvRes_iff_eq_sub (by omega : d - r < d)).mp hI; omega
    by_cases hle : resCount d M r ≤ resCount d M (d - r)
    · obtain ⟨b, hb, hbmod⟩ := resCount_pos_iff.mp (by omega : 0 < resCount d M r)
      have hcond : b % d ∉ selfInvRes d ∧ resCount d M (b % d) ≤ resCount d M (d - b % d) := by
        rw [hbmod]; exact ⟨hr_notI, hle⟩
      exact ⟨b, hb, Or.inr (Or.inr hcond), destroyCost_erase_lt_of_le hd hb (Or.inr hcond)⟩
    · obtain ⟨b, hb, hbmod⟩ := resCount_pos_iff.mp (by omega : 0 < resCount d M (d - r))
      have hcond : b % d ∉ selfInvRes d ∧ resCount d M (b % d) ≤ resCount d M (d - b % d) := by
        rw [hbmod, show d - (d - r) = r by omega]; exact ⟨hsub_notI, by omega⟩
      exact ⟨b, hb, Or.inr (Or.inr hcond), destroyCost_erase_lt_of_le hd hb (Or.inr hcond)⟩

private lemma bWinsByGreedyDestroy_of_all_superfluous_aux {d : ℕ} (hd : 0 < d) :
    ∀ k, ∀ (M : Finset ℕ) (turn : Player), M.card = k → 2 ≤ k →
      (∀ x ∈ M, IsSuperfluous d M x) → BWinsByGreedyDestroy d M turn := by
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro M turn hcard hk hall
    by_cases hk2 : k + 1 = 2
    · have hM2 : M.card = 2 := hcard.trans hk2
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hM2
      refine .term hM2 ?_
      rw [Finset.sum_pair hxy]
      exact ((isSuperfluous_def d _ x).mp (hall x (by simp))).2 y
        (by simp [Finset.mem_erase, hxy.symm])
    · have hgt : 2 < M.card := by omega
      have herase : ∀ a ∈ M, ∀ x ∈ M.erase a, IsSuperfluous d (M.erase a) x := fun a _ x hx ↦
        (hall x (Finset.mem_of_mem_erase hx)).erase (Finset.mem_erase.mp hx).1
      cases turn with
      | A =>
        refine .stepA hgt fun a ha ↦ ih (M.erase a) .B ?_ (by omega) (herase a ha)
        rw [Finset.card_erase_of_mem ha, hcard]; omega
      | B =>
        obtain ⟨b, hb⟩ : M.Nonempty := Finset.card_pos.mp (by omega)
        have h0 : destroyCost d M = 0 := (destroyCost_eq_zero_iff hd).mpr hall
        refine .stepB hgt hb (Or.inl h0) (ih (M.erase b) .A ?_ (by omega) (herase b hb))
        rw [Finset.card_erase_of_mem hb, hcard]; omega

/-- General greedy destruction-cost criterion for Player $B$ for any divisor $d > 0$:
whenever `destroyCost d M ≤ m`, Player $B$ wins via `BWinsByGreedyDestroy` from boards of size
`2 * m + 2` (Player $B$ to move) or `2 * m + 3` (Player $A$ to move). -/
theorem bWinsByGreedyDestroy_of_destroyCost_le {d : ℕ} (hd : 0 < d) :
    ∀ m,
      (∀ M : Finset ℕ, M.card = 2 * m + 2 → destroyCost d M ≤ m → BWinsByGreedyDestroy d M .B) ∧
      (∀ M : Finset ℕ, M.card = 2 * m + 3 → destroyCost d M ≤ m → BWinsByGreedyDestroy d M .A) := by
  intro m
  induction m with
  | zero =>
    constructor
    · intro M hcard hcost
      exact bWinsByGreedyDestroy_of_all_superfluous_aux hd M.card M .B rfl (by omega)
        ((destroyCost_eq_zero_iff hd).mp (Nat.eq_zero_of_le_zero hcost))
    · intro M hcard hcost
      exact bWinsByGreedyDestroy_of_all_superfluous_aux hd M.card M .A rfl (by omega)
        ((destroyCost_eq_zero_iff hd).mp (Nat.eq_zero_of_le_zero hcost))
  | succ m ih =>
    have hB_succ : ∀ M : Finset ℕ, M.card = 2 * (m + 1) + 2 → destroyCost d M ≤ m + 1 →
        BWinsByGreedyDestroy d M .B := by
      intro M hcard hcost
      by_cases h0 : destroyCost d M = 0
      · exact bWinsByGreedyDestroy_of_all_superfluous_aux hd M.card M .B rfl (by omega)
          ((destroyCost_eq_zero_iff hd).mp h0)
      · obtain ⟨b, hb, hgreedy, hdec⟩ := exists_isGreedyDestroyMove_lt hd (Nat.pos_of_ne_zero h0)
        refine .stepB (by omega) hb hgreedy (ih.2 (M.erase b) ?_ (by omega))
        rw [Finset.card_erase_of_mem hb, hcard]; omega
    refine ⟨hB_succ, fun M hcard hcost ↦ .stepA (by omega) fun a ha ↦
      hB_succ (M.erase a) (by rw [Finset.card_erase_of_mem ha, hcard]; omega)
        (le_trans (destroyCost_erase_le a) hcost)⟩

/-- Under suboptimal play by Player $A$ for odd $n \geq 5$, $d \neq 2$, and
$d \in \{(n - 1) / 2, (n + 1) / 2, n, n + 1, n + 2\}$, Player $B$ wins specifically via the
explicit greedy strategy `BWinsByGreedyDestroy`. -/
theorem bWinsByGreedyDestroy_of_suboptimal_move {n d : ℕ} (hn_ge : 5 ≤ n) (hn_odd : Odd n)
    (hd_ne2 : d ≠ 2)
    (hd : d = (n - 1) / 2 ∨ d = (n + 1) / 2 ∨ d = n ∨ d = n + 1 ∨ d = n + 2)
    {M : Finset ℕ} (hM_sub : M ⊆ initBoard n) (hM_card : 3 ≤ M.card)
    (hcan : ∃ a₀ ∈ M, IsASituation d (M.erase a₀))
    {a : ℕ} (ha : a ∈ M) (hnotA : ¬ IsASituation d (M.erase a)) :
    BWinsByGreedyDestroy d (M.erase a) .B := by
  have hd_pos : 0 < d := by rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
  have hI_init := resCount_initBoard_selfInv_le_two hn_ge hn_odd hd_ne2 hd
  have hI_M : ∀ r ∈ selfInvRes d, resCount d M r ≤ 2 := fun r hr ↦
    le_trans (resCount_le_of_subset hM_sub r) (hI_init r hr)
  obtain ⟨a₀, ha₀, hA₀⟩ := hcan
  set M₁ := M.erase a₀
  have hM₁_card : M₁.card = M.card - 1 := Finset.card_erase_of_mem ha₀
  obtain ⟨m, hm⟩ := card_even_of_isASituation hd_pos hA₀
  have hm_pos : 1 ≤ m := by omega
  have hI_M₁ : ∀ r ∈ selfInvRes d, resCount d M₁ r ≤ 2 := fun r hr ↦
    le_trans (resCount_le_of_subset (Finset.erase_subset a₀ M) r) (hI_M r hr)
  have hcost_eq : destroyCost d M = destroyCost d M₁ :=
    destroyCost_eq_of_isASituation_erase hd_pos ha₀ hA₀ hI_M
  have h2cost : 2 * destroyCost d M₁ ≤ M₁.card :=
    two_mul_destroyCost_le_card_of_isASituation hd_pos hA₀ hI_M₁
  have hne_mod : a % d ≠ a₀ % d := by
    intro heq
    apply hnotA
    refine (isASituation_congr hd_pos ?_).mpr hA₀
    intro r _
    rw [resCount_erase_eq ha, resCount_erase_eq ha₀, heq]
  have hcond : (a % d ∈ selfInvRes d ∧ 2 ≤ resCount d M (a % d)) ∨
      (a % d ∉ selfInvRes d ∧ resCount d M (a % d) ≤ resCount d M (d - a % d)) := by
    rcases (isASituation_def d M₁).mp hA₀ with ⟨hnonI, hI⟩
    have hamod : a % d < d := Nat.mod_lt a hd_pos
    have hapos : 0 < resCount d M (a % d) := resCount_pos_iff.mpr ⟨a, ha, rfl⟩
    have heq_cnt : resCount d M₁ (a % d) = resCount d M (a % d) :=
      resCount_erase_ne hne_mod.symm
    by_cases haI : a % d ∈ selfInvRes d
    · left
      have hev : Even (resCount d M (a % d)) := heq_cnt ▸ hI (a % d) haI
      obtain ⟨k, hk⟩ := hev
      exact ⟨haI, by omega⟩
    · right
      refine ⟨haI, ?_⟩
      calc resCount d M (a % d)
          = resCount d M₁ (a % d) := heq_cnt.symm
        _ = resCount d M₁ (d - a % d) := hnonI (a % d) hamod haI
        _ ≤ resCount d M (d - a % d) :=
            resCount_le_of_subset (Finset.erase_subset a₀ M) (d - a % d)
  have hdec := destroyCost_erase_lt_of_le hd_pos ha hcond
  have hcard_a : (M.erase a).card = 2 * (m - 1) + 2 := by
    rw [Finset.card_erase_of_mem ha]; omega
  exact (bWinsByGreedyDestroy_of_destroyCost_le hd_pos (m - 1)).1 (M.erase a) hcard_a (by omega)

/-- For $d > 0$ and any even-cardinality board $M$ with $|M| \geq 2$ and
$a_{\hat{r}}(M) \leq 2$ for every $\hat{r} \in I_d$, if $M$ is not an $A$-situation, then
Player $B$ forces a win via `BWinsByGreedyDestroy d M .B`. -/
theorem bWinsByGreedyDestroy_of_not_isASituation_of_selfInv_le_two {d : ℕ} (hd : 0 < d)
    {M : Finset ℕ} (hM_even : Even M.card) (hM_ge : 2 ≤ M.card)
    (hI_le2 : ∀ r ∈ selfInvRes d, resCount d M r ≤ 2) (hnotA : ¬ IsASituation d M) :
    BWinsByGreedyDestroy d M .B := by
  obtain ⟨k, hk⟩ := hM_even
  have hcard : M.card = 2 * (k - 1) + 2 := by omega
  have hle : 2 * destroyCost d M ≤ M.card :=
    two_mul_destroyCost_le_card_of_selfInv_le_two hd hI_le2
  have hne : 2 * destroyCost d M ≠ M.card := fun heq ↦
    hnotA ((two_mul_destroyCost_eq_card_iff_isASituation hd hI_le2).mp heq)
  exact (bWinsByGreedyDestroy_of_destroyCost_le hd (k - 1)).1 M hcard (by omega)

/-- For $d > 0$ and any even-cardinality board $M$ with $|M| \geq 2$ and
$a_{\hat{r}}(M) \leq 2$ for every $\hat{r} \in I_d$, Player $A$ has a winning strategy from
$(M, B)$ if and only if $M$ is an $A$-situation. -/
theorem aWinsFrom_iff_isASituation_of_even_card {d : ℕ} (hd : 0 < d) {M : Finset ℕ}
    (hM_even : Even M.card) (hM_ge : 2 ≤ M.card)
    (hI_le2 : ∀ r ∈ selfInvRes d, resCount d M r ≤ 2) :
    AWinsFrom d M .B ↔ IsASituation d M := by
  constructor
  · intro hAwin
    by_contra hnotA
    exact not_aWinsFrom_and_bWinsFrom hAwin
      (bWinsByGreedyDestroy_of_not_isASituation_of_selfInv_le_two
        hd hM_even hM_ge hI_le2 hnotA).to_bWinsFrom
  · exact aWinsFrom_of_isASituation hd hM_ge

/-- For odd $n \geq 5$, $d \neq 2$, $d \in \{(n - 1) / 2, (n + 1) / 2, n, n + 1, n + 2\}$, and
any odd-cardinality board $M \subseteq \{1, \dots, n\}$ with $|M| \geq 3$, removing $a \in M$
gives a winning position for Player $A$ if and only if $M \setminus \{a\}$ is an $A$-situation. -/
theorem aWinsFrom_erase_iff_isASituation_of_odd_card {n d : ℕ} (hn_ge : 5 ≤ n) (hn_odd : Odd n)
    (hd_ne2 : d ≠ 2)
    (hd : d = (n - 1) / 2 ∨ d = (n + 1) / 2 ∨ d = n ∨ d = n + 1 ∨ d = n + 2)
    {M : Finset ℕ} (hM_sub : M ⊆ initBoard n) (hM_odd : Odd M.card) (hM_card : 3 ≤ M.card)
    {a : ℕ} (ha : a ∈ M) :
    AWinsFrom d (M.erase a) .B ↔ IsASituation d (M.erase a) := by
  have hd_pos : 0 < d := by rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
  have hcard_er : 2 ≤ (M.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  have heven_er : Even (M.erase a).card := by
    rw [Finset.card_erase_of_mem ha]
    obtain ⟨k, hk⟩ := hM_odd
    exact ⟨k, by omega⟩
  have hI_er : ∀ r ∈ selfInvRes d, resCount d (M.erase a) r ≤ 2 := fun r hr ↦
    le_trans (resCount_le_of_subset (Finset.erase_subset a M) r)
      (le_trans (resCount_le_of_subset hM_sub r)
        (resCount_initBoard_selfInv_le_two hn_ge hn_odd hd_ne2 hd r hr))
  exact aWinsFrom_iff_isASituation_of_even_card hd_pos heven_er hcard_er hI_er

/-- For odd $n \geq 5$, $d \neq 2$, $d \in \{(n - 1) / 2, (n + 1) / 2, n, n + 1, n + 2\}$, and
any odd-cardinality board $M \subseteq \{1, \dots, n\}$ with $|M| \geq 3$, any non-winning move
$a \in M$ (`¬ AWinsFrom d (M.erase a) .B`) gives Player $B$ a winning strategy via
`BWinsByGreedyDestroy d (M.erase a) .B`. -/
theorem bWinsByGreedyDestroy_of_nonwinning_move {n d : ℕ} (hn_ge : 5 ≤ n) (hn_odd : Odd n)
    (hd_ne2 : d ≠ 2)
    (hd : d = (n - 1) / 2 ∨ d = (n + 1) / 2 ∨ d = n ∨ d = n + 1 ∨ d = n + 2)
    {M : Finset ℕ} (hM_sub : M ⊆ initBoard n) (hM_odd : Odd M.card) (hM_card : 3 ≤ M.card)
    {a : ℕ} (ha : a ∈ M) (hsubopt : ¬ AWinsFrom d (M.erase a) .B) :
    BWinsByGreedyDestroy d (M.erase a) .B := by
  have hd_pos : 0 < d := by rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
  have hcard_er : 2 ≤ (M.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  have heven_er : Even (M.erase a).card := by
    rw [Finset.card_erase_of_mem ha]
    obtain ⟨k, hk⟩ := hM_odd
    exact ⟨k, by omega⟩
  have hI_er : ∀ r ∈ selfInvRes d, resCount d (M.erase a) r ≤ 2 := fun r hr ↦
    le_trans (resCount_le_of_subset (Finset.erase_subset a M) r)
      (le_trans (resCount_le_of_subset hM_sub r)
        (resCount_initBoard_selfInv_le_two hn_ge hn_odd hd_ne2 hd r hr))
  have hnotA : ¬ IsASituation d (M.erase a) := fun hA ↦
    hsubopt (aWinsFrom_of_isASituation hd_pos hcard_er hA)
  exact bWinsByGreedyDestroy_of_not_isASituation_of_selfInv_le_two
    hd_pos heven_er hcard_er hI_er hnotA

/-- Uniqueness modulo $d$ of $A$-situation moves: for $d > 0$, if $a_0 \in M$ creates an
$A$-situation on $M \setminus \{a_0\}$, then an element $a \in M$ creates an $A$-situation on
$M \setminus \{a\}$ if and only if $a \equiv a_0 \pmod d$. -/
theorem isASituation_erase_iff_mod_eq {d : ℕ} (hd : 0 < d) {M : Finset ℕ}
    {a₀ a : ℕ} (ha₀ : a₀ ∈ M) (hA₀ : IsASituation d (M.erase a₀)) (ha : a ∈ M) :
    IsASituation d (M.erase a) ↔ a % d = a₀ % d := by
  constructor
  · intro hA
    by_contra hne
    rcases (isASituation_def d (M.erase a₀)).mp hA₀ with ⟨hnonI₀, hI₀⟩
    rcases (isASituation_def d (M.erase a)).mp hA with ⟨hnonI, hI⟩
    have hamod : a % d < d := Nat.mod_lt a hd
    have hapos : 0 < resCount d M (a % d) := resCount_pos_iff.mpr ⟨a, ha, rfl⟩
    have her₀ : resCount d (M.erase a₀) (a % d) = resCount d M (a % d) :=
      resCount_erase_ne (Ne.symm hne)
    have hera : resCount d (M.erase a) (a % d) = resCount d M (a % d) - 1 :=
      resCount_erase_same ha
    by_cases haI : a % d ∈ selfInvRes d
    · have hev₀ := hI₀ (a % d) haI
      have hev := hI (a % d) haI
      rw [her₀] at hev₀
      rw [hera] at hev
      obtain ⟨k₀, hk₀⟩ := hev₀
      obtain ⟨k, hk⟩ := hev
      omega
    · have hbal₀ := hnonI₀ (a % d) hamod haI
      have hbal := hnonI (a % d) hamod haI
      have hcomp_ne : a % d ≠ d - a % d := fun h ↦
        haI ((mem_selfInvRes_iff_eq_sub hamod).mpr (Or.inr h))
      rw [her₀] at hbal₀
      rw [hera, resCount_erase_ne hcomp_ne] at hbal
      have hle := resCount_le_of_subset (d := d) (Finset.erase_subset a₀ M) (d - a % d)
      omega
  · intro heq
    refine (isASituation_congr hd fun r _ ↦ ?_).mpr hA₀
    rw [resCount_erase_eq ha, resCount_erase_eq ha₀, heq]

/-- Joint non-vacuity of suboptimal play: for every odd $n \geq 5$ and every
$d \in \{(n - 1) / 2, (n + 1) / 2, n, n + 1, n + 2\}$ with $d \neq 2$, there exists a legal
opening move $a \in \{1, \dots, n\}$ failing to create an $A$-situation, from which Player $B$
forces a win via `BWinsByGreedyDestroy`. -/
theorem exists_suboptimal_first_move {n d : ℕ} (hn_ge : 5 ≤ n) (hn_odd : Odd n)
    (hd_ne2 : d ≠ 2)
    (hd : d = (n - 1) / 2 ∨ d = (n + 1) / 2 ∨ d = n ∨ d = n + 1 ∨ d = n + 2) :
    ∃ a ∈ initBoard n, ¬ IsASituation d ((initBoard n).erase a) ∧
      BWinsByGreedyDestroy d ((initBoard n).erase a) .B ∧
      BWinsFrom d ((initBoard n).erase a) .B := by
  have hd3 : 3 ≤ d := by rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
  obtain ⟨a₀, ha₀, hA₀⟩ := exists_erase_isASituation_of_d_mem_basic hn_ge hn_odd hd
  have h1 : (1 : ℕ) ∈ initBoard n := mem_initBoard.mpr ⟨by omega, by omega⟩
  have h2 : (2 : ℕ) ∈ initBoard n := mem_initBoard.mpr ⟨by omega, by omega⟩
  by_cases hmod : 1 % d = a₀ % d
  · have hnotA : ¬ IsASituation d ((initBoard n).erase 2) := by
      rw [isASituation_erase_iff_mod_eq (by omega) ha₀ hA₀ h2, ← hmod,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hB := bWinsByGreedyDestroy_of_suboptimal_move hn_ge hn_odd hd_ne2 hd
      (Finset.Subset.refl _) (by rw [card_initBoard]; omega) ⟨a₀, ha₀, hA₀⟩ h2 hnotA
    exact ⟨2, h2, hnotA, hB, hB.to_bWinsFrom⟩
  · have hnotA : ¬ IsASituation d ((initBoard n).erase 1) := by
      rwa [isASituation_erase_iff_mod_eq (by omega) ha₀ hA₀ h1]
    have hB := bWinsByGreedyDestroy_of_suboptimal_move hn_ge hn_odd hd_ne2 hd
      (Finset.Subset.refl _) (by rw [card_initBoard]; omega) ⟨a₀, ha₀, hA₀⟩ h1 hnotA
    exact ⟨1, h1, hnotA, hB, hB.to_bWinsFrom⟩

end Papers.arxiv_2508_00246
