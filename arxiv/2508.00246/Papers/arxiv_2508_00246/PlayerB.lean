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

public import Papers.arxiv_2508_00246.ResidueCounts

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Zahlenschlacht: Destruction Cost and Winning Strategies for Player $B$

Formalization of the superfluous destruction-cost invariant and Player $B$'s unconditional winning
strategies from Section 3.2 of Tim Rammenstein, *On the Existence of Optimal Strategies in a
Combinatorial Game* (`arXiv:2508.00246v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_00246.destroyCost`, `Papers.arxiv_2508_00246.destroyCost_def`: minimum
  number of removals required to make every element on board $M$ superfluous modulo $d$, given by
  $\sum_{\hat{r} \in I_d} (a_{\hat{r}} - 1) + \sum_{0 < r < d - r} \min(a_r, a_{d - r})$.
- `Papers.arxiv_2508_00246.destroyCost_eq_zero_iff`: `destroyCost d M = 0` holds if and only if
  every element of $M$ is superfluous.
- `Papers.arxiv_2508_00246.destroyCost_erase_le`,
  `Papers.arxiv_2508_00246.exists_erase_destroyCost_lt`: monotonicity of `destroyCost` under
  element removal and existence of a strictly decreasing move whenever `destroyCost d M > 0`.
- `Papers.arxiv_2508_00246.bWinsFrom_of_destroyCost_le`: general destruction-cost winning
  criterion for Player $B$.
- `Papers.arxiv_2508_00246.card_filter_lt_sub`,
  `Papers.arxiv_2508_00246.sum_resCount_split_selfInv_complementary`: residue-pair counting and
  partition of $\sum_{r < d} a_r(M)$ into self-inverse residues and complementary pairs.
- `Papers.arxiv_2508_00246.bWins_of_d_between`: for odd $n \geq 5$ and
  $(n + 3) / 2 \leq d \leq n - 1$, Player $B$ wins $Z(n, d)$.
- `Papers.arxiv_2508_00246.bWins_of_d_ge_add_three`: for odd $n \geq 5$ and $d \geq n + 3$,
  Player $B$ wins $Z(n, d)$.
- `Papers.arxiv_2508_00246.bWins_of_even`: for even $n \geq 4$ and $d \geq 2$, Player $B$ wins
  $Z(n, d)$.

## Source correspondence

References are to Tim Rammenstein, *On the Existence of Optimal Strategies in a Combinatorial
Game*, `arXiv:2508.00246v1`
(`Section_3-Optimal_Strategies/Optimal_Strategies.tex`):
- Section 3.2 preamble (superfluous-element creation strategy): `destroyCost`,
  `destroyCost_eq_zero_iff`, `destroyCost_erase_le`, `exists_erase_destroyCost_lt`,
  `bWinsFrom_of_destroyCost_le`.
- Theorem `\label{3.2.1}`: `bWins_of_d_between`.
- Theorem `\label{3.2.3}`: `bWins_of_d_ge_add_three`.
- Theorem `\label{3.2.5}`: `bWins_of_even`.
-/

public section

namespace Papers.arxiv_2508_00246

/-! ### Superfluous destruction cost and general Player $B$ winning criterion -/

/-- The *destruction cost* of a finite board $M$ for divisor $d$: the minimum number of elements
that must be removed to make every remaining element of $M$ superfluous.
- Each self-inverse residue $\hat{r} \in I_d$ contributes $a_{\hat{r}}(M) - 1$.
- Each complementary residue pair $\{r, d - r\}$ with $0 < r < d - r$ contributes
  $\min(a_r(M), a_{d - r}(M))$. -/
def destroyCost (d : ℕ) (M : Finset ℕ) : ℕ :=
  (∑ r ∈ (Finset.range d).filter (· ∈ selfInvRes d), (resCount d M r - 1)) +
  (∑ r ∈ (Finset.range d).filter (fun r ↦ 0 < r ∧ r < d - r),
    min (resCount d M r) (resCount d M (d - r)))

theorem destroyCost_def (d : ℕ) (M : Finset ℕ) :
    destroyCost d M =
      (∑ r ∈ (Finset.range d).filter (· ∈ selfInvRes d), (resCount d M r - 1)) +
      (∑ r ∈ (Finset.range d).filter (fun r ↦ 0 < r ∧ r < d - r),
        min (resCount d M r) (resCount d M (d - r))) := by
  unfold destroyCost; omega

/-- For $d > 0$, `destroyCost d M = 0` holds if and only if every element of $M$ is superfluous
with respect to $d$. -/
theorem destroyCost_eq_zero_iff {d : ℕ} (hd : 0 < d) {M : Finset ℕ} :
    destroyCost d M = 0 ↔ ∀ x ∈ M, IsSuperfluous d M x := by
  rw [destroyCost_def, Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff, Finset.sum_eq_zero_iff]
  constructor
  · rintro ⟨hI, hpair⟩ x hx
    rw [isSuperfluous_iff_resCount hd hx]
    have hxmod : x % d < d := Nat.mod_lt x hd
    have hxpos : 0 < resCount d M (x % d) := resCount_pos_iff.mpr ⟨x, hx, rfl⟩
    by_cases hxI : x % d ∈ selfInvRes d
    · left
      refine ⟨hxI, ?_⟩
      have h0 := hI (x % d) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxmod, hxI⟩)
      omega
    · right
      refine ⟨hxI, ?_⟩
      have hx0 : 0 < x % d := Nat.pos_of_ne_zero fun h0 ↦ hxI (h0 ▸ zero_mem_selfInvRes d)
      have hne : x % d ≠ d - x % d := fun h ↦
        hxI ((mem_selfInvRes_iff_eq_sub hxmod).mpr (Or.inr h))
      by_cases hlt : x % d < d - x % d
      · have h0 := hpair (x % d) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxmod, hx0, hlt⟩)
        omega
      · have hlt' : d - x % d < d - (d - x % d) := by omega
        have hpos' : 0 < d - x % d := by omega
        have h0 := hpair (d - x % d)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpos', hlt'⟩)
        have hdd : d - (d - x % d) = x % d := by omega
        rw [hdd] at h0
        omega
  · intro hall
    constructor
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨_, hrI⟩
      by_cases hpos : 0 < resCount d M r
      · obtain ⟨x, hx, hxmod⟩ := resCount_pos_iff.mp hpos
        have hsup := (isSuperfluous_iff_resCount hd hx).mp (hall x hx)
        rw [hxmod] at hsup
        rcases hsup with ⟨_, h1⟩ | ⟨hnot, _⟩
        · omega
        · exact False.elim (hnot hrI)
      · omega
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrd, _, hrlt⟩
      rw [Finset.mem_range] at hrd
      have hr_notI : r ∉ selfInvRes d := by
        intro hrI
        have := (mem_selfInvRes_iff_eq_sub hrd).mp hrI
        omega
      by_cases hpos : 0 < resCount d M r
      · obtain ⟨x, hx, hxmod⟩ := resCount_pos_iff.mp hpos
        have hsup := (isSuperfluous_iff_resCount hd hx).mp (hall x hx)
        rw [hxmod] at hsup
        rcases hsup with ⟨hI', _⟩ | ⟨_, hzero⟩
        · exact False.elim (hr_notI hI')
        · simp [hzero]
      · simp [Nat.eq_zero_of_not_pos hpos]

/-- Erasing any element $a$ from a board $M$ never increases `destroyCost d M`. -/
theorem destroyCost_erase_le {d : ℕ} {M : Finset ℕ} (a : ℕ) :
    destroyCost d (M.erase a) ≤ destroyCost d M := by
  rw [destroyCost_def, destroyCost_def]
  apply Nat.add_le_add
  · refine Finset.sum_le_sum fun r _ ↦ ?_
    exact Nat.sub_le_sub_right (resCount_le_of_subset (Finset.erase_subset a M) r) 1
  · refine Finset.sum_le_sum fun r _ ↦ ?_
    exact min_le_min
      (resCount_le_of_subset (Finset.erase_subset a M) r)
      (resCount_le_of_subset (Finset.erase_subset a M) (d - r))

/-- Whenever `0 < destroyCost d M`, there exists an element $b \in M$ whose removal strictly
decreases `destroyCost d M` by at least $1$. -/
theorem exists_erase_destroyCost_lt {d : ℕ} {M : Finset ℕ}
    (hpos : 0 < destroyCost d M) :
    ∃ b ∈ M, destroyCost d (M.erase b) + 1 ≤ destroyCost d M := by
  rw [destroyCost_def] at hpos
  by_cases h1 : 0 < ∑ r ∈ (Finset.range d).filter (· ∈ selfInvRes d), (resCount d M r - 1)
  · obtain ⟨r, hr, hrpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h1)
    obtain ⟨b, hb, hbmod⟩ := resCount_pos_iff.mp (by omega : 0 < resCount d M r)
    refine ⟨b, hb, ?_⟩
    rw [destroyCost_def, destroyCost_def]
    have hsum2 : ∑ s ∈ (Finset.range d).filter (fun s ↦ 0 < s ∧ s < d - s),
          min (resCount d (M.erase b) s) (resCount d (M.erase b) (d - s)) ≤
        ∑ s ∈ (Finset.range d).filter (fun s ↦ 0 < s ∧ s < d - s),
          min (resCount d M s) (resCount d M (d - s)) :=
      Finset.sum_le_sum fun s _ ↦
        min_le_min (resCount_le_of_subset (Finset.erase_subset b M) s)
          (resCount_le_of_subset (Finset.erase_subset b M) (d - s))
    have hsum1 :
        (∑ s ∈ (Finset.range d).filter (· ∈ selfInvRes d), (resCount d (M.erase b) s - 1)) + 1 ≤
        ∑ s ∈ (Finset.range d).filter (· ∈ selfInvRes d), (resCount d M s - 1) := by
      have hterm : (resCount d (M.erase b) r - 1) + 1 = resCount d M r - 1 := by
        rw [← hbmod, resCount_erase_same hb, hbmod]; omega
      have hle_rest :
          ∑ s ∈ ((Finset.range d).filter (· ∈ selfInvRes d)).erase r,
            (resCount d (M.erase b) s - 1) ≤
          ∑ s ∈ ((Finset.range d).filter (· ∈ selfInvRes d)).erase r, (resCount d M s - 1) :=
        Finset.sum_le_sum fun s _ ↦
          Nat.sub_le_sub_right (resCount_le_of_subset (Finset.erase_subset b M) s) 1
      rw [← Finset.add_sum_erase _ _ hr, ← Finset.add_sum_erase _ _ hr]
      omega
    omega
  · have h2 : 0 < ∑ r ∈ (Finset.range d).filter (fun r ↦ 0 < r ∧ r < d - r),
        min (resCount d M r) (resCount d M (d - r)) := by omega
    obtain ⟨r, hr, hrpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h2)
    have hmin_pos : 0 < min (resCount d M r) (resCount d M (d - r)) := Nat.pos_of_ne_zero hrpos
    rcases Finset.mem_filter.mp hr with ⟨_, _, hrlt⟩
    have hpick : ∃ b ∈ M, min (resCount d (M.erase b) r) (resCount d (M.erase b) (d - r)) + 1 =
        min (resCount d M r) (resCount d M (d - r)) := by
      by_cases hle : resCount d M r ≤ resCount d M (d - r)
      · obtain ⟨b, hb, hbmod⟩ := resCount_pos_iff.mp (by omega : 0 < resCount d M r)
        refine ⟨b, hb, ?_⟩
        rw [resCount_erase_eq hb, resCount_erase_eq hb, hbmod, ite_eq_left rfl,
            ite_eq_right (by omega : r ≠ d - r)]
        omega
      · obtain ⟨b, hb, hbmod⟩ := resCount_pos_iff.mp (by omega : 0 < resCount d M (d - r))
        refine ⟨b, hb, ?_⟩
        rw [resCount_erase_eq hb, resCount_erase_eq hb, hbmod,
            ite_eq_right (by omega : d - r ≠ r), ite_eq_left rfl]
        omega
    obtain ⟨b, hb, hterm⟩ := hpick
    refine ⟨b, hb, ?_⟩
    rw [destroyCost_def, destroyCost_def]
    have hsum1 : ∑ s ∈ (Finset.range d).filter (· ∈ selfInvRes d), (resCount d (M.erase b) s - 1) ≤
        ∑ s ∈ (Finset.range d).filter (· ∈ selfInvRes d), (resCount d M s - 1) :=
      Finset.sum_le_sum fun s _ ↦
        Nat.sub_le_sub_right (resCount_le_of_subset (Finset.erase_subset b M) s) 1
    have hsum2 :
        (∑ s ∈ (Finset.range d).filter (fun s ↦ 0 < s ∧ s < d - s),
          min (resCount d (M.erase b) s) (resCount d (M.erase b) (d - s))) + 1 ≤
        ∑ s ∈ (Finset.range d).filter (fun s ↦ 0 < s ∧ s < d - s),
          min (resCount d M s) (resCount d M (d - s)) := by
      have hle_rest :
          ∑ s ∈ ((Finset.range d).filter (fun s ↦ 0 < s ∧ s < d - s)).erase r,
            min (resCount d (M.erase b) s) (resCount d (M.erase b) (d - s)) ≤
          ∑ s ∈ ((Finset.range d).filter (fun s ↦ 0 < s ∧ s < d - s)).erase r,
            min (resCount d M s) (resCount d M (d - s)) :=
        Finset.sum_le_sum fun s _ ↦
          min_le_min (resCount_le_of_subset (Finset.erase_subset b M) s)
            (resCount_le_of_subset (Finset.erase_subset b M) (d - s))
      rw [← Finset.add_sum_erase _ _ hr, ← Finset.add_sum_erase _ _ hr]
      omega
    omega

/-- General destruction-cost winning criterion for Player $B$ for any divisor $d > 0$:
- With Player $B$ to move on a board of even cardinality $2 m + 2$, if `destroyCost d M ≤ m`, then
  Player $B$ has a winning strategy.
- With Player $A$ to move on a board of odd cardinality $2 m + 3$, if `destroyCost d M ≤ m`, then
  Player $B$ has a winning strategy. -/
theorem bWinsFrom_of_destroyCost_le {d : ℕ} (hd : 0 < d) :
    ∀ m,
      (∀ M : Finset ℕ, M.card = 2 * m + 2 → destroyCost d M ≤ m → BWinsFrom d M .B) ∧
      (∀ M : Finset ℕ, M.card = 2 * m + 3 → destroyCost d M ≤ m → BWinsFrom d M .A) := by
  intro m
  induction m with
  | zero =>
    constructor
    · intro M hcard hcost
      have h0 : destroyCost d M = 0 := Nat.eq_zero_of_le_zero hcost
      exact bWinsFrom_of_all_superfluous .B (by omega) ((destroyCost_eq_zero_iff hd).mp h0)
    · intro M hcard hcost
      have h0 : destroyCost d M = 0 := Nat.eq_zero_of_le_zero hcost
      exact bWinsFrom_of_all_superfluous .A (by omega) ((destroyCost_eq_zero_iff hd).mp h0)
  | succ m ih =>
    have hB_succ : ∀ M : Finset ℕ, M.card = 2 * (m + 1) + 2 → destroyCost d M ≤ m + 1 →
        BWinsFrom d M .B := by
      intro M hcard hcost
      by_cases h0 : destroyCost d M = 0
      · exact bWinsFrom_of_all_superfluous .B (by omega) ((destroyCost_eq_zero_iff hd).mp h0)
      · obtain ⟨b, hb, hdec⟩ := exists_erase_destroyCost_lt (Nat.pos_of_ne_zero h0)
        refine .stepB (by omega) hb ?_
        have hcard' : (M.erase b).card = 2 * m + 3 := by
          rw [Finset.card_erase_of_mem hb, hcard]; omega
        exact ih.2 (M.erase b) hcard' (by omega)
    refine ⟨hB_succ, ?_⟩
    intro M hcard hcost
    refine .stepA (by omega) fun a ha ↦ ?_
    have hcard' : (M.erase a).card = 2 * (m + 1) + 2 := by
      rw [Finset.card_erase_of_mem ha, hcard]; omega
    exact hB_succ (M.erase a) hcard' (le_trans (destroyCost_erase_le a) hcost)

/-- The number of lower representatives $r \in \{0, \dots, d - 1\}$ satisfying $0 < r < d - r$ of
unordered complementary residue pairs modulo $d$ equals $(d - 1) / 2$. -/
theorem card_filter_lt_sub (d : ℕ) :
    ((Finset.range d).filter (fun r ↦ 0 < r ∧ r < d - r)).card = (d - 1) / 2 := by
  have heq : (Finset.range d).filter (fun r ↦ 0 < r ∧ r < d - r) =
      Finset.Icc 1 ((d - 1) / 2) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [heq, Nat.card_Icc]
  omega

/-- Partition of the total residue-count sum over $\{0, \dots, d - 1\}$ into self-inverse residues
$I_d$ and unordered complementary pairs $\{r, d - r\}$ indexed by $0 < r < d - r$. -/
theorem sum_resCount_split_selfInv_complementary (d : ℕ) (M : Finset ℕ) :
    ∑ r ∈ Finset.range d, resCount d M r =
      (∑ r ∈ (Finset.range d).filter (· ∈ selfInvRes d), resCount d M r) +
      (∑ r ∈ (Finset.range d).filter (fun r ↦ 0 < r ∧ r < d - r),
        (resCount d M r + resCount d M (d - r))) := by
  set SI := (Finset.range d).filter (· ∈ selfInvRes d)
  set SL := (Finset.range d).filter (fun r ↦ 0 < r ∧ r < d - r)
  set SU := (Finset.range d).filter (fun r ↦ 0 < r ∧ d - r < r)
  have hdisj1 : Disjoint SI (SL ∪ SU) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    rcases Finset.mem_filter.mp hr1 with ⟨hrd, hrI⟩
    rw [Finset.mem_range] at hrd
    have hself := (mem_selfInvRes_iff_eq_sub hrd).mp hrI
    simp only [Finset.mem_union, Finset.mem_filter, SL, SU] at hr2
    omega
  have hdisj2 : Disjoint SL SU := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_filter, SL, SU] at hr1 hr2
    omega
  have hunion : SI ∪ (SL ∪ SU) = Finset.range d := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, SI, SL, SU]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hr
      by_cases hrI : r ∈ selfInvRes d
      · left; exact ⟨hr, hrI⟩
      · right
        have hr0 : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ hrI (h0 ▸ zero_mem_selfInvRes d)
        have hne : r ≠ d - r := fun heq ↦
          hrI ((mem_selfInvRes_iff_eq_sub hr).mpr (Or.inr heq))
        by_cases hlt : r < d - r
        · left; exact ⟨hr, hr0, hlt⟩
        · right; exact ⟨hr, hr0, by omega⟩
  rw [← hunion, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_add_distrib]
  congr 1
  congr 1
  refine Finset.sum_bij (fun r _ ↦ d - r) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range, SL, SU] at hr ⊢
    omega
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_filter, Finset.mem_range, SU] at hr₁ hr₂
    omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range, SL, SU] at hr ⊢
    exact ⟨d - r, ⟨by omega, by omega, by omega⟩, by omega⟩
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range, SU] at hr
    congr 1; omega

/-! ### Odd $n$ with $(n + 3) / 2 \leq d \leq n - 1$ -/

private lemma destroyCost_initBoard_of_ge_half {n d : ℕ} (hn_ge : 5 ≤ n) (hn_odd : Odd n)
    (hd_lo : (n + 3) / 2 ≤ d) (hd_hi : d ≤ n - 1) :
    destroyCost d (initBoard n) ≤ (n - 3) / 2 := by
  have hd_pos : 0 < d := by omega
  have hdiv : n / d = 1 := by
    have h1 : n = (n - d) + d * 1 := by omega
    rw [h1, Nat.add_mul_div_left _ _ hd_pos, Nat.div_eq_of_lt (by omega : n - d < d), Nat.zero_add]
  have hrem : n % d = n - d := by
    have h1 : n = (n - d) + d * 1 := by omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : n - d < d)]
    omega
  have hcnt : ∀ r < d, resCount d (initBoard n) r =
      if 1 ≤ r ∧ r ≤ n - d then 2 else 1 := by
    intro r hr
    rw [resCount_initBoard n d r hd_pos hr, rem_apply, hdiv, hrem]
  have hsum_all : (∑ r ∈ Finset.range d, resCount d (initBoard n) r) = n := by
    rw [sum_resCount_eq_card hd_pos, card_initBoard]
  set SI := (Finset.range d).filter (· ∈ selfInvRes d)
  set SL := (Finset.range d).filter (fun r ↦ 0 < r ∧ r < d - r)
  have hpart := sum_resCount_split_selfInv_complementary d (initBoard n)
  have hSI_eq : ∑ r ∈ SI, resCount d (initBoard n) r =
      2 * (∑ r ∈ SI, (resCount d (initBoard n) r - 1)) +
      ∑ r ∈ SI, (2 - resCount d (initBoard n) r) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrd : r < d := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hval := hcnt r hrd
    split_ifs at hval <;> omega
  have hSL_eq : ∑ r ∈ SL, (resCount d (initBoard n) r + resCount d (initBoard n) (d - r)) =
      2 * (∑ r ∈ SL, min (resCount d (initBoard n) r) (resCount d (initBoard n) (d - r))) +
      ∑ r ∈ SL, (resCount d (initBoard n) r + resCount d (initBoard n) (d - r) -
        2 * min (resCount d (initBoard n) r) (resCount d (initBoard n) (d - r))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    omega
  have hdiff : n = 2 * destroyCost d (initBoard n) +
      (∑ r ∈ SI, (2 - resCount d (initBoard n) r)) +
      (∑ r ∈ SL, (resCount d (initBoard n) r + resCount d (initBoard n) (d - r) -
        2 * min (resCount d (initBoard n) r) (resCount d (initBoard n) (d - r)))) := by
    calc n = ∑ r ∈ Finset.range d, resCount d (initBoard n) r := hsum_all.symm
      _ = (∑ r ∈ SI, resCount d (initBoard n) r) +
          (∑ r ∈ SL, (resCount d (initBoard n) r + resCount d (initBoard n) (d - r))) := hpart
      _ = 2 * ((∑ r ∈ SI, (resCount d (initBoard n) r - 1)) +
            (∑ r ∈ SL, min (resCount d (initBoard n) r) (resCount d (initBoard n) (d - r)))) +
          (∑ r ∈ SI, (2 - resCount d (initBoard n) r)) +
          (∑ r ∈ SL, (resCount d (initBoard n) r + resCount d (initBoard n) (d - r) -
            2 * min (resCount d (initBoard n) r) (resCount d (initBoard n) (d - r)))) := by
        rw [hSI_eq, hSL_eq]; ring
      _ = _ := by rw [destroyCost_def]
  have h0_SI : 0 ∈ SI :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd_pos, zero_mem_selfInvRes d⟩
  have h0_val : 2 - resCount d (initBoard n) 0 = 1 := by
    rw [hcnt 0 hd_pos]; simp
  have h1_SL : 1 ∈ SL :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
  have h1_val : resCount d (initBoard n) 1 + resCount d (initBoard n) (d - 1) -
      2 * min (resCount d (initBoard n) 1) (resCount d (initBoard n) (d - 1)) = 1 := by
    rw [hcnt 1 (by omega), hcnt (d - 1) (by omega),
        ite_eq_left (by omega), ite_eq_right (by omega)]
    omega
  have hSI_ge1 : 1 ≤ ∑ r ∈ SI, (2 - resCount d (initBoard n) r) := by
    rw [← Finset.add_sum_erase _ _ h0_SI]
    omega
  have hSL_ge1 : 1 ≤ ∑ r ∈ SL, (resCount d (initBoard n) r + resCount d (initBoard n) (d - r) -
      2 * min (resCount d (initBoard n) r) (resCount d (initBoard n) (d - r))) := by
    rw [← Finset.add_sum_erase _ _ h1_SL]
    omega
  by_cases hd_eq : d = n - 1
  · obtain ⟨k, rfl⟩ := hn_odd
    have hd_even : Even d := ⟨k, by omega⟩
    have hhalf_SI : d / 2 ∈ SI :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), half_mem_selfInvRes hd_even⟩
    have hhalf_ne : (0 : ℕ) ≠ d / 2 := by omega
    have hhalf_val : 2 - resCount d (initBoard (2 * k + 1)) (d / 2) = 1 := by
      rw [hcnt (d / 2) (by omega), ite_eq_right (by omega)]
    have hSI_ge2 : 2 ≤ ∑ r ∈ SI, (2 - resCount d (initBoard (2 * k + 1)) r) := by
      have hhalf_er : d / 2 ∈ SI.erase 0 := Finset.mem_erase.mpr ⟨hhalf_ne.symm, hhalf_SI⟩
      rw [← Finset.add_sum_erase _ _ h0_SI, ← Finset.add_sum_erase _ _ hhalf_er]
      omega
    omega
  · obtain ⟨k, rfl⟩ := hn_odd
    have h2_SL : 2 ∈ SL :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
    have h2_val : resCount d (initBoard (2 * k + 1)) 2 +
        resCount d (initBoard (2 * k + 1)) (d - 2) -
        2 * min (resCount d (initBoard (2 * k + 1)) 2)
          (resCount d (initBoard (2 * k + 1)) (d - 2)) = 1 := by
      rw [hcnt 2 (by omega), hcnt (d - 2) (by omega),
          ite_eq_left (by omega), ite_eq_right (by omega)]
      omega
    have hSL_ge2 : 2 ≤ ∑ r ∈ SL, (resCount d (initBoard (2 * k + 1)) r +
        resCount d (initBoard (2 * k + 1)) (d - r) -
        2 * min (resCount d (initBoard (2 * k + 1)) r)
          (resCount d (initBoard (2 * k + 1)) (d - r))) := by
      have h2_er : 2 ∈ SL.erase 1 := Finset.mem_erase.mpr ⟨by omega, h2_SL⟩
      rw [← Finset.add_sum_erase _ _ h1_SL, ← Finset.add_sum_erase _ _ h2_er]
      omega
    omega

/-- For odd $n \geq 5$ and any divisor $d$ satisfying $(n + 3) / 2 \leq d \leq n - 1$, Player $B$
has a winning strategy in $Z(n, d)$. -/
theorem bWins_of_d_between {n d : ℕ} (hn_ge : 5 ≤ n) (hn_odd : Odd n)
    (hd_lo : (n + 3) / 2 ≤ d) (hd_hi : d ≤ n - 1) : BWins n d := by
  have hd_pos : 0 < d := by omega
  have hcost := destroyCost_initBoard_of_ge_half hn_ge hn_odd hd_lo hd_hi
  obtain ⟨k, rfl⟩ := hn_odd
  have hcard : (initBoard (2 * k + 1)).card = 2 * (k - 1) + 3 := by simp; omega
  exact (bWinsFrom_of_destroyCost_le hd_pos (k - 1)).2 (initBoard (2 * k + 1)) hcard (by omega)

/-! ### Odd $n$ with $d \geq n + 3$ -/

/-- For odd $n \geq 5$ and any divisor $d \geq n + 3$, Player $B$ has a winning strategy in
$Z(n, d)$. -/
theorem bWins_of_d_ge_add_three {n d : ℕ} (hn_ge : 5 ≤ n) (hn_odd : Odd n)
    (hd : n + 3 ≤ d) : BWins n d := by
  have hd_pos : 0 < d := by omega
  by_cases h2n : 2 * n ≤ d
  · refine bWinsFrom_of_all_superfluous .A (by rw [card_initBoard]; omega) ?_
    intro x hx
    rw [isSuperfluous_def]
    refine ⟨hx, fun y hy hdvd ↦ ?_⟩
    have hx_b := mem_initBoard.mp hx
    have hy_b := mem_initBoard.mp (Finset.mem_of_mem_erase hy)
    have hne : y ≠ x := (Finset.mem_erase.mp hy).1
    have hpos : 0 < x + y := by omega
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  · have hdiv : n / d = 0 := Nat.div_eq_of_lt (by omega)
    have hrem : n % d = n := Nat.mod_eq_of_lt (by omega)
    have hcnt : ∀ r < d, resCount d (initBoard n) r =
        if 1 ≤ r ∧ r ≤ n then 1 else 0 := by
      intro r hr
      rw [resCount_initBoard n d r hd_pos hr, rem_apply, hdiv, hrem]
    have hcost : destroyCost d (initBoard n) ≤ (n - 3) / 2 := by
      rw [destroyCost_def]
      have hI0 : ∑ r ∈ (Finset.range d).filter (· ∈ selfInvRes d),
          (resCount d (initBoard n) r - 1) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hrd : r < d := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        rw [hcnt r hrd]; split_ifs <;> omega
      rw [hI0, Nat.zero_add]
      set SL := (Finset.range d).filter (fun r ↦ 0 < r ∧ r < d - r)
      set Sact := SL.filter (fun r ↦ d - n ≤ r)
      have hle_sum : ∑ r ∈ SL,
            min (resCount d (initBoard n) r) (resCount d (initBoard n) (d - r)) ≤
          Sact.card := by
        calc ∑ r ∈ SL, min (resCount d (initBoard n) r) (resCount d (initBoard n) (d - r))
            = ∑ r ∈ Sact, min (resCount d (initBoard n) r) (resCount d (initBoard n) (d - r)) := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun r hrSL hrnot ↦ ?_
              rcases Finset.mem_filter.mp hrSL with ⟨hrd, _, _⟩
              rw [Finset.mem_range] at hrd
              have hnotge : ¬ d - n ≤ r := fun hge ↦
                hrnot (Finset.mem_filter.mpr ⟨hrSL, hge⟩)
              rw [hcnt (d - r) (by omega), ite_eq_right (by omega)]
              simp
          _ ≤ ∑ _r ∈ Sact, (1 : ℕ) := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              have hrSL := (Finset.mem_filter.mp hr).1
              have hrd : r < d := Finset.mem_range.mp (Finset.mem_filter.mp hrSL).1
              rw [hcnt r hrd]; split_ifs <;> omega
          _ = Sact.card := by simp
      have hSact_sub : Sact ⊆ Finset.Icc (d - n) ((d - 1) / 2) := by
        intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hrSL, hge⟩
        rcases Finset.mem_filter.mp hrSL with ⟨_, _, hrlt⟩
        rw [Finset.mem_Icc]
        exact ⟨hge, by omega⟩
      have hcard_le : Sact.card ≤ (Finset.Icc (d - n) ((d - 1) / 2)).card :=
        Finset.card_le_card hSact_sub
      rw [Nat.card_Icc] at hcard_le
      obtain ⟨k, rfl⟩ := hn_odd
      omega
    obtain ⟨k, rfl⟩ := hn_odd
    have hcard : (initBoard (2 * k + 1)).card = 2 * (k - 1) + 3 := by simp; omega
    exact (bWinsFrom_of_destroyCost_le hd_pos (k - 1)).2 (initBoard (2 * k + 1)) hcard (by omega)

/-! ### Even $n$ for arbitrary $d \geq 2$ -/

private lemma bWinsFrom_two_of_balanced_parity :
    ∀ k, ∀ (M : Finset ℕ), M.card = 2 * k + 2 →
      resCount 2 M 0 = resCount 2 M 1 → BWinsFrom 2 M .A := by
  intro k
  induction k with
  | zero =>
    intro M hcard heq
    have h2 : M.card = 2 := by omega
    have hsum := sum_resCount_eq_card (by omega : 0 < 2) M
    have hrange : ∑ r ∈ Finset.range 2, resCount 2 M r = resCount 2 M 0 + resCount 2 M 1 := by
      simp [Finset.sum_range_succ]
    rw [hrange, h2] at hsum
    obtain ⟨x, hx, hx0⟩ := resCount_pos_iff.mp (by omega : 0 < resCount 2 M 0)
    obtain ⟨y, hy, hy1⟩ := resCount_pos_iff.mp (by omega : 0 < resCount 2 M 1)
    have hxy : x ≠ y := by intro h; subst h; omega
    have hMeq : M = {x, y} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · rw [Finset.card_pair hxy, h2]
    refine .term h2 ?_
    rw [hMeq, Finset.sum_pair hxy]
    change ¬ 2 ∣ (x + y)
    omega
  | succ k ih =>
    intro M hcard heq
    have hsum := sum_resCount_eq_card (by omega : 0 < 2) M
    have hrange : ∑ r ∈ Finset.range 2, resCount 2 M r = resCount 2 M 0 + resCount 2 M 1 := by
      simp [Finset.sum_range_succ]
    rw [hrange, hcard] at hsum
    refine .stepA (by omega) fun a ha ↦ ?_
    have hgt1 : 2 < (M.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    by_cases ha0 : a % 2 = 0
    · have h1pos : 0 < resCount 2 (M.erase a) 1 := by
        rw [resCount_erase_ne (by omega : a % 2 ≠ 1)]; omega
      obtain ⟨b, hb, hb1⟩ := resCount_pos_iff.mp h1pos
      refine .stepB hgt1 hb ?_
      refine ih ((M.erase a).erase b) ?_ ?_
      · rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, hcard]; omega
      · rw [resCount_erase_ne (by omega : b % 2 ≠ 0), resCount_erase_eq ha, ite_eq_left ha0,
            resCount_erase_eq hb, ite_eq_left hb1, resCount_erase_ne (by omega : a % 2 ≠ 1), heq]
    · have ha1 : a % 2 = 1 := by omega
      have h0pos : 0 < resCount 2 (M.erase a) 0 := by
        rw [resCount_erase_ne (by omega : a % 2 ≠ 0)]; omega
      obtain ⟨b, hb, hb0⟩ := resCount_pos_iff.mp h0pos
      refine .stepB hgt1 hb ?_
      refine ih ((M.erase a).erase b) ?_ ?_
      · rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, hcard]; omega
      · rw [resCount_erase_eq hb, ite_eq_left hb0, resCount_erase_ne (by omega : a % 2 ≠ 0),
            resCount_erase_ne (by omega : b % 2 ≠ 1), resCount_erase_eq ha, ite_eq_left ha1, heq]

private lemma bWinsFrom_three_of_selfInv_le_two {d : ℕ} (hd : 0 < d) {M : Finset ℕ}
    (hcard : M.card = 3) (hI : ∀ r ∈ selfInvRes d, resCount d M r ≤ 2) :
    BWinsFrom d M .B := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
  by_contra hnoB
  have hno : ∀ w ∈ ({x, y, z} : Finset ℕ), ¬ BWinsFrom d (({x, y, z} : Finset ℕ).erase w) .A :=
    fun w hw hwin ↦ hnoB (.stepB (by omega) hw hwin)
  have hdvd_yz : d ∣ (y + z) := by
    have hE : ({x, y, z} : Finset ℕ).erase x = {y, z} := by
      ext w
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hne, h⟩ ↦ h.elim (fun hx ↦ absurd hx hne) id,
        fun h ↦ ⟨h.elim (fun hy ↦ hy ▸ hxy.symm) (fun hz ↦ hz ▸ hxz.symm), Or.inr h⟩⟩
    have hnotB := hno x (by simp)
    rw [hE] at hnotB
    by_contra hndvd
    exact hnotB (.term (Finset.card_pair hyz) (by rw [Finset.sum_pair hyz]; exact hndvd))
  have hdvd_xz : d ∣ (x + z) := by
    have hE : ({x, y, z} : Finset ℕ).erase y = {x, z} := by
      ext w
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨hxy, Or.inl rfl⟩
        · exact ⟨hyz.symm, Or.inr (Or.inr rfl)⟩
    have hnotB := hno y (by simp)
    rw [hE] at hnotB
    by_contra hndvd
    exact hnotB (.term (Finset.card_pair hxz) (by rw [Finset.sum_pair hxz]; exact hndvd))
  have hdvd_xy : d ∣ (x + y) := by
    have hE : ({x, y, z} : Finset ℕ).erase z = {x, y} := by
      ext w
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hne
      · rintro (rfl | rfl)
        · exact ⟨hxz, Or.inl rfl⟩
        · exact ⟨hyz, Or.inr (Or.inl rfl)⟩
    have hnotB := hno z (by simp)
    rw [hE] at hnotB
    by_contra hndvd
    exact hnotB (.term (Finset.card_pair hxy) (by rw [Finset.sum_pair hxy]; exact hndvd))
  have hxy_mod : x % d = y % d := by
    have h1 := (dvd_add_iff_mod hd).mp hdvd_xz
    have h2 := (dvd_add_iff_mod hd).mp hdvd_yz
    have := Nat.mod_lt x hd; have := Nat.mod_lt y hd; have := Nat.mod_lt z hd
    rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hxz_mod : x % d = z % d := by
    have h1 := (dvd_add_iff_mod hd).mp hdvd_xy
    have h2 := (dvd_add_iff_mod hd).mp hdvd_yz
    have := Nat.mod_lt x hd; have := Nat.mod_lt y hd; have := Nat.mod_lt z hd
    rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hxI : x % d ∈ selfInvRes d := by
    rw [mem_selfInvRes_iff (Nat.mod_lt x hd)]
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ← hxy_mod] at hdvd_xy
    exact Nat.dvd_iff_mod_eq_zero.mpr hdvd_xy
  have hcnt3 : resCount d {x, y, z} (x % d) = 3 := by
    refine (resCount_eq_card_of_forall fun w hw ↦ ?_).trans hcard
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · rfl
    · exact hxy_mod.symm
    · exact hxz_mod.symm
  have hle2 := hI (x % d) hxI
  omega

private def selfInvExcess (d : ℕ) (M : Finset ℕ) : ℕ :=
  ∑ r ∈ (Finset.range d).filter (· ∈ selfInvRes d), (resCount d M r - 2)

private lemma bWinsFrom_even_of_selfInvExcess_le {d : ℕ} (hd : 0 < d) :
    ∀ m, ∀ (M : Finset ℕ), M.card = 2 * m + 4 → selfInvExcess d M ≤ m →
      BWinsFrom d M .A := by
  intro m
  induction m with
  | zero =>
    intro M hcard hex
    refine .stepA (by omega) fun a ha ↦ ?_
    have hcard' : (M.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, hcard]
    refine bWinsFrom_three_of_selfInv_le_two hd hcard' fun r hrI ↦ ?_
    have h0 : selfInvExcess d M = 0 := Nat.eq_zero_of_le_zero hex
    have hrd : r < d := mem_selfInvRes_lt hd hrI
    have hr0 := Finset.sum_eq_zero_iff.mp h0 r
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrd, hrI⟩)
    have hle := resCount_le_of_subset (d := d) (Finset.erase_subset a M) r
    omega
  | succ m ih =>
    intro M hcard hex
    refine .stepA (by omega) fun a ha ↦ ?_
    have hcard1 : (M.erase a).card = 2 * m + 5 := by rw [Finset.card_erase_of_mem ha, hcard]; omega
    have hex1 : selfInvExcess d (M.erase a) ≤ m + 1 := by
      refine le_trans ?_ hex
      unfold selfInvExcess
      exact Finset.sum_le_sum fun r _ ↦
        Nat.sub_le_sub_right (resCount_le_of_subset (Finset.erase_subset a M) r) 2
    by_cases h0 : selfInvExcess d (M.erase a) = 0
    · obtain ⟨b, hb⟩ : (M.erase a).Nonempty := Finset.card_pos.mp (by omega)
      refine .stepB (by omega) hb ?_
      have hcard2 : ((M.erase a).erase b).card = 2 * m + 4 := by
        rw [Finset.card_erase_of_mem hb, hcard1]; omega
      have hex2 : selfInvExcess d ((M.erase a).erase b) ≤ m := by
        have hle : selfInvExcess d ((M.erase a).erase b) ≤ selfInvExcess d (M.erase a) := by
          unfold selfInvExcess
          exact Finset.sum_le_sum fun r _ ↦
            Nat.sub_le_sub_right (resCount_le_of_subset (Finset.erase_subset b _) r) 2
        omega
      exact ih _ hcard2 hex2
    · obtain ⟨r, hr, hrpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
      obtain ⟨b, hb, hbmod⟩ := resCount_pos_iff.mp (by omega : 0 < resCount d (M.erase a) r)
      refine .stepB (by omega) hb ?_
      have hcard2 : ((M.erase a).erase b).card = 2 * m + 4 := by
        rw [Finset.card_erase_of_mem hb, hcard1]; omega
      have hex2 : selfInvExcess d ((M.erase a).erase b) + 1 ≤ selfInvExcess d (M.erase a) := by
        unfold selfInvExcess
        have hterm : (resCount d ((M.erase a).erase b) r - 2) + 1 =
            resCount d (M.erase a) r - 2 := by
          rw [← hbmod, resCount_erase_same hb, hbmod]; omega
        have hle_rest :
            ∑ s ∈ ((Finset.range d).filter (· ∈ selfInvRes d)).erase r,
              (resCount d ((M.erase a).erase b) s - 2) ≤
            ∑ s ∈ ((Finset.range d).filter (· ∈ selfInvRes d)).erase r,
              (resCount d (M.erase a) s - 2) :=
          Finset.sum_le_sum fun s _ ↦
            Nat.sub_le_sub_right (resCount_le_of_subset (Finset.erase_subset b _) s) 2
        rw [← Finset.add_sum_erase _ _ hr, ← Finset.add_sum_erase _ _ hr]
        omega
      exact ih _ hcard2 (by omega)

/-- For every even $n \geq 4$ and divisor $d \geq 2$, Player $B$ has a winning strategy in
$Z(n, d)$. -/
theorem bWins_of_even {n d : ℕ} (hn_ge : 4 ≤ n) (hn_even : Even n) (hd : 2 ≤ d) :
    BWins n d := by
  have hd_pos : 0 < d := by omega
  by_cases hd2 : d = 2
  · subst hd2
    obtain ⟨k, rfl⟩ := hn_even
    have hk : 2 ≤ k := by omega
    have hcard : (initBoard (k + k)).card = 2 * (k - 1) + 2 := by simp; omega
    have heq : resCount 2 (initBoard (k + k)) 0 = resCount 2 (initBoard (k + k)) 1 := by
      rw [resCount_initBoard (k + k) 2 0 (by omega) (by omega),
          resCount_initBoard (k + k) 2 1 (by omega) (by omega), rem_apply]
      have hmod : (k + k) % 2 = 0 := by omega
      simp [hmod]
    exact bWinsFrom_two_of_balanced_parity (k - 1) (initBoard (k + k)) hcard heq
  · have hd3 : 3 ≤ d := by omega
    obtain ⟨k, rfl⟩ := hn_even
    have hk : 2 ≤ k := by omega
    have hcard : (initBoard (k + k)).card = 2 * (k - 2) + 4 := by simp; omega
    refine bWinsFrom_even_of_selfInvExcess_le hd_pos (k - 2) (initBoard (k + k)) hcard ?_
    unfold selfInvExcess
    by_cases hdeven : Even d
    · have hd4 : 4 ≤ d := by obtain ⟨m, rfl⟩ := hdeven; omega
      have hfilt : (Finset.range d).filter (· ∈ selfInvRes d) = {0, d / 2} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_range, selfInvRes_of_even hdeven,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact And.right
        · rintro (rfl | rfl) <;> exact ⟨by omega, by simp⟩
      rw [hfilt, Finset.sum_pair (by omega : (0 : ℕ) ≠ d / 2)]
      have h0 : resCount d (initBoard (k + k)) 0 = (k + k) / d := by
        rw [resCount_initBoard (k + k) d 0 hd_pos hd_pos]; simp
      have hh : resCount d (initBoard (k + k)) (d / 2) ≤ (k + k) / d + 1 := by
        rw [resCount_initBoard (k + k) d (d / 2) hd_pos (by omega)]
        split_ifs <;> omega
      have hdiv_le : (k + k) / d ≤ (k + k) / 4 := Nat.div_le_div_left hd4 (by omega)
      omega
    · have hdodd : Odd d := Nat.not_even_iff_odd.mp hdeven
      have hfilt : (Finset.range d).filter (· ∈ selfInvRes d) = {0} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_range, selfInvRes_of_odd hdodd,
          Finset.mem_singleton]
        constructor
        · exact And.right
        · rintro rfl; exact ⟨hd_pos, rfl⟩
      rw [hfilt, Finset.sum_singleton]
      have h0 : resCount d (initBoard (k + k)) 0 = (k + k) / d := by
        rw [resCount_initBoard (k + k) d 0 hd_pos hd_pos]; simp
      have hdiv_le : (k + k) / d ≤ (k + k) / 3 := Nat.div_le_div_left hd3 (by omega)
      omega

end Papers.arxiv_2508_00246
